## Shared code of the porting tools: scanning, compression and checks.
import
  std/[os, osproc, posix, sets, strutils, tables]

const
  MaxLine* = 79
  ProofWidth = 73
  ProofIndent = "      "

type
  PortError* = object of CatchableError

  Hypothesis = object
    essential: bool
    label: string
    variable: string
    symbols: seq[string]

  Database* = object
    ## Mandatory hypothesis labels of every assertion, in order.
    mandatory*: Table[string, seq[string]]

proc fail*(message: string) {.raises: [PortError].} =
  ## Raises a tool error with a readable message.
  raise newException(PortError, message)

proc repoDir*(): string =
  ## Returns the repository root, two folders above this file.
  currentSourcePath().parentDir.parentDir.parentDir

proc checkDir*(): string =
  ## Returns the folder for work copies and the merge lock.
  getEnv("MMCHECK", "/tmp/mmcheck")

proc nextToken(text: string, pos: var int): string =
  ## Reads the next token outside comments, or "" at the end.
  while true:
    while pos < text.len and text[pos] in Whitespace:
      inc pos
    if pos >= text.len:
      return ""
    let start = pos
    while pos < text.len and text[pos] notin Whitespace:
      inc pos
    result = text[start ..< pos]
    if result != "$(":
      return
    let close = text.find("$)", pos)
    if close < 0:
      return ""
    pos = close + 2

proc scanDatabase*(text: string, stop: int): Database =
  ## Scans statements before a position and records mandatory hypotheses.
  var
    pos = 0
    label = ""
    variables: HashSet[string]
    frames: seq[seq[Hypothesis]] = @[newSeq[Hypothesis]()]
  while pos < stop:
    let token = nextToken(text, pos)
    case token
    of "":
      break
    of "${":
      frames.add(newSeq[Hypothesis]())
    of "$}":
      discard frames.pop()
    of "$c", "$v", "$d":
      while true:
        let symbol = nextToken(text, pos)
        if symbol == "$." or symbol == "":
          break
        if token == "$v":
          variables.incl(symbol)
    of "$f", "$e":
      var hypothesis = Hypothesis(essential: token == "$e", label: label)
      while true:
        let symbol = nextToken(text, pos)
        if symbol == "$." or symbol == "":
          break
        hypothesis.symbols.add(symbol)
      if not hypothesis.essential and hypothesis.symbols.len > 1:
        hypothesis.variable = hypothesis.symbols[1]
      frames[^1].add(hypothesis)
    of "$a", "$p":
      var
        used: HashSet[string]
        symbol = nextToken(text, pos)
      while symbol != "$." and symbol != "$=" and symbol != "":
        if symbol in variables:
          used.incl(symbol)
        symbol = nextToken(text, pos)
      if symbol == "$=":
        let close = text.find("$.", pos)
        pos =
          if close < 0:
            text.len
          else:
            close + 2
      for frame in frames:
        for hypothesis in frame:
          if hypothesis.essential:
            for s in hypothesis.symbols:
              if s in variables:
                used.incl(s)
      var labels: seq[string]
      for frame in frames:
        for hypothesis in frame:
          if hypothesis.essential or hypothesis.variable in used:
            labels.add(hypothesis.label)
      result.mandatory[label] = labels
    else:
      label = token

proc encodeNumber(number: int): string =
  ## Encodes a positive number in the compressed proof alphabet.
  var k = number - 1
  result = $chr(ord('A') + k mod 20)
  k = k div 20
  while k > 0:
    dec k
    result = $chr(ord('U') + k mod 5) & result
    k = k div 5

proc compressProof*(
  db: Database,
  label: string,
  steps: seq[string]
): tuple[labels: seq[string], letters: string] {.raises: [PortError].} =
  ## Turns a proof in normal form into a label list and a letter string.
  type Node = tuple[label: string, kids: seq[int]]
  var
    ids: Table[Node, int]
    nodes: seq[Node]
    stack: seq[int]
  for step in steps:
    let arity =
      if step in db.mandatory:
        db.mandatory.getOrDefault(step).len
      else:
        0
    if stack.len < arity:
      fail("Proof of " & label & " takes too many arguments at " & step)
    let node: Node = (step, stack[stack.len - arity ..< stack.len])
    stack.setLen(stack.len - arity)
    if node notin ids:
      ids[node] = nodes.len
      nodes.add(node)
    stack.add(ids.getOrDefault(node))
  if stack.len != 1:
    fail("Proof of " & label & " leaves " & $stack.len & " results")
  let root = stack[0]
  var
    uses = newSeq[int](nodes.len)
    seen = newSeq[bool](nodes.len)
    todo = @[root]
  uses[root] = 1
  while todo.len > 0:
    let n = todo.pop()
    if seen[n]:
      continue
    seen[n] = true
    for kid in nodes[n].kids:
      inc uses[kid]
      todo.add(kid)
  var index: Table[string, int]
  let mandatory = db.mandatory.getOrDefault(label)
  for i, m in mandatory:
    index[m] = i + 1
  for n in 0 ..< nodes.len:
    if seen[n] and nodes[n].label notin index:
      result.labels.add(nodes[n].label)
      index[nodes[n].label] = mandatory.len + result.labels.len
  let base = mandatory.len + result.labels.len
  var
    saved = newSeq[int](nodes.len)
    count = 0
    work: seq[tuple[node: int, done: bool]] = @[(root, false)]
  while work.len > 0:
    let (n, done) = work.pop()
    if saved[n] > 0:
      result.letters.add(encodeNumber(saved[n]))
      continue
    if not done and nodes[n].kids.len > 0:
      work.add((n, true))
      for i in countdown(nodes[n].kids.len - 1, 0):
        work.add((nodes[n].kids[i], false))
      continue
    result.letters.add(encodeNumber(index.getOrDefault(nodes[n].label)))
    if nodes[n].kids.len > 0 and uses[n] > 1:
      result.letters.add('Z')
      inc count
      saved[n] = base + count

proc wrapWords(words: seq[string], width: int): seq[string] =
  ## Wraps words into lines of at most the given width.
  var line = ""
  for word in words:
    if line.len > 0 and line.len + 1 + word.len > width:
      result.add(line)
      line = word
    elif line.len > 0:
      line.add(" " & word)
    else:
      line = word
  if line.len > 0:
    result.add(line)

proc proofStart(text, label: string): int {.raises: [PortError].} =
  ## Returns the position of the theorem statement with this label.
  result = text.find(" " & label & " $p ")
  if result < 0:
    fail("Theorem " & label & " is missing")

proc compressLabels*(
  path: string,
  labels: seq[string]
): int {.raises: [PortError, IOError].} =
  ## Compresses the proofs of the listed theorems in a file.
  var text = readFile(path)
  var last = 0
  for label in labels:
    last = max(last, proofStart(text, label))
  let limit = text.find("$.", text.find("$=", last)) + 2
  let db = scanDatabase(text, limit)
  for label in labels:
    let
      start = proofStart(text, label)
      open = text.find("$=", start) + 2
      close = text.find("$.", open)
      steps = text[open ..< close].splitWhitespace()
    if steps.len == 0 or steps[0] == "(":
      continue
    let (used, letters) = compressProof(db, label, steps)
    var lines = wrapWords(@["("] & used & @[")"], ProofWidth)
    let room = max(ProofWidth - lines[^1].len - 1, 0)
    if room > 0 and letters.len > 0:
      lines[^1].add(" " & letters[0 ..< min(room, letters.len)])
    var i = min(room, letters.len)
    while i < letters.len:
      lines.add(letters[i ..< min(i + ProofWidth, letters.len)])
      i += ProofWidth
    if lines[^1].len + 3 <= ProofWidth:
      lines[^1].add(" $.")
    else:
      lines.add("$.")
    var proof = ""
    for line in lines:
      proof.add("\n" & ProofIndent & line)
    text = text[0 ..< open] & proof & text[close + 2 .. ^1]
    inc result
  writeFile(path, text)

proc theoremLabels*(text: string): seq[string] =
  ## Lists the labels of the `$p` statements of a text, in order.
  for line in text.splitLines():
    let words = line.splitWhitespace()
    if words.len > 2 and words[1] == "$p":
      result.add(words[0])

proc anchorEnd*(
  lines: seq[string],
  anchor: string
): int {.raises: [PortError].} =
  ## Returns the index of the last line of an anchor's block or header.
  if anchor.startsWith("sec:"):
    let title = "  " & anchor[4 .. ^1]
    result = lines.find(title)
    if result < 0:
      fail("Section " & anchor & " is missing")
    while lines[result] != "$)":
      inc result
    return
  result = -1
  for i, line in lines:
    let s = line.strip()
    if s.startsWith(anchor & " $p") or s.startsWith(anchor & " $a"):
      result = i
      break
  if result < 0:
    fail("Anchor " & anchor & " is missing")
  while lines[result] != "  $}":
    inc result

proc verifyDatabase*(path: string) {.raises: [PortError, OSError, IOError].} =
  ## Runs the Nim verifier on a database and fails when it rejects it.
  let (output, code) = execCmdEx(
    quoteShell(repoDir() / "forematics") & " " & quoteShell(path)
  )
  if code != 0:
    let lines = output.strip().splitLines()
    fail("forematics rejected the database: " & lines[^1])

proc newLongLines*(basePath, path: string): int {.raises: [IOError].} =
  ## Counts lines over the limit that the base file does not have.
  var old: HashSet[string]
  for line in lines(basePath):
    if line.len > MaxLine:
      old.incl(line)
  for line in lines(path):
    if line.len > MaxLine and line notin old:
      inc result

proc lockMerges*() =
  ## Waits for the shared merge lock and takes it.
  let lock = checkDir() / "merge.lock"
  while mkdir(lock.cstring, 0o755) != 0:
    sleep(3000)

proc unlockMerges*() =
  ## Releases the shared merge lock.
  try:
    removeDir(checkDir() / "merge.lock")
  except OSError:
    discard

proc run*(command: string): string {.raises: [PortError, OSError, IOError].} =
  ## Runs a shell command and fails with its output when it fails.
  let (output, code) = execCmdEx(command)
  if code != 0:
    fail("Command failed: " & command & "\n" & output)
  output
