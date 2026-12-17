## Expands a worksheet and writes a database copy with the new theorems.
##
##   [SRC=base.mm] WORK=dir tools/port/build anchor worksheet.json [-v]
##
## A worksheet is a JSON object with `author` ("opus" or "fable"), an
## optional `library`, and `theorems`: a list of objects with `label`,
## `lean`, `module`, `text`, `hyps`, `concl`, `steps` and optionally `dv` and
## `dvlines`, as described in `GUIDE.md`. The new blocks are printed.
import
  std/[json, os, sets, strutils, times],
  common, provers

const
  DefaultLibrary = "Lean's Mathlib"
  DefaultModule = "Mathlib.Order.Defs.Lattice"

proc splitChunks(text: string): seq[string] =
  ## Splits text into words and runs of whitespace.
  var i = 0
  while i < text.len:
    let
      start = i
      space = text[i] in Whitespace
    while i < text.len and (text[i] in Whitespace) == space:
      inc i
    if space:
      result.add(' '.repeat(i - start))
    else:
      result.add(text[start ..< i])

proc wrap*(text: string, width: int): seq[string] =
  ## Wraps text greedily at whitespace and keeps inner double spaces.
  let chunks = splitChunks(text)
  var i = 0
  while i < chunks.len:
    var
      line: seq[string]
      length = 0
    if chunks[i].isEmptyOrWhitespace and result.len > 0:
      inc i
    while i < chunks.len and length + chunks[i].len <= width:
      line.add(chunks[i])
      length += chunks[i].len
      inc i
    if i < chunks.len and chunks[i].len > width and line.len == 0:
      line.add(chunks[i])
      inc i
    if line.len > 0 and line[^1].isEmptyOrWhitespace:
      discard line.pop()
    if line.len > 0:
      result.add(line.join(""))

proc mark(author: string): string {.raises: [PortError].} =
  ## Returns the sentence that marks a theorem as AI generated.
  let today = now().format("d-MMM-yyyy")
  case author
  of "fable":
    "AI generated: this statement, its proof and this description " &
    "were written by the Claude Fable 5.2 AI model, not by a human, " &
    "and the proof was machine checked by Forematics.  (Contributed " &
    "by Fable 5.2 AI, " & today & ".)"
  of "opus":
    "AI generated: this statement, its proof and this description " &
    "were written by the Claude Opus 5.5 AI model, not by a human, " &
    "coordinated and reviewed by the Claude Fable 5.2 AI model, and " &
    "the proof was machine checked by Forematics.  (Contributed by " &
    "Opus 5.5 AI, " & today & ".)"
  else:
    fail("Unknown author " & author)
    ""

proc toTheorem(node: JsonNode): Theorem =
  ## Reads one theorem of a worksheet.
  result.label = node["label"].getStr()
  result.lean = node{"lean"}.getStr()
  result.module = node{"module"}.getStr(DefaultModule)
  result.text = node["text"].getStr()
  result.conclusion = node["concl"].getStr()
  result.dv = node{"dv"}.getStr()
  for hyp in node["hyps"]:
    result.hyps.add((hyp[0].getStr(), hyp[1].getStr()))
  for step in node["steps"]:
    var s = Step(
      name: step[0].getStr(),
      reference: step[1].getStr(),
      hyps: step[2].getStr().splitWhitespace()
    )
    if step.len > 3:
      s.formula = step[3].getStr()
    result.steps.add(s)
  if node.hasKey("dvlines"):
    for line in node["dvlines"]:
      result.dvLines.add(line.getStr())

proc format(
  theorem: Theorem,
  proof: seq[string],
  library, marker: string
): seq[string] =
  ## Lays out one theorem as a block of database lines.
  var text = theorem.text & "  " & marker
  if theorem.lean.len > 0:
    text = theorem.text & "  Ported from theorem \"" & theorem.lean &
      "\" in " & library & " (" & theorem.module & ").  " & marker
  var comment = wrap("$( " & text & " $)", 72)
  if comment[^1] == "$)":
    comment = wrap("$( " & text & " $)", 70)
  result = @["", "  ${"]
  for variable in theorem.dv.splitWhitespace():
    result.add("    $d y " & variable & " $.")
  for line in theorem.dvLines:
    result.add("    " & line)
  var names: HashSet[string]
  for (name, statement) in theorem.hyps:
    names.incl(name)
    let hyp = wrap(theorem.label & "." & name & " $e " & statement & " $.", 73)
    result.add("    " & hyp[0])
    for line in hyp[1 .. ^1]:
      result.add("      " & line)
  result.add("    " & comment[0])
  for line in comment[1 .. ^1]:
    result.add("       " & line)
  let statement = wrap(theorem.label & " $p " & theorem.conclusion & " $=", 71)
  result.add("    " & statement[0])
  for line in statement[1 .. ^1]:
    result.add("        " & line)
  var body: seq[string]
  for token in proof:
    if token in names:
      body.add(theorem.label & "." & token)
    else:
      body.add(token)
  result.add("      " & body.join(" ") & " $.")
  result.add("  $}")

let args = commandLineParams()
if args.len < 2:
  quit("usage: build anchor worksheet.json [-v]")
let
  sheet = parseFile(args[1])
  library = sheet{"library"}.getStr(DefaultLibrary)
  marker = mark(sheet{"author"}.getStr("fable"))
  source = getEnv("SRC", repoDir() / "mm" / "set.mm")
  target = getEnv("WORK", checkDir() / "work") / "set.mm"
  lines = readFile(source).split("\n")
  k = anchorEnd(lines, args[0])
var
  prover: Prover
  blocks: seq[string]
prover.feed(lines[0 .. k].join("\n"))
for node in sheet["theorems"]:
  let
    theorem = toTheorem(node)
    proof = prover.prove(theorem, "-v" in args)
    added = format(theorem, proof, library, marker)
  prover.feed(added.join("\n"))
  blocks.add(added)
  stderr.writeLine(theorem.label & " " & $proof.len & " labels")
writeFile(target, (lines[0 .. k] & blocks & lines[k + 1 .. ^1]).join("\n"))
echo blocks.join("\n")
