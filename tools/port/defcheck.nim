## Checks the `df-` axioms of parts of a Metamath database for soundness.
import
  std/[algorithm, os, sequtils, sets, strutils, tables, times],
  common

const
  Usage = """
Checks df- axioms of given parts of a Metamath database for soundness.

Usage:
  tools/port/defcheck [-v] mm/set.mm "PART TITLE" ["PART TITLE" ...]
  tools/port/defcheck --binders mm/set.mm "LAST PART TITLE"

A part is the text between a `###...` header with that title and the next
such header.  The database is read only up to the end of the last audited
part.  For every `df-` axiom inside the parts the script checks the
definition soundness rules (in the spirit of the mmj2 / metamath-knife
definition checker):

  R1  shape:  `|- NEW = RHS` or `|- ( NEW <-> RHS )` whose definiendum is a
      syntax axiom applied to distinct variables (bare constant here).
  R2  novelty:  the definiendum constant is declared by `$c` and a syntax
      axiom before the definition and occurs in no `|-` statement or `$e`
      before the definition, and in no other syntax axiom.
  R3  order:  RHS does not use the definiendum, and every syntax axiom used
      in RHS whose constant was declared in an audited part has its own
      definition earlier in the file.
  R4  bound:  every setvar of RHS not in the definiendum is bound in RHS
      (binder table below); no class or wff variable outside the
      definiendum; no `$e` hypotheses.
  R5  distinct:  dummy variables are pairwise disjoint (and disjoint from
      the definiendum variables) by `$d`.  A missing pair is a failure when
      one variable occurs in the scope of a binder of the other ("nested"),
      otherwise a note ("sibling", accepted semantically, rejected by mmj2).
  R6  parse:  the statement parses as a wff, uniquely, with the syntax
      axioms available before the definition.
"""
  SyntaxKinds = ["wff", "class", "setvar"]
  Separators = {' ', '\t', '\n', '\v', '\f', '\r', '\x1c' .. '\x1f'}
  # Binder table: a syntax label, then its setvar arguments, each with the
  # arguments it binds in after a colon.  A setvar argument without a colon
  # is a free occurrence.  A syntax axiom with a setvar argument that is not
  # in this table is reported as an unknown binder.  Variable names are
  # those of the syntax axiom statement.
  BinderTable = [
    "cv x",
    "wal x:ph",
    "wex x:ph",
    "wnf x:ph",
    "wsb x:ph y",
    "weu x:ph",
    "wmo x:ph",
    "cab x:ph",
    "wnfc x:A",
    "wral x:ph",
    "wrex x:ph",
    "wreu x:ph",
    "wrmo x:ph",
    "crab x:ph",
    "wsbc x:ph",
    "csb x:B",
    "ciun x:B",
    "ciin x:B",
    "wdisj x:B",
    "copab x:ph y:ph",
    "coprab x:ph y:ph z:ph",
    "cmpt x:B",
    "cmpo x:B,C y:C",
    "cio x:ph",
    "crio x:ph",
    "cixp x:B",
    "csu k:B",
    "cprod k:B",
    "citg x:B",
    "cdit x:C",
    "wcdeq x y",
    "cmpt3 x:B,C,D y:C,D z:D",
    "cesum k:B"
  ]

type
  Spec = OrderedTable[string, seq[string]]

  Var = tuple[name, kind: string]

  Tree = ref object
    ## A syntax axiom with its arguments, or a variable when label is `$v`.
    label: string
    name, kind: string
    kids: seq[Kid]

  Kid = tuple[name: string, tree: Tree]

  Parse = tuple[next: int, tree: Tree]

  Match = tuple[next: int, kids: seq[Kid]]

  Syntax = object
    label: string
    pos: int
    stmt: seq[string]
    types: Table[string, string]

  Definition = object
    label, part: string
    pos: int
    stmt: seq[string]
    types: Table[string, string]
    disjoint: seq[seq[string]]
    hasHyps: bool

  Frame = object
    disjoint: seq[seq[string]]
    hyps: int
    floats: seq[tuple[name, old: string]]

  Scan = object
    ## What the checks need from one pass over the statements.
    ranges: seq[tuple[title: string, first, last: int]]
    consts: Table[string, tuple[pos: int, part: string]]
    syntax: seq[Syntax]
    index: Table[string, int]
    dfs, allDfs: seq[Definition]
    firstUse: Table[string, tuple[pos: int, label: string]]
    syntaxUses: Table[string, seq[string]]
    otherAxioms: seq[tuple[label, part: string]]

  Parser = object
    ## Syntax axioms by kind and first constant, or by kind alone.
    byFirst: Table[string, seq[int]]
    byVar: Table[string, seq[int]]
    memo: Table[(string, int), seq[Parse]]
    tokens: seq[string]
    varTypes: Table[string, string]
    limit: int

  Info = object
    unknown: HashSet[string]
    binders: seq[tuple[name: string, scope: HashSet[Var]]]

  Check = tuple[fails, notes: seq[string], symbol: string]

var
  verbose = false
  binders: OrderedTable[string, Spec]

proc loadBinders() =
  ## Fills the binder table from its compact text form.
  for line in BinderTable:
    let words = line.splitWhitespace()
    var spec: Spec
    for word in words[1 .. ^1]:
      let parts = word.split(':')
      spec[parts[0]] =
        if parts.len > 1:
          parts[1].split(',')
        else:
          @[]
    binders[words[0]] = spec

proc findParts(
  text: string
): seq[tuple[title: string, first, last: int]] =
  ## Returns the title and byte range of every part of the text.
  var
    heads: seq[tuple[title: string, first: int]]
    pos = 0
  proc hashLine(text: string, k: var int): bool =
    ## Reads a line of at least 20 `#` and its newline.
    let start = k
    while k < text.len and text[k] == '#':
      inc k
    if k - start < 20 or k >= text.len or text[k] != '\n':
      return false
    inc k
    true
  while true:
    let at = text.find("$(\n", pos)
    if at < 0:
      break
    pos = at + 1
    if at > 0 and text[at - 1] != '\n':
      continue
    var k = at + 3
    if not hashLine(text, k) or not text.continuesWith("  ", k):
      continue
    k += 2
    let titleStart = k
    while k < text.len and text[k] != '\n':
      inc k
    if k == titleStart or k >= text.len:
      continue
    let titleEnd = k
    inc k
    if not hashLine(text, k):
      continue
    heads.add((text[titleStart ..< titleEnd].strip(), at))
    pos = k
  for i, head in heads:
    let last =
      if i + 1 < heads.len:
        heads[i + 1].first
      else:
        text.len
    result.add((head.title, head.first, last))

proc nextToken(text: string, pos: var int, stop: int): int =
  ## Moves past the next token and returns its start, or -1 at the end.
  while pos < stop and text[pos] in Separators:
    inc pos
  if pos >= stop:
    return -1
  result = pos
  while pos < stop and text[pos] notin Separators:
    inc pos

proc isWord(text: string, a, b: int, word: string): bool =
  ## Tells whether the token between two positions equals a word.
  if b - a != word.len:
    return false
  for k in 0 ..< word.len:
    if text[a + k] != word[k]:
      return false
  true

proc skipTo(text: string, pos: var int, stop: int, word: string) =
  ## Moves past the next token equal to the word.
  while true:
    let a = nextToken(text, pos, stop)
    if a < 0 or isWord(text, a, pos, word):
      return

proc readUntil(
  text: string,
  pos: var int,
  stop: int,
  ends: openArray[string]
): tuple[words: seq[string], last: string] =
  ## Reads tokens until one of the end words and returns both.
  while true:
    let a = nextToken(text, pos, stop)
    if a < 0:
      return
    for word in ends:
      if isWord(text, a, pos, word):
        result.last = word
        return
    result.words.add(text[a ..< pos])

proc partOf(scan: Scan, pos: int): string =
  ## Returns the title of the audited part containing a position, or "".
  for r in scan.ranges:
    if r.first <= pos and pos < r.last:
      return r.title
  ""

proc audited(scan: Scan, c: string): bool =
  ## Tells whether a constant was declared inside an audited part.
  c in scan.consts and scan.consts[c].part != ""

proc typesOf(
  words: openArray[string],
  vtype: Table[string, string]
): Table[string, string] =
  ## Returns the types of the variables among the words.
  for w in words:
    if w in vtype:
      result[w] = vtype[w]

proc scanText(
  text: string,
  stop: int,
  ranges: seq[tuple[title: string, first, last: int]]
): Scan {.raises: [PortError, KeyError].} =
  ## Reads the statements before the stop and collects what checks need.
  result.ranges = ranges
  var
    frames = @[Frame()]
    vtype: Table[string, string]
    tracked: HashSet[string]
    label = ""
    startAudit = stop
    pos = 0
  for r in ranges:
    startAudit = min(startAudit, r.first)
  while true:
    let i = nextToken(text, pos, stop)
    if i < 0:
      break
    if pos - i != 2 or text[i] != '$':
      label = text[i ..< pos]
      continue
    case text[i + 1]
    of '(':
      skipTo(text, pos, stop, "$)")
    of '{':
      frames.add(Frame())
    of '}':
      let frame = frames.pop()
      for k in countdown(frame.floats.high, 0):
        let f = frame.floats[k]
        if f.old == "":
          vtype.del(f.name)
        else:
          vtype[f.name] = f.old
    of 'c', 'v', 'd':
      let body = readUntil(text, pos, stop, ["$."]).words
      if text[i + 1] == 'c':
        let part = result.partOf(i)
        for c in body:
          if c notin result.consts:
            result.consts[c] = (i, part)
          if part != "":
            tracked.incl(c)
      elif text[i + 1] == 'd':
        frames[^1].disjoint.add(body)
    of 'f':
      let body = readUntil(text, pos, stop, ["$."]).words
      frames[^1].floats.add((body[1], vtype.getOrDefault(body[1])))
      vtype[body[1]] = body[0]
    of 'e':
      let stmt = readUntil(text, pos, stop, ["$."]).words
      inc frames[^1].hyps
      if i >= startAudit:
        for c in stmt:
          if c in tracked and c notin result.firstUse:
            result.firstUse[c] = (i, label)
    of 'a', 'p':
      let
        axiom = text[i + 1] == 'a'
        (stmt, last) = readUntil(text, pos, stop, ["$.", "$="])
      if last == "$=":
        skipTo(text, pos, stop, "$.")
      if axiom and stmt[0] in SyntaxKinds:
        if label in result.index:
          fail("duplicate syntax label " & label)
        result.index[label] = result.syntax.len
        result.syntax.add(Syntax(
          label: label,
          pos: i,
          stmt: stmt,
          types: typesOf(stmt.toOpenArray(1, stmt.high), vtype)
        ))
        if i >= startAudit:
          var seen: HashSet[string]
          for c in stmt[1 .. ^1]:
            if c in tracked and not seen.containsOrIncl(c):
              result.syntaxUses.mgetOrPut(c, @[]).add(label)
      else:
        if i >= startAudit:
          for c in stmt:
            if c in tracked and c notin result.firstUse:
              result.firstUse[c] = (i, label)
        if axiom:
          let part = result.partOf(i)
          if label.startsWith("df-"):
            var definition = Definition(
              label: label,
              part: part,
              pos: i,
              stmt: stmt,
              types: typesOf(stmt, vtype)
            )
            if part != "":
              for frame in frames:
                definition.disjoint.add(frame.disjoint)
                if frame.hyps > 0:
                  definition.hasHyps = true
              result.dfs.add(definition)
            result.allDfs.add(definition)
          elif part != "":
            result.otherAxioms.add((label, part))
    of '[', ']':
      fail("file inclusion is not supported")
    else:
      label = text[i ..< pos]

proc newParser(scan: Scan): Parser =
  ## Indexes the syntax axioms by kind and first symbol.
  for k, syn in scan.syntax:
    if syn.stmt.len > 1 and syn.stmt[1] in syn.types:
      result.byVar.mgetOrPut(syn.stmt[0], @[]).add(k)
    elif syn.stmt.len > 1:
      result.byFirst.mgetOrPut(syn.stmt[0] & " " & syn.stmt[1], @[]).add(k)

proc parseAt(
  parser: var Parser,
  scan: Scan,
  kind: string,
  i: int
): seq[Parse] {.raises: [KeyError].}

proc parseSeq(
  parser: var Parser,
  scan: Scan,
  k, p, i: int
): seq[Match] {.raises: [KeyError].} =
  ## Returns all ways to match a syntax pattern from a symbol on.
  if p == scan.syntax[k].stmt.len:
    return @[(i, newSeq[Kid]())]
  let s = scan.syntax[k].stmt[p]
  if s in scan.syntax[k].types:
    for (j, tree) in parseAt(parser, scan, scan.syntax[k].types[s], i):
      for (n, kids) in parseSeq(parser, scan, k, p + 1, j):
        var
          merged = kids
          found = false
        for kid in merged.mitems:
          if kid.name == s:
            kid.tree = tree
            found = true
        if not found:
          merged.add((s, tree))
        result.add((n, merged))
  elif i < parser.tokens.len and parser.tokens[i] == s:
    return parseSeq(parser, scan, k, p + 1, i + 1)

proc parseAt(
  parser: var Parser,
  scan: Scan,
  kind: string,
  i: int
): seq[Parse] {.raises: [KeyError].} =
  ## Returns all parses of a kind starting at a token, with their ends.
  let key = (kind, i)
  if key in parser.memo:
    return parser.memo[key]
  parser.memo[key] = @[]
  if i < parser.tokens.len:
    let t = parser.tokens[i]
    if parser.varTypes.getOrDefault(t) == kind:
      result.add((i + 1, Tree(label: "$v", name: t, kind: kind)))
    let lists = [
      parser.byFirst.getOrDefault(kind & " " & t),
      parser.byVar.getOrDefault(kind)
    ]
    for list in lists:
      for k in list:
        if scan.syntax[k].pos >= parser.limit:
          continue
        for (j, kids) in parseSeq(parser, scan, k, 1, i):
          result.add((j, Tree(label: scan.syntax[k].label, kids: kids)))
  parser.memo[key] = result

proc parse(
  parser: var Parser,
  scan: Scan,
  kind: string,
  tokens: seq[string],
  varTypes: Table[string, string],
  limit: int
): seq[Tree] {.raises: [KeyError].} =
  ## Returns all parse trees of the tokens as the kind.
  parser.memo.clear()
  parser.tokens = tokens
  parser.varTypes = varTypes
  parser.limit = limit
  for (j, tree) in parseAt(parser, scan, kind, 0):
    if j == tokens.len:
      result.add(tree)

proc kid(tree: Tree, name: string): Tree =
  ## Returns the argument of a tree with the given name, or nil.
  for k in tree.kids:
    if k.name == name:
      return k.tree

proc collectLabels(tree: Tree, labels: var HashSet[string]) =
  ## Collects the syntax labels used in a tree.
  if tree.label == "$v":
    return
  labels.incl(tree.label)
  for k in tree.kids:
    collectLabels(k.tree, labels)

proc occurring(tree: Tree, vars: var HashSet[Var]) =
  ## Collects all variables occurring in a tree with their types.
  if tree.label == "$v":
    vars.incl((tree.name, tree.kind))
    return
  for k in tree.kids:
    occurring(k.tree, vars)

proc analyze(
  tree: Tree,
  scan: Scan,
  info: var Info
): HashSet[Var] {.raises: [KeyError].} =
  ## Returns the free variables of a tree and records binders and unknowns.
  if tree.label == "$v":
    return [(tree.name, tree.kind)].toHashSet
  let
    syn = scan.syntax[scan.index[tree.label]]
    known = tree.label in binders
    spec =
      if known:
        binders[tree.label]
      else:
        Spec()
  var
    setArgs: seq[string]
    bindIn: Table[string, HashSet[string]]
  for v in syn.stmt[1 .. ^1]:
    if syn.types.getOrDefault(v) == "setvar":
      setArgs.add(v)
  if setArgs.len > 0 and not known:
    info.unknown.incl(tree.label)
  for s in setArgs:
    let name = tree.kid(s).name
    if not known or s notin spec:
      if known:
        info.unknown.incl(tree.label)
      result.incl((name, "setvar"))
      continue
    if spec[s].len == 0:
      result.incl((name, "setvar"))
      continue
    var scope: HashSet[Var]
    for a in spec[s]:
      bindIn.mgetOrPut(a, initHashSet[string]()).incl(name)
      occurring(tree.kid(a), scope)
    info.binders.add((name, scope))
  for k in tree.kids:
    if syn.types.getOrDefault(k.name) == "setvar":
      continue
    let bound = bindIn.getOrDefault(k.name)
    for v in analyze(k.tree, scan, info):
      if not (v.kind == "setvar" and v.name in bound):
        result.incl(v)

proc disjointPairs(lists: seq[seq[string]]): HashSet[(string, string)] =
  ## Returns the ordered pairs of distinct variables of `$d` statements.
  for d in lists:
    for a in d:
      for b in d:
        if a != b:
          result.incl((a, b))

proc pairKey(a, b: string): (string, string) =
  ## Returns an unordered pair as a sorted tuple.
  if a < b:
    (a, b)
  else:
    (b, a)

proc check(
  scan: Scan,
  parser: var Parser,
  definition: Definition,
  defPos: Table[string, int]
): Check {.raises: [KeyError].} =
  ## Checks one definition and returns failures, notes and the new symbol.
  result.symbol = "None"
  let stmt = definition.stmt
  if stmt[0] != "|-":
    result.fails.add("R1: not a |- statement")
    return
  let trees = parser.parse(
    scan,
    "wff",
    stmt[1 .. ^1],
    definition.types,
    definition.pos
  )
  if trees.len == 0:
    result.fails.add("R6: does not parse with earlier syntax")
    return
  if trees.len > 1:
    result.fails.add("R6: ambiguous, " & $trees.len & " parses")
  let tree = trees[0]
  var lhs, rhs: Tree
  case tree.label
  of "wceq":
    lhs = tree.kid("A")
    rhs = tree.kid("B")
  of "wb":
    lhs = tree.kid("ph")
    rhs = tree.kid("ps")
  else:
    result.fails.add("R1: root is " & tree.label & ", not = or <->")
    return
  if lhs.label == "$v":
    result.fails.add("R1: definiendum is a variable")
    return
  let dLabel = lhs.label
  var
    dVars: seq[string]
    lhsVars: HashSet[Var]
  for k in lhs.kids:
    if k.tree.label == "$v":
      dVars.add(k.tree.name)
      lhsVars.incl((k.tree.name, k.tree.kind))
  if dVars.len != lhs.kids.len or dVars.toHashSet.len != dVars.len:
    result.fails.add("R1: definiendum arguments are not distinct variables")
  let dSyn = scan.syntax[scan.index[dLabel]]
  if scan.partOf(dSyn.pos) == "":
    result.fails.add(
      "R2: definiendum syntax " & dLabel &
      " is not introduced in an audited part"
    )
  var consts: seq[string]
  for s in dSyn.stmt[1 .. ^1]:
    if s notin dSyn.types:
      consts.add(s)
  result.symbol =
    if consts.len == 1:
      consts[0]
    else:
      consts.join(" ")
  if lhs.kids.len > 0:
    result.notes.add(
      "definiendum has arguments: " & dSyn.stmt[1 .. ^1].join(" ")
    )
  # R2: declaration order and no earlier use.
  for c in consts:
    if c notin scan.consts or scan.consts[c].pos > dSyn.pos:
      result.fails.add("R2: " & c & " not declared by $c before " & dLabel)
  if defPos.getOrDefault(dLabel, definition.pos) < definition.pos:
    result.fails.add("R2: " & dLabel & " already defined earlier")
  var owned: seq[string]
  for c in consts:
    if scan.audited(c) and scan.syntaxUses.getOrDefault(c) == @[dLabel]:
      owned.add(c)
  if owned.len == 0:
    result.notes.add(
      "R2: no constant unique to the definiendum, " &
      "earlier use not checked by tokens"
    )
  for c in consts:
    if c in owned or not scan.audited(c):
      continue
    var others: seq[string]
    for s in scan.syntaxUses.getOrDefault(c):
      if s != dLabel:
        others.add(s)
    if others.len > 0 and consts.len == 1:
      result.fails.add("R2: " & c & " also in syntax " & others.join(", "))
  for c in owned:
    if c in scan.firstUse and scan.firstUse[c].pos < definition.pos:
      result.fails.add(
        "R2: " & c & " used before definition in " & scan.firstUse[c].label
      )
  # R3: no self reference, no forward reference.
  var used: HashSet[string]
  collectLabels(rhs, used)
  if dLabel in used:
    result.fails.add("R3: RHS uses the definiendum " & result.symbol)
  for lab in sorted(used.toSeq):
    let syn = scan.syntax[scan.index[lab]]
    var isAudited = false
    for s in syn.stmt[1 .. ^1]:
      if s notin syn.types and scan.audited(s):
        isAudited = true
    if not isAudited or lab == dLabel:
      continue
    if lab notin defPos:
      result.fails.add(
        "R3: " & lab & " (" & syn.stmt[1 .. ^1].join(" ") &
        ") has no definition"
      )
    elif defPos[lab] > definition.pos:
      result.fails.add("R3: " & lab & " defined later")
  # R4: free variables.
  var info: Info
  let free = analyze(rhs, scan, info)
  if info.unknown.len > 0:
    result.fails.add(
      "R4: unknown binder, cannot decide: " &
      sorted(info.unknown.toSeq).join(", ")
    )
  let bad = sorted((free - lhsVars).toSeq)
  var setFree, other: seq[string]
  for v in bad:
    if v.kind == "setvar":
      setFree.add(v.name)
    else:
      other.add(v.name)
  if setFree.len > 0:
    result.fails.add("R4: free setvar " & setFree.join(" "))
  if other.len > 0:
    result.fails.add("R4: class/wff variable " & other.join(" "))
  if definition.hasHyps:
    result.fails.add("R4: has $e hypotheses")
  # R5: disjointness of dummies.
  var allVars: HashSet[Var]
  occurring(rhs, allVars)
  var dummies: seq[string]
  for v in allVars - lhsVars:
    if v.kind == "setvar":
      dummies.add(v.name)
  dummies.sort()
  let pairs = disjointPairs(definition.disjoint)
  var nested: HashSet[(string, string)]
  for b in info.binders:
    for v in b.scope:
      if v.kind == "setvar" and v.name != b.name:
        nested.incl(pairKey(b.name, v.name))
  var missNested, missSibling: seq[string]
  for i in 0 ..< dummies.len:
    for j in i + 1 ..< dummies.len:
      let
        a = dummies[i]
        b = dummies[j]
      if (a, b) in pairs:
        continue
      if pairKey(a, b) in nested:
        missNested.add(a & "," & b)
      else:
        missSibling.add(a & "," & b)
  let lhsSorted = sorted(lhsVars.toSeq)
  for a in dummies:
    for v in lhsSorted:
      if (a, v.name) notin pairs:
        missNested.add(a & "," & v.name)
  if verbose:
    var nestedText: seq[string]
    for p in nested:
      nestedText.add(p[0] & "," & p[1])
    result.notes.add(
      "dummies " & dummies.join(" ") & "; nested pairs " &
      sorted(nestedText).join(" ")
    )
  if missNested.len > 0:
    result.fails.add("R5: missing $d (nested) " & missNested.join(" "))
  if missSibling.len > 0:
    result.notes.add(
      "R5: missing $d (sibling scopes only) " & missSibling.join(" ")
    )

proc lineOf(
  text: string,
  stop: int,
  newlines: seq[int],
  label: string,
  start: int
): int =
  ## Returns the 1-based line of a statement label after a position.
  let word = label & " $a"
  var pos = start
  while true:
    let hit = text.find(word, pos)
    if hit < 0 or hit + word.len > stop:
      return 0
    var k = hit - 1
    while k >= 0 and text[k] in {' ', '\t'}:
      dec k
    if k < 0 or text[k] == '\n':
      return newlines.lowerBound(hit) + 1
    pos = hit + 1

proc pyRepr(s: string): string =
  ## Quotes a string the way Python prints a plain string value.
  let quote =
    if '\'' in s and '"' notin s:
      "\""
    else:
      "'"
  quote & s.multiReplace(("\\", "\\\\"), (quote, "\\" & quote)) & quote

proc main() =
  ## Reads the arguments, scans the database and prints the report.
  var args = commandLineParams()
  let listBinders = "--binders" in args
  verbose = "-v" in args
  args.keepItIf(it != "--binders" and it != "-v")
  if args.len < 2:
    echo Usage
    quit(2)
  let
    t0 = epochTime()
    path = args[0]
    titles = args[1 .. ^1]
    text = readFile(path)
  var parts: Table[string, tuple[first, last: int]]
  for p in findParts(text):
    parts[p.title] = (p.first, p.last)
  for t in titles:
    if t notin parts:
      quit("no part titled " & pyRepr(t), 1)
  var spans: seq[tuple[first, last: int, title: string]]
  for t in titles:
    spans.add((parts[t].first, parts[t].last, t))
  spans.sort()
  let stop = spans[^1].last
  var ranges: seq[tuple[title: string, first, last: int]]
  for s in spans:
    ranges.add((s.title, s.first, s.last))
  loadBinders()
  let scan = scanText(text, stop, ranges)
  var parser = newParser(scan)
  if listBinders:
    for syn in scan.syntax:
      var hasSet = false
      for v in syn.stmt[1 .. ^1]:
        if syn.types.getOrDefault(v) == "setvar":
          hasSet = true
      if hasSet:
        let mark =
          if syn.label in binders:
            "known"
          else:
            "UNKNOWN"
        echo mark, " ", syn.label, " ", syn.stmt.join(" ")
    return
  var wanted: seq[string]
  for syn in scan.syntax:
    for c in syn.stmt[1 .. ^1]:
      if c notin syn.types and scan.audited(c):
        wanted.add(syn.label)
        break
  var mismatched: seq[string]
  for lab, spec in binders:
    if lab notin scan.index:
      continue
    let syn = scan.syntax[scan.index[lab]]
    var ok = true
    for s, scope in spec:
      if s notin syn.types:
        ok = false
      for a in scope:
        if a notin syn.types:
          ok = false
    if not ok:
      echo "warning: binder table entry ", lab, " does not match `",
        syn.stmt.join(" "), "`, treated as unknown"
      mismatched.add(lab)
  for lab in mismatched:
    binders.del(lab)
  # Map each syntax label to the position of its first definition.
  var defPos: Table[string, int]
  for definition in scan.allDfs:
    let trees = parser.parse(
      scan,
      "wff",
      definition.stmt[1 .. ^1],
      definition.types,
      definition.pos
    )
    if trees.len == 0 or trees[0].label notin ["wceq", "wb"]:
      continue
    let
      lhsA = trees[0].kid("A")
      lhs =
        if lhsA.isNil:
          trees[0].kid("ph")
        else:
          lhsA
    if lhs.label != "$v" and lhs.label notin defPos:
      defPos[lhs.label] = definition.pos
  var newlines: seq[int]
  for k in 0 ..< stop:
    if text[k] == '\n':
      newlines.add(k)
  var
    passed = 0
    failed = 0
    current = ""
  for definition in scan.dfs:
    if definition.part != current:
      current = definition.part
      echo "== ", current
    let (fails, notes, symbol) = check(scan, parser, definition, defPos)
    let status =
      if fails.len > 0:
        "FAIL"
      else:
        "PASS"
    if fails.len > 0:
      inc failed
    else:
      inc passed
    let line = lineOf(
      text,
      stop,
      newlines,
      definition.label,
      parts[definition.part].first
    )
    echo status.alignLeft(4), " ", definition.label.alignLeft(22), " ",
      symbol.alignLeft(14), " line ", line
    for msg in fails:
      echo "       fail: ", msg
    for msg in notes:
      echo "       note: ", msg
  echo "== Other checks"
  for lab in sorted(wanted):
    let syn = scan.syntax[scan.index[lab]]
    if lab notin defPos and syn.stmt[0] == "class":
      echo "note: syntax ", lab, " `", syn.stmt[1 .. ^1].join(" "),
        "` has no df- in the audited parts"
  for a in scan.otherAxioms:
    echo "note: non-df $a |- axiom ", a.label, " in ", a.part
  echo "== Summary: ", passed + failed, " definitions, ", passed, " PASS, ",
    failed, " FAIL (", formatFloat(epochTime() - t0, ffDecimal, 1), " s)"

main()
