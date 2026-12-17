## Expands worksheets into full Metamath proofs by parsing and matching.
import
  std/[sets, strutils, tables],
  common

const
  SyntaxKinds = ["wff", "class", "setvar"]

type
  Hyp* = object
    floating*: bool
    label*: string
    symbols*: seq[string]

  Assertion* = object
    hyps*: seq[Hyp]
    statement*: seq[string]

  Tree* = ref object
    ## A syntax tree: a syntax axiom with its arguments, or a variable.
    label*: string
    kids*: Table[string, Tree]

  VarMap* = Table[string, tuple[label: string, kind: string]]

  Step* = object
    name*, reference*: string
    hyps*: seq[string]
    formula*: string

  Theorem* = object
    label*, lean*, module*, text*, conclusion*, dv*: string
    hyps*: seq[tuple[name: string, statement: string]]
    steps*: seq[Step]
    dvLines*: seq[string]

  Prover* = object
    ## The statements read so far, indexed for parsing.
    constants, variables: HashSet[string]
    asserts*: Table[string, Assertion]
    byFirst: Table[string, seq[string]]
    byVar: Table[string, seq[string]]
    globals*: VarMap
    varOf: Table[string, string]
    frames: seq[seq[Hyp]]
    label: string

  Parser = object
    tokens: seq[string]
    varMap: VarMap
    memo: Table[string, seq[tuple[next: int, tree: Tree]]]

proc `==`*(a, b: Tree): bool =
  ## Compares two syntax trees by structure.
  if a.isNil or b.isNil:
    return a.isNil and b.isNil
  if a.label != b.label or a.kids.len != b.kids.len:
    return false
  for name, kid in a.kids:
    if name notin b.kids or not (kid == b.kids.getOrDefault(name)):
      return false
  true

proc stripComments(text: string): string =
  ## Replaces every comment of a database text by a space.
  var pos = 0
  while true:
    let open = text.find("$(", pos)
    if open < 0:
      result.add(text[pos .. ^1])
      return
    result.add(text[pos ..< open])
    result.add(' ')
    let close = text.find("$)", open)
    if close < 0:
      return
    pos = close + 2

proc feed*(prover: var Prover, text: string) =
  ## Reads more database text and records its statements.
  if prover.frames.len == 0:
    prover.frames.add(newSeq[Hyp]())
  let tokens = stripComments(text).splitWhitespace()
  var i = 0
  while i < tokens.len:
    let token = tokens[i]
    case token
    of "${":
      prover.frames.add(newSeq[Hyp]())
    of "$}":
      discard prover.frames.pop()
    of "$c", "$v", "$d":
      var j = i + 1
      while tokens[j] != "$.":
        if token == "$c":
          prover.constants.incl(tokens[j])
        elif token == "$v":
          prover.variables.incl(tokens[j])
        inc j
      i = j
    of "$f", "$e":
      var
        j = i + 1
        hyp = Hyp(floating: token == "$f", label: prover.label)
      while tokens[j] != "$.":
        hyp.symbols.add(tokens[j])
        inc j
      prover.frames[^1].add(hyp)
      if prover.frames.len == 1 and hyp.floating:
        prover.globals[hyp.symbols[1]] = (hyp.label, hyp.symbols[0])
        prover.varOf[hyp.label] = hyp.symbols[1]
      i = j
    of "$a", "$p":
      var
        j = i + 1
        statement: seq[string]
      while tokens[j] != "$." and tokens[j] != "$=":
        statement.add(tokens[j])
        inc j
      while tokens[j] != "$.":
        inc j
      var used: HashSet[string]
      for s in statement:
        if s in prover.variables:
          used.incl(s)
      for frame in prover.frames:
        for hyp in frame:
          if not hyp.floating:
            for s in hyp.symbols:
              if s in prover.variables:
                used.incl(s)
      var assertion = Assertion(statement: statement)
      for frame in prover.frames:
        for hyp in frame:
          if not hyp.floating or hyp.symbols[1] in used:
            assertion.hyps.add(hyp)
            if hyp.floating:
              prover.varOf[hyp.label] = hyp.symbols[1]
      prover.asserts[prover.label] = assertion
      var onlyFloating = true
      for hyp in assertion.hyps:
        if not hyp.floating:
          onlyFloating = false
      if token == "$a" and statement[0] in SyntaxKinds and onlyFloating:
        var kindOfFirst = ""
        for hyp in assertion.hyps:
          if hyp.symbols[1] == statement[1]:
            kindOfFirst = hyp.symbols[0]
        if kindOfFirst.len > 0:
          prover.byVar.mgetOrPut(statement[0], @[]).add(prover.label)
        else:
          prover.byFirst.mgetOrPut(
            statement[0] & " " & statement[1], @[]
          ).add(prover.label)
      i = j
    else:
      prover.label = token
    inc i

proc typesOf(assertion: Assertion): Table[string, string] =
  ## Maps each variable of an assertion's floating hypotheses to its kind.
  for hyp in assertion.hyps:
    if hyp.floating:
      result[hyp.symbols[1]] = hyp.symbols[0]

proc parseAt(
  prover: Prover,
  parser: var Parser,
  kind: string,
  start: int
): seq[tuple[next: int, tree: Tree]] {.raises: [].}

proc parseSeq(
  prover: Prover,
  parser: var Parser,
  pattern: seq[string],
  p, start: int,
  types: Table[string, string]
): seq[tuple[next: int, kids: Table[string, Tree]]] {.raises: [].} =
  ## Matches the rest of a syntax pattern against the tokens.
  if p == pattern.len:
    return @[(start, initTable[string, Tree]())]
  let symbol = pattern[p]
  if symbol in types:
    let kind = types.getOrDefault(symbol)
    for (next, tree) in prover.parseAt(parser, kind, start):
      for (last, kids) in prover.parseSeq(parser, pattern, p + 1, next, types):
        var merged = kids
        merged[symbol] = tree
        result.add((last, merged))
  elif start < parser.tokens.len and parser.tokens[start] == symbol:
    result = prover.parseSeq(parser, pattern, p + 1, start + 1, types)

proc parseAt(
  prover: Prover,
  parser: var Parser,
  kind: string,
  start: int
): seq[tuple[next: int, tree: Tree]] {.raises: [].} =
  ## Lists every parse of the given kind that starts at a position.
  let key = kind & " " & $start
  if key in parser.memo:
    return parser.memo.getOrDefault(key)
  parser.memo[key] = @[]
  if start < parser.tokens.len:
    let token = parser.tokens[start]
    if token in parser.varMap and
      parser.varMap.getOrDefault(token).kind == kind:
        result.add(
          (start + 1, Tree(label: parser.varMap.getOrDefault(token).label))
        )
    var candidates = prover.byFirst.getOrDefault(kind & " " & token)
    candidates.add(prover.byVar.getOrDefault(kind))
    for label in candidates:
      let
        assertion = prover.asserts.getOrDefault(label)
        types = typesOf(assertion)
      for (next, kids) in prover.parseSeq(
        parser, assertion.statement[1 .. ^1], 0, start, types
      ):
        result.add((next, Tree(label: label, kids: kids)))
  parser.memo[key] = result

proc parse*(
  prover: Prover,
  kind: string,
  tokens: seq[string],
  varMap: VarMap
): Tree {.raises: [PortError].} =
  ## Parses tokens as one expression of the given kind.
  var parser = Parser(tokens: tokens, varMap: varMap)
  for (next, tree) in prover.parseAt(parser, kind, 0):
    if next == tokens.len:
      return tree
  fail("Cannot parse " & kind & ": " & tokens.join(" "))

proc render*(prover: Prover, tree: Tree): seq[string] =
  ## Turns a syntax tree back into tokens.
  if tree.label notin prover.asserts:
    return @[prover.varOf.getOrDefault(tree.label)]
  for symbol in prover.asserts.getOrDefault(tree.label).statement[1 .. ^1]:
    if symbol in tree.kids:
      result.add(prover.render(tree.kids.getOrDefault(symbol)))
    else:
      result.add(symbol)

proc rpn(prover: Prover, tree: Tree): seq[string] =
  ## Returns the syntax proof of a tree.
  if tree.label notin prover.asserts:
    return @[tree.label]
  for hyp in prover.asserts.getOrDefault(tree.label).hyps:
    result.add(prover.rpn(tree.kids.getOrDefault(hyp.symbols[1])))
  result.add(tree.label)

proc match(
  prover: Prover,
  pattern, tree: Tree,
  bound: var Table[string, Tree]
): bool =
  ## Matches a pattern tree against a concrete tree.
  if pattern.label notin prover.asserts:
    let variable = prover.varOf.getOrDefault(pattern.label)
    if variable in bound:
      return bound.getOrDefault(variable) == tree
    bound[variable] = tree
    return true
  if pattern.label != tree.label:
    return false
  for name, kid in pattern.kids:
    if not prover.match(kid, tree.kids.getOrDefault(name), bound):
      return false
  true

proc instantiate(
  prover: Prover,
  pattern: Tree,
  bound: Table[string, Tree]
): Tree =
  ## Substitutes bindings into a pattern tree.
  if pattern.label notin prover.asserts:
    return bound.getOrDefault(prover.varOf.getOrDefault(pattern.label))
  result = Tree(label: pattern.label)
  for name, kid in pattern.kids:
    result.kids[name] = prover.instantiate(kid, bound)

proc show*(prover: Prover, label: string): string =
  ## Describes an assertion with its essential hypotheses.
  let assertion = prover.asserts.getOrDefault(label)
  for hyp in assertion.hyps:
    if not hyp.floating:
      result.add("    " & hyp.label & " " & hyp.symbols.join(" ") & "\n")
  result.add(label & " : " & assertion.statement.join(" "))

proc prove*(
  prover: Prover,
  theorem: Theorem,
  verbose = false
): seq[string] {.raises: [PortError].} =
  ## Expands a worksheet theorem into a full proof label list.
  var
    done: Table[string, tuple[tree: Tree, proof: seq[string]]]
    last = ""
  for (name, statement) in theorem.hyps:
    let tokens = statement.splitWhitespace()
    done[name] = (
      prover.parse("wff", tokens[1 .. ^1], prover.globals), @[name]
    )
  for step in theorem.steps:
    if step.reference notin prover.asserts:
      fail(step.name & ": unknown label " & step.reference)
    let assertion = prover.asserts.getOrDefault(step.reference)
    var
      localMap: VarMap
      essential: seq[Hyp]
    for hyp in assertion.hyps:
      if hyp.floating:
        localMap[hyp.symbols[1]] = (hyp.label, hyp.symbols[0])
      else:
        essential.add(hyp)
    if essential.len != step.hyps.len:
      fail(
        step.name & ": " & step.reference & " needs " & $essential.len &
        " hyps"
      )
    var bound: Table[string, Tree]
    for i, hyp in essential:
      let reference = step.hyps[i]
      if reference notin done:
        fail(step.name & ": unknown step " & reference)
      let pattern = prover.parse("wff", hyp.symbols[1 .. ^1], localMap)
      if not prover.match(pattern, done.getOrDefault(reference).tree, bound):
        fail(
          step.name & ": " & step.reference & " hyp " & hyp.label & " `" &
          hyp.symbols.join(" ") & "` does not match " & reference & " `" &
          prover.render(done.getOrDefault(reference).tree).join(" ") & "`"
        )
    let pattern = prover.parse("wff", assertion.statement[1 .. ^1], localMap)
    var want: Tree
    if step.formula.len > 0:
      want = prover.parse(
        "wff", step.formula.splitWhitespace()[1 .. ^1], prover.globals
      )
      if not prover.match(pattern, want, bound):
        fail(
          step.name & ": " & step.reference & " `" &
          assertion.statement.join(" ") & "` does not match `" &
          step.formula & "`"
        )
    var missing: seq[string]
    for hyp in assertion.hyps:
      if hyp.floating and hyp.symbols[1] notin bound:
        missing.add(hyp.symbols[1])
    if missing.len > 0:
      fail(step.name & ": " & step.reference & " unbound " & $missing)
    let tree = prover.instantiate(pattern, bound)
    if step.formula.len > 0 and not (tree == want):
      fail(step.name & ": got `" & prover.render(tree).join(" ") & "`")
    var
      proof: seq[string]
      next = 0
    for hyp in assertion.hyps:
      if hyp.floating:
        proof.add(prover.rpn(bound.getOrDefault(hyp.symbols[1])))
      else:
        proof.add(done.getOrDefault(step.hyps[next]).proof)
        inc next
    proof.add(step.reference)
    done[step.name] = (tree, proof)
    last = step.name
    if verbose:
      echo "   ", step.name, " ", step.reference, " |- ",
        prover.render(tree).join(" ")
  if last.len == 0:
    fail(theorem.label & ": no steps")
  let
    got = "|- " & prover.render(done.getOrDefault(last).tree).join(" ")
    want = theorem.conclusion.splitWhitespace().join(" ")
  if got != want:
    fail("qed mismatch: " & got)
  done.getOrDefault(last).proof
