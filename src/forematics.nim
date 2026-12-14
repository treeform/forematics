## Metamath Proof verifier written in Nim

import sets, strformat, strutils, tables
import proofdigits

proc error(msg: string) =
  raise newException(ValueError, msg)

type
  Symbol = uint32

  Tokens = ref object
    index: int
    text: string

  Frame = ref object
    consts: HashSet[Symbol]
    vars: HashSet[Symbol]
    distinctVars: HashSet[(Symbol, Symbol)]
    typedVars: HashSet[Symbol]
    hypotheses: seq[Symbol]

  Label = ref object
    kind: Symbol
    stat: seq[Symbol]
    hypotheses: seq[Symbol]  # Mandatory hypotheses in declaration order.
    distinctVars: HashSet[(Symbol, Symbol)]
    active: bool

  Verifier = ref object
    stack: seq[Frame]
    labels: Table[Symbol, Label]
    variableTypes: Table[Symbol, Symbol]  # All declared variables, including inactive ones.
    onlyLabel: Symbol
    beginLabel: Symbol
    began: bool
    stopLabel: Symbol

var
  symbolMapping: Table[string, Symbol]
  symbolMappingRev: Table[Symbol, string]

# common symbols
const
  None = 0.Symbol
  A_SYM = 1.Symbol # $a
  F_SYM = 2.Symbol # $f
  P_SYM = 3.Symbol # $p
  D_SYM = 4.Symbol # $d
  E_SYM = 5.Symbol # $e
  V_SYM = 6.Symbol # $v
  C_SYM = 7.Symbol # $c

  EQ_SYM = 8.Symbol
  DOT_SYM = 9.Symbol
  OPEN_CRB_SYM = 10.Symbol
  CLOSE_CRB_SYM = 11.Symbol
  OPEN_PR_SYM = 12.Symbol
  CLOSE_PR_SYM = 13.Symbol
  OPEN_DPR_SYM = 14.Symbol
  CLOSE_DPR_SYM = 15.Symbol

proc `$`(s: Symbol): string =
  symbolMappingRev[s]

proc sym(s: string): Symbol =
  if s in symbolMapping:
    return symbolMapping[s]
  when sizeof(int) > sizeof(Symbol):
    if symbolMapping.len > int(high(Symbol)):
      error("Too many distinct Metamath tokens")
  result = symbolMapping.len.Symbol
  symbolMapping[s] = result
  symbolMappingRev[result] = s

proc newVerifier(): Verifier =
  result = Verifier()
  doAssert sym("") == None # Create None symbol
  doAssert sym("$a") == A_SYM
  doAssert sym("$f") == F_SYM
  doAssert sym("$p") == P_SYM
  doAssert sym("$d") == D_SYM
  doAssert sym("$e") == E_SYM
  doAssert sym("$v") == V_SYM
  doAssert sym("$c") == C_SYM

  doAssert sym("$=") == EQ_SYM
  doAssert sym("$.") == DOT_SYM

  doAssert sym("${") == OPEN_CRB_SYM
  doAssert sym("$}") == CLOSE_CRB_SYM
  doAssert sym("(") == OPEN_PR_SYM
  doAssert sym(")") == CLOSE_PR_SYM

  doAssert sym("$(") == OPEN_DPR_SYM
  doAssert sym("$)") == CLOSE_DPR_SYM

proc newTokens(fileName: string): Tokens =
  result = Tokens()
  result.text = readFile(fileName)
  for i, ch in result.text:
    if ch notin {' '..'~', '\t', '\n', '\r', '\f'}:
      error("Invalid Metamath source character at byte " & $i)

proc eatWhitespace(tokens: Tokens) =
  while tokens.index < tokens.text.len and
    tokens.text[tokens.index] in Whitespace:
    inc tokens.index

proc read(tokens: Tokens): Symbol =
  if tokens.index >= tokens.text.len:
    return None
  let start = tokens.index
  while tokens.index < tokens.text.len and
    tokens.text[tokens.index] notin Whitespace:
    inc tokens.index
  let token = tokens.text[start ..< tokens.index]
  if '$' in token and (token.len != 2 or token[0] != '$' or
      token[1] notin {'{', '}', 'c', 'v', 'f', 'd', 'a', 'e', 'p', '.', '='}):
    error("Invalid or unsupported Metamath token: " & token)
  return sym(token)

proc readc(tokens: Tokens): Symbol =
  tokens.eatWhitespace()
  while tokens.text.len - tokens.index >= 2 and
      tokens.text[tokens.index] == '$' and tokens.text[tokens.index + 1] == '(':
    let start = tokens.index + 2
    if start < tokens.text.len and tokens.text[start] notin Whitespace:
      error("Expected whitespace after $(")
    let finish = tokens.text.find("$)", start)
    if finish < 0:
      error("Unterminated Metamath comment")
    if tokens.text.find("$(", start, finish) >= 0:
      error("Nested Metamath comment")
    if tokens.text[finish - 1] notin Whitespace or
        (finish + 2 < tokens.text.len and tokens.text[finish + 2] notin Whitespace):
      error("Expected whitespace around $)")
    tokens.index = finish + 2
    tokens.eatWhitespace()
  result = tokens.read()

proc readStat(tokens: Tokens): seq[Symbol] =
  var token = tokens.readc()
  while token != DOT_SYM:
    if token == None: error("Missing $. at end of statement")
    result.add(token)
    token = tokens.readc()

proc push(stack: var seq[Frame]) =
  stack.add(Frame())

proc lookupConst(stack: var seq[Frame], token: Symbol): bool =
  token in stack[0].consts

proc lookupVar(stack: var seq[Frame], token: Symbol): bool =
  for i in countdown(stack.len - 1, 0):
    if token in stack[i].vars:
      return true

proc declareSymbols(verifier: Verifier, kind: Symbol, symbols: seq[Symbol]) =
  if symbols.len == 0:
    error("Empty " & $kind & " declaration")
  if kind == C_SYM and verifier.stack.len != 1:
    error("$c is only allowed in the outermost scope")
  for token in symbols:
    if '$' in $token or token in verifier.labels:
      error("Invalid math symbol: " & $token)
    if verifier.stack.lookupConst(token):
      error("Constant already declared: " & $token)
    if kind == C_SYM:
      if token in verifier.variableTypes:
        error("Cannot declare a variable as a constant: " & $token)
      verifier.stack[0].consts.incl(token)
    else:
      if verifier.stack.lookupVar(token):
        error("Variable is already active: " & $token)
      if token notin verifier.variableTypes:
        verifier.variableTypes[token] = None
      verifier.stack[^1].vars.incl(token)

proc hasActiveType(verifier: Verifier, variable: Symbol): bool =
  for frame in verifier.stack:
    if variable in frame.typedVars: return true

proc checkExpression(verifier: Verifier, stat: seq[Symbol]) =
  if stat.len == 0 or not verifier.stack.lookupConst(stat[0]):
    error("Expected an active constant as the expression typecode")
  for i in 1 ..< stat.len:
    if not verifier.stack.lookupConst(stat[i]) and not verifier.hasActiveType(stat[i]):
      error("Expected an active constant or a variable with an active $f: " & $stat[i])

proc lookupDistinctVars(stack: seq[Frame], x, y: Symbol): bool =
  for i in countdown(stack.high, 0):
    if (min(x, y), max(x, y)) in stack[i].distinctVars:
      return true

proc addHypothesis(verifier: Verifier, kind, label: Symbol, stat: seq[Symbol]) =
  if kind == F_SYM:
    if stat.len != 2 or not verifier.stack.lookupVar(stat[1]) or
        not verifier.stack.lookupConst(stat[0]):
      error("Invalid $f hypothesis: " & $label)
    if verifier.hasActiveType(stat[1]):
      error("Duplicate active $f hypothesis for " & $stat[1])
    let previousType = verifier.variableTypes[stat[1]]
    if previousType != None and previousType != stat[0]:
      error("Conflicting variable typecodes for " & $stat[1])
    verifier.variableTypes[stat[1]] = stat[0]
    verifier.stack[^1].typedVars.incl(stat[1])
  else:
    verifier.checkExpression(stat)
  verifier.stack[^1].hypotheses.add(label)
  verifier.labels[label] = Label(kind: kind, stat: stat, active: true)

proc add_d(stack: var seq[Frame], stat: seq[Symbol]) =
  if stat.len < 2: error("$d requires at least two variables")
  var previous: HashSet[Symbol]
  for x in stat:
    if not stack.lookupVar(x) or x in previous:
      error("$d requires distinct active variables: " & $x)
    for y in previous:
      stack[^1].distinctVars.incl((min(x, y), max(x, y)))
    previous.incl(x)

proc makeAssertion(verifier: Verifier, kind: Symbol, stat: seq[Symbol]): Label =
  verifier.checkExpression(stat)
  result = Label(kind: kind, stat: stat, active: true)
  var mandatoryVars: HashSet[Symbol]
  for token in stat:
    if verifier.stack.lookupVar(token):
      mandatoryVars.incl(token)
  for frame in verifier.stack:
    for name in frame.hypotheses:
      let hyp = verifier.labels[name]
      if hyp.kind == E_SYM:
        for token in hyp.stat:
          if verifier.stack.lookupVar(token):
            mandatoryVars.incl(token)

  for frame in verifier.stack:
    for name in frame.hypotheses:
      let hyp = verifier.labels[name]
      if hyp.kind == E_SYM or hyp.stat[1] in mandatoryVars:
        result.hypotheses.add(name)
    for pair in frame.distinctVars:
      if pair[0] in mandatoryVars and pair[1] in mandatoryVars:
        result.distinctVars.incl(pair)

type
  Operation = enum applyLabel, saveResult, reuseResult
  Instruction = object
    op: Operation
    label: Symbol
    savedIndex: int

proc proofLabel(verifier: Verifier, name: Symbol): Label =
  result = verifier.labels.getOrDefault(name)
  if result == nil or not result.active:
    error("Unknown or inactive proof label: " & $name)

iterator instructions(verifier: Verifier, assertion: Label, proof: seq[Symbol]): Instruction =
  if proof.len == 0:
    error("Empty proof")
  if proof[0] != OPEN_PR_SYM:
    for name in proof:
      yield Instruction(op: applyLabel, label: name)
  else:
    let close = proof.find(CLOSE_PR_SYM)
    if close < 0:
      error("Missing ) in compressed proof")
    var labels = assertion.hypotheses
    for i in 1 ..< close:
      let name = proof[i]
      let rule = verifier.proofLabel(name)
      if rule.kind in [F_SYM, E_SYM] and name in assertion.hypotheses:
        error("Mandatory hypothesis in compressed proof label list: " & $name)
      labels.add(name)
    var index = 0
    for i in close + 1 ..< proof.len:
      for ch in $proof[i]:
        # A compressed index ends with a base-20 digit after any base-5 digits.
        case ch
        of 'A' .. 'T':
          index = appendProofDigit(index, 20, ord(ch) - ord('A'))
          if index < labels.len:
            yield Instruction(op: applyLabel, label: labels[index])
          else:
            yield Instruction(op: reuseResult, savedIndex: index - labels.len)
          index = 0
        of 'U' .. 'Y':
          index = appendProofDigit(index, 5, ord(ch) - ord('U') + 1)
        of 'Z':
          if index != 0: error("Incomplete proof index before Z")
          yield Instruction(op: saveResult)
        else:
          error("Unexpected compressed proof character: " & $ch)
    if index != 0:
      error("Incomplete compressed proof index")

proc applySubst(stat: seq[Symbol], subst: Table[Symbol, seq[Symbol]]): seq[Symbol] =
  for token in stat:
    if token in subst: result.add(subst[token])
    else: result.add(token)

proc findVars(verifier: Verifier, stat: seq[Symbol]): seq[Symbol] =
  for x in stat:
    if x notin result and verifier.stack.lookupVar(x):
      result.add(x)

proc applyAssertion(verifier: Verifier, rule: Label, stack: var seq[seq[Symbol]]): seq[Symbol] =
  let start = stack.len - rule.hypotheses.len
  if start < 0: error("Proof stack underflow")
  var subst: Table[Symbol, seq[Symbol]]
  for i, name in rule.hypotheses:
    let hyp = verifier.labels[name]
    let entry = stack[start + i]
    if hyp.kind == F_SYM:
      if entry[0] != hyp.stat[0]:
        error("Type mismatch for " & $name)
      subst[hyp.stat[1]] = entry[1 .. ^1]
  for i, name in rule.hypotheses:
    let hyp = verifier.labels[name]
    if hyp.kind == E_SYM and stack[start + i] != applySubst(hyp.stat, subst):
      error("Proof stack entry does not match hypothesis " & $name)

  for (x, y) in rule.distinctVars:
    let xs = verifier.findVars(subst[x])
    let ys = verifier.findVars(subst[y])
    for a in xs:
      for b in ys:
        if a == b or not verifier.stack.lookupDistinctVars(a, b):
          error(&"Disjoint variable violation: {a}, {b}")

  stack.setLen(start)
  result = applySubst(rule.stat, subst)

proc verify(verifier: Verifier, name: Symbol, assertion: Label,
            proof: seq[Symbol]) =
  echo "Verifying ", name
  var stack, saved: seq[seq[Symbol]]
  for instruction in verifier.instructions(assertion, proof):
    case instruction.op
    of saveResult:
      if stack.len == 0: error("Saving from an empty proof stack")
      saved.add(stack[^1])
    of reuseResult:
      if instruction.savedIndex >= saved.len:
        error("Invalid saved proof reference")
      stack.add(saved[instruction.savedIndex])
    of applyLabel:
      let rule = verifier.proofLabel(instruction.label)
      if rule.kind in [A_SYM, P_SYM]:
        let expression = verifier.applyAssertion(rule, stack)
        stack.add(expression)
      else:
        stack.add(rule.stat)

  if stack.len != 1 or stack[0] != assertion.stat:
    error("Final proof stack does not match the assertion " & $name)

proc read(verifier: Verifier, tokens: Tokens) =
  verifier.stack.push()
  var
    label = None
    token = tokens.readc()
  while token != None and token != CLOSE_CRB_SYM:
    if label != None and token notin [F_SYM, E_SYM, A_SYM, P_SYM]:
      error("Expected a hypothesis or assertion after label " & $label)
    if token in [C_SYM, V_SYM]:
      verifier.declareSymbols(token, tokens.readStat())

    elif token in [F_SYM, E_SYM, A_SYM, P_SYM]:
      if label == None: error($token & " must have a label")
      if label == verifier.stopLabel: quit(0)
      var stat = tokens.readStat()
      if token in [F_SYM, E_SYM]:
        verifier.addHypothesis(token, label, stat)
      else:
        var proof: seq[Symbol]
        if token == P_SYM:
          let proofStart = stat.find(EQ_SYM)
          if proofStart < 0: error("$p must contain a proof after $=")
          proof = stat[proofStart + 1 .. ^1]
          stat.setLen(proofStart)
        let rule = verifier.makeAssertion(token, stat)
        if label == verifier.beginLabel:
          verifier.began = true
        if token == P_SYM and
            (verifier.onlyLabel == None or label == verifier.onlyLabel) and
            (verifier.beginLabel == None or verifier.began):
          verifier.verify(label, rule, proof)
        verifier.labels[label] = rule
      label = None

    elif token == D_SYM:
      verifier.stack.add_d(tokens.readStat())

    elif token == OPEN_CRB_SYM:
      verifier.read(tokens)

    elif ($token)[0] != '$':
      if not ($token).allCharsInSet(Letters + Digits + {'-', '_', '.'}):
        error("Invalid statement label: " & $token)
      if token in verifier.labels: error("Duplicate label: " & $token)
      if token in verifier.variableTypes or verifier.stack.lookupConst(token):
        error("Label already declared as a math symbol: " & $token)
      label = token

    else:
      error("token: " & $token)

    token = tokens.readc()

  if label != None: error("Expected a hypothesis or assertion after label " & $label)
  if token == None and verifier.stack.len > 1:
    error("Unclosed Metamath block")
  if token == CLOSE_CRB_SYM and verifier.stack.len == 1:
    error("Unexpected block terminator")
  for name in verifier.stack.pop().hypotheses:
    verifier.labels[name].active = false

when isMainModule:
  import os

  const usage = "Usage: forematics DATABASE.mm [label | first-label stop-before-label]"

  try:
    if paramCount() == 1 and paramStr(1) in ["-h", "--help"]:
      quit(usage, QuitSuccess)
    if paramCount() notin 1 .. 3:
      quit(usage, QuitFailure)
    let tokens = newTokens(paramStr(1))
    let verifier = newVerifier()
    if paramCount() == 2:
      verifier.onlyLabel = paramStr(2).sym
    elif paramCount() == 3:
      verifier.beginLabel = paramStr(2).sym
      verifier.stopLabel = paramStr(3).sym
    verifier.read(tokens)
  except CatchableError as e:
    quit("forematics: " & e.msg, QuitFailure)
