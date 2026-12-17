## Checks that every Lean name cited by worksheets is in a source dump.
##
##   tools/port/namecheck all_sources.lean worksheet.json ...
import
  std/[json, os, strutils]

const
  Keywords = ["theorem", "lemma", "alias"]
  After = {' ', '\t', '\n', '(', '[', ':', '{'}

proc declaredAt(source: string, at, length: int): bool =
  ## Tells whether the name at a position is being declared there.
  if at + length < source.len and source[at + length] notin After:
    return false
  var head = source[max(0, at - 40) ..< at]
  if head.endsWith("_root_."):
    head.setLen(head.len - 7)
  head = head.strip(leading = false)
  if head.endsWith("protected"):
    head = head[0 ..< head.len - 9].strip(leading = false)
  for keyword in Keywords:
    if head.endsWith(keyword):
      return true
  false

proc additiveAt(source: string, at, length: int): bool =
  ## Tells whether the name at a position is given by `to_additive`.
  if at == 0 or source[at - 1] notin Whitespace:
    return false
  if at + length < source.len and
    source[at + length] notin {' ', '\t', '\n', ',', ']'}:
      return false
  let open = source.rfind("to_additive", 0, at)
  open >= 0 and source.find(']', open, at) < 0

proc cited(source, name: string): bool =
  ## Tells whether a source dump declares the given name.
  var at = source.find(name)
  while at >= 0:
    if declaredAt(source, at, name.len) or additiveAt(source, at, name.len):
      return true
    at = source.find(name, at + 1)
  false

if paramCount() < 2:
  quit("usage: namecheck all_sources.lean worksheet.json ...")
let source = readFile(paramStr(1))
var missing: seq[string]
for path in commandLineParams()[1 .. ^1]:
  let theorems = parseFile(path)["theorems"]
  for theorem in theorems:
    let
      label = theorem["label"].getStr()
      lean = theorem{"lean"}.getStr()
    if lean.len == 0:
      echo "helper (no Lean claim): ", label
      continue
    let
      name = lean.replace("__", "_").replace("<HTML>&#8320;</HTML>", "₀")
      short = name.split('.')[^1]
    if not cited(source, name) and not cited(source, short):
      missing.add(label & " " & name)
  echo path, " ", theorems.len, " theorems"
echo "missing: ", missing
