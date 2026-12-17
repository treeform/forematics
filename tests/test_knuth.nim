## Check the TAOCP chapter using the proof steps verified by Forematics.
import std/[os, tables]
import ../src/[forematics, explorermodel]

const
  zfc = ["ax-ext", "ax-rep", "ax-pow", "ax-un", "ax-reg", "ax-inf", "ax-ac"]
  logic = ["ax-mp", "ax-gen", "ax-1", "ax-2", "ax-3", "ax-4", "ax-5", "ax-6",
           "ax-7", "ax-8", "ax-9", "ax-10", "ax-11", "ax-12", "ax-13"]

type Dependencies = object
  used: set[0..zfc.high]
  extra: string

var
  deps: Table[string, Dependencies]
  inChapter = false
  chapterAxioms: set[0..zfc.high]
  chapterCount, total: int

proc inspect(a: Assertion, steps: seq[ProofStep]) =
  for heading in a.headings:
    if heading.level <= 2:
      inChapter = heading.title == "The Art of Computer Programming"

  var d: Dependencies
  if a.kind == "Axiom" and a.label notin logic:
    let index = zfc.find(a.label)
    if index < 0:
      d.extra = a.label
    else:
      d.used.incl(index)
  elif a.kind == "Theorem":
    inc total
    # Every assertion referenced in the trace has already been checked.
    for step in steps:
      let parent = deps.getOrDefault(step.label)
      d.used = d.used + parent.used
      if parent.extra.len != 0:
        d.extra = parent.extra
  deps[a.label] = d

  if inChapter:
    doAssert a.kind == "Theorem", "Expected a proved statement at " & a.label
    doAssert d.extra.len == 0, a.label & " depends on " & d.extra
    chapterAxioms = chapterAxioms + d.used
    inc chapterCount

let database = if paramCount() == 0: "mm/set.mm" else: paramStr(1)
readCorpus(database, inspect)
doAssert chapterCount > 0, "Missing TAOCP chapter"
echo "Verified ", total, " proofs, including ", chapterCount, " TAOCP proofs"
for index in chapterAxioms:
  echo zfc[index]
