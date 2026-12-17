## Prints database assertions, with hypotheses, available at an anchor.
##
##   ANCHOR=label [SRC=base.mm] tools/port/show label1 label2 ...
import
  std/[os, strutils, tables],
  common, provers

let
  source = getEnv("SRC", repoDir() / "mm" / "set.mm")
  lines = readFile(source).split("\n")
  anchor = getEnv("ANCHOR")
  k =
    if anchor.len > 0:
      anchorEnd(lines, anchor)
    else:
      lines.len - 1
var prover: Prover
prover.feed(lines[0 .. k].join("\n"))
for label in commandLineParams():
  if label in prover.asserts:
    echo prover.show(label)
  else:
    echo "MISSING ", label
