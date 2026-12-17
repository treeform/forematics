## Compresses the listed proofs in a work copy and verifies the database.
##
##   WORK=dir [SRC=base.mm] nim r -d:release tools/port/finish.nim label ...
##
## The work copy is `$WORK/set.mm`. `SRC` is the snapshot it was built from
## and defaults to `mm/set.mm` of the repository.
import
  std/[os, strutils],
  common

let
  labels = commandLineParams()
  work = getEnv("WORK", checkDir() / "work")
  source = getEnv("SRC", repoDir() / "mm" / "set.mm")
  target = work / "set.mm"
if labels.len == 0:
  quit("no labels given")
discard compressLabels(target, labels)
verifyDatabase(target)
echo "forematics ok"
let
  added = readFile(target).countLines() - readFile(source).countLines()
  long = newLongLines(source, target)
echo "added lines: ", added, "  long lines: ", long
if long > 0:
  quit("FAILED: new lines longer than " & $MaxLine & " characters")
echo "ALL CHECKS PASSED for ", labels.len, " theorems"
