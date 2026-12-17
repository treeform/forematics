## Rewrites the proofs of the listed theorems in compressed format.
##
##   nim r -d:release tools/port/compress.nim set.mm label [label ...]
import
  std/os,
  common

if paramCount() < 2:
  quit("usage: compress set.mm label [label ...]")
let count = compressLabels(paramStr(1), commandLineParams()[1 .. ^1])
echo "compressed ", count, " proofs"
