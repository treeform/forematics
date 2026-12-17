version     = "0.0.1"
author      = "Andre von Houck"
description = "Metamath verifier"
license     = "MIT"

srcDir = "src"
bin = @["forematics"]

requires "nim >= 1.2.2"

task tree, "Build the offline Tree of Mathematics and its proof pages":
  exec "nim c -d:release --outdir:tmp -r src/forematics.nim explore mm/set.mm tmp/explorer"
  echo "Open tmp/explorer/tree.html in a browser."

task porttools, "Build the porting tools next to their sources":
  for tool in ["build", "show", "compress", "finish", "merge", "defs", "namecheck", "defcheck"]:
    exec "nim c -d:release --hints:off tools/port/" & tool & ".nim"
