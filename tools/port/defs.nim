## Coordinator's step for definitions: applies a generator to `mm/set.mm`.
##
##   tools/port/defs new.mm "message"
##
## `new.mm` is the current database with definitions inserted. The result
## must keep every existing line in order, pass the Nim verifier and the
## definition checker, and is then committed. All inside the merge lock.
import
  std/[os, strutils],
  common

const
  Trailer = "\n\nCo-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>"
  Parts = [
    "FIRST-ORDER ARITHMETIC AND INCOMPLETENESS",
    "INCOMPLETENESS OF ARITHMETIC"
  ]

proc keepsLines(oldPath, newPath: string): bool =
  ## Tells whether the new file contains the old lines in the same order.
  let
    old = readFile(oldPath).split("\n")
    fresh = readFile(newPath).split("\n")
  var i = 0
  for line in fresh:
    if i < old.len and line == old[i]:
      inc i
  i == old.len

proc apply(target, message: string) =
  ## Checks a database with new definitions and commits it.
  let database = repoDir() / "mm" / "set.mm"
  if not keepsLines(database, target):
    fail("The new database removed or reordered existing lines")
  verifyDatabase(target)
  var command = quoteShell(repoDir() / "tools" / "port" / "defcheck") &
    " " & quoteShell(target)
  for part in Parts:
    command.add(" " & quoteShell(part))
  let report = run(command)
  if " 0 FAIL" notin report:
    fail("The definition checker reported failures:\n" & report)
  copyFile(target, database)
  discard run(
    "cd " & quoteShell(repoDir()) & " && git add mm/set.mm && " &
    "git commit -q -m " & quoteShell(message & Trailer)
  )
  echo "definitions applied and committed"

if paramCount() != 2:
  quit("usage: defs new.mm message")
lockMerges()
try:
  apply(paramStr(1), paramStr(2))
finally:
  unlockMerges()
