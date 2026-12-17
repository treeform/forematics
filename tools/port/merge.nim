## Coordinator's merge step: adds a worker's theorems to `mm/set.mm`.
##
##   tools/port/merge build anchor worksheet.json "message"
##   tools/port/merge built anchor workdir "message"
##
## `build` expands the worksheet against the current database.
## `built` takes the block that a work folder's `set.mm` adds to its
## `base.mm`, for batches whose proofs are already there. Both run inside
## the merge lock, verify the whole result and commit it.
import
  std/[os, strutils],
  common

const
  Trailer = "\n\nCo-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>"

proc buildBlock(anchor, sheet, target: string): seq[string] =
  ## Expands a worksheet into a new database and lists its labels.
  let blocks = run(
    "WORK=" & quoteShell(target.parentDir) & " " &
    quoteShell(repoDir() / "tools" / "port" / "build") & " " &
    quoteShell(anchor) & " " & quoteShell(sheet) & " 2>/dev/null"
  )
  theoremLabels(blocks)

proc spliceBlock(anchor, workDir, target: string): seq[string] =
  ## Puts a work folder's added block after the anchor of the database.
  let
    base = readFile(workDir / "base.mm").split("\n")
    built = readFile(workDir / "set.mm").split("\n")
    k = anchorEnd(base, anchor)
    n = built.len - base.len
  if n <= 0 or built[0 .. k] != base[0 .. k] or
    built[k + 1 + n .. ^1] != base[k + 1 .. ^1]:
      fail("The work copy is not its base with one block after the anchor")
  let
    added = built[k + 1 .. k + n]
    current = readFile(repoDir() / "mm" / "set.mm").split("\n")
    j = anchorEnd(current, anchor)
  writeFile(
    target,
    (current[0 .. j] & added & current[j + 1 .. ^1]).join("\n")
  )
  theoremLabels(added.join("\n"))

proc merge(mode: string, args: seq[string]) =
  ## Builds or splices, compresses, verifies and commits one batch.
  let
    work = checkDir() / "merge"
    target = work / "set.mm"
    database = repoDir() / "mm" / "set.mm"
    message = args[^1]
  createDir(work)
  let labels =
    case mode
    of "build":
      buildBlock(args[0], args[1], target)
    of "built":
      spliceBlock(args[0], args[1], target)
    else:
      fail("Unknown mode " & mode)
      @[]
  if labels.len == 0:
    fail("The batch has no theorems")
  discard compressLabels(target, labels)
  verifyDatabase(target)
  let long = newLongLines(database, target)
  if long > 0:
    fail($long & " new lines are longer than " & $MaxLine & " characters")
  copyFile(target, database)
  discard run(
    "cd " & quoteShell(repoDir()) & " && git add mm/set.mm && " &
    "git commit -q -m " & quoteShell(message & Trailer)
  )
  echo "ALL CHECKS PASSED for ", labels.len, " theorems, committed"

let args = commandLineParams()
if args.len != 4 or args[0] notin ["build", "built"]:
  quit("usage: merge build anchor worksheet.json message | " &
    "merge built anchor workdir message")
lockMerges()
try:
  merge(args[0], args[1 .. ^1])
finally:
  unlockMerges()
