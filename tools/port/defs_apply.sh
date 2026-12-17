#!/bin/bash
# Coordinator's step for definitions. Run from the repository root:
#   tools/port/defs_apply.sh generator.py "commit message"
# Runs the generator on the current mm/set.mm inside the merge lock, runs
# the Nim verifier and the definition checker on the result and commits. Any failure stops the script
# before mm/set.mm is touched.
set -euo pipefail
GEN=$1
MSG=$2
MMCHECK="${MMCHECK:-/tmp/mmcheck}"
WORK=$MMCHECK/g-defs
LOCK=$MMCHECK/merge.lock
until mkdir "$LOCK" 2>/dev/null; do sleep 3; done
trap 'rmdir "$LOCK" 2>/dev/null' EXIT
rm -rf "$WORK"
mkdir -p "$WORK"
python3 -I "$GEN" mm/set.mm "$WORK/set.mm" > "$WORK/gen.out"
test -s "$WORK/set.mm"
# The result must contain everything the current file has, plus new lines.
removed=$(diff mm/set.mm "$WORK/set.mm" | grep -c '^<' || true)
test "$removed" = "0"
./forematics "$WORK/set.mm" > "$WORK/new.log" 2>&1
python3 -I tools/port/defcheck.py "$WORK/set.mm" \
  "FIRST-ORDER ARITHMETIC AND INCOMPLETENESS" \
  "INCOMPLETENESS OF ARITHMETIC" > "$WORK/defcheck.log" 2>&1
grep -q " 0 FAIL" "$WORK/defcheck.log"
cp "$WORK/set.mm" mm/set.mm
git add mm/set.mm "$GEN"
git commit -q -m "$MSG

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>"
echo "committed: $(git log --oneline | head -1)"
