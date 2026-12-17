#!/bin/bash
# Coordinator's step for definitions. Run from the repository root:
#   tools/port/defs_apply.sh generator.py "commit message"
# Runs the generator on the current mm/set.mm inside the merge lock, runs
# every verifier on the result and commits. Any failure stops the script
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
"$MMCHECK/out/metamath" "read \"$WORK/set.mm\"" 'verify proof *' \
  'verify markup df-*' 'exit' > "$WORK/mm.log" 2>&1
grep -q "All proofs in the database were verified" "$WORK/mm.log"
test "$(grep -c '^No errors were found\.$' "$WORK/mm.log")" = "1"
"$MMCHECK/old/fm" "$WORK/set.mm" > "$WORK/old.log" 2>&1
./forematics "$WORK/set.mm" > "$WORK/new.log" 2>&1
python3 -I "$MMCHECK/mmverify/mmverify.py" -b npairval -s conventions \
  "$WORK/set.mm" > "$WORK/mv.log" 2>&1
cp "$WORK/set.mm" mm/set.mm
git add mm/set.mm "$GEN"
git commit -q -m "$MSG

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>"
echo "committed: $(git log --oneline | head -1)"
