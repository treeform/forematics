#!/bin/bash
# Coordinator's merge step for a batch whose proofs are already compressed in
# a worker's work directory. Compressing very large proofs takes hours, so
# this takes the worker's finished block instead of rebuilding it. From the
# repository root:
#   tools/port/merge_built.sh anchor workdir module stop markup "message"
# The block is the text the worker's set.mm adds to its base.mm. It is put
# after the anchor in the current mm/set.mm and every verifier is run again.
set -euo pipefail
ANCHOR=$1; WDIR=$2; MODULE=$3; STOP=$4; MARKUP=$5; MSG=$6
MMCHECK="${MMCHECK:-/tmp/mmcheck}"
LOCK=$MMCHECK/merge.lock
until mkdir "$LOCK" 2>/dev/null; do
  find "$LOCK" -maxdepth 0 -mmin +20 -exec rmdir {} \; 2>/dev/null || true
  sleep 3
done
trap 'rmdir "$LOCK" 2>/dev/null' EXIT
W=$MMCHECK/g-built
rm -rf "$W"; mkdir -p "$W"
python3 -I - "$ANCHOR" "$WDIR" "$W/set.mm" <<'PY'
import sys
sys.path.insert(0, "tools/port")
from port import anchorEnd
anchor, wdir, out = sys.argv[1:4]
base = open(wdir + "/base.mm", encoding="utf-8").read().split("\n")
built = open(wdir + "/set.mm", encoding="utf-8").read().split("\n")
k = anchorEnd(base, anchor)
n = len(built) - len(base)
assert n > 0 and built[:k + 1] == base[:k + 1] and built[k + 1 + n:] == base[k + 1:]
block = built[k + 1:k + 1 + n]
cur = open("mm/set.mm", encoding="utf-8").read().split("\n")
j = anchorEnd(cur, anchor)
open(out, "w", encoding="utf-8").write("\n".join(cur[:j + 1] + block + cur[j + 1:]))
open(out.replace("set.mm", "block.txt"), "w", encoding="utf-8").write("\n".join(block))
print("block lines", n)
PY
# The new file is the current one with the block inserted, by construction
# (plain diff can misreport removed lines when a block resembles its
# neighbours, so it is not used as a check here).
LABELS=$(python3 -I -c "
import sys; sys.path.insert(0,'tools/port'); import $MODULE as m; assert m.AUTHOR=='opus'; print(' '.join(t['label'] for t in m.ALL))")
set -- $LABELS
wanted=$#; first=$1
"$MMCHECK/out/metamath" "read \"$W/set.mm\"" 'verify proof *' \
  "verify markup $MARKUP" 'exit' > "$W/mm.log" 2>&1
grep -q "All proofs in the database were verified" "$W/mm.log"
test "$(grep -c '^No errors were found\.$' "$W/mm.log")" = "1"
count=$(python3 -I "$MMCHECK/mmverify/mmverify.py" -v 5 -b "$first" -s "$STOP" "$W/set.mm" 2>&1 | grep -c "Correct proof" || true)
test "$count" = "$wanted"
"$MMCHECK/old/fm" "$W/set.mm" > "$W/old.log" 2>&1
./forematics "$W/set.mm" > "$W/new.log" 2>&1
test "$(awk 'length($0)>79' "$W/block.txt" | wc -l | tr -d ' ')" = "0"
cp "$W/set.mm" mm/set.mm
git add mm/set.mm "tools/port/$MODULE.py"
git commit -q -m "$MSG

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>"
echo "ALL CHECKS PASSED for $wanted theorems, committed: $(git log --oneline | head -1)"
