#!/bin/sh
# Compresses the listed proofs in the work copy and verifies the database
# with the Nim verifier (forematics). Usage, from the repository root:
#   WORK=dir [SRC=base.mm] tools/port/finish.sh label1 label2 ...
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/../.." && pwd)
MMCHECK="${MMCHECK:-/tmp/mmcheck}"
W="${WORK:-$MMCHECK/work}"
wanted=$#
if [ "$wanted" -eq 0 ]; then
  echo "no labels given"
  exit 1
fi
python3 -I "$HERE/compress.py" "$W/set.mm" "$@" 2> "$W/compress.log"
for l in "$@"; do
  grep -q -F " $l \$p " "$W/set.mm" || { echo "FAILED: $l is missing"; exit 1; }
done
if "$REPO/forematics" "$W/set.mm" > "$W/new.log" 2>&1; then
  echo "forematics ok: $(tail -1 "$W/new.log")"
else
  echo "FAILED: forematics rejected the database"
  tail -5 "$W/new.log"
  exit 1
fi
S="${SRC:-$REPO/mm/set.mm}"
long=$(python3 -I -c "
import sys
a = open(sys.argv[1], encoding='utf-8').read().split(chr(10))
b = open(sys.argv[2], encoding='utf-8').read().split(chr(10))
old = set(a)
print(len(b) - len(a), sum(1 for x in b if len(x) > 79 and x not in old))
" "$S" "$W/set.mm")
echo "added lines and long lines: $long"
case "$long" in
  *" 0") ;;
  *) echo "FAILED: new lines longer than 79 characters"; exit 1 ;;
esac
echo "ALL CHECKS PASSED for $wanted theorems"
