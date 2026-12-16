#!/bin/sh
# Compresses the listed proofs in the work copy and runs every verifier.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/../.." && pwd)
MMCHECK="${MMCHECK:-/tmp/mmcheck}"
cd "${WORK:-$MMCHECK/work}"
rm -f set.mm~*
first=$1
wanted=$#
if [ "$wanted" -eq 0 ]; then
  echo "no labels given"
  exit 1
fi
cmds=""
for l in "$@"; do cmds="$cmds|save proof $l /compressed"; done
IFS='|'
set -- 'read "set.mm"' $(printf '%s' "${cmds#|}") 'write source "set.mm"' 'exit'
unset IFS
"$MMCHECK/out/metamath" "$@" > compress.log 2>&1
rm -f set.mm~*
"$MMCHECK/out/metamath" 'read "set.mm"' 'verify proof *' "verify markup ${MARKUP:-*lat*}" 'exit' 2>&1 | grep -v '^$' | sed -n '/verify proof/,$p' | grep -v "^Checking\|^0 10\|^\.\.\.\."
count=$(python3 -I "$MMCHECK/mmverify/mmverify.py" -v 5 -b "$first" -s "${STOP:-cipo}" set.mm 2>&1 | grep -c "Correct proof" || true)
echo "mmverify correct proofs: $count"
"$MMCHECK/old/fm" set.mm > old.log 2>&1 && echo "old forematics ok: $(tail -1 old.log)"
"$REPO/forematics" set.mm > new.log 2>&1 && echo "new forematics ok: $(tail -1 new.log)"
S="${SRC:-$REPO/mm/set.mm}"
echo "removed lines: $(diff $S set.mm | grep -c '^<')  added: $(diff $S set.mm | grep -c '^>')"
diff $S set.mm | grep '^>' | cut -c3- | awk '{ if (length($0)>79) print "LONG", $0 }'
long=$(diff $S set.mm | grep '^>' | cut -c3- | awk '{ if (length($0)>79) n++ } END { print n+0 }')
if [ "$count" != "$wanted" ] || [ "$long" != "0" ] || grep -q "Expected\|?Error" compress.log; then
  echo "FAILED: expected $wanted proofs from mmverify, got $count; long lines: $long"
  exit 1
fi
echo "ALL CHECKS PASSED for $wanted theorems"
