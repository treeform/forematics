#!/bin/zsh
# Coordinator's merge step. Run from the repository root:
#   tools/port/merge.sh anchor module stop markup "commit message"
# Rebuilds the module against mm/set.mm, runs every verifier and commits.
MMCHECK="${MMCHECK:-/tmp/mmcheck}"
# One merge at a time: several coordinators share mm/set.mm.
LOCK=$MMCHECK/merge.lock
until mkdir $LOCK 2>/dev/null; do
  find $LOCK -maxdepth 0 -mmin +20 -exec rmdir {} \; 2>/dev/null
  sleep 3
done
trap 'rmdir $LOCK 2>/dev/null' EXIT
rm -f $MMCHECK/work/set.mm*
python3 -I tools/port/build.py $1 $2 > $MMCHECK/work/blocks.txt 2>$MMCHECK/work/build.err || { tail -3 $MMCHECK/work/build.err; exit 1; }
L=$(python3 -I -c "
import sys; sys.path.insert(0,'tools/port'); import $2 as m; assert m.AUTHOR=='opus'; print(' '.join(t['label'] for t in m.ALL))")
STOP=$3 MARKUP=$4 tools/port/finish.sh ${=L} > $MMCHECK/work/finish.out 2>&1
r=$?
tail -2 $MMCHECK/work/finish.out
[ $r = 0 ] || { tail -14 $MMCHECK/work/finish.out; exit 1; }
grep -q "No errors were found" $MMCHECK/work/finish.out || { echo "markup did not report clean"; exit 1; }
cp $MMCHECK/work/set.mm mm/set.mm
git add mm/set.mm tools/port/$2.py
git commit -q -m "$5

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>"
