"""Prints set.mm assertions, with hypotheses, available at an anchor."""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
from port import Db
src = open(os.environ.get("SRC", os.path.join(REPO, "mm", "set.mm")), encoding="utf-8").read()
lines = src.split("\n")
anchor = os.environ.get("ANCHOR")
if anchor:
    k = next(i for i, l in enumerate(lines) if l.strip().startswith(anchor + " $p"))
    while lines[k] != "  $}": k += 1
else:
    k = next(i for i, l in enumerate(lines) if "Subset order structures" in l) - 2
t = time.time()
db = Db("\n".join(lines[:k + 1]))
print("loaded", len(db.asserts), round(time.time() - t, 1), file=sys.stderr)
for l in sys.argv[1:]:
    if l in db.asserts: db.show(l)
    else: print("MISSING", l)
