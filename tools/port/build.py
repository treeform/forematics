"""Expands the worksheets and writes a database copy with the new theorems."""
import os
import sys
import textwrap
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
MMCHECK = os.environ.get("MMCHECK", "/tmp/mmcheck")
sys.path.insert(0, HERE)
from port import Db, anchorEnd
import importlib

ANCHOR = sys.argv[1]
MODULE = importlib.import_module(sys.argv[2])
ALL = MODULE.ALL

SOURCE = os.environ.get("SRC", os.path.join(REPO, "mm", "set.mm"))
TARGET = os.environ.get("WORK", os.path.join(MMCHECK, "work")) + "/set.mm"
# Contribution date in set.mm style, such as 17-Dec-2026.
TODAY = time.strftime("%-d-%b-%Y")
MARKS = {
    "fable": (
        "AI generated: this statement, its proof and this description "
        "were written by the Claude Fable 5.2 AI model, not by a human, "
        "and the proof was machine checked by Forematics, metamath.exe "
        "and mmverify.py.  (Contributed by Fable 5.2 AI, " + TODAY + ".)"
    ),
    "opus": (
        "AI generated: this statement, its proof and this description "
        "were written by the Claude Opus 5.5 AI model, not by a human, "
        "coordinated and reviewed by the Claude Fable 5.2 AI model, and "
        "the proof was machine checked by Forematics, metamath.exe and "
        "mmverify.py.  (Contributed by Opus 5.5 AI, " + TODAY + ".)"
    ),
}

MARK = MARKS[getattr(MODULE, "AUTHOR", "fable")]
# A module may name another Lean library, such as "Lean's Foundation library".
LIBRARY = getattr(MODULE, "LIBRARY", "Lean's Mathlib")
lines = open(SOURCE, encoding="utf-8").read().split("\n")
k = anchorEnd(lines, ANCHOR)
prefix = lines[:k + 1]
blocks = []
for theorem in ALL:
    db = Db("\n".join(prefix + blocks))
    label = theorem["label"]
    proof = db.prove(theorem)
    module = theorem.get("module", "Mathlib.Order.Defs.Lattice")
    text = f"{theorem['text']}  {MARK}"
    if theorem["lean"]:
        text = (
            f"{theorem['text']}  Ported from theorem \"{theorem['lean']}\" "
            f"in {LIBRARY} ({module}).  {MARK}"
        )
    comment = textwrap.wrap(
        "$( " + text + " $)", 72, break_long_words=False,
        break_on_hyphens=False
    )
    if comment[-1] == "$)":
        comment = textwrap.wrap(
            "$( " + text + " $)", 70, break_long_words=False,
            break_on_hyphens=False
        )
    block = ["", "  ${"]
    for var in theorem.get("dv", "").split():
        block.append(f"    $d y {var} $.")
    for line in theorem.get("dvlines", []):
        block.append(f"    {line}")
    for name, stmt in theorem["hyps"]:
        hyp = textwrap.wrap(
            f"{label}.{name} $e {stmt} $.", 75, break_long_words=False,
            break_on_hyphens=False
        )
        block.append("    " + hyp[0])
        block.extend("      " + h for h in hyp[1:])
    block.append("    " + comment[0])
    block.extend("       " + c for c in comment[1:])
    stmt = textwrap.wrap(
        f"{label} $p {theorem['concl']} $=", 71, break_long_words=False,
        break_on_hyphens=False
    )
    block.append("    " + stmt[0])
    block.extend("        " + s for s in stmt[1:])
    block.append("      " + " ".join(proof) + " $.")
    block.append("  $}")
    # Hypothesis labels in worksheets are short, so qualify them in proofs.
    names = {name for name, _ in theorem["hyps"]}
    body = block[-2].split()
    block[-2] = "      " + " ".join(
        f"{label}.{t}" if t in names else t for t in body
    )
    blocks.extend(block)
    print(label, len(proof), "labels", file=sys.stderr)
open(TARGET, "w", encoding="utf-8").write(
    "\n".join(prefix + blocks + lines[k + 1:])
)
print("\n".join(blocks))
