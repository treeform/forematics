"""Adds section headers at the end of the incompleteness part."""
import sys
SRC, OUT = sys.argv[1], sys.argv[2]
src = open(SRC, encoding="utf-8").read()
bar = "#*" * 39 + "#"
out = []
for title, text in [
    ("Coded syntax is primitive recursive",
     "  The operations on codes of terms and formulas of arithmetic are\n"
     "  primitive recursive functions, in the sense of the part on computability\n"
     "  theory."),
    ("Provability is computably enumerable",
     "  Derivations of the sequent calculus are coded as numbers, a primitive\n"
     "  recursive function checks them, and the set of theorems of a decidable\n"
     "  theory is the domain of a partial recursive function."),
]:
    assert src.count("\n  " + title + "\n") == 0
    out += ["", "$(", bar, "  " + title, bar, "", text, "$)", ""]
m = "\n\n$( Begin $[ set-guidesetc.mm $] $)\n"
assert src.count(m) == 1
src = src.replace(m, "\n" + "\n".join(out) + m)
open(OUT, "w", encoding="utf-8").write(src)
print("\n".join(out))
