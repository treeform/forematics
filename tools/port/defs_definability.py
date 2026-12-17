"""Inserts the part on arithmetic definability and its first definition."""
import re, sys, textwrap
SRC, OUT = sys.argv[1], sys.argv[2]
MARK = ("AI generated:  this definition and its description were written by "
        "the Claude Fable 5.2 AI model, not by a human.  (Contributed by "
        "Fable 5.2 AI, 17-Dec-2026.)")
Z = "( NN0 X. { 0 } )"
RHS = ("{ f | ( f C_ ( NN0 X. NN0 ) /\\ E. p ( ( 2 Sigma1n p /\\ ( FSh ` p ) = p ) /\\ "
       "A. x e. NN0 A. y e. NN0 ( ( x Consn ( y Consn " + Z + " ) ) "
       "( ( Satn ` ( CCfld |`s NN0 ) ) ` p ) " + Z + " <-> x f y ) ) ) }")
TOK, LAB, DV = "Sigma1Rel", "sigma1rel", "f p x y"
TEXT = ("Define the class of binary relations on the nonnegative integers "
        "that are Sigma-1 definable in the standard model of arithmetic: "
        "there is a Sigma-1 formula without free variables, with two "
        "unbound indices, that holds exactly when the value of index zero "
        "is related to the value of index one.  A partial function is in "
        "this class when its graph is so definable.")
src = open(SRC, encoding="utf-8").read()
toks = set(re.sub(r"\$\(.*?\$\)", " ", src, flags=re.S).split())
assert TOK not in toks and "c" + LAB not in toks and "df-" + LAB not in toks
r = RHS.split()
assert TOK not in r and all(w in toks for w in r)
assert {w for w in r if w in ("f", "p", "x", "y")} == set(DV.split())
assert {w for w in r if len(w) == 1 and w.isalpha() and w.islower()} == set(DV.split())
hash_ = "#" * 79
bar = "#*" * 39 + "#"
out = ["", "", "$(", hash_, "  INCOMPLETENESS OF ARITHMETIC", hash_, "",
       "  This part joins the part on first-order arithmetic with the part on",
       "  computability theory:  computable relations are definable in the",
       "  standard model of arithmetic, provability is computably enumerable,",
       "  and from these Goedel's first incompleteness theorem follows.", "",
       "  AI generated:  the definitions, statements, proofs and descriptions in this",
       "  part were written by Claude AI models, not by a human.  Every proof was",
       "  machine checked by Forematics, metamath.exe and mmverify.py.", "$)", "", "",
       "$(", bar, "  Sigma-1 definable relations", bar, "$)", "",
       f"  $c {TOK} $.", ""]
out += textwrap.wrap(f"$( Extend class notation with the constant ` {TOK} ` . $)", 77,
                     initial_indent="  ", subsequent_indent="     ")
out += [f"  c{LAB} $a class {TOK} $.", "", "  ${", f"    $d {DV} $."]
out += textwrap.wrap(f"$( {TEXT}  {MARK} $)", 75, initial_indent="    ",
                     subsequent_indent="       ", break_on_hyphens=False, break_long_words=False)
out += textwrap.wrap(f"df-{LAB} $a |- {TOK} = {RHS} $.", 73, initial_indent="    ",
                     subsequent_indent="      ", break_on_hyphens=False, break_long_words=False)
out += ["  $}", ""]
m = "\n\n$( Begin $[ set-guidesetc.mm $] $)\n"
assert src.count(m) == 1
src = src.replace(m, "\n".join(out) + "\n" + m)
t = " latexdef \"FRewn\" as \"\\mathrm{FRew}_n\";\n"
assert src.count(t) == 1, src.count(t)
src = src.replace(t, t + f"htmldef \"{TOK}\" as '{TOK} ';\n althtmldef \"{TOK}\" as '&Sigma;<sub>1</sub>Rel ';\n"
                  f" latexdef \"{TOK}\" as \"\\Sigma_1\\mathrm{{Rel}}\";\n")
open(OUT, "w", encoding="utf-8").write(src)
print("\n".join(out))
