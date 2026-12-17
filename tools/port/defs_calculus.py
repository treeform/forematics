"""Inserts the sequent calculus and provability definitions into set.mm."""
import re, sys, textwrap
SRC, OUT = sys.argv[1], sys.argv[2]
MARK = ("AI generated:  this definition and its description were written by "
        "the Claude Fable 5.2 AI model, not by a human.  (Contributed by "
        "Fable 5.2 AI, 16-Dec-2026.)")
Q = "( ~P ( SForm ` 0 ) i^i Fin )"
F0 = "( SForm ` 0 )"
LK = ("|^| { d | ( ( A. p e. " + F0 + " { p , ( FNeg ` p ) } e. d /\\ { T.n } e. d /\\ "
      "A. s e. d A. t e. " + Q + " ( s C_ t -> t e. d ) ) /\\ A. s e. " + Q + " ( "
      "A. p e. " + F0 + " A. q e. " + F0 + " ( ( ( s u. { p , q } ) e. d -> "
      "( s u. { ( p \\/n q ) } ) e. d ) /\\ ( ( ( s u. { p } ) e. d /\\ ( s u. { q } ) e. d ) -> "
      "( s u. { ( p /\\n q ) } ) e. d ) ) /\\ "
      "A. p e. ( SForm ` 1 ) ( ( ( ( FSh \" s ) u. { ( 0 ( FSubst ` ( FSh ` p ) ) ( FVar ` 0 ) ) } ) e. d -> "
      "( s u. { ( A.n ` p ) } ) e. d ) /\\ A. u e. ( STerm ` 0 ) ( ( s u. { ( 0 ( FSubst ` p ) u ) } ) e. d -> "
      "( s u. { ( E.n ` p ) } ) e. d ) ) /\\ "
      "A. t e. " + Q + " A. p e. " + F0 + " ( ( ( s u. { p } ) e. d /\\ ( t u. { ( FNeg ` p ) } ) e. d ) -> "
      "( s u. t ) e. d ) ) ) }")
D = [
 ("->n", "imn", "p q", "( p e. NN0 , q e. NN0 |-> ( ( FNeg ` p ) \\/n q ) )",
  "Define the code of an implication between two formulas.  In negation "
  "normal form it is the disjunction of the negated first formula and the "
  "second.", "&rarr;<sub>n</sub>", "\\to_n"),
 ("Numn", "numn", "n x y",
  "( n e. NN0 |-> if ( n = 0 , 0n , ( seq 1 ( ( x e. _V , y e. _V |-> ( x +n 1n ) ) , ( NN X. { 1n } ) ) ` n ) ) )",
  "Define the numeral of a nonnegative integer: the closed term of arithmetic "
  "that denotes it.  The numeral of zero is ` 0n ` , of one is ` 1n ` , and "
  "the numeral of a successor adds ` 1n ` on the right.", "Num<sub>n</sub>", "\\mathrm{Num}_n"),
 ("Sentn", "sentn", "p", "{ p e. ( SForm ` 0 ) | ( FSh ` p ) = p }",
  "Define the set of codes of sentences of arithmetic: formulas without "
  "unbound de Bruijn indices and without free variables.  A formula has no "
  "free variable exactly when the shift of free variables leaves it "
  "unchanged.", "Sent<sub>n</sub>", "\\mathrm{Sent}_n"),
 ("LKn", "lkn", "d p q s t u", LK,
  "Define the set of derivable sequents of the one-sided sequent calculus "
  "for classical first-order logic in the language of arithmetic.  A "
  "sequent is a finite set of formulas, read as their disjunction.  The "
  "set is the smallest one closed under the rules: a formula with its "
  "negation, the true formula, weakening, disjunction, conjunction, the "
  "universal quantifier (with the free variable zero as the fresh "
  "variable, after shifting the rest of the sequent), the existential "
  "quantifier (with any term as witness) and cut.  It follows the "
  "derivations of the Foundation library for Lean, with finite sets in "
  "place of multisets.", "LK<sub>n</sub>", "\\mathrm{LK}_n"),
 ("|-n", "prvn", "p s t",
  "{ <. t , p >. | E. s e. ( ~P t i^i Fin ) ( ( FNeg \" s ) u. { p } ) e. LKn }",
  "Define provability in first-order arithmetic: ` T |-n A ` means that the "
  "formula ` A ` is derivable from finitely many members of the set ` T ` "
  "of formulas, that is, the sequent made of the negations of those "
  "members and of ` A ` is in ` LKn ` .", "&#8866;<sub>n</sub>", "\\vdash_n"),
]
src = open(SRC, encoding="utf-8").read()
toks = set(re.sub(r"\$\(.*?\$\)", " ", src, flags=re.S).split())
bar = "#*" * 39 + "#"
out = ["", "$(", bar, "  Sequent calculus and provability for arithmetic", bar, "$)", ""]
tdefs = []
seen = set()
VARS = ("x", "y", "n", "p", "q", "s", "t", "u", "d")
for tok, lab, dv, rhs, text, alt, latex in D:
    assert tok not in toks and "c" + lab not in toks and "df-" + lab not in toks, tok
    r = rhs.split()
    assert tok not in r
    for w in r:
        assert w in toks or w in seen, (tok, w)
    assert {w for w in r if w in VARS} == set(dv.split()), tok
    seen.add(tok)
    out += [f"  $c {tok} $.", ""]
    out += textwrap.wrap(f"$( Extend class notation with the constant ` {tok} ` . $)", 77,
                         initial_indent="  ", subsequent_indent="     ", break_on_hyphens=False)
    out += [f"  c{lab} $a class {tok} $.", "", "  ${"]
    if len(dv.split()) > 1:
        out += [f"    $d {dv} $."]
    out += textwrap.wrap(f"$( {text}  {MARK} $)", 75, initial_indent="    ",
                         subsequent_indent="       ", break_on_hyphens=False, break_long_words=False)
    out += textwrap.wrap(f"df-{lab} $a |- {tok} = {rhs} $.", 73, initial_indent="    ",
                         subsequent_indent="      ", break_on_hyphens=False, break_long_words=False)
    out += ["  $}", ""]
    tdefs += [f"htmldef \"{tok}\" as '{tok} ';", f" althtmldef \"{tok}\" as '{alt} ';",
              f" latexdef \"{tok}\" as \"{latex}\";"]
m = "\n$(\n" + bar + "\n  Abstract provability\n"
assert src.count(m) == 1
src = src.replace(m, "\n" + "\n".join(out).rstrip("\n") + "\n\n" + m)
t = " latexdef \"FSubst\" as \"\\mathrm{FSubst}\";\n"
assert src.count(t) == 1, src.count(t)
src = src.replace(t, t + "\n".join(tdefs) + "\n")
open(OUT, "w", encoding="utf-8").write(src)
print("\n".join(out))
