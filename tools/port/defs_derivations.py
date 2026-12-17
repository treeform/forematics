"""Inserts the definitions of coded finite sets and coded derivations."""
import re, sys, textwrap
SRC, OUT = sys.argv[1], sys.argv[2]
MARK = ("AI generated:  this definition and its description were written by "
        "the Claude Fable 5.2 AI model, not by a human.  (Contributed by "
        "Fable 5.2 AI, 17-Dec-2026.)")
F0 = "( SForm ` 0 )"
def S(x): return f"( LSetn ` {x} )"
def C(x): return S(f"( DConcn ` {x} )")
def D(tag, payload): return f"( s Dcn ( {tag} NCPair {payload} ) ) e. v"
def P(*xs):
    out = xs[-1]
    for x in reversed(xs[:-1]):
        out = f"( {x} NCPair {out} )"
    return out
ident = f"A. s e. NN0 A. p e. {F0} ( {S('s')} = {{ p , ( FNeg ` p ) }} -> {D(0, 'p')} )"
top = f"A. s e. NN0 ( {S('s')} = {{ T.n }} -> {D(1, '0')} )"
wk = f"A. s e. NN0 A. d e. v ( ( {C('d')} C_ {S('s')} /\\ {S('s')} C_ {F0} ) -> {D(2, 'd')} )"
orr = (f"A. d e. v ( ( {C('d')} = ( {S('g')} u. {{ p , q }} ) /\\ {S('s')} = ( {S('g')} u. {{ ( p \\/n q ) }} ) ) "
       f"-> {D(3, P('d', 'g', 'p', 'q'))} )")
andr = (f"A. d e. v A. e e. v ( ( {C('d')} = ( {S('g')} u. {{ p }} ) /\\ {C('e')} = ( {S('g')} u. {{ q }} ) /\\ "
        f"{S('s')} = ( {S('g')} u. {{ ( p /\\n q ) }} ) ) -> {D(4, P('d', 'e', 'g', 'p', 'q'))} )")
alr = (f"A. d e. v ( ( {C('d')} = ( ( FSh \" {S('g')} ) u. {{ ( 0 ( FSubst ` ( FSh ` p ) ) ( FVar ` 0 ) ) }} ) /\\ "
       f"{S('s')} = ( {S('g')} u. {{ ( A.n ` p ) }} ) ) -> {D(5, P('d', 'g', 'p'))} )")
exr = (f"A. u e. ( STerm ` 0 ) A. d e. v ( ( {C('d')} = ( {S('g')} u. {{ ( 0 ( FSubst ` p ) u ) }} ) /\\ "
       f"{S('s')} = ( {S('g')} u. {{ ( E.n ` p ) }} ) ) -> {D(6, P('d', 'g', 'p', 'u'))} )")
cut = (f"A. h e. NN0 A. p e. {F0} A. d e. v A. e e. v ( ( ( {S('h')} C_ {F0} /\\ {C('d')} = ( {S('g')} u. {{ p }} ) /\\ "
       f"{C('e')} = ( {S('h')} u. {{ ( FNeg ` p ) }} ) ) /\\ {S('s')} = ( {S('g')} u. {S('h')} ) ) "
       f"-> {D(7, P('d', 'e', 'g', 'h', 'p'))} )")
side = (f"A. s e. NN0 A. g e. NN0 ( {S('g')} C_ {F0} -> ( A. p e. {F0} A. q e. {F0} ( {orr} /\\ {andr} ) /\\ "
        f"A. p e. ( SForm ` 1 ) ( {alr} /\\ {exr} ) /\\ {cut} ) )")
DRV = f"|^| {{ v | ( ( {ident} /\\ {top} /\\ {wk} ) /\\ {side} ) }}"
DEFS = [
 ("LSetn", "lsetn", "i l", "( l e. NN0 |-> ( ran ( i e. NN0 |-> ( l NCNth i ) ) \\ { 0 } ) )",
  "Define the finite set coded by a nonnegative integer: the set of the "
  "nonzero entries of the sequence it codes, see ~ df-ncnth .  It is used "
  "for sequents, whose members are codes of formulas and so are nonzero.",
  "LSet<sub>n</sub>", "\\mathrm{LSet}_n"),
 ("Dcn", "dcn", "s x", "( s e. NN0 , x e. NN0 |-> ( ( s NCPair x ) + 1 ) )",
  "Define the code of a derivation step: the code of the sequent it "
  "derives, paired with the rule and its data.  One is added so that a "
  "derivation is larger than the derivations it uses.",
  "Dc<sub>n</sub>", "\\mathrm{Dc}_n"),
 ("DConcn", "dconcn", "d", "( d e. NN |-> ( NC1st ` ( d - 1 ) ) )",
  "Define the conclusion of a coded derivation: the code of the sequent "
  "it derives.", "DConc<sub>n</sub>", "\\mathrm{DConc}_n"),
 ("Drvn", "drvn", "d e g h p q s u v", DRV,
  "Define the set of codes of derivations of the sequent calculus for "
  "arithmetic.  Each rule of ~ df-lkn has a tag from zero to seven: a "
  "formula with its negation, the true formula, weakening, disjunction, "
  "conjunction, the universal quantifier, the existential quantifier and "
  "cut.  A derivation records the derivations of its premises and the "
  "side formulas and principal formulas of its last rule, so that a "
  "primitive recursive function can check it.  It follows the coded "
  "derivations of the Foundation library for Lean.",
  "Drv<sub>n</sub>", "\\mathrm{Drv}_n"),
]
src = open(SRC, encoding="utf-8").read()
toks = set(re.sub(r"\$\(.*?\$\)", " ", src, flags=re.S).split())
out, tdefs, seen = [""], [], set()
for tok, lab, dv, rhs, text, alt, latex in DEFS:
    assert tok not in toks and "c" + lab not in toks and "df-" + lab not in toks, tok
    r = rhs.split()
    assert tok not in r
    for w in r:
        assert w in toks or w in seen, (tok, w)
    lower = {w for w in r if len(w) == 1 and w.isalpha() and w.islower()}
    assert lower == set(dv.split()), (tok, lower)
    seen.add(tok)
    out += [f"  $c {tok} $.", ""]
    out += textwrap.wrap(f"$( Extend class notation with the constant ` {tok} ` . $)", 77,
                         initial_indent="  ", subsequent_indent="     ")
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
lines = src.split("\n")
k = next(i for i, l in enumerate(lines) if l == "  Provability is computably enumerable")
while lines[k] != "$)":
    k += 1
lines[k + 1:k + 1] = out[:-1]
src = "\n".join(lines)
t = " latexdef \"Sigma1Rel\" as \"\\Sigma_1\\mathrm{Rel}\";\n"
assert src.count(t) == 1, src.count(t)
src = src.replace(t, t + "\n".join(tdefs) + "\n")
open(OUT, "w", encoding="utf-8").write(src)
print("\n".join(out))
