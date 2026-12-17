"""Inserts the semantics definitions (term value, satisfaction) into set.mm."""
import re, sys, textwrap
SRC, OUT = sys.argv[1], sys.argv[2]
MARK = ("AI generated:  this definition and its description were written by "
        "the Claude Fable 5.2 AI model, not by a human.  (Contributed by "
        "Fable 5.2 AI, 16-Dec-2026.)")
D = [('Delta0n', 'delta0n', 'n p q r t x y', '|^| { r | A. n e. NN0 ( ( A. x e. ( STerm ` n ) A. y e. ( STerm ` n ) ( ( <. n , ( x =n y ) >. e. r /\\ <. n , ( x =/=n y ) >. e. r ) /\\ ( <. n , ( x <n y ) >. e. r /\\ <. n , ( x -.<n y ) >. e. r ) ) /\\ ( <. n , T.n >. e. r /\\ <. n , F.n >. e. r ) ) /\\ A. p A. q ( ( <. n , p >. e. r /\\ <. n , q >. e. r ) -> ( <. n , ( p /\\n q ) >. e. r /\\ <. n , ( p \\/n q ) >. e. r ) ) /\\ A. t e. ( STerm ` n ) A. p ( <. ( n + 1 ) , p >. e. r -> ( <. n , ( A.n ` ( ( ( BVar ` 0 ) -.<n ( TBSh ` t ) ) \\/n p ) ) >. e. r /\\ <. n , ( E.n ` ( ( ( BVar ` 0 ) <n ( TBSh ` t ) ) /\\n p ) ) >. e. r ) ) ) }', 'Define the bounded formulas of arithmetic, as a relation: ` N Delta0n A ` means that ` A ` is a formula with unbound indices below ` N ` in which every quantifier is bounded.  It is the smallest relation that holds for atoms and the constants, is closed under conjunction and disjunction, and is closed under the bounded quantifiers "for all x less than t" and "there is x less than t", where the term ` t ` is moved under the quantifier by ` TBSh ` .', '&Delta;<sub>0n</sub>', '\\Delta_{0n}'), ('Sigma1n', 'sigma1n', 'n p q r t', '|^| { r | A. n e. NN0 ( ( A. p ( n Delta0n p -> <. n , p >. e. r ) /\\ A. p ( <. ( n + 1 ) , p >. e. r -> <. n , ( E.n ` p ) >. e. r ) ) /\\ A. p A. q ( ( <. n , p >. e. r /\\ <. n , q >. e. r ) -> ( <. n , ( p /\\n q ) >. e. r /\\ <. n , ( p \\/n q ) >. e. r ) ) /\\ A. t e. ( STerm ` n ) A. p ( <. ( n + 1 ) , p >. e. r -> ( <. n , ( A.n ` ( ( ( BVar ` 0 ) -.<n ( TBSh ` t ) ) \\/n p ) ) >. e. r /\\ <. n , ( E.n ` ( ( ( BVar ` 0 ) <n ( TBSh ` t ) ) /\\n p ) ) >. e. r ) ) ) }', 'Define the Sigma-1 formulas of arithmetic, as a relation: ` N Sigma1n A ` means that ` A ` is a formula with unbound indices below ` N ` built from bounded formulas by conjunction, disjunction, bounded quantifiers and existential quantifiers.  It follows the hierarchy of the Foundation library for Lean at level one.', '&Sigma;<sub>1n</sub>', '\\Sigma_{1n}')]
src = open(SRC, encoding="utf-8").read()
toks = set(re.sub(r"\$\(.*?\$\)", " ", src, flags=re.S).split())
bar = "#*" * 39 + "#"
out = ["", "$(", bar, "  Bounded and Sigma-1 formulas", bar, "$)", ""]
tdefs = []
seen = set()
VARS = ("x", "y", "n", "p", "q", "s", "t", "u", "d", "a", "b", "f", "g", "k", "w", "m", "j", "r")
for tok, lab, dv, rhs, text, alt, latex in D:
    assert tok not in toks and "c" + lab not in toks and "df-" + lab not in toks, tok
    r = rhs.split()
    assert tok not in r
    for w in r:
        assert w in toks or w in seen, (tok, w)
    assert {w for w in r if w in VARS} == set(dv.split()), (tok, {w for w in r if w in VARS})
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
t = " latexdef \"R0n\" as \"\\mathsf{R_0}\";\n"
assert src.count(t) == 1, src.count(t)
src = src.replace(t, t + "\n".join(tdefs) + "\n")
open(OUT, "w", encoding="utf-8").write(src)
print("\n".join(out))
