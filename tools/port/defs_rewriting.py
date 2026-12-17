"""Inserts the semantics definitions (term value, satisfaction) into set.mm."""
import re, sys, textwrap
SRC, OUT = sys.argv[1], sys.argv[2]
MARK = ("AI generated:  this definition and its description were written by "
        "the Claude Fable 5.2 AI model, not by a human.  (Contributed by "
        "Fable 5.2 AI, 16-Dec-2026.)")
D = [('TRewn', 'trewn', 'g s x', '( s e. _V |-> frecs ( < , NN0 , ( x e. _V , g e. _V |-> if ( ( CTag ` x ) = 0 , ( s ` ( CArg ` x ) ) , if ( ( CTag ` x ) = 4 , ( ( g ` ( CFst ` x ) ) +n ( g ` ( CSnd ` x ) ) ) , if ( ( CTag ` x ) = 5 , ( ( g ` ( CFst ` x ) ) .n ( g ` ( CSnd ` x ) ) ) , x ) ) ) ) ) )', 'Define simultaneous substitution in a term: ` ( ( TRewn `` S ) `` A ) ` is the term ` A ` with every bound variable of index ` i ` replaced by the term ` ( S `` i ) ` , for a function ` S ` from indices to terms.  It corresponds to rewriting of terms in the Foundation library for Lean.', 'TRew<sub>n</sub>', '\\mathrm{TRew}_n'), ('FRewn', 'frewn', 'g s x', 'frecs ( < , NN0 , ( x e. _V , g e. _V |-> ( s e. ( NN0 ^m NN0 ) |-> if ( ( CTag ` x ) < 4 , ( ( ( CTag ` x ) NPair ( ( ( TRewn ` s ) ` ( CFst ` x ) ) NPair ( ( TRewn ` s ) ` ( CSnd ` x ) ) ) ) + 1 ) , if ( ( CTag ` x ) < 6 , x , if ( ( CTag ` x ) < 8 , ( ( ( CTag ` x ) NPair ( ( ( g ` ( CFst ` x ) ) ` s ) NPair ( ( g ` ( CSnd ` x ) ) ` s ) ) ) + 1 ) , if ( ( CTag ` x ) < ; 1 0 , ( ( ( CTag ` x ) NPair ( ( g ` ( CArg ` x ) ) ` ( ( BVar ` 0 ) Consn ( TBSh o. s ) ) ) ) + 1 ) , x ) ) ) ) ) ) )', 'Define simultaneous substitution in a formula: ` ( ( FRewn `` A ) `` S ) ` is the formula ` A ` with every bound variable of index ` i ` replaced by the term ` ( S `` i ) ` .  Under a quantifier the index zero is kept, and the other indices are replaced by the terms of ` S ` with their bound variables shifted.', 'FRew<sub>n</sub>', '\\mathrm{FRew}_n')]
src = open(SRC, encoding="utf-8").read()
toks = set(re.sub(r"\$\(.*?\$\)", " ", src, flags=re.S).split())
bar = "#*" * 39 + "#"
out = ["", "$(", bar, "  Simultaneous substitution", bar, "$)", ""]
tdefs = []
seen = set()
VARS = ("x", "y", "n", "p", "q", "s", "t", "u", "d", "a", "b", "f", "g", "k", "w")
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
t = " latexdef \"Sigma1n\" as \"\\Sigma_{1n}\";\n"
assert src.count(t) == 1, src.count(t)
src = src.replace(t, t + "\n".join(tdefs) + "\n")
open(OUT, "w", encoding="utf-8").write(src)
print("\n".join(out))
