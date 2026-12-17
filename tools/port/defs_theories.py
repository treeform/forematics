"""Inserts the semantics definitions (term value, satisfaction) into set.mm."""
import re, sys, textwrap
SRC, OUT = sys.argv[1], sys.argv[2]
MARK = ("AI generated:  this definition and its description were written by "
        "the Claude Fable 5.2 AI model, not by a human.  (Contributed by "
        "Fable 5.2 AI, 16-Dec-2026.)")
D = [('EQn', 'eqthn', '', '( { ( A.n ` ( ( BVar ` 0 ) =n ( BVar ` 0 ) ) ) , ( A.n ` ( A.n ` ( ( ( BVar ` 1 ) =n ( BVar ` 0 ) ) ->n ( ( BVar ` 0 ) =n ( BVar ` 1 ) ) ) ) ) , ( A.n ` ( A.n ` ( A.n ` ( ( ( BVar ` 2 ) =n ( BVar ` 1 ) ) ->n ( ( ( BVar ` 1 ) =n ( BVar ` 0 ) ) ->n ( ( BVar ` 2 ) =n ( BVar ` 0 ) ) ) ) ) ) ) } u. { ( A.n ` ( A.n ` ( A.n ` ( A.n ` ( ( ( BVar ` 3 ) =n ( BVar ` 2 ) ) ->n ( ( ( BVar ` 1 ) =n ( BVar ` 0 ) ) ->n ( ( ( BVar ` 3 ) +n ( BVar ` 1 ) ) =n ( ( BVar ` 2 ) +n ( BVar ` 0 ) ) ) ) ) ) ) ) ) , ( A.n ` ( A.n ` ( A.n ` ( A.n ` ( ( ( BVar ` 3 ) =n ( BVar ` 2 ) ) ->n ( ( ( BVar ` 1 ) =n ( BVar ` 0 ) ) ->n ( ( ( BVar ` 3 ) .n ( BVar ` 1 ) ) =n ( ( BVar ` 2 ) .n ( BVar ` 0 ) ) ) ) ) ) ) ) ) , ( A.n ` ( A.n ` ( A.n ` ( A.n ` ( ( ( BVar ` 3 ) =n ( BVar ` 2 ) ) ->n ( ( ( BVar ` 1 ) =n ( BVar ` 0 ) ) ->n ( ( ( BVar ` 3 ) <n ( BVar ` 1 ) ) ->n ( ( BVar ` 2 ) <n ( BVar ` 0 ) ) ) ) ) ) ) ) ) } )', 'Define the equality axioms of arithmetic, as a set of six sentences: equality is reflexive, symmetric and transitive, and addition, multiplication and the order respect it.  Equality is an ordinary relation symbol of the calculus, so theories of arithmetic contain these axioms.', 'EQ<sub>n</sub>', '\\mathrm{EQ}_n'), ('BOrn', 'born', 'j x y', 'seq 0 ( ( x e. _V , y e. _V |-> ( x \\/n ( ( BVar ` 0 ) =n ( Numn ` y ) ) ) ) , ( j e. NN0 |-> if ( j = 0 , F.n , ( j - 1 ) ) ) )', 'Define the formula saying that the bound variable of index zero equals one of the numerals below a given number: the value at ` N ` is the disjunction of ` ( ( BVar `` 0 ) =n ( Numn `` i ) ) ` for ` i ` less than ` N ` , starting from the false formula.', 'BOr<sub>n</sub>', '\\mathrm{BOr}_n'), ('R0n', 'rzn', 'm n', '( ( EQn u. ran ( m e. NN0 , n e. NN0 |-> ( ( ( Numn ` m ) +n ( Numn ` n ) ) =n ( Numn ` ( m + n ) ) ) ) ) u. ( ran ( m e. NN0 , n e. NN0 |-> ( ( ( Numn ` m ) .n ( Numn ` n ) ) =n ( Numn ` ( m x. n ) ) ) ) u. ran ( n e. NN0 |-> ( A.n ` ( ( ( ( BVar ` 0 ) <n ( Numn ` n ) ) ->n ( BOrn ` n ) ) /\\n ( ( BOrn ` n ) ->n ( ( BVar ` 0 ) <n ( Numn ` n ) ) ) ) ) ) ) )', "Define Cobham's theory R0 of arithmetic, as a set of sentences: the equality axioms, the sums and products of numerals, and for every number the sentence saying that the elements below its numeral are exactly the smaller numerals.  It is the weak base theory of the first incompleteness theorem in the Foundation library for Lean.", 'R0<sub>n</sub>', '\\mathsf{R_0}')]
src = open(SRC, encoding="utf-8").read()
toks = set(re.sub(r"\$\(.*?\$\)", " ", src, flags=re.S).split())
bar = "#*" * 39 + "#"
out = ["", "$(", bar, "  Theories of arithmetic", bar, "$)", ""]
tdefs = []
seen = set()
VARS = ("x", "y", "n", "p", "q", "s", "t", "u", "d", "a", "b", "f", "g", "k", "w", "m", "j")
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
t = " latexdef \"|=n\" as \"\\models_n\";\n"
assert src.count(t) == 1, src.count(t)
src = src.replace(t, t + "\n".join(tdefs) + "\n")
open(OUT, "w", encoding="utf-8").write(src)
print("\n".join(out))
