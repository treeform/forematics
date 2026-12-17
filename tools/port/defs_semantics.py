"""Inserts the semantics definitions (term value, satisfaction) into set.mm."""
import re, sys, textwrap
SRC, OUT = sys.argv[1], sys.argv[2]
MARK = ("AI generated:  this definition and its description were written by "
        "the Claude Fable 5.2 AI model, not by a human.  (Contributed by "
        "Fable 5.2 AI, 16-Dec-2026.)")
T = "( CTag ` x )"
M = "( ( Base ` w ) ^m NN0 )"
def ifs(*parts):
    *conds, last = parts
    out = last
    for c, v in reversed(conds):
        out = f"if ( {c} , {v} , {out} )"
    return out
def frecs(body):
    return f"frecs ( < , NN0 , ( x e. _V , g e. _V |-> {body} ) )"
def tv(part):
    return f"( b ( ( TValn ` w ) ` ( {part} ` x ) ) f )"
def env(cond):
    return "{ <. b , f >. | ( ( b e. " + M + " /\\ f e. " + M + " ) /\\ " + cond + " ) }"
ALLE = f"( {M} X. {M} )"
G1, G2, GA = "( g ` ( CFst ` x ) )", "( g ` ( CSnd ` x ) )", "( g ` ( CArg ` x ) )"
TVAL = "( w e. _V |-> " + frecs("( b e. " + M + " , f e. " + M + " |-> " + ifs(
    (f"{T} = 0", "( b ` ( CArg ` x ) )"),
    (f"{T} = 1", "( f ` ( CArg ` x ) )"),
    ("x = 0n", "( 0g ` w )"),
    ("x = 1n", "( 1r ` w )"),
    (f"{T} = 4", f"( ( b {G1} f ) ( +g ` w ) ( b {G2} f ) )"),
    (f"{T} = 5", f"( ( b {G1} f ) ( .r ` w ) ( b {G2} f ) )"),
    "(/)") + " )") + " )"
EQ = env(f"{tv('CFst')} = {tv('CSnd')}")
LT = env(f"{tv('CFst')} ( lt ` w ) {tv('CSnd')}")
SAT = "( w e. _V |-> " + frecs(ifs(
    (f"{T} = 0", EQ),
    (f"{T} = 1", f"( {ALLE} \\ {EQ} )"),
    (f"{T} = 2", LT),
    (f"{T} = 3", f"( {ALLE} \\ {LT} )"),
    ("x = T.n", ALLE),
    (f"{T} = 6", f"( {G1} i^i {G2} )"),
    (f"{T} = 7", f"( {G1} u. {G2} )"),
    (f"{T} = 8", env(f"A. a e. ( Base ` w ) ( a Consn b ) {GA} f")),
    (f"{T} = 9", env(f"E. a e. ( Base ` w ) ( a Consn b ) {GA} f")),
    "(/)")) + " )"
D = [
 ("Consn", "consn", "a b k", "( a e. _V , b e. _V |-> ( k e. NN0 |-> if ( k = 0 , a , ( b ` ( k - 1 ) ) ) ) )",
  "Define the extension of an assignment of bound variables by a new "
  "value: the new value gets index zero and every old index is raised by "
  "one.  It is used when a quantifier is evaluated.", "Cons<sub>n</sub>", "\\mathrm{Cons}_n"),
 ("TValn", "tvaln", "b f g w x", TVAL,
  "Define the value of a term of arithmetic in a structure.  The structure "
  "` W ` interprets zero, one, addition and multiplication by its zero, "
  "unity, group operation and ring multiplication.  ` ( B ( ( TValn `` W ) "
  "`` A ) F ) ` is the value of the term ` A ` when ` B ` assigns values to "
  "the bound variables and ` F ` to the free variables.", "TVal<sub>n</sub>", "\\mathrm{TVal}_n"),
 ("Satn", "satn", "a b f g w x", SAT,
  "Define satisfaction of a formula of arithmetic in a structure.  ` B ( ( "
  "Satn `` W ) `` A ) F ` means that the formula ` A ` holds in ` W ` when "
  "` B ` assigns values to the bound variables and ` F ` to the free "
  "variables.  Equality is interpreted as equality and the order symbol by "
  "the strict order of the structure.", "Sat<sub>n</sub>", "\\mathrm{Sat}_n"),
 ("|=n", "modn", "p w", "{ <. w , p >. | ( ( Satn ` w ) ` p ) = " + ALLE + " }",
  "Define truth of a formula of arithmetic in a structure: ` W |=n A ` means "
  "that ` A ` holds in ` W ` under every assignment.", "&#8872;<sub>n</sub>", "\\models_n"),
]
src = open(SRC, encoding="utf-8").read()
toks = set(re.sub(r"\$\(.*?\$\)", " ", src, flags=re.S).split())
bar = "#*" * 39 + "#"
out = ["", "$(", bar, "  Semantics of arithmetic", bar, "$)", ""]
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
t = " latexdef \"|-n\" as \"\\vdash_n\";\n"
assert src.count(t) == 1, src.count(t)
src = src.replace(t, t + "\n".join(tdefs) + "\n")
open(OUT, "w", encoding="utf-8").write(src)
print("\n".join(out))
