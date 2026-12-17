"""Inserts PA minus and substitution for free variables into set.mm."""
import re, sys, textwrap
SRC, OUT = sys.argv[1], sys.argv[2]
MARK = ("AI generated:  this definition and its description were written by "
        "the Claude Fable 5.2 AI model, not by a human.  (Contributed by "
        "Fable 5.2 AI, 17-Dec-2026.)")
def b(i): return f"( BVar ` {i} )"
def al(k, body):
    for _ in range(k):
        body = f"( A.n ` {body} )"
    return body
def op(o, x, y): return f"( {x} {o} {y} )"
def eq(x, y): return op("=n", x, y)
def lt(x, y): return op("<n", x, y)
def im(x, y): return op("->n", x, y)
def an(x, y): return op("/\\n", x, y)
def orr(x, y): return op("\\/n", x, y)
def pl(x, y): return op("+n", x, y)
def mu(x, y): return op(".n", x, y)
def le(x, y): return orr(lt(x, y), eq(x, y))
AX = [
    al(1, eq(pl(b(0), "0n"), b(0))),
    al(3, eq(pl(pl(b(2), b(1)), b(0)), pl(b(2), pl(b(1), b(0))))),
    al(2, eq(pl(b(1), b(0)), pl(b(0), b(1)))),
    al(2, im(lt(b(1), b(0)),
             f"( E.n ` {an(le(b(0), b(1)), eq(pl(b(2), b(0)), b(1)))} )")),
    al(1, le("0n", b(0))),
    lt("0n", "1n"),
    al(1, im(lt("0n", b(0)), le("1n", b(0)))),
    al(3, im(lt(b(2), b(1)), lt(pl(b(2), b(0)), pl(b(1), b(0))))),
    al(1, eq(mu(b(0), "0n"), "0n")),
    al(1, eq(mu(b(0), "1n"), b(0))),
    al(3, eq(mu(mu(b(2), b(1)), b(0)), mu(b(2), mu(b(1), b(0))))),
    al(2, eq(mu(b(1), b(0)), mu(b(0), b(1)))),
    al(3, im(an(lt(b(2), b(1)), lt("0n", b(0))),
             lt(mu(b(2), b(0)), mu(b(1), b(0))))),
    al(3, eq(mu(b(2), pl(b(1), b(0))), pl(mu(b(2), b(1)), mu(b(2), b(0))))),
    al(1, op("-.<n", b(0), b(0))),
    al(3, im(an(lt(b(2), b(1)), lt(b(1), b(0))), lt(b(2), b(0)))),
    al(2, orr(lt(b(1), b(0)), orr(eq(b(1), b(0)), lt(b(0), b(1))))),
]
assert len(AX) == 17
def tri(xs):
    if len(xs) == 1:
        return "{ " + xs[0] + " }"
    return "{ " + " , ".join(xs) + " }"
groups = [AX[0:3], AX[3:6], AX[6:9], AX[9:12], AX[12:15], AX[15:17]]
u = tri(groups[0])
for g in groups[1:]:
    u = f"( {u} u. {tri(g)} )"
PAM = f"( EQn u. {u} )"
T = "( CTag ` x )"
def code(tag, arg): return f"( ( {tag} NPair {arg} ) + 1 )"
def ifs(*parts):
    *conds, last = parts
    out = last
    for c, v in reversed(conds):
        out = f"if ( {c} , {v} , {out} )"
    return out
def frecs(body): return f"frecs ( < , NN0 , ( x e. _V , g e. _V |-> {body} ) )"
G1, G2, GA = "( g ` ( CFst ` x ) )", "( g ` ( CSnd ` x ) )", "( g ` ( CArg ` x ) )"
TFR = "( s e. _V |-> " + frecs(ifs(
    (f"{T} = 1", "( s ` ( CArg ` x ) )"),
    (f"{T} = 4", f"( {G1} +n {G2} )"),
    (f"{T} = 5", f"( {G1} .n {G2} )"),
    "x")) + " )"
tr = lambda part: f"( ( TFRewn ` s ) ` ( {part} ` x ) )"
FFR = frecs("( s e. ( NN0 ^m NN0 ) |-> " + ifs(
    (f"{T} < 4", code(T, f"( {tr('CFst')} NPair {tr('CSnd')} )")),
    (f"{T} < 6", "x"),
    (f"{T} < 8", code(T, f"( ( {G1} ` s ) NPair ( {G2} ` s ) )")),
    (f"{T} < ; 1 0", code(T, f"( {GA} ` ( TBSh o. s ) )")),
    "x") + " )")
DEFS = [
 ("PAmn", "pamn", "", PAM,
  "Define the theory PA minus of arithmetic, as a set of sentences: the "
  "equality axioms together with the seventeen axioms of the nonnegative "
  "part of a discretely ordered commutative ring.  In order: zero is "
  "neutral for addition, addition is associative and commutative, a "
  "smaller number is completed to a larger one by adding something, zero "
  "is least, zero is below one, nothing lies strictly between zero and "
  "one, addition is monotone, multiplication by zero and by one, "
  "multiplication is associative and commutative and monotone, "
  "distributivity, and the order is irreflexive, transitive and total.  "
  "It follows the theory of the same name in the Foundation library for "
  "Lean.", "PA<sup>-</sup><sub>n</sub>", "\\mathsf{PA^-}"),
 ("TFRewn", "tfrewn", "g s x", TFR,
  "Define substitution for free variables in a term: ` ( ( TFRewn `` S ) "
  "`` A ) ` is the term ` A ` with every free variable of number ` i ` "
  "replaced by the term ` ( S `` i ) ` .  Compare ~ df-trewn , which does "
  "the same for bound variables.", "TFRew<sub>n</sub>", "\\mathrm{TFRew}_n"),
 ("FFRewn", "ffrewn", "g s x", FFR,
  "Define substitution for free variables in a formula: ` ( ( FFRewn `` A "
  ") `` S ) ` is the formula ` A ` with every free variable of number ` i ` "
  "replaced by the term ` ( S `` i ) ` .  Under a quantifier the bound "
  "variables of the terms of ` S ` are shifted.  It corresponds to "
  "rewriting of free variables in the Foundation library for Lean.",
  "FFRew<sub>n</sub>", "\\mathrm{FFRew}_n"),
]
src = open(SRC, encoding="utf-8").read()
toks = set(re.sub(r"\$\(.*?\$\)", " ", src, flags=re.S).split())
bar = "#*" * 39 + "#"
out = ["", "$(", bar, "  Completeness of the sequent calculus", bar, "",
       "  Towards the completeness theorem for theories that contain PA minus:",
       "  a consistent theory of sentences has a model.  It is needed to pass",
       "  from truth in all models to provability, as the Foundation library for",
       "  Lean does for the derivability conditions.", "$)", ""]
tdefs, seen = [], set()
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
m = "\n$(\n" + bar + "\n  Abstract provability\n"
assert src.count(m) == 1
src = src.replace(m, "\n" + "\n".join(out).rstrip("\n") + "\n\n" + m)
t = " latexdef \"Drvn\" as \"\\mathrm{Drv}_n\";\n"
assert src.count(t) == 1, src.count(t)
src = src.replace(t, t + "\n".join(tdefs) + "\n")
open(OUT, "w", encoding="utf-8").write(src)
print("\n".join(out))
