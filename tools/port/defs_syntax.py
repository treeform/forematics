"""Inserts the term and formula definitions into a copy of set.mm."""
import re, sys, textwrap
SRC, OUT = sys.argv[1], sys.argv[2]
MARK = ("AI generated:  this definition and its description were written by "
        "the Claude Fable 5.2 AI model, not by a human.  (Contributed by "
        "Fable 5.2 AI, 16-Dec-2026.)")

def code(tag, arg):
    return f"( ( {tag} NPair {arg} ) + 1 )"

G1, G2, GA = "( g ` ( CFst ` x ) )", "( g ` ( CSnd ` x ) )", "( g ` ( CArg ` x ) )"
T = "( CTag ` x )"
def frecs(body):
    return f"frecs ( < , NN0 , ( x e. _V , g e. _V |-> {body} ) )"
def ifs(*parts):
    *conds, last = parts
    out = last
    for c, v in reversed(conds):
        out = f"if ( {c} , {v} , {out} )"
    return out

def termrec(first):
    """Body of a recursion that keeps the shape of a term."""
    return ifs(
        first,
        (f"{T} = 4", f"( {G1} +n {G2} )"),
        (f"{T} = 5", f"( {G1} .n {G2} )"),
        "x")

# (section, token, syntax label, df label, dvs, rhs, description, html, alt, latex)
D = []
def d(tok, lab, dv, rhs, text, alt=None, latex=None):
    D.append((tok, lab, dv, rhs, text, alt or tok, latex or "\\mathrm{" + tok.replace("\\", "\\backslash ").replace("_", "\\_") + "}"))

SEC = {}
def sec(title, text=""):
    SEC[len(D)] = (title, text)

sec("Codes with a tag",
    "A code is a number ` ( ( T NPair X ) + 1 ) ` with tag ` T ` and argument\n"
    "  ` X ` .  Adding one makes every code larger than its argument, and keeps\n"
    "  zero from being a code.  When the argument is itself a pair, ` CFst ` and\n"
    "  ` CSnd ` give its parts.")
d("CTag", "ctag", "x", "( x e. NN0 |-> ( 1st ` ( `' NPair ` ( x - 1 ) ) ) )",
  "Define the tag of a code, see ~ df-npair .")
d("CArg", "carg", "x", "( x e. NN0 |-> ( 2nd ` ( `' NPair ` ( x - 1 ) ) ) )",
  "Define the argument of a code, see ~ df-ctag .")
d("CFst", "cfst", "x", "( x e. NN0 |-> ( 1st ` ( `' NPair ` ( CArg ` x ) ) ) )",
  "Define the first part of the argument of a code whose argument is a pair.")
d("CSnd", "csnd", "x", "( x e. NN0 |-> ( 2nd ` ( `' NPair ` ( CArg ` x ) ) ) )",
  "Define the second part of the argument of a code whose argument is a pair.")

sec("Codes of terms of arithmetic",
    "Terms of the language of ordered rings, coded as nonnegative integers.\n"
    "  Bound variables are de Bruijn indices and free variables are numbered\n"
    "  separately, as in the Foundation library for Lean.")
d("BVar", "bvar", "x", "( x e. NN0 |-> " + code("0", "x") + " )",
  "Define the code of the bound variable with a given de Bruijn index.")
d("FVar", "fvar", "x", "( x e. NN0 |-> " + code("1", "x") + " )",
  "Define the code of the free variable with a given number.")
d("0n", "zeron", "", code("2", "0"), "Define the code of the constant zero of arithmetic.",
  "0<sub>n</sub>", "0_n")
d("1n", "onen", "", code("3", "0"), "Define the code of the constant one of arithmetic.",
  "1<sub>n</sub>", "1_n")
d("+n", "pln", "x y", "( x e. NN0 , y e. NN0 |-> " + code("4", "( x NPair y )") + " )",
  "Define the code of a sum of two terms.", "+<sub>n</sub>", "+_n")
d(".n", "mun", "x y", "( x e. NN0 , y e. NN0 |-> " + code("5", "( x NPair y )") + " )",
  "Define the code of a product of two terms.", "&middot;<sub>n</sub>", "\\cdot_n")
d("TLv", "tlv", "g x", frecs(ifs(
    (f"{T} = 0", "( ZZ>= ` ( ( CArg ` x ) + 1 ) )"),
    (f"{T} = 1", "NN0"),
    ("( x = 0n \\/ x = 1n )", "NN0"),
    (f"( {T} = 4 \\/ {T} = 5 )", f"( {G1} i^i {G2} )"),
    "(/)")),
  "Define the set of levels of a number: the numbers ` n ` such that it is "
  "the code of a term whose bound variables all have index less than ` n ` . "
  "It is empty for a number that is not the code of a term.  See ~ df-sterm .")
d("STerm", "sterm", "n t", "( n e. NN0 |-> { t e. NN0 | n e. ( TLv ` t ) } )",
  "Define the set of codes of semiterms with ` n ` bound variables: terms "
  "whose bound variables all have index less than ` n ` .  The value at zero "
  "is the set of codes of terms without bound variables.")
d("TBSh", "tbsh", "g x", frecs(termrec((f"{T} = 0", "( BVar ` ( ( CArg ` x ) + 1 ) )"))),
  "Define the shift of bound variables in a term: every index is raised by "
  "one.  It is used when a term is moved under a quantifier.")
d("TSh", "tsh", "g x", frecs(termrec((f"{T} = 1", "( FVar ` ( ( CArg ` x ) + 1 ) )"))),
  "Define the shift of free variables in a term: every free variable number "
  "is raised by one, which makes the free variable zero fresh.")
d("TSubst", "tsubst", "g k u x",
  "( k e. NN0 , u e. NN0 |-> " + frecs(termrec(("x = ( BVar ` k )", "u"))) + " )",
  "Define substitution in a term: ` ( ( K TSubst U ) `` A ) ` is the term "
  "` A ` with the bound variable of index ` K ` replaced by the term ` U ` .")

sec("Codes of formulas of arithmetic",
    "Formulas of the language of ordered rings in negation normal form, coded\n"
    "  as nonnegative integers.  The atoms are equality and order and their\n"
    "  negations.  Negation of a formula is the function ` FNeg ` .  A tag below\n"
    "  four marks an atom, four and five the constants, six and seven the binary\n"
    "  connectives, eight and nine the quantifiers.")
for tok, lab, tag, what, alt, latex in [
    ("=n", "eqn", "0", "an equation between two terms", "=<sub>n</sub>", "=_n"),
    ("=/=n", "nen", "1", "a negated equation between two terms", "&ne;<sub>n</sub>", "\\ne_n"),
    ("<n", "ltn", "2", "an order comparison of two terms", "&lt;<sub>n</sub>", "<_n"),
    ("-.<n", "nltn", "3", "a negated order comparison of two terms", "&#8814;<sub>n</sub>", "\\not<_n"),
]:
    d(tok, lab, "x y", "( x e. NN0 , y e. NN0 |-> " + code(tag, "( x NPair y )") + " )",
      f"Define the code of {what}.", alt, latex)
d("T.n", "topn0", "", code("4", "0"), "Define the code of the true formula.", "&#x22A4;<sub>n</sub>", "\\top_n")
d("F.n", "botn0", "", code("5", "0"), "Define the code of the false formula.", "&perp;<sub>n</sub>", "\\bot_n")
d("/\\n", "ann", "x y", "( x e. NN0 , y e. NN0 |-> " + code("6", "( x NPair y )") + " )",
  "Define the code of a conjunction of two formulas.", "&and;<sub>n</sub>", "\\wedge_n")
d("\\/n", "orn", "x y", "( x e. NN0 , y e. NN0 |-> " + code("7", "( x NPair y )") + " )",
  "Define the code of a disjunction of two formulas.", "&or;<sub>n</sub>", "\\vee_n")
d("A.n", "aln", "x", "( x e. NN0 |-> " + code("8", "x") + " )",
  "Define the code of a universal quantification.  The quantifier binds the "
  "bound variable of index zero of its argument.", "&forall;<sub>n</sub>", "\\forall_n")
d("E.n", "exn", "x", "( x e. NN0 |-> " + code("9", "x") + " )",
  "Define the code of an existential quantification.  The quantifier binds "
  "the bound variable of index zero of its argument.", "&exist;<sub>n</sub>", "\\exists_n")
d("FLv", "flv", "g n x", frecs(ifs(
    (f"{T} < 4", "( ( TLv ` ( CFst ` x ) ) i^i ( TLv ` ( CSnd ` x ) ) )"),
    ("( x = T.n \\/ x = F.n )", "NN0"),
    (f"( {T} = 6 \\/ {T} = 7 )", f"( {G1} i^i {G2} )"),
    (f"( {T} = 8 \\/ {T} = 9 )", "{ n e. NN0 | ( n + 1 ) e. " + GA + " }"),
    "(/)")),
  "Define the set of levels of a number: the numbers ` n ` such that it is "
  "the code of a formula whose unbound de Bruijn indices are all less than "
  "` n ` .  It is empty for a number that is not the code of a formula.  See "
  "~ df-sform .")
d("SForm", "sform", "n p", "( n e. NN0 |-> { p e. NN0 | n e. ( FLv ` p ) } )",
  "Define the set of codes of semiformulas with ` n ` bound variables.  The "
  "value at zero is the set of codes of formulas, which may have free "
  "variables.")
neg = [(f"{T} = {i}", code(str(i ^ 1), "( CArg ` x )")) for i in range(6)]
neg += [(f"{T} = {i}", code(str(i ^ 1), f"( {G1} NPair {G2} )")) for i in (6, 7)]
neg += [(f"{T} = {i}", code(str(i ^ 1), GA)) for i in (8, 9)]
d("FNeg", "fneg", "g x", frecs(ifs(*neg, "x")),
  "Define the negation of a formula in negation normal form: it swaps each "
  "atom with its negated atom, true with false, conjunction with "
  "disjunction and the two quantifiers.")
TG = "( CTag ` x )"
d("FSh", "fsh", "g x", frecs(ifs(
    (f"{T} < 4", code(TG, "( ( TSh ` ( CFst ` x ) ) NPair ( TSh ` ( CSnd ` x ) ) )")),
    (f"{T} < 6", "x"),
    (f"{T} < 8", code(TG, f"( {G1} NPair {G2} )")),
    (f"{T} < ; 1 0", code(TG, GA)),
    "x")),
  "Define the shift of free variables in a formula, see ~ df-tsh .")
S = "( k TSubst u )"
d("FSubst", "fsubst", "g k u x", frecs("( k e. NN0 , u e. NN0 |-> " + ifs(
    (f"{T} < 4", code(TG, f"( ( {S} ` ( CFst ` x ) ) NPair ( {S} ` ( CSnd ` x ) ) )")),
    (f"{T} < 6", "x"),
    (f"{T} < 8", code(TG, f"( ( k {G1} u ) NPair ( k {G2} u ) )")),
    (f"{T} < ; 1 0", code(TG, f"( ( k + 1 ) {GA} ( TBSh ` u ) )")),
    "x") + " )"),
  "Define substitution in a formula: ` ( K ( FSubst `` A ) U ) ` is the "
  "formula ` A ` with the bound variable of index ` K ` replaced by the term "
  "` U ` .  Under a quantifier the index is raised by one and the bound "
  "variables of the term are shifted.")

src = open(SRC, encoding="utf-8").read()
body = re.sub(r"\$\(.*?\$\)", " ", src, flags=re.S)
toks = set(body.split())
out = []
tdefs = []
seen = {"NPair"}
for i, (tok, lab, dv, rhs, text, alt, latex) in enumerate(D):
    if i in SEC:
        title, stext = SEC[i]
        bar = "=-" * 39 + "="
        out += ["", "$(", bar, "  " + title, bar]
        if stext:
            out += ["", "  " + stext]
        out += ["$)", ""]
    assert tok not in toks, tok
    assert "c" + lab not in toks and "df-" + lab not in toks, lab
    # Soundness shape: the new constant does not occur on the right, every
    # other new constant on the right was defined earlier, every variable on
    # the right is one of the declared bound dummies.
    r = rhs.split()
    assert tok not in r, tok
    for w in r:
        assert w in toks or w in seen, (tok, w)
    used = {w for w in r if w in ("x", "y", "g", "k", "u", "n", "t", "p")}
    assert used == set(dv.split()), (tok, used, dv)
    seen.add(tok)
    out += [f"  $c {tok} $.", ""]
    out += textwrap.wrap(f"$( Extend class notation with the constant ` {tok} ` . $)", 77,
                         initial_indent="  ", subsequent_indent="     ", break_on_hyphens=False)
    out += [f"  c{lab} $a class {tok} $.", "", "  ${"]
    if dv and len(dv.split()) > 1:
        out += [f"    $d {dv} $."]
    out += textwrap.wrap(f"$( {text}  {MARK} $)", 75, initial_indent="    ",
                         subsequent_indent="       ", break_on_hyphens=False, break_long_words=False)
    out += textwrap.wrap(f"df-{lab} $a |- {tok} = {rhs} $.", 73, initial_indent="    ",
                         subsequent_indent="      ", break_on_hyphens=False, break_long_words=False)
    out += ["  $}", ""]
    q = '"' if "'" in alt else "'"
    tdefs += [f'htmldef "{tok}" as {q}{tok} {q};' if False else f"htmldef \"{tok}\" as '{tok} ';",
              f" althtmldef \"{tok}\" as '{alt} ';",
              f" latexdef \"{tok}\" as \"{latex}\";"]
text = "\n".join(out) + "\n"
m = "\n$(\n" + "=-" * 39 + "=\n  Recursion over smaller nonnegative integers\n"
assert src.count(m) == 1
src = src.replace(m, "\n" + text.rstrip("\n") + "\n\n" + m)
t = ' latexdef "NPair" as "\\mathrm{NPair}";\n'
assert src.count(t) == 1
src = src.replace(t, t + "\n".join(tdefs) + "\n")
open(OUT, "w", encoding="utf-8").write(src)
print(text)
