"""The Kleene normal form theorem:  every partial recursive function is in
Kleene normal form ~ df-klnf , so ` KlNF = PartRec ` .

The proof goes through fuel functions.  A primitive recursive ` F ` with
values ` ( F `` ( n NCPair k ) ) ` describes the partial function that maps
` n ` to ` m ` when ` ( F `` ( n NCPair k ) ) = ( m + 1 ) ` for some fuel
` k ` ; the value ` 0 ` means "no result with this fuel".  The fuel function
is monotone when a result, once reached, stays the same for more fuel.  The
partial functions with a monotone primitive recursive fuel function contain
the primitive recursive functions and are closed under composition, pairing,
primitive recursion and minimization, and each of them is in Kleene normal
form (search for the least fuel that gives a result)."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"

_SRC = os.environ.get("SRC", os.path.join(os.path.dirname(os.path.dirname(
    HERE)), "mm", "set.mm"))
_LINES = open(_SRC, encoding="utf-8").read().split("\n")
DB = Db("\n".join(_LINES[:anchorEnd(_LINES, "df-klnf") + 1]))


def norm(s):
    """Normalizes spacing and writes conjunctions."""
    return " ".join(s.replace("&", "/\\").split())


def T(label, text, concl, steps, dv=(), hyps=(), skip=()):
    """Packs one theorem, adding ` |- ` to formulas."""
    out = []
    for st in steps:
        if len(st) > 3:
            out.append((st[0], st[1], st[2], "|- " + norm(st[3])))
        else:
            out.append(st)
    dv = list(dv)
    stmt = norm(concl) + " " + " ".join(norm(h) for _, h in hyps)
    toks = set(stmt.split())
    used = {t for t in toks if t in DB.vars}
    for group, marker in BOUND:
        if marker in stmt:
            g = group.split()
            dv.append(f"$d {group} $.")
            for v in sorted(used - set(g) - set(skip)):
                dv.append(f"$d {group} {v} $.")
    import textwrap
    for n, h in hyps:
        w = textwrap.wrap(f"{label}.{n} $e |- {norm(h)} $.", 75,
                          break_long_words=False, break_on_hyphens=False)
        if any(len(x) > 73 for x in w[1:]):
            raise ValueError(f"{label}.{n}: hypothesis line too long")
    return dict(
        label=label, lean=None, text=text,
        hyps=[(n, "|- " + norm(h)) for n, h in hyps],
        concl="|- " + norm(concl), steps=out, dvlines=dv,
    )


# Bound variables of the recurring classes, with a marker substring.
BOUND = [("p q r", "A. p e. NN0 A. q e. NN0 A. r e. NN0"),
         ("d h o", "{ <. d , h >. | ( ( d e. NN0 /\\ h e. NN0 ) /\\ E. o e. NN0")]


# Congruence closure:  equality deduction steps from leaf equalities.
CONG = {
    "cfv": {("F",): "fveq1d", ("A",): "fveq2d", ("F", "A"): "fveq12d"},
    "co": {("A",): "oveq1d", ("B",): "oveq2d", ("A", "B"): "oveq12d"},
    "wceq": {("A",): "eqeq1d", ("B",): "eqeq2d", ("A", "B"): "eqeq12d"},
    "wne": {("A",): "neeq1d", ("B",): "neeq2d", ("A", "B"): "neeq12d"},
    "wcel": {("A",): "eleq1d", ("B",): "eleq2d", ("A", "B"): "eleq12d"},
    "wbr": {("A",): "breq1d", ("B",): "breq2d", ("A", "B"): "breq12d",
            ("R",): "breqd"},
    "wa": {("ph",): "anbi1d", ("ps",): "anbi2d", ("ph", "ps"): "anbi12d"},
    "w3a": {("ph",): "3anbi1d", ("ps",): "3anbi2d", ("ch",): "3anbi3d",
            ("ph", "ps"): "3anbi12d", ("ph", "ch"): "3anbi13d",
            ("ps", "ch"): "3anbi23d", ("ph", "ps", "ch"): "3anbi123d"},
    "wi": {("ph",): "imbi1d", ("ps",): "imbi2d", ("ph", "ps"): "imbi12d"},
    "wn": {("ph",): "notbid"},
    "wo": {("ph",): "orbi1d", ("ps",): "orbi2d", ("ph", "ps"): "orbi12d"},
    "wb": {("ph", "ps"): "bibi12d"},
    "wral": {("ph",): "ralbidv", ("A",): "raleqdv",
             ("A", "ph"): "raleqbidv"},
    "wrex": {("ph",): "rexbidv", ("A",): "rexeqdv",
             ("A", "ph"): "rexeqbidv"},
    "copab": {("ph",): "opabbidv"},
    "cab": {("ph",): "abbidv"},
    "crab": {("ph",): "rabbidv", ("A",): "rabeqdv", ("A", "ph"): "rabeqbidv"},
    "cmpt": {("B",): "mpteq2dv", ("A",): "mpteq1d", ("A", "B"): "mpteq12dv"},
    "cmpo": {("C",): "mpoeq3dv"},
    "cif": {("ph",): "ifbid", ("A",): "ifeq1d", ("B",): "ifeq2d",
            ("A", "B"): "ifeq12d", ("ph", "A"): "ifbieq1d",
            ("ph", "B"): "ifbieq2d", ("ph", "A", "B"): "ifbieq12d"},
    "cseq": {("M",): "seqeq1d", (".+",): "seqeq2d", ("F",): "seqeq3d"},
    "csn": {("A",): "sneqd"},
    "cxp": {("A",): "xpeq1d", ("B",): "xpeq2d", ("A", "B"): "xpeq12d"},
    "cun": {("A",): "uneq1d", ("B",): "uneq2d", ("A", "B"): "uneq12d"},
    "cinf": {("A",): "infeq1d"},
    "csu": {("B",): "sumeq2dv", ("A",): "sumeq1d"},
    "wal": {("ph",): "albidv"},
    "wex": {("ph",): "exbidv"},
}
_COUNT = [0]


def tree(kind, s):
    return DB.parse(kind, norm(s).split(), DB.globals)


def rend(t):
    return " ".join(DB.render(t))


def kindOf(label, var):
    for h in DB.asserts[label][0]:
        if h[0] == "f" and h[2][1] == var:
            return h[2][0]
    raise KeyError(var)


def cong(tag, ctx, lhs, rhs, facts, kind="class"):
    """Steps proving ` ( ctx -> lhs = rhs ) ` (or ` <-> ` for wffs) from
    ` facts ` , a dict from (lhs, rhs) string pairs to step names.  Returns
    (steps, name of the last step)."""
    ctx = norm(ctx)
    keyed = {(norm(a), norm(b)): n for (a, b), n in facts.items()}
    steps = []

    def go(k, lt, rt):
        if lt == rt:
            return None
        ls, rs = rend(lt), rend(rt)
        if (ls, rs) in keyed:
            return keyed[(ls, rs)]
        if lt[0] != rt[0] or lt[0] not in CONG:
            raise ValueError(f"cong {tag}: cannot relate `{ls}` and `{rs}`")
        label = lt[0]
        order = [h[2][1] for h in DB.asserts[label][0] if h[0] == "f"]
        changed = []
        names = {}
        for v in order:
            vk = kindOf(label, v)
            if vk == "setvar":
                if lt[1][v] != rt[1][v]:
                    raise ValueError(f"cong {tag}: bound variable differs")
                continue
            n = go(vk, lt[1][v], rt[1][v])
            if n is not None:
                changed.append(v)
                names[v] = n
        if not changed:
            return None
        table = CONG[label]
        keys = [k for k in table if set(k) == set(changed)]
        if not keys:
            raise ValueError(f"cong {tag}: no lemma for {label} {changed}")
        key = keys[0]
        _COUNT[0] += 1
        name = f"{tag}c{_COUNT[0]}"
        rel = "=" if k == "class" else "<->"
        steps.append((name, table[key], " ".join(names[v] for v in key),
                      f"( {ctx} -> ( {ls} {rel} {rs} ) )" if k == "wff"
                      else f"( {ctx} -> {ls} = {rs} )"))
        return name

    last = go(kind, tree(kind, lhs), tree(kind, rhs))
    return steps, last


# Fuel functions.
def FV(f, a, b):
    """The value ` ( f `` ( a NCPair b ) ) ` ."""
    return f"( {f} ` ( {a} NCPair {b} ) )"


def GF(f):
    """The partial function described by the fuel function ` f ` ."""
    return (f"{{ <. d , h >. | ( ( d e. NN0 & h e. NN0 ) & E. o e. NN0 "
            f"{FV(f, 'd', 'o')} = ( h + 1 ) ) }}")


def MOB(f, n="p", k="q", l="r"):
    return (f"( ( {FV(f, n, k)} =/= 0 & {k} <_ {l} ) -> {FV(f, n, l)} = "
            f"{FV(f, n, k)} )")


def MO(f):
    """The fuel function ` f ` is monotone."""
    return f"A. p e. NN0 A. q e. NN0 A. r e. NN0 {MOB(f)}"


def BR(f, a, b, k="o"):
    return (f"( ( {a} e. NN0 & {b} e. NN0 ) & E. {k} e. NN0 {FV(f, a, k)} = "
            f"( {b} + 1 ) )")


CB = "( d = A & h = B )"
s1, n1 = cong("s", CB, f"E. o e. NN0 {FV('F', 'd', 'o')} = ( h + 1 )",
              f"E. o e. NN0 {FV('F', 'A', 'o')} = ( B + 1 )",
              {("d", "A"): "h1", ("h", "B"): "h2"}, "wff")
klnffubr = T(
    "klnffubr",
    "Lemma for ~ partrecssklnf :  the partial function described by a fuel "
    "function ` F ` relates ` A ` to ` B ` when some fuel ` k ` gives the "
    "value ` ( B + 1 ) ` at the pair of ` A ` and ` k ` .",
    f"( A {GF('F')} B <-> {BR('F', 'A', 'B')} )",
    [
        ("h1", "simpl", "", f"( {CB} -> d = A )"),
        ("h2", "simpr", "", f"( {CB} -> h = B )"),
    ] + s1 + [
        ("e", "eqid", "", f"{GF('F')} = {GF('F')}"),
        ("qed", "brab2a", f"{n1} e"),
    ],
    dv=["$d d h o A $.", "$d d h o B $.", "$d d h o F $."],
)


MF = MO("F")
NKL = "( N e. NN0 & K e. NN0 & L e. NN0 )"
sa, na = cong("a", "p = N", MOB("F"), MOB("F", "N"), {("p", "N"): "i1"}, "wff")
sb, nb = cong("b", "q = K", MOB("F", "N"), MOB("F", "N", "K"),
              {("q", "K"): "i2"}, "wff")
sc, nc = cong("c", "r = L", MOB("F", "N", "K"), MOB("F", "N", "K", "L"),
              {("r", "L"): "i3"}, "wff")
klnfmo = T(
    "klnfmo",
    "Lemma for ~ partrecssklnf :  a monotone fuel function keeps a nonzero "
    "value when the fuel grows.",
    f"( ( {MF} & {NKL} ) -> {MOB('F', 'N', 'K', 'L')} )",
    [
        ("i1", "id", "", "( p = N -> p = N )"),
        ("i2", "id", "", "( q = K -> q = K )"),
        ("i3", "id", "", "( r = L -> r = L )"),
    ] + sa + sb + sc + [
        ("d", "rspc3v", f"{na} {nb} {nc}", f"( {NKL} -> ( {MF} -> "
         f"{MOB('F', 'N', 'K', 'L')} ) )"),
        ("qed", "impcom", "d"),
    ],
    dv=["$d p q r F $.", "$d p q r N $.", "$d p q r K $.", "$d p q r L $."],
)


def moadd(label, s, ge, txt):
    C = f"( ( {MF} & {NKL} ) & {FV('F', 'N', 'K')} =/= 0 )"
    return T(
        label,
        "Lemma for ~ partrecssklnf :  a monotone fuel function keeps a "
        f"nonzero value when the fuel ` K ` is replaced by ` {txt} ` .",
        f"( {C} -> {FV('F', 'N', s)} = {FV('F', 'N', 'K')} )",
        [
            ("a", "simpll", "", f"( {C} -> {MF} )"),
            ("b", "simplr", "", f"( {C} -> {NKL} )"),
            ("b1", "simp1d", "b"),
            ("b2", "simp2d", "b"),
            ("b3", "simp3d", "b"),
            ("c", "nn0addcl", "", f"( ( {s.split()[1]} e. NN0 & "
             f"{s.split()[3]} e. NN0 ) -> {s} e. NN0 )"),
            ("c1", "syl2anc", "b2 b3 c" if s.split()[1] == "K" else "b3 b2 c"),
            ("d", "3jca", "b1 b2 c1"),
            ("e", "klnfmo", "", f"( ( {MF} & ( N e. NN0 & K e. NN0 & {s} e. "
             f"NN0 ) ) -> {MOB('F', 'N', 'K', s)} )"),
            ("f", "syl2anc", "a d e"),
            ("g", "simpr", "", f"( {C} -> {FV('F', 'N', 'K')} =/= 0 )"),
            ("h", "nn0red", "b2"),
            ("h2", ge, "", f"( ( K e. RR & L e. NN0 ) -> K <_ {s} )"),
            ("h3", "syl2anc", "h b3 h2"),
            ("i", "jca", "g h3"),
            ("qed", "mpd", "i f"),
        ],
    )


klnfmoadd1 = moadd("klnfmoadd1", "( K + L )", "nn0addge1", "( K + L )")
klnfmoadd2 = moadd("klnfmoadd2", "( L + K )", "nn0addge2", "( L + K )")

YZ = "( Y e. NN0 & Z e. NN0 )"
EQ2 = f"( {FV('F', 'N', 'K')} = ( Y + 1 ) & {FV('F', 'N', 'L')} = ( Z + 1 ) )"
C4 = f"( ( {MF} & {NKL} & {YZ} ) & {EQ2} )"
klnffuneq = T(
    "klnffuneq",
    "Lemma for ~ partrecssklnf :  two fuels that give results for the same "
    "input under a monotone fuel function give the same result.",
    f"( ( {MF} & {NKL} & {YZ} ) -> ( {EQ2} -> Y = Z ) )",
    [
        ("a", "simpl1", "", f"( {C4} -> {MF} )"),
        ("b", "simpl2", "", f"( {C4} -> {NKL} )"),
        ("y", "simpl3", "", f"( {C4} -> {YZ} )"),
        ("y1", "simpld", "y"),
        ("y2", "simprd", "y"),
        ("e1", "simprl", "", f"( {C4} -> {FV('F', 'N', 'K')} = ( Y + 1 ) )"),
        ("e2", "simprr", "", f"( {C4} -> {FV('F', 'N', 'L')} = ( Z + 1 ) )"),
        ("p1", "nn0p1nn", "", "( Y e. NN0 -> ( Y + 1 ) e. NN )"),
        ("p2", "syl", "y1 p1"),
        ("p3", "nnne0", "", "( ( Y + 1 ) e. NN -> ( Y + 1 ) =/= 0 )"),
        ("p4", "syl", "p2 p3"),
        ("p5", "eqnetrd", "e1 p4"),
        ("q1", "nn0p1nn", "", "( Z e. NN0 -> ( Z + 1 ) e. NN )"),
        ("q2", "syl", "y2 q1"),
        ("q3", "nnne0", "", "( ( Z + 1 ) e. NN -> ( Z + 1 ) =/= 0 )"),
        ("q4", "syl", "q2 q3"),
        ("q5", "eqnetrd", "e2 q4"),
        ("ab", "jca", "a b"),
        ("m0", "jca", "ab p5"),
        ("m1a", "klnfmoadd1", "", f"( ( ( {MF} & {NKL} ) & {FV('F', 'N', 'K')} "
         f"=/= 0 ) -> {FV('F', 'N', '( K + L )')} = {FV('F', 'N', 'K')} )"),
        ("m1", "syl", "m0 m1a"),
        ("b1", "simp1d", "b"),
        ("b2", "simp2d", "b"),
        ("b3", "simp3d", "b"),
        ("b4", "3jca", "b1 b3 b2", f"( {C4} -> ( N e. NN0 & L e. NN0 & K e. NN0 ) )"),
        ("ab2", "jca", "a b4"),
        ("m2b", "jca", "ab2 q5"),
        ("m2a", "klnfmoadd2", "", f"( ( ( {MF} & ( N e. NN0 & L e. NN0 & "
         f"K e. NN0 ) ) & {FV('F', 'N', 'L')} =/= 0 ) -> "
         f"{FV('F', 'N', '( K + L )')} = {FV('F', 'N', 'L')} )"),
        ("m2", "syl", "m2b m2a"),
        ("t1", "eqtr3d", "m1 m2"),
        ("t2", "eqtr3d", "e1 t1"),
        ("t3", "eqtrd", "t2 e2"),
        ("c1", "nn0cnd", "y1"),
        ("c2", "nn0cnd", "y2"),
        ("c3", "1cnd", "", f"( {C4} -> 1 e. CC )"),
        ("c4", "addcan2d", "c1 c2 c3"),
        ("c5", "mpbid", "t3 c4"),
        ("qed", "ex", "c5"),
    ],
)

D3 = "( ( x e. NN0 & y e. NN0 ) & z e. NN0 )"
EX2 = (f"( E. o e. NN0 {FV('F', 'x', 'o')} = ( y + 1 ) & E. l e. NN0 "
       f"{FV('F', 'x', 'l')} = ( z + 1 ) )")
P5 = f"( {MF} & {D3} )"
Q5 = f"( {P5} & ( o e. NN0 & l e. NN0 ) )"
IN2 = f"( {FV('F', 'x', 'o')} = ( y + 1 ) & {FV('F', 'x', 'l')} = ( z + 1 ) )"
klnffunlem = T(
    "klnffunlem",
    "Lemma for ~ klnffun .",
    f"( {P5} -> ( {EX2} -> y = z ) )",
    [
        ("q1", "simpll", "", f"( {Q5} -> {MF} )"),
        ("q2a", "simplr", "", f"( {Q5} -> {D3} )"),
        ("q2b", "simpld", "q2a"),
        ("q2c", "simpld", "q2b"),
        ("q2d", "simprd", "q2b"),
        ("q2e", "simprd", "q2a"),
        ("q3", "simprl", "", f"( {Q5} -> o e. NN0 )"),
        ("q4", "simprr", "", f"( {Q5} -> l e. NN0 )"),
        ("q5", "3jca", "q2c q3 q4"),
        ("q6", "jca", "q2d q2e"),
        ("q7", "klnffuneq", "", f"( ( {MF} & ( x e. NN0 & o e. NN0 & l e. NN0 )"
         f" & ( y e. NN0 & z e. NN0 ) ) -> ( {IN2} -> y = z ) )"),
        ("q8", "syl3anc", "q1 q5 q6 q7"),
        ("q9", "rexlimdvva", "q8"),
        ("q10", "reeanv", "", f"( E. o e. NN0 E. l e. NN0 {IN2} <-> {EX2} )"),
        ("qed", "biimtrrid", "q10 q9"),
    ],
    dv=["$d o l x y z F $.", "$d k l p q r $."],
)

XX = f"( x {GF('F')} y & x {GF('F')} z )"
se, ne = cong("e3", "o = l", f"{FV('F', 'x', 'o')} = ( z + 1 )",
              f"{FV('F', 'x', 'l')} = ( z + 1 )", {("o", "l"): "i"}, "wff")
klnffun = T(
    "klnffun",
    "Lemma for ~ partrecssklnf :  the partial function described by a "
    "monotone fuel function is a function.",
    f"( {MF} -> Fun {GF('F')} )",
    [
        ("b1", "klnffubr", "", f"( x {GF('F')} y <-> {BR('F', 'x', 'y')} )"),
        ("b2", "klnffubr", "", f"( x {GF('F')} z <-> {BR('F', 'x', 'z')} )"),
        ("c1", "simpl", "", f"( {XX} -> x {GF('F')} y )"),
        ("c2", "sylib", "c1 b1"),
        ("c3", "simpr", "", f"( {XX} -> x {GF('F')} z )"),
        ("c4", "sylib", "c3 b2"),
        ("d1", "simpld", "c2"),
        ("d2", "simpld", "c4"),
        ("d3", "simprd", "d2"),
        ("d4", "jca", "d1 d3"),
        ("e1", "simprd", "c2"),
        ("e2", "simprd", "c4"),
        ("i", "id", "", "( o = l -> o = l )"),
    ] + se + [
        ("e4", "cbvrexvw", ne, f"( E. o e. NN0 {FV('F', 'x', 'o')} = ( z + 1 ) "
         f"<-> E. l e. NN0 {FV('F', 'x', 'l')} = ( z + 1 ) )"),
        ("e5", "sylib", "e2 e4"),
        ("e6", "jca", "e1 e5"),
        ("f1", "klnffunlem", "", f"( {P5} -> ( {EX2} -> y = z ) )"),
        ("v1", "simpl", "", f"( ( {MF} & {XX} ) -> {MF} )"),
        ("v2", "adantl", "d4", f"( ( {MF} & {XX} ) -> {D3} )"),
        ("v3", "adantl", "e6", f"( ( {MF} & {XX} ) -> {EX2} )"),
        ("v4", "syl2anc", "v1 v2 f1"),
        ("v5", "mpd", "v3 v4"),
        ("v6", "ex", "v5"),
        ("v7", "alrimiv", "v6", f"( {MF} -> A. z ( {XX} -> y = z ) )"),
        ("v8", "alrimiv", "v7", f"( {MF} -> A. y A. z ( {XX} -> y = z ) )"),
        ("v9", "alrimiv", "v8", f"( {MF} -> A. x A. y A. z ( {XX} -> y = z ) )"),
        ("r1", "relopab", "", f"Rel {GF('F')}"),
        ("r2", "a1i", "r1", f"( {MF} -> Rel {GF('F')} )"),
        ("r3", "jca", "r2 v9"),
        ("r4", "dffun2", "", f"( Fun {GF('F')} <-> ( Rel {GF('F')} & A. x A. y "
         f"A. z ( {XX} -> y = z ) ) )"),
        ("qed", "sylibr", "r3 r4"),
    ],
    dv=["$d o l x y z F $.", "$d o l x y z p q r $.", "$d x y z d h o $."],
)



def M(a, x="x"):
    """The mapping ` ( x e. NN0 |-> a ) ` ."""
    return f"( {x} e. NN0 |-> {a} )"


def PR(a, x="x"):
    return f"{M(a, x)} e. PrimRec"


def PRED(t):
    """The predecessor of ` t ` , cut off at ` 0 ` ."""
    return f"if ( {t} = 0 , 0 , ( {t} - 1 ) )"


def subst(expr, var, val):
    return " ".join(val if w == var else w for w in norm(expr).split())


def setex(tag, expr):
    """Closed steps ` tag ` : ` expr e. _V ` ."""
    t = tree("class", expr)
    e = rend(t)
    lab = t[0]
    if lab == "cfv":
        return [(tag, "fvex", "", f"{e} e. _V")]
    if lab == "co":
        return [(tag, "ovex", "", f"{e} e. _V")]
    if lab == "cc0":
        return [(tag, "c0ex", "")]
    if lab == "c1":
        return [(tag, "1ex", "")]
    if lab == "cif":
        a, b = rend(t[1]["A"]), rend(t[1]["B"])
        return setex(tag + "a", a) + setex(tag + "b", b) + [
            (tag, "ifex", f"{tag}a {tag}b", f"{e} e. _V")]
    if lab == "cinf":
        return [(tag + "o", "ltso", ""),
                (tag, "infex", f"{tag}o", f"{e} e. _V")]
    raise ValueError(f"setex: {e}")


def evalmpt(tag, ctx, var, body, arg, argcl, facts=None, final=None):
    """Steps proving ` ( ctx -> ( ( var e. NN0 |-> body ) `` arg ) = final ) `
    where ` final ` is the body at ` arg ` , rewritten by ` facts ` (pairs
    of strings and step names proving ` ( ctx -> lhs = rhs ) ` ).  Returns
    (steps, name, final)."""
    m = M(body, var)
    sub = subst(body, var, arg)
    hs, hn = cong(tag + "h", f"{var} = {arg}", body, sub,
                  {(var, arg): tag + "i"})
    out = [
        (tag + "m", "eqid", "", f"{m} = {m}"),
        (tag + "i", "id", "", f"( {var} = {arg} -> {var} = {arg} )"),
    ] + hs + setex(tag + "e", sub) + [
        (tag + "v", "a1i", tag + "e", f"( {ctx} -> {sub} e. _V )"),
        (tag + "f", "fvmptd3", f"{tag}m {hn} {argcl} {tag}v",
         f"( {ctx} -> ( {m} ` {arg} ) = {sub} )"),
    ]
    if not facts:
        return out, tag + "f", sub
    ss, sn = cong(tag + "s", ctx, sub, final, facts)
    out += ss + [(tag, "eqtrd", f"{tag}f {sn}")]
    return out, tag, final


def prim(tag, ctx, var, expr, facts):
    """Steps proving ` ( ctx -> ( var e. NN0 |-> expr ) e. PrimRec ) ` .
    ` facts ` maps class strings ` F ` to steps ` ( ctx -> F e. PrimRec ) `
    and expression strings to steps for their mappings.  Returns (steps,
    name)."""
    out = []
    cnt = [0]
    keyed = {norm(a): b for a, b in facts.items()}

    def new():
        cnt[0] += 1
        return f"{tag}{cnt[0]}"

    def go(t):
        e = rend(t)
        if e in keyed and not e[0].isupper():
            return keyed[e]
        lab, kids = t
        n = new()
        goal = f"( {ctx} -> {PR(e, var)} )"
        if lab == "cv" and e == var:
            out.append((n + "a", "primrecmptid", "", PR(var, var)))
            out.append((n, "a1i", n + "a", goal))
            return n
        if lab in ("cc0", "c1", "c2"):
            num = {"cc0": "0", "c1": "1", "c2": "2"}[lab]
            out.append((n + "k", f"{num}nn0", ""))
            out.append((n + "c", "primrecmptconst", "",
                        f"( {num} e. NN0 -> {PR(num, var)} )"))
            out.append((n + "a", "ax-mp", f"{n}k {n}c"))
            out.append((n, "a1i", n + "a", goal))
            return n
        if lab == "cfv":
            f, a = rend(kids["F"]), rend(kids["A"])
            if f in ("NC1st", "NC2nd"):
                sa = go(kids["A"])
                ref = "primrecmpt1st" if f == "NC1st" else "primrecmpt2nd"
                out.append((n + "l", ref, "",
                            f"( {PR(a, var)} -> {goal[len(ctx) + 6:-2]} )"))
                out.append((n, "syl", f"{sa} {n}l"))
                return n
            sa = go(kids["A"])
            out.append((n + "l", "primrecmptco", "",
                        f"( ( {PR(a, var)} & {f} e. PrimRec ) -> "
                        f"{PR(e, var)} )"))
            out.append((n, "syl2anc", f"{sa} {keyed[f]} {n}l"))
            return n
        if lab == "co":
            op = rend(kids["F"])
            a, b = rend(kids["A"]), rend(kids["B"])
            ref = {"NCPair": "primrecmptpair", "+": "primrecmptadd",
                   "x.": "primrecmptmul"}[op]
            sa, sb = go(kids["A"]), go(kids["B"])
            out.append((n + "l", ref, "", f"( ( {PR(a, var)} & {PR(b, var)} ) "
                        f"-> {PR(e, var)} )"))
            out.append((n, "syl2anc", f"{sa} {sb} {n}l"))
            return n
        if lab == "cif":
            c = kids["ph"]
            a, b = rend(kids["A"]), rend(kids["B"])
            cl = c[0]
            ca, cb = rend(c[1]["A"]), rend(c[1]["B"])
            if cl == "wceq" and cb == "0" and a == "0" and \
                    b == f"( {ca} - 1 )":
                sa = go(c[1]["A"])
                hs, hn = cong(n + "h", f"( {ca} e. NN0 & n = {ca} )",
                              PRED("n"), PRED(ca), {("n", ca): n + "i"})
                out.extend([
                    (n + "i", "simpr", "", f"( ( {ca} e. NN0 & n = {ca} ) -> "
                     f"n = {ca} )"),
                ] + hs + [
                    (n + "p", "primrecpred", "", PR(PRED("n"), "n")),
                    (n + "l", "primrecmptsb1", hn, f"( ( {PR(PRED('n'), 'n')} "
                     f"& {PR(ca, var)} ) -> {PR(e, var)} )"),
                    (n + "q", "a1i", n + "p", f"( {ctx} -> "
                     f"{PR(PRED('n'), 'n')} )"),
                    (n, "syl2anc", f"{n}q {sa} {n}l"),
                ])
                return n
            if cl == "wceq" and cb == "0":
                sc, sa, sb = go(c[1]["A"]), go(kids["A"]), go(kids["B"])
                out.append((n + "l", "primrecmptif0", "",
                            f"( ( {PR(ca, var)} & {PR(a, var)} & {PR(b, var)} )"
                            f" -> {PR(e, var)} )"))
                out.append((n, "syl3anc", f"{sc} {sa} {sb} {n}l"))
                return n
            ref = {"wceq": "primrecmptifeq", "wbr": None}[cl]
            if cl == "wbr":
                ref = {"<_": "primrecmptifle", "<": "primrecmptiflt"}[
                    rend(c[1]["R"])]
            s1, s2 = go(c[1]["A"]), go(c[1]["B"])
            s3, s4 = go(kids["A"]), go(kids["B"])
            out.append((n + "x", "jca", f"{s1} {s2}"))
            out.append((n + "y", "jca", f"{s3} {s4}"))
            out.append((n + "l", ref, "", f"( ( ( {PR(ca, var)} & "
                        f"{PR(cb, var)} ) & ( {PR(a, var)} & {PR(b, var)} ) ) "
                        f"-> {PR(e, var)} )"))
            out.append((n, "syl2anc", f"{n}x {n}y {n}l"))
            return n
        raise ValueError(f"prim: {e}")

    name = go(tree("class", expr))
    return out, name


FU = f"{{ w | E. e e. PrimRec ( {MO('e')} & w = {GF('e')} ) }}"
sw, nw = cong("w", f"w = {GF('F')}", f"E. e e. PrimRec ( {MO('e')} & w = "
              f"{GF('e')} )", f"E. e e. PrimRec ( {MO('e')} & {GF('F')} = "
              f"{GF('e')} )", {("w", GF("F")): "wi"}, "wff")
se, ne = cong("v", "e = F", f"( {MO('e')} & {GF('F')} = {GF('e')} )",
              f"( {MO('F')} & {GF('F')} = {GF('F')} )", {("e", "F"): "vi"},
              "wff")
PF = f"( F e. PrimRec & {MF} )"
klnffuel = T(
    "klnffuel",
    "Lemma for ~ partrecssklnf :  the partial function described by a "
    "monotone primitive recursive fuel function belongs to the class of "
    "such partial functions.",
    f"( {PF} -> {GF('F')} e. {FU} )",
    [
        ("a", "opabssxp", "", f"{GF('F')} C_ ( NN0 X. NN0 )"),
        ("b0", "nn0ex", ""),
        ("b", "xpex", "b0 b0", "( NN0 X. NN0 ) e. _V"),
        ("c", "ssexi", "b a"),
        ("wi", "id", "", f"( w = {GF('F')} -> w = {GF('F')} )"),
    ] + sw + [
        ("d0", "elabg", nw, f"( {GF('F')} e. _V -> ( {GF('F')} e. {FU} <-> "
         f"E. e e. PrimRec ( {MO('e')} & {GF('F')} = {GF('e')} ) ) )"),
        ("d", "ax-mp", "c d0"),
        ("vi", "id", "", "( e = F -> e = F )"),
    ] + se + [
        ("f0", "rspcev", ne, f"( ( F e. PrimRec & ( {MF} & {GF('F')} = "
         f"{GF('F')} ) ) -> E. e e. PrimRec ( {MO('e')} & {GF('F')} = "
         f"{GF('e')} ) )"),
        ("f1", "eqid", "", f"{GF('F')} = {GF('F')}"),
        ("f2", "simpr", "", f"( {PF} -> {MF} )"),
        ("f3", "a1i", "f1", f"( {PF} -> {GF('F')} = {GF('F')} )"),
        ("f4", "jca", "f2 f3"),
        ("f5", "simpl", "", f"( {PF} -> F e. PrimRec )"),
        ("f6", "syl2anc", "f5 f4 f0"),
        ("qed", "sylibr", "f6 d"),
    ],
    dv=["$d e w F $."],
)

sw2, nw2 = cong("w", "w = A", f"E. e e. PrimRec ( {MO('e')} & w = "
                f"{GF('e')} )", f"E. e e. PrimRec ( {MO('e')} & A = "
                f"{GF('e')} )", {("w", "A"): "wi"}, "wff")
klnfelfu = T(
    "klnfelfu",
    "Lemma for ~ partrecssklnf :  membership in the class of partial "
    "functions described by monotone primitive recursive fuel functions.",
    f"( A e. V -> ( A e. {FU} <-> E. e e. PrimRec ( {MO('e')} & A = "
    f"{GF('e')} ) ) )",
    [
        ("wi", "id", "", "( w = A -> w = A )"),
    ] + sw2 + [
        ("qed", "elabg", nw2, f"( A e. V -> ( A e. {FU} <-> E. e e. PrimRec ( "
         f"{MO('e')} & A = {GF('e')} ) ) )"),
    ],
    dv=["$d e w A $."],
)

klnfpred = T(
    "klnfpred",
    "Lemma for ~ partrecssklnf :  a nonzero nonnegative integer is the "
    "successor of its predecessor.",
    f"( ( A e. NN0 & A =/= 0 ) -> ( {PRED('A')} e. NN0 & A = "
    f"( {PRED('A')} + 1 ) ) )",
    [
        ("a", "simpl", "", "( ( A e. NN0 & A =/= 0 ) -> A e. NN0 )"),
        ("b", "prlempredcl", "", f"( A e. NN0 -> {PRED('A')} e. NN0 )"),
        ("c", "syl", "a b"),
        ("d", "simpr", "", "( ( A e. NN0 & A =/= 0 ) -> A =/= 0 )"),
        ("e", "ifnefalse", "", f"( A =/= 0 -> {PRED('A')} = ( A - 1 ) )"),
        ("f", "syl", "d e"),
        ("g", "oveq1d", "f", f"( ( A e. NN0 & A =/= 0 ) -> ( {PRED('A')} + 1 )"
         " = ( ( A - 1 ) + 1 ) )"),
        ("h", "nn0cnd", "a"),
        ("i", "1cnd", "", "( ( A e. NN0 & A =/= 0 ) -> 1 e. CC )"),
        ("j", "npcand", "h i", "( ( A e. NN0 & A =/= 0 ) -> ( ( A - 1 ) + 1 ) "
         "= A )"),
        ("k", "eqtrd", "g j"),
        ("l", "eqcomd", "k"),
        ("qed", "jca", "c l"),
    ],
)

klnfpredsuc = T(
    "klnfpredsuc",
    "Lemma for ~ partrecssklnf :  the predecessor of a successor.",
    f"( A e. NN0 -> {PRED('( A + 1 )')} = A )",
    [
        ("a", "nn0p1nn", "", "( A e. NN0 -> ( A + 1 ) e. NN )"),
        ("b", "nnne0", "", "( ( A + 1 ) e. NN -> ( A + 1 ) =/= 0 )"),
        ("c", "syl", "a b"),
        ("d", "ifnefalse", "", f"( ( A + 1 ) =/= 0 -> {PRED('( A + 1 )')} = "
         "( ( A + 1 ) - 1 ) )"),
        ("e", "syl", "c d"),
        ("f", "nn0cn", "", "( A e. NN0 -> A e. CC )"),
        ("g", "ax-1cn", ""),
        ("h", "pncan", "", "( ( A e. CC & 1 e. CC ) -> ( ( A + 1 ) - 1 ) = A )"),
        ("i", "sylancl", "f g h"),
        ("qed", "eqtrd", "e i"),
    ],
)

IF0 = "if ( A = 0 , 0 , B )"
klnfifne = T(
    "klnfifne",
    "Lemma for ~ partrecssklnf :  a case distinction that is zero when "
    "` A ` is zero, and nonzero, has nonzero ` A ` and equals its second "
    "case.",
    f"( {IF0} =/= 0 -> ( A =/= 0 & {IF0} = B ) )",
    [
        ("a", "iftrue", "", f"( A = 0 -> {IF0} = 0 )"),
        ("b", "necon3i", "a", f"( {IF0} =/= 0 -> A =/= 0 )"),
        ("c", "ifnefalse", "", f"( A =/= 0 -> {IF0} = B )"),
        ("d", "syl", "b c"),
        ("qed", "jca", "b d"),
    ],
)

FUI = f"( ( A e. NN0 & B e. NN0 ) & K e. NN0 & {FV('F', 'A', 'K')} = ( B + 1 ) )"
sk, nk = cong("k", "o = K", f"{FV('F', 'A', 'o')} = ( B + 1 )",
              f"{FV('F', 'A', 'K')} = ( B + 1 )", {("o", "K"): "ki"}, "wff")
klnffubri = T(
    "klnffubri",
    "Lemma for ~ partrecssklnf :  a fuel that gives a result shows that the "
    "described partial function relates the input to the result.",
    f"( {FUI} -> A {GF('F')} B )",
    [
        ("a", "simp1", "", f"( {FUI} -> ( A e. NN0 & B e. NN0 ) )"),
        ("b", "simp2", "", f"( {FUI} -> K e. NN0 )"),
        ("c", "simp3", "", f"( {FUI} -> {FV('F', 'A', 'K')} = ( B + 1 ) )"),
        ("ki", "id", "", "( o = K -> o = K )"),
    ] + sk + [
        ("d0", "rspcev", nk, f"( ( K e. NN0 & {FV('F', 'A', 'K')} = ( B + 1 ) ) "
         f"-> E. o e. NN0 {FV('F', 'A', 'o')} = ( B + 1 ) )"),
        ("d", "syl2anc", "b c d0"),
        ("e", "jca", "a d"),
        ("f", "klnffubr", "", f"( A {GF('F')} B <-> {BR('F', 'A', 'B')} )"),
        ("qed", "sylibr", "e f"),
    ],
)



def comps(t):
    lab, kids = t
    if lab == "wa":
        return [kids["ph"], kids["ps"]]
    if lab == "w3a":
        return [kids["ph"], kids["ps"], kids["ch"]]
    raise ValueError(rend(t))


def pick(tag, ctx, path):
    """Steps ` tag ` : ` ( ctx -> X ) ` where ` X ` is the conjunct of
    ` ctx ` at ` path ` (letters l and r for the two sides of ` /\\ ` ,
    digits 1 to 3 for a triple conjunction)."""
    t = tree("wff", ctx)
    out = []
    prev = None
    for i, c in enumerate(path):
        cs = comps(t)
        idx = {"l": 0, "r": 1, "1": 0, "2": 1, "3": 2}[c]
        t = cs[idx]
        if len(cs) == 2:
            ref = "simpl" if c == "l" else "simpr"
        else:
            ref = f"simp{c}"
        name = tag if i == len(path) - 1 else f"{tag}_{i}"
        if prev is None:
            out.append((name, ref, "", f"( {norm(ctx)} -> {rend(t)} )"))
        else:
            out.append((name, ref + "d", prev))
        prev = name
    return out


def picks(ctx, spec):
    """Several ` pick ` s:  ` spec ` maps step names to paths."""
    out = []
    for name, path in spec.items():
        out += pick(name, ctx, path)
    return out


def ne0(tag, ctx, ycl, y):
    """Steps ` tag ` : ` ( ctx -> ( y + 1 ) =/= 0 ) ` from ` ycl ` :
    ` ( ctx -> y e. NN0 ) ` ."""
    return [
        (tag + "a", "nn0p1nn", "", f"( {y} e. NN0 -> ( {y} + 1 ) e. NN )"),
        (tag + "b", "nnne0", "", f"( ( {y} + 1 ) e. NN -> ( {y} + 1 ) =/= 0 )"),
        (tag + "c", "syl", f"{ycl} {tag}a"),
        (tag, "syl", f"{tag}c {tag}b"),
    ]


def fvcl(tag, ctx, f, a, b, fpr, acl, bcl):
    """Steps ` tag ` : ` ( ctx -> FV(f, a, b) e. NN0 ) ` ."""
    return [
        (tag + "p", "ncpaircl", "", f"( ( {a} e. NN0 & {b} e. NN0 ) -> "
         f"( {a} NCPair {b} ) e. NN0 )"),
        (tag + "q", "syl2anc", f"{acl} {bcl} {tag}p"),
        (tag + "r", "primrecfvcl", "", f"( ( {f} e. PrimRec & ( {a} NCPair {b} )"
         f" e. NN0 ) -> {FV(f, a, b)} e. NN0 )"),
        (tag, "syl2anc", f"{fpr} {tag}q {tag}r"),
    ]


ma, man = cong("ma", "a = p", MOB("F", "a", "b", "c"), MOB("F", "p", "b", "c"),
               {("a", "p"): "ia"}, "wff")
mb, mbn = cong("mb", "b = q", MOB("F", "p", "b", "c"), MOB("F", "p", "q", "c"),
               {("b", "q"): "ib"}, "wff")
mc, mcn = cong("mc", "c = r", MOB("F", "p", "q", "c"), MOB("F"),
               {("c", "r"): "ic"}, "wff")
klnfmoi = T(
    "klnfmoi",
    "Lemma for ~ partrecssklnf :  introduce the monotonicity of a fuel "
    "function.",
    f"( ph -> {MF} )",
    [
        ("a0", "3expia", "h", f"( ( ph & ( a e. NN0 & b e. NN0 & c e. NN0 ) ) -> "
         f"{MOB('F', 'a', 'b', 'c')} )"),
        ("a", "ralrimivvva", "a0", f"( ph -> A. a e. NN0 A. b e. NN0 A. c e. NN0 "
         f"{MOB('F', 'a', 'b', 'c')} )"),
        ("ia", "id", "", "( a = p -> a = p )"),
        ("ib", "id", "", "( b = q -> b = q )"),
        ("ic", "id", "", "( c = r -> c = r )"),
    ] + ma + mb + mc + [
        ("b", "cbvral3vw", f"{man} {mbn} {mcn}", f"( A. a e. NN0 A. b e. NN0 "
         f"A. c e. NN0 {MOB('F', 'a', 'b', 'c')} <-> {MF} )"),
        ("qed", "sylib", "a b"),
    ],
    hyps=[("h", f"( ( ph & ( a e. NN0 & b e. NN0 & c e. NN0 ) & ( "
           f"{FV('F', 'a', 'b')} =/= 0 & b <_ c ) ) -> {FV('F', 'a', 'c')} = "
           f"{FV('F', 'a', 'b')} )")],
    dv=["$d a b c ph $.", "$d a b c p q r $.", "$d a b c F $."],
    skip=("ph",),
)


PH = f"( ( F e. PrimRec & {MF} ) & ( G e. PrimRec & {MO('G')} ) )"
PHPICK = {"fpr": "ll", "mof": "lr", "gpr": "rl", "mog": "rr"}


def phparts(ctx, pre=""):
    """Steps for the four parts of ` PH ` at the start of ` ctx ` ."""
    t = tree("wff", ctx)
    path = ""
    while rend(t) != norm(PH):
        path += "1" if t[0] == "w3a" else "l"
        t = comps(t)[0]
    return picks(ctx, {pre + k: path + v for k, v in PHPICK.items()})


GXV = "( G ` x )"
BCO = f"if ( {GXV} = 0 , 0 , ( F ` ( {PRED(GXV)} NCPair ( NC2nd ` x ) ) ) )"
ECO = M(BCO)


def VCO(n, k):
    g = FV("G", n, k)
    return f"if ( {g} = 0 , 0 , ( F ` ( {PRED(g)} NCPair {k} ) ) )"


NK = "( N e. NN0 & K e. NN0 )"
ev, evn, _ = evalmpt("v", NK, "x", BCO, "( N NCPair K )", "p",
                     {("( NC2nd ` ( N NCPair K ) )", "K"): "q"}, VCO("N", "K"))
klnfcoval = T(
    "klnfcoval",
    "Lemma for ~ klnffuco :  the value of the fuel function of a "
    "composition.",
    f"( {NK} -> ( {ECO} ` ( N NCPair K ) ) = {VCO('N', 'K')} )",
    [
        ("p", "ncpaircl", "", f"( {NK} -> ( N NCPair K ) e. NN0 )"),
        ("q", "nc2ndpair", "", f"( {NK} -> ( NC2nd ` ( N NCPair K ) ) = K )"),
    ] + ev,
    dv=["$d x F $.", "$d x G $.", "$d x N $.", "$d x K $."],
)

FG = "( F e. PrimRec & G e. PrimRec )"
pc, pcn = prim("t", FG, "x", BCO, {"F": "f", "G": "g"})
klnfcopr = T(
    "klnfcopr",
    "Lemma for ~ klnffuco :  the fuel function of a composition is "
    "primitive recursive.",
    f"( {FG} -> {ECO} e. PrimRec )",
    [
        ("f", "simpl", "", f"( {FG} -> F e. PrimRec )"),
        ("g", "simpr", "", f"( {FG} -> G e. PrimRec )"),
    ] + pc,
    dv=["$d x F $.", "$d x G $.", "$d n x F G $."],
)

Y0 = PRED(FV("G", "a", "b"))
C1 = f"( {PH} & ( a e. NN0 & b e. NN0 & c e. NN0 ) )"
C2 = f"( {C1} & ( {FV(ECO, 'a', 'b')} =/= 0 & b <_ c ) )"
IFR = f"if ( {FV('G', 'a', 'b')} = 0 , 0 , ( F ` ( {Y0} NCPair c ) ) )"
w2s, w2n = cong("w2", C2, VCO("a", "c"), IFR,
                {(FV("G", "a", "c"), FV("G", "a", "b")): "gm3"})
klnfcomo = T(
    "klnfcomo",
    "Lemma for ~ klnffuco :  the fuel function of a composition is "
    "monotone.",
    f"( {PH} -> {MO(ECO)} )",
    phparts(C2) + picks(C2, {"pqr": "lr", "ne": "rl", "le": "rr"}) + [
        ("p1", "simp1d", "pqr"),
        ("q1", "simp2d", "pqr"),
        ("r1", "simp3d", "pqr"),
        ("v1", "klnfcoval", "", f"( ( a e. NN0 & b e. NN0 ) -> "
         f"{FV(ECO, 'a', 'b')} = {VCO('a', 'b')} )"),
        ("v1b", "syl2anc", "p1 q1 v1"),
        ("v2", "neeq1d", "v1b", f"( {C2} -> ( {FV(ECO, 'a', 'b')} =/= 0 <-> "
         f"{VCO('a', 'b')} =/= 0 ) )"),
        ("v3", "mpbid", "ne v2"),
        ("v4", "klnfifne", "", f"( {VCO('a', 'b')} =/= 0 -> ( "
         f"{FV('G', 'a', 'b')} =/= 0 & {VCO('a', 'b')} = "
         f"( F ` ( {Y0} NCPair b ) ) ) )"),
        ("v5", "syl", "v3 v4"),
        ("g0", "simpld", "v5"),
        ("e0", "simprd", "v5"),
        ("v6", "eqnetrrd", "e0 v3"),
        ("gm", "klnfmo", "", f"( ( {MO('G')} & ( a e. NN0 & b e. NN0 & "
         f"c e. NN0 ) ) -> {MOB('G', 'a', 'b', 'c')} )"),
        ("gm1", "syl2anc", "mog pqr gm"),
        ("gm2", "jca", "g0 le"),
        ("gm3", "mpd", "gm2 gm1"),
    ] + fvcl("gc", C2, "G", "a", "b", "gpr", "p1", "q1") + [
        ("yc0", "prlempredcl", "", f"( {FV('G', 'a', 'b')} e. NN0 -> "
         f"{Y0} e. NN0 )"),
        ("yc", "syl", "gc yc0"),
        ("fm", "klnfmo", "", f"( ( {MF} & ( {Y0} e. NN0 & b e. NN0 & "
         f"c e. NN0 ) ) -> {MOB('F', Y0, 'b', 'c')} )"),
        ("fm1", "3jca", "yc q1 r1"),
        ("fm2", "syl2anc", "mof fm1 fm"),
        ("fm3", "jca", "v6 le"),
        ("fm4", "mpd", "fm3 fm2"),
        ("w1", "klnfcoval", "", f"( ( a e. NN0 & c e. NN0 ) -> "
         f"{FV(ECO, 'a', 'c')} = {VCO('a', 'c')} )"),
        ("w1b", "syl2anc", "p1 r1 w1"),
    ] + w2s + [
        ("w3", "ifnefalse", "", f"( {FV('G', 'a', 'b')} =/= 0 -> {IFR} = "
         f"( F ` ( {Y0} NCPair c ) ) )"),
        ("w3b", "syl", "g0 w3"),
        ("t1", "eqtrd", f"w1b {w2n}"),
        ("t2", "eqtrd", "t1 w3b"),
        ("t3", "eqtrd", "t2 fm4"),
        ("t4", "eqtr4d", "t3 e0"),
        ("t5", "eqtr4d", "t4 v1b"),
        ("t6", "3impa", "t5"),
        ("qed", "klnfmoi", "t6", f"( {PH} -> {MO(ECO)} )"),
    ],
    dv=["$d x F $.", "$d x G $.", "$d a b c x F G $.", "$d a b c p q r $."],
)

AYB = "( A e. NN0 & Y e. NN0 & B e. NN0 )"
EQS = f"( {FV('G', 'A', 'K')} = ( Y + 1 ) & {FV('F', 'Y', 'L')} = ( B + 1 ) )"
CL1 = f"( {PH} & ( {AYB} & ( K e. NN0 & L e. NN0 ) ) & {EQS} )"
KL = "( K + L )"
PGK = PRED(FV("G", "A", KL))
IFY = f"if ( ( Y + 1 ) = 0 , 0 , ( F ` ( Y NCPair {KL} ) ) )"
c1s, c1n = cong("c1", CL1, VCO("A", KL), IFY,
                {(FV("G", "A", KL), "( Y + 1 )"): "gkl", (PGK, "Y"): "pr"})
prs, prn = cong("pr0", CL1, PGK, PRED("( Y + 1 )"),
                {(FV("G", "A", KL), "( Y + 1 )"): "gkl"})
klnfcolem1 = T(
    "klnfcolem1",
    "Lemma for ~ klnffuco :  fuels for the inner and the outer function "
    "add up to a fuel for the composition.",
    f"( {CL1} -> {FV(ECO, 'A', KL)} = ( B + 1 ) )",
    phparts(CL1) + picks(CL1, {"a1": "2l1", "y1": "2l2", "b1": "2l3",
                               "k1": "2rl", "l1": "2rr", "jg": "3l",
                               "jf": "3r"}) + [
        ("kl0", "nn0addcl", "", f"( ( K e. NN0 & L e. NN0 ) -> {KL} e. NN0 )"),
        ("kl", "syl2anc", "k1 l1 kl0"),
        ("val0", "klnfcoval", "", f"( ( A e. NN0 & {KL} e. NN0 ) -> "
         f"{FV(ECO, 'A', KL)} = {VCO('A', KL)} )"),
        ("val", "syl2anc", "a1 kl val0"),
    ] + ne0("yn", CL1, "y1", "Y") + ne0("bn", CL1, "b1", "B") + [
        ("gn", "eqnetrd", "jg yn"),
        ("fn", "eqnetrd", "jf bn"),
        ("g1", "3jca", "a1 k1 l1"),
        ("g2", "jca", "mog g1"),
        ("g3", "jca", "g2 gn"),
        ("g4", "klnfmoadd1", "", f"( ( ( {MO('G')} & ( A e. NN0 & K e. NN0 & "
         f"L e. NN0 ) ) & {FV('G', 'A', 'K')} =/= 0 ) -> {FV('G', 'A', KL)} = "
         f"{FV('G', 'A', 'K')} )"),
        ("g5", "syl", "g3 g4"),
        ("gkl", "eqtrd", "g5 jg"),
        ("f1", "3jca", "y1 l1 k1"),
        ("f2", "jca", "mof f1"),
        ("f3", "jca", "f2 fn"),
        ("f4", "klnfmoadd2", "", f"( ( ( {MF} & ( Y e. NN0 & L e. NN0 & "
         f"K e. NN0 ) ) & {FV('F', 'Y', 'L')} =/= 0 ) -> {FV('F', 'Y', KL)} = "
         f"{FV('F', 'Y', 'L')} )"),
        ("f5", "syl", "f3 f4"),
        ("fkl", "eqtrd", "f5 jf"),
    ] + prs + [
        ("pr1", "klnfpredsuc", "", f"( Y e. NN0 -> {PRED('( Y + 1 )')} = Y )"),
        ("pr2", "syl", "y1 pr1"),
        ("pr", "eqtrd", f"{prn} pr2"),
    ] + c1s + [
        ("c2", "ifnefalse", "", f"( ( Y + 1 ) =/= 0 -> {IFY} = "
         f"( F ` ( Y NCPair {KL} ) ) )"),
        ("c3", "syl", "yn c2"),
        ("d1", "eqtrd", f"val {c1n}"),
        ("d2", "eqtrd", "d1 c3"),
        ("qed", "eqtrd", "d2 fkl"),
    ],
    dv=["$d x F $.", "$d x G $.", "$d x A $.", "$d x K $.", "$d x L $."],
)

AKB = "( A e. NN0 & K e. NN0 & B e. NN0 )"
CL2 = f"( {PH} & {AKB} & {FV(ECO, 'A', 'K')} = ( B + 1 ) )"
YA = PRED(FV("G", "A", "K"))
klnfcolem2 = T(
    "klnfcolem2",
    "Lemma for ~ klnffuco :  a fuel for the composition gives results of "
    "the inner and the outer function.",
    f"( {CL2} -> ( A {GF('G')} {YA} & {YA} {GF('F')} B ) )",
    phparts(CL2) + picks(CL2, {"a1": "21", "k1": "22", "b1": "23",
                               "e": "3"}) + [
        ("val0", "klnfcoval", "", f"( ( A e. NN0 & K e. NN0 ) -> "
         f"{FV(ECO, 'A', 'K')} = {VCO('A', 'K')} )"),
        ("val", "syl2anc", "a1 k1 val0"),
        ("e2", "eqtr3d", "val e"),
    ] + ne0("bn", CL2, "b1", "B") + [
        ("vn", "eqnetrd", "e2 bn"),
        ("i1", "klnfifne", "", f"( {VCO('A', 'K')} =/= 0 -> ( "
         f"{FV('G', 'A', 'K')} =/= 0 & {VCO('A', 'K')} = "
         f"( F ` ( {YA} NCPair K ) ) ) )"),
        ("i2", "syl", "vn i1"),
        ("gn", "simpld", "i2"),
        ("i3", "simprd", "i2"),
    ] + fvcl("gc", CL2, "G", "A", "K", "gpr", "a1", "k1") + [
        ("j1", "klnfpred", "", f"( ( {FV('G', 'A', 'K')} e. NN0 & "
         f"{FV('G', 'A', 'K')} =/= 0 ) -> ( {YA} e. NN0 & {FV('G', 'A', 'K')} "
         f"= ( {YA} + 1 ) ) )"),
        ("j2", "syl2anc", "gc gn j1"),
        ("yc", "simpld", "j2"),
        ("ye", "simprd", "j2"),
        ("m1", "jca", "a1 yc"),
        ("m2", "3jca", "m1 k1 ye"),
        ("m3", "klnffubri", "", f"( ( ( A e. NN0 & {YA} e. NN0 ) & K e. NN0 & "
         f"{FV('G', 'A', 'K')} = ( {YA} + 1 ) ) -> A {GF('G')} {YA} )"),
        ("m4", "syl", "m2 m3"),
        ("n1", "eqtr3d", "i3 e2"),
        ("n2", "jca", "yc b1"),
        ("n3", "3jca", "n2 k1 n1"),
        ("n4", "klnffubri", "", f"( ( ( {YA} e. NN0 & B e. NN0 ) & K e. NN0 & "
         f"( F ` ( {YA} NCPair K ) ) = ( B + 1 ) ) -> {YA} {GF('F')} B )"),
        ("n5", "syl", "n3 n4"),
        ("qed", "jca", "m4 n5"),
    ],
    dv=["$d x F $.", "$d x G $.", "$d x A $.", "$d x K $.", "$d x B $."],
)


FCG = f"( {GF('F')} o. {GF('G')} )"
DC = f"( {PH} & ( a {GF('G')} y & y {GF('F')} b ) )"
QC = f"( {DC} & ( i e. NN0 & j e. NN0 ) )"
EQIJ = f"( {FV('G', 'a', 'i')} = ( y + 1 ) & {FV('F', 'y', 'j')} = ( b + 1 ) )"
RC = f"( {QC} & {EQIJ} )"
IJ = "( i + j )"
EKC = f"E. o e. NN0 {FV(ECO, 'a', 'o')} = ( b + 1 )"
E2C = f"( {PH} & a {GF(ECO)} b )"
Q2C = f"( {E2C} & i e. NN0 )"
R2C = f"( {Q2C} & {FV(ECO, 'a', 'i')} = ( b + 1 ) )"
YI = PRED(FV("G", "a", "i"))
PAIRY = f"( a {GF('G')} y & y {GF('F')} b )"
PAIRYI = f"( a {GF('G')} {YI} & {YI} {GF('F')} b )"


def ren(tag, f, a, b, k1, k2):
    """Steps ` tag ` : ` ( E. k1 e. NN0 FV(f,a,k1) = ( b + 1 ) <->
    E. k2 e. NN0 FV(f,a,k2) = ( b + 1 ) ) ` ."""
    cs, cn = cong(tag + "c", f"{k1} = {k2}", f"{FV(f, a, k1)} = ( {b} + 1 )",
                  f"{FV(f, a, k2)} = ( {b} + 1 )", {(k1, k2): tag + "i"}, "wff")
    return [(tag + "i", "id", "", f"( {k1} = {k2} -> {k1} = {k2} )")] + cs + [
        (tag, "cbvrexvw", cn, f"( E. {k1} e. NN0 {FV(f, a, k1)} = ( {b} + 1 ) "
         f"<-> E. {k2} e. NN0 {FV(f, a, k2)} = ( {b} + 1 ) )")]


rk, rkn = cong("rk", f"o = {IJ}", f"{FV(ECO, 'a', 'o')} = ( b + 1 )",
               f"{FV(ECO, 'a', IJ)} = ( b + 1 )", {("o", IJ): "rki"}, "wff")
sy, syn = cong("sy", f"y = {YI}", PAIRY, PAIRYI, {("y", YI): "syi"}, "wff")
klnfcoeq = T(
    "klnfcoeq",
    "Lemma for ~ klnffuco :  the composition of the partial functions "
    "described by two monotone fuel functions is described by the fuel "
    "function ` ( x e. NN0 |-> if ( ( G `` x ) = 0 , 0 , ( F `` ( z NCPair "
    "( NC2nd `` x ) ) ) ) ) ` where ` z ` is the predecessor of "
    "` ( G `` x ) ` .",
    f"( {PH} -> {FCG} = {GF(ECO)} )",
    [
        ("r1", "relco", "", f"Rel {FCG}"),
        ("r1a", "a1i", "r1", f"( {PH} -> Rel {FCG} )"),
        ("r2", "relopab", "", f"Rel {GF(ECO)}"),
        ("r2a", "a1i", "r2", f"( {PH} -> Rel {GF(ECO)} )"),
        ("va", "vex", "", "a e. _V"),
        ("vb", "vex", "", "b e. _V"),
        ("bco", "brco", "va vb", f"( a {FCG} b <-> E. y {PAIRY} )"),
        ("u1", "klnffubr", "", f"( a {GF('G')} y <-> {BR('G', 'a', 'y')} )"),
        ("u2", "klnffubr", "", f"( y {GF('F')} b <-> {BR('F', 'y', 'b')} )"),
        ("u3", "klnffubr", "", f"( a {GF(ECO)} b <-> {BR(ECO, 'a', 'b')} )"),
        ("d1", "simprl", "", f"( {DC} -> a {GF('G')} y )"),
        ("d2", "sylib", "d1 u1"),
        ("d3", "simprr", "", f"( {DC} -> y {GF('F')} b )"),
        ("d4", "sylib", "d3 u2"),
        ("ay", "simpld", "d2"),
        ("a1", "simpld", "ay"),
        ("y1", "simprd", "ay"),
        ("yb", "simpld", "d4"),
        ("b1", "simprd", "yb"),
        ("ek", "simprd", "d2"),
        ("el", "simprd", "d4"),
    ] + ren("ri", "G", "a", "y", "o", "i") + ren("rj", "F", "y", "b", "o", "j")
    + [
        ("ei", "sylib", "ek ri"),
        ("ej", "sylib", "el rj"),
        ("ee", "jca", "ei ej"),
        ("ree", "reeanv", "", f"( E. i e. NN0 E. j e. NN0 {EQIJ} <-> ( E. i e. "
         f"NN0 {FV('G', 'a', 'i')} = ( y + 1 ) & E. j e. NN0 "
         f"{FV('F', 'y', 'j')} = ( b + 1 ) ) )"),
        ("ee2", "sylibr", "ee ree"),
        ("q1", "simpll", "", f"( {RC} -> {DC} )"),
        ("q1a", "simpl", "", f"( {DC} -> {PH} )"),
        ("q1b", "syl", "q1 q1a"),
        ("q2", "3jca", "a1 y1 b1", f"( {DC} -> ( a e. NN0 & y e. NN0 & "
         "b e. NN0 ) )"),
        ("q2a", "syl", "q1 q2"),
        ("q3", "simplr", "", f"( {RC} -> ( i e. NN0 & j e. NN0 ) )"),
        ("q4", "jca", "q2a q3"),
        ("q5", "simpr", "", f"( {RC} -> {EQIJ} )"),
        ("q6", "klnfcolem1", "", f"( ( {PH} & ( ( a e. NN0 & y e. NN0 & "
         f"b e. NN0 ) & ( i e. NN0 & j e. NN0 ) ) & {EQIJ} ) -> "
         f"{FV(ECO, 'a', IJ)} = ( b + 1 ) )"),
        ("q7", "syl3anc", "q1b q4 q5 q6"),
        ("q8", "simpld", "q3"),
        ("q9", "simprd", "q3"),
        ("q10", "nn0addcl", "", f"( ( i e. NN0 & j e. NN0 ) -> {IJ} e. NN0 )"),
        ("q11", "syl2anc", "q8 q9 q10"),
        ("rki", "id", "", f"( o = {IJ} -> o = {IJ} )"),
    ] + rk + [
        ("q12", "rspcev", rkn, f"( ( {IJ} e. NN0 & {FV(ECO, 'a', IJ)} = "
         f"( b + 1 ) ) -> {EKC} )"),
        ("q13", "syl2anc", "q11 q7 q12"),
        ("q14", "ex", "q13"),
        ("q15", "rexlimdvva", "q14"),
        ("q16", "mpd", "ee2 q15"),
        ("q17", "jca", "a1 b1"),
        ("q18", "jca", "q17 q16"),
        ("q19", "sylibr", "q18 u3"),
        ("fw1", "ex", "q19"),
        ("fw2", "exlimdv", "fw1", f"( {PH} -> ( E. y {PAIRY} -> a {GF(ECO)} b ) )"),
        ("fw", "biimtrid", "bco fw2"),
        ("w1", "simpr", "", f"( {E2C} -> a {GF(ECO)} b )"),
        ("w2", "sylib", "w1 u3"),
        ("ab2", "simpld", "w2"),
        ("a2", "simpld", "ab2"),
        ("b2", "simprd", "ab2"),
        ("wk", "simprd", "w2"),
    ] + ren("ri2", ECO, "a", "b", "o", "i") + [
        ("wi", "sylib", "wk ri2"),
        ("x1", "simplll", "", f"( {R2C} -> {PH} )"),
        ("x2", "ad2antrr", "a2", f"( {R2C} -> a e. NN0 )"),
        ("x3", "simplr", "", f"( {R2C} -> i e. NN0 )"),
        ("x4", "ad2antrr", "b2", f"( {R2C} -> b e. NN0 )"),
        ("x5", "3jca", "x2 x3 x4"),
        ("x6", "simpr", "", f"( {R2C} -> {FV(ECO, 'a', 'i')} = ( b + 1 ) )"),
        ("x7", "klnfcolem2", "", f"( ( {PH} & ( a e. NN0 & i e. NN0 & "
         f"b e. NN0 ) & {FV(ECO, 'a', 'i')} = ( b + 1 ) ) -> {PAIRYI} )"),
        ("x8", "syl3anc", "x1 x5 x6 x7"),
    ] + setex("x9", YI) + [
        ("syi", "id", "", f"( y = {YI} -> y = {YI} )"),
    ] + sy + [
        ("x10", "spcev", f"x9 {syn}", f"( {PAIRYI} -> E. y {PAIRY} )"),
        ("x11", "syl", "x8 x10"),
        ("x12", "ex", "x11"),
        ("x13", "rexlimdva", "x12"),
        ("x14", "mpd", "wi x13"),
        ("x15", "sylibr", "x14 bco"),
        ("bw", "ex", "x15"),
        ("eq", "impbid", "fw bw"),
        ("qed", "eqbrrdv", "r1a r2a eq"),
    ],
    dv=["$d a b i j y x F G $.", "$d a b i j y d h o p q r $."],
)

klnffuco = T(
    "klnffuco",
    "The partial functions described by monotone primitive recursive fuel "
    "functions are closed under composition.",
    f"( {PH} -> {FCG} e. {FU} )",
    phparts(PH) + [
        ("a", "klnfcoeq", "", f"( {PH} -> {FCG} = {GF(ECO)} )"),
        ("b", "klnfcopr", "", f"( ( F e. PrimRec & G e. PrimRec ) -> "
         f"{ECO} e. PrimRec )"),
        ("b2", "syl2anc", "fpr gpr b"),
        ("c", "klnfcomo", "", f"( {PH} -> {MO(ECO)} )"),
        ("d", "jca", "b2 c"),
        ("e", "klnffuel", "", f"( ( {ECO} e. PrimRec & {MO(ECO)} ) -> "
         f"{GF(ECO)} e. {FU} )"),
        ("f", "syl", "d e"),
        ("qed", "eqeltrd", "a f"),
    ],
    dv=["$d e w x F G $.", "$d x d h o $.", "$d x p q r $."],
)


FXV = "( F ` x )"
INX = f"if ( {GXV} = 0 , 0 , ( ( {PRED(FXV)} NCPair {PRED(GXV)} ) + 1 ) )"
BPA = f"if ( {FXV} = 0 , 0 , {INX} )"
EPA = M(BPA)


def INN(n, k):
    f, g = FV("F", n, k), FV("G", n, k)
    return f"if ( {g} = 0 , 0 , ( ( {PRED(f)} NCPair {PRED(g)} ) + 1 ) )"


def VPA(n, k):
    return f"if ( {FV('F', n, k)} = 0 , 0 , {INN(n, k)} )"


ev, evn, _ = evalmpt("v", NK, "x", BPA, "( N NCPair K )", "p")
klnfpaval = T(
    "klnfpaval",
    "Lemma for ~ klnffupa :  the value of the fuel function of a pairing.",
    f"( {NK} -> ( {EPA} ` ( N NCPair K ) ) = {VPA('N', 'K')} )",
    [
        ("p", "ncpaircl", "", f"( {NK} -> ( N NCPair K ) e. NN0 )"),
    ] + ev,
    dv=["$d x F $.", "$d x G $.", "$d x N $.", "$d x K $."],
)

pc, pcn = prim("t", FG, "x", BPA, {"F": "f", "G": "g"})
klnfpapr = T(
    "klnfpapr",
    "Lemma for ~ klnffupa :  the fuel function of a pairing is primitive "
    "recursive.",
    f"( {FG} -> {EPA} e. PrimRec )",
    [
        ("f", "simpl", "", f"( {FG} -> F e. PrimRec )"),
        ("g", "simpr", "", f"( {FG} -> G e. PrimRec )"),
    ] + pc,
    dv=["$d x F $.", "$d x G $.", "$d n x F G $."],
)

C1P = f"( {PH} & ( a e. NN0 & b e. NN0 & c e. NN0 ) )"
C2P = f"( {C1P} & ( {FV(EPA, 'a', 'b')} =/= 0 & b <_ c ) )"
w2s, w2n = cong("w2", C2P, VPA("a", "c"), VPA("a", "b"),
                {(FV("F", "a", "c"), FV("F", "a", "b")): "fm3",
                 (FV("G", "a", "c"), FV("G", "a", "b")): "gm3"})
klnfpamo = T(
    "klnfpamo",
    "Lemma for ~ klnffupa :  the fuel function of a pairing is monotone.",
    f"( {PH} -> {MO(EPA)} )",
    phparts(C2P) + picks(C2P, {"abc": "lr", "ne": "rl", "le": "rr"}) + [
        ("a1", "simp1d", "abc"),
        ("b1", "simp2d", "abc"),
        ("c1", "simp3d", "abc"),
        ("v1", "klnfpaval", "", f"( ( a e. NN0 & b e. NN0 ) -> "
         f"{FV(EPA, 'a', 'b')} = {VPA('a', 'b')} )"),
        ("v1b", "syl2anc", "a1 b1 v1"),
        ("v2", "neeq1d", "v1b", f"( {C2P} -> ( {FV(EPA, 'a', 'b')} =/= 0 <-> "
         f"{VPA('a', 'b')} =/= 0 ) )"),
        ("v3", "mpbid", "ne v2"),
        ("v4", "klnfifne", "", f"( {VPA('a', 'b')} =/= 0 -> ( "
         f"{FV('F', 'a', 'b')} =/= 0 & {VPA('a', 'b')} = {INN('a', 'b')} ) )"),
        ("v5", "syl", "v3 v4"),
        ("f0", "simpld", "v5"),
        ("e0", "simprd", "v5"),
        ("v6", "eqnetrrd", "e0 v3"),
        ("v7", "klnfifne", "", f"( {INN('a', 'b')} =/= 0 -> ( "
         f"{FV('G', 'a', 'b')} =/= 0 & {INN('a', 'b')} = ( ( "
         f"{PRED(FV('F', 'a', 'b'))} NCPair {PRED(FV('G', 'a', 'b'))} ) + 1 ) ) )"),
        ("v8", "syl", "v6 v7"),
        ("g0", "simpld", "v8"),
        ("fm", "klnfmo", "", f"( ( {MF} & ( a e. NN0 & b e. NN0 & "
         f"c e. NN0 ) ) -> {MOB('F', 'a', 'b', 'c')} )"),
        ("fm1", "syl2anc", "mof abc fm"),
        ("fm2", "jca", "f0 le"),
        ("fm3", "mpd", "fm2 fm1"),
        ("gm", "klnfmo", "", f"( ( {MO('G')} & ( a e. NN0 & b e. NN0 & "
         f"c e. NN0 ) ) -> {MOB('G', 'a', 'b', 'c')} )"),
        ("gm1", "syl2anc", "mog abc gm"),
        ("gm2", "jca", "g0 le"),
        ("gm3", "mpd", "gm2 gm1"),
        ("w1", "klnfpaval", "", f"( ( a e. NN0 & c e. NN0 ) -> "
         f"{FV(EPA, 'a', 'c')} = {VPA('a', 'c')} )"),
        ("w1b", "syl2anc", "a1 c1 w1"),
    ] + w2s + [
        ("t1", "eqtrd", f"w1b {w2n}"),
        ("t2", "eqtr4d", "t1 v1b"),
        ("t6", "3impa", "t2"),
        ("qed", "klnfmoi", "t6", f"( {PH} -> {MO(EPA)} )"),
    ],
    dv=["$d x F $.", "$d x G $.", "$d a b c x F G $.", "$d a b c p q r $."],
)

AUV = "( A e. NN0 & U e. NN0 & V e. NN0 )"
EQP = f"( {FV('F', 'A', 'K')} = ( U + 1 ) & {FV('G', 'A', 'L')} = ( V + 1 ) )"
CP1 = f"( {PH} & ( {AUV} & ( K e. NN0 & L e. NN0 ) ) & {EQP} )"
PF1 = PRED(FV("F", "A", KL))
PG1 = PRED(FV("G", "A", KL))
IN1 = "if ( ( V + 1 ) = 0 , 0 , ( ( U NCPair V ) + 1 ) )"
IFU = f"if ( ( U + 1 ) = 0 , 0 , {IN1} )"
pfs, pfn = cong("pf0", CP1, PF1, PRED("( U + 1 )"),
                {(FV("F", "A", KL), "( U + 1 )"): "fkl"})
pgs, pgn = cong("pg0", CP1, PG1, PRED("( V + 1 )"),
                {(FV("G", "A", KL), "( V + 1 )"): "gkl"})
c1s, c1n = cong("c1", CP1, VPA("A", KL), IFU,
                {(FV("F", "A", KL), "( U + 1 )"): "fkl",
                 (FV("G", "A", KL), "( V + 1 )"): "gkl",
                 (PF1, "U"): "pf", (PG1, "V"): "pg"})
klnfpalem1 = T(
    "klnfpalem1",
    "Lemma for ~ klnffupa :  fuels for the two functions add up to a fuel "
    "for their pairing.",
    f"( {CP1} -> {FV(EPA, 'A', KL)} = ( ( U NCPair V ) + 1 ) )",
    phparts(CP1) + picks(CP1, {"a1": "2l1", "u1": "2l2", "v1": "2l3",
                               "k1": "2rl", "l1": "2rr", "jf": "3l",
                               "jg": "3r"}) + [
        ("kl0", "nn0addcl", "", f"( ( K e. NN0 & L e. NN0 ) -> {KL} e. NN0 )"),
        ("kl", "syl2anc", "k1 l1 kl0"),
        ("val0", "klnfpaval", "", f"( ( A e. NN0 & {KL} e. NN0 ) -> "
         f"{FV(EPA, 'A', KL)} = {VPA('A', KL)} )"),
        ("val", "syl2anc", "a1 kl val0"),
    ] + ne0("un", CP1, "u1", "U") + ne0("vn", CP1, "v1", "V") + [
        ("fn", "eqnetrd", "jf un"),
        ("gn", "eqnetrd", "jg vn"),
        ("g1", "3jca", "a1 k1 l1"),
        ("g2", "jca", "mof g1"),
        ("g3", "jca", "g2 fn"),
        ("g4", "klnfmoadd1", "", f"( ( ( {MF} & ( A e. NN0 & K e. NN0 & "
         f"L e. NN0 ) ) & {FV('F', 'A', 'K')} =/= 0 ) -> {FV('F', 'A', KL)} = "
         f"{FV('F', 'A', 'K')} )"),
        ("g5", "syl", "g3 g4"),
        ("fkl", "eqtrd", "g5 jf"),
        ("h1", "3jca", "a1 l1 k1"),
        ("h2", "jca", "mog h1"),
        ("h3", "jca", "h2 gn"),
        ("h4", "klnfmoadd2", "", f"( ( ( {MO('G')} & ( A e. NN0 & L e. NN0 & "
         f"K e. NN0 ) ) & {FV('G', 'A', 'L')} =/= 0 ) -> {FV('G', 'A', KL)} = "
         f"{FV('G', 'A', 'L')} )"),
        ("h5", "syl", "h3 h4"),
        ("gkl", "eqtrd", "h5 jg"),
    ] + pfs + pgs + [
        ("ps1", "klnfpredsuc", "", f"( U e. NN0 -> {PRED('( U + 1 )')} = U )"),
        ("ps2", "syl", "u1 ps1"),
        ("pf", "eqtrd", f"{pfn} ps2"),
        ("ps3", "klnfpredsuc", "", f"( V e. NN0 -> {PRED('( V + 1 )')} = V )"),
        ("ps4", "syl", "v1 ps3"),
        ("pg", "eqtrd", f"{pgn} ps4"),
    ] + c1s + [
        ("c2", "ifnefalse", "", f"( ( U + 1 ) =/= 0 -> {IFU} = {IN1} )"),
        ("c3", "syl", "un c2"),
        ("c4", "ifnefalse", "", f"( ( V + 1 ) =/= 0 -> {IN1} = "
         "( ( U NCPair V ) + 1 ) )"),
        ("c5", "syl", "vn c4"),
        ("d1", "eqtrd", f"val {c1n}"),
        ("d2", "eqtrd", "d1 c3"),
        ("qed", "eqtrd", "d2 c5"),
    ],
    dv=["$d x F $.", "$d x G $.", "$d x A $.", "$d x K $.", "$d x L $.",
        "$d x U $.", "$d x V $."],
)

CP2 = f"( {PH} & {AKB} & {FV(EPA, 'A', 'K')} = ( B + 1 ) )"
UA = PRED(FV("F", "A", "K"))
VA = PRED(FV("G", "A", "K"))
PUV = f"( {UA} NCPair {VA} )"
klnfpalem2 = T(
    "klnfpalem2",
    "Lemma for ~ klnffupa :  a fuel for the pairing gives results of the "
    "two functions.",
    f"( {CP2} -> ( A {GF('F')} {UA} & A {GF('G')} {VA} & B = {PUV} ) )",
    phparts(CP2) + picks(CP2, {"a1": "21", "k1": "22", "b1": "23",
                               "e": "3"}) + [
        ("val0", "klnfpaval", "", f"( ( A e. NN0 & K e. NN0 ) -> "
         f"{FV(EPA, 'A', 'K')} = {VPA('A', 'K')} )"),
        ("val", "syl2anc", "a1 k1 val0"),
        ("e2", "eqtr3d", "val e"),
    ] + ne0("bn", CP2, "b1", "B") + [
        ("vn", "eqnetrd", "e2 bn"),
        ("i1", "klnfifne", "", f"( {VPA('A', 'K')} =/= 0 -> ( "
         f"{FV('F', 'A', 'K')} =/= 0 & {VPA('A', 'K')} = {INN('A', 'K')} ) )"),
        ("i2", "syl", "vn i1"),
        ("fn", "simpld", "i2"),
        ("i3", "simprd", "i2"),
        ("i4", "eqnetrrd", "i3 vn"),
        ("i5", "klnfifne", "", f"( {INN('A', 'K')} =/= 0 -> ( "
         f"{FV('G', 'A', 'K')} =/= 0 & {INN('A', 'K')} = ( {PUV} + 1 ) ) )"),
        ("i6", "syl", "i4 i5"),
        ("gn", "simpld", "i6"),
        ("i7", "simprd", "i6"),
    ] + fvcl("fc", CP2, "F", "A", "K", "fpr", "a1", "k1")
    + fvcl("gc", CP2, "G", "A", "K", "gpr", "a1", "k1") + [
        ("j1", "klnfpred", "", f"( ( {FV('F', 'A', 'K')} e. NN0 & "
         f"{FV('F', 'A', 'K')} =/= 0 ) -> ( {UA} e. NN0 & {FV('F', 'A', 'K')} "
         f"= ( {UA} + 1 ) ) )"),
        ("j2", "syl2anc", "fc fn j1"),
        ("uc", "simpld", "j2"),
        ("ue", "simprd", "j2"),
        ("j3", "klnfpred", "", f"( ( {FV('G', 'A', 'K')} e. NN0 & "
         f"{FV('G', 'A', 'K')} =/= 0 ) -> ( {VA} e. NN0 & {FV('G', 'A', 'K')} "
         f"= ( {VA} + 1 ) ) )"),
        ("j4", "syl2anc", "gc gn j3"),
        ("vc", "simpld", "j4"),
        ("ve", "simprd", "j4"),
        ("m1", "jca", "a1 uc"),
        ("m2", "3jca", "m1 k1 ue"),
        ("m3", "klnffubri", "", f"( ( ( A e. NN0 & {UA} e. NN0 ) & K e. NN0 & "
         f"{FV('F', 'A', 'K')} = ( {UA} + 1 ) ) -> A {GF('F')} {UA} )"),
        ("m4", "syl", "m2 m3"),
        ("n1", "jca", "a1 vc"),
        ("n2", "3jca", "n1 k1 ve"),
        ("n3", "klnffubri", "", f"( ( ( A e. NN0 & {VA} e. NN0 ) & K e. NN0 & "
         f"{FV('G', 'A', 'K')} = ( {VA} + 1 ) ) -> A {GF('G')} {VA} )"),
        ("n4", "syl", "n2 n3"),
        ("o1", "eqtrd", "i3 i7"),
        ("o2", "eqtr3d", "e2 o1"),
        ("o3", "nn0cnd", "b1"),
        ("o4", "ncpaircl", "", f"( ( {UA} e. NN0 & {VA} e. NN0 ) -> {PUV} "
         "e. NN0 )"),
        ("o5", "syl2anc", "uc vc o4"),
        ("o6", "nn0cnd", "o5"),
        ("o7", "1cnd", "", f"( {CP2} -> 1 e. CC )"),
        ("o8", "addcan2d", "o3 o6 o7"),
        ("o9", "mpbid", "o2 o8"),
        ("qed", "3jca", "m4 n4 o9"),
    ],
    dv=["$d x F $.", "$d x G $.", "$d x A $.", "$d x K $.", "$d x B $."],
)

klnffuex = T(
    "klnffuex",
    "Lemma for ~ partrecssklnf :  the partial function described by a fuel "
    "function is a set.",
    f"{GF('F')} e. _V",
    [
        ("a", "opabssxp", "", f"{GF('F')} C_ ( NN0 X. NN0 )"),
        ("b0", "nn0ex", ""),
        ("b", "xpex", "b0 b0", "( NN0 X. NN0 ) e. _V"),
        ("qed", "ssexi", "b a"),
    ],
)

FPG = "( F prPair G )"
CV = "( F e. V & G e. W )"
DFG = "( dom F i^i dom G )"
klnfbrprpair = T(
    "klnfbrprpair",
    "Lemma for ~ klnffupa :  the pairing ~ df-prpair of two partial "
    "functions relates ` A ` to ` B ` when both are defined at ` A ` and "
    "` B ` is the pair of their values.",
    f"( {CV} -> ( A {FPG} B <-> ( A e. {DFG} & ( ( F ` A ) NCPair "
    "( G ` A ) ) = B ) ) )",
    [
        ("a", "prpairfn", "", f"( {CV} -> {FPG} Fn {DFG} )"),
        ("b0", "fnfun", "", f"( {FPG} Fn {DFG} -> Fun {FPG} )"),
        ("b", "syl", "a b0"),
        ("c0", "fndm", "", f"( {FPG} Fn {DFG} -> dom {FPG} = {DFG} )"),
        ("c", "syl", "a c0"),
        ("d", "funbrfv2b", "", f"( Fun {FPG} -> ( A {FPG} B <-> ( A e. dom "
         f"{FPG} & ( {FPG} ` A ) = B ) ) )"),
        ("e", "syl", "b d"),
        ("f", "eleq2d", "c", f"( {CV} -> ( A e. dom {FPG} <-> A e. {DFG} ) )"),
        ("g", "prpairfv", "", f"( ( {CV} & A e. {DFG} ) -> ( {FPG} ` A ) = "
         "( ( F ` A ) NCPair ( G ` A ) ) )"),
        ("h", "eqeq1d", "g", f"( ( {CV} & A e. {DFG} ) -> ( ( {FPG} ` A ) = B "
         "<-> ( ( F ` A ) NCPair ( G ` A ) ) = B ) )"),
        ("i", "pm5.32da", "h"),
        ("j", "anbi1d", "f", f"( {CV} -> ( ( A e. dom {FPG} & ( {FPG} ` A ) = "
         f"B ) <-> ( A e. {DFG} & ( {FPG} ` A ) = B ) ) )"),
        ("qed", "3bitrd", "e j i"),
    ],
)


FP, GP = GF("F"), GF("G")
FPGP = f"( {FP} prPair {GP} )"
DP = f"( dom {FP} i^i dom {GP} )"
UAa, VAa = f"( {FP} ` a )", f"( {GP} ` a )"
D1P = f"( {PH} & a {FPGP} b )"
EQPP = f"( {FV('F', 'a', 'i')} = ( {UAa} + 1 ) & {FV('G', 'a', 'j')} = ( {VAa} + 1 ) )"
D3P = f"( {D1P} & ( a {FP} s & a {GP} t ) )"
EQST = f"( {FV('F', 'a', 'i')} = ( s + 1 ) & {FV('G', 'a', 'j')} = ( t + 1 ) )"
RP = f"( ( {D3P} & ( i e. NN0 & j e. NN0 ) ) & {EQST} )"
D2P = f"( {PH} & a {GF(EPA)} b )"
R2P = f"( ( {D2P} & i e. NN0 ) & {FV(EPA, 'a', 'i')} = ( b + 1 ) )"
UI, VI = PRED(FV("F", "a", "i")), PRED(FV("G", "a", "i"))
rkp, rkpn = cong("rk", f"o = {IJ}", f"{FV(EPA, 'a', 'o')} = ( b + 1 )",
                 f"{FV(EPA, 'a', IJ)} = ( b + 1 )", {("o", IJ): "rki"}, "wff")


def funside(tag, ctx, f, mo, br, x, val):
    """From ` br ` : ` ( ctx -> a GF(f) val ) ` (with a setvar ` val ` ) get
    ` tag ` a (a e. NN0), u (val e. NN0), e (existence with witness ` x ` )
    and v ( ` ( ( GF(f) `` a ) = val ` )."""
    G = GF(f)
    return [
        (tag + "f0", "klnffun", "", f"( {MO(f)} -> Fun {G} )"),
        (tag + "f1", "syl", f"{mo} {tag}f0"),
        (tag + "b0", "funbrfv", "", f"( Fun {G} -> ( a {G} {val} -> "
         f"( {G} ` a ) = {val} ) )"),
        (tag + "b1", "syl", f"{tag}f1 {tag}b0"),
        (tag + "v", "mpd", f"{br} {tag}b1"),
        (tag + "r0", "klnffubr", "", f"( a {G} {val} <-> {BR(f, 'a', val)} )"),
        (tag + "r1", "sylib", f"{br} {tag}r0"),
        (tag + "r2", "simpld", f"{tag}r1"),
        (tag + "a", "simpld", f"{tag}r2"),
        (tag + "u", "simprd", f"{tag}r2"),
        (tag + "r3", "simprd", f"{tag}r1"),
    ] + ren(tag + "n", f, "a", val, "o", x) + [
        (tag + "e", "sylib", f"{tag}r3 {tag}n"),
    ]


def backside(tag, ctx, f, mo, br, val):
    G = GF(f)
    return [
        (tag + "f0", "klnffun", "", f"( {MO(f)} -> Fun {G} )"),
        (tag + "f1", "syl", f"{mo} {tag}f0"),
        (tag + "z1", "funbrfv2b", "", f"( Fun {G} -> ( a {G} {val} <-> "
         f"( a e. dom {G} & ( {G} ` a ) = {val} ) ) )"),
        (tag + "z2", "syl", f"{tag}f1 {tag}z1"),
        (tag + "z3", "mpbid", f"{br} {tag}z2"),
        (tag + "d", "simpld", f"{tag}z3"),
        (tag + "v", "simprd", f"{tag}z3"),
    ]


klnfpaeq = T(
    "klnfpaeq",
    "Lemma for ~ klnffupa :  the pairing of the partial functions "
    "described by two monotone fuel functions is described by a fuel "
    "function that pairs the predecessors of their values.",
    f"( {PH} -> {FPGP} = {GF(EPA)} )",
    [
        ("ex1", "klnffuex", "", f"{FP} e. _V"),
        ("ex2", "klnffuex", "", f"{GP} e. _V"),
        ("bp0", "klnfbrprpair", "", f"( ( {FP} e. _V & {GP} e. _V ) -> ( "
         f"a {FPGP} b <-> ( a e. {DP} & ( {UAa} NCPair {VAa} ) = b ) ) )"),
        ("bp", "mp2an", "ex1 ex2 bp0"),
        ("pf0", "prpairfn", "", f"( ( {FP} e. _V & {GP} e. _V ) -> {FPGP} Fn "
         f"{DP} )"),
        ("pf", "mp2an", "ex1 ex2 pf0"),
        ("rl0", "fnrel", "", f"( {FPGP} Fn {DP} -> Rel {FPGP} )"),
        ("rl", "ax-mp", "pf rl0"),
        ("r1a", "a1i", "rl", f"( {PH} -> Rel {FPGP} )"),
        ("r2", "relopab", "", f"Rel {GF(EPA)}"),
        ("r2a", "a1i", "r2", f"( {PH} -> Rel {GF(EPA)} )"),
        ("u3", "klnffubr", "", f"( a {GF(EPA)} b <-> {BR(EPA, 'a', 'b')} )"),
        ("f4", "elin", "", f"( a e. {DP} <-> ( a e. dom {FP} & a e. dom {GP} ) )"),
    ] + phparts(D1P) + [
        ("f1", "simpr", "", f"( {D1P} -> a {FPGP} b )"),
        ("f2", "sylib", "f1 bp"),
        ("f3", "simpld", "f2"),
        ("f5", "sylib", "f3 f4"),
        ("f6", "simpld", "f5"),
        ("f7", "simprd", "f5"),
        ("f8", "simprd", "f2"),
        ("va", "vex", "", "a e. _V"),
        ("g1", "eldm", "va", f"( a e. dom {FP} <-> E. s a {FP} s )"),
        ("g2", "sylib", "f6 g1"),
        ("g1b", "eldm", "va", f"( a e. dom {GP} <-> E. t a {GP} t )"),
        ("g2b", "sylib", "f7 g1b"),
        ("g3", "jca", "g2 g2b"),
        ("g4", "eeanv", "", f"( E. s E. t ( a {FP} s & a {GP} t ) <-> "
         f"( E. s a {FP} s & E. t a {GP} t ) )"),
        ("g5", "sylibr", "g3 g4"),
    ] + phparts(D3P, "d") + [
        ("h1", "simprl", "", f"( {D3P} -> a {FP} s )"),
        ("h2", "simprr", "", f"( {D3P} -> a {GP} t )"),
    ] + funside("sf", D3P, "F", "dmof", "h1", "i", "s")
    + funside("sg", D3P, "G", "dmog", "h2", "j", "t") + [
        ("f8d", "adantr", "f8", f"( {D3P} -> ( {UAa} NCPair {VAa} ) = b )"),
        ("bst0", "oveq12d", "sfv sgv", f"( {D3P} -> ( {UAa} NCPair {VAa} ) = "
         "( s NCPair t ) )"),
        ("bst", "eqtr3d", "bst0 f8d"),
        ("ee", "jca", "sfe sge"),
        ("ree", "reeanv", "", f"( E. i e. NN0 E. j e. NN0 {EQST} <-> ( E. i e. "
         f"NN0 {FV('F', 'a', 'i')} = ( s + 1 ) & E. j e. NN0 "
         f"{FV('G', 'a', 'j')} = ( t + 1 ) ) )"),
        ("ee2", "sylibr", "ee ree"),
        ("q1", "simpll", "", f"( {RP} -> {D3P} )"),
        ("q1a", "simpl", "", f"( {D3P} -> {D1P} )"),
        ("q1c", "simpl", "", f"( {D1P} -> {PH} )"),
        ("q1d", "syl", "q1a q1c"),
        ("q1b", "syl", "q1 q1d"),
        ("q2", "3jca", "sfa sfu sgu", f"( {D3P} -> ( a e. NN0 & s e. NN0 & "
         "t e. NN0 ) )"),
        ("q2a", "syl", "q1 q2"),
        ("q3", "simplr", "", f"( {RP} -> ( i e. NN0 & j e. NN0 ) )"),
        ("q4", "jca", "q2a q3"),
        ("q5", "simpr", "", f"( {RP} -> {EQST} )"),
        ("q6", "klnfpalem1", "", f"( ( {PH} & ( ( a e. NN0 & s e. NN0 & "
         f"t e. NN0 ) & ( i e. NN0 & j e. NN0 ) ) & {EQST} ) -> "
         f"{FV(EPA, 'a', IJ)} = ( ( s NCPair t ) + 1 ) )"),
        ("q7", "syl3anc", "q1b q4 q5 q6"),
        ("q7a", "syl", "q1 bst"),
        ("q7b", "oveq1d", "q7a", f"( {RP} -> ( ( s NCPair t ) + 1 ) = "
         "( b + 1 ) )"),
        ("q7c", "eqtrd", "q7 q7b"),
        ("q8", "simpld", "q3"),
        ("q9", "simprd", "q3"),
        ("q10", "nn0addcl", "", f"( ( i e. NN0 & j e. NN0 ) -> {IJ} e. NN0 )"),
        ("q11", "syl2anc", "q8 q9 q10"),
        ("rki", "id", "", f"( o = {IJ} -> o = {IJ} )"),
    ] + rkp + [
        ("q12", "rspcev", rkpn, f"( ( {IJ} e. NN0 & {FV(EPA, 'a', IJ)} = "
         f"( b + 1 ) ) -> E. o e. NN0 {FV(EPA, 'a', 'o')} = ( b + 1 ) )"),
        ("q13", "syl2anc", "q11 q7c q12"),
        ("q14", "ex", "q13"),
        ("q15", "rexlimdvva", "q14"),
        ("q16", "mpd", "ee2 q15"),
        ("bc0", "ncpaircl", "", "( ( s e. NN0 & t e. NN0 ) -> "
         "( s NCPair t ) e. NN0 )"),
        ("bc1", "syl2anc", "sfu sgu bc0"),
        ("bc", "eqeltrrd", "bst bc1"),
        ("q17", "jca", "sfa bc"),
        ("q18", "jca", "q17 q16"),
        ("q19", "sylibr", "q18 u3"),
        ("q20", "ex", "q19"),
        ("q21", "exlimdvv", "q20", f"( {D1P} -> ( E. s E. t ( a {FP} s & "
         f"a {GP} t ) -> a {GF(EPA)} b ) )"),
        ("q22", "mpd", "g5 q21"),
        ("fw", "ex", "q22"),
        ("w1", "simpr", "", f"( {D2P} -> a {GF(EPA)} b )"),
        ("w2", "sylib", "w1 u3"),
        ("ab2", "simpld", "w2"),
        ("a2", "simpld", "ab2"),
        ("b2", "simprd", "ab2"),
        ("wk", "simprd", "w2"),
    ] + ren("ri2", EPA, "a", "b", "o", "i") + [
        ("wi", "sylib", "wk ri2"),
    ] + phparts(R2P, "x") + [
        ("x1", "simplll", "", f"( {R2P} -> {PH} )"),
        ("x2", "ad2antrr", "a2", f"( {R2P} -> a e. NN0 )"),
        ("x3", "simplr", "", f"( {R2P} -> i e. NN0 )"),
        ("x4", "ad2antrr", "b2", f"( {R2P} -> b e. NN0 )"),
        ("x5", "3jca", "x2 x3 x4"),
        ("x6", "simpr", "", f"( {R2P} -> {FV(EPA, 'a', 'i')} = ( b + 1 ) )"),
        ("x7", "klnfpalem2", "", f"( ( {PH} & ( a e. NN0 & i e. NN0 & "
         f"b e. NN0 ) & {FV(EPA, 'a', 'i')} = ( b + 1 ) ) -> ( a {FP} {UI} & "
         f"a {GP} {VI} & b = ( {UI} NCPair {VI} ) ) )"),
        ("x8", "syl3anc", "x1 x5 x6 x7"),
        ("y1", "simp1d", "x8"),
        ("y2", "simp2d", "x8"),
        ("y3", "simp3d", "x8"),
    ] + backside("bf", R2P, "F", "xmof", "y1", UI)
    + backside("bg", R2P, "G", "xmog", "y2", VI) + [
        ("z11", "jca", "bfd bgd"),
        ("z12", "sylibr", "z11 f4"),
        ("z13", "oveq12d", "bfv bgv", f"( {R2P} -> ( {UAa} NCPair {VAa} ) = "
         f"( {UI} NCPair {VI} ) )"),
        ("z14", "eqtr4d", "z13 y3"),
        ("z15", "jca", "z12 z14"),
        ("z16", "sylibr", "z15 bp"),
        ("z17", "ex", "z16"),
        ("z18", "rexlimdva", "z17"),
        ("z19", "mpd", "wi z18"),
        ("bw", "ex", "z19"),
        ("eq", "impbid", "fw bw"),
        ("qed", "eqbrrdv", "r1a r2a eq"),
    ],
    dv=["$d a b i j s t x F G $.", "$d a b i j s t d h o p q r $."],
)

klnffupa = T(
    "klnffupa",
    "The partial functions described by monotone primitive recursive fuel "
    "functions are closed under pairing ~ df-prpair .",
    f"( {PH} -> {FPGP} e. {FU} )",
    phparts(PH) + [
        ("a", "klnfpaeq", "", f"( {PH} -> {FPGP} = {GF(EPA)} )"),
        ("b", "klnfpapr", "", f"( ( F e. PrimRec & G e. PrimRec ) -> "
         f"{EPA} e. PrimRec )"),
        ("b2", "syl2anc", "fpr gpr b"),
        ("c", "klnfpamo", "", f"( {PH} -> {MO(EPA)} )"),
        ("d", "jca", "b2 c"),
        ("e", "klnffuel", "", f"( ( {EPA} e. PrimRec & {MO(EPA)} ) -> "
         f"{GF(EPA)} e. {FU} )"),
        ("f", "syl", "d e"),
        ("qed", "eqeltrd", "a f"),
    ],
    dv=["$d e w x F G $.", "$d x d h o $.", "$d x p q r $."],
)


klnfgt1ne0 = T(
    "klnfgt1ne0",
    "Lemma for ~ partrecssklnf :  a number greater than ` 1 ` is not "
    "zero.",
    "( 1 < A -> A =/= 0 )",
    [
        ("a", "0re", ""),
        ("b", "1re", ""),
        ("c", "0lt1", ""),
        ("d", "ltnsym", "", "( ( 0 e. RR & 1 e. RR ) -> ( 0 < 1 -> -. 1 < 0 ) )"),
        ("e", "mp2an", "a b d"),
        ("f", "ax-mp", "c e"),
        ("g", "breq2", "", "( A = 0 -> ( 1 < A <-> 1 < 0 ) )"),
        ("h", "mtbiri", "f g"),
        ("qed", "necon2ai", "h"),
    ],
)


def mogt(label, s, ref, txt):
    C = f"( ( {MF} & {NKL} ) & 1 < {FV('F', 'N', 'K')} )"
    return T(
        label,
        "Lemma for ~ partrecssklnf :  a monotone fuel function keeps a value "
        f"greater than ` 1 ` when the fuel ` K ` is replaced by ` {txt} ` .",
        f"( {C} -> 1 < {FV('F', 'N', s)} )",
        [
            ("a", "simpl", "", f"( {C} -> ( {MF} & {NKL} ) )"),
            ("b", "simpr", "", f"( {C} -> 1 < {FV('F', 'N', 'K')} )"),
            ("c", "klnfgt1ne0", "", f"( 1 < {FV('F', 'N', 'K')} -> "
             f"{FV('F', 'N', 'K')} =/= 0 )"),
            ("d", "syl", "b c"),
            ("e", "jca", "a d"),
            ("f", ref, "", f"( ( ( {MF} & {NKL} ) & {FV('F', 'N', 'K')} =/= 0 ) "
             f"-> {FV('F', 'N', s)} = {FV('F', 'N', 'K')} )"),
            ("g", "syl", "e f"),
            ("h", "breq2d", "g", f"( {C} -> ( 1 < {FV('F', 'N', s)} <-> "
             f"1 < {FV('F', 'N', 'K')} ) )"),
            ("qed", "mpbird", "b h"),
        ],
    )


klnfmogt1 = mogt("klnfmogt1", "( K + L )", "klnfmoadd1", "( K + L )")
klnfmogt2 = mogt("klnfmogt2", "( L + K )", "klnfmoadd2", "( L + K )")

SPY = "( 0 ..^ ( Y + 1 ) )"
klnfralsplit = T(
    "klnfralsplit",
    "Lemma for ~ partrecssklnf :  split off the last index of a "
    "restricted universal quantifier over ` ( 0 ..^ ( Y + 1 ) ) ` .",
    f"( Y e. NN0 -> ( A. m e. {SPY} ph <-> ( A. m e. ( 0 ..^ Y ) ph & ps ) ) )",
    [
        ("a0", "elnn0uz", "", "( Y e. NN0 <-> Y e. ( ZZ>= ` 0 ) )"),
        ("a", "biimpi", "a0"),
        ("b", "fzosplitsn", "", f"( Y e. ( ZZ>= ` 0 ) -> {SPY} = "
         "( ( 0 ..^ Y ) u. { Y } ) )"),
        ("c", "syl", "a b"),
        ("d", "raleqdv", "c", f"( Y e. NN0 -> ( A. m e. {SPY} ph <-> "
         "A. m e. ( ( 0 ..^ Y ) u. { Y } ) ph ) )"),
        ("e", "ralunb", "", "( A. m e. ( ( 0 ..^ Y ) u. { Y } ) ph <-> "
         "( A. m e. ( 0 ..^ Y ) ph & A. m e. { Y } ph ) )"),
        ("f", "bitrdi", "d e"),
        ("g", "ralsng", "h", "( Y e. NN0 -> ( A. m e. { Y } ph <-> ps ) )"),
        ("i", "anbi2d", "g", "( Y e. NN0 -> ( ( A. m e. ( 0 ..^ Y ) ph & "
         "A. m e. { Y } ph ) <-> ( A. m e. ( 0 ..^ Y ) ph & ps ) ) )"),
        ("qed", "bitrd", "f i"),
    ],
    hyps=[("h", "( m = Y -> ( ph <-> ps ) )")],
    dv=["$d m Y $.", "$d m ps $."],
)


def W(m, k, a="A"):
    return f"1 < {FV('F', f'( {a} NCPair {m} )', k)}"


def HYPC(b):
    return f"A. m e. ( 0 ..^ {b} ) E. k e. NN0 {W('m', 'k')}"


def CONC(b, k="k"):
    return f"E. {k} e. NN0 A. m e. ( 0 ..^ {b} ) {W('m', k)}"


def PSIC(b):
    return f"( {HYPC(b)} -> {CONC(b)} )"


PHC = f"( {MF} & A e. NN0 )"
S0C = f"( ( {PHC} & y e. NN0 ) & {PSIC('y')} )"
SC = f"( {S0C} & {HYPC('( y + 1 )')} )"
RC2 = f"( ( {SC} & ( i e. NN0 & l e. NN0 ) ) & ( A. m e. ( 0 ..^ y ) {W('m', 'i')} & {W('y', 'l')} ) )"
IL = "( i + l )"
RM = f"( ( {MF} & ( A e. NN0 & ( i e. NN0 & l e. NN0 ) ) ) & m e. ( 0 ..^ y ) )"


def indeq(tag, v):
    st, sn = cong(tag, f"z = {v}", PSIC("z"), PSIC(v), {("z", v): tag + "i"},
                  "wff")
    return [(tag + "i", "id", "", f"( z = {v} -> z = {v} )")] + st, sn


i1s, i1n = indeq("ia", "0")
i2s, i2n = indeq("ib", "y")
i3s, i3n = indeq("ic", "( y + 1 )")
i4s, i4n = indeq("id", "B")
k0s, k0n = cong("k0", "k = 0", f"A. m e. ( 0 ..^ 0 ) {W('m', 'k')}",
                f"A. m e. ( 0 ..^ 0 ) {W('m', '0')}", {("k", "0"): "k0i"}, "wff")
hs1, hn1 = cong("hs", "m = y", f"E. k e. NN0 {W('m', 'k')}",
                f"E. k e. NN0 {W('y', 'k')}", {("m", "y"): "hsi"}, "wff")
rk1, rkn1 = cong("rk", "k = l", W("y", "k"), W("y", "l"), {("k", "l"): "rki"},
                 "wff")
ri1, rin1 = cong("ri", "k = i", f"A. m e. ( 0 ..^ y ) {W('m', 'k')}",
                 f"A. m e. ( 0 ..^ y ) {W('m', 'i')}", {("k", "i"): "rii"}, "wff")
ms1, msn1 = cong("ms", "m = y", W("m", IL), W("y", IL), {("m", "y"): "msi"},
                 "wff")
ce1, cen1 = cong("ce", f"k = {IL}", f"A. m e. ( 0 ..^ ( y + 1 ) ) {W('m', 'k')}",
                 f"A. m e. ( 0 ..^ ( y + 1 ) ) {W('m', IL)}",
                 {("k", IL): "cei"}, "wff")
klnfcoll = T(
    "klnfcoll",
    "Lemma for ~ partrecssklnf :  collection for a monotone fuel function:  "
    "if each of finitely many inputs has a fuel with a value greater than "
    "` 1 ` , then one fuel works for all of them.",
    f"( ( {MF} & A e. NN0 & B e. NN0 ) -> {PSIC('B')} )",
    i1s + i2s + i3s + i4s + [
        ("b1", "fzo0", "", "( 0 ..^ 0 ) = (/)"),
        ("b2", "raleqi", "b1", f"( A. m e. ( 0 ..^ 0 ) {W('m', '0')} <-> "
         f"A. m e. (/) {W('m', '0')} )"),
        ("b3", "ral0", "", f"A. m e. (/) {W('m', '0')}"),
        ("b4", "mpbir", "b3 b2"),
        ("k0i", "id", "", "( k = 0 -> k = 0 )"),
    ] + k0s + [
        ("b5", "rspcev", k0n, f"( ( 0 e. NN0 & A. m e. ( 0 ..^ 0 ) "
         f"{W('m', '0')} ) -> {CONC('0')} )"),
        ("b6", "0nn0", ""),
        ("b7", "mp2an", "b6 b4 b5"),
        ("b8", "a1i", "b7", f"( {HYPC('0')} -> {CONC('0')} )"),
        ("b9", "a1i", "b8", f"( {PHC} -> {PSIC('0')} )"),
    ] + picks(SC, {"sy": "llr", "sih": "lr", "sh": "r", "smo": "llll",
                   "sa": "lllr"}) + [
        ("hsi", "id", "", "( m = y -> m = y )"),
    ] + hs1 + [
        ("h1", "klnfralsplit", hn1, f"( y e. NN0 -> ( {HYPC('( y + 1 )')} <-> "
         f"( {HYPC('y')} & E. k e. NN0 {W('y', 'k')} ) ) )"),
        ("h2", "syl", "sy h1"),
        ("h4", "mpbid", "sh h2"),
        ("h5", "simpld", "h4"),
        ("h6", "simprd", "h4"),
        ("h7", "mpd", "h5 sih"),
        ("rki", "id", "", "( k = l -> k = l )"),
    ] + rk1 + [
        ("h8", "cbvrexvw", rkn1, f"( E. k e. NN0 {W('y', 'k')} <-> "
         f"E. l e. NN0 {W('y', 'l')} )"),
        ("h9", "sylib", "h6 h8"),
        ("rii", "id", "", "( k = i -> k = i )"),
    ] + ri1 + [
        ("h10", "cbvrexvw", rin1, f"( {CONC('y')} <-> {CONC('y', 'i')} )"),
        ("h11", "sylib", "h7 h10"),
        ("h12", "jca", "h11 h9"),
        ("h13", "reeanv", "", f"( E. i e. NN0 E. l e. NN0 ( A. m e. ( 0 ..^ y ) "
         f"{W('m', 'i')} & {W('y', 'l')} ) <-> ( {CONC('y', 'i')} & "
         f"E. l e. NN0 {W('y', 'l')} ) )"),
        ("h14", "sylibr", "h12 h13"),
    ] + picks(RC2, {"ry": "llllr", "rmo": "llllll", "ra": "lllllr",
                    "ri": "lrl", "rl": "lrr", "rall": "rl", "rw": "rr"}) + [
        ("m1", "simpll", "", f"( {RM} -> {MF} )"),
        ("m2", "simplr", "", f"( {RM} -> ( A e. NN0 & ( i e. NN0 & l e. NN0 ) ) )"),
        ("m2a", "simpld", "m2"),
        ("m3", "simpr", "", f"( {RM} -> m e. ( 0 ..^ y ) )"),
        ("m4", "elfzonn0", "", "( m e. ( 0 ..^ y ) -> m e. NN0 )"),
        ("m5", "syl", "m3 m4"),
        ("m6", "ncpaircl", "", "( ( A e. NN0 & m e. NN0 ) -> ( A NCPair m ) "
         "e. NN0 )"),
        ("m7", "syl2anc", "m2a m5 m6"),
        ("m8a", "simprd", "m2"),
        ("m8", "simpld", "m8a"),
        ("m9", "simprd", "m8a"),
        ("m10", "3jca", "m7 m8 m9"),
        ("m11", "jca", "m1 m10"),
        ("m12", "klnfmogt1", "", f"( ( ( {MF} & ( ( A NCPair m ) e. NN0 & "
         f"i e. NN0 & l e. NN0 ) ) & {W('m', 'i')} ) -> {W('m', IL)} )"),
        ("m13", "ex", "m12"),
        ("m14", "syl", "m11 m13"),
        ("m15", "ralimdva", "m14"),
        ("m15a", "jca", "ri rl"),
        ("m15b", "jca", "ra m15a"),
        ("m15c", "jca", "rmo m15b"),
        ("m15d", "syl", "m15c m15"),
        ("m16", "mpd", "rall m15d"),
        ("n1", "ncpaircl", "", "( ( A e. NN0 & y e. NN0 ) -> ( A NCPair y ) "
         "e. NN0 )"),
        ("n2", "syl2anc", "ra ry n1"),
        ("n3", "3jca", "n2 rl ri"),
        ("n4", "jca", "rmo n3"),
        ("n5", "jca", "n4 rw"),
        ("n6", "klnfmogt2", "", f"( ( ( {MF} & ( ( A NCPair y ) e. NN0 & "
         f"l e. NN0 & i e. NN0 ) ) & {W('y', 'l')} ) -> {W('y', IL)} )"),
        ("n7", "syl", "n5 n6"),
        ("msi", "id", "", "( m = y -> m = y )"),
    ] + ms1 + [
        ("n8", "klnfralsplit", msn1, f"( y e. NN0 -> ( A. m e. ( 0 ..^ "
         f"( y + 1 ) ) {W('m', IL)} <-> ( A. m e. ( 0 ..^ y ) {W('m', IL)} & "
         f"{W('y', IL)} ) ) )"),
        ("n9", "syl", "ry n8"),
        ("n10", "jca", "m16 n7"),
        ("n11", "mpbird", "n10 n9"),
        ("n12", "nn0addcl", "", f"( ( i e. NN0 & l e. NN0 ) -> {IL} e. NN0 )"),
        ("n13", "syl2anc", "ri rl n12"),
        ("cei", "id", "", f"( k = {IL} -> k = {IL} )"),
    ] + ce1 + [
        ("n14", "rspcev", cen1, f"( ( {IL} e. NN0 & A. m e. ( 0 ..^ ( y + 1 ) )"
         f" {W('m', IL)} ) -> {CONC('( y + 1 )')} )"),
        ("n15", "syl2anc", "n13 n11 n14"),
        ("n16", "ex", "n15"),
        ("n17", "rexlimdvva", "n16"),
        ("n18", "mpd", "h14 n17"),
        ("st", "ex", "n18"),
        ("ind", "nn0indd", f"{i1n} {i2n} {i3n} {i4n} b9 st",
         f"( ( {PHC} & B e. NN0 ) -> {PSIC('B')} )"),
        ("qed", "3impa", "ind"),
    ],
    dv=["$d i k l m y z A $.", "$d i k l m y z B $.", "$d i k l m y z F $.",
        "$d i k l m y z p q r $."],
)


TBY = ("if ( ( F ` ( ( ( NC1st ` ( NC1st ` y ) ) NCPair ( NC2nd ` y ) ) "
       "NCPair ( NC2nd ` ( NC1st ` y ) ) ) ) <_ 1 , 0 , 1 )")
TM = M(TBY, "y")


def CVK(a, k):
    return (f"inf ( ( {{ i e. ( 0 ..^ {k} ) | ( {TM} ` ( ( {a} NCPair {k} ) "
            f"NCPair i ) ) = 0 }} u. {{ {k} }} ) , RR , < )")


CXM = (f"inf ( ( {{ i e. ( 0 ..^ ( NC2nd ` x ) ) | ( {TM} ` ( x NCPair i ) ) "
       f"= 0 }} u. {{ ( NC2nd ` x ) }} ) , RR , < )")
BMN = (f"if ( ( F ` ( ( ( NC1st ` x ) NCPair {CXM} ) NCPair ( NC2nd ` x ) ) ) "
       f"= 1 , ( {CXM} + 1 ) , 0 )")
EMN = M(BMN)


def VMN(a, k):
    c = CVK(a, k)
    return f"if ( {FV('F', f'( {a} NCPair {c} )', k)} = 1 , ( {c} + 1 ) , 0 )"


AKI = "( A e. NN0 & K e. NN0 & z e. NN0 )"
PAKI = "( ( A NCPair K ) NCPair z )"
ev, evn, _ = evalmpt("v", AKI, "y", TBY, PAKI, "p",
                     {(f"( NC1st ` ( NC1st ` {PAKI} ) )", "A"): "f5",
                      (f"( NC2nd ` {PAKI} )", "z"): "f2",
                      (f"( NC2nd ` ( NC1st ` {PAKI} ) )", "K"): "f8"},
                     f"if ( {FV('F', '( A NCPair z )', 'K')} <_ 1 , 0 , 1 )")
klnfmintvlem = T(
    "klnfmintvlem",
    "Lemma for ~ klnfmintv .",
    f"( {AKI} -> ( ( {TM} ` {PAKI} ) = 0 <-> "
    f"{FV('F', '( A NCPair z )', 'K')} <_ 1 ) )",
    picks(AKI, {"a1": "1", "k1": "2", "i1": "3"}) + [
        ("ak0", "ncpaircl", "", "( ( A e. NN0 & K e. NN0 ) -> ( A NCPair K ) "
         "e. NN0 )"),
        ("ak", "syl2anc", "a1 k1 ak0"),
        ("p0", "ncpaircl", "", f"( ( ( A NCPair K ) e. NN0 & z e. NN0 ) -> "
         f"{PAKI} e. NN0 )"),
        ("p", "syl2anc", "ak i1 p0"),
        ("f10", "nc1stpair", "", f"( ( ( A NCPair K ) e. NN0 & z e. NN0 ) -> "
         f"( NC1st ` {PAKI} ) = ( A NCPair K ) )"),
        ("f1", "syl2anc", "ak i1 f10"),
        ("f20", "nc2ndpair", "", f"( ( ( A NCPair K ) e. NN0 & z e. NN0 ) -> "
         f"( NC2nd ` {PAKI} ) = z )"),
        ("f2", "syl2anc", "ak i1 f20"),
        ("f3", "fveq2d", "f1", f"( {AKI} -> ( NC1st ` ( NC1st ` {PAKI} ) ) = "
         "( NC1st ` ( A NCPair K ) ) )"),
        ("f40", "nc1stpair", "", "( ( A e. NN0 & K e. NN0 ) -> "
         "( NC1st ` ( A NCPair K ) ) = A )"),
        ("f4", "syl2anc", "a1 k1 f40"),
        ("f5", "eqtrd", "f3 f4"),
        ("f6", "fveq2d", "f1", f"( {AKI} -> ( NC2nd ` ( NC1st ` {PAKI} ) ) = "
         "( NC2nd ` ( A NCPair K ) ) )"),
        ("f70", "nc2ndpair", "", "( ( A e. NN0 & K e. NN0 ) -> "
         "( NC2nd ` ( A NCPair K ) ) = K )"),
        ("f7", "syl2anc", "a1 k1 f70"),
        ("f8", "eqtrd", "f6 f7"),
    ] + ev + [
        ("g", "eqeq1d", evn, f"( {AKI} -> ( ( {TM} ` {PAKI} ) = 0 <-> if ( "
         f"{FV('F', '( A NCPair z )', 'K')} <_ 1 , 0 , 1 ) = 0 ) )"),
        ("h", "prlemifz01", "", f"( if ( {FV('F', '( A NCPair z )', 'K')} <_ 1 "
         f", 0 , 1 ) = 0 <-> {FV('F', '( A NCPair z )', 'K')} <_ 1 )"),
        ("qed", "bitrdi", "g h"),
    ],
    dv=["$d y z A $.", "$d y z K $.", "$d y z F $."],
)


AKI = "( A e. NN0 & K e. NN0 & I e. NN0 )"
PAKI = "( ( A NCPair K ) NCPair I )"
TV = (f"( ( {TM} ` ( ( A NCPair K ) NCPair z ) ) = 0 <-> "
      f"{FV('F', '( A NCPair z )', 'K')} <_ 1 )")
TVI = (f"( ( {TM} ` {PAKI} ) = 0 <-> {FV('F', '( A NCPair I )', 'K')} <_ 1 )")
vts, vtn = cong("vt", "z = I", f"( ( A e. NN0 & K e. NN0 & z e. NN0 ) -> {TV} )",
                f"( {AKI} -> {TVI} )", {("z", "I"): "vti"}, "wff")
klnfmintv = T(
    "klnfmintv",
    "Lemma for ~ klnffumin :  the test function of the bounded search in "
    "the fuel function of a minimization.",
    f"( {AKI} -> {TVI} )",
    [
        ("vti", "id", "", "( z = I -> z = I )"),
    ] + vts + [
        ("l", "klnfmintvlem", "", f"( ( A e. NN0 & K e. NN0 & z e. NN0 ) -> "
         f"{TV} )"),
        ("a", "vtoclg", f"{vtn} l", f"( I e. NN0 -> ( {AKI} -> {TVI} ) )"),
        ("b", "simp3", "", f"( {AKI} -> I e. NN0 )"),
        ("qed", "mpcom", "b a"),
    ],
    dv=["$d y z A $.", "$d y z K $.", "$d z I $.", "$d y z F $."],
)

ev, evn, _ = evalmpt("v", NK, "x", BMN, "( N NCPair K )", "p",
                     {("( NC1st ` ( N NCPair K ) )", "N"): "q1",
                      ("( NC2nd ` ( N NCPair K ) )", "K"): "q2"}, VMN("N", "K"))
klnfminval = T(
    "klnfminval",
    "Lemma for ~ klnffumin :  the value of the fuel function of a "
    "minimization.",
    f"( {NK} -> ( {EMN} ` ( N NCPair K ) ) = {VMN('N', 'K')} )",
    [
        ("p", "ncpaircl", "", f"( {NK} -> ( N NCPair K ) e. NN0 )"),
        ("q1", "nc1stpair", "", f"( {NK} -> ( NC1st ` ( N NCPair K ) ) = N )"),
        ("q2", "nc2ndpair", "", f"( {NK} -> ( NC2nd ` ( N NCPair K ) ) = K )"),
    ] + ev,
    dv=["$d i x y $.", "$d i x N $.", "$d i x K $.", "$d i x F $."],
)

BMNN = (f"inf ( ( {{ i e. ( 0 ..^ ( NC2nd ` n ) ) | ( {TM} ` ( ( NC1st ` n ) "
        f"NCPair i ) ) = 0 }} u. {{ ( NC2nd ` n ) }} ) , RR , < )")
H2 = "( ( x e. NN0 & ( NC2nd ` x ) e. NN0 ) & n = ( x NCPair ( NC2nd ` x ) ) )"
tps, tpn = prim("u", "F e. PrimRec", "y", TBY, {"F": "fp"})
cxs, cxn = cong("cx", H2, BMNN, CXM, {("( NC1st ` n )", "x"): "h3",
                                      ("( NC2nd ` n )", "( NC2nd ` x )"): "h6"})
pms, pmn = prim("w", "F e. PrimRec", "x", BMN, {"F": "fp", CXM: "cx"})
klnfminpr = T(
    "klnfminpr",
    "Lemma for ~ klnffumin :  the fuel function of a minimization is "
    "primitive recursive.",
    f"( F e. PrimRec -> {EMN} e. PrimRec )",
    [("fp", "id", "", "( F e. PrimRec -> F e. PrimRec )")] + tps + [
        ("b0", "primrecbmin", "", f"( {TM} e. PrimRec -> {M(BMNN, 'n')} e. "
         "PrimRec )"),
        ("b1", "syl", f"{tpn} b0"),
        ("h1", "simpr", "", f"( {H2} -> n = ( x NCPair ( NC2nd ` x ) ) )"),
        ("h1a", "simpl", "", f"( {H2} -> ( x e. NN0 & ( NC2nd ` x ) e. NN0 ) )"),
        ("h2", "fveq2d", "h1", f"( {H2} -> ( NC1st ` n ) = ( NC1st ` ( x NCPair "
         "( NC2nd ` x ) ) ) )"),
        ("h20", "nc1stpair", "", "( ( x e. NN0 & ( NC2nd ` x ) e. NN0 ) -> "
         "( NC1st ` ( x NCPair ( NC2nd ` x ) ) ) = x )"),
        ("h2a", "syl", "h1a h20"),
        ("h3", "eqtrd", "h2 h2a"),
        ("h4", "fveq2d", "h1", f"( {H2} -> ( NC2nd ` n ) = ( NC2nd ` ( x NCPair "
         "( NC2nd ` x ) ) ) )"),
        ("h50", "nc2ndpair", "", "( ( x e. NN0 & ( NC2nd ` x ) e. NN0 ) -> "
         "( NC2nd ` ( x NCPair ( NC2nd ` x ) ) ) = ( NC2nd ` x ) )"),
        ("h5", "syl", "h1a h50"),
        ("h6", "eqtrd", "h4 h5"),
    ] + cxs + [
        ("s0", "primrecmptsb2", cxn, f"( ( {M(BMNN, 'n')} e. PrimRec & "
         f"{PR('x')} & {PR('( NC2nd ` x )')} ) -> {PR(CXM)} )"),
        ("s1", "primrecmptid", "", PR("x")),
        ("s2", "primrecmpt2nd", "", f"( {PR('x')} -> {PR('( NC2nd ` x )')} )"),
        ("s3", "ax-mp", "s1 s2"),
        ("s4", "a1i", "s1", f"( F e. PrimRec -> {PR('x')} )"),
        ("s5", "a1i", "s3", f"( F e. PrimRec -> {PR('( NC2nd ` x )')} )"),
        ("cx", "syl3anc", "b1 s4 s5 s0"),
    ] + pms,
    dv=["$d i n x y $.", "$d i n x y F $."],
)

PH1 = f"( F e. PrimRec & {MF} )"
C3M = f"( {PH1} & ( a e. NN0 & b e. NN0 & c e. NN0 ) & ( {FV(EMN, 'a', 'b')} =/= 0 & b <_ c ) )"
C0 = CVK("a", "b")
AC0 = f"( a NCPair {C0} )"
X0 = FV("F", AC0, "b")
XC = FV("F", AC0, "c")
RJ = f"( {C3M} & j e. ( 0 ..^ {C0} ) )"
YB = FV("F", "( a NCPair j )", "b")
YC = FV("F", "( a NCPair j )", "c")
IF1 = f"if ( {XC} = 1 , ( {C0} + 1 ) , 0 )"
w2s, w2n = cong("w2", C3M, VMN("a", "c"), IF1, {(CVK("a", "c"), C0): "cq"})
w3s, w3n = cong("w3", C3M, IF1, VMN("a", "b"), {(XC, X0): "mx3"})
klnfminmo = T(
    "klnfminmo",
    "Lemma for ~ klnffumin :  the fuel function of a minimization is "
    "monotone.",
    f"( {PH1} -> {MO(EMN)} )",
    picks(C3M, {"fpr": "1l", "mof": "1r", "abc": "2", "ne": "3l",
                "le": "3r"}) + [
        ("a1", "simp1d", "abc"),
        ("b1", "simp2d", "abc"),
        ("c1", "simp3d", "abc"),
        ("v1a", "klnfminval", "", f"( ( a e. NN0 & b e. NN0 ) -> "
         f"{FV(EMN, 'a', 'b')} = {VMN('a', 'b')} )"),
        ("v1", "syl2anc", "a1 b1 v1a"),
        ("v2", "neeq1d", "v1", f"( {C3M} -> ( {FV(EMN, 'a', 'b')} =/= 0 <-> "
         f"{VMN('a', 'b')} =/= 0 ) )"),
        ("v3", "mpbid", "ne v2"),
        ("v4", "iffalse", "", f"( -. {X0} = 1 -> {VMN('a', 'b')} = 0 )"),
        ("v5", "necon1ai", "v4"),
        ("v6", "syl", "v3 v5"),
        ("c0n0", "prlembminnn0", "", f"( b e. NN0 -> {C0} e. NN0 )"),
        ("c0n", "syl", "b1 c0n0"),
        ("c0l0", "prlembminle", "", f"( b e. NN0 -> {C0} <_ b )"),
        ("c0l", "syl", "b1 c0l0"),
        ("r1", "nn0red", "c0n"),
        ("r2", "nn0red", "b1"),
        ("r3", "nn0red", "c1"),
        ("c0c", "letrd", "r1 r2 r3 c0l le"),
        ("one", "ax-1ne0", ""),
        ("one1", "a1i", "one", f"( {C3M} -> 1 =/= 0 )"),
        ("x0n", "eqnetrd", "v6 one1"),
        ("ac00", "ncpaircl", "", f"( ( a e. NN0 & {C0} e. NN0 ) -> {AC0} e. NN0 )"),
        ("ac0", "syl2anc", "a1 c0n ac00"),
        ("mx0", "klnfmo", "", f"( ( {MF} & ( {AC0} e. NN0 & b e. NN0 & "
         f"c e. NN0 ) ) -> {MOB('F', AC0, 'b', 'c')} )"),
        ("mx1", "3jca", "ac0 b1 c1"),
        ("mx2", "syl2anc", "mof mx1 mx0"),
        ("mx4", "jca", "x0n le"),
        ("mx3", "mpd", "mx4 mx2"),
        ("xc1", "eqtrd", "mx3 v6"),
        ("q4a", "klnfmintv", "", f"( ( a e. NN0 & c e. NN0 & {C0} e. NN0 ) -> ( "
         f"( {TM} ` ( ( a NCPair c ) NCPair {C0} ) ) = 0 <-> {XC} <_ 1 ) )"),
        ("q4b", "syl3anc", "a1 c1 c0n q4a"),
        ("q4c", "1le1", ""),
        ("q4d", "a1i", "q4c", f"( {C3M} -> 1 <_ 1 )"),
        ("q4e", "eqbrtrd", "xc1 q4d"),
        ("q4f", "mpbird", "q4e q4b"),
        ("q4", "a1d", "q4f", f"( {C3M} -> ( {C0} < c -> ( {TM} ` ( ( a NCPair "
         f"c ) NCPair {C0} ) ) = 0 ) )"),
        ("j0", "simpr", "", f"( {RJ} -> j e. ( 0 ..^ {C0} ) )"),
        ("j1a", "elfzonn0", "", f"( j e. ( 0 ..^ {C0} ) -> j e. NN0 )"),
        ("j1", "syl", "j0 j1a"),
        ("jb", "adantr", "b1", f"( {RJ} -> b e. NN0 )"),
        ("ja", "adantr", "a1", f"( {RJ} -> a e. NN0 )"),
        ("jc", "adantr", "c1", f"( {RJ} -> c e. NN0 )"),
        ("j2a", "prlembminnz", "", f"( ( b e. NN0 & j e. ( 0 ..^ {C0} ) ) -> "
         f"-. ( {TM} ` ( ( a NCPair b ) NCPair j ) ) = 0 )"),
        ("j2", "syl2anc", "jb j0 j2a"),
        ("j3a", "klnfmintv", "", f"( ( a e. NN0 & b e. NN0 & j e. NN0 ) -> ( "
         f"( {TM} ` ( ( a NCPair b ) NCPair j ) ) = 0 <-> {YB} <_ 1 ) )"),
        ("j3", "syl3anc", "ja jb j1 j3a"),
        ("j4", "mtbid", "j2 j3"),
        ("jf", "adantr", "fpr", f"( {RJ} -> F e. PrimRec )"),
        ("aj0", "ncpaircl", "", "( ( a e. NN0 & j e. NN0 ) -> ( a NCPair j ) "
         "e. NN0 )"),
        ("aj", "syl2anc", "ja j1 aj0"),
    ] + fvcl("yb", RJ, "F", "( a NCPair j )", "b", "jf", "aj", "jb") + [
        ("j5", "nn0red", "yb"),
        ("j6", "1re", ""),
        ("j6a", "a1i", "j6", f"( {RJ} -> 1 e. RR )"),
        ("j7", "ltnled", "j6a j5", f"( {RJ} -> ( 1 < {YB} <-> -. {YB} <_ 1 ) )"),
        ("j8", "mpbird", "j4 j7"),
        ("j9a", "klnfgt1ne0", "", f"( 1 < {YB} -> {YB} =/= 0 )"),
        ("j9", "syl", "j8 j9a"),
        ("jmo", "adantr", "mof", f"( {RJ} -> {MF} )"),
        ("jle", "adantr", "le", f"( {RJ} -> b <_ c )"),
        ("j10", "klnfmo", "", f"( ( {MF} & ( ( a NCPair j ) e. NN0 & b e. NN0 & "
         f"c e. NN0 ) ) -> {MOB('F', '( a NCPair j )', 'b', 'c')} )"),
        ("j11", "3jca", "aj jb jc"),
        ("j12", "syl2anc", "jmo j11 j10"),
        ("j13", "jca", "j9 jle"),
        ("j14", "mpd", "j13 j12"),
        ("j15", "breq1d", "j14", f"( {RJ} -> ( {YC} <_ 1 <-> {YB} <_ 1 ) )"),
        ("j16", "mtbird", "j4 j15"),
        ("j17a", "klnfmintv", "", f"( ( a e. NN0 & c e. NN0 & j e. NN0 ) -> ( "
         f"( {TM} ` ( ( a NCPair c ) NCPair j ) ) = 0 <-> {YC} <_ 1 ) )"),
        ("j17", "syl3anc", "ja jc j1 j17a"),
        ("q5", "mtbird", "j16 j17"),
        ("cq", "prlembmineq", "c1 c0n c0c q4 q5", f"( {C3M} -> {CVK('a', 'c')} "
         f"= {C0} )"),
        ("w1a", "klnfminval", "", f"( ( a e. NN0 & c e. NN0 ) -> "
         f"{FV(EMN, 'a', 'c')} = {VMN('a', 'c')} )"),
        ("w1", "syl2anc", "a1 c1 w1a"),
    ] + w2s + w3s + [
        ("t1", "eqtrd", f"w1 {w2n}"),
        ("t2", "eqtrd", f"t1 {w3n}"),
        ("t3", "eqtr4d", "t2 v1"),
        ("qed", "klnfmoi", "t3", f"( {PH1} -> {MO(EMN)} )"),
    ],
    dv=["$d a b c i j x y F $.", "$d a b c j p q r $."],
)


ZZ = "( ( K + L ) + B )"
CM1 = (f"( {PH1} & ( A e. NN0 & B e. NN0 ) & ( ( K e. NN0 & L e. NN0 ) & ( "
       f"{FV('F', '( A NCPair B )', 'L')} = 1 & A. m e. ( 0 ..^ B ) "
       f"{W('m', 'K')} ) ) )")
RJ1 = f"( {CM1} & j e. ( 0 ..^ B ) )"
XZ = FV("F", "( A NCPair B )", ZZ)
YJZ = FV("F", "( A NCPair j )", ZZ)
YJK = FV("F", "( A NCPair j )", "K")
IFB = f"if ( {XZ} = 1 , ( B + 1 ) , 0 )"
rjs, rjn = cong("rj", "m = j", W("m", "K"), W("j", "K"), {("m", "j"): "rji"},
                "wff")
c1s, c1n = cong("c1", CM1, VMN("A", ZZ), IFB, {(CVK("A", ZZ), "B"): "cq"})
klnfminlem1 = T(
    "klnfminlem1",
    "Lemma for ~ klnffumin :  enough fuel for the zero at ` B ` and for "
    "the nonzero values below ` B ` gives the result ` B ` of the "
    "minimization.",
    f"( {CM1} -> {FV(EMN, 'A', ZZ)} = ( B + 1 ) )",
    picks(CM1, {"fpr": "1l", "mof": "1r", "a1": "2l", "b1": "2r",
                "k1": "3ll", "l1": "3lr", "e1": "3rl", "all": "3rr"}) + [
        ("kl0", "nn0addcl", "", "( ( K e. NN0 & L e. NN0 ) -> ( K + L ) e. NN0 )"),
        ("kl", "syl2anc", "k1 l1 kl0"),
        ("z0", "nn0addcl", "", f"( ( ( K + L ) e. NN0 & B e. NN0 ) -> {ZZ} "
         "e. NN0 )"),
        ("z", "syl2anc", "kl b1 z0"),
        ("rk", "nn0red", "k1"),
        ("rl", "nn0red", "l1"),
        ("rb", "nn0red", "b1"),
        ("rkl", "nn0red", "kl"),
        ("rz", "nn0red", "z"),
        ("bz0", "nn0addge2", "", f"( ( B e. RR & ( K + L ) e. NN0 ) -> B <_ "
         f"{ZZ} )"),
        ("bz", "syl2anc", "rb kl bz0"),
        ("kkl0", "nn0addge1", "", "( ( K e. RR & L e. NN0 ) -> K <_ ( K + L ) )"),
        ("kkl", "syl2anc", "rk l1 kkl0"),
        ("klz0", "nn0addge1", "", f"( ( ( K + L ) e. RR & B e. NN0 ) -> "
         f"( K + L ) <_ {ZZ} )"),
        ("klz", "syl2anc", "rkl b1 klz0"),
        ("kz", "letrd", "rk rkl rz kkl klz"),
        ("lkl0", "nn0addge2", "", "( ( L e. RR & K e. NN0 ) -> L <_ ( K + L ) )"),
        ("lkl", "syl2anc", "rl k1 lkl0"),
        ("lz", "letrd", "rl rkl rz lkl klz"),
        ("ab0", "ncpaircl", "", "( ( A e. NN0 & B e. NN0 ) -> ( A NCPair B ) "
         "e. NN0 )"),
        ("ab", "syl2anc", "a1 b1 ab0"),
        ("one", "ax-1ne0", ""),
        ("one1", "a1i", "one", f"( {CM1} -> 1 =/= 0 )"),
        ("e1n", "eqnetrd", "e1 one1"),
        ("m0", "klnfmo", "", f"( ( {MF} & ( ( A NCPair B ) e. NN0 & L e. NN0 & "
         f"{ZZ} e. NN0 ) ) -> {MOB('F', '( A NCPair B )', 'L', ZZ)} )"),
        ("m1", "3jca", "ab l1 z"),
        ("m2", "syl2anc", "mof m1 m0"),
        ("m3", "jca", "e1n lz"),
        ("m4", "mpd", "m3 m2"),
        ("xz1", "eqtrd", "m4 e1"),
        ("q4a", "klnfmintv", "", f"( ( A e. NN0 & {ZZ} e. NN0 & B e. NN0 ) -> ( "
         f"( {TM} ` ( ( A NCPair {ZZ} ) NCPair B ) ) = 0 <-> {XZ} <_ 1 ) )"),
        ("q4b", "syl3anc", "a1 z b1 q4a"),
        ("q4c", "1le1", ""),
        ("q4d", "a1i", "q4c", f"( {CM1} -> 1 <_ 1 )"),
        ("q4e", "eqbrtrd", "xz1 q4d"),
        ("q4f", "mpbird", "q4e q4b"),
        ("q4", "a1d", "q4f", f"( {CM1} -> ( B < {ZZ} -> ( {TM} ` ( ( A NCPair "
         f"{ZZ} ) NCPair B ) ) = 0 ) )"),
        ("j0", "simpr", "", f"( {RJ1} -> j e. ( 0 ..^ B ) )"),
        ("j1a", "elfzonn0", "", "( j e. ( 0 ..^ B ) -> j e. NN0 )"),
        ("j1", "syl", "j0 j1a"),
        ("jall", "adantr", "all", f"( {RJ1} -> A. m e. ( 0 ..^ B ) {W('m', 'K')} )"),
        ("rji", "id", "", "( m = j -> m = j )"),
    ] + rjs + [
        ("jr", "rspcv", rjn, f"( j e. ( 0 ..^ B ) -> ( A. m e. ( 0 ..^ B ) "
         f"{W('m', 'K')} -> {W('j', 'K')} ) )"),
        ("jw", "sylc", "j0 jall jr"),
        ("jn0", "klnfgt1ne0", "", f"( 1 < {YJK} -> {YJK} =/= 0 )"),
        ("jn", "syl", "jw jn0"),
        ("ja", "adantr", "a1", f"( {RJ1} -> A e. NN0 )"),
        ("jk", "adantr", "k1", f"( {RJ1} -> K e. NN0 )"),
        ("jz", "adantr", "z", f"( {RJ1} -> {ZZ} e. NN0 )"),
        ("jkz", "adantr", "kz", f"( {RJ1} -> K <_ {ZZ} )"),
        ("jmo", "adantr", "mof", f"( {RJ1} -> {MF} )"),
        ("jf", "adantr", "fpr", f"( {RJ1} -> F e. PrimRec )"),
        ("aj0", "ncpaircl", "", "( ( A e. NN0 & j e. NN0 ) -> ( A NCPair j ) "
         "e. NN0 )"),
        ("aj", "syl2anc", "ja j1 aj0"),
        ("j2", "klnfmo", "", f"( ( {MF} & ( ( A NCPair j ) e. NN0 & K e. NN0 & "
         f"{ZZ} e. NN0 ) ) -> {MOB('F', '( A NCPair j )', 'K', ZZ)} )"),
        ("j3", "3jca", "aj jk jz"),
        ("j4", "syl2anc", "jmo j3 j2"),
        ("j5", "jca", "jn jkz"),
        ("j6", "mpd", "j5 j4"),
        ("j7", "breq2d", "j6", f"( {RJ1} -> ( 1 < {YJZ} <-> 1 < {YJK} ) )"),
        ("j8", "mpbird", "jw j7"),
    ] + fvcl("yz", RJ1, "F", "( A NCPair j )", ZZ, "jf", "aj", "jz") + [
        ("j9", "nn0red", "yz"),
        ("j10", "1re", ""),
        ("j10a", "a1i", "j10", f"( {RJ1} -> 1 e. RR )"),
        ("j11", "ltnled", "j10a j9", f"( {RJ1} -> ( 1 < {YJZ} <-> -. {YJZ} <_ 1 ) )"),
        ("j12", "mpbid", "j8 j11"),
        ("j13a", "klnfmintv", "", f"( ( A e. NN0 & {ZZ} e. NN0 & j e. NN0 ) -> ( "
         f"( {TM} ` ( ( A NCPair {ZZ} ) NCPair j ) ) = 0 <-> {YJZ} <_ 1 ) )"),
        ("j13", "syl3anc", "ja jz j1 j13a"),
        ("q5", "mtbird", "j12 j13"),
        ("cq", "prlembmineq", "z b1 bz q4 q5", f"( {CM1} -> {CVK('A', ZZ)} = B )"),
        ("v0", "klnfminval", "", f"( ( A e. NN0 & {ZZ} e. NN0 ) -> "
         f"{FV(EMN, 'A', ZZ)} = {VMN('A', ZZ)} )"),
        ("v1", "syl2anc", "a1 z v0"),
    ] + c1s + [
        ("c2", "iftrue", "", f"( {XZ} = 1 -> {IFB} = ( B + 1 ) )"),
        ("c3", "syl", "xz1 c2"),
        ("d1", "eqtrd", f"v1 {c1n}"),
        ("qed", "eqtrd", "d1 c3"),
    ],
    dv=["$d i j m x y A $.", "$d i j m x y B $.", "$d i j m x y K $.",
        "$d i j m x y L $.", "$d i j m x y F $.", "$d j m p q r $."],
)

CM2 = f"( {PH1} & ( A e. NN0 & K e. NN0 & B e. NN0 ) & {FV(EMN, 'A', 'K')} = ( B + 1 ) )"
C0K = CVK("A", "K")
X2 = FV("F", f"( A NCPair {C0K} )", "K")
RM2 = f"( {CM2} & m e. ( 0 ..^ B ) )"
YMK = FV("F", "( A NCPair m )", "K")
f1s, f1n = cong("f1", CM2, X2, FV("F", "( A NCPair B )", "K"), {(C0K, "B"): "cb"})
klnfminlem2 = T(
    "klnfminlem2",
    "Lemma for ~ klnffumin :  a fuel that gives the result ` B ` of the "
    "minimization gives the zero at ` B ` and nonzero values below ` B ` .",
    f"( {CM2} -> ( {FV('F', '( A NCPair B )', 'K')} = 1 & A. m e. ( 0 ..^ B ) "
    f"{W('m', 'K')} ) )",
    picks(CM2, {"fpr": "1l", "mof": "1r", "a1": "21", "k1": "22", "b1": "23",
                "e": "3"}) + [
        ("v0", "klnfminval", "", f"( ( A e. NN0 & K e. NN0 ) -> "
         f"{FV(EMN, 'A', 'K')} = {VMN('A', 'K')} )"),
        ("v1", "syl2anc", "a1 k1 v0"),
        ("e2", "eqtr3d", "v1 e"),
    ] + ne0("bn", CM2, "b1", "B") + [
        ("vn", "eqnetrd", "e2 bn"),
        ("x0", "iffalse", "", f"( -. {X2} = 1 -> {VMN('A', 'K')} = 0 )"),
        ("x1", "necon1ai", "x0"),
        ("x2", "syl", "vn x1"),
        ("t0", "iftrue", "", f"( {X2} = 1 -> {VMN('A', 'K')} = ( {C0K} + 1 ) )"),
        ("t1", "syl", "x2 t0"),
        ("e3", "eqtr3d", "t1 e2"),
        ("c0n0", "prlembminnn0", "", f"( K e. NN0 -> {C0K} e. NN0 )"),
        ("c0n", "syl", "k1 c0n0"),
        ("cc1", "nn0cnd", "c0n"),
        ("cc2", "nn0cnd", "b1"),
        ("cc3", "1cnd", "", f"( {CM2} -> 1 e. CC )"),
        ("cc4", "addcan2d", "cc1 cc2 cc3"),
        ("cb", "mpbid", "e3 cc4"),
    ] + f1s + [
        ("g1", "eqtr3d", f"{f1n} x2"),
        ("m0", "simpr", "", f"( {RM2} -> m e. ( 0 ..^ B ) )"),
        ("m0a", "oveq2d", "cb", f"( {CM2} -> ( 0 ..^ {C0K} ) = ( 0 ..^ B ) )"),
        ("m0b", "adantr", "m0a", f"( {RM2} -> ( 0 ..^ {C0K} ) = ( 0 ..^ B ) )"),
        ("m1", "eleqtrrd", "m0 m0b"),
        ("mk", "adantr", "k1", f"( {RM2} -> K e. NN0 )"),
        ("ma", "adantr", "a1", f"( {RM2} -> A e. NN0 )"),
        ("mf", "adantr", "fpr", f"( {RM2} -> F e. PrimRec )"),
        ("m2a", "prlembminnz", "", f"( ( K e. NN0 & m e. ( 0 ..^ {C0K} ) ) -> "
         f"-. ( {TM} ` ( ( A NCPair K ) NCPair m ) ) = 0 )"),
        ("m2", "syl2anc", "mk m1 m2a"),
        ("m3a", "elfzonn0", "", "( m e. ( 0 ..^ B ) -> m e. NN0 )"),
        ("m3", "syl", "m0 m3a"),
        ("m4a", "klnfmintv", "", f"( ( A e. NN0 & K e. NN0 & m e. NN0 ) -> ( "
         f"( {TM} ` ( ( A NCPair K ) NCPair m ) ) = 0 <-> {YMK} <_ 1 ) )"),
        ("m4", "syl3anc", "ma mk m3 m4a"),
        ("m5", "mtbid", "m2 m4"),
        ("am0", "ncpaircl", "", "( ( A e. NN0 & m e. NN0 ) -> ( A NCPair m ) "
         "e. NN0 )"),
        ("am", "syl2anc", "ma m3 am0"),
    ] + fvcl("ym", RM2, "F", "( A NCPair m )", "K", "mf", "am", "mk") + [
        ("m6", "nn0red", "ym"),
        ("m7", "1re", ""),
        ("m7a", "a1i", "m7", f"( {RM2} -> 1 e. RR )"),
        ("m8", "ltnled", "m7a m6", f"( {RM2} -> ( 1 < {YMK} <-> -. {YMK} <_ 1 ) )"),
        ("m9", "mpbird", "m5 m8"),
        ("m10", "ralrimiva", "m9"),
        ("qed", "jca", "g1 m10"),
    ],
    dv=["$d i m x y A $.", "$d i m x y B $.", "$d i m x y K $.",
        "$d i m x y F $.", "$d m p q r $."],
)

GFF = GF("F")
XF = f"( ( {MF} & B e. NN0 ) & ( {GFF} ` A ) = B )"
klnffveq = T(
    "klnffveq",
    "Lemma for ~ partrecssklnf :  the value of the partial function "
    "described by a monotone fuel function is a nonnegative integer "
    "` B ` exactly when it relates its argument to ` B ` .",
    f"( ( {MF} & B e. NN0 ) -> ( ( {GFF} ` A ) = B <-> A {GFF} B ) )",
    [
        ("x1", "simpr", "", f"( {XF} -> ( {GFF} ` A ) = B )"),
        ("x2", "simplr", "", f"( {XF} -> B e. NN0 )"),
        ("x3", "eqeltrd", "x1 x2"),
        ("x4", "prlem0nn0", ""),
        ("x5", "nelne2", "", f"( ( ( {GFF} ` A ) e. NN0 & -. (/) e. NN0 ) -> "
         f"( {GFF} ` A ) =/= (/) )"),
        ("x6", "sylancl", "x3 x4 x5"),
        ("x7", "ndmfv", "", f"( -. A e. dom {GFF} -> ( {GFF} ` A ) = (/) )"),
        ("x8", "necon1ai", "x7"),
        ("x9", "syl", "x6 x8"),
        ("x10", "jca", "x9 x1"),
        ("f0", "klnffun", "", f"( {MF} -> Fun {GFF} )"),
        ("f1", "simpll", "", f"( {XF} -> {MF} )"),
        ("f2", "syl", "f1 f0"),
        ("f3", "funbrfv2b", "", f"( Fun {GFF} -> ( A {GFF} B <-> ( A e. dom "
         f"{GFF} & ( {GFF} ` A ) = B ) ) )"),
        ("f4", "syl", "f2 f3"),
        ("f5", "mpbird", "x10 f4"),
        ("fw", "ex", "f5"),
        ("b1", "simpl", "", f"( ( {MF} & B e. NN0 ) -> {MF} )"),
        ("b2", "syl", "b1 f0"),
        ("b3", "funbrfv", "", f"( Fun {GFF} -> ( A {GFF} B -> ( {GFF} ` A ) = "
         "B ) )"),
        ("bw", "syl", "b2 b3"),
        ("qed", "impbid", "fw bw"),
    ],
)

C0A = f"( {MF} & A e. NN0 )"
d3s, d3n = cong("d3c", "o = k", f"{FV('F', 'A', 'o')} = 1",
                f"{FV('F', 'A', 'k')} = 1", {("o", "k"): "d3i"}, "wff")
klnffv0 = T(
    "klnffv0",
    "Lemma for ~ partrecssklnf :  the value of the partial function "
    "described by a monotone fuel function is zero exactly when some fuel "
    "gives the value ` 1 ` .",
    f"( {C0A} -> ( ( {GFF} ` A ) = 0 <-> E. k e. NN0 {FV('F', 'A', 'k')} = 1 ) )",
    [
        ("a0", "klnffveq", "", f"( ( {MF} & 0 e. NN0 ) -> ( ( {GFF} ` A ) = 0 "
         f"<-> A {GFF} 0 ) )"),
        ("z", "0nn0", ""),
        ("z1", "a1i", "z", f"( {C0A} -> 0 e. NN0 )"),
        ("m", "simpl", "", f"( {C0A} -> {MF} )"),
        ("a1", "syl2anc", "m z1 a0"),
        ("b", "klnffubr", "", f"( A {GFF} 0 <-> {BR('F', 'A', '0')} )"),
        ("c0", "simpr", "", f"( {C0A} -> A e. NN0 )"),
        ("c1", "jca", "c0 z1"),
        ("c", "biantrurd", "c1", f"( {C0A} -> ( E. o e. NN0 {FV('F', 'A', 'o')} "
         f"= ( 0 + 1 ) <-> {BR('F', 'A', '0')} ) )"),
        ("d1a", "0p1e1", ""),
        ("d1", "eqeq2i", "d1a", f"( {FV('F', 'A', 'o')} = ( 0 + 1 ) <-> "
         f"{FV('F', 'A', 'o')} = 1 )"),
        ("d2", "rexbii", "d1", f"( E. o e. NN0 {FV('F', 'A', 'o')} = ( 0 + 1 ) "
         f"<-> E. o e. NN0 {FV('F', 'A', 'o')} = 1 )"),
        ("d3i", "id", "", "( o = k -> o = k )"),
    ] + d3s + [
        ("d3", "cbvrexvw", d3n,
         f"( E. o e. NN0 {FV('F', 'A', 'o')} = 1 <-> E. k e. NN0 "
         f"{FV('F', 'A', 'k')} = 1 )"),
        ("d4", "bitri", "d2 d3"),
        ("e2", "bitrdi", "a1 b"),
        ("e3", "bitr4d", "e2 c"),
        ("qed", "bitrdi", "e3 d4"),
    ],
    dv=["$d k o A $.", "$d k o F $."],
)


PV = f"( {PH1} & A e. NN0 )"
XV = f"( {PV} & ( {GFF} ` A ) e. NN )"
YV = f"( {XV} & A {GFF} s )"
ZV = f"( ( {YV} & i e. NN0 ) & {FV('F', 'A', 'i')} = ( s + 1 ) )"
QV = f"( ( {PV} & k e. NN0 ) & 1 < {FV('F', 'A', 'k')} )"
WV = FV("F", "A", "k")
PW = PRED(WV)
zks, zkn = cong("zk", "k = i", f"1 < {FV('F', 'A', 'k')}",
                f"1 < {FV('F', 'A', 'i')}", {("k", "i"): "zki"}, "wff")
klnffvnn = T(
    "klnffvnn",
    "Lemma for ~ partrecssklnf :  the value of the partial function "
    "described by a monotone primitive recursive fuel function is a "
    "positive integer exactly when some fuel gives a value greater than "
    "` 1 ` .",
    f"( {PV} -> ( ( {GFF} ` A ) e. NN <-> E. k e. NN0 1 < {WV} ) )",
    [
        ("x1", "simpr", "", f"( {XV} -> ( {GFF} ` A ) e. NN )"),
        ("x2a", "nnnn0", "", f"( ( {GFF} ` A ) e. NN -> ( {GFF} ` A ) e. NN0 )"),
        ("x2", "syl", "x1 x2a"),
        ("x4", "prlem0nn0", ""),
        ("x5", "nelne2", "", f"( ( ( {GFF} ` A ) e. NN0 & -. (/) e. NN0 ) -> "
         f"( {GFF} ` A ) =/= (/) )"),
        ("x6", "sylancl", "x2 x4 x5"),
        ("x7", "ndmfv", "", f"( -. A e. dom {GFF} -> ( {GFF} ` A ) = (/) )"),
        ("x8", "necon1ai", "x7"),
        ("x9", "syl", "x6 x8"),
        ("xa", "simplr", "", f"( {XV} -> A e. NN0 )"),
        ("x10", "eldmg", "", f"( A e. NN0 -> ( A e. dom {GFF} <-> "
         f"E. s A {GFF} s ) )"),
        ("x11", "syl", "xa x10"),
        ("x12", "mpbid", "x9 x11"),
    ] + picks(YV, {"y0": "r", "ymo": "lllr"}) + [
        ("y1a", "klnffun", "", f"( {MF} -> Fun {GFF} )"),
        ("y1", "syl", "ymo y1a"),
        ("y2", "funbrfv", "", f"( Fun {GFF} -> ( A {GFF} s -> ( {GFF} ` A ) "
         "= s ) )"),
        ("y3", "syl", "y1 y2"),
        ("y4", "mpd", "y0 y3"),
        ("y5", "eleq1d", "y4", f"( {YV} -> ( ( {GFF} ` A ) e. NN <-> s e. NN ) )"),
        ("y6", "adantr", "x1", f"( {YV} -> ( {GFF} ` A ) e. NN )"),
        ("y7", "mpbid", "y6 y5"),
        ("y8", "klnffubr", "", f"( A {GFF} s <-> {BR('F', 'A', 's')} )"),
        ("y9", "sylib", "y0 y8"),
        ("y10", "simprd", "y9"),
    ] + ren("y11", "F", "A", "s", "o", "i") + [
        ("y12", "sylib", "y10 y11"),
        ("z1", "simpr", "", f"( {ZV} -> {FV('F', 'A', 'i')} = ( s + 1 ) )"),
        ("zs", "ad2antrr", "y7", f"( {ZV} -> s e. NN )"),
        ("z2a", "nnge1", "", "( s e. NN -> 1 <_ s )"),
        ("z2", "syl", "zs z2a"),
        ("z3", "nnred", "zs"),
        ("z4a", "ltp1", "", "( s e. RR -> s < ( s + 1 ) )"),
        ("z4", "syl", "z3 z4a"),
        ("z5a", "1re", ""),
        ("z5", "a1i", "z5a", f"( {ZV} -> 1 e. RR )"),
        ("z6a", "peano2re", "", "( s e. RR -> ( s + 1 ) e. RR )"),
        ("z6", "syl", "z3 z6a"),
        ("z7", "lelttrd", "z5 z3 z6 z2 z4"),
        ("z8", "breq2d", "z1", f"( {ZV} -> ( 1 < {FV('F', 'A', 'i')} <-> "
         "1 < ( s + 1 ) ) )"),
        ("z9", "mpbird", "z7 z8"),
        ("zki", "id", "", "( k = i -> k = i )"),
    ] + zks + [
        ("z10", "rspcev", zkn, f"( ( i e. NN0 & 1 < {FV('F', 'A', 'i')} ) -> "
         f"E. k e. NN0 1 < {WV} )"),
        ("zi", "simplr", "", f"( {ZV} -> i e. NN0 )"),
        ("z11", "syl2anc", "zi z9 z10"),
        ("z12", "ex", "z11"),
        ("z13", "rexlimdva", "z12"),
        ("z14", "mpd", "y12 z13"),
        ("z15", "ex", "z14"),
        ("z16", "exlimdv", "z15", f"( {XV} -> ( E. s A {GFF} s -> E. k e. NN0 "
         f"1 < {WV} ) )"),
        ("z17", "mpd", "x12 z16"),
        ("fw", "ex", "z17"),
    ] + picks(QV, {"qfpr": "llll", "qmo": "lllr", "qa": "llr", "qk": "lr",
                   "qlt": "r"})
    + fvcl("q1", QV, "F", "A", "k", "qfpr", "qa", "qk") + [
        ("q2a", "klnfgt1ne0", "", f"( 1 < {WV} -> {WV} =/= 0 )"),
        ("q2", "syl", "qlt q2a"),
        ("q3", "klnfpred", "", f"( ( {WV} e. NN0 & {WV} =/= 0 ) -> ( {PW} e. "
         f"NN0 & {WV} = ( {PW} + 1 ) ) )"),
        ("q3c", "syl2anc", "q1 q2 q3"),
        ("q3a", "simpld", "q3c"),
        ("q3b", "simprd", "q3c"),
        ("q4a", "jca", "qa q3a"),
        ("q4b", "3jca", "q4a qk q3b"),
        ("q4c", "klnffubri", "", f"( ( ( A e. NN0 & {PW} e. NN0 ) & k e. NN0 & "
         f"{WV} = ( {PW} + 1 ) ) -> A {GFF} {PW} )"),
        ("q4", "syl", "q4b q4c"),
        ("q5a", "klnffun", "", f"( {MF} -> Fun {GFF} )"),
        ("q5b", "syl", "qmo q5a"),
        ("q5c", "funbrfv", "", f"( Fun {GFF} -> ( A {GFF} {PW} -> ( {GFF} ` A ) "
         f"= {PW} ) )"),
        ("q5d", "syl", "q5b q5c"),
        ("q5", "mpd", "q4 q5d"),
        ("q6a", "breq2d", "q3b", f"( {QV} -> ( 1 < {WV} <-> 1 < ( {PW} + 1 ) ) )"),
        ("q6", "mpbid", "qlt q6a"),
        ("q7a", "zleltp1", "", f"( ( 1 e. ZZ & {PW} e. ZZ ) -> ( 1 <_ {PW} <-> "
         f"1 < ( {PW} + 1 ) ) )"),
        ("q7b", "1z", ""),
        ("q7c", "a1i", "q7b", f"( {QV} -> 1 e. ZZ )"),
        ("q7d", "nn0zd", "q3a"),
        ("q7e", "syl2anc", "q7c q7d q7a"),
        ("q7", "mpbird", "q6 q7e"),
        ("q8a", "elnnnn0c", "", f"( {PW} e. NN <-> ( {PW} e. NN0 & 1 <_ {PW} ) )"),
        ("q8b", "jca", "q3a q7"),
        ("q8", "sylibr", "q8b q8a"),
        ("q9a", "eleq1d", "q5", f"( {QV} -> ( ( {GFF} ` A ) e. NN <-> {PW} e. "
         "NN ) )"),
        ("q9", "mpbird", "q8 q9a"),
        ("q10", "ex", "q9"),
        ("bw", "rexlimdva", "q10"),
        ("qed", "impbid", "fw bw"),
    ],
    dv=["$d i k s A $.", "$d i k s F $.", "$d i k s d h o $.",
        "$d i k s p q r $."],
)


def WA(m, k):
    return W(m, k, "a")


PF2 = f"( {PH1} & f = {GFF} )"
PMO = ("{ <. x , n >. | ( ( x e. NN0 & n e. NN0 ) & ( ( f ` ( x NCPair n ) ) "
       "= 0 & A. m e. ( 0 ..^ n ) ( f ` ( x NCPair m ) ) e. NN ) ) }")


def PHI(f, a, b):
    return (f"( ( {f} ` ( {a} NCPair {b} ) ) = 0 & A. m e. ( 0 ..^ {b} ) "
            f"( {f} ` ( {a} NCPair m ) ) e. NN )")


PA2 = f"( {PF2} & ( a e. NN0 & b e. NN0 ) )"
PSI2 = (f"( E. k e. NN0 {FV('F', '( a NCPair b )', 'k')} = 1 & A. m e. "
        f"( 0 ..^ b ) E. k e. NN0 {WA('m', 'k')} )")
EXO = f"E. o e. NN0 {FV(EMN, 'a', 'o')} = ( b + 1 )"
EA2 = f"( {PA2} & {PSI2} )"
CONJ2 = f"( A. m e. ( 0 ..^ b ) {WA('m', 'j')} & {FV('F', '( a NCPair b )', 'l')} = 1 )"
EB2 = f"( ( {EA2} & ( j e. NN0 & l e. NN0 ) ) & {CONJ2} )"
ZJ = "( ( j + l ) + b )"
EC2 = f"( {PA2} & {EXO} )"
ED2 = f"( ( {EC2} & j e. NN0 ) & {FV(EMN, 'a', 'j')} = ( b + 1 ) )"
RMM = f"( {PA2} & m e. ( 0 ..^ b ) )"
babs, babn = cong("ba", "( x = a & n = b )", PHI("f", "x", "n"),
                  PHI("f", "a", "b"), {("x", "a"): "bax", ("n", "b"): "ban"},
                  "wff")
c1s, c1n = cong("c1", PF2, PHI("f", "a", "b"), PHI(GFF, "a", "b"),
                {("f", GFF): "pf2"}, "wff")
e4s, e4n = cong("e4c", "k = j", f"A. m e. ( 0 ..^ b ) {WA('m', 'k')}",
                f"A. m e. ( 0 ..^ b ) {WA('m', 'j')}", {("k", "j"): "e4i"}, "wff")
e5s, e5n = cong("e5c", "k = l", f"{FV('F', '( a NCPair b )', 'k')} = 1",
                f"{FV('F', '( a NCPair b )', 'l')} = 1", {("k", "l"): "e5i"}, "wff")
eos, eon = cong("eoc", f"o = {ZJ}", f"{FV(EMN, 'a', 'o')} = ( b + 1 )",
                f"{FV(EMN, 'a', ZJ)} = ( b + 1 )", {("o", ZJ): "eoi"}, "wff")
g1s, g1n = cong("g1c", "k = j", f"{FV('F', '( a NCPair b )', 'k')} = 1",
                f"{FV('F', '( a NCPair b )', 'j')} = 1", {("k", "j"): "g1i"}, "wff")
g2s, g2n = cong("g2c", "k = j", WA("m", "k"), WA("m", "j"), {("k", "j"): "g2i"},
                "wff")
klnfmineq = T(
    "klnfmineq",
    "Lemma for ~ klnffumin :  the minimization ~ df-prmin of the partial "
    "function described by a monotone primitive recursive fuel function is "
    "described by a fuel function that searches, with the given fuel, for "
    "the least argument whose value is not greater than ` 1 ` .",
    f"( {PF2} -> ( prMin ` f ) = {GF(EMN)} )",
    [
        ("v", "vex", "", "f e. _V"),
        ("pv", "prminval", "", f"( f e. _V -> ( prMin ` f ) = {PMO} )"),
        ("pv1", "ax-mp", "v pv"),
        ("bpm", "breqi", "pv1", f"( a ( prMin ` f ) b <-> a {PMO} b )"),
        ("bax", "simpl", "", "( ( x = a & n = b ) -> x = a )"),
        ("ban", "simpr", "", "( ( x = a & n = b ) -> n = b )"),
    ] + babs + [
        ("pmo", "eqid", "", f"{PMO} = {PMO}"),
        ("bab", "brab2a", f"{babn} pmo", f"( a {PMO} b <-> ( ( a e. NN0 & "
         f"b e. NN0 ) & {PHI('f', 'a', 'b')} ) )"),
        ("pf2", "simpr", "", f"( {PF2} -> f = {GFF} )"),
    ] + c1s + picks(PA2, {"pph": "ll", "pmo": "llr", "pfpr": "lll", "pa": "rl",
                          "pb": "rr"}) + [
        ("d0", "ncpaircl", "", "( ( a e. NN0 & b e. NN0 ) -> ( a NCPair b ) "
         "e. NN0 )"),
        ("d0a", "syl2anc", "pa pb d0"),
        ("d1a", "klnffv0", "", f"( ( {MF} & ( a NCPair b ) e. NN0 ) -> ( "
         f"( {GFF} ` ( a NCPair b ) ) = 0 <-> E. k e. NN0 "
         f"{FV('F', '( a NCPair b )', 'k')} = 1 ) )"),
        ("d1", "syl2anc", "pmo d0a d1a"),
        ("dm1", "adantr", "pph", f"( {RMM} -> {PH1} )"),
        ("dm2", "simpr", "", f"( {RMM} -> m e. ( 0 ..^ b ) )"),
        ("dm3", "elfzonn0", "", "( m e. ( 0 ..^ b ) -> m e. NN0 )"),
        ("dm4", "syl", "dm2 dm3"),
        ("dm5", "adantr", "pa", f"( {RMM} -> a e. NN0 )"),
        ("dm6", "ncpaircl", "", "( ( a e. NN0 & m e. NN0 ) -> ( a NCPair m ) "
         "e. NN0 )"),
        ("dm7", "syl2anc", "dm5 dm4 dm6"),
        ("dm8", "klnffvnn", "", f"( ( {PH1} & ( a NCPair m ) e. NN0 ) -> ( "
         f"( {GFF} ` ( a NCPair m ) ) e. NN <-> E. k e. NN0 {WA('m', 'k')} ) )"),
        ("dm9", "syl2anc", "dm1 dm7 dm8"),
        ("d2", "ralbidva", "dm9"),
        ("d3", "anbi12d", "d1 d2", f"( {PA2} -> ( {PHI(GFF, 'a', 'b')} <-> "
         f"{PSI2} ) )"),
    ] + picks(EA2, {"ea1": "rl", "ea2": "rr", "eamo": "lllr", "eaa": "lrl",
                    "eab": "lrr"}) + [
        ("e3a", "klnfcoll", "", f"( ( {MF} & a e. NN0 & b e. NN0 ) -> ( "
         f"A. m e. ( 0 ..^ b ) E. k e. NN0 {WA('m', 'k')} -> E. k e. NN0 "
         f"A. m e. ( 0 ..^ b ) {WA('m', 'k')} ) )"),
        ("e3b", "syl3anc", "eamo eaa eab e3a"),
        ("e3", "mpd", "ea2 e3b"),
        ("e4i", "id", "", "( k = j -> k = j )"),
    ] + e4s + [
        ("e4", "cbvrexvw", e4n, f"( E. k e. NN0 A. m e. ( 0 ..^ b ) "
         f"{WA('m', 'k')} <-> E. j e. NN0 A. m e. ( 0 ..^ b ) {WA('m', 'j')} )"),
        ("e4b", "sylib", "e3 e4"),
        ("e5i", "id", "", "( k = l -> k = l )"),
    ] + e5s + [
        ("e5", "cbvrexvw", e5n, f"( E. k e. NN0 {FV('F', '( a NCPair b )', 'k')} "
         f"= 1 <-> E. l e. NN0 {FV('F', '( a NCPair b )', 'l')} = 1 )"),
        ("e5b", "sylib", "ea1 e5"),
        ("e6", "jca", "e4b e5b"),
        ("e7", "reeanv", "", f"( E. j e. NN0 E. l e. NN0 {CONJ2} <-> ( E. j e. "
         f"NN0 A. m e. ( 0 ..^ b ) {WA('m', 'j')} & E. l e. NN0 "
         f"{FV('F', '( a NCPair b )', 'l')} = 1 ) )"),
        ("e8", "sylibr", "e6 e7"),
    ] + picks(EB2, {"ebph": "lllll", "ebab": "lllr", "ebjl": "lr",
                    "ebj": "lrl", "ebl": "lrr", "ebc1": "rl", "ebc2": "rr",
                    "eba": "lllrl", "ebb": "lllrr"}) + [
        ("eb1", "jca", "ebc2 ebc1"),
        ("eb2", "jca", "ebjl eb1"),
        ("eb3", "klnfminlem1", "", f"( ( {PH1} & ( a e. NN0 & b e. NN0 ) & ( ( "
         f"j e. NN0 & l e. NN0 ) & ( {FV('F', '( a NCPair b )', 'l')} = 1 & "
         f"A. m e. ( 0 ..^ b ) {WA('m', 'j')} ) ) ) -> {FV(EMN, 'a', ZJ)} = "
         "( b + 1 ) )"),
        ("eb4", "syl3anc", "ebph ebab eb2 eb3"),
        ("eb5", "nn0addcl", "", "( ( j e. NN0 & l e. NN0 ) -> ( j + l ) e. NN0 )"),
        ("eb6", "syl2anc", "ebj ebl eb5"),
        ("eb7", "nn0addcl", "", f"( ( ( j + l ) e. NN0 & b e. NN0 ) -> {ZJ} "
         "e. NN0 )"),
        ("eb8", "syl2anc", "eb6 ebb eb7"),
        ("eoi", "id", "", f"( o = {ZJ} -> o = {ZJ} )"),
    ] + eos + [
        ("eb9", "rspcev", eon, f"( ( {ZJ} e. NN0 & {FV(EMN, 'a', ZJ)} = "
         f"( b + 1 ) ) -> {EXO} )"),
        ("eb10", "syl2anc", "eb8 eb4 eb9"),
        ("eb11", "ex", "eb10"),
        ("eb12", "rexlimdvva", "eb11"),
        ("eb13", "mpd", "e8 eb12"),
        ("efw", "ex", "eb13"),
        ("ec1", "simpr", "", f"( {EC2} -> {EXO} )"),
    ] + ren("ec2", EMN, "a", "b", "o", "j") + [
        ("ec3", "sylib", "ec1 ec2"),
    ] + picks(ED2, {"edph": "lllll", "eda": "lllrl", "edb": "lllrr",
                    "edj": "lr", "ede": "r"}) + [
        ("ed1", "3jca", "eda edj edb"),
        ("ed2", "klnfminlem2", "", f"( ( {PH1} & ( a e. NN0 & j e. NN0 & "
         f"b e. NN0 ) & {FV(EMN, 'a', 'j')} = ( b + 1 ) ) -> ( "
         f"{FV('F', '( a NCPair b )', 'j')} = 1 & A. m e. ( 0 ..^ b ) "
         f"{WA('m', 'j')} ) )"),
        ("ed3", "syl3anc", "edph ed1 ede ed2"),
        ("ed4", "simpld", "ed3"),
        ("ed5", "simprd", "ed3"),
        ("g1i", "id", "", "( k = j -> k = j )"),
    ] + g1s + [
        ("ed6", "rspcev", g1n, f"( ( j e. NN0 & {FV('F', '( a NCPair b )', 'j')} "
         f"= 1 ) -> E. k e. NN0 {FV('F', '( a NCPair b )', 'k')} = 1 )"),
        ("ed7", "syl2anc", "edj ed4 ed6"),
        ("g2i", "id", "", "( k = j -> k = j )"),
    ] + g2s + [
        ("ed8", "rspcev", g2n, f"( ( j e. NN0 & {WA('m', 'j')} ) -> "
         f"E. k e. NN0 {WA('m', 'k')} )"),
        ("ed9", "ex", "ed8"),
        ("ed10", "ralimdv", "ed9", f"( j e. NN0 -> ( A. m e. ( 0 ..^ b ) "
         f"{WA('m', 'j')} -> A. m e. ( 0 ..^ b ) E. k e. NN0 {WA('m', 'k')} ) )"),
        ("ed11", "sylc", "edj ed5 ed10"),
        ("ed12", "jca", "ed7 ed11"),
        ("ed13", "ex", "ed12"),
        ("ed14", "rexlimdva", "ed13"),
        ("ed15", "mpd", "ec3 ed14"),
        ("ebw", "ex", "ed15"),
        ("e", "impbid", "efw ebw"),
        ("f0a", "adantr", c1n, f"( {PA2} -> ( {PHI('f', 'a', 'b')} <-> "
         f"{PHI(GFF, 'a', 'b')} ) )"),
        ("f0", "bitrd", "f0a d3"),
        ("f1", "bitrd", "f0 e"),
        ("f2", "pm5.32da", "f1"),
        ("g", "klnffubr", "", f"( a {GF(EMN)} b <-> {BR(EMN, 'a', 'b')} )"),
        ("h1", "bitri", "bpm bab"),
        ("h2", "bitrid", "h1 f2"),
        ("h3", "bitr4di", "h2 g"),
        ("r1", "prminss", "", "( prMin ` f ) C_ ( NN0 X. NN0 )"),
        ("r2", "relxp", "", "Rel ( NN0 X. NN0 )"),
        ("r3", "relss", "", "( ( prMin ` f ) C_ ( NN0 X. NN0 ) -> ( Rel ( NN0 "
         "X. NN0 ) -> Rel ( prMin ` f ) ) )"),
        ("r4", "mp2", "r1 r2 r3"),
        ("r5", "a1i", "r4", f"( {PF2} -> Rel ( prMin ` f ) )"),
        ("r6", "relopab", "", f"Rel {GF(EMN)}"),
        ("r7", "a1i", "r6", f"( {PF2} -> Rel {GF(EMN)} )"),
        ("qed", "eqbrrdv", "r5 r7 h3"),
    ],
    dv=["$d a b j k l m n x f F $.", "$d a b j k l m n x d h o p q r $.",
        "$d a b j k l m n i y $.", "$d o j l b $.", "$d i x y F $."],
)

klnffumin = T(
    "klnffumin",
    "The partial functions described by monotone primitive recursive fuel "
    "functions are closed under minimization ~ df-prmin .",
    f"( {PF2} -> ( prMin ` f ) e. {FU} )",
    [
        ("a", "klnfmineq", "", f"( {PF2} -> ( prMin ` f ) = {GF(EMN)} )"),
        ("b0", "simpll", "", f"( {PF2} -> F e. PrimRec )"),
        ("b1", "klnfminpr", "", f"( F e. PrimRec -> {EMN} e. PrimRec )"),
        ("b", "syl", "b0 b1"),
        ("c0", "simpl", "", f"( {PF2} -> {PH1} )"),
        ("c1", "klnfminmo", "", f"( {PH1} -> {MO(EMN)} )"),
        ("c", "syl", "c0 c1"),
        ("d", "jca", "b c"),
        ("e", "klnffuel", "", f"( ( {EMN} e. PrimRec & {MO(EMN)} ) -> "
         f"{GF(EMN)} e. {FU} )"),
        ("f", "syl", "d e"),
        ("qed", "eqeltrd", "a f"),
    ],
    dv=["$d e w i x y F $.", "$d i x y d h o $.", "$d i x y p q r $.",
        "$d i x y f $.", "$d f F $."],
)


PMS = "( NN0 ^pm NN0 )"
klnffupm = T(
    "klnffupm",
    "Lemma for ~ partrecssklnf :  the partial function described by a "
    "monotone fuel function is a partial function on ` NN0 ` .",
    f"( {MF} -> {GFF} e. {PMS} )",
    [
        ("a", "klnffun", "", f"( {MF} -> Fun {GFF} )"),
        ("b0", "opabssxp", "", f"{GFF} C_ ( NN0 X. NN0 )"),
        ("b1", "dmss", "", f"( {GFF} C_ ( NN0 X. NN0 ) -> dom {GFF} C_ "
         "dom ( NN0 X. NN0 ) )"),
        ("b2", "ax-mp", "b0 b1"),
        ("b3", "dmxpss", "", "dom ( NN0 X. NN0 ) C_ NN0"),
        ("b", "sstri", "b2 b3"),
        ("b4", "a1i", "b", f"( {MF} -> dom {GFF} C_ NN0 )"),
        ("c1", "rnss", "", f"( {GFF} C_ ( NN0 X. NN0 ) -> ran {GFF} C_ "
         "ran ( NN0 X. NN0 ) )"),
        ("c2", "ax-mp", "b0 c1"),
        ("c3", "rnxpss", "", "ran ( NN0 X. NN0 ) C_ NN0"),
        ("c", "sstri", "c2 c3"),
        ("c4", "a1i", "c", f"( {MF} -> ran {GFF} C_ NN0 )"),
        ("d", "prlempm", "", f"( ( Fun {GFF} & dom {GFF} C_ NN0 & ran {GFF} "
         f"C_ NN0 ) -> {GFF} e. {PMS} )"),
        ("qed", "syl3anc", "a b4 c4 d"),
    ],
)

G1B = ("if ( ( NC2nd ` ( NC2nd ` y ) ) = 0 , 0 , ( G ` ( ( ( NC1st ` ( NC1st ` y ) ) "
       f"NCPair ( ( NC1st ` ( NC2nd ` y ) ) NCPair {PRED('( NC2nd ` ( NC2nd ` y ) )')} ) ) "
       "NCPair ( NC2nd ` ( NC1st ` y ) ) ) ) )")
G1 = M(G1B, "y")
RRR = f"( F prRec {G1} )"
ERB = (f"( {RRR} ` ( ( ( NC1st ` ( NC1st ` x ) ) NCPair ( NC2nd ` x ) ) NCPair "
       "( NC2nd ` ( NC1st ` x ) ) ) )")
ERC = M(ERB)


def VR(a, k, j):
    """The value of the step function iteration with fuel ` k ` ."""
    return f"( {RRR} ` ( ( {a} NCPair {k} ) NCPair {j} ) )"


def GVR(a, k, j, v):
    return (f"if ( {v} = 0 , 0 , {FV('G', f'( {a} NCPair ( {j} NCPair {PRED(v)} ) )', k)} )")


g1s, g1n = prim("u", "G e. PrimRec", "y", G1B, {"G": "gp"})
klnfrecg1pr = T(
    "klnfrecg1pr",
    "Lemma for ~ klnffurec :  the step function of the fuel function of a "
    "primitive recursion is primitive recursive.",
    f"( G e. PrimRec -> {G1} e. PrimRec )",
    [("gp", "id", "", "( G e. PrimRec -> G e. PrimRec )")] + g1s,
    dv=["$d n y G $."],
)

prs, prn = prim("w", FG, "x", ERB, {RRR: "r"})
klnfrecpr = T(
    "klnfrecpr",
    "Lemma for ~ klnffurec :  the fuel function of a primitive recursion is "
    "primitive recursive.",
    f"( {FG} -> {ERC} e. PrimRec )",
    [
        ("f", "simpl", "", f"( {FG} -> F e. PrimRec )"),
        ("g", "simpr", "", f"( {FG} -> G e. PrimRec )"),
        ("g1", "klnfrecg1pr", "", f"( G e. PrimRec -> {G1} e. PrimRec )"),
        ("g2", "syl", "g g1"),
        ("r0", "primrecrec", "", f"( ( F e. PrimRec & {G1} e. PrimRec ) -> "
         f"{RRR} e. PrimRec )"),
        ("r", "syl2anc", "f g2 r0"),
    ] + prs,
    dv=["$d x y F $.", "$d x y G $."],
)

FGP = f"( ( F e. PrimRec & G e. PrimRec ) & ( A e. NN0 & K e. NN0 ) )"


def pmsteps(ctx, fpr, gpr):
    """Steps fpm, g1pm:  ` F ` and ` G1 ` are partial functions."""
    return [
        ("fpm0", "primrecf", "", "( F e. PrimRec -> F : NN0 --> NN0 )"),
        ("fpm1", "prlemfpm", "", f"( F : NN0 --> NN0 -> F e. {PMS} )"),
        ("fpm2", "syl", "fpm0 fpm1"),
        ("fpm", "syl", f"{fpr} fpm2"),
        ("g1a", "klnfrecg1pr", "", f"( G e. PrimRec -> {G1} e. PrimRec )"),
        ("g1b", "primrecf", "", f"( {G1} e. PrimRec -> {G1} : NN0 --> NN0 )"),
        ("g1c", "prlemfpm", "", f"( {G1} : NN0 --> NN0 -> {G1} e. {PMS} )"),
        ("g1d", "syl", "g1a g1b"),
        ("g1e", "syl", "g1d g1c"),
        ("g1pm", "syl", f"{gpr} g1e"),
    ]


klnfrecv0 = T(
    "klnfrecv0",
    "Lemma for ~ klnffurec :  the start value of the fuel computation of a "
    "primitive recursion.",
    f"( {FGP} -> {VR('A', 'K', '0')} = {FV('F', 'A', 'K')} )",
    picks(FGP, {"fpr": "ll", "gpr": "lr", "a1": "rl", "k1": "rr"})
    + pmsteps(FGP, "fpr", "gpr") + [
        ("p0", "ncpaircl", "", "( ( A e. NN0 & K e. NN0 ) -> ( A NCPair K ) "
         "e. NN0 )"),
        ("p", "syl2anc", "a1 k1 p0"),
        ("j", "jca", "fpm g1pm"),
        ("v0", "prrecfv0", "", f"( ( ( F e. {PMS} & {G1} e. {PMS} ) & "
         f"( A NCPair K ) e. NN0 ) -> {VR('A', 'K', '0')} = {FV('F', 'A', 'K')} )"),
        ("qed", "syl2anc", "j p v0"),
    ],
    dv=["$d y F $.", "$d y G $."],
)



def pairproj(tag, ctx, x, y, xcl, ycl):
    """Steps ` tag ` 1 and ` tag ` 2:  the projections of ` ( x NCPair y ) `
    are ` x ` and ` y ` ; ` tag ` p:  the pair is in ` NN0 ` ."""
    p = f"( {x} NCPair {y} )"
    return [
        (tag + "1a", "nc1stpair", "", f"( ( {x} e. NN0 & {y} e. NN0 ) -> "
         f"( NC1st ` {p} ) = {x} )"),
        (tag + "1", "syl2anc", f"{xcl} {ycl} {tag}1a"),
        (tag + "2a", "nc2ndpair", "", f"( ( {x} e. NN0 & {y} e. NN0 ) -> "
         f"( NC2nd ` {p} ) = {y} )"),
        (tag + "2", "syl2anc", f"{xcl} {ycl} {tag}2a"),
        (tag + "pa", "ncpaircl", "", f"( ( {x} e. NN0 & {y} e. NN0 ) -> "
         f"{p} e. NN0 )"),
        (tag + "p", "syl2anc", f"{xcl} {ycl} {tag}pa"),
    ]


AKJZ = "( ( A e. NN0 & K e. NN0 ) & ( J e. NN0 & z e. NN0 ) )"
AK = "( A NCPair K )"
JZ = "( J NCPair z )"
PZ = f"( {AK} NCPair {JZ} )"
evr, evrn, _ = evalmpt("v", AKJZ, "y", G1B, PZ, "ppp",
                       {(f"( NC1st ` ( NC1st ` {PZ} ) )", "A"): "s1",
                        (f"( NC2nd ` ( NC1st ` {PZ} ) )", "K"): "s2",
                        (f"( NC1st ` ( NC2nd ` {PZ} ) )", "J"): "s3",
                        (f"( NC2nd ` ( NC2nd ` {PZ} ) )", "z"): "s4"},
                       GVR("A", "K", "J", "z"))
klnfrecg1vlem = T(
    "klnfrecg1vlem",
    "Lemma for ~ klnfrecg1v .",
    f"( {AKJZ} -> ( {G1} ` {PZ} ) = {GVR('A', 'K', 'J', 'z')} )",
    picks(AKJZ, {"a1": "ll", "k1": "lr", "j1": "rl", "z1": "rr"})
    + pairproj("pa", AKJZ, "A", "K", "a1", "k1")
    + pairproj("pb", AKJZ, "J", "z", "j1", "z1")
    + pairproj("pp", AKJZ, AK, JZ, "pap", "pbp") + [
        ("s1a", "fveq2d", "pp1", f"( {AKJZ} -> ( NC1st ` ( NC1st ` {PZ} ) ) = "
         f"( NC1st ` {AK} ) )"),
        ("s1", "eqtrd", "s1a pa1"),
        ("s2a", "fveq2d", "pp1", f"( {AKJZ} -> ( NC2nd ` ( NC1st ` {PZ} ) ) = "
         f"( NC2nd ` {AK} ) )"),
        ("s2", "eqtrd", "s2a pa2"),
        ("s3a", "fveq2d", "pp2", f"( {AKJZ} -> ( NC1st ` ( NC2nd ` {PZ} ) ) = "
         f"( NC1st ` {JZ} ) )"),
        ("s3", "eqtrd", "s3a pb1"),
        ("s4a", "fveq2d", "pp2", f"( {AKJZ} -> ( NC2nd ` ( NC2nd ` {PZ} ) ) = "
         f"( NC2nd ` {JZ} ) )"),
        ("s4", "eqtrd", "s4a pb2"),
    ] + evr,
    dv=["$d y z A $.", "$d y z K $.", "$d y z J $.", "$d y z G $."],
)

AKJV = "( ( A e. NN0 & K e. NN0 ) & ( J e. NN0 & Z e. NN0 ) )"
PZZ = f"( {AK} NCPair ( J NCPair Z ) )"
g1vs, g1vn = cong("vt", "z = Z", f"( {AKJZ} -> ( {G1} ` {PZ} ) = "
                  f"{GVR('A', 'K', 'J', 'z')} )", f"( {AKJV} -> ( {G1} ` {PZZ} )"
                  f" = {GVR('A', 'K', 'J', 'Z')} )", {("z", "Z"): "vti"}, "wff")
klnfrecg1v = T(
    "klnfrecg1v",
    "Lemma for ~ klnffurec :  the value of the step function of the fuel "
    "function of a primitive recursion.",
    f"( {AKJV} -> ( {G1} ` {PZZ} ) = {GVR('A', 'K', 'J', 'Z')} )",
    [("vti", "id", "", "( z = Z -> z = Z )")] + g1vs + [
        ("l", "klnfrecg1vlem", "", f"( {AKJZ} -> ( {G1} ` {PZ} ) = "
         f"{GVR('A', 'K', 'J', 'z')} )"),
        ("a", "vtoclg", f"{g1vn} l", f"( Z e. NN0 -> ( {AKJV} -> ( {G1} ` "
         f"{PZZ} ) = {GVR('A', 'K', 'J', 'Z')} ) )"),
        ("b", "simprr", "", f"( {AKJV} -> Z e. NN0 )"),
        ("qed", "mpcom", "b a"),
    ],
    dv=["$d y z A $.", "$d y z K $.", "$d y z J $.", "$d y z G $.", "$d z Z $."],
)

FGK = "( ( F e. PrimRec & G e. PrimRec ) & ( A e. NN0 & K e. NN0 & J e. NN0 ) )"
klnfreccl = T(
    "klnfreccl",
    "Lemma for ~ klnffurec :  the values of the fuel computation of a "
    "primitive recursion are nonnegative integers.",
    f"( {FGK} -> {VR('A', 'K', 'J')} e. NN0 )",
    picks(FGK, {"fpr": "ll", "gpr": "lr", "a1": "r1", "k1": "r2", "j1": "r3"})
    + [
        ("g1", "klnfrecg1pr", "", f"( G e. PrimRec -> {G1} e. PrimRec )"),
        ("g2", "syl", "gpr g1"),
        ("r0", "primrecrec", "", f"( ( F e. PrimRec & {G1} e. PrimRec ) -> "
         f"{RRR} e. PrimRec )"),
        ("r", "syl2anc", "fpr g2 r0"),
        ("p0", "ncpaircl", "", f"( ( A e. NN0 & K e. NN0 ) -> {AK} e. NN0 )"),
        ("p1", "syl2anc", "a1 k1 p0"),
        ("p2", "ncpaircl", "", f"( ( {AK} e. NN0 & J e. NN0 ) -> ( {AK} NCPair "
         "J ) e. NN0 )"),
        ("p3", "syl2anc", "p1 j1 p2"),
        ("c", "primrecfvcl", "", f"( ( {RRR} e. PrimRec & ( {AK} NCPair J ) e. "
         f"NN0 ) -> {VR('A', 'K', 'J')} e. NN0 )"),
        ("qed", "syl2anc", "r p3 c"),
    ],
    dv=["$d y F $.", "$d y G $."],
)

VJ = VR("A", "K", "J")
klnfrecvsuc = T(
    "klnfrecvsuc",
    "Lemma for ~ klnffurec :  the step of the fuel computation of a "
    "primitive recursion:  zero stays zero, otherwise the fuel function of "
    "` G ` is applied to the pair of ` A ` and of ` J ` and the predecessor "
    "of the previous value.",
    f"( {FGK} -> {VR('A', 'K', '( J + 1 )')} = {GVR('A', 'K', 'J', VJ)} )",
    picks(FGK, {"fpr": "ll", "gpr": "lr", "a1": "r1", "k1": "r2", "j1": "r3"})
    + pmsteps(FGK, "fpr", "gpr") + [
        ("p0", "ncpaircl", "", f"( ( A e. NN0 & K e. NN0 ) -> {AK} e. NN0 )"),
        ("p1", "syl2anc", "a1 k1 p0"),
        ("j", "jca", "fpm g1pm"),
        ("jj", "jca", "p1 j1"),
        ("v0", "prrecfvsuc", "", f"( ( ( F e. {PMS} & {G1} e. {PMS} ) & ( {AK} "
         f"e. NN0 & J e. NN0 ) ) -> {VR('A', 'K', '( J + 1 )')} = ( {G1} ` ( {AK} "
         f"NCPair ( J NCPair {VJ} ) ) ) )"),
        ("v1", "syl2anc", "j jj v0"),
        ("c0", "klnfreccl", "", f"( {FGK} -> {VJ} e. NN0 )"),
        ("w0", "jca", "a1 k1"),
        ("w1", "jca", "j1 c0"),
        ("w2", "klnfrecg1v", "", f"( ( ( A e. NN0 & K e. NN0 ) & ( J e. NN0 & "
         f"{VJ} e. NN0 ) ) -> ( {G1} ` ( {AK} NCPair ( J NCPair {VJ} ) ) ) = "
         f"{GVR('A', 'K', 'J', VJ)} )"),
        ("w3", "syl2anc", "w0 w1 w2"),
        ("qed", "eqtrd", "v1 w3"),
    ],
    dv=["$d y F $.", "$d y G $.", "$d y A $.", "$d y J $.", "$d y K $."],
)

AKJ3 = "( A e. NN0 & K e. NN0 & J e. NN0 )"
XJ = "( ( A NCPair J ) NCPair K )"
evx, evxn, _ = evalmpt("v", AKJ3, "x", ERB, XJ, "ppp",
                       {(f"( NC1st ` ( NC1st ` {XJ} ) )", "A"): "s1",
                        (f"( NC2nd ` {XJ} )", "K"): "pp2",
                        (f"( NC2nd ` ( NC1st ` {XJ} ) )", "J"): "s2"},
                       VR("A", "K", "J"))
klnfrecval = T(
    "klnfrecval",
    "Lemma for ~ klnffurec :  the value of the fuel function of a "
    "primitive recursion at the pair of ` ( A NCPair J ) ` and the fuel "
    "` K ` .",
    f"( {AKJ3} -> ( {ERC} ` {XJ} ) = {VR('A', 'K', 'J')} )",
    picks(AKJ3, {"a1": "1", "k1": "2", "j1": "3"})
    + pairproj("pa", AKJ3, "A", "J", "a1", "j1")
    + pairproj("pp", AKJ3, "( A NCPair J )", "K", "pap", "k1") + [
        ("s1a", "fveq2d", "pp1", f"( {AKJ3} -> ( NC1st ` ( NC1st ` {XJ} ) ) = "
         "( NC1st ` ( A NCPair J ) ) )"),
        ("s1", "eqtrd", "s1a pa1"),
        ("s2a", "fveq2d", "pp1", f"( {AKJ3} -> ( NC2nd ` ( NC1st ` {XJ} ) ) = "
         "( NC2nd ` ( A NCPair J ) ) )"),
        ("s2", "eqtrd", "s2a pa2"),
    ] + evx,
    dv=["$d x y $.", "$d x A $.", "$d x K $.", "$d x J $.", "$d x F $.",
        "$d x G $."],
)


AKL = "( A e. NN0 & K e. NN0 & L e. NN0 )"
PHR = f"( {PH} & {AKL} )"


def PSR(z):
    return (f"( ( {VR('A', 'K', z)} =/= 0 & K <_ L ) -> {VR('A', 'L', z)} = "
            f"{VR('A', 'K', z)} )")


def indr(tag, v, f, var="z"):
    st, sn = cong(tag, f"{var} = {v}", f(var), f(v), {(var, v): tag + "i"},
                  "wff")
    return [(tag + "i", "id", "", f"( {var} = {v} -> {var} = {v} )")] + st, sn


ra1, ran1 = indr("ia", "0", PSR)
ra2, ran2 = indr("ib", "t", PSR)
ra3, ran3 = indr("ic", "( t + 1 )", PSR)
ra4, ran4 = indr("id", "J", PSR)
B0 = f"( {PHR} & ( {VR('A', 'K', '0')} =/= 0 & K <_ L ) )"
S1 = f"( ( ( {PHR} & t e. NN0 ) & {PSR('t')} ) & ( {VR('A', 'K', '( t + 1 )')} =/= 0 & K <_ L ) )"
VKT = VR("A", "K", "t")
VLT = VR("A", "L", "t")
PKT = PRED(VKT)
NT = f"( A NCPair ( t NCPair {PKT} ) )"
GLT = GVR("A", "L", "t", VKT)
s3s, s3n = cong("s3", S1, GVR("A", "L", "t", VLT), GLT, {(VLT, VKT): "ih"})
klnfrecmo1 = T(
    "klnfrecmo1",
    "Lemma for ~ klnffurec :  the fuel computation of a primitive "
    "recursion keeps a nonzero value when the fuel grows.",
    f"( ( {PH} & {AKL} & J e. NN0 ) -> {PSR('J')} )",
    ra1 + ra2 + ra3 + ra4 + picks(B0, {"fpr": "llll", "gpr": "llrl",
                                       "mof": "lllr", "a1": "lr1", "k1": "lr2",
                                       "l1": "lr3", "ne": "rl", "le": "rr"}) + [
        ("fg", "jca", "fpr gpr"),
        ("ak", "jca", "a1 k1"),
        ("al", "jca", "a1 l1"),
        ("v0", "klnfrecv0", "", f"( ( ( F e. PrimRec & G e. PrimRec ) & ( A e. NN0 "
         f"& K e. NN0 ) ) -> {VR('A', 'K', '0')} = {FV('F', 'A', 'K')} )"),
        ("v1", "syl2anc", "fg ak v0"),
        ("w0", "klnfrecv0", "", f"( ( ( F e. PrimRec & G e. PrimRec ) & ( A e. NN0 "
         f"& L e. NN0 ) ) -> {VR('A', 'L', '0')} = {FV('F', 'A', 'L')} )"),
        ("w1", "syl2anc", "fg al w0"),
        ("n1", "neeq1d", "v1", f"( {B0} -> ( {VR('A', 'K', '0')} =/= 0 <-> "
         f"{FV('F', 'A', 'K')} =/= 0 ) )"),
        ("n2", "mpbid", "ne n1"),
        ("m0", "klnfmo", "", f"( ( {MF} & ( A e. NN0 & K e. NN0 & L e. NN0 ) ) "
         f"-> {MOB('F', 'A', 'K', 'L')} )"),
        ("m1", "3jca", "a1 k1 l1"),
        ("m2", "syl2anc", "mof m1 m0"),
        ("m3", "jca", "n2 le"),
        ("m4", "mpd", "m3 m2"),
        ("m5", "eqtrd", "w1 m4"),
        ("m6", "eqtr4d", "m5 v1"),
        ("base", "ex", "m6"),
    ] + picks(S1, {"sfpr": "llllll", "sgpr": "llllrl", "smog": "llllrr",
                   "sa": "lllr1", "sk": "lllr2", "sl": "lllr3", "st": "llr",
                   "sih": "lr", "sne": "rl", "sle": "rr"}) + [
        ("sfg", "jca", "sfpr sgpr"),
        ("u1", "3jca", "sa sk st"),
        ("u2", "klnfrecvsuc", "", f"( ( ( F e. PrimRec & G e. PrimRec ) & ( A e. "
         f"NN0 & K e. NN0 & t e. NN0 ) ) -> {VR('A', 'K', '( t + 1 )')} = "
         f"{GVR('A', 'K', 't', VKT)} )"),
        ("u3", "syl2anc", "sfg u1 u2"),
        ("u4", "neeq1d", "u3", f"( {S1} -> ( {VR('A', 'K', '( t + 1 )')} =/= 0 "
         f"<-> {GVR('A', 'K', 't', VKT)} =/= 0 ) )"),
        ("u5", "mpbid", "sne u4"),
        ("u6", "klnfifne", "", f"( {GVR('A', 'K', 't', VKT)} =/= 0 -> ( {VKT} "
         f"=/= 0 & {GVR('A', 'K', 't', VKT)} = {FV('G', NT, 'K')} ) )"),
        ("u7", "syl", "u5 u6"),
        ("u8", "simpld", "u7"),
        ("u9", "simprd", "u7"),
        ("u10", "jca", "u8 sle"),
        ("ih", "mpd", "u10 sih"),
        ("w2", "3jca", "sa sl st"),
        ("w3", "klnfrecvsuc", "", f"( ( ( F e. PrimRec & G e. PrimRec ) & ( A e. "
         f"NN0 & L e. NN0 & t e. NN0 ) ) -> {VR('A', 'L', '( t + 1 )')} = "
         f"{GVR('A', 'L', 't', VLT)} )"),
        ("w4", "syl2anc", "sfg w2 w3"),
    ] + s3s + [
        ("w5", "ifnefalse", "", f"( {VKT} =/= 0 -> {GLT} = {FV('G', NT, 'L')} )"),
        ("w6", "syl", "u8 w5"),
        ("c0", "klnfreccl", "", f"( ( ( F e. PrimRec & G e. PrimRec ) & ( A e. "
         f"NN0 & K e. NN0 & t e. NN0 ) ) -> {VKT} e. NN0 )"),
        ("c1", "syl2anc", "sfg u1 c0"),
        ("c2", "prlempredcl", "", f"( {VKT} e. NN0 -> {PKT} e. NN0 )"),
        ("c3", "syl", "c1 c2"),
        ("c4", "ncpaircl", "", f"( ( t e. NN0 & {PKT} e. NN0 ) -> ( t NCPair "
         f"{PKT} ) e. NN0 )"),
        ("c5", "syl2anc", "st c3 c4"),
        ("c6", "ncpaircl", "", f"( ( A e. NN0 & ( t NCPair {PKT} ) e. NN0 ) -> "
         f"{NT} e. NN0 )"),
        ("c7", "syl2anc", "sa c5 c6"),
        ("g1", "eqnetrrd", "u3 sne"),
        ("g2", "eqnetrrd", "u9 g1"),
        ("g3", "klnfmo", "", f"( ( {MO('G')} & ( {NT} e. NN0 & K e. NN0 & L e. "
         f"NN0 ) ) -> {MOB('G', NT, 'K', 'L')} )"),
        ("g4", "3jca", "c7 sk sl"),
        ("g5", "syl2anc", "smog g4 g3"),
        ("g6", "jca", "g2 sle"),
        ("g7", "mpd", "g6 g5"),
        ("t1", "eqtrd", f"w4 {s3n}"),
        ("t2", "eqtrd", "t1 w6"),
        ("t3", "eqtrd", "t2 g7"),
        ("t4", "eqtr4d", "t3 u9"),
        ("t5", "eqtr4d", "t4 u3"),
        ("step", "ex", "t5"),
        ("ind", "nn0indd", f"{ran1} {ran2} {ran3} {ran4} base step",
         f"( ( {PHR} & J e. NN0 ) -> {PSR('J')} )"),
        ("qed", "3impa", "ind"),
    ],
    dv=["$d t y z A $.", "$d t y z K $.", "$d t y z L $.", "$d t y z J $.",
        "$d t y z F $.", "$d t y z G $.", "$d t z p q r $.", "$d t z d h o $."],
)


C3R = f"( {PH} & ( a e. NN0 & b e. NN0 & c e. NN0 ) & ( {FV(ERC, 'a', 'b')} =/= 0 & b <_ c ) )"
A1, A2 = "( NC1st ` a )", "( NC2nd ` a )"
A12 = f"( {A1} NCPair {A2} )"


def ercv(tag, ctx, k, kcl):
    """Steps ` tag ` : ` ( ctx -> FV(ERC, a, k) = VR(A1, k, A2) ) ` ."""
    return [
        (tag + "a", "ncpair1st2nd", "", f"( a e. NN0 -> {A12} = a )"),
        (tag + "b", "syl", f"ra1 {tag}a"),
        (tag + "c", "oveq1d", f"{tag}b", f"( {ctx} -> ( {A12} NCPair {k} ) = "
         f"( a NCPair {k} ) )"),
        (tag + "d", "fveq2d", f"{tag}c", f"( {ctx} -> ( {ERC} ` ( {A12} NCPair "
         f"{k} ) ) = {FV(ERC, 'a', k)} )"),
        (tag + "e", "klnfrecval", "", f"( ( {A1} e. NN0 & {k} e. NN0 & {A2} e. "
         f"NN0 ) -> ( {ERC} ` ( {A12} NCPair {k} ) ) = {VR(A1, k, A2)} )"),
        (tag + "f", "syl3anc", f"ra11 {kcl} ra12 {tag}e"),
        (tag, "eqtr3d", f"{tag}d {tag}f"),
    ]


klnfrecmo = T(
    "klnfrecmo",
    "Lemma for ~ klnffurec :  the fuel function of a primitive recursion is "
    "monotone.",
    f"( {PH} -> {MO(ERC)} )",
    picks(C3R, {"ph": "1", "ra1": "21", "rb1": "22", "rc1": "23", "ne": "3l",
                "le": "3r"}) + [
        ("ra11a", "nc1stcl", "", f"( a e. NN0 -> {A1} e. NN0 )"),
        ("ra11", "syl", "ra1 ra11a"),
        ("ra12a", "nc2ndcl", "", f"( a e. NN0 -> {A2} e. NN0 )"),
        ("ra12", "syl", "ra1 ra12a"),
    ] + ercv("vb", C3R, "b", "rb1") + ercv("vc", C3R, "c", "rc1") + [
        ("m0", "klnfrecmo1", "", f"( ( {PH} & ( {A1} e. NN0 & b e. NN0 & c e. "
         f"NN0 ) & {A2} e. NN0 ) -> ( ( {VR(A1, 'b', A2)} =/= 0 & b <_ c ) -> "
         f"{VR(A1, 'c', A2)} = {VR(A1, 'b', A2)} ) )"),
        ("m1", "3jca", "ra11 rb1 rc1"),
        ("m2", "syl3anc", "ph m1 ra12 m0"),
        ("m3", "neeq1d", "vb", f"( {C3R} -> ( {FV(ERC, 'a', 'b')} =/= 0 <-> "
         f"{VR(A1, 'b', A2)} =/= 0 ) )"),
        ("m4", "mpbid", "ne m3"),
        ("m5", "jca", "m4 le"),
        ("m6", "mpd", "m5 m2"),
        ("m7", "eqtrd", "vc m6"),
        ("m8", "eqtr4d", "m7 vb"),
        ("qed", "klnfmoi", "m8", f"( {PH} -> {MO(ERC)} )"),
    ],
    dv=["$d a b c x y F $.", "$d a b c x y G $.", "$d a b c p q r $."],
)

AJSC = "( ( A e. NN0 & J e. NN0 ) & ( S e. NN0 & C e. NN0 ) )"
NJS = "( A NCPair ( J NCPair S ) )"
CS1 = (f"( {PH} & {AJSC} & ( ( I e. NN0 & L e. NN0 ) & ( {VR('A', 'I', 'J')} = "
       f"( S + 1 ) & {FV('G', NJS, 'L')} = ( C + 1 ) ) ) )")
IL2 = "( I + L )"
VIL = VR("A", IL2, "J")
IFS = f"if ( ( S + 1 ) = 0 , 0 , {FV('G', NJS, IL2)} )"
c1s, c1n = cong("c1", CS1, GVR("A", IL2, "J", VIL), IFS,
                {(VIL, "( S + 1 )"): "vs", (PRED(VIL), "S"): "ps"})
pss, psn = cong("ps0", CS1, PRED(VIL), PRED("( S + 1 )"), {(VIL, "( S + 1 )"): "vs"})
klnfrecsuc1 = T(
    "klnfrecsuc1",
    "Lemma for ~ klnffurec :  fuels for the previous step of a primitive "
    "recursion and for the step function add up to a fuel for the next "
    "step.",
    f"( {CS1} -> {VR('A', IL2, '( J + 1 )')} = ( C + 1 ) )",
    picks(CS1, {"fpr": "1ll", "gpr": "1rl", "mog": "1rr", "a1": "2ll",
                "j1": "2lr", "s1": "2rl", "cc1": "2rr", "i1": "3ll",
                "l1": "3lr", "e1": "3rl", "e2": "3rr"}) + [
        ("fg", "jca", "fpr gpr"),
        ("ph", "simp1", "", f"( {CS1} -> {PH} )"),
        ("il0", "nn0addcl", "", f"( ( I e. NN0 & L e. NN0 ) -> {IL2} e. NN0 )"),
        ("il", "syl2anc", "i1 l1 il0"),
        ("ri", "nn0red", "i1"),
        ("iil0", "nn0addge1", "", f"( ( I e. RR & L e. NN0 ) -> I <_ {IL2} )"),
        ("iil", "syl2anc", "ri l1 iil0"),
    ] + ne0("sn", CS1, "s1", "S") + ne0("cn", CS1, "cc1", "C") + [
        ("vn", "eqnetrd", "e1 sn"),
        ("m0", "klnfrecmo1", "", f"( ( {PH} & ( A e. NN0 & I e. NN0 & {IL2} e. "
         f"NN0 ) & J e. NN0 ) -> ( ( {VR('A', 'I', 'J')} =/= 0 & I <_ {IL2} ) -> "
         f"{VIL} = {VR('A', 'I', 'J')} ) )"),
        ("m1", "3jca", "a1 i1 il"),
        ("m2", "syl3anc", "ph m1 j1 m0"),
        ("m3", "jca", "vn iil"),
        ("m4", "mpd", "m3 m2"),
        ("vs", "eqtrd", "m4 e1"),
        ("u1", "3jca", "a1 il j1"),
        ("u2", "klnfrecvsuc", "", f"( ( ( F e. PrimRec & G e. PrimRec ) & ( A e. "
         f"NN0 & {IL2} e. NN0 & J e. NN0 ) ) -> {VR('A', IL2, '( J + 1 )')} = "
         f"{GVR('A', IL2, 'J', VIL)} )"),
        ("u3", "syl2anc", "fg u1 u2"),
    ] + pss + [
        ("ps1", "klnfpredsuc", "", f"( S e. NN0 -> {PRED('( S + 1 )')} = S )"),
        ("ps2", "syl", "s1 ps1"),
        ("ps", "eqtrd", f"{psn} ps2"),
    ] + c1s + [
        ("c2", "ifnefalse", "", f"( ( S + 1 ) =/= 0 -> {IFS} = "
         f"{FV('G', NJS, IL2)} )"),
        ("c3", "syl", "sn c2"),
        ("n1", "ncpaircl", "", "( ( J e. NN0 & S e. NN0 ) -> ( J NCPair S ) "
         "e. NN0 )"),
        ("n2", "syl2anc", "j1 s1 n1"),
        ("n3", "ncpaircl", "", f"( ( A e. NN0 & ( J NCPair S ) e. NN0 ) -> {NJS} "
         "e. NN0 )"),
        ("n4", "syl2anc", "a1 n2 n3"),
        ("gn", "eqnetrd", "e2 cn"),
        ("g1", "3jca", "n4 l1 i1"),
        ("g2", "jca", "mog g1"),
        ("g3", "jca", "g2 gn"),
        ("g4", "klnfmoadd2", "", f"( ( ( {MO('G')} & ( {NJS} e. NN0 & L e. NN0 & "
         f"I e. NN0 ) ) & {FV('G', NJS, 'L')} =/= 0 ) -> {FV('G', NJS, IL2)} = "
         f"{FV('G', NJS, 'L')} )"),
        ("g5", "syl", "g3 g4"),
        ("t1", "eqtrd", f"u3 {c1n}"),
        ("t2", "eqtrd", "t1 c3"),
        ("t3", "eqtrd", "t2 g5"),
        ("qed", "eqtrd", "t3 e2"),
    ],
    dv=["$d y A $.", "$d y J $.", "$d y I $.", "$d y L $.", "$d y F $.",
        "$d y G $.", "$d y S $.", "$d y C $."],
)

AIJ = "( A e. NN0 & I e. NN0 & J e. NN0 )"
CS2 = f"( {PH} & {AIJ} & ( C e. NN0 & {VR('A', 'I', '( J + 1 )')} = ( C + 1 ) ) )"
VIJ = VR("A", "I", "J")
SP = PRED(VIJ)
NSP = f"( A NCPair ( J NCPair {SP} ) )"
klnfrecsuc2 = T(
    "klnfrecsuc2",
    "Lemma for ~ klnffurec :  a fuel for the next step of a primitive "
    "recursion is a fuel for the previous step and for the step function.",
    f"( {CS2} -> ( {SP} e. NN0 & {VIJ} = ( {SP} + 1 ) & {NSP} {GF('G')} C ) )",
    picks(CS2, {"fpr": "1ll", "gpr": "1rl", "a1": "21", "i1": "22", "j1": "23",
                "cc1": "3l", "e": "3r"}) + [
        ("fg", "jca", "fpr gpr"),
        ("u1", "3jca", "a1 i1 j1"),
        ("u2", "klnfrecvsuc", "", f"( ( ( F e. PrimRec & G e. PrimRec ) & {AIJ} ) "
         f"-> {VR('A', 'I', '( J + 1 )')} = {GVR('A', 'I', 'J', VIJ)} )"),
        ("u3", "syl2anc", "fg u1 u2"),
        ("u4", "eqtr3d", "u3 e"),
    ] + ne0("cn", CS2, "cc1", "C") + [
        ("u5", "eqnetrd", "u4 cn"),
        ("u6", "klnfifne", "", f"( {GVR('A', 'I', 'J', VIJ)} =/= 0 -> ( {VIJ} "
         f"=/= 0 & {GVR('A', 'I', 'J', VIJ)} = {FV('G', NSP, 'I')} ) )"),
        ("u7", "syl", "u5 u6"),
        ("vn", "simpld", "u7"),
        ("u8", "simprd", "u7"),
        ("c0", "klnfreccl", "", f"( ( ( F e. PrimRec & G e. PrimRec ) & {AIJ} ) "
         f"-> {VIJ} e. NN0 )"),
        ("c1", "syl2anc", "fg u1 c0"),
        ("p0", "klnfpred", "", f"( ( {VIJ} e. NN0 & {VIJ} =/= 0 ) -> ( {SP} e. "
         f"NN0 & {VIJ} = ( {SP} + 1 ) ) )"),
        ("p1", "syl2anc", "c1 vn p0"),
        ("sp", "simpld", "p1"),
        ("se", "simprd", "p1"),
        ("w1", "eqtr3d", "u8 u4"),
        ("n1", "ncpaircl", "", f"( ( J e. NN0 & {SP} e. NN0 ) -> ( J NCPair {SP} ) "
         "e. NN0 )"),
        ("n2", "syl2anc", "j1 sp n1"),
        ("n3", "ncpaircl", "", f"( ( A e. NN0 & ( J NCPair {SP} ) e. NN0 ) -> "
         f"{NSP} e. NN0 )"),
        ("n4", "syl2anc", "a1 n2 n3"),
        ("w2", "jca", "n4 cc1"),
        ("w3", "3jca", "w2 i1 w1"),
        ("w4", "klnffubri", "", f"( ( ( {NSP} e. NN0 & C e. NN0 ) & I e. NN0 & "
         f"{FV('G', NSP, 'I')} = ( C + 1 ) ) -> {NSP} {GF('G')} C )"),
        ("w5", "syl", "w3 w4"),
        ("qed", "3jca", "sp se w5"),
    ],
    dv=["$d y A $.", "$d y J $.", "$d y I $.", "$d y F $.", "$d y G $."],
)


FP, GP = GF("F"), GF("G")
RR2 = f"( {FP} prRec {GP} )"


def RHSR(z, b):
    return f"( {b} e. NN0 & E. k e. NN0 {VR('A', 'k', z)} = ( {b} + 1 ) )"


def THR(z, b="b"):
    return f"( ( A NCPair {z} ) {RR2} {b} <-> {RHSR(z, b)} )"


def THA(z):
    return f"A. b {THR(z)}"


PAR = f"( {PH} & A e. NN0 )"
STR = f"( ( {PAR} & t e. NN0 ) & {THA('t')} )"
T1 = "( t + 1 )"
AT = "( A NCPair t )"
AT1 = f"( A NCPair {T1} )"
NR = f"( A NCPair ( t NCPair ( {RR2} ` {AT} ) ) )"
NS = "( A NCPair ( t NCPair s ) )"
SCR = f"( {STR} & {AT1} {RR2} c )"
SDR = f"( {SCR} & {AT} {RR2} s )"
EQR = f"( {VR('A', 'i', 't')} = ( s + 1 ) & {FV('G', NS, 'l')} = ( c + 1 ) )"
SER = f"( ( {SDR} & ( i e. NN0 & l e. NN0 ) ) & {EQR} )"
SFR = f"( {STR} & {RHSR(T1, 'c')} )"
SGR = f"( ( {SFR} & i e. NN0 ) & {VR('A', 'i', T1)} = ( c + 1 ) )"
SPR = PRED(VR("A", "i", "t"))
NSP2 = f"( A NCPair ( t NCPair {SPR} ) )"
PKR = f"( {PAR} & k e. NN0 )"

ib1, ibn1 = indr("ia", "0", THA)
ib2, ibn2 = indr("ib", "t", THA)
ib3, ibn3 = indr("ic", T1, THA)
ib4, ibn4 = indr("id", "J", THA)
ihs, ihn = cong("ihc", "b = s", THR("t"), THR("t", "s"), {("b", "s"): "ihi"},
                "wff")
d3s, d3n = cong("d3c", SDR, NR, NS, {(f"( {RR2} ` {AT} )", "s"): "d1"})
rks, rkn = cong("rkc", "k = ( i + l )", f"{VR('A', 'k', T1)} = ( c + 1 )",
                f"{VR('A', '( i + l )', T1)} = ( c + 1 )",
                {("k", "( i + l )"): "rki"}, "wff")
ri1s, ri1n = cong("ri1c", "k = i", f"{VR('A', 'k', 't')} = ( s + 1 )",
                  f"{VR('A', 'i', 't')} = ( s + 1 )", {("k", "i"): "ri1i"}, "wff")
ri2s, ri2n = cong("ri2c", "k = i", f"{VR('A', 'k', T1)} = ( c + 1 )",
                  f"{VR('A', 'i', T1)} = ( c + 1 )", {("k", "i"): "ri2i"}, "wff")
g2s, g2n = cong("g2c", f"b = {SPR}", THR("t"), THR("t", SPR), {("b", SPR): "g2i"},
                "wff")
g3s, g3n = cong("g3c", "k = i", f"{VR('A', 'k', 't')} = ( {SPR} + 1 )",
                f"{VR('A', 'i', 't')} = ( {SPR} + 1 )", {("k", "i"): "g3i"}, "wff")
g5s, g5n = cong("g5c", SGR, NR, NSP2, {(f"( {RR2} ` {AT} )", SPR): "g4b"})
cvs, cvn = cong("cvc", "c = b", THR(T1, "c"), THR(T1, "b"), {("c", "b"): "cvi"},
                "wff")
klnfrecbr = T(
    "klnfrecbr",
    "Lemma for ~ klnffurec :  the primitive recursion ~ df-prrec of the "
    "partial functions described by monotone primitive recursive fuel "
    "functions relates ` ( A NCPair J ) ` to ` b ` exactly when some fuel "
    "makes the fuel computation give ` ( b + 1 ) ` .",
    f"( ( {PH} & A e. NN0 & J e. NN0 ) -> {THA('J')} )",
    ib1 + ib2 + ib3 + ib4 + picks(PAR, {"bfpr": "lll", "bmof": "llr",
                                        "bgpr": "lrl", "bmog": "lrr",
                                        "ba": "r"}) + [
        ("bfpm0", "klnffupm", "", f"( {MF} -> {FP} e. {PMS} )"),
        ("bfpm", "syl", "bmof bfpm0"),
        ("bgpm0", "klnffupm", "", f"( {MO('G')} -> {GP} e. {PMS} )"),
        ("bgpm", "syl", "bmog bgpm0"),
        ("bfg", "jca", "bfpm bgpm"),
        ("rf", "prrecfun", "", f"Fun {RR2}"),
        ("b0", "funbrfv2b", "", f"( Fun {RR2} -> ( ( A NCPair 0 ) {RR2} b <-> "
         f"( ( A NCPair 0 ) e. dom {RR2} & ( {RR2} ` ( A NCPair 0 ) ) = b ) ) )"),
        ("b0a", "ax-mp", "rf b0"),
        ("b1", "prrecdm0", "", f"( ( ( {FP} e. {PMS} & {GP} e. {PMS} ) & A e. "
         f"NN0 ) -> ( ( A NCPair 0 ) e. dom {RR2} <-> A e. dom {FP} ) )"),
        ("b1a", "syl2anc", "bfg ba b1"),
        ("b2", "prrecfv0", "", f"( ( ( {FP} e. {PMS} & {GP} e. {PMS} ) & A e. "
         f"NN0 ) -> ( {RR2} ` ( A NCPair 0 ) ) = ( {FP} ` A ) )"),
        ("b2a", "syl2anc", "bfg ba b2"),
        ("b2b", "eqeq1d", "b2a", f"( {PAR} -> ( ( {RR2} ` ( A NCPair 0 ) ) = b "
         f"<-> ( {FP} ` A ) = b ) )"),
        ("b3", "anbi12d", "b1a b2b"),
        ("b4", "klnffun", "", f"( {MF} -> Fun {FP} )"),
        ("b4a", "syl", "bmof b4"),
        ("b4b", "funbrfv2b", "", f"( Fun {FP} -> ( A {FP} b <-> ( A e. dom {FP} "
         f"& ( {FP} ` A ) = b ) ) )"),
        ("b4c", "syl", "b4a b4b"),
        ("b5", "klnffubr", "", f"( A {FP} b <-> {BR('F', 'A', 'b')} )"),
        ("b6", "biantrurd", "ba", f"( {PAR} -> ( b e. NN0 <-> ( A e. NN0 & "
         "b e. NN0 ) ) )"),
        ("b6a", "bicomd", "b6"),
        ("b6b", "anbi1d", "b6a", f"( {PAR} -> ( {BR('F', 'A', 'b')} <-> ( b e. "
         f"NN0 & E. o e. NN0 {FV('F', 'A', 'o')} = ( b + 1 ) ) ) )"),
    ] + ren("b7", "F", "A", "b", "o", "k") + picks(PKR, {"kfpr": "llll",
                                                         "kgpr": "llrl",
                                                         "ka": "lr", "kk": "r"})
    + [
        ("k1", "jca", "kfpr kgpr"),
        ("k2", "jca", "ka kk"),
        ("k3", "klnfrecv0", "", f"( ( ( F e. PrimRec & G e. PrimRec ) & ( A e. "
         f"NN0 & k e. NN0 ) ) -> {VR('A', 'k', '0')} = {FV('F', 'A', 'k')} )"),
        ("k4", "syl2anc", "k1 k2 k3"),
        ("k5", "eqeq1d", "k4", f"( {PKR} -> ( {VR('A', 'k', '0')} = ( b + 1 ) "
         f"<-> {FV('F', 'A', 'k')} = ( b + 1 ) ) )"),
        ("k6", "bicomd", "k5"),
        ("b9", "rexbidva", "k6"),
        ("b10", "bitrid", "b7 b9"),
        ("b11", "anbi2d", "b10", f"( {PAR} -> ( ( b e. NN0 & E. o e. NN0 "
         f"{FV('F', 'A', 'o')} = ( b + 1 ) ) <-> {RHSR('0', 'b')} ) )"),
        ("t1", "a1i", "b0a", f"( {PAR} -> ( ( A NCPair 0 ) {RR2} b <-> ( ( A "
         f"NCPair 0 ) e. dom {RR2} & ( {RR2} ` ( A NCPair 0 ) ) = b ) ) )"),
        ("t2", "bitrd", "t1 b3"),
        ("t3", "bitr4d", "t2 b4c"),
        ("t4", "bitrdi", "t3 b5"),
        ("t5", "bitrd", "t4 b6b"),
        ("t6", "bitrd", "t5 b11"),
        ("base", "alrimiv", "t6", f"( {PAR} -> {THA('0')} )"),
    ] + picks(STR, {"sfpr": "lllll", "smof": "llllr", "sgpr": "lllrl",
                    "smog": "lllrr", "sa": "llr", "st": "lr", "sih": "r"}) + [
        ("sfg", "jca", "sfpr sgpr"),
        ("sfpm", "syl", "smof bfpm0"),
        ("sgpm", "syl", "smog bgpm0"),
        ("sfgp", "jca", "sfpm sgpm"),
        ("sat", "jca", "sa st"),
        ("satc0", "ncpaircl", "", f"( ( A e. NN0 & t e. NN0 ) -> {AT} e. NN0 )"),
        ("satc", "syl2anc", "sa st satc0"),
        ("ds0", "prrecdmsuc", "", f"( ( ( {FP} e. {PMS} & {GP} e. {PMS} ) & ( "
         f"A e. NN0 & t e. NN0 ) ) -> ( {AT1} e. dom {RR2} <-> ( {AT} e. dom "
         f"{RR2} & {NR} e. dom {GP} ) ) )"),
        ("ds", "syl2anc", "sfgp sat ds0"),
        ("fs0", "prrecfvsuc", "", f"( ( ( {FP} e. {PMS} & {GP} e. {PMS} ) & ( "
         f"A e. NN0 & t e. NN0 ) ) -> ( {RR2} ` {AT1} ) = ( {GP} ` {NR} ) )"),
        ("fs", "syl2anc", "sfgp sat fs0"),
        ("gf0", "klnffun", "", f"( {MO('G')} -> Fun {GP} )"),
        ("gf", "syl", "smog gf0"),
        ("rfa", "funbrfv2b", "", f"( Fun {RR2} -> ( {AT1} {RR2} c <-> ( {AT1} "
         f"e. dom {RR2} & ( {RR2} ` {AT1} ) = c ) ) )"),
        ("rfb", "ax-mp", "rf rfa"),
        ("rfc", "funbrfv2b", "", f"( Fun {RR2} -> ( {AT} {RR2} s <-> ( {AT} "
         f"e. dom {RR2} & ( {RR2} ` {AT} ) = s ) ) )"),
        ("rfd", "ax-mp", "rf rfc"),
        # forward
        ("c0", "simpl", "", f"( {SCR} -> {STR} )"),
        ("sc0", "simpr", "", f"( {SCR} -> {AT1} {RR2} c )"),
        ("sc1", "sylib", "sc0 rfb"),
        ("sc1a", "simpld", "sc1"),
        ("sc1b", "simprd", "sc1"),
        ("sc2a0", "syl", "c0 ds"),
        ("sc2", "mpbid", "sc1a sc2a0"),
        ("sc2a", "simpld", "sc2"),
        ("sc2b", "simprd", "sc2"),
        ("sc3", "eldmg", "", f"( {AT} e. NN0 -> ( {AT} e. dom {RR2} <-> E. s "
         f"{AT} {RR2} s ) )"),
        ("sc3a", "syl", "satc sc3"),
        ("sc3b", "syl", "c0 sc3a"),
        ("sc3c", "mpbid", "sc2a sc3b"),
        ("e0", "simpl", "", f"( {SDR} -> {SCR} )"),
        ("e00", "syl", "e0 c0"),
        ("d0", "simpr", "", f"( {SDR} -> {AT} {RR2} s )"),
        ("d1a", "funbrfv", "", f"( Fun {RR2} -> ( {AT} {RR2} s -> ( {RR2} ` "
         f"{AT} ) = s ) )"),
        ("d1b", "ax-mp", "rf d1a"),
        ("d1", "syl", "d0 d1b"),
        ("ihi", "id", "", "( b = s -> b = s )"),
    ] + ihs + [
        ("d2", "spvv", ihn, f"( {THA('t')} -> {THR('t', 's')} )"),
        ("d2a", "syl", "e00 sih"),
        ("d2b", "syl", "d2a d2"),
        ("d2c", "mpbid", "d0 d2b"),
        ("ds1", "simpld", "d2c"),
        ("dsk", "simprd", "d2c"),
    ] + d3s + [
        ("d4a", "syl", "e00 fs"),
        ("d4b", "fveq2d", d3n, f"( {SDR} -> ( {GP} ` {NR} ) = ( {GP} ` {NS} ) )"),
        ("d4c", "eqtrd", "d4a d4b"),
        ("d4d", "syl", "e0 sc1b"),
        ("d4e", "eqtr3d", "d4c d4d"),
        ("d5a", "eleq1d", d3n, f"( {SDR} -> ( {NR} e. dom {GP} <-> {NS} e. dom "
         f"{GP} ) )"),
        ("d5b", "syl", "e0 sc2b"),
        ("d5", "mpbid", "d5b d5a"),
        ("d6a", "funbrfv2b", "", f"( Fun {GP} -> ( {NS} {GP} c <-> ( {NS} e. dom "
         f"{GP} & ( {GP} ` {NS} ) = c ) ) )"),
        ("d6b", "syl", "e00 gf"),
        ("d6c", "syl", "d6b d6a"),
        ("d6d", "jca", "d5 d4e"),
        ("d6", "mpbird", "d6d d6c"),
        ("d7a", "klnffubr", "", f"( {NS} {GP} c <-> {BR('G', NS, 'c')} )"),
        ("d7", "sylib", "d6 d7a"),
        ("d7b", "simpld", "d7"),
        ("dcc", "simprd", "d7b"),
        ("d7c", "simprd", "d7"),
        ("ri1i", "id", "", "( k = i -> k = i )"),
    ] + ri1s + [
        ("d8a", "cbvrexvw", ri1n, f"( E. k e. NN0 {VR('A', 'k', 't')} = ( s + 1 ) "
         f"<-> E. i e. NN0 {VR('A', 'i', 't')} = ( s + 1 ) )"),
        ("d8b", "sylib", "dsk d8a"),
    ] + ren("d8c", "G", NS, "c", "o", "l") + [
        ("d8d", "sylib", "d7c d8c"),
        ("d9", "jca", "d8b d8d"),
        ("d9a", "reeanv", "", f"( E. i e. NN0 E. l e. NN0 {EQR} <-> ( E. i e. "
         f"NN0 {VR('A', 'i', 't')} = ( s + 1 ) & E. l e. NN0 {FV('G', NS, 'l')} "
         f"= ( c + 1 ) ) )"),
        ("d9b", "sylibr", "d9 d9a"),
        ("x0", "simpll", "", f"( {SER} -> {SDR} )"),
        ("x00", "syl", "x0 e00"),
        ("x1", "simpl", "", f"( {PAR} -> {PH} )"),
        ("x1a", "simpl", "", f"( ( {PAR} & t e. NN0 ) -> {PAR} )"),
        ("x1b", "simpl", "", f"( {STR} -> ( {PAR} & t e. NN0 ) )"),
        ("x1c", "syl", "x1b x1a"),
        ("x1d", "syl", "x1c x1"),
        ("x1e", "syl", "x00 x1d"),
        ("x2a", "syl", "x00 sa"),
        ("x2b", "syl", "x00 st"),
        ("x2", "jca", "x2a x2b"),
        ("x3a", "syl", "x0 ds1"),
        ("x3b", "syl", "x0 dcc"),
        ("x3", "jca", "x3a x3b"),
        ("x4", "jca", "x2 x3"),
        ("x5", "simplr", "", f"( {SER} -> ( i e. NN0 & l e. NN0 ) )"),
        ("x6", "simpr", "", f"( {SER} -> {EQR} )"),
        ("x7", "jca", "x5 x6"),
        ("x8", "klnfrecsuc1", "", f"( ( {PH} & ( ( A e. NN0 & t e. NN0 ) & ( s e. "
         f"NN0 & c e. NN0 ) ) & ( ( i e. NN0 & l e. NN0 ) & {EQR} ) ) -> "
         f"{VR('A', '( i + l )', T1)} = ( c + 1 ) )"),
        ("x9", "syl3anc", "x1e x4 x7 x8"),
        ("x10", "simpld", "x5"),
        ("x11", "simprd", "x5"),
        ("x12", "nn0addcl", "", "( ( i e. NN0 & l e. NN0 ) -> ( i + l ) e. NN0 )"),
        ("x13", "syl2anc", "x10 x11 x12"),
        ("rki", "id", "", "( k = ( i + l ) -> k = ( i + l ) )"),
    ] + rks + [
        ("x14", "rspcev", rkn, f"( ( ( i + l ) e. NN0 & {VR('A', '( i + l )', T1)} "
         f"= ( c + 1 ) ) -> E. k e. NN0 {VR('A', 'k', T1)} = ( c + 1 ) )"),
        ("x15", "syl2anc", "x13 x9 x14"),
        ("x16", "ex", "x15"),
        ("x17", "rexlimdvva", "x16"),
        ("x18", "mpd", "d9b x17"),
        ("x19", "jca", "dcc x18"),
        ("x20", "ex", "x19"),
        ("x21", "exlimdv", "x20", f"( {SCR} -> ( E. s {AT} {RR2} s -> "
         f"{RHSR(T1, 'c')} ) )"),
        ("x22", "mpd", "sc3c x21"),
        ("fw", "ex", "x22"),
        # backward
        ("y0", "simpl", "", f"( {SFR} -> {STR} )"),
        ("y1", "simprr", "", f"( {SFR} -> E. k e. NN0 {VR('A', 'k', T1)} = "
         "( c + 1 ) )"),
        ("ri2i", "id", "", "( k = i -> k = i )"),
    ] + ri2s + [
        ("y2", "cbvrexvw", ri2n, f"( E. k e. NN0 {VR('A', 'k', T1)} = ( c + 1 ) "
         f"<-> E. i e. NN0 {VR('A', 'i', T1)} = ( c + 1 ) )"),
        ("y3", "sylib", "y1 y2"),
        ("z0", "simpll", "", f"( {SGR} -> {SFR} )"),
        ("z00", "syl", "z0 y0"),
        ("z1", "syl", "z00 x1c"),
        ("z1a", "syl", "z1 x1"),
        ("z2", "syl", "z00 sa"),
        ("z3", "simplr", "", f"( {SGR} -> i e. NN0 )"),
        ("z4", "syl", "z00 st"),
        ("z5", "3jca", "z2 z3 z4"),
        ("z6a", "simprl", "", f"( {SFR} -> c e. NN0 )"),
        ("z6", "syl", "z0 z6a"),
        ("z7", "simpr", "", f"( {SGR} -> {VR('A', 'i', T1)} = ( c + 1 ) )"),
        ("z8", "jca", "z6 z7"),
        ("g1", "klnfrecsuc2", "", f"( ( {PH} & ( A e. NN0 & i e. NN0 & t e. NN0 ) "
         f"& ( c e. NN0 & {VR('A', 'i', T1)} = ( c + 1 ) ) ) -> ( {SPR} e. NN0 & "
         f"{VR('A', 'i', 't')} = ( {SPR} + 1 ) & {NSP2} {GP} c ) )"),
        ("g1x", "syl3anc", "z1a z5 z8 g1"),
        ("g1a", "simp1d", "g1x"),
        ("g1b", "simp2d", "g1x"),
        ("g1c", "simp3d", "g1x"),
    ] + setex("g2e", SPR) + [
        ("g2i", "id", "", f"( b = {SPR} -> b = {SPR} )"),
    ] + g2s + [
        ("g2", "spcv", f"g2e {g2n}", f"( {THA('t')} -> {THR('t', SPR)} )"),
        ("g2a", "syl", "z00 sih"),
        ("g2b", "syl", "g2a g2"),
        ("g3i", "id", "", "( k = i -> k = i )"),
    ] + g3s + [
        ("g3a", "rspcev", g3n, f"( ( i e. NN0 & {VR('A', 'i', 't')} = ( {SPR} + "
         f"1 ) ) -> E. k e. NN0 {VR('A', 'k', 't')} = ( {SPR} + 1 ) )"),
        ("g3b", "syl2anc", "z3 g1b g3a"),
        ("g3c", "jca", "g1a g3b"),
        ("g3", "mpbird", "g3c g2b"),
        ("g4a0", "funbrfv2b", "", f"( Fun {RR2} -> ( {AT} {RR2} {SPR} <-> ( {AT} "
         f"e. dom {RR2} & ( {RR2} ` {AT} ) = {SPR} ) ) )"),
        ("g4a1", "ax-mp", "rf g4a0"),
        ("g4", "sylib", "g3 g4a1"),
        ("g4a", "simpld", "g4"),
        ("g4b", "simprd", "g4"),
    ] + g5s + [
        ("g6a", "funbrfv2b", "", f"( Fun {GP} -> ( {NSP2} {GP} c <-> ( {NSP2} "
         f"e. dom {GP} & ( {GP} ` {NSP2} ) = c ) ) )"),
        ("g6b", "syl", "z00 gf"),
        ("g6c", "syl", "g6b g6a"),
        ("g6", "mpbid", "g1c g6c"),
        ("g6d", "simpld", "g6"),
        ("g6e", "simprd", "g6"),
        ("g7a", "eleq1d", g5n, f"( {SGR} -> ( {NR} e. dom {GP} <-> {NSP2} e. dom "
         f"{GP} ) )"),
        ("g7", "mpbird", "g6d g7a"),
        ("g8a", "syl", "z00 ds"),
        ("g8b", "jca", "g4a g7"),
        ("g8", "mpbird", "g8b g8a"),
        ("g9a", "syl", "z00 fs"),
        ("g9b", "fveq2d", g5n, f"( {SGR} -> ( {GP} ` {NR} ) = ( {GP} ` {NSP2} ) )"),
        ("g9c", "eqtrd", "g9a g9b"),
        ("g9", "eqtrd", "g9c g6e"),
        ("g10a", "jca", "g8 g9"),
        ("g10", "sylibr", "g10a rfb"),
        ("g11", "ex", "g10"),
        ("g12", "rexlimdva", "g11"),
        ("g13", "mpd", "y3 g12"),
        ("bw", "ex", "g13"),
        ("eqv", "impbid", "fw bw"),
        ("al", "alrimiv", "eqv", f"( {STR} -> A. c {THR(T1, 'c')} )"),
        ("cvi", "id", "", "( c = b -> c = b )"),
    ] + cvs + [
        ("cv", "cbvalvw", cvn, f"( A. c {THR(T1, 'c')} <-> {THA(T1)} )"),
        ("step", "sylib", "al cv"),
        ("ind", "nn0indd", f"{ibn1} {ibn2} {ibn3} {ibn4} base step",
         f"( ( {PAR} & J e. NN0 ) -> {THA('J')} )"),
        ("qed", "3impa", "ind"),
    ],
    dv=["$d b c i k l s t z A $.", "$d b c i k l s t z J $.",
        "$d b c i k l s t z F $.", "$d b c i k l s t z G $.",
        "$d b c i k l s t z p q r $.", "$d b c i k l s t z d h o $.",
        "$d b c i k l s t z y $.", "$d y A $.", "$d y J $.", "$d y F $.",
        "$d y G $."],
)


QR = f"( {PH} & a e. NN0 )"
QKR = f"( {QR} & k e. NN0 )"
A12R = f"( {A1} NCPair {A2} )"
klnfreceq = T(
    "klnfreceq",
    "Lemma for ~ klnffurec :  the primitive recursion ~ df-prrec of the "
    "partial functions described by two monotone primitive recursive fuel "
    "functions is described by the fuel function that runs the recursion "
    "on the fuel values.",
    f"( {PH} -> {RR2} = {GF(ERC)} )",
    [
        ("r0", "prrecss", "", f"{RR2} C_ ( NN0 X. NN0 )"),
        ("r1", "relxp", "", "Rel ( NN0 X. NN0 )"),
        ("r2", "relss", "", f"( {RR2} C_ ( NN0 X. NN0 ) -> ( Rel ( NN0 X. NN0 ) "
         f"-> Rel {RR2} ) )"),
        ("r3", "mp2", "r0 r1 r2"),
        ("r4", "a1i", "r3", f"( {PH} -> Rel {RR2} )"),
        ("r5", "relopab", "", f"Rel {GF(ERC)}"),
        ("r6", "a1i", "r5", f"( {PH} -> Rel {GF(ERC)} )"),
        ("u0", "ssbri", "r0", f"( a {RR2} b -> a ( NN0 X. NN0 ) b )"),
        ("u1", "brxp", "", "( a ( NN0 X. NN0 ) b <-> ( a e. NN0 & b e. NN0 ) )"),
        ("u1a", "sylib", "u0 u1"),
        ("u1b", "simpld", "u1a"),
        ("u2", "pm4.71ri", "u1b"),
        ("u3", "klnffubr", "", f"( a {GF(ERC)} b <-> {BR(ERC, 'a', 'b')} )"),
        ("u4", "anass", "", f"( {BR(ERC, 'a', 'b')} <-> ( a e. NN0 & ( b e. NN0 "
         f"& E. o e. NN0 {FV(ERC, 'a', 'o')} = ( b + 1 ) ) ) )"),
        ("u5", "bitri", "u3 u4"),
        ("ph", "simpl", "", f"( {QR} -> {PH} )"),
        ("ra1", "simpr", "", f"( {QR} -> a e. NN0 )"),
        ("ra11a", "nc1stcl", "", f"( a e. NN0 -> {A1} e. NN0 )"),
        ("ra11", "syl", "ra1 ra11a"),
        ("ra12a", "nc2ndcl", "", f"( a e. NN0 -> {A2} e. NN0 )"),
        ("ra12", "syl", "ra1 ra12a"),
        ("q1a", "klnfrecbr", "", f"( ( {PH} & {A1} e. NN0 & {A2} e. NN0 ) -> "
         f"A. b ( {A12R} {RR2} b <-> ( b e. NN0 & E. k e. NN0 "
         f"{VR(A1, 'k', A2)} = ( b + 1 ) ) ) )"),
        ("q1", "syl3anc", "ph ra11 ra12 q1a"),
        ("q2a", "sp", "", f"( A. b ( {A12R} {RR2} b <-> ( b e. NN0 & E. k e. NN0 "
         f"{VR(A1, 'k', A2)} = ( b + 1 ) ) ) -> ( {A12R} {RR2} b <-> ( b e. NN0 "
         f"& E. k e. NN0 {VR(A1, 'k', A2)} = ( b + 1 ) ) ) )"),
        ("q2", "syl", "q1 q2a"),
        ("q3a", "ncpair1st2nd", "", f"( a e. NN0 -> {A12R} = a )"),
        ("q3b", "syl", "ra1 q3a"),
        ("q3", "breq1d", "q3b", f"( {QR} -> ( {A12R} {RR2} b <-> a {RR2} b ) )"),
        ("kk", "simpr", "", f"( {QKR} -> k e. NN0 )"),
        ("k0", "adantr", "ra1", f"( {QKR} -> a e. NN0 )"),
        ("k1", "adantr", "ra11", f"( {QKR} -> {A1} e. NN0 )"),
        ("k2", "adantr", "ra12", f"( {QKR} -> {A2} e. NN0 )"),
        ("k3", "adantr", "q3b", f"( {QKR} -> {A12R} = a )"),
        ("k4", "oveq1d", "k3", f"( {QKR} -> ( {A12R} NCPair k ) = ( a NCPair k ) )"),
        ("k5", "fveq2d", "k4", f"( {QKR} -> ( {ERC} ` ( {A12R} NCPair k ) ) = "
         f"{FV(ERC, 'a', 'k')} )"),
        ("k6", "klnfrecval", "", f"( ( {A1} e. NN0 & k e. NN0 & {A2} e. NN0 ) -> "
         f"( {ERC} ` ( {A12R} NCPair k ) ) = {VR(A1, 'k', A2)} )"),
        ("k7", "syl3anc", "k1 kk k2 k6"),
        ("k8", "eqtr3d", "k5 k7"),
        ("k9", "eqeq1d", "k8", f"( {QKR} -> ( {FV(ERC, 'a', 'k')} = ( b + 1 ) <-> "
         f"{VR(A1, 'k', A2)} = ( b + 1 ) ) )"),
        ("k10", "bicomd", "k9"),
        ("q5", "rexbidva", "k10"),
    ] + ren("q5r", ERC, "a", "b", "k", "o") + [
        ("q5a", "bitrdi", "q5 q5r"),
        ("q6", "anbi2d", "q5a", f"( {QR} -> ( ( b e. NN0 & E. k e. NN0 "
         f"{VR(A1, 'k', A2)} = ( b + 1 ) ) <-> ( b e. NN0 & E. o e. NN0 "
         f"{FV(ERC, 'a', 'o')} = ( b + 1 ) ) ) )"),
        ("q7a", "bitr3d", "q3 q2"),
        ("q7", "bitrd", "q7a q6"),
        ("q8", "pm5.32da", "q7"),
        ("q9", "bitrid", "u2 q8"),
        ("q10", "bitr4di", "q9 u5"),
        ("qed", "eqbrrdv", "r4 r6 q10"),
    ],
    dv=["$d a b k o x y F $.", "$d a b k o x y G $.", "$d a b k p q r $.",
        "$d a b k d h o $."],
)

klnffurec = T(
    "klnffurec",
    "The partial functions described by monotone primitive recursive fuel "
    "functions are closed under primitive recursion ~ df-prrec .",
    f"( {PH} -> {RR2} e. {FU} )",
    phparts(PH) + [
        ("a", "klnfreceq", "", f"( {PH} -> {RR2} = {GF(ERC)} )"),
        ("b", "klnfrecpr", "", f"( ( F e. PrimRec & G e. PrimRec ) -> "
         f"{ERC} e. PrimRec )"),
        ("b2", "syl2anc", "fpr gpr b"),
        ("c", "klnfrecmo", "", f"( {PH} -> {MO(ERC)} )"),
        ("d", "jca", "b2 c"),
        ("e", "klnffuel", "", f"( ( {ERC} e. PrimRec & {MO(ERC)} ) -> "
         f"{GF(ERC)} e. {FU} )"),
        ("f", "syl", "d e"),
        ("qed", "eqeltrd", "a f"),
    ],
    dv=["$d e w x y F G $.", "$d x y d h o $.", "$d x y p q r $."],
)

BEP = "( ( F ` ( NC1st ` x ) ) + 1 )"
EP = M(BEP)
evp, evpn, _ = evalmpt("v", NK, "x", BEP, "( N NCPair K )", "p",
                       {("( NC1st ` ( N NCPair K ) )", "N"): "q"},
                       "( ( F ` N ) + 1 )")
klnfprval = T(
    "klnfprval",
    "Lemma for ~ klnffuprim :  the value of the fuel function of a "
    "primitive recursive function.",
    f"( {NK} -> ( {EP} ` ( N NCPair K ) ) = ( ( F ` N ) + 1 ) )",
    [
        ("p", "ncpaircl", "", f"( {NK} -> ( N NCPair K ) e. NN0 )"),
        ("q", "nc1stpair", "", f"( {NK} -> ( NC1st ` ( N NCPair K ) ) = N )"),
    ] + evp,
    dv=["$d x F $.", "$d x N $.", "$d x K $."],
)

C3P = f"( F e. PrimRec & ( a e. NN0 & b e. NN0 & c e. NN0 ) & ( {FV(EP, 'a', 'b')} =/= 0 & b <_ c ) )"
QP = "( F e. PrimRec & ( a e. NN0 & b e. NN0 ) )"
QPO = f"( {QP} & o e. NN0 )"
FA = "( F ` a )"
pps, ppn = prim("t", "F e. PrimRec", "x", BEP, {"F": "fp"})
klnffuprim = T(
    "klnffuprim",
    "A primitive recursive function belongs to the class of partial "
    "functions described by monotone primitive recursive fuel functions:  "
    "the fuel function ignores the fuel and gives the value plus ` 1 ` .",
    f"( F e. PrimRec -> F e. {FU} )",
    [("fp", "id", "", "( F e. PrimRec -> F e. PrimRec )")] + pps + picks(
        C3P, {"m1": "21", "m2": "22", "m3": "23"}) + [
        ("m4", "klnfprval", "", f"( ( a e. NN0 & c e. NN0 ) -> {FV(EP, 'a', 'c')} "
         f"= ( {FA} + 1 ) )"),
        ("m5", "syl2anc", "m1 m3 m4"),
        ("m6", "klnfprval", "", f"( ( a e. NN0 & b e. NN0 ) -> {FV(EP, 'a', 'b')} "
         f"= ( {FA} + 1 ) )"),
        ("m7", "syl2anc", "m1 m2 m6"),
        ("m8", "eqtr4d", "m5 m7"),
        ("mo", "klnfmoi", "m8", f"( F e. PrimRec -> {MO(EP)} )"),
        ("e1", "jca", f"{ppn} mo"),
        ("e2", "klnffuel", "", f"( ( {EP} e. PrimRec & {MO(EP)} ) -> {GF(EP)} "
         f"e. {FU} )"),
        ("e3", "syl", "e1 e2"),
        ("f0", "primrecf", "", "( F e. PrimRec -> F : NN0 --> NN0 )"),
        ("f1", "frel", "", "( F : NN0 --> NN0 -> Rel F )"),
        ("f2", "syl", "f0 f1"),
        ("f3", "relopab", "", f"Rel {GF(EP)}"),
        ("f4", "a1i", "f3", f"( F e. PrimRec -> Rel {GF(EP)} )"),
        ("l1", "ffun", "", "( F : NN0 --> NN0 -> Fun F )"),
        ("l2", "syl", "f0 l1"),
        ("l3", "funbrfv2b", "", f"( Fun F -> ( a F b <-> ( a e. dom F & {FA} = "
         "b ) ) )"),
        ("l4", "syl", "l2 l3"),
        ("l5", "fdm", "", "( F : NN0 --> NN0 -> dom F = NN0 )"),
        ("l6", "syl", "f0 l5"),
        ("l7", "eleq2d", "l6", "( F e. PrimRec -> ( a e. dom F <-> a e. NN0 ) )"),
        ("l8", "anbi1d", "l7", f"( F e. PrimRec -> ( ( a e. dom F & {FA} = b ) "
         f"<-> ( a e. NN0 & {FA} = b ) ) )"),
        ("l9", "bitrd", "l4 l8"),
        ("r1", "klnffubr", "", f"( a {GF(EP)} b <-> {BR(EP, 'a', 'b')} )"),
        ("o1", "simplr", "", f"( {QPO} -> ( a e. NN0 & b e. NN0 ) )"),
        ("o2", "simpld", "o1"),
        ("o3", "simpr", "", f"( {QPO} -> o e. NN0 )"),
        ("o4", "klnfprval", "", f"( ( a e. NN0 & o e. NN0 ) -> {FV(EP, 'a', 'o')} "
         f"= ( {FA} + 1 ) )"),
        ("o5", "syl2anc", "o2 o3 o4"),
        ("o6", "eqeq1d", "o5", f"( {QPO} -> ( {FV(EP, 'a', 'o')} = ( b + 1 ) <-> "
         f"( {FA} + 1 ) = ( b + 1 ) ) )"),
        ("o7", "rexbidva", "o6"),
        ("o8", "0nn0", ""),
        ("o9", "ne0i", "", "( 0 e. NN0 -> NN0 =/= (/) )"),
        ("o10", "ax-mp", "o8 o9"),
        ("o11", "r19.9rzv", "", f"( NN0 =/= (/) -> ( ( {FA} + 1 ) = ( b + 1 ) "
         f"<-> E. o e. NN0 ( {FA} + 1 ) = ( b + 1 ) ) )"),
        ("o12", "ax-mp", "o10 o11"),
        ("o13", "bitr4di", "o7 o12"),
        ("p1", "simpl", "", f"( {QP} -> F e. PrimRec )"),
        ("p2", "syl", "p1 f0"),
        ("p3", "simprl", "", f"( {QP} -> a e. NN0 )"),
        ("p4", "ffvelcdm", "", f"( ( F : NN0 --> NN0 & a e. NN0 ) -> {FA} e. NN0 )"),
        ("p5", "syl2anc", "p2 p3 p4"),
        ("p6", "nn0cnd", "p5"),
        ("p7", "simprr", "", f"( {QP} -> b e. NN0 )"),
        ("p8", "nn0cnd", "p7"),
        ("p9", "1cnd", "", f"( {QP} -> 1 e. CC )"),
        ("p10", "addcan2d", "p6 p8 p9"),
        ("p11", "bitrd", "o13 p10"),
        ("p12", "pm5.32da", "p11"),
        ("s1", "simpll", "", f"( ( ( F e. PrimRec & a e. NN0 ) & {FA} = b ) -> "
         "F e. PrimRec )"),
        ("s2", "syl", "s1 f0"),
        ("s3", "simplr", "", f"( ( ( F e. PrimRec & a e. NN0 ) & {FA} = b ) -> "
         "a e. NN0 )"),
        ("s4", "syl2anc", "s2 s3 p4"),
        ("s5", "simpr", "", f"( ( ( F e. PrimRec & a e. NN0 ) & {FA} = b ) -> "
         f"{FA} = b )"),
        ("s6", "eqeltrrd", "s5 s4"),
        ("s7", "ex", "s6"),
        ("s8", "pm4.71rd", "s7", f"( ( F e. PrimRec & a e. NN0 ) -> ( {FA} = b "
         f"<-> ( b e. NN0 & {FA} = b ) ) )"),
        ("s9", "pm5.32da", "s8"),
        ("s10", "anass", "", f"( ( ( a e. NN0 & b e. NN0 ) & {FA} = b ) <-> ( a e. "
         f"NN0 & ( b e. NN0 & {FA} = b ) ) )"),
        ("s11", "bitr4di", "s9 s10"),
        ("t1", "bitrid", "r1 p12"),
        ("t2", "bitr4d", "t1 s11"),
        ("t3", "bitr4d", "l9 t2"),
        ("t4", "eqbrrdv", "f2 f4 t3"),
        ("qed", "eqeltrd", "t4 e3"),
    ],
    dv=["$d a b c o x F $.", "$d a b c o p q r $.", "$d a b c d h o $.",
        "$d e w x F $.", "$d n x F $.", "$d x d h o $.", "$d x p q r $."],
)


XX = "( NN0 X. NN0 )"
PHU = f"( u e. PrimRec & ( {MO('u')} & f = {GF('u')} ) )"
PHV = f"( {PHU} & ( v e. PrimRec & ( {MO('v')} & g = {GF('v')} ) ) )"
PUV = f"( ( u e. PrimRec & {MO('u')} ) & ( v e. PrimRec & {MO('v')} ) )"
X3 = (f"( ( f o. g ) e. {FU} & ( f prPair g ) e. {FU} & ( f prRec g ) e. "
      f"{FU} )")
XF = f"( ( prMin ` f ) e. {FU} & A. g e. {FU} {X3} )"
SUCM = "( n e. NN0 |-> ( n + 1 ) )"
fus, fun_ = cong("fu", "e = u", f"( {MO('e')} & f = {GF('e')} )",
                 f"( {MO('u')} & f = {GF('u')} )", {("e", "u"): "fui"}, "wff")
fvs, fvn = cong("fv", "e = v", f"( {MO('e')} & g = {GF('e')} )",
                f"( {MO('v')} & g = {GF('v')} )", {("e", "v"): "fvi"}, "wff")


def clos(tag, op, ref, eqref, eq):
    return [
        (tag + "1", ref, "", f"( {PUV} -> ( {GF('u')} {op} {GF('v')} ) e. {FU} )"),
        (tag + "2", "syl", f"puv {tag}1"),
        (tag + "3", eqref, "vf vg", f"( {PHV} -> ( f {op} g ) = ( {GF('u')} "
         f"{op} {GF('v')} ) )"),
        (tag, "eqeltrd", f"{tag}3 {tag}2"),
    ]


klnfpartrecfu = T(
    "klnfpartrecfu",
    "Lemma for ~ partrecssklnf :  every partial recursive function is "
    "described by a monotone primitive recursive fuel function.  By "
    "~ partrecmin , since the class of these partial functions contains "
    "the primitive recursive functions ( ~ klnffuprim ) and is closed under "
    "composition, pairing, primitive recursion and minimization "
    "( ~ klnffuco , ~ klnffupa , ~ klnffurec , ~ klnffumin ).",
    f"PartRec C_ {FU}",
    [
        ("x1", "opabssxp", "", f"{GF('e')} C_ {XX}"),
        ("x2", "sseq1", "", f"( w = {GF('e')} -> ( w C_ {XX} <-> {GF('e')} C_ "
         f"{XX} ) )"),
        ("x3", "mpbiri", "x1 x2"),
        ("x4", "velpw", "", f"( w e. ~P {XX} <-> w C_ {XX} )"),
        ("x5", "sylibr", "x3 x4"),
        ("x6", "adantl", "x5", f"( ( {MO('e')} & w = {GF('e')} ) -> w e. ~P "
         f"{XX} )"),
        ("x7", "a1i", "x6", f"( e e. PrimRec -> ( ( {MO('e')} & w = {GF('e')} ) "
         f"-> w e. ~P {XX} ) )"),
        ("x8", "rexlimiv", "x7"),
        ("x9", "ax-gen", "x8", f"A. w ( E. e e. PrimRec ( {MO('e')} & w = "
         f"{GF('e')} ) -> w e. ~P {XX} )"),
        ("x10", "abss", "", f"( {FU} C_ ~P {XX} <-> A. w ( E. e e. PrimRec ( "
         f"{MO('e')} & w = {GF('e')} ) -> w e. ~P {XX} ) )"),
        ("x11", "mpbir", "x9 x10"),
        ("x12", "nn0ex", ""),
        ("x13", "xpex", "x12 x12", f"{XX} e. _V"),
        ("x14", "pwex", "x13", f"~P {XX} e. _V"),
        ("ex", "ssexi", "x14 x11"),
        ("z1", "primrec0", ""),
        ("z1a", "klnffuprim", "", f"( ( NN0 X. {{ 0 }} ) e. PrimRec -> "
         f"( NN0 X. {{ 0 }} ) e. {FU} )"),
        ("z1b", "ax-mp", "z1 z1a"),
        ("z2", "primrecsuc", "", f"{SUCM} e. PrimRec"),
        ("z2a", "klnffuprim", "", f"( {SUCM} e. PrimRec -> {SUCM} e. {FU} )"),
        ("z2b", "ax-mp", "z2 z2a"),
        ("z3", "primrec1st", ""),
        ("z3a", "klnffuprim", "", f"( NC1st e. PrimRec -> NC1st e. {FU} )"),
        ("z3b", "ax-mp", "z3 z3a"),
        ("z4", "primrec2nd", ""),
        ("z4a", "klnffuprim", "", f"( NC2nd e. PrimRec -> NC2nd e. {FU} )"),
        ("z4b", "ax-mp", "z4 z4a"),
        ("a1", "vex", "", "f e. _V"),
        ("a2", "klnfelfu", "", f"( f e. _V -> ( f e. {FU} <-> E. e e. PrimRec "
         f"( {MO('e')} & f = {GF('e')} ) ) )"),
        ("a3", "ax-mp", "a1 a2"),
        ("fui", "id", "", "( e = u -> e = u )"),
    ] + fus + [
        ("a4", "cbvrexvw", fun_, f"( E. e e. PrimRec ( {MO('e')} & f = "
         f"{GF('e')} ) <-> E. u e. PrimRec ( {MO('u')} & f = {GF('u')} ) )"),
        ("a5", "bitri", "a3 a4"),
        ("b1", "vex", "", "g e. _V"),
        ("b2", "klnfelfu", "", f"( g e. _V -> ( g e. {FU} <-> E. e e. PrimRec "
         f"( {MO('e')} & g = {GF('e')} ) ) )"),
        ("b3", "ax-mp", "b1 b2"),
        ("fvi", "id", "", "( e = v -> e = v )"),
    ] + fvs + [
        ("b4", "cbvrexvw", fvn, f"( E. e e. PrimRec ( {MO('e')} & g = "
         f"{GF('e')} ) <-> E. v e. PrimRec ( {MO('v')} & g = {GF('v')} ) )"),
        ("b5", "bitri", "b3 b4"),
    ] + picks(PHU, {"uu": "l", "um": "rl", "uf": "rr"}) + [
        ("m0", "jca", "uu um"),
        ("m1", "jca", "m0 uf"),
        ("m2", "klnffumin", "", f"( ( ( u e. PrimRec & {MO('u')} ) & f = "
         f"{GF('u')} ) -> ( prMin ` f ) e. {FU} )"),
        ("m3", "syl", "m1 m2"),
    ] + picks(PHV, {"vu": "ll", "vum": "lrl", "vf": "lrr", "vv": "rl",
                    "vvm": "rrl", "vg": "rrr"}) + [
        ("p1", "jca", "vu vum"),
        ("p2", "jca", "vv vvm"),
        ("puv", "jca", "p1 p2"),
    ] + clos("c", "o.", "klnffuco", "coeq12d", None)
    + clos("d", "prPair", "klnffupa", "oveq12d", None)
    + clos("r", "prRec", "klnffurec", "oveq12d", None) + [
        ("n0", "3jca", "c d r"),
        ("n1", "exp32", "n0"),
        ("n2", "rexlimdv", "n1"),
        ("n3", "biimtrid", "b5 n2"),
        ("n4", "ralrimiv", "n3"),
        ("n5", "jca", "m3 n4"),
        ("n6", "ex", "n5"),
        ("n7", "rexlimiv", "n6"),
        ("n8", "sylbi", "a5 n7"),
        ("n9", "rgen", "n8", f"A. f e. {FU} {XF}"),
        ("y1", "pm3.2i", "z1b z2b"),
        ("y2", "pm3.2i", "z3b z4b"),
        ("y3", "3pm3.2i", "y1 y2 n9"),
        ("y4", "pm3.2i", "ex y3"),
        ("y5", "partrecmin", "", f"( ( {FU} e. _V & ( ( ( NN0 X. {{ 0 }} ) e. "
         f"{FU} & {SUCM} e. {FU} ) & ( NC1st e. {FU} & NC2nd e. {FU} ) & "
         f"A. f e. {FU} {XF} ) ) -> PartRec C_ {FU} )"),
        ("qed", "ax-mp", "y4 y5"),
    ],
    dv=["$d e f g u v w $.", "$d f g u v d h o $.", "$d f g u v p q r $.",
        "$d n e w $.", "$d f g n $.", "$d n d h o $.", "$d n p q r $."],
)



def MPOS(S):
    return f"( u e. _V , v e. _V |-> ( {S} ` u ) )"


def ITR(S, a, k):
    return f"( seq 0 ( {MPOS(S)} , ( NN0 X. {{ {a} }} ) ) ` {k} )"


def RUN(S, H, I, O):
    it = lambda k: ITR(S, f"( {I} ` n )", k)
    return (f"{{ <. n , m >. | ( ( n e. NN0 & m e. NN0 ) & E. k e. NN0 ( ( {H} "
            f"` {it('k')} ) = 0 & A. j e. ( 0 ..^ k ) ( {H} ` {it('j')} ) =/= 0 & "
            f"m = ( {O} ` {it('k')} ) ) ) }}")


def KLC(f):
    return (f"E. s e. PrimRec E. h e. PrimRec E. i e. PrimRec E. o e. PrimRec "
            f"{f} = {RUN('s', 'h', 'i', 'o')}")


RUNS = RUN("S", "H", "I", "O")
PSHIO = "( ( S e. PrimRec & H e. PrimRec ) & ( I e. PrimRec & O e. PrimRec ) )"
kfs, kfn = cong("kf", f"f = {RUNS}", KLC("f"), KLC(RUNS), {("f", RUNS): "kfi"},
                "wff")
kis, kin = cong("ki", "i = I", f"{RUNS} = {RUN('S', 'H', 'i', 'o')}",
                f"{RUNS} = {RUN('S', 'H', 'I', 'o')}", {("i", "I"): "kii"}, "wff")
kos, kon = cong("ko", "o = O", f"{RUNS} = {RUN('S', 'H', 'I', 'o')}",
                f"{RUNS} = {RUNS}", {("o", "O"): "koi"}, "wff")
EIO = lambda S, H: (f"E. i e. PrimRec E. o e. PrimRec {RUNS} = "
                    f"{RUN(S, H, 'i', 'o')}")
kss, ksn = cong("ks", "s = S", EIO("s", "h"), EIO("S", "h"), {("s", "S"): "ksi"},
                "wff")
khs, khn = cong("kh", "h = H", EIO("S", "h"), EIO("S", "H"), {("h", "H"): "khi"},
                "wff")
klnfi = T(
    "klnfi",
    "The partial function that runs a machine with primitive recursive step "
    "function ` S ` , halting test ` H ` , input coding ` I ` and output "
    "decoding ` O ` is in Kleene normal form ~ df-klnf .",
    f"( {PSHIO} -> {RUNS} e. KlNF )",
    [
        ("a", "df-klnf", "", f"KlNF = {{ f | {KLC('f')} }}"),
        ("b", "eleq2i", "a", f"( {RUNS} e. KlNF <-> {RUNS} e. {{ f | {KLC('f')} }} )"),
        ("c0", "opabssxp", "", f"{RUNS} C_ ( NN0 X. NN0 )"),
        ("c1", "nn0ex", ""),
        ("c2", "xpex", "c1 c1", "( NN0 X. NN0 ) e. _V"),
        ("c3", "ssexi", "c2 c0"),
        ("kfi", "id", "", f"( f = {RUNS} -> f = {RUNS} )"),
    ] + kfs + [
        ("d", "elabg", kfn, f"( {RUNS} e. _V -> ( {RUNS} e. {{ f | {KLC('f')} }} "
         f"<-> {KLC(RUNS)} ) )"),
        ("d1", "ax-mp", "c3 d"),
        ("d2", "bitri", "b d1"),
        ("kii", "id", "", "( i = I -> i = I )"),
        ("koi", "id", "", "( o = O -> o = O )"),
    ] + kis + kos + [
        ("e", "rspc2ev", f"{kin} {kon}", f"( ( I e. PrimRec & O e. PrimRec & "
         f"{RUNS} = {RUNS} ) -> {EIO('S', 'H')} )"),
        ("ksi", "id", "", "( s = S -> s = S )"),
        ("khi", "id", "", "( h = H -> h = H )"),
    ] + kss + khs + [
        ("f", "rspc2ev", f"{ksn} {khn}", f"( ( S e. PrimRec & H e. PrimRec & "
         f"{EIO('S', 'H')} ) -> {KLC(RUNS)} )"),
        ("g0", "eqid", "", f"{RUNS} = {RUNS}"),
        ("g1", "a1i", "g0", f"( {PSHIO} -> {RUNS} = {RUNS} )"),
    ] + picks(PSHIO, {"ps": "ll", "ph": "lr", "pi": "rl", "po": "rr"}) + [
        ("g2", "syl3anc", "pi po g1 e"),
        ("g3", "syl3anc", "ps ph g2 f"),
        ("qed", "sylibr", "g3 d2"),
    ],
    dv=["$d f h i o s j k m n u v $.", "$d f h i o s j k m n u v S $.",
        "$d f h i o s j k m n u v H $.", "$d f h i o s j k m n u v I $.",
        "$d f h i o s j k m n u v O $."],
)

SMB = "( ( NC1st ` t ) NCPair ( ( NC2nd ` t ) + 1 ) )"
SM = M(SMB, "t")
HMB = "if ( ( F ` t ) = 0 , 1 , 0 )"
HM = M(HMB, "t")
IMB = "( t NCPair 0 )"
IM = M(IMB, "t")
OMB = PRED("( F ` t )")
OM = M(OMB, "t")
NY = "( N e. NN0 & Y e. NN0 )"
evs, evsn, _ = evalmpt("v", NY, "t", SMB, "( N NCPair Y )", "p",
                       {("( NC1st ` ( N NCPair Y ) )", "N"): "q1",
                        ("( NC2nd ` ( N NCPair Y ) )", "Y"): "q2"},
                       "( N NCPair ( Y + 1 ) )")
klnfsmval = T(
    "klnfsmval",
    "Lemma for ~ klnffuklnf :  the step function of the machine that "
    "searches for a fuel increases the fuel.",
    f"( {NY} -> ( {SM} ` ( N NCPair Y ) ) = ( N NCPair ( Y + 1 ) ) )",
    [
        ("p", "ncpaircl", "", f"( {NY} -> ( N NCPair Y ) e. NN0 )"),
        ("q1", "nc1stpair", "", f"( {NY} -> ( NC1st ` ( N NCPair Y ) ) = N )"),
        ("q2", "nc2ndpair", "", f"( {NY} -> ( NC2nd ` ( N NCPair Y ) ) = Y )"),
    ] + evs,
    dv=["$d t N $.", "$d t Y $."],
)


def ITS(k):
    return ITR(SM, "( N NCPair 0 )", k)


def PSI_IT(z):
    return f"{ITS(z)} = ( N NCPair {z} )"


i1s, i1n = indr("ia", "0", PSI_IT)
i2s, i2n = indr("ib", "y", PSI_IT)
i3s, i3n = indr("ic", "( y + 1 )", PSI_IT)
i4s, i4n = indr("id", "K", PSI_IT)
STI = f"( ( N e. NN0 & y e. NN0 ) & {PSI_IT('y')} )"
klnfiter = T(
    "klnfiter",
    "Lemma for ~ klnffuklnf :  the iterates of the step function of the "
    "machine that searches for a fuel, started at ` ( N NCPair 0 ) ` .",
    f"( ( N e. NN0 & K e. NN0 ) -> {PSI_IT('K')} )",
    i1s + i2s + i3s + i4s + [
        ("b0", "ovex", "", "( N NCPair 0 ) e. _V"),
        ("b1", "priterval0", "", f"( ( N NCPair 0 ) e. _V -> {ITS('0')} = "
         "( N NCPair 0 ) )"),
        ("b2", "ax-mp", "b0 b1"),
        ("base", "a1i", "b2", f"( N e. NN0 -> {PSI_IT('0')} )"),
        ("s0", "simplr", "", f"( {STI} -> y e. NN0 )"),
        ("s1", "pritervalsuc", "", f"( y e. NN0 -> {ITS('( y + 1 )')} = ( {SM} ` "
         f"{ITS('y')} ) )"),
        ("s2", "syl", "s0 s1"),
        ("s3", "simpr", "", f"( {STI} -> {PSI_IT('y')} )"),
        ("s4", "fveq2d", "s3", f"( {STI} -> ( {SM} ` {ITS('y')} ) = ( {SM} ` "
         "( N NCPair y ) ) )"),
        ("s5", "simpll", "", f"( {STI} -> N e. NN0 )"),
        ("s6", "klnfsmval", "", f"( ( N e. NN0 & y e. NN0 ) -> ( {SM} ` ( N "
         "NCPair y ) ) = ( N NCPair ( y + 1 ) ) )"),
        ("s7", "syl2anc", "s5 s0 s6"),
        ("s8", "eqtrd", "s2 s4"),
        ("step", "eqtrd", "s8 s7"),
        ("qed", "nn0indd", f"{i1n} {i2n} {i3n} {i4n} base step"),
    ],
    dv=["$d t u v y z $.", "$d u v y z N $.", "$d u v y z K $.", "$d t N $."],
)

klnfif10 = T(
    "klnfif10",
    "Lemma for ~ klnffuklnf :  a case distinction between ` 1 ` and ` 0 ` "
    "is zero exactly when the condition is false.",
    "( if ( ph , 1 , 0 ) = 0 <-> -. ph )",
    [
        ("a", "iftrue", "", "( ph -> if ( ph , 1 , 0 ) = 1 )"),
        ("b", "eqeq1d", "a", "( ph -> ( if ( ph , 1 , 0 ) = 0 <-> 1 = 0 ) )"),
        ("c0", "ax-1ne0", ""),
        ("c", "neii", "c0"),
        ("d", "mtbiri", "c b"),
        ("e", "con2i", "d"),
        ("f", "iffalse", "", "( -. ph -> if ( ph , 1 , 0 ) = 0 )"),
        ("qed", "impbii", "e f"),
    ],
)


evi, evin, _ = evalmpt("v", "A e. NN0", "t", IMB, "A", "p")
klnfimval = T(
    "klnfimval",
    "Lemma for ~ klnffuklnf :  the input coding of the machine that "
    "searches for a fuel starts with fuel ` 0 ` .",
    f"( A e. NN0 -> ( {IM} ` A ) = ( A NCPair 0 ) )",
    [("p", "id", "", "( A e. NN0 -> A e. NN0 )")] + evi,
    dv=["$d t A $."],
)

HV = lambda z: f"( {z} e. NN0 -> ( ( {HM} ` {z} ) = 0 <-> ( F ` {z} ) =/= 0 ) )"
OV = lambda z: f"( {z} e. NN0 -> ( {OM} ` {z} ) = {PRED(f'( F ` {z} )')} )"
evh, evhn, _ = evalmpt("v", "z e. NN0", "t", HMB, "z", "p")
klnfhmvallem = T(
    "klnfhmvallem",
    "Lemma for ~ klnfhmval .",
    HV("z"),
    [("p", "id", "", "( z e. NN0 -> z e. NN0 )")] + evh + [
        ("a", "eqeq1d", evhn, f"( z e. NN0 -> ( ( {HM} ` z ) = 0 <-> if ( "
         "( F ` z ) = 0 , 1 , 0 ) = 0 ) )"),
        ("b", "klnfif10", "", "( if ( ( F ` z ) = 0 , 1 , 0 ) = 0 <-> -. "
         "( F ` z ) = 0 )"),
        ("c", "bitrdi", "a b"),
        ("d", "df-ne", "", "( ( F ` z ) =/= 0 <-> -. ( F ` z ) = 0 )"),
        ("qed", "bitr4di", "c d"),
    ],
    dv=["$d t z $.", "$d t z F $."],
)

hvs, hvn = cong("hv", "z = A", HV("z"), HV("A"), {("z", "A"): "hvi"}, "wff")
klnfhmval = T(
    "klnfhmval",
    "Lemma for ~ klnffuklnf :  the halting test of the machine that "
    "searches for a fuel is zero exactly when the fuel function is "
    "nonzero.",
    HV("A"),
    [("hvi", "id", "", "( z = A -> z = A )")] + hvs + [
        ("l", "klnfhmvallem", "", HV("z")),
        ("a", "vtoclg", f"{hvn} l", f"( A e. NN0 -> {HV('A')} )"),
        ("qed", "pm2.43i", "a"),
    ],
    dv=["$d t z F $.", "$d z A $."],
)

evo, evon, _ = evalmpt("v", "z e. NN0", "t", OMB, "z", "p")
klnfomvallem = T(
    "klnfomvallem",
    "Lemma for ~ klnfomval .",
    OV("z"),
    [("p", "id", "", "( z e. NN0 -> z e. NN0 )")] + evo,
    dv=["$d t z $.", "$d t z F $."],
)

ovs, ovn = cong("ov", "z = A", OV("z"), OV("A"), {("z", "A"): "ovi"}, "wff")
klnfomval = T(
    "klnfomval",
    "Lemma for ~ klnffuklnf :  the output decoding of the machine that "
    "searches for a fuel is the predecessor of the fuel function.",
    OV("A"),
    [("ovi", "id", "", "( z = A -> z = A )")] + ovs + [
        ("l", "klnfomvallem", "", OV("z")),
        ("a", "vtoclg", f"{ovn} l", f"( A e. NN0 -> {OV('A')} )"),
        ("qed", "pm2.43i", "a"),
    ],
    dv=["$d t z F $.", "$d z A $."],
)

ITAK = ITR(SM, f"( {IM} ` A )", "K")
ias, ian = cong("ia", "( A e. NN0 & K e. NN0 )", ITAK, ITR(SM, "( A NCPair 0 )", "K"),
                {(f"( {IM} ` A )", "( A NCPair 0 )"): "a2"})
klnfitera = T(
    "klnfitera",
    "Lemma for ~ klnffuklnf :  the iterates of the machine that searches "
    "for a fuel, started at the coded input.",
    f"( ( A e. NN0 & K e. NN0 ) -> {ITAK} = ( A NCPair K ) )",
    [
        ("a1", "simpl", "", "( ( A e. NN0 & K e. NN0 ) -> A e. NN0 )"),
        ("a0", "klnfimval", "", f"( A e. NN0 -> ( {IM} ` A ) = ( A NCPair 0 ) )"),
        ("a2", "syl", "a1 a0"),
    ] + ias + [
        ("b", "klnfiter", "", f"( ( A e. NN0 & K e. NN0 ) -> "
         f"{ITR(SM, '( A NCPair 0 )', 'K')} = ( A NCPair K ) )"),
        ("qed", "eqtrd", f"{ian} b"),
    ],
    dv=["$d t u v A $.", "$d u v K $."],
)

MPR = (f"( ( {SM} e. PrimRec & {HM} e. PrimRec ) & ( {IM} e. PrimRec & "
       f"{OM} e. PrimRec ) )")
p1s, p1n = prim("s", "F e. PrimRec", "t", SMB, {"F": "fp"})
p2s, p2n = prim("h", "F e. PrimRec", "t", HMB, {"F": "fp"})
p3s, p3n = prim("i", "F e. PrimRec", "t", IMB, {"F": "fp"})
p4s, p4n = prim("o", "F e. PrimRec", "t", OMB, {"F": "fp"})
klnfmachpr = T(
    "klnfmachpr",
    "Lemma for ~ klnffuklnf :  the components of the machine that searches "
    "for a fuel are primitive recursive.",
    f"( F e. PrimRec -> {MPR} )",
    [("fp", "id", "", "( F e. PrimRec -> F e. PrimRec )")] + p1s + p2s + p3s
    + p4s + [
        ("a", "jca", f"{p1n} {p2n}"),
        ("b", "jca", f"{p3n} {p4n}"),
        ("qed", "jca", "a b"),
    ],
    dv=["$d n t F $."],
)

RUNM = RUN(SM, HM, IM, OM)


def ITAa(k):
    return ITR(SM, f"( {IM} ` a )", k)


def CONDM(a, b, k, itf):
    return (f"( ( {HM} ` {itf(k)} ) = 0 & A. j e. ( 0 ..^ {k} ) ( {HM} ` "
            f"{itf('j')} ) =/= 0 & {b} = ( {OM} ` {itf(k)} ) )")


ITN = lambda k: ITR(SM, f"( {IM} ` n )", k)
PAIRA = lambda k: f"( a NCPair {k} )"
COND = CONDM("a", "b", "k", ITAa)
CONDH = CONDM("a", "b", "k", PAIRA)
QAM = f"( {PH1} & ( a e. NN0 & b e. NN0 ) )"
QKM = f"( {QAM} & k e. NN0 )"
QJM = f"( {QKM} & j e. ( 0 ..^ k ) )"
RM1 = f"( ( {QAM} & i e. NN0 ) & {FV('F', 'a', 'i')} = ( b + 1 ) )"
RM2 = f"( {QKM} & {CONDH} )"
K0 = f"( ( prMin ` {HM} ) ` a )"
PMH = f"( prMin ` {HM} )"
gbs, gbn = cong("gb", "( n = a & m = b )", f"E. k e. NN0 {CONDM('n', 'm', 'k', ITN)}",
                f"E. k e. NN0 {COND}", {("n", "a"): "gbn", ("m", "b"): "gbm"}, "wff")
r5s, r5n = cong("r5c", "n = i", f"( {HM} ` ( a NCPair n ) ) = 0",
                f"( {HM} ` ( a NCPair i ) ) = 0", {("n", "i"): "r5i"}, "wff")
r10s, r10n = cong("r10c", "m = j", f"( {HM} ` ( a NCPair m ) ) =/= 0",
                  f"( {HM} ` ( a NCPair j ) ) =/= 0", {("m", "j"): "r10i"}, "wff")
r13s, r13n = cong("r13c", RM1, PRED(FV("F", "a", K0)), PRED("( b + 1 )"),
                  {(FV("F", "a", K0), "( b + 1 )"): "r12e"})
r14s, r14n = cong("r14c", f"k = {K0}", CONDH, CONDM("a", "b", K0, PAIRA),
                  {("k", K0): "r14i"}, "wff")
w7s, w7n = cong("w7c", "o = k", f"{FV('F', 'a', 'o')} = ( b + 1 )",
                f"{FV('F', 'a', 'k')} = ( b + 1 )", {("o", "k"): "w7i"}, "wff")
klnfmach = T(
    "klnfmach",
    "Lemma for ~ klnffuklnf :  the partial function described by a monotone "
    "primitive recursive fuel function ` F ` is computed by the machine "
    "that tries the fuels ` 0 , 1 , 2 , ... ` and halts at the first fuel "
    "where ` F ` is nonzero.",
    f"( {PH1} -> {GFF} = {RUNM} )",
    [
        ("r1", "relopab", "", f"Rel {GFF}"),
        ("r1a", "a1i", "r1", f"( {PH1} -> Rel {GFF} )"),
        ("r2", "relopab", "", f"Rel {RUNM}"),
        ("r2a", "a1i", "r2", f"( {PH1} -> Rel {RUNM} )"),
        ("g1", "klnffubr", "", f"( a {GFF} b <-> {BR('F', 'a', 'b')} )"),
        ("gbn", "simpl", "", "( ( n = a & m = b ) -> n = a )"),
        ("gbm", "simpr", "", "( ( n = a & m = b ) -> m = b )"),
    ] + gbs + [
        ("g2e", "eqid", "", f"{RUNM} = {RUNM}"),
        ("g2", "brab2a", f"{gbn} g2e", f"( a {RUNM} b <-> ( ( a e. NN0 & b e. "
         f"NN0 ) & E. k e. NN0 {COND} ) )"),
        ("ka", "simplrl", "", f"( {QKM} -> a e. NN0 )"),
        ("kk", "simpr", "", f"( {QKM} -> k e. NN0 )"),
        ("c1a", "klnfitera", "", f"( ( a e. NN0 & k e. NN0 ) -> {ITAa('k')} = "
         "( a NCPair k ) )"),
        ("c1", "syl2anc", "ka kk c1a"),
        ("ja", "adantr", "ka", f"( {QJM} -> a e. NN0 )"),
        ("jj0", "simpr", "", f"( {QJM} -> j e. ( 0 ..^ k ) )"),
        ("jj1", "elfzonn0", "", "( j e. ( 0 ..^ k ) -> j e. NN0 )"),
        ("jj", "syl", "jj0 jj1"),
        ("c2a", "klnfitera", "", f"( ( a e. NN0 & j e. NN0 ) -> {ITAa('j')} = "
         "( a NCPair j ) )"),
        ("c2", "syl2anc", "ja jj c2a"),
        ("c3a", "fveq2d", "c2", f"( {QJM} -> ( {HM} ` {ITAa('j')} ) = ( {HM} ` "
         "( a NCPair j ) ) )"),
        ("c3", "neeq1d", "c3a", f"( {QJM} -> ( ( {HM} ` {ITAa('j')} ) =/= 0 <-> "
         f"( {HM} ` ( a NCPair j ) ) =/= 0 ) )"),
        ("c4", "ralbidva", "c3"),
        ("c5a", "fveq2d", "c1", f"( {QKM} -> ( {HM} ` {ITAa('k')} ) = ( {HM} ` "
         "( a NCPair k ) ) )"),
        ("c5", "eqeq1d", "c5a", f"( {QKM} -> ( ( {HM} ` {ITAa('k')} ) = 0 <-> "
         f"( {HM} ` ( a NCPair k ) ) = 0 ) )"),
        ("c6a", "fveq2d", "c1", f"( {QKM} -> ( {OM} ` {ITAa('k')} ) = ( {OM} ` "
         "( a NCPair k ) ) )"),
        ("c6", "eqeq2d", "c6a", f"( {QKM} -> ( b = ( {OM} ` {ITAa('k')} ) <-> "
         f"b = ( {OM} ` ( a NCPair k ) ) ) )"),
        ("c7", "3anbi123d", "c5 c4 c6"),
        ("c8", "rexbidva", "c7"),
    ] + picks(RM1, {"mfpr": "llll", "mmof": "lllr", "ma": "llrl", "mb": "llrr",
                    "mi": "lr", "me": "r"}) + ne0("mbn", RM1, "mb", "b") + [
        ("m1", "eqnetrd", "me mbn"),
        ("m2a", "ncpaircl", "", "( ( a e. NN0 & i e. NN0 ) -> ( a NCPair i ) "
         "e. NN0 )"),
        ("m2", "syl2anc", "ma mi m2a"),
        ("m3a", "klnfhmval", "", f"( ( a NCPair i ) e. NN0 -> ( ( {HM} ` ( a "
         f"NCPair i ) ) = 0 <-> {FV('F', 'a', 'i')} =/= 0 ) )"),
        ("m3", "syl", "m2 m3a"),
        ("m4", "mpbird", "m1 m3"),
        ("r5i", "id", "", "( n = i -> n = i )"),
    ] + r5s + [
        ("m5", "rspcev", r5n, f"( ( i e. NN0 & ( {HM} ` ( a NCPair i ) ) = 0 ) "
         f"-> E. n e. NN0 ( {HM} ` ( a NCPair n ) ) = 0 )"),
        ("m6", "syl2anc", "mi m4 m5"),
        ("m7a", "klnfmachpr", "", f"( F e. PrimRec -> {MPR} )"),
        ("m7b", "syl", "mfpr m7a"),
        ("m7c", "simpld", "m7b"),
        ("m7d", "simprd", "m7c"),
        ("m7e", "primrecf", "", f"( {HM} e. PrimRec -> {HM} : NN0 --> NN0 )"),
        ("m7", "syl", "m7d m7e"),
        ("m8a", "prmindmtot", "", f"( {HM} : NN0 --> NN0 -> ( a e. dom {PMH} "
         f"<-> ( a e. NN0 & E. n e. NN0 ( {HM} ` ( a NCPair n ) ) = 0 ) ) )"),
        ("m8b", "syl", "m7 m8a"),
        ("m8c", "jca", "ma m6"),
        ("m8", "mpbird", "m8c m8b"),
        ("m9a", "prminfun", "", f"Fun {PMH}"),
        ("m9b", "funfvbrb", "", f"( Fun {PMH} -> ( a e. dom {PMH} <-> a {PMH} "
         f"{K0} ) )"),
        ("m9c", "ax-mp", "m9a m9b"),
        ("m9", "sylib", "m8 m9c"),
        ("m10a", "prminbr", "", f"( {HM} : NN0 --> NN0 -> ( a {PMH} {K0} <-> ( "
         f"( a e. NN0 & {K0} e. NN0 ) & ( ( {HM} ` ( a NCPair {K0} ) ) = 0 & "
         f"A. m e. ( 0 ..^ {K0} ) ( {HM} ` ( a NCPair m ) ) =/= 0 ) ) ) )"),
        ("m10b", "syl", "m7 m10a"),
        ("m10", "mpbid", "m9 m10b"),
        ("m10c", "simpld", "m10"),
        ("k0n", "simprd", "m10c"),
        ("m10d", "simprd", "m10"),
        ("h0", "simpld", "m10d"),
        ("hall0", "simprd", "m10d"),
        ("r10i", "id", "", "( m = j -> m = j )"),
    ] + r10s + [
        ("r10", "cbvralvw", r10n, f"( A. m e. ( 0 ..^ {K0} ) ( {HM} ` ( a NCPair "
         f"m ) ) =/= 0 <-> A. j e. ( 0 ..^ {K0} ) ( {HM} ` ( a NCPair j ) ) "
         "=/= 0 )"),
        ("hall", "sylib", "hall0 r10"),
        ("r11a", "ncpaircl", "", f"( ( a e. NN0 & {K0} e. NN0 ) -> ( a NCPair "
         f"{K0} ) e. NN0 )"),
        ("r11b", "syl2anc", "ma k0n r11a"),
        ("r11c", "klnfhmval", "", f"( ( a NCPair {K0} ) e. NN0 -> ( ( {HM} ` ( a "
         f"NCPair {K0} ) ) = 0 <-> {FV('F', 'a', K0)} =/= 0 ) )"),
        ("r11d", "syl", "r11b r11c"),
        ("r11", "mpbid", "h0 r11d"),
        ("r12a", "3jca", "ma k0n mi", f"( {RM1} -> ( a e. NN0 & {K0} e. NN0 & "
         "i e. NN0 ) )"),
        ("r12b", "jca", "mmof r12a"),
        ("r12c", "jca", "r12b r11"),
        ("r12d", "klnfmoadd1", "", f"( ( ( {MF} & ( a e. NN0 & {K0} e. NN0 & "
         f"i e. NN0 ) ) & {FV('F', 'a', K0)} =/= 0 ) -> "
         f"{FV('F', 'a', f'( {K0} + i )')} = {FV('F', 'a', K0)} )"),
        ("r12f", "syl", "r12c r12d"),
        ("r12g", "3jca", "ma mi k0n", f"( {RM1} -> ( a e. NN0 & i e. NN0 & "
         f"{K0} e. NN0 ) )"),
        ("r12h", "jca", "mmof r12g"),
        ("r12i", "jca", "r12h m1"),
        ("r12j", "klnfmoadd2", "", f"( ( ( {MF} & ( a e. NN0 & i e. NN0 & "
         f"{K0} e. NN0 ) ) & {FV('F', 'a', 'i')} =/= 0 ) -> "
         f"{FV('F', 'a', f'( {K0} + i )')} = {FV('F', 'a', 'i')} )"),
        ("r12k", "syl", "r12i r12j"),
        ("r12", "eqtr3d", "r12f r12k"),
        ("r12e", "eqtrd", "r12 me"),
    ] + r13s + [
        ("r13a", "klnfpredsuc", "", f"( b e. NN0 -> {PRED('( b + 1 )')} = b )"),
        ("r13b", "syl", "mb r13a"),
        ("r13d", "eqtrd", f"{r13n} r13b"),
        ("r13e", "klnfomval", "", f"( ( a NCPair {K0} ) e. NN0 -> ( {OM} ` ( a "
         f"NCPair {K0} ) ) = {PRED(FV('F', 'a', K0))} )"),
        ("r13f", "syl", "r11b r13e"),
        ("r13g", "eqtrd", "r13f r13d"),
        ("r13", "eqcomd", "r13g"),
        ("r14a", "3jca", "h0 hall r13"),
        ("r14i", "id", "", f"( k = {K0} -> k = {K0} )"),
    ] + r14s + [
        ("r14b", "rspcev", r14n, f"( ( {K0} e. NN0 & {CONDM('a', 'b', K0, PAIRA)} "
         f") -> E. k e. NN0 {CONDH} )"),
        ("r14", "syl2anc", "k0n r14a r14b"),
        ("r15", "ex", "r14"),
        ("r16", "rexlimdva", "r15"),
    ] + ren("r17", "F", "a", "b", "o", "i") + [
        ("fw", "biimtrid", "r17 r16"),
    ] + picks(RM2, {"wfpr": "llll", "wa": "llrl", "wk": "lr", "wh": "r1",
                    "wo": "r3"}) + [
        ("w1a", "ncpaircl", "", "( ( a e. NN0 & k e. NN0 ) -> ( a NCPair k ) "
         "e. NN0 )"),
        ("w1", "syl2anc", "wa wk w1a"),
        ("w2a", "klnfhmval", "", f"( ( a NCPair k ) e. NN0 -> ( ( {HM} ` ( a "
         f"NCPair k ) ) = 0 <-> {FV('F', 'a', 'k')} =/= 0 ) )"),
        ("w2b", "syl", "w1 w2a"),
        ("w2", "mpbid", "wh w2b"),
    ] + fvcl("w3", RM2, "F", "a", "k", "wfpr", "wa", "wk") + [
        ("w4a", "klnfpred", "", f"( ( {FV('F', 'a', 'k')} e. NN0 & "
         f"{FV('F', 'a', 'k')} =/= 0 ) -> ( {PRED(FV('F', 'a', 'k'))} e. NN0 & "
         f"{FV('F', 'a', 'k')} = ( {PRED(FV('F', 'a', 'k'))} + 1 ) ) )"),
        ("w4b", "syl2anc", "w3 w2 w4a"),
        ("w4", "simprd", "w4b"),
        ("w5a", "klnfomval", "", f"( ( a NCPair k ) e. NN0 -> ( {OM} ` ( a "
         f"NCPair k ) ) = {PRED(FV('F', 'a', 'k'))} )"),
        ("w5b", "syl", "w1 w5a"),
        ("w5", "eqtrd", "wo w5b"),
        ("w6a", "oveq1d", "w5", f"( {RM2} -> ( b + 1 ) = ( "
         f"{PRED(FV('F', 'a', 'k'))} + 1 ) )"),
        ("w6", "eqtr4d", "w4 w6a"),
        ("w7i", "id", "", "( o = k -> o = k )"),
    ] + w7s + [
        ("w7", "rspcev", w7n, f"( ( k e. NN0 & {FV('F', 'a', 'k')} = ( b + 1 ) ) "
         f"-> E. o e. NN0 {FV('F', 'a', 'o')} = ( b + 1 ) )"),
        ("w8", "syl2anc", "wk w6 w7"),
        ("w9", "ex", "w8"),
        ("bw", "rexlimdva", "w9"),
        ("e1", "impbid", "fw bw"),
        ("e2", "bitr4d", "e1 c8"),
        ("e3", "pm5.32da", "e2"),
        ("e4", "bitrid", "g1 e3"),
        ("e5", "bitr4di", "e4 g2"),
        ("qed", "eqbrrdv", "r1a r2a e5"),
    ],
    dv=["$d a b i j k m n t u v F $.", "$d a b i j k m n t u v d h o $.",
        "$d a b i j k m n p q r $.", "$d o i k $."],
)

klnffuklnf = T(
    "klnffuklnf",
    "The partial function described by a monotone primitive recursive fuel "
    "function is in Kleene normal form ~ df-klnf .",
    f"( {PH1} -> {GFF} e. KlNF )",
    [
        ("a", "klnfmach", "", f"( {PH1} -> {GFF} = {RUNM} )"),
        ("b0", "simpl", "", f"( {PH1} -> F e. PrimRec )"),
        ("b1", "klnfmachpr", "", f"( F e. PrimRec -> {MPR} )"),
        ("b2", "syl", "b0 b1"),
        ("c", "klnfi", "", f"( {MPR} -> {RUNM} e. KlNF )"),
        ("d", "syl", "b2 c"),
        ("qed", "eqeltrd", "a d"),
    ],
    dv=["$d j k m n t u v F $.", "$d j k m n t u v d h o $.", "$d t p q r $.",
        "$d f h i o s t $.", "$d f h i o s F $.", "$d j k m n u v p q r $."],
)


CY = f"( e e. PrimRec & ( {MO('e')} & y = {GF('e')} ) )"
klnffussklnf = T(
    "klnffussklnf",
    "Lemma for ~ partrecssklnf :  the partial functions described by "
    "monotone primitive recursive fuel functions are in Kleene normal form.",
    f"{FU} C_ KlNF",
    [
        ("a1", "vex", "", "y e. _V"),
        ("a2", "klnfelfu", "", f"( y e. _V -> ( y e. {FU} <-> E. e e. PrimRec ( "
         f"{MO('e')} & y = {GF('e')} ) ) )"),
        ("a3", "ax-mp", "a1 a2"),
        ("c0", "simpl", "", f"( {CY} -> e e. PrimRec )"),
        ("c1", "simprl", "", f"( {CY} -> {MO('e')} )"),
        ("c2", "jca", "c0 c1"),
        ("c3", "klnffuklnf", "", f"( ( e e. PrimRec & {MO('e')} ) -> {GF('e')} e. "
         "KlNF )"),
        ("c4", "syl", "c2 c3"),
        ("c5", "simprr", "", f"( {CY} -> y = {GF('e')} )"),
        ("c6", "eqeltrd", "c5 c4"),
        ("c7", "ex", "c6"),
        ("c8", "rexlimiv", "c7"),
        ("c9", "sylbi", "a3 c8"),
        ("qed", "ssriv", "c9"),
    ],
    dv=["$d e w y $.", "$d y d h o $.", "$d y p q r $."],
)

partrecssklnf = T(
    "partrecssklnf",
    "Every partial recursive function is in Kleene normal form ~ df-klnf :  "
    "it is described by a monotone primitive recursive fuel function "
    "( ~ klnfpartrecfu ), and the machine that tries the fuels one after "
    "the other computes it ( ~ klnffuklnf ).",
    "PartRec C_ KlNF",
    [
        ("a", "klnfpartrecfu", "", f"PartRec C_ {FU}"),
        ("b", "klnffussklnf", "", f"{FU} C_ KlNF"),
        ("qed", "sstri", "a b"),
    ],
    dv=["$d d e h o p q r w $."],
)

RUNs = RUN("s", "h", "i", "o")
DKL = "( ( s e. PrimRec & h e. PrimRec ) & ( i e. PrimRec & o e. PrimRec ) )"
kys, kyn = cong("ky", "f = y", KLC("f"), KLC("y"), {("f", "y"): "kyi"}, "wff")
klnfsspartrec = T(
    "klnfsspartrec",
    "The functions in Kleene normal form ~ df-klnf are partial recursive, "
    "by ~ primrecrun .",
    "KlNF C_ PartRec",
    [
        ("a", "df-klnf", "", f"KlNF = {{ f | {KLC('f')} }}"),
        ("b", "eleq2i", "a", f"( y e. KlNF <-> y e. {{ f | {KLC('f')} }} )"),
        ("c0", "vex", "", "y e. _V"),
        ("kyi", "id", "", "( f = y -> f = y )"),
    ] + kys + [
        ("c", "elab", f"c0 {kyn}", f"( y e. {{ f | {KLC('f')} }} <-> {KLC('y')} )"),
        ("d", "bitri", "b c"),
        ("e0", "primrecrun", "", f"( {DKL} -> {RUNs} e. PartRec )"),
        ("e1", "eleq1", "", f"( y = {RUNs} -> ( y e. PartRec <-> {RUNs} e. "
         "PartRec ) )"),
        ("e2", "syl5ibrcom", "e0 e1"),
        ("e3", "ex", "e2"),
        ("e4", "rexlimdvv", "e3"),
        ("e5", "rexlimivv", "e4"),
        ("e6", "sylbi", "d e5"),
        ("qed", "ssriv", "e6"),
    ],
    dv=["$d f h i o s y $.", "$d f h i o s y j k m n u v x $."],
)

klnfeq = T(
    "klnfeq",
    "The Kleene normal form theorem:  the partial functions in Kleene "
    "normal form ~ df-klnf are exactly the partial recursive functions.  "
    "Every partial recursive function is obtained from primitive "
    "recursive functions with a single unbounded search:  for primitive "
    "recursive ` s ` , ` h ` , ` i ` and ` o ` , iterate ` s ` from "
    "` ( i `` n ) ` until ` h ` gives zero and apply ` o ` to the result.",
    "KlNF = PartRec",
    [
        ("a", "klnfsspartrec", ""),
        ("b", "partrecssklnf", ""),
        ("qed", "eqssi", "a b"),
    ],
)

kas, kan = cong("ka", "f = A", KLC("f"), KLC("A"), {("f", "A"): "kai"}, "wff")
elklnf = T(
    "elklnf",
    "Membership in the class ~ df-klnf of partial functions in Kleene "
    "normal form.",
    f"( A e. V -> ( A e. KlNF <-> {KLC('A')} ) )",
    [
        ("a", "df-klnf", "", f"KlNF = {{ f | {KLC('f')} }}"),
        ("b", "eleq2i", "a", f"( A e. KlNF <-> A e. {{ f | {KLC('f')} }} )"),
        ("kai", "id", "", "( f = A -> f = A )"),
    ] + kas + [
        ("c", "elabg", kan, f"( A e. V -> ( A e. {{ f | {KLC('f')} }} <-> "
         f"{KLC('A')} ) )"),
        ("qed", "bitrid", "b c"),
    ],
    dv=["$d f h i o s A $.", "$d f h i o s j k m n u v $."],
)

primrecssklnf = T(
    "primrecssklnf",
    "Every primitive recursive function is in Kleene normal form "
    "~ df-klnf .",
    "PrimRec C_ KlNF",
    [
        ("a", "primrecsspartrec", ""),
        ("b", "klnfeq", ""),
        ("qed", "sseqtrri", "a b"),
    ],
)

klnfpm = T(
    "klnfpm",
    "The functions in Kleene normal form ~ df-klnf are partial functions "
    "on ` NN0 ` .",
    "KlNF C_ ( NN0 ^pm NN0 )",
    [
        ("a", "klnfeq", ""),
        ("b", "partrecpm", ""),
        ("qed", "eqsstri", "a b"),
    ],
)


def klcl2(label, op, ref, txt):
    res = f"( F {op} G )"
    return T(
        label,
        f"The functions in Kleene normal form ~ df-klnf are closed under {txt} "
        ", by ~ klnfeq .",
        f"( ( F e. KlNF & G e. KlNF ) -> {res} e. KlNF )",
        [
            ("a", "klnfeq", ""),
            ("b", "eleq2i", "a", "( F e. KlNF <-> F e. PartRec )"),
            ("c", "eleq2i", "a", "( G e. KlNF <-> G e. PartRec )"),
            ("d", "eleq2i", "a", f"( {res} e. KlNF <-> {res} e. PartRec )"),
            ("e", ref, "", f"( ( F e. PartRec & G e. PartRec ) -> {res} e. "
             "PartRec )"),
            ("f", "syl2anb", "b c e"),
            ("qed", "sylibr", "f d"),
        ],
    )


klnfco = klcl2("klnfco", "o.", "partrecco", "composition")
klnfpair = klcl2("klnfpair", "prPair", "partrecpair", "pairing ~ df-prpair")
klnfrec = klcl2("klnfrec", "prRec", "partrecrec",
                "primitive recursion ~ df-prrec")
klnfmin = T(
    "klnfmin",
    "The functions in Kleene normal form ~ df-klnf are closed under "
    "minimization ~ df-prmin , by ~ klnfeq .",
    "( F e. KlNF -> ( prMin ` F ) e. KlNF )",
    [
        ("a", "klnfeq", ""),
        ("b", "eleq2i", "a", "( F e. KlNF <-> F e. PartRec )"),
        ("d", "eleq2i", "a", "( ( prMin ` F ) e. KlNF <-> ( prMin ` F ) e. "
         "PartRec )"),
        ("e", "partrecmin1", "", "( F e. PartRec -> ( prMin ` F ) e. PartRec )"),
        ("f", "sylbi", "b e"),
        ("qed", "sylibr", "f d"),
    ],
)

ALL = [klnffubr, klnfmo, klnfmoadd1, klnfmoadd2, klnffuneq, klnffunlem,
       klnffun, klnffuel, klnfelfu, klnfpred, klnfpredsuc, klnfifne,
       klnffubri, klnfmoi, klnfcoval, klnfcopr, klnfcomo, klnfcolem1,
       klnfcolem2, klnfcoeq, klnffuco, klnfpaval, klnfpapr, klnfpamo,
       klnfpalem1, klnfpalem2, klnffuex, klnfbrprpair, klnfpaeq, klnffupa,
       klnfgt1ne0, klnfmogt1, klnfmogt2, klnfralsplit, klnfcoll, klnfmintvlem,
       klnfmintv, klnfminval, klnfminpr, klnfminmo, klnfminlem1, klnfminlem2,
       klnffveq, klnffv0, klnffvnn, klnfmineq, klnffumin, klnffupm,
       klnfrecg1pr, klnfrecpr, klnfrecv0, klnfrecg1vlem,
       klnfrecg1v, klnfreccl, klnfrecvsuc, klnfrecval, klnfrecmo1,
       klnfrecmo, klnfrecsuc1, klnfrecsuc2, klnfrecbr,
       klnfreceq, klnffurec, klnfprval, klnffuprim,
       klnfpartrecfu, klnfi, klnfsmval, klnfiter, klnfif10,
       klnfimval, klnfhmvallem, klnfhmval, klnfomvallem, klnfomval, klnfitera, klnfmachpr, klnfmach,
       klnffuklnf, klnffussklnf, partrecssklnf, klnfsspartrec, klnfeq,
       elklnf, primrecssklnf, klnfpm, klnfco, klnfpair, klnfrec, klnfmin]
