"""Iterated shift of free variables in semiformulas, written as the value
of ` seq 0 ` with the operation ` ( s e. _V , t e. _V |-> ( FSh `` s ) ) `
and a constant sequence, and the strengthened structural induction
principle ~ sformshind , whose quantifier step may also assume the
property for the shifted body ` ( FSh `` a ) ` ."""
import agent_gfsc as F
from agent_gfsc import Inst, Ind, intro, use, fnn0, tnn0, ap, fv2, TSH, FSH
from agent_gfsc import ATOMS, BINS, QS, CONSTS
from agent_gtcl import Ctx, eqt

AUTHOR = "opus"
MOD = None
INFRA = ("This is set.mm infrastructure for codes of formulas, with no Lean "
         "counterpart.")

G = "( s e. _V , t e. _V |-> ( FSh ` s ) )"


def SQ(P):
    """The sequence of iterated shifts of ` P ` ."""
    return f"seq 0 ( {G} , ( NN0 X. {{ {P} }} ) )"


def IT(J, P):
    """The ` J ` -th iterated shift of ` P ` ."""
    return f"( {SQ(P)} ` {J} )"


def it(J, P):
    """Tree of the ` J ` -th iterated shift of ` P ` ."""
    return ("fv", ("seq", P), J)


_R = F.R


def R(t):
    """Renders trees, with the iterate sequence and restricted existence."""
    if isinstance(t, tuple):
        if t[0] == "seq":
            return SQ(R(t[1]))
        if t[0] == "rex":
            return f"E. {t[1]} e. {R(t[2])} {R(t[3])}"
    return _R(t)


F.R = R
F.WFF = F.WFF + ("rex",)


class St(F.Steps):
    """Steps with congruence through the iterate sequence and ` E. ` ."""

    def cong(self, ctx, t, m):
        if isinstance(t, tuple) and t[0] == "seq":
            np, sp = self.cong(ctx, t[1], m)
            if sp is None:
                return t, None
            a, b = R(t[1]), R(np)
            s1 = self.add("sneqd", sp, f"( {ctx} -> {{ {a} }} = {{ {b} }} )")
            s2 = self.add("xpeq2d", s1, f"( {ctx} -> ( NN0 X. {{ {a} }} ) = "
                          f"( NN0 X. {{ {b} }} ) )")
            new = ("seq", np)
            return new, self.add("seqeq3d", s2, self.eqf(ctx, t, new))
        if isinstance(t, tuple) and t[0] == "rex":
            assert self.cong(ctx, t[2], m)[1] is None
            nb, sb = self.cong(ctx, t[3], m)
            if sb is None:
                return t, None
            new = ("rex", t[1], t[2], nb)
            return new, self.add("rexbidv", sb, self.eqf(ctx, t, new))
        return super().cong(ctx, t, m)


def lem(label, stmt):
    F.LEM[label] = stmt


lem("sformshov", f"( ( A e. V /\\ B e. W ) -> ( A {G} B ) = ( FSh ` A ) )")
lem("sformsh0", f"( P e. V -> {IT('0', 'P')} = P )")
lem("sformshp1", f"( J e. NN0 -> {IT('( J + 1 )', 'P')} = ( FSh ` "
    f"{IT('J', 'P')} ) )")
lem("sformshp1b", f"( ( P e. V /\\ J e. NN0 ) -> {IT('( J + 1 )', 'P')} = "
    f"{IT('J', '( FSh ` P )')} )")
lem("sformshcl", f"( ( P e. ( SForm ` N ) /\\ J e. NN0 ) -> {IT('J', 'P')} "
    "e. ( SForm ` N ) )")
for k, X in CONSTS:
    lem(f"sformsh{k}", f"( J e. NN0 -> {IT('J', X)} = {X} )")
for k, o in BINS:
    lem(f"sformsh{k}", "( ( ( A e. ( SForm ` N ) /\\ B e. ( SForm ` N ) ) /\\ "
        f"J e. NN0 ) -> {IT('J', f'( A {o} B )')} = ( {IT('J', 'A')} {o} "
        f"{IT('J', 'B')} ) )")
for k, q, sk in QS:
    lem(f"sformsh{k}", "( ( A e. ( SForm ` N ) /\\ J e. NN0 ) -> "
        f"{IT('J', f'( {q} ` A )')} = ( {q} ` {IT('J', 'A')} ) )")
for k, o in ATOMS:
    lem(f"sformsh{k}", "( ( ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) /\\ "
        "J e. NN0 ) -> E. c e. ( STerm ` N ) E. d e. ( STerm ` N ) "
        f"{IT('J', f'( A {o} B )')} = ( c {o} d ) )")


def thm(label, text, concl, steps, bound, frees):
    """Packs a theorem.  The bound variables are distinct from each other,
    from ` s ` and ` t ` , and from the free variables ` frees ` ."""
    lines = ["$d s t $."]
    if bound:
        lines = []
        lines.append(f"$d {' '.join(bound + ['s', 't'])} $.")
        lines += [f"$d {' '.join(bound)} {v} $." for v in frees]
    return dict(label=label, lean=None, module=MOD, text=f"{text}  {INFRA}",
                hyps=[], concl=concl, steps=steps, dvlines=lines)


def nind(S, ph, mot, base, step, J):
    """Induction with ~ nn0indd on ` m ` with step variable ` k ` for the
    motive ` mot ` ; ` base ` proves ` ( ph -> mot(0) ) ` and ` step ` proves
    ` ( ( ( ph /\\ k e. NN0 ) /\\ mot(k) ) -> mot(k + 1) ) ` ."""
    T = mot("m")
    hs = []
    for v in ("0", "k", "( k + 1 )", J):
        new, st = S.eqv("m", v, T)
        assert R(new) == R(mot(v)), (R(new), R(mot(v)))
        hs.append(st)
    return S.add("nn0indd", " ".join(hs + [base, step]),
                 f"( ( {ph} /\\ {J} e. NN0 ) -> {R(mot(J))} )")


def stepctx(base, mot):
    """The step context ` ( ( ph /\\ k e. NN0 ) /\\ mot(k) ) ` ."""
    E = base.ext("k e. NN0")
    E.put("k0", "k e. NN0", E.get("cond"))
    H = E.ext(R(mot("k")))
    H.put("ih", R(mot("k")), H.get("cond"))
    return H


def shov():
    S = St()
    c = "( s = u /\\ t = v )"
    e1 = S.add("simpl", "", f"( {c} -> s = u )")
    e2 = S.add("fveq2d", e1, f"( {c} -> ( FSh ` s ) = ( FSh ` u ) )")
    q = S.add("eqid", "", f"{G} = {G}")
    o = S.add("ovmpoga", f"{e2} {q}", f"( ( u e. _V /\\ v e. _V /\\ ( FSh ` "
              f"u ) e. _V ) -> ( u {G} v ) = ( FSh ` u ) )")
    v1 = S.add("vex", "", "u e. _V")
    v2 = S.add("vex", "", "v e. _V")
    v3 = S.add("fvex", "", "( FSh ` u ) e. _V")
    m = S.add("mp3an", f"{v1} {v2} {v3} {o}")
    T = ("eq", ("ov", "u", G, "v"), ("fv", "FSh", "u"))
    T1, h1 = S.eqv("u", "A", T)
    T2, h2 = S.eqv("v", "B", T1)
    S.add("vtocl2g", f"{h1} {h2} {m}",
          f"( ( A e. V /\\ B e. W ) -> {R(T2)} )")
    return thm(
        "sformshov",
        "Value of the operation ` ( s e. _V , t e. _V |-> ( FSh `` s ) ) ` "
        "used for iterating the shift ` FSh ` of free variables with "
        "~ df-seq : it shifts its left argument.",
        f"|- {F.LEM['sformshov']}", S.steps, ["u", "v"], ["A", "B"])


def sh0():
    S = St()
    a = S.add("seq1", "", f"( 0 e. ZZ -> {IT('0', 'P')} = ( ( NN0 X. {{ P "
              "} ) ` 0 ) )")
    z = S.add("0z", "")
    b = S.add("ax-mp", f"{z} {a}")
    f = S.add("fvconst2g", "", "( ( P e. V /\\ 0 e. NN0 ) -> ( ( NN0 X. { P "
              "} ) ` 0 ) = P )")
    n = S.add("0nn0", "")
    g = S.add("mpan2", f"{n} {f}")
    S.add("eqtrid", f"{b} {g}")
    return thm(
        "sformsh0",
        "The zeroth iterated shift of free variables of a set ` P ` , "
        "written with ~ df-seq , is ` P ` itself.",
        f"|- {F.LEM['sformsh0']}", S.steps, [], [])


def shp1():
    S = St()
    u0 = S.add("elnn0uz", "", "( J e. NN0 <-> J e. ( ZZ>= ` 0 ) )")
    u = S.add("biimpi", u0)
    I = IT("J", "P")
    C1 = "( ( NN0 X. { P } ) ` ( J + 1 ) )"
    sp = S.via("syl", u, "seqp1", f"( J e. ( ZZ>= ` 0 ) -> "
               f"{IT('( J + 1 )', 'P')} = ( {I} {G} {C1} ) )")
    o = S.add("sformshov", "", f"( ( {I} e. _V /\\ {C1} e. _V ) -> ( {I} {G} "
              f"{C1} ) = ( FSh ` {I} ) )")
    f1 = S.add("fvex", "", f"{I} e. _V")
    f2 = S.add("fvex", "", f"{C1} e. _V")
    m = S.add("mp2an", f"{f1} {f2} {o}")
    ma = S.add("a1i", m, f"( J e. NN0 -> ( {I} {G} {C1} ) = ( FSh ` {I} ) )")
    S.add("eqtrd", f"{sp} {ma}")
    return thm(
        "sformshp1",
        "The ` ( J + 1 ) ` -th iterated shift of free variables of ` P ` is "
        "the shift of the ` J ` -th one, see ~ sformsh0 .",
        f"|- {F.LEM['sformshp1']}", S.steps, [], [])


def shp1b():
    S = St()
    ph = "P e. V"
    FP = "( FSh ` P )"

    def mot(v):
        return ("eq", it(("ov", v, "+", "1"), "P"), it(v, FP))
    base = Ctx(S, ph)
    a = S.add("sformshp1", "", f"( 0 e. NN0 -> {IT('( 0 + 1 )', 'P')} = ( "
              f"FSh ` {IT('0', 'P')} ) )")
    a = S.add("ax-mp", f"{S.add('0nn0', '')} {a}")
    a = S.add("a1i", a, f"( {ph} -> {IT('( 0 + 1 )', 'P')} = ( FSh ` "
              f"{IT('0', 'P')} ) )")
    z = S.add("sformsh0", "", f"( {ph} -> {IT('0', 'P')} = P )")
    b = fv2(base, "FSh", z, IT("0", "P"), "P")
    c = S.add("sformsh0", "", f"( {FP} e. _V -> {IT('0', FP)} = {FP} )")
    c = S.add("ax-mp", f"{S.add('fvex', '', f'{FP} e. _V')} {c}")
    c = S.add("a1i", c, f"( {ph} -> {IT('0', FP)} = {FP} )")
    b0 = S.add("eqtr4d", f"{eqt(S, a, b)} {c}")
    H = stepctx(base, mot)
    ap(H, "peano2nn0", ["k0"], key="k1", N="k")
    a = ap(H, "sformshp1", ["k1"], J="( k + 1 )", P="P")
    b = fv2(H, "FSh", H.get("ih"), IT("( k + 1 )", "P"), IT("k", FP))
    c = ap(H, "sformshp1", ["k0"], J="k", P=FP)
    st = S.add("eqtr4d", f"{eqt(S, a, b)} {c}")
    nind(S, ph, mot, b0, st, "J")
    return thm(
        "sformshp1b",
        "The ` ( J + 1 ) ` -th iterated shift of free variables of ` P ` is "
        "the ` J ` -th iterated shift of ` ( FSh `` P ) ` .  Compare "
        "~ sformshp1 .",
        f"|- {F.LEM['sformshp1b']}", S.steps, ["k", "m"], ["J", "P", "V"])


def shcl():
    S = St()
    ph = "P e. ( SForm ` N )"

    def mot(v):
        return ("el", it(v, "P"), ("fv", "SForm", "N"))
    base = Ctx(S, ph)
    base.add("fP", "id", "", ph)
    z = ap(base, "sformsh0", ["fP"], P="P", V="( SForm ` N )")
    b0 = S.add("eqeltrd", f"{z} {base.get('fP')}")
    H = stepctx(base, mot)
    a = ap(H, "sformshp1", ["k0"], J="k", P="P")
    c = ap(H, "sformopshcl", ["ih"], A=IT("k", "P"), N="N")
    st = S.add("eqeltrd", f"{a} {c}")
    nind(S, ph, mot, b0, st, "J")
    return thm(
        "sformshcl",
        "Every iterated shift of free variables of a semiformula with ` N ` "
        "bound variables is a semiformula with ` N ` bound variables, by "
        "induction with ~ sformopshcl .",
        f"|- {F.LEM['sformshcl']}", S.steps, ["k", "m"], ["J", "N", "P"])


def shconst(k, X):
    S = St()
    ph = "J e. NN0"

    def mot(v):
        return ("eq", it(v, X), X)
    base = Ctx(S, ph)
    x0 = S.add(f"fc{k}nn0", "")
    z = S.add("sformsh0", "", f"( {X} e. NN0 -> {IT('0', X)} = {X} )")
    z = S.add("ax-mp", f"{x0} {z}")
    b0 = S.add("a1i", z, f"( {ph} -> {IT('0', X)} = {X} )")
    H = stepctx(base, mot)
    a = ap(H, "sformshp1", ["k0"], J="k", P=X)
    b = fv2(H, "FSh", H.get("ih"), IT("k", X), X)
    c = ap(H, f"fsh{k}", [])
    st = eqt(S, a, b, c)
    r = nind(S, ph, mot, b0, st, "J")
    S.add("anidms", r)
    return thm(
        f"sformsh{k}",
        f"Every iterated shift of free variables of the constant ` {X} ` is "
        f"` {X} ` .",
        f"|- {F.LEM[f'sformsh{k}']}", S.steps, ["k", "m"], ["J"])


def shbin(k, o):
    S = St()
    ph = "( A e. ( SForm ` N ) /\\ B e. ( SForm ` N ) )"
    X = f"( A {o} B )"

    def mot(v):
        return ("eq", it(v, X), ("ov", it(v, "A"), o, it(v, "B")))
    base = Ctx(S, ph)
    base.add("fA", "simpl", "", "A e. ( SForm ` N )")
    base.add("fB", "simpr", "", "B e. ( SForm ` N )")
    fnn0(base, "A", "N", "fA", "A0")
    fnn0(base, "B", "N", "fB", "B0")
    x0 = ap(base, f"fc{k}nn0", ["A0", "B0"], A="A", B="B")
    z = ap(base, "sformsh0", [x0], P=X, V="NN0")
    za = ap(base, "sformsh0", ["fA"], P="A", V="( SForm ` N )")
    zb = ap(base, "sformsh0", ["fB"], P="B", V="( SForm ` N )")
    o2 = S.add("oveq12d", f"{za} {zb}", f"( {ph} -> ( {IT('0', 'A')} {o} "
               f"{IT('0', 'B')} ) = {X} )")
    b0 = S.add("eqtr4d", f"{z} {o2}")
    H = stepctx(base, mot)
    for v in ("A", "B"):
        Iv = IT("k", v)
        ap(H, "sformshcl", [["f" + v, "k0"]], P=v, N="N", J="k",
           key="cl" + v)
        fnn0(H, Iv, "N", "cl" + v, "i0" + v)
        ap(H, "sformopshcl", ["cl" + v], A=Iv, N="N", key="sh" + v)
        fnn0(H, FSH(Iv), "N", "sh" + v, "j0" + v)
    IA, IB = IT("k", "A"), IT("k", "B")
    a = ap(H, "sformshp1", ["k0"], J="k", P=X)
    b = fv2(H, "FSh", H.get("ih"), IT("k", X), f"( {IA} {o} {IB} )")
    c = ap(H, f"fsh{k}", [["i0A", "i0B"], ["j0A", "j0B"]], A=IA, B=IB)
    pa = ap(H, "sformshp1", ["k0"], J="k", P="A")
    pb = ap(H, "sformshp1", ["k0"], J="k", P="B")
    d = S.add("oveq12d", f"{pa} {pb}", f"( {H.s} -> ( "
              f"{IT('( k + 1 )', 'A')} {o} {IT('( k + 1 )', 'B')} ) = ( "
              f"{FSH(IA)} {o} {FSH(IB)} ) )")
    st = S.add("eqtr4d", f"{eqt(S, a, b, c)} {d}")
    nind(S, ph, mot, b0, st, "J")
    return thm(
        f"sformsh{k}",
        f"Iterated shifts of free variables commute with ` {o} ` on "
        "semiformulas, by induction with ~ sformshp1 and " + f"~ fsh{k} .",
        f"|- {F.LEM[f'sformsh{k}']}", S.steps, ["k", "m"],
        ["A", "B", "J", "N"])


def shquant(k, q):
    S = St()
    ph = "A e. ( SForm ` N )"
    X = f"( {q} ` A )"

    def mot(v):
        return ("eq", it(v, X), ("fv", q, it(v, "A")))
    base = Ctx(S, ph)
    base.add("fA", "id", "", ph)
    fnn0(base, "A", "N", "fA", "A0")
    x0 = ap(base, f"fc{k}nn0", ["A0"], A="A")
    z = ap(base, "sformsh0", [x0], P=X, V="NN0")
    za = ap(base, "sformsh0", ["fA"], P="A", V="( SForm ` N )")
    o2 = fv2(base, q, za, IT("0", "A"), "A")
    b0 = S.add("eqtr4d", f"{z} {o2}")
    H = stepctx(base, mot)
    IA = IT("k", "A")
    ap(H, "sformshcl", [["fA", "k0"]], P="A", N="N", J="k", key="clA")
    fnn0(H, IA, "N", "clA", "i0A")
    ap(H, "sformopshcl", ["clA"], A=IA, N="N", key="shA")
    fnn0(H, FSH(IA), "N", "shA", "j0A")
    a = ap(H, "sformshp1", ["k0"], J="k", P=X)
    b = fv2(H, "FSh", H.get("ih"), IT("k", X), f"( {q} ` {IA} )")
    c = ap(H, f"fsh{k}", ["i0A", "j0A"], A=IA)
    pa = ap(H, "sformshp1", ["k0"], J="k", P="A")
    d = fv2(H, q, pa, IT("( k + 1 )", "A"), FSH(IA))
    st = S.add("eqtr4d", f"{eqt(S, a, b, c)} {d}")
    nind(S, ph, mot, b0, st, "J")
    return thm(
        f"sformsh{k}",
        f"Iterated shifts of free variables commute with ` {q} ` on "
        "semiformulas, by induction with ~ sformshp1 and " + f"~ fsh{k} .",
        f"|- {F.LEM[f'sformsh{k}']}", S.steps, ["k", "m"], ["A", "J", "N"])


def shatom(k, o):
    S = St()
    ph = "( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) )"
    X = f"( A {o} B )"
    STN = ("fv", "STerm", "N")

    def mot(v, c="c", d="d"):
        return ("rex", c, STN, ("rex", d, STN,
                                ("eq", it(v, X), ("ov", c, o, d))))
    base = Ctx(S, ph)
    base.add("sA", "simpl", "", "A e. ( STerm ` N )")
    base.add("sB", "simpr", "", "B e. ( STerm ` N )")
    tnn0(base, "A", "N", "sA", "A0")
    tnn0(base, "B", "N", "sB", "B0")
    x0 = ap(base, f"fc{k}nn0", ["A0", "B0"], A="A", B="B")
    z = ap(base, "sformsh0", [x0], P=X, V="NN0")
    inner = ("eq", it("0", X), ("ov", "c", o, "d"))
    T1, h1 = S.eqv("c", "A", inner)
    T2, h2 = S.eqv("d", "B", T1)
    rr = S.add("rspc2ev", f"{h1} {h2}", f"( ( A e. ( STerm ` N ) /\\ B e. ( "
               f"STerm ` N ) /\\ {R(T2)} ) -> {R(mot('0'))} )")
    b0 = S.add("syl3anc", f"{base.get('sA')} {base.get('sB')} {z} {rr}")
    H = stepctx(base, mot)
    body = ("eq", it("k", X), ("ov", "c", o, "d"))
    B1, r1 = S.eqv("c", "g", body)
    B2, r2 = S.eqv("d", "h", B1)
    cb = S.add("cbvrex2vw", f"{r1} {r2}",
               f"( {R(mot('k'))} <-> {R(mot('k', 'g', 'h'))} )")
    ih2 = S.add("sylib", f"{H.get('ih')} {cb}")
    U = H.ext("( g e. ( STerm ` N ) /\\ h e. ( STerm ` N ) )")
    for v, sel in (("g", "simpld"), ("h", "simprd")):
        U.put("s" + v, f"{v} e. ( STerm ` N )", S.add(sel, U.get("cond")))
        tnn0(U, v, "N", "s" + v, v + "0")
        ap(U, "stermoptshcl", ["s" + v], key="t" + v, A=v, N="N")
        tnn0(U, TSH(v), "N", "t" + v, "u0" + v)
    V = U.ext(R(B2))
    a = ap(V, "sformshp1", ["k0"], J="k", P=X)
    b = fv2(V, "FSh", V.get("cond"), IT("k", X), f"( g {o} h )")
    c = ap(V, f"fsh{k}", [["g0", "h0"], ["u0g", "u0h"]], A="g", B="h")
    e = eqt(S, a, b, c)
    inner = ("eq", it("( k + 1 )", X), ("ov", "c", o, "d"))
    T1, h1 = S.eqv("c", TSH("g"), inner)
    T2, h2 = S.eqv("d", TSH("h"), T1)
    rr = S.add("rspc2ev", f"{h1} {h2}", f"( ( {TSH('g')} e. ( STerm ` N ) "
               f"/\\ {TSH('h')} e. ( STerm ` N ) /\\ {R(T2)} ) -> "
               f"{R(mot('( k + 1 )'))} )")
    w = S.add("syl3anc", f"{V.get('tg')} {V.get('th')} {e} {rr}")
    w = S.add("rexlimdvva", S.add("ex", w))
    st = S.add("mpd", f"{ih2} {w}")
    nind(S, ph, mot, b0, st, "J")
    return thm(
        f"sformsh{k}",
        f"Every iterated shift of free variables of an atom ` ( A {o} B ) ` "
        f"over semiterms with ` N ` bound variables is an atom built with "
        f"` {o} ` over semiterms with ` N ` bound variables, by induction "
        f"with ~ sformshp1 and ~ fsh{k} .",
        f"|- {F.LEM[f'sformsh{k}']}", S.steps, ["c", "d", "g", "h", "k", "m"],
        ["A", "B", "J", "N"])


def hyps(n, a, b):
    """The four hypotheses of ~ sformshind as trees in the bound variables
    ` n ` , ` a ` , ` b ` ."""
    ST, SF = ("fv", "STerm", n), ("fv", "SForm", n)
    n1 = ("ov", n, "+", "1")

    def el(L, X):
        return ("el", ("op", L, X), "R")

    def ov(o):
        return ("ov", a, o, b)
    H1 = ("ral", n, "NN0", ("ral", a, ST, ("ral", b, ST, (
        "an", ("an", el(n, ov("=n")), el(n, ov("=/=n"))),
        ("an", el(n, ov("<n")), el(n, ov("-.<n")))))))
    H2 = ("ral", n, "NN0", ("an", el(n, "T.n"), el(n, "F.n")))
    H3 = ("ral", n, "NN0", ("ral", a, SF, ("ral", b, SF, (
        "imp", ("an", el(n, a), el(n, b)),
        ("an", el(n, ov("/\\n")), el(n, ov("\\/n")))))))
    H4 = ("ral", n, "NN0", ("ral", a, ("fv", "SForm", n1), (
        "imp", ("an", el(n1, a), el(n1, ("fv", "FSh", a))),
        ("an", el(n, ("fv", "A.n", a)), el(n, ("fv", "E.n", a))))))
    return [H1, H2, H3, H4]


def conj(H):
    return ("an", ("an", H[0], H[1]), ("an", H[2], H[3]))


def ren(S, t, mp):
    """Closed biconditional renaming the bound variables of the ` ral `
    nodes of ` t ` by ` mp ` , through ` /\\ ` and ` -> ` ."""
    if isinstance(t, str) or t[0] not in ("an", "imp", "ral"):
        return t, None
    if t[0] in ("an", "imp"):
        l, sl = ren(S, t[1], mp)
        r, sr = ren(S, t[2], mp)
        if sl is None and sr is None:
            return t, None
        sl = sl or S.add("biid", "", f"( {R(t[1])} <-> {R(t[1])} )")
        sr = sr or S.add("biid", "", f"( {R(t[2])} <-> {R(t[2])} )")
        new = (t[0], l, r)
        ref = {"an": "anbi12i", "imp": "imbi12i"}[t[0]]
        return new, S.add(ref, f"{sl} {sr}", f"( {R(t)} <-> {R(new)} )")
    v, D, B = t[1:]
    B2, s = ren(S, B, mp)
    cur, out = t, []
    if s is not None:
        cur = ("ral", v, D, B2)
        out.append(S.add("ralbii", s, f"( {R(t)} <-> {R(cur)} )"))
    if v in mp:
        B3, h = S.eqv(v, mp[v], cur[3])
        new = ("ral", mp[v], D, B3)
        out.append(S.add("cbvralvw", h, f"( {R(cur)} <-> {R(new)} )"))
        cur = new
    if not out:
        return t, None
    r = out[0]
    for x in out[1:]:
        r = S.add("bitri", f"{r} {x}")
    return cur, r


def allR(I, base, cases):
    """The part of ` Ind.run ` up to the application of ~ sformind : a step
    proving ` ( base -> A. n e. NN0 A. p e. ( SForm `` n ) <. n , p >. e.
    Rs ) ` ."""
    S, Rs = I.S, I.Rs
    En = base.ext("n e. NN0")
    En.put("n0", "n e. NN0", En.get("cond"))
    Ea = En.ext("( a e. ( STerm ` n ) /\\ b e. ( STerm ` n ) )")
    for v, sel in (("a", "simpld"), ("b", "simprd")):
        Ea.put("s" + v, f"{v} e. ( STerm ` n )", S.add(sel, Ea.get("cond")))
        tnn0(Ea, v, "n", "s" + v, v + "0")
    ms = []
    for k, o in ATOMS:
        p = cases["atom"](Ea, k, o)
        x0 = ap(Ea, f"fc{k}nn0", ["a0", "b0"], A="a", B="b")
        ms.append(I.mem(Ea, "n", f"( a {o} b )", "n0", x0, p))
    j = S.add("jca", f"{S.add('jca', f'{ms[0]} {ms[1]}')} "
              f"{S.add('jca', f'{ms[2]} {ms[3]}')}")
    h1 = S.add("ralrimiva", S.add("ralrimivva", j))
    ms = []
    for k, X in CONSTS:
        p = cases["const"](En, k, X)
        x0 = ap(En, f"fc{k}nn0", [])
        ms.append(I.mem(En, "n", X, "n0", x0, p))
    h2 = S.add("ralrimiva", S.add("jca", " ".join(ms)))
    Eb = En.ext("( a e. ( SForm ` n ) /\\ b e. ( SForm ` n ) )")
    for v, sel in (("a", "simpld"), ("b", "simprd")):
        Eb.put("f" + v, f"{v} e. ( SForm ` n )", S.add(sel, Eb.get("cond")))
        fnn0(Eb, v, "n", "f" + v, v + "0")
    Eh = Eb.ext(f"( <. n , a >. e. {Rs} /\\ <. n , b >. e. {Rs} )")
    for v, sel in (("a", "simpld"), ("b", "simprd")):
        r = S.add(sel, Eh.get("cond"))
        Eh.put("p" + v, R(I.px("n", v)), I.unmem(Eh, "n", v, "n0", v + "0",
                                                 r))
    ms = []
    for k, o in BINS:
        p = cases["bin"](Eh, k, o)
        x0 = ap(Eh, f"fc{k}nn0", ["a0", "b0"], A="a", B="b")
        ms.append(I.mem(Eh, "n", f"( a {o} b )", "n0", x0, p))
    h3 = S.add("ralrimiva", S.add("ralrimivva", S.add(
        "ex", S.add("jca", " ".join(ms)))))
    N1 = "( n + 1 )"
    Eq = En.ext(f"a e. ( SForm ` {N1} )")
    Eq.put("fa", f"a e. ( SForm ` {N1} )", Eq.get("cond"))
    fnn0(Eq, "a", N1, "fa", "a0")
    ap(Eq, "peano2nn0", ["n0"], key="n1", N="n")
    Eh = Eq.ext(f"<. {N1} , a >. e. {Rs}")
    Eh.put("pa", R(I.px(N1, "a")),
           I.unmem(Eh, N1, "a", "n1", "a0", Eh.get("cond")))
    ms = []
    for k, q, sk in QS:
        p = cases["quant"](Eh, k, q, sk)
        x0 = ap(Eh, f"fc{k}nn0", ["a0"], A="a")
        ms.append(I.mem(Eh, "n", f"( {q} ` a )", "n0", x0, p))
    h4 = S.add("ralrimiva", S.add("ralrimiva", S.add(
        "ex", S.add("jca", " ".join(ms)))))
    j = S.add("jca", f"{S.add('jca', f'{h1} {h2}')} "
              f"{S.add('jca', f'{h3} {h4}')}")
    return S.add("syl", f"{j} {S.add('sformind', '', I.sformind())}")


def rew(c, L, X, Y, eq, m, back=False):
    """From ` eq : ( c -> X = Y ) ` and ` m ` proving ` <. L , Y >. e. R `
    (or ` <. L , X >. e. R ` when ` back ` ) proves the other one."""
    S = c.S
    o = S.add("opeq2d", eq, f"( {c.s} -> <. {L} , {X} >. = <. {L} , {Y} >. )")
    b = S.add("eleq1d", o, f"( {c.s} -> ( <. {L} , {X} >. e. R <-> <. {L} , "
              f"{Y} >. e. R ) )")
    return S.add("mpbid" if back else "mpbird", f"{m} {b}")


PICK = [("simpld", "simpld"), ("simpld", "simprd"), ("simprd", "simpld"),
        ("simprd", "simprd")]


def shind():
    S = St()
    Hs = hyps("n", "a", "b")
    Hp = hyps("e", "f", "g")
    ph, php = conj(Hs), conj(Hp)
    base = Ctx(S, R(php))
    for i, ref in enumerate(("simpll", "simplr", "simprl", "simprr")):
        base.add(f"H{i + 1}", ref, "", R(Hp[i]))
    P = ("ral", "z", "NN0", ("el", ("op", "x", it("z", "y")), "R"))
    I = Ind(S, P)

    def atom(c, k, o):
        X = f"( a {o} b )"
        ix = [a for a, _ in ATOMS].index(k)

        def body(d):
            ex = ap(d, f"sformsh{k}", [["sa", "sb"], "m_z"], A="a", B="b",
                    N="n", J="z")
            E = d.ext("( c e. ( STerm ` n ) /\\ d e. ( STerm ` n ) )")
            E.put("sc", "c e. ( STerm ` n )", S.add("simpld", E.get("cond")))
            E.put("sd", "d e. ( STerm ` n )", S.add("simprd", E.get("cond")))
            Ee = E.ext(f"{IT('z', X)} = ( c {o} d )")
            h = Inst(Ee, Hp[0], Ee.get("H1")).ral("n", "n0").ral(
                "c", "sc").ral("d", "sd")
            m = S.add(PICK[ix][1], S.add(PICK[ix][0], h.st))
            r = rew(Ee, "n", IT("z", X), f"( c {o} d )", Ee.get("cond"), m)
            w = S.add("rexlimdvva", S.add("ex", r))
            return S.add("mpd", f"{ex} {w}")
        return intro(c, I.px("n", X), body)

    def const(c, k, X):
        ix = [a for a, _ in CONSTS].index(k)

        def body(d):
            h = Inst(d, Hp[1], d.get("H2")).ral("n", "n0")
            m = S.add(["simpld", "simprd"][ix], h.st)
            eq = ap(d, f"sformsh{k}", ["m_z"], J="z")
            return rew(d, "n", IT("z", X), X, eq, m)
        return intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"
        ix = [a for a, _ in BINS].index(k)

        def body(d):
            ih = [use(d, I.px("n", v), "p" + v).ral("z", "m_z").st
                  for v in ("a", "b")]
            cl = [ap(d, "sformshcl", [["f" + v, "m_z"]], P=v, N="n", J="z")
                  for v in ("a", "b")]
            h = Inst(d, Hp[2], d.get("H3")).ral("n", "n0").ral(
                IT("z", "a"), cl[0]).ral(IT("z", "b"), cl[1]).imp(
                S.add("jca", " ".join(ih)))
            m = S.add(["simpld", "simprd"][ix], h.st)
            eq = ap(d, f"sformsh{k}", [["fa", "fb"], "m_z"], A="a", B="b",
                    N="n", J="z")
            Y = f"( {IT('z', 'a')} {o} {IT('z', 'b')} )"
            return rew(d, "n", IT("z", X), Y, eq, m)
        return intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"
        N1 = "( n + 1 )"
        ix = [a for a, _, _ in QS].index(k)

        def body(d):
            IA = IT("z", "a")
            u1 = use(d, I.px(N1, "a"), "pa").ral("z", "m_z").st
            z1 = ap(d, "peano2nn0", ["m_z"], N="z")
            u2 = use(d, I.px(N1, "a"), "pa").ral("( z + 1 )", z1).st
            p1 = ap(d, "sformshp1", ["m_z"], J="z", P="a")
            u3 = rew(d, N1, IT("( z + 1 )", "a"), FSH(IA), p1, u2, back=True)
            cl = ap(d, "sformshcl", [["fa", "m_z"]], P="a", N=N1, J="z")
            h = Inst(d, Hp[3], d.get("H4")).ral("n", "n0").ral(IA, cl).imp(
                S.add("jca", f"{u1} {u3}"))
            m = S.add(["simpld", "simprd"][ix], h.st)
            eq = ap(d, f"sformsh{k}", [["fa", "m_z"]], A="a", N=N1, J="z")
            return rew(d, "n", IT("z", X), f"( {q} ` {IA} )", eq, m)
        return intro(c, I.px("n", X), body)

    allst = allR(I, base, dict(atom=atom, const=const, bin=bin_,
                               quant=quant))
    Q = base.ext("( n e. NN0 /\\ p e. ( SForm ` n ) )")
    Q.put("n0", "n e. NN0", S.add("simpld", Q.get("cond")))
    Q.put("fp", "p e. ( SForm ` n )", S.add("simprd", Q.get("cond")))
    fnn0(Q, "p", "n", "fp", "p0")
    W = Q.ext(f"<. n , p >. e. {I.Rs}")
    pp = I.unmem(W, "n", "p", "n0", "p0", W.get("cond"))
    z0 = S.a1(W.s, "0nn0", "0 e. NN0")
    i0 = Inst(W, I.px("n", "p"), pp).ral("0", z0).st
    zz = ap(W, "sformsh0", ["fp"], P="p", V="( SForm ` n )")
    r = rew(W, "n", IT("0", "p"), "p", zz, i0, back=True)
    lim = S.add("ralimdvva", S.add("ex", r))
    main = S.add("mpd", f"{allst} {lim}")
    new, bi = ren(S, ph, {"n": "e", "a": "f", "b": "g"})
    assert R(new) == R(php)
    G_ = "A. n e. NN0 A. p e. ( SForm ` n ) <. n , p >. e. R"
    S.add("sylbi", f"{bi} {main}", f"( {R(ph)} -> {G_} )")
    return thm(
        "sformshind",
        "Structural induction on semiformulas, strengthening ~ sformind : "
        "in the quantifier step one may assume the property both for the "
        "body ` a ` and for its shift ` ( FSh `` a ) ` .  Proved by applying "
        "~ sformind to the class of pairs whose iterated shifts all lie in "
        "` R ` , using ~ sformshcl and the commutation lemmas ~ sformsheq , "
        "~ sformshtop , ~ sformshan and ~ sformshal .",
        f"|- ( {R(ph)} -> {G_} )", S.steps,
        ["a", "b", "c", "d", "e", "f", "g", "k", "n", "p", "x", "y", "z"],
        ["R"])


ALL = ([shov(), sh0(), shp1(), shp1b(), shcl()]
       + [shconst(k, X) for k, X in CONSTS]
       + [shbin(k, o) for k, o in BINS]
       + [shquant(k, q) for k, q, sk in QS]
       + [shatom(k, o) for k, o in ATOMS]
       + [shind()])
