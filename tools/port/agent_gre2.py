"""Simultaneous substitution ` TRewn ` and ` FRewn ` commuting with the other
operations on codes: negation ` FNeg ` , the shift ` TSh ` / ` FSh ` of free
variables, the shift ` TBSh ` of bound indices, composition of
substitutions, single substitution ` TSubst ` / ` FSubst ` as a special
case, and the instantiation of the lifted substitution by a closed term."""
import agent_gre1 as g1
import agent_gfsc as gf
import agent_gtcl as gt
from agent_gtcl import Ctx
from agent_gre1 import FSteps, reg, L, TR, FR, fpre, mlevel, inmap, SMAP, \
    GTB, SF, MAP, tbshex

AUTHOR = "opus"
ap = gf.ap
fv2 = gf.fv2
eqt = gt.eqt

gf.LEM.update({
    "fvco3": "( ( G : A --> B /\\ C e. A ) -> ( ( F o. G ) ` C ) = ( F ` ( "
             "G ` C ) ) )",
    "fnfco": "( ( F Fn A /\\ G : B --> A ) -> ( F o. G ) Fn B )",
    "fss": "( ( F : A --> B /\\ B C_ C ) -> F : A --> C )",
    "coexg": "( ( A e. V /\\ B e. W ) -> ( A o. B ) e. _V )",
    "fnex": "( ( F Fn A /\\ A e. B ) -> F e. _V )",
    "consnval": "( ( A e. V /\\ B e. W ) -> ( A Consn B ) = ( k e. NN0 |-> "
                "if ( k = 0 , A , ( B ` ( k - 1 ) ) ) ) )",
    "consn0": "( ( A e. V /\\ B e. W ) -> ( ( A Consn B ) ` 0 ) = A )",
    "consnp1": "( ( A e. V /\\ B e. W /\\ K e. NN0 ) -> ( ( A Consn B ) ` ( "
               "K + 1 ) ) = ( B ` K ) )",
    "nnm1nn0": "( N e. NN -> ( N - 1 ) e. NN0 )",
    "npcan1": "( A e. CC -> ( ( A - 1 ) + 1 ) = A )",
    "nn0p1nn": "( N e. NN0 -> ( N + 1 ) e. NN )",
    "nnne0": "( A e. NN -> A =/= 0 )",
    "sfnegcl": "( A e. ( SForm ` N ) -> ( FNeg ` A ) e. ( SForm ` N ) )",
    "sfnegnn0": "( A e. ( SForm ` N ) -> ( FNeg ` A ) e. NN0 )",
    "tsubstfn": "( ( K e. NN0 /\\ U e. NN0 ) -> ( K TSubst U ) Fn NN0 )",
    "eqthnptbsh": "( A e. ( STerm ` 0 ) -> ( TBSh ` A ) = A )",
    "eqthnpstm": "( ( A e. ( STerm ` 0 ) /\\ N e. NN0 ) -> A e. ( STerm ` N "
                 ") )",
    "eqthnptsb": "( ( A e. ( STerm ` 0 ) /\\ U e. NN0 /\\ K e. NN0 ) -> ( ( K "
                 "TSubst U ) ` A ) = A )",
})
NEG = {"eq": "=/=n", "ne": "=n", "lt": "-.<n", "nlt": "<n"}
for _k, _o in gf.ATOMS:
    gf.LEM[f"fneg{_k}"] = (f"( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A {_o} "
                           f"B ) ) = ( A {NEG[_k]} B ) )")
gf.LEM["fnegtop"] = "( FNeg ` T.n ) = F.n"
gf.LEM["fnegbot"] = "( FNeg ` F.n ) = T.n"
gf.LEM["fnegan"] = ("( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A /\\n B ) ) "
                    "= ( ( FNeg ` A ) \\/n ( FNeg ` B ) ) )")
gf.LEM["fnegor"] = ("( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A \\/n B ) ) "
                    "= ( ( FNeg ` A ) /\\n ( FNeg ` B ) ) )")
gf.LEM["fnegal"] = ("( A e. NN0 -> ( FNeg ` ( A.n ` A ) ) = ( E.n ` ( FNeg "
                    "` A ) ) )")
gf.LEM["fnegex"] = ("( A e. NN0 -> ( FNeg ` ( E.n ` A ) ) = ( A.n ` ( FNeg "
                    "` A ) ) )")
NEGC = {"top": "F.n", "bot": "T.n"}
NEGB = {"an": "\\/n", "or": "/\\n"}
NEGQ = {"al": ("ex", "E.n"), "ex": ("al", "A.n")}


def thm(label, text, concl, steps, dvars=(), bound=()):
    """Packs a theorem with bound variables distinct from ` dvars ` ."""
    return g1.thm2(label, text, concl, steps, list(dvars), list(bound))


def FNG(x):
    return f"( FNeg ` {x} )"


def TSH(x):
    return f"( TSh ` {x} )"


def TB(x):
    return f"( TBSh ` {x} )"


def FSH(x):
    return f"( FSh ` {x} )"


def CO(f, g):
    return f"( {f} o. {g} )"


def setex(S, ctx, F, fnref):
    """Step ` ( ctx -> F e. _V ) ` for a function ` F ` with ` F Fn NN0 `
    given by the closed theorem ` fnref ` ."""
    f = S.add(fnref, "")
    nx = S.add("nn0ex", "")
    x = S.add("fnex", "", f"( ( {F} Fn NN0 /\\ NN0 e. _V ) -> {F} e. _V )")
    x = S.add("mp2an", f"{f} {nx} {x}")
    return S.add("a1i", x, f"( {ctx} -> {F} e. _V )")


def frmv(c, F, fk, M, key):
    """Fact ` F e. _V ` from fact ` fk ` : ` F : NN0 --> ( STerm ` M ) ` ."""
    if not c.has(key):
        nx = c.S.a1(c.s, "nn0ex", "NN0 e. _V")
        ap(c, "fex", [fk, nx], key=key, F=F, A="NN0", B=f"( STerm ` {M} )",
           C="_V")
    return key


# Functions built with ` Consn ` .

def consneq():
    S = FSteps()
    H1 = "( F Fn NN0 /\\ A e. V /\\ B e. W )"
    H2 = "( ( F ` 0 ) = A /\\ A. i e. NN0 ( F ` ( i + 1 ) ) = ( B ` i ) )"
    ph = f"( {H1} /\\ {H2} )"
    c = Ctx(S, ph)
    h1 = c.add("h1", "simpl", "", H1)
    h2 = c.add("h2", "simpr", "", H2)
    c.put("fn", "F Fn NN0", S.add("simp1d", h1))
    c.put("av", "A e. V", S.add("simp2d", h1))
    c.put("bw", "B e. W", S.add("simp3d", h1))
    c.put("f0", "( F ` 0 ) = A", S.add("simpld", h2))
    c.put("all", "A. i e. NN0 ( F ` ( i + 1 ) ) = ( B ` i )",
          S.add("simprd", h2))
    MF = "( k e. NN0 |-> ( F ` k ) )"
    IF = "if ( k = 0 , A , ( B ` ( k - 1 ) ) )"
    MI = f"( k e. NN0 |-> {IF} )"
    d5 = S.add("dffn5", "", f"( F Fn NN0 <-> F = {MF} )")
    f1 = S.add("sylib", f"{c.get('fn')} {d5}")
    cv = ap(c, "consnval", ["av", "bw"])
    c1 = c.ext("k e. NN0")
    c1.put("k0", "k e. NN0", c1.get("cond"))
    c2 = c1.ext("k = 0")
    e = S.add("fveq2d", c2.get("cond"), f"( {c2.s} -> ( F ` k ) = "
              "( F ` 0 ) )")
    e = S.add("eqcomd", S.add("eqtrd", f"{e} {c2.get('f0')}"))
    c3 = c1.ext("-. k = 0")
    kne = S.add("neqned", c3.get("cond"))
    knn = S.add("sylanbrc", f"{c3.get('k0')} {kne} " + S.add(
        "elnnne0", "", "( k e. NN <-> ( k e. NN0 /\\ k =/= 0 ) )"))
    km = ap(c3, "nnm1nn0", [knn], N="k")
    T = ("eq", ("fv", "F", ("ov", "i", "+", "1")), ("fv", "B", "i"))
    new, h = S.eqv("i", "( k - 1 )", T)
    r = S.add("rspcdva", f"{h} {c3.get('all')} {km}",
              f"( {c3.s} -> {gf.R(new)} )")
    kc = S.add("nn0cnd", c3.get("k0"))
    nc = ap(c3, "npcan1", [kc], A="k")
    fe = fv2(c3, "F", nc, "( ( k - 1 ) + 1 )", "k")
    res = S.add("eqtr3d", f"{r} {fe}")
    ie = S.add("ifeqda", f"{e} {res}", f"( {c1.s} -> {IF} = ( F ` k ) )")
    mm = S.add("mpteq2dva", ie, f"( {ph} -> {MI} = {MF} )")
    S.add("eqtr4d", f"{S.add('eqtr4d', f'{f1} {mm}')} {cv}")
    return thm("frewnxconsneq", "A function on ` NN0 ` with value ` A ` at "
               "zero and value ` ( B `` i ) ` at ` i + 1 ` is the extension "
               "` ( A Consn B ) ` of ~ df-consn .  Used to compute lifted "
               "substitutions.",
               f"|- ( {ph} -> F = ( A Consn B ) )", S.steps,
               ["F", "A", "B", "V", "W"], ["i", "k"])


def bvar0(S, c):
    """Step ` ( c -> ( BVar ` 0 ) e. _V ) ` ."""
    return S.a1(c.s, "fvex", "( BVar ` 0 ) e. _V")


def lifteq(c, F, X, fn, f0, val):
    """Proves ` ( c -> F = L(X) ) ` with ~ frewnxconsneq from ` fn ` :
    ` F Fn NN0 ` , ` f0 ` : ` ( F ` 0 ) = ( BVar ` 0 ) ` , a fact ` xv ` :
    ` X e. _V ` in ` c ` , and ` val(ci) ` proving, in the context ` ci `
    with fact ` i0 ` , ` ( F ` ( i + 1 ) ) = ( ( TBSh o. X ) ` i ) ` ."""
    S = c.S
    B = CO("TBSh", X)
    b0 = bvar0(S, c)
    bx = ap(c, "coexg", [tbshex(S, c.s), "xv"], A="TBSh", V="_V", B=X,
            W="_V")
    ci = c.ext("i e. NN0")
    ci.put("i0", "i e. NN0", ci.get("cond"))
    v = val(ci)
    al = S.add("ralrimiva", v, f"( {c.s} -> A. i e. NN0 ( {F} ` ( i + 1 ) ) "
               f"= ( {B} ` i ) )")
    j1 = S.add("3jca", f"{fn} {b0} {bx}")
    j2 = S.add("jca", f"{f0} {al}")
    j = S.add("jca", f"{j1} {j2}")
    return ap(c, "frewnxconsneq", [j], F=F, A="( BVar ` 0 )", V="_V", B=B,
              W="_V")


def compf(c, G, gfn, X, sk, M, Y, val, key=None):
    """Proves ` ( c -> ( G o. X ) : NN0 --> Y ) ` from ` gfn ` :
    ` G Fn NN0 ` , fact ` sk ` : ` X : NN0 --> ( STerm ` M ) ` and
    ` val(ci) ` proving ` ( G ` ( X ` i ) ) e. Y ` in the context ` ci `
    with facts ` i0 ` and ` xi ` : ` ( X ` i ) e. ( STerm ` M ) ` ."""
    S = c.S
    ss = S.a1(c.s, "stermss", f"( STerm ` {M} ) C_ NN0")
    xn = ap(c, "fss", [sk, ss], F=X, A="NN0", B=f"( STerm ` {M} )", C="NN0")
    fn = ap(c, "fnfco", [gfn, xn], F=G, A="NN0", G=X, B="NN0")
    ci = c.ext("i e. NN0")
    ci.put("i0", "i e. NN0", ci.get("cond"))
    ap(ci, "ffvelcdm", [sk, "i0"], key="xi", F=X, A="NN0",
       B=f"( STerm ` {M} )", C="i")
    e = ap(ci, "fvco3", [sk, "i0"], G=X, A="NN0", B=f"( STerm ` {M} )",
           C="i", F=G)
    m = S.add("eqeltrd", f"{e} {val(ci)}")
    GX = CO(G, X)
    al = S.add("ralrimiva", m, f"( {c.s} -> A. i e. NN0 ( {GX} ` i ) e. {Y} )")
    b = S.add("ffnfv", "", f"( {GX} : NN0 --> {Y} <-> ( {GX} Fn NN0 /\\ "
              f"A. i e. NN0 ( {GX} ` i ) e. {Y} ) )")
    r = S.add("sylanbrc", f"{fn} {al} {b}")
    if key:
        c.put(key, f"{GX} : NN0 --> {Y}", r)
    return r


# Shift of free variables.

def tshf():
    S = FSteps()
    c = gf.start(S, SF, [("sf", SF)])
    gfn = S.a1(c.s, "tshfn", "TSh Fn NN0")

    def val(ci):
        return ap(ci, "stermoptshcl", ["xi"], A="( S ` i )", N="M")
    compf(c, "TSh", gfn, "S", "sf", "M", "( STerm ` M )", val)
    return thm("frewnxtshf", "Shifting the free variables of the terms of "
               "a substitution of semiterms with ` M ` bound variables gives "
               "a substitution of semiterms with ` M ` bound variables.",
               f"|- ( {SF} -> {CO('TSh', 'S')} : NN0 --> ( STerm ` M ) )",
               S.steps, ["S", "M"], ["i"])


def lifttsh():
    S = FSteps()
    c = gf.start(S, SF, [("sf", SF)])
    mlevel(S, c, "sf")
    ap(c, "frewnliftf", ["sf"], key="lf", S="S", M="M")
    M1 = "( STerm ` ( M + 1 ) )"
    ss = S.a1(c.s, "stermss", f"{M1} C_ NN0")
    ln = ap(c, "fss", ["lf", ss], F=L("S"), A="NN0", B=M1, C="NN0")
    F = CO("TSh", L("S"))
    fn = ap(c, "fnfco", [S.a1(c.s, "tshfn", "TSh Fn NN0"), ln], F="TSh",
            A="NN0", G=L("S"), B="NN0")
    TS_ = CO("TSh", "S")
    ap(c, "frewnxtshf", ["sf"], key="tsf", S="S", M="M")
    frmv(c, TS_, "tsf", "M", "xv")
    z = S.a1(c.s, "0nn0", "0 e. NN0")
    a = ap(c, "fvco3", ["lf", z], G=L("S"), A="NN0", B=M1, C="0", F="TSh")
    b = ap(c, "frewnlift0", ["sxS"], S="S", V="_V")
    b = fv2(c, "TSh", b, f"( {L('S')} ` 0 )", "( BVar ` 0 )")
    d = ap(c, "tshbvar", [z], A="0")
    f0 = eqt(S, a, b, d)

    def val(ci):
        i1 = ap(ci, "peano2nn0", ["i0"], N="i")
        a = ap(ci, "fvco3", ["lf", i1], G=L("S"), A="NN0", B=M1,
               C="( i + 1 )", F="TSh")
        sfn = ap(ci, "ffn", ["sf"], F="S", A="NN0", B="( STerm ` M )")
        b = ap(ci, "frewnliftp1", [[sfn, "i0"]], S="S", K="i")
        b = fv2(ci, "TSh", b, f"( {L('S')} ` ( i + 1 ) )", TB("( S ` i )"))
        si = ap(ci, "ffvelcdm", ["sf", "i0"], F="S", A="NN0",
                B="( STerm ` M )", C="i")
        cm = ap(ci, "stermoptshtbsh", [si], A="( S ` i )", N="M")
        lhs = eqt(S, a, b, cm)
        r1 = ap(ci, "fvco3", ["tsf", "i0"], G=TS_, A="NN0",
                B="( STerm ` M )", C="i", F="TBSh")
        r2 = ap(ci, "fvco3", ["sf", "i0"], G="S", A="NN0",
                B="( STerm ` M )", C="i", F="TSh")
        r2 = fv2(ci, "TBSh", r2, f"( {TS_} ` i )", TSH("( S ` i )"))
        return S.add("eqtr4d", f"{lhs} {S.add('eqtrd', f'{r1} {r2}')}")
    lifteq(c, F, TS_, fn, f0, val)
    return thm("frewnxlifttsh", "Shifting the free variables of the lifted "
               "substitution used by ~ df-frewn under a quantifier gives the "
               "lift of the shifted substitution, by ~ stermoptshtbsh and "
               "~ tshbvar .",
               f"|- ( {SF} -> {F} = {L(TS_)} )", S.steps, ["S", "M"], ["i"])


def trewnxtsh():
    S = FSteps()
    ph = f"( A e. ( STerm ` N ) /\\ {SF} )"
    base = gf.start(S, ph, [("as", "A e. ( STerm ` N )"), ("sf", SF)])
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    mlevel(S, base, "sf")
    TS_ = CO("TSh", "S")
    ap(base, "frewnxtshf", ["sf"], key="tsf", S="S", M="M")
    frmv(base, TS_, "tsf", "M", "tsx")
    TP = f"( TRewn ` {TS_} )"
    P = ("eq", ("fv", "TSh", ("fv", "( TRewn ` S )", "t")),
         ("fv", TP, ("fv", "TSh", "t")))

    def bv(c):
        e = ap(c, "trewnbvar", ["sxS", "a0"], V="_V", A="a")
        l = fv2(c, "TSh", e, TR("( BVar ` a )"), "( S ` a )")
        r1 = ap(c, "tshbvar", ["a0"], A="a")
        r1 = fv2(c, TP, r1, TSH("( BVar ` a )"), "( BVar ` a )")
        r2 = ap(c, "trewnbvar", ["tsx", "a0"], S=TS_, V="_V", A="a")
        r3 = ap(c, "fvco3", ["sf", "a0"], G="S", A="NN0", B="( STerm ` M )",
                C="a", F="TSh")
        return S.add("eqtr4d", f"{l} {eqt(S, r1, r2, r3)}")

    def fv(c):
        e = ap(c, "trewnfvar", ["sxS", "a0"], V="_V", A="a")
        l1 = fv2(c, "TSh", e, TR("( FVar ` a )"), "( FVar ` a )")
        l2 = ap(c, "tshfvar", ["a0"], A="a")
        r1 = ap(c, "tshfvar", ["a0"], A="a")
        r1 = fv2(c, TP, r1, TSH("( FVar ` a )"), "( FVar ` ( a + 1 ) )")
        a1 = ap(c, "peano2nn0", ["a0"], N="a")
        r2 = ap(c, "trewnfvar", ["tsx", a1], S=TS_, V="_V", A="( a + 1 )")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")

    def const(k, X):
        def f(c):
            e = ap(c, f"trewn{k}", ["sxS"], V="_V")
            l1 = fv2(c, "TSh", e, TR(X), X)
            l2 = ap(c, f"tsh{k}", [])
            r1 = fv2(c, TP, ap(c, f"tsh{k}", []), TSH(X), X)
            r2 = ap(c, f"trewn{k}", ["tsx"], S=TS_, V="_V")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")
        return f

    def op(k, o):
        def f(c):
            X = f"( a {o} b )"
            e = ap(c, f"trewn{k}", ["sxS", "a0", "b0"], V="_V", A="a", B="b")
            l1 = fv2(c, "TSh", e, TR(X), f"( {TR('a')} {o} {TR('b')} )")
            t0, h0 = [], []
            for v in ("a", "b"):
                ap(c, "trewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="N",
                   S="S", M="M")
                t0.append(gf.tnn0(c, TR(v), "M", "tc" + v, "t0" + v))
                ap(c, "stermoptshcl", ["s" + v], key="sh" + v, A=v, N="N")
                h0.append(gf.tnn0(c, TSH(v), "N", "sh" + v, "h0" + v))
            l2 = ap(c, f"tsh{k}", [t0], A=TR("a"), B=TR("b"))
            l3 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( {TSH(TR('a'))} {o} {TSH(TR('b'))} ) = "
                       f"( {TR(TSH('a'), TS_)} {o} {TR(TSH('b'), TS_)} ) )")
            r1 = ap(c, f"tsh{k}", [["a0", "b0"]], A="a", B="b")
            r1 = fv2(c, TP, r1, TSH(X), f"( {TSH('a')} {o} {TSH('b')} )")
            r2 = ap(c, f"trewn{k}", ["tsx"] + h0, S=TS_, V="_V", A=TSH("a"),
                    B=TSH("b"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("pln", "+n"),
                 mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm("trewnxtsh", "Shifting the free variables commutes with "
               "simultaneous substitution ~ df-trewn in a semiterm, when the "
               "substituted terms are shifted too.  Proved by structural "
               "induction with ~ stermind .",
               f"|- ( {ph} -> {TSH(TR('A'))} = {TR(TSH('A'), TS_)} )",
               S.steps, ["A", "N", "S", "M"], GTB)


def frewnxfsh():
    S = FSteps()
    ph = f"( A e. ( SForm ` N ) /\\ {SF} )"
    base = gf.start(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF)])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    mlevel(S, base, "sf")
    inmap(S, base, "sf", "S", key="sM")
    TW = ("ov", "TSh", "o.", "w")
    P = ("ral", "z", "NN0", ("ral", "w", SMAP("z"),
         ("eq", ("fv", "FSh", ("fv", ("fv", "FRewn", "y"), "w")),
          ("fv", ("fv", "FRewn", ("fv", "FSh", "y")), TW))))
    I = gf.Ind(S, P)
    W2 = CO("TSh", "w")

    def pre(d):
        fpre(d)
        if not d.has("tw"):
            ap(d, "frewnxtshf", ["fw"], key="tw", S="w", M="z")
            inmap(S, d, "tw", W2, M="z", key="mtw")
            ap(d, "frewnlemmap", ["mtw"], key="ntw", S=W2, M="z")

    def rcong(d, X, new, step, s):
        """` ( ( FRewn ` X ) ` s ) = ( ( FRewn ` new ) ` s ) ` ."""
        return S.cong(d.s, ("fv", ("fv", "FRewn", X), s),
                      {X: (new, step)})[1]

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            pre(d)
            t0, st0, h0, r0, eqs = [], [], [], [], []
            for v in ("a", "b"):
                ap(d, "trewncl", ["s" + v, "fw"], key="tc" + v, A=v, N="n",
                   S="w", M="z")
                t0.append(gf.tnn0(d, TR(v, "w"), "z", "tc" + v, "t0" + v))
                ap(d, "stermoptshcl", ["tc" + v], key="st" + v, A=TR(v, "w"),
                   N="z")
                st0.append(gf.tnn0(d, TSH(TR(v, "w")), "z", "st" + v,
                                   "st0" + v))
                ap(d, "stermoptshcl", ["s" + v], key="sh" + v, A=v, N="n")
                h0.append(gf.tnn0(d, TSH(v), "n", "sh" + v, "h0" + v))
                ap(d, "trewncl", ["sh" + v, "tw"], key="rc" + v, A=TSH(v),
                   N="n", S=W2, M="z")
                r0.append(gf.tnn0(d, TR(TSH(v), W2), "z", "rc" + v,
                                  "r0" + v))
                eqs.append(ap(d, "trewnxtsh", ["s" + v, "fw"], A=v, N="n",
                              S="w", M="z"))
            Y = f"( {TR('a', 'w')} {o} {TR('b', 'w')} )"
            l1 = ap(d, f"frewn{k}", ["nw", ["a0", "b0"], t0], S="w", A="a",
                    B="b")
            l1 = fv2(d, "FSh", l1, FR(X, "w"), Y)
            l2 = ap(d, f"fsh{k}", [t0, st0], A=TR("a", "w"), B=TR("b", "w"))
            l3 = S.add("oveq12d", " ".join(eqs),
                       f"( {d.s} -> ( {TSH(TR('a', 'w'))} {o} "
                       f"{TSH(TR('b', 'w'))} ) = ( {TR(TSH('a'), W2)} {o} "
                       f"{TR(TSH('b'), W2)} ) )")
            r1 = ap(d, f"fsh{k}", [["a0", "b0"], h0], A="a", B="b")
            r1 = rcong(d, FSH(X), f"( {TSH('a')} {o} {TSH('b')} )", r1, W2)
            r2 = ap(d, f"frewn{k}", ["ntw", h0, r0], S=W2, A=TSH("a"),
                    B=TSH("b"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            pre(d)
            l1 = fv2(d, "FSh", ap(d, f"frewn{k}", ["nw"], S="w"), FR(X, "w"),
                     X)
            l2 = ap(d, f"fsh{k}", [])
            r1 = rcong(d, FSH(X), X, ap(d, f"fsh{k}", []), W2)
            r2 = ap(d, f"frewn{k}", ["ntw"], S=W2)
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            pre(d)
            x0, fx0, f0, y0, ih = [], [], [], [], []
            for v in ("a", "b"):
                ap(d, "frewncl", ["f" + v, "fw"], key="x" + v, A=v, N="n",
                   S="w", M="z")
                x0.append(gf.fnn0(d, FR(v, "w"), "z", "x" + v, "x0" + v))
                ap(d, "sformopshcl", ["x" + v], key="fx" + v, A=FR(v, "w"),
                   N="z")
                fx0.append(gf.fnn0(d, FSH(FR(v, "w")), "z", "fx" + v,
                                   "fx0" + v))
                ap(d, "sformopshcl", ["f" + v], key="F" + v, A=v, N="n")
                f0.append(gf.fnn0(d, FSH(v), "n", "F" + v, "F0" + v))
                ap(d, "frewncl", ["F" + v, "tw"], key="y" + v, A=FSH(v),
                   N="n", S=W2, M="z")
                y0.append(gf.fnn0(d, FR(FSH(v), W2), "z", "y" + v, "y0" + v))
                u = gf.use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "w", "m_w")
                ih.append(u.st)
            Y = f"( {FR('a', 'w')} {o} {FR('b', 'w')} )"
            l1 = ap(d, f"frewn{k}", ["nw", ["a0", "b0"], x0], S="w", A="a",
                    B="b")
            l1 = fv2(d, "FSh", l1, FR(X, "w"), Y)
            l2 = ap(d, f"fsh{k}", [x0, fx0], A=FR("a", "w"), B=FR("b", "w"))
            l3 = S.add("oveq12d", " ".join(ih),
                       f"( {d.s} -> ( {FSH(FR('a', 'w'))} {o} "
                       f"{FSH(FR('b', 'w'))} ) = ( {FR(FSH('a'), W2)} {o} "
                       f"{FR(FSH('b'), W2)} ) )")
            r1 = ap(d, f"fsh{k}", [["a0", "b0"], f0], A="a", B="b")
            r1 = rcong(d, FSH(X), f"( {FSH('a')} {o} {FSH('b')} )", r1, W2)
            r2 = ap(d, f"frewn{k}", ["ntw", f0, y0], S=W2, A=FSH("a"),
                    B=FSH("b"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"
        N1 = "( n + 1 )"
        Z1 = "( z + 1 )"

        def body(d):
            pre(d)
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            ap(d, "frewnliftel", ["m_w"], key="lw", S="w", M="z")
            lf = ap(d, "frewnliftf", ["fw"], S="w", M="z")
            Y = FR("a", L("w"))
            ap(d, "frewncl", ["fa", lf], key="ya", A="a", N=N1, S=L("w"),
               M=Z1)
            y0 = gf.fnn0(d, Y, Z1, "ya", "y0")
            ap(d, "sformopshcl", ["ya"], key="fya", A=Y, N=Z1)
            fy0 = gf.fnn0(d, FSH(Y), Z1, "fya", "fy0")
            ap(d, "sformopshcl", ["fa"], key="Fa", A="a", N=N1)
            f0 = gf.fnn0(d, FSH("a"), N1, "Fa", "F0a")
            lt = ap(d, "frewnliftf", ["tw"], S=W2, M="z")
            Y2 = FR(FSH("a"), L(W2))
            ap(d, "frewncl", ["Fa", lt], key="y2", A=FSH("a"), N=N1,
               S=L(W2), M=Z1)
            y20 = gf.fnn0(d, Y2, Z1, "y2", "y20")
            u = gf.use(d, I.px(N1, "a"), "pa").ral(Z1, "z1").ral(L("w"),
                                                                 "lw")
            cm = ap(d, "frewnxlifttsh", ["fw"], S="w", M="z")
            t = ("fv", ("fv", "FRewn", FSH("a")), CO("TSh", L("w")))
            ih2 = S.cong(d.s, t, {CO("TSh", L("w")): (L(W2), cm)})[1]
            ih = S.add("eqtrd", f"{u.st} {ih2}")
            l1 = ap(d, f"frewn{k}", ["nw", "a0", y0], S="w", A="a")
            l1 = fv2(d, "FSh", l1, FR(X, "w"), f"( {q} ` {Y} )")
            l2 = ap(d, f"fsh{k}", [y0, fy0], A=Y)
            l3 = fv2(d, q, ih, FSH(Y), Y2)
            r1 = ap(d, f"fsh{k}", ["a0", f0], A="a")
            r1 = rcong(d, FSH(X), f"( {q} ` {FSH('a')} )", r1, W2)
            r2 = ap(d, f"frewn{k}", ["ntw", f0, y20], S=W2, A=FSH("a"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    gf.Inst(base, I.px("N", "A"), st).ral("M", "m").ral("S", "sM")
    TS_ = CO("TSh", "S")
    return thm("frewnxfsh", "Shifting the free variables commutes with "
               "simultaneous substitution ~ df-frewn in a semiformula, when "
               "the substituted terms are shifted too.  Proved by structural "
               "induction with ~ sformind , using ~ frewnxlifttsh under "
               "quantifiers.",
               f"|- ( {ph} -> {FSH(FR('A', 'S'))} = {FR(FSH('A'), TS_)} )",
               S.steps, ["A", "N", "S", "M"], gf.BV)


# Negation.

def frewnxneg():
    S = FSteps()
    ph = f"( A e. ( SForm ` N ) /\\ {SF} )"
    base = gf.start(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF)])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    mlevel(S, base, "sf")
    inmap(S, base, "sf", "S", key="sM")
    P = ("ral", "z", "NN0", ("ral", "w", SMAP("z"),
         ("eq", ("fv", ("fv", "FRewn", ("fv", "FNeg", "y")), "w"),
          ("fv", "FNeg", ("fv", ("fv", "FRewn", "y"), "w")))))
    I = gf.Ind(S, P)

    def lcong(d, X, new, step, s):
        return S.cong(d.s, ("fv", ("fv", "FRewn", FNG(X)), s),
                      {FNG(X): (new, step)})[1]

    def atom(c, k, o):
        X = f"( a {o} b )"
        o2 = NEG[k]
        k2 = {v: kk for kk, v in gf.ATOMS}[o2]

        def body(d):
            fpre(d)
            t0 = []
            for v in ("a", "b"):
                ap(d, "trewncl", ["s" + v, "fw"], key="tc" + v, A=v, N="n",
                   S="w", M="z")
                t0.append(gf.tnn0(d, TR(v, "w"), "z", "tc" + v, "t0" + v))
            Y2 = f"( {TR('a', 'w')} {o2} {TR('b', 'w')} )"
            l1 = ap(d, f"fneg{k}", [["a0", "b0"]], A="a", B="b")
            l1 = lcong(d, X, f"( a {o2} b )", l1, "w")
            l2 = ap(d, f"frewn{k2}", ["nw", ["a0", "b0"], t0], S="w", A="a",
                    B="b")
            Y = f"( {TR('a', 'w')} {o} {TR('b', 'w')} )"
            r1 = ap(d, f"frewn{k}", ["nw", ["a0", "b0"], t0], S="w", A="a",
                    B="b")
            r1 = fv2(d, "FNeg", r1, FR(X, "w"), Y)
            r2 = ap(d, f"fneg{k}", [t0], A=TR("a", "w"), B=TR("b", "w"))
            assert Y2
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    def const(c, k, X):
        X2 = NEGC[k]
        k2 = {v: kk for kk, v in gf.CONSTS}[X2]

        def body(d):
            fpre(d)
            l1 = lcong(d, X, X2, ap(d, f"fneg{k}", []), "w")
            l2 = ap(d, f"frewn{k2}", ["nw"], S="w")
            r1 = fv2(d, "FNeg", ap(d, f"frewn{k}", ["nw"], S="w"), FR(X, "w"),
                     X)
            r2 = ap(d, f"fneg{k}", [])
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"
        o2 = NEGB[k]
        k2 = {v: kk for kk, v in gf.BINS}[o2]

        def body(d):
            fpre(d)
            x0, g0, y0, ih = [], [], [], []
            for v in ("a", "b"):
                ap(d, "frewncl", ["f" + v, "fw"], key="x" + v, A=v, N="n",
                   S="w", M="z")
                x0.append(gf.fnn0(d, FR(v, "w"), "z", "x" + v, "x0" + v))
                ap(d, "sfnegcl", ["f" + v], key="g" + v, A=v, N="n")
                g0.append(gf.fnn0(d, FNG(v), "n", "g" + v, "g0" + v))
                ap(d, "frewncl", ["g" + v, "fw"], key="y" + v, A=FNG(v),
                   N="n", S="w", M="z")
                y0.append(gf.fnn0(d, FR(FNG(v), "w"), "z", "y" + v, "y0" + v))
                u = gf.use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "w", "m_w")
                ih.append(u.st)
            l1 = ap(d, f"fneg{k}", [["a0", "b0"]], A="a", B="b")
            l1 = lcong(d, X, f"( {FNG('a')} {o2} {FNG('b')} )", l1, "w")
            l2 = ap(d, f"frewn{k2}", ["nw", g0, y0], S="w", A=FNG("a"),
                    B=FNG("b"))
            l3 = S.add("oveq12d", " ".join(ih),
                       f"( {d.s} -> ( {FR(FNG('a'), 'w')} {o2} "
                       f"{FR(FNG('b'), 'w')} ) = ( {FNG(FR('a', 'w'))} {o2} "
                       f"{FNG(FR('b', 'w'))} ) )")
            Y = f"( {FR('a', 'w')} {o} {FR('b', 'w')} )"
            r1 = ap(d, f"frewn{k}", ["nw", ["a0", "b0"], x0], S="w", A="a",
                    B="b")
            r1 = fv2(d, "FNeg", r1, FR(X, "w"), Y)
            r2 = ap(d, f"fneg{k}", [x0], A=FR("a", "w"), B=FR("b", "w"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"
        N1 = "( n + 1 )"
        Z1 = "( z + 1 )"
        k2, q2 = NEGQ[k]

        def body(d):
            fpre(d)
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            ap(d, "frewnliftel", ["m_w"], key="lw", S="w", M="z")
            lf = ap(d, "frewnliftf", ["fw"], S="w", M="z")
            Y = FR("a", L("w"))
            ap(d, "frewncl", ["fa", lf], key="ya", A="a", N=N1, S=L("w"),
               M=Z1)
            y0 = gf.fnn0(d, Y, Z1, "ya", "y0")
            ap(d, "sfnegcl", ["fa"], key="ga", A="a", N=N1)
            g0 = gf.fnn0(d, FNG("a"), N1, "ga", "g0")
            Y2 = FR(FNG("a"), L("w"))
            ap(d, "frewncl", ["ga", lf], key="y2", A=FNG("a"), N=N1,
               S=L("w"), M=Z1)
            y20 = gf.fnn0(d, Y2, Z1, "y2", "y20")
            u = gf.use(d, I.px(N1, "a"), "pa").ral(Z1, "z1").ral(L("w"),
                                                                 "lw")
            l1 = ap(d, f"fneg{k}", ["a0"], A="a")
            l1 = lcong(d, X, f"( {q2} ` {FNG('a')} )", l1, "w")
            l2 = ap(d, f"frewn{k2}", ["nw", g0, y20], S="w", A=FNG("a"))
            l3 = fv2(d, q2, u.st, Y2, FNG(Y))
            r1 = ap(d, f"frewn{k}", ["nw", "a0", y0], S="w", A="a")
            r1 = fv2(d, "FNeg", r1, FR(X, "w"), f"( {q} ` {Y} )")
            r2 = ap(d, f"fneg{k}", [y0], A=Y)
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return gf.intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    gf.Inst(base, I.px("N", "A"), st).ral("M", "m").ral("S", "sM")
    return thm("frewnxneg", "Simultaneous substitution ~ df-frewn commutes "
               "with the negation ~ df-fneg of a semiformula.  Proved by "
               "structural induction with ~ sformind .",
               f"|- ( {ph} -> {FR(FNG('A'), 'S')} = {FNG(FR('A', 'S'))} )",
               S.steps, ["A", "N", "S", "M"], gf.BV)


def R_(t):
    return reg(t)


PART1 = [R_(consneq()), R_(tshf()), R_(lifttsh()), R_(trewnxtsh()),
         R_(frewnxfsh()), R_(frewnxneg())]

# Shift of bound indices.

def termbase(S, ph, keys):
    """Base context of a term induction with facts ` as ` , ` n ` ."""
    base = gf.start(S, ph, keys)
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    return base


def trewnxtbsh():
    S = FSteps()
    ph = f"( A e. ( STerm ` N ) /\\ {SF} )"
    base = termbase(S, ph, [("as", "A e. ( STerm ` N )"), ("sf", SF)])
    mlevel(S, base, "sf")
    TBS = CO("TBSh", "S")
    ap(base, "coexg", [tbshex(S, base.s), "sxS"], key="tbx", A="TBSh",
       V="_V", B="S", W="_V")
    TP = f"( TRewn ` {TBS} )"
    P = ("eq", ("fv", "TBSh", ("fv", "( TRewn ` S )", "t")), ("fv", TP, "t"))

    def bv(c):
        e = ap(c, "trewnbvar", ["sxS", "a0"], V="_V", A="a")
        l = fv2(c, "TBSh", e, TR("( BVar ` a )"), "( S ` a )")
        r1 = ap(c, "trewnbvar", ["tbx", "a0"], S=TBS, V="_V", A="a")
        r2 = ap(c, "fvco3", ["sf", "a0"], G="S", A="NN0", B="( STerm ` M )",
                C="a", F="TBSh")
        return S.add("eqtr4d", f"{l} {eqt(S, r1, r2)}")

    def fv(c):
        e = ap(c, "trewnfvar", ["sxS", "a0"], V="_V", A="a")
        l1 = fv2(c, "TBSh", e, TR("( FVar ` a )"), "( FVar ` a )")
        l2 = ap(c, "tbshfvar", ["a0"], A="a")
        r = ap(c, "trewnfvar", ["tbx", "a0"], S=TBS, V="_V", A="a")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")

    def const(k, X):
        def f(c):
            e = ap(c, f"trewn{k}", ["sxS"], V="_V")
            l1 = fv2(c, "TBSh", e, TR(X), X)
            l2 = ap(c, f"tbsh{k}", [])
            r = ap(c, f"trewn{k}", ["tbx"], S=TBS, V="_V")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return f

    def op(k, o):
        def f(c):
            X = f"( a {o} b )"
            e = ap(c, f"trewn{k}", ["sxS", "a0", "b0"], V="_V", A="a", B="b")
            l1 = fv2(c, "TBSh", e, TR(X), f"( {TR('a')} {o} {TR('b')} )")
            t0 = []
            for v in ("a", "b"):
                ap(c, "trewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="N",
                   S="S", M="M")
                t0.append(gf.tnn0(c, TR(v), "M", "tc" + v, "t0" + v))
            l2 = ap(c, f"tbsh{k}", [t0], A=TR("a"), B=TR("b"))
            l3 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( {TB(TR('a'))} {o} {TB(TR('b'))} ) = "
                       f"( {TR('a', TBS)} {o} {TR('b', TBS)} ) )")
            r = ap(c, f"trewn{k}", ["tbx", "a0", "b0"], S=TBS, V="_V", A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("pln", "+n"),
                 mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm("trewnxtbsh", "Shifting the bound indices with ~ df-tbsh "
               "after simultaneous substitution ~ df-trewn in a semiterm is "
               "the substitution of the shifted terms.  Proved by structural "
               "induction with ~ stermind .",
               f"|- ( {ph} -> {TB(TR('A'))} = {TR('A', TBS)} )", S.steps,
               ["A", "N", "S", "M"], GTB)


def trewnxlift():
    S = FSteps()
    ph = f"( A e. ( STerm ` N ) /\\ {SF} )"
    base = termbase(S, ph, [("as", "A e. ( STerm ` N )"), ("sf", SF)])
    mlevel(S, base, "sf")
    LS = L("S")
    ap(base, "frewnliftf", ["sf"], key="lf", S="S", M="M")
    frmv(base, LS, "lf", "( M + 1 )", "lx")
    ap(base, "ffn", ["sf"], key="sfn", F="S", A="NN0", B="( STerm ` M )")
    TP = f"( TRewn ` {LS} )"
    P = ("eq", ("fv", TP, ("fv", "TBSh", "t")),
         ("fv", "TBSh", ("fv", "( TRewn ` S )", "t")))

    def bv(c):
        l1 = fv2(c, TP, ap(c, "tbshbvar", ["a0"], A="a"), TB("( BVar ` a )"),
                 "( BVar ` ( a + 1 ) )")
        a1 = ap(c, "peano2nn0", ["a0"], N="a")
        l2 = ap(c, "trewnbvar", ["lx", a1], S=LS, V="_V", A="( a + 1 )")
        l3 = ap(c, "frewnliftp1", [["sfn", "a0"]], S="S", K="a")
        e = ap(c, "trewnbvar", ["sxS", "a0"], V="_V", A="a")
        r = fv2(c, "TBSh", e, TR("( BVar ` a )"), "( S ` a )")
        return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")

    def fv(c):
        l1 = fv2(c, TP, ap(c, "tbshfvar", ["a0"], A="a"), TB("( FVar ` a )"),
                 "( FVar ` a )")
        l2 = ap(c, "trewnfvar", ["lx", "a0"], S=LS, V="_V", A="a")
        e = ap(c, "trewnfvar", ["sxS", "a0"], V="_V", A="a")
        r1 = fv2(c, "TBSh", e, TR("( FVar ` a )"), "( FVar ` a )")
        r2 = ap(c, "tbshfvar", ["a0"], A="a")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")

    def const(k, X):
        def f(c):
            l1 = fv2(c, TP, ap(c, f"tbsh{k}", []), TB(X), X)
            l2 = ap(c, f"trewn{k}", ["lx"], S=LS, V="_V")
            r1 = fv2(c, "TBSh", ap(c, f"trewn{k}", ["sxS"], V="_V"), TR(X), X)
            r2 = ap(c, f"tbsh{k}", [])
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")
        return f

    def op(k, o):
        def f(c):
            X = f"( a {o} b )"
            l1 = fv2(c, TP, ap(c, f"tbsh{k}", [["a0", "b0"]], A="a", B="b"),
                     TB(X), f"( {TB('a')} {o} {TB('b')} )")
            t0, b0 = [], []
            for v in ("a", "b"):
                ap(c, "trewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="N",
                   S="S", M="M")
                t0.append(gf.tnn0(c, TR(v), "M", "tc" + v, "t0" + v))
                ap(c, "stermoptbshcl", ["s" + v], key="tb" + v, A=v, N="N")
                b0.append(gf.tnn0(c, TB(v), "( N + 1 )", "tb" + v,
                                  "b0" + v))
            l2 = ap(c, f"trewn{k}", ["lx"] + b0, S=LS, V="_V", A=TB("a"),
                    B=TB("b"))
            l3 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( {TR(TB('a'), LS)} {o} "
                       f"{TR(TB('b'), LS)} ) = ( {TB(TR('a'))} {o} "
                       f"{TB(TR('b'))} ) )")
            e = ap(c, f"trewn{k}", ["sxS", "a0", "b0"], V="_V", A="a", B="b")
            r1 = fv2(c, "TBSh", e, TR(X), f"( {TR('a')} {o} {TR('b')} )")
            r2 = ap(c, f"tbsh{k}", [t0], A=TR("a"), B=TR("b"))
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("pln", "+n"),
                 mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm("trewnxlift", "Substituting with the lifted substitution "
               "used by ~ df-frewn under a quantifier in a semiterm whose "
               "bound indices were shifted with ~ df-tbsh is the same as "
               "shifting after substituting.  Proved by structural induction "
               "with ~ stermind .",
               f"|- ( {ph} -> {TR(TB('A'), LS)} = {TB(TR('A'))} )", S.steps,
               ["A", "N", "S", "M"], GTB)


# Single substitution after simultaneous substitution.

T0 = "( K TSubst U )"
T1 = "( ( K + 1 ) TSubst ( TBSh ` U ) )"
PU = f"( {SF} /\\ U e. ( STerm ` M ) /\\ K e. NN0 )"


def tsbf():
    S = FSteps()
    c = gf.start(S, PU, [("sf", SF), ("uU", "U e. ( STerm ` M )"),
                         ("kK", "K e. NN0")])
    u0 = gf.tnn0(c, "U", "M", "uU", "u0")
    gfn = ap(c, "tsubstfn", [["kK", u0]])

    def val(ci):
        return ap(ci, "stermoptsubstcl", ["xi", "uU", "kK"], A="( S ` i )",
                  N="M")
    compf(c, T0, gfn, "S", "sf", "M", "( STerm ` M )", val)
    return thm("frewnxtsbf", "Substituting a semiterm with ` M ` bound "
               "variables with ~ df-tsubst in each term of a substitution of "
               "semiterms with ` M ` bound variables gives such a "
               "substitution.",
               f"|- ( {PU} -> {CO(T0, 'S')} : NN0 --> ( STerm ` M ) )",
               S.steps, ["S", "M", "U", "K"], ["i"])


def tbtsb():
    S = FSteps()
    ph = "( A e. ( STerm ` N ) /\\ U e. ( STerm ` N ) /\\ K e. NN0 )"
    base = termbase(S, ph, [("as", "A e. ( STerm ` N )"),
                            ("uU", "U e. ( STerm ` N )"), ("kK", "K e. NN0")])
    u0 = gf.tnn0(base, "U", "N", "uU", "u0")
    ap(base, "stermoptbshcl", ["uU"], key="tbu", A="U", N="N")
    tbu0 = gf.tnn0(base, TB("U"), "( N + 1 )", "tbu", "tbu0")
    ap(base, "peano2nn0", ["kK"], key="k1", N="K")
    P = ("eq", ("fv", T1, ("fv", "TBSh", "t")),
         ("fv", "TBSh", ("fv", T0, "t")))
    BA, BA1 = "( BVar ` a )", "( BVar ` ( a + 1 ) )"

    def bv(c):
        ap(c, "peano2nn0", ["a0"], key="a1", N="a")
        l1 = fv2(c, T1, ap(c, "tbshbvar", ["a0"], A="a"), TB(BA), BA1)
        c2 = c.ext("a = K")
        e = S.add("oveq1d", c2.get("cond"), f"( {c2.s} -> ( a + 1 ) = "
                  "( K + 1 ) )")
        x1 = fv2(c2, "BVar", e, "( a + 1 )", "( K + 1 )")
        x1 = fv2(c2, T1, x1, BA1, "( BVar ` ( K + 1 ) )")
        x2 = ap(c2, "tsubstbvar", [["k1", tbu0]], K="( K + 1 )", U=TB("U"))
        y1 = fv2(c2, "BVar", c2.get("cond"), "a", "K")
        y1 = fv2(c2, T0, y1, BA, "( BVar ` K )")
        y2 = ap(c2, "tsubstbvar", [["kK", u0]])
        y = fv2(c2, "TBSh", eqt(S, y1, y2), f"( {T0} ` {BA} )", "U")
        g1 = S.add("eqtr4d", f"{eqt(S, x1, x2)} {y}")
        c3 = c.ext("a =/= K")
        y1 = ap(c3, "tsubstbvarne", ["kK", u0, "a0"], A="a")
        y1 = S.add("mpd", f"{c3.get('cond')} {y1}")
        y1 = fv2(c3, "TBSh", y1, f"( {T0} ` {BA} )", BA)
        y2 = ap(c3, "tbshbvar", ["a0"], A="a")
        ac = S.add("nn0cnd", c3.get("a0"))
        kc = S.add("nn0cnd", c3.get("kK"))
        oc = S.a1(c3.s, "ax-1cn", "1 e. CC")
        ad = S.add("addcan2d", f"{ac} {kc} {oc}",
                   f"( {c3.s} -> ( ( a + 1 ) = ( K + 1 ) <-> a = K ) )")
        nb = S.add("necon3bid", ad, f"( {c3.s} -> ( ( a + 1 ) =/= ( K + 1 ) "
                   "<-> a =/= K ) )")
        ne = S.add("mpbird", f"{c3.get('cond')} {nb}")
        x = ap(c3, "tsubstbvarne", ["k1", tbu0, "a1"], K="( K + 1 )",
               U=TB("U"), A="( a + 1 )")
        x = S.add("mpd", f"{ne} {x}")
        g2 = S.add("eqtr4d", f"{x} {eqt(S, y1, y2)}")
        g = S.add("pm2.61dane", f"{g1} {g2}",
                  f"( {c.s} -> ( {T1} ` {BA1} ) = {TB(f'( {T0} ` {BA} )')} )")
        return S.add("eqtrd", f"{l1} {g}")

    def fv(c):
        FA = "( FVar ` a )"
        l1 = fv2(c, T1, ap(c, "tbshfvar", ["a0"], A="a"), TB(FA), FA)
        l2 = ap(c, "tsubstfvar", ["k1", tbu0, "a0"], K="( K + 1 )",
                U=TB("U"), A="a")
        r1 = fv2(c, "TBSh", ap(c, "tsubstfvar", ["kK", u0, "a0"], A="a"),
                 f"( {T0} ` {FA} )", FA)
        r2 = ap(c, "tbshfvar", ["a0"], A="a")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")

    def const(k, X):
        def f(c):
            l1 = fv2(c, T1, ap(c, f"tbsh{k}", []), TB(X), X)
            l2 = ap(c, f"tsubst{k}", [["k1", tbu0]], K="( K + 1 )",
                    U=TB("U"))
            r1 = fv2(c, "TBSh", ap(c, f"tsubst{k}", [["kK", u0]]),
                     f"( {T0} ` {X} )", X)
            r2 = ap(c, f"tbsh{k}", [])
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {eqt(S, r1, r2)}")
        return f

    def op(k, o):
        def f(c):
            X = f"( a {o} b )"
            l1 = fv2(c, T1, ap(c, f"tbsh{k}", [["a0", "b0"]], A="a", B="b"),
                     TB(X), f"( {TB('a')} {o} {TB('b')} )")
            s0, b0 = [], []
            for v in ("a", "b"):
                ap(c, "stermoptsubstcl", ["s" + v, "uU", "kK"], key="ts" + v,
                   A=v)
                s0.append(gf.tnn0(c, f"( {T0} ` {v} )", "N", "ts" + v,
                                  "s0" + v))
                ap(c, "stermoptbshcl", ["s" + v], key="tb" + v, A=v, N="N")
                b0.append(gf.tnn0(c, TB(v), "( N + 1 )", "tb" + v,
                                  "b0" + v))
            l2 = ap(c, f"tsubst{k}", [["k1", tbu0], b0], K="( K + 1 )",
                    U=TB("U"), A=TB("a"), B=TB("b"))
            l3 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( ( {T1} ` {TB('a')} ) {o} ( {T1} ` "
                       f"{TB('b')} ) ) = ( {TB(f'( {T0} ` a )')} {o} "
                       f"{TB(f'( {T0} ` b )')} ) )")
            r1 = ap(c, f"tsubst{k}", [["kK", u0], ["a0", "b0"]], A="a",
                    B="b")
            r1 = fv2(c, "TBSh", r1, f"( {T0} ` {X} )",
                     f"( ( {T0} ` a ) {o} ( {T0} ` b ) )")
            r2 = ap(c, f"tbsh{k}", [s0], A=f"( {T0} ` a )",
                    B=f"( {T0} ` b )")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {eqt(S, r1, r2)}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("pln", "+n"),
                 mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm("trewnxtbtsb", "Shifting the bound indices with ~ df-tbsh "
               "commutes with substitution ~ df-tsubst for the bound variable "
               "of index ` K ` in a semiterm, when the index and the "
               "substituted term are shifted too.  Proved by structural "
               "induction with ~ stermind .",
               f"|- ( {ph} -> ( {T1} ` {TB('A')} ) = "
               f"{TB(f'( {T0} ` A )')} )", S.steps, ["A", "N", "U", "K"], GTB)


def lifttsb():
    S = FSteps()
    c = gf.start(S, PU, [("sf", SF), ("uU", "U e. ( STerm ` M )"),
                         ("kK", "K e. NN0")])
    mlevel(S, c, "sf")
    ap(c, "stermoptbshcl", ["uU"], key="tbu", A="U", N="M")
    tbu0 = gf.tnn0(c, TB("U"), "( M + 1 )", "tbu", "tbu0")
    ap(c, "peano2nn0", ["kK"], key="k1", N="K")
    M1 = "( STerm ` ( M + 1 ) )"
    LS = L("S")
    ap(c, "frewnliftf", ["sf"], key="lf", S="S", M="M")
    ss = S.a1(c.s, "stermss", f"{M1} C_ NN0")
    ln = ap(c, "fss", ["lf", ss], F=LS, A="NN0", B=M1, C="NN0")
    tf = ap(c, "tsubstfn", [["k1", tbu0]], K="( K + 1 )", U=TB("U"))
    F = CO(T1, LS)
    fn = ap(c, "fnfco", [tf, ln], F=T1, A="NN0", G=LS, B="NN0")
    X = CO(T0, "S")
    ap(c, "frewnxtsbf", ["sf", "uU", "kK"], key="xf")
    frmv(c, X, "xf", "M", "xv")
    z = S.a1(c.s, "0nn0", "0 e. NN0")
    a = ap(c, "fvco3", ["lf", z], G=LS, A="NN0", B=M1, C="0", F=T1)
    b = fv2(c, T1, ap(c, "frewnlift0", ["sxS"], S="S", V="_V"),
            f"( {LS} ` 0 )", "( BVar ` 0 )")
    k1n = ap(c, "nn0p1nn", ["kK"], N="K")
    ne = S.add("necomd", ap(c, "nnne0", [k1n], A="( K + 1 )"))
    d = ap(c, "tsubstbvarne", ["k1", tbu0, z], K="( K + 1 )", U=TB("U"),
           A="0")
    d = S.add("mpd", f"{ne} {d}")
    f0 = eqt(S, a, b, d)

    def val(ci):
        i1 = ap(ci, "peano2nn0", ["i0"], N="i")
        a = ap(ci, "fvco3", ["lf", i1], G=LS, A="NN0", B=M1, C="( i + 1 )",
               F=T1)
        sfn = ap(ci, "ffn", ["sf"], F="S", A="NN0", B="( STerm ` M )")
        b = ap(ci, "frewnliftp1", [[sfn, "i0"]], S="S", K="i")
        b = fv2(ci, T1, b, f"( {LS} ` ( i + 1 ) )", TB("( S ` i )"))
        si = ap(ci, "ffvelcdm", ["sf", "i0"], F="S", A="NN0",
                B="( STerm ` M )", C="i")
        cm = ap(ci, "trewnxtbtsb", [si, "uU", "kK"], A="( S ` i )", N="M")
        r1 = ap(ci, "fvco3", ["xf", "i0"], G=X, A="NN0", B="( STerm ` M )",
                C="i", F="TBSh")
        r2 = ap(ci, "fvco3", ["sf", "i0"], G="S", A="NN0",
                B="( STerm ` M )", C="i", F=T0)
        r2 = fv2(ci, "TBSh", r2, f"( {X} ` i )", f"( {T0} ` ( S ` i ) )")
        return S.add("eqtr4d", f"{eqt(S, a, b, cm)} {eqt(S, r1, r2)}")
    e = lifteq(c, F, X, fn, f0, val)
    S.add("eqcomd", e)
    return thm("frewnxlifttsb", "The lift used by ~ df-frewn under a "
               "quantifier of a substitution followed by substitution "
               "~ df-tsubst at index ` K ` is the lift followed by "
               "substitution at index ` K + 1 ` of the shifted term.",
               f"|- ( {PU} -> {L(X)} = {F} )", S.steps, ["S", "M", "U", "K"],
               ["i"])


PH3 = f"( A e. ( STerm ` N ) /\\ {SF} /\\ ( U e. ( STerm ` M ) /\\ K e. NN0 ) )"


def tsbco():
    S = FSteps()
    KU = "( U e. ( STerm ` M ) /\\ K e. NN0 )"
    base = termbase(S, PH3, [("as", "A e. ( STerm ` N )"), ("sf", SF),
                             ("ku", KU)])
    base.put("uU", "U e. ( STerm ` M )", S.add("simpld", base.get("ku")))
    base.put("kK", "K e. NN0", S.add("simprd", base.get("ku")))
    mlevel(S, base, "sf")
    u0 = gf.tnn0(base, "U", "M", "uU", "u0")
    G = CO(T0, "S")
    ap(base, "frewnxtsbf", ["sf", "uU", "kK"], key="gf")
    frmv(base, G, "gf", "M", "gx")
    TG = f"( TRewn ` {G} )"
    P = ("eq", ("fv", T0, ("fv", "( TRewn ` S )", "t")), ("fv", TG, "t"))

    def bv(c):
        e = ap(c, "trewnbvar", ["sxS", "a0"], V="_V", A="a")
        l = fv2(c, T0, e, TR("( BVar ` a )"), "( S ` a )")
        r1 = ap(c, "trewnbvar", ["gx", "a0"], S=G, V="_V", A="a")
        r2 = ap(c, "fvco3", ["sf", "a0"], G="S", A="NN0", B="( STerm ` M )",
                C="a", F=T0)
        return S.add("eqtr4d", f"{l} {eqt(S, r1, r2)}")

    def fv(c):
        e = ap(c, "trewnfvar", ["sxS", "a0"], V="_V", A="a")
        l1 = fv2(c, T0, e, TR("( FVar ` a )"), "( FVar ` a )")
        l2 = ap(c, "tsubstfvar", ["kK", u0, "a0"], A="a")
        r = ap(c, "trewnfvar", ["gx", "a0"], S=G, V="_V", A="a")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")

    def const(k, X):
        def f(c):
            l1 = fv2(c, T0, ap(c, f"trewn{k}", ["sxS"], V="_V"), TR(X), X)
            l2 = ap(c, f"tsubst{k}", [["kK", u0]])
            r = ap(c, f"trewn{k}", ["gx"], S=G, V="_V")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return f

    def op(k, o):
        def f(c):
            X = f"( a {o} b )"
            e = ap(c, f"trewn{k}", ["sxS", "a0", "b0"], V="_V", A="a", B="b")
            l1 = fv2(c, T0, e, TR(X), f"( {TR('a')} {o} {TR('b')} )")
            t0 = []
            for v in ("a", "b"):
                ap(c, "trewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="N",
                   S="S", M="M")
                t0.append(gf.tnn0(c, TR(v), "M", "tc" + v, "t0" + v))
            l2 = ap(c, f"tsubst{k}", [["kK", u0], t0], A=TR("a"), B=TR("b"))
            l3 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( ( {T0} ` {TR('a')} ) {o} ( {T0} ` "
                       f"{TR('b')} ) ) = ( {TR('a', G)} {o} {TR('b', G)} ) )")
            r = ap(c, f"trewn{k}", ["gx", "a0", "b0"], S=G, V="_V", A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("pln", "+n"),
                 mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm("trewnxtsbco", "Substitution ~ df-tsubst after simultaneous "
               "substitution ~ df-trewn in a semiterm is the simultaneous "
               "substitution of the substituted terms.  Proved by structural "
               "induction with ~ stermind .",
               f"|- ( {PH3} -> ( {T0} ` {TR('A')} ) = {TR('A', G)} )",
               S.steps, ["A", "N", "S", "M", "U", "K"], GTB)


def fsbco():
    S = FSteps()
    KU = "( U e. ( STerm ` M ) /\\ K e. NN0 )"
    ph = f"( A e. ( SForm ` N ) /\\ {SF} /\\ {KU} )"
    base = gf.start(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF),
                            ("ku", KU)])
    base.put("uU", "U e. ( STerm ` M )", S.add("simpld", base.get("ku")))
    base.put("kK", "K e. NN0", S.add("simprd", base.get("ku")))
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    mlevel(S, base, "sf")
    inmap(S, base, "sf", "S", key="sM")
    GT = ("ov", ("ov", "q", "TSubst", "v"), "o.", "w")
    P = ("ral", "z", "NN0", ("ral", "w", SMAP("z"), ("ral", "q", "NN0",
         ("ral", "v", ("fv", "STerm", "z"),
          ("eq", ("ov", "q", ("fv", "FSubst", ("fv", ("fv", "FRewn", "y"),
                                               "w")), "v"),
           ("fv", ("fv", "FRewn", "y"), GT))))))
    I = gf.Ind(S, P)
    G = gf.R(GT)
    TQ = "( q TSubst v )"

    def FSq(x):
        return f"( q ( FSubst ` {x} ) v )"

    def pre(d):
        fpre(d)
        gf.tnn0(d, "v", "z", "m_v", "v0")
        if not d.has("gf"):
            ap(d, "frewnxtsbf", ["fw", "m_v", "m_q"], key="gf", S="w", M="z",
               U="v", K="q")
            inmap(S, d, "gf", G, M="z", key="mG")
            ap(d, "frewnlemmap", ["mG"], key="nG", S=G, M="z")

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            pre(d)
            t0, s0, r0, eqs = [], [], [], []
            for v in ("a", "b"):
                ap(d, "trewncl", ["s" + v, "fw"], key="tc" + v, A=v, N="n",
                   S="w", M="z")
                t0.append(gf.tnn0(d, TR(v, "w"), "z", "tc" + v, "t0" + v))
                ap(d, "stermoptsubstcl", ["tc" + v, "m_v", "m_q"],
                   key="ts" + v, A=TR(v, "w"), N="z", U="v", K="q")
                s0.append(gf.tnn0(d, f"( {TQ} ` {TR(v, 'w')} )", "z",
                                  "ts" + v, "s0" + v))
                ap(d, "trewncl", ["s" + v, "gf"], key="rc" + v, A=v, N="n",
                   S=G, M="z")
                r0.append(gf.tnn0(d, TR(v, G), "z", "rc" + v, "r0" + v))
                eqs.append(ap(d, "trewnxtsbco", ["s" + v, "fw",
                                                 ["m_v", "m_q"]],
                              A=v, N="n", S="w", M="z", U="v", K="q"))
            Y = f"( {TR('a', 'w')} {o} {TR('b', 'w')} )"
            l1 = ap(d, f"frewn{k}", ["nw", ["a0", "b0"], t0], S="w", A="a",
                    B="b")
            l1 = gf.opcong(d, "q", FR(X, "w"), "v", l1, Y)
            l2 = ap(d, f"fsubst{k}", [["m_q", "v0"], t0, s0], K="q", U="v",
                    A=TR("a", "w"), B=TR("b", "w"))
            l3 = S.add("oveq12d", " ".join(eqs),
                       f"( {d.s} -> ( ( {TQ} ` {TR('a', 'w')} ) {o} ( {TQ} "
                       f"` {TR('b', 'w')} ) ) = ( {TR('a', G)} {o} "
                       f"{TR('b', G)} ) )")
            r = ap(d, f"frewn{k}", ["nG", ["a0", "b0"], r0], S=G, A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")
        return gf.intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            pre(d)
            l1 = gf.opcong(d, "q", FR(X, "w"), "v",
                           ap(d, f"frewn{k}", ["nw"], S="w"), X)
            l2 = ap(d, f"fsubst{k}", [["m_q", "v0"]], K="q", U="v")
            r = ap(d, f"frewn{k}", ["nG"], S=G)
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return gf.intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            pre(d)
            x0, s0, y0, ih = [], [], [], []
            for v in ("a", "b"):
                ap(d, "frewncl", ["f" + v, "fw"], key="x" + v, A=v, N="n",
                   S="w", M="z")
                x0.append(gf.fnn0(d, FR(v, "w"), "z", "x" + v, "x0" + v))
                ap(d, "sformopsubstcl", ["x" + v, "m_v", "m_q"],
                   key="fs" + v, A=FR(v, "w"), N="z", U="v", K="q")
                s0.append(gf.fnn0(d, FSq(FR(v, "w")), "z", "fs" + v,
                                  "s0" + v))
                ap(d, "frewncl", ["f" + v, "gf"], key="y" + v, A=v, N="n",
                   S=G, M="z")
                y0.append(gf.fnn0(d, FR(v, G), "z", "y" + v, "y0" + v))
                u = gf.use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "w", "m_w").ral("q", "m_q").ral("v", "m_v")
                ih.append(u.st)
            Y = f"( {FR('a', 'w')} {o} {FR('b', 'w')} )"
            l1 = ap(d, f"frewn{k}", ["nw", ["a0", "b0"], x0], S="w", A="a",
                    B="b")
            l1 = gf.opcong(d, "q", FR(X, "w"), "v", l1, Y)
            l2 = ap(d, f"fsubst{k}", [["m_q", "v0"], x0, s0], K="q", U="v",
                    A=FR("a", "w"), B=FR("b", "w"))
            l3 = S.add("oveq12d", " ".join(ih),
                       f"( {d.s} -> ( {FSq(FR('a', 'w'))} {o} "
                       f"{FSq(FR('b', 'w'))} ) = ( {FR('a', G)} {o} "
                       f"{FR('b', G)} ) )")
            r = ap(d, f"frewn{k}", ["nG", ["a0", "b0"], y0], S=G, A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")
        return gf.intro(c, I.px("n", X), body)

    def quant(c, k, qt, sk):
        X = f"( {qt} ` a )"
        N1 = "( n + 1 )"
        Z1 = "( z + 1 )"

        def body(d):
            pre(d)
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            ap(d, "peano2nn0", ["m_q"], key="q1", N="q")
            ap(d, "frewnliftel", ["m_w"], key="lw", S="w", M="z")
            lf = ap(d, "frewnliftf", ["fw"], S="w", M="z")
            Y = FR("a", L("w"))
            ap(d, "frewncl", ["fa", lf], key="ya", A="a", N=N1, S=L("w"),
               M=Z1)
            y0 = gf.fnn0(d, Y, Z1, "ya", "y0")
            ap(d, "stermoptbshcl", ["m_v"], key="bv", A="v", N="z")
            gf.tnn0(d, TB("v"), Z1, "bv", "bv0")
            FY = f"( ( q + 1 ) ( FSubst ` {Y} ) {TB('v')} )"
            ap(d, "sformopsubstcl", ["ya", "bv", "q1"], key="fy", A=Y, N=Z1,
               U=TB("v"), K="( q + 1 )")
            fy0 = gf.fnn0(d, FY, Z1, "fy", "fy0")
            u = gf.use(d, I.px(N1, "a"), "pa").ral(Z1, "z1").ral(
                L("w"), "lw").ral("( q + 1 )", "q1").ral(TB("v"), "bv")
            ll = ap(d, "frewnxlifttsb", ["fw", "m_v", "m_q"], S="w", M="z",
                    U="v", K="q")
            G1 = CO(f"( ( q + 1 ) TSubst {TB('v')} )", L("w"))
            t = ("fv", ("fv", "FRewn", "a"), G1)
            ih2 = S.cong(d.s, t, {G1: (L(G), S.add("eqcomd", ll))})[1]
            ih = S.add("eqtrd", f"{u.st} {ih2}")
            lg = ap(d, "frewnliftf", ["gf"], S=G, M="z")
            ap(d, "frewncl", ["fa", lg], key="yg", A="a", N=N1, S=L(G),
               M=Z1)
            yg0 = gf.fnn0(d, FR("a", L(G)), Z1, "yg", "yg0")
            l1 = ap(d, f"frewn{k}", ["nw", "a0", y0], S="w", A="a")
            l1 = gf.opcong(d, "q", FR(X, "w"), "v", l1, f"( {qt} ` {Y} )")
            l2 = ap(d, f"fsubst{k}", [["m_q", "v0"], y0, fy0], K="q",
                    U="v", A=Y)
            l3 = fv2(d, qt, ih, FY, FR("a", L(G)))
            r = ap(d, f"frewn{k}", ["nG", "a0", yg0], S=G, A="a")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")
        return gf.intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    gf.Inst(base, I.px("N", "A"), st).ral("M", "m").ral("S", "sM").ral(
        "K", "kK").ral("U", "uU")
    return thm("frewnxfsbco", "Substitution ~ df-fsubst for the bound "
               "variable of index ` K ` after simultaneous substitution "
               "~ df-frewn in a semiformula is the simultaneous substitution "
               "of the terms with ~ df-tsubst applied.  Proved by structural "
               "induction with ~ sformind , using ~ frewnxlifttsb under "
               "quantifiers.",
               f"|- ( {ph} -> ( K ( FSubst ` {FR('A', 'S')} ) U ) = "
               f"{FR('A', CO(T0, 'S'))} )", S.steps,
               ["A", "N", "S", "M", "U", "K"], gf.BV + ["q", "r"])


SF0 = "S : NN0 --> ( STerm ` 0 )"


def frewnxinst():
    S = FSteps()
    ph = f"( A e. ( SForm ` N ) /\\ {SF0} /\\ W e. ( STerm ` 0 ) )"
    c = gf.start(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF0),
                         ("wW", "W e. ( STerm ` 0 )")])
    Z1 = "( 0 + 1 )"
    M1 = f"( STerm ` {Z1} )"
    LS = L("S")
    c.put("z0", "0 e. NN0", S.a1(c.s, "0nn0", "0 e. NN0"))
    w0 = gf.tnn0(c, "W", "0", "wW", "w0")
    ap(c, "frewnliftf", ["sf"], key="lf", S="S", M="0")
    ap(c, "peano2nn0", ["z0"], key="z1", N="0")
    ap(c, "eqthnpstm", ["wW", "z1"], key="w1", A="W", N=Z1)
    h = ap(c, "frewnxfsbco", ["fA", "lf", ["w1", "z0"]], S=LS, M=Z1, U="W",
           K="0")
    TW = "( 0 TSubst W )"
    F = CO(TW, LS)
    ss = S.a1(c.s, "stermss", f"{M1} C_ NN0")
    ln = ap(c, "fss", ["lf", ss], F=LS, A="NN0", B=M1, C="NN0")
    tf = ap(c, "tsubstfn", [["z0", w0]], K="0", U="W")
    fn = ap(c, "fnfco", [tf, ln], F=TW, A="NN0", G=LS, B="NN0")
    frmv(c, "S", "sf", "0", "sx")
    a = ap(c, "fvco3", ["lf", "z0"], G=LS, A="NN0", B=M1, C="0", F=TW)
    b = fv2(c, TW, ap(c, "frewnlift0", ["sx"], S="S", V="_V"),
            f"( {LS} ` 0 )", "( BVar ` 0 )")
    d = ap(c, "tsubstbvar", [["z0", w0]], K="0", U="W")
    f0 = eqt(S, a, b, d)
    ci = c.ext("i e. NN0")
    ci.put("i0", "i e. NN0", ci.get("cond"))
    i1 = ap(ci, "peano2nn0", ["i0"], N="i")
    a = ap(ci, "fvco3", ["lf", i1], G=LS, A="NN0", B=M1, C="( i + 1 )",
           F=TW)
    sfn = ap(ci, "ffn", ["sf"], F="S", A="NN0", B="( STerm ` 0 )")
    b = ap(ci, "frewnliftp1", [[sfn, "i0"]], S="S", K="i")
    b = fv2(ci, TW, b, f"( {LS} ` ( i + 1 ) )", TB("( S ` i )"))
    si = ap(ci, "ffvelcdm", ["sf", "i0"], key="si", F="S", A="NN0",
            B="( STerm ` 0 )", C="i")
    e1 = ap(ci, "eqthnptbsh", ["si"], A="( S ` i )")
    e1 = fv2(ci, TW, e1, TB("( S ` i )"), "( S ` i )")
    e2 = ap(ci, "eqthnptsb", ["si", w0, "z0"], A="( S ` i )", U="W", K="0")
    v = eqt(S, a, b, e1, e2)
    al = S.add("ralrimiva", v, f"( {c.s} -> A. i e. NN0 ( {F} ` ( i + 1 ) ) "
               "= ( S ` i ) )")
    j1 = S.add("3jca", f"{fn} {c.get('wW')} {c.get('sx')}")
    j = S.add("jca", f"{j1} {S.add('jca', f'{f0} {al}')}")
    e = ap(c, "frewnxconsneq", [j], F=F, A="W", V="( STerm ` 0 )", B="S",
           W="_V")
    t = ("fv", ("fv", "FRewn", "A"), F)
    cg = S.cong(c.s, t, {F: ("( W Consn S )", e)})[1]
    S.add("eqtrd", f"{h} {cg}")
    return thm("frewnxinst", "Instantiating the bound variable of index "
               "zero with a closed term ` W ` after substituting closed "
               "terms with the lifted substitution of ~ df-frewn is the "
               "simultaneous substitution of the extended assignment "
               "` ( W Consn S ) ` of ~ df-consn .  Used for the quantifier "
               "rules.",
               f"|- ( {ph} -> ( 0 ( FSubst ` {FR('A', LS)} ) W ) = "
               f"{FR('A', '( W Consn S )')} )", S.steps,
               ["A", "N", "S", "W"], ["i"])


PART2 = [R_(trewnxtbsh()), R_(trewnxlift()), R_(tsbf()), R_(tbtsb()),
         R_(lifttsb()), R_(tsbco()), R_(fsbco()), R_(frewnxinst())]

# Composition of simultaneous substitutions.

SR = "R : NN0 --> ( STerm ` L )"
TRR = "( TRewn ` R )"
GC = CO(TRR, "S")


def cof():
    S = FSteps()
    ph = f"( {SF} /\\ {SR} )"
    c = gf.start(S, ph, [("sf", SF), ("rf", SR)])
    frmv(c, "R", "rf", "L", "rx")
    gfn = ap(c, "trewnfn", ["rx"], S="R", V="_V")

    def val(ci):
        return ap(ci, "trewncl", ["xi", "rf"], A="( S ` i )", N="M", S="R",
                  M="L")
    compf(c, TRR, gfn, "S", "sf", "M", "( STerm ` L )", val)
    return thm("trewnxcof", "Substituting with ~ df-trewn semiterms with "
               "` L ` bound variables in each term of a substitution of "
               "semiterms gives a substitution of semiterms with ` L ` bound "
               "variables.",
               f"|- ( {ph} -> {GC} : NN0 --> ( STerm ` L ) )", S.steps,
               ["S", "M", "R", "L"], ["i"])


def trewnxco():
    S = FSteps()
    ph = f"( A e. ( STerm ` N ) /\\ {SF} /\\ {SR} )"
    base = termbase(S, ph, [("as", "A e. ( STerm ` N )"), ("sf", SF),
                            ("rf", SR)])
    mlevel(S, base, "sf")
    frmv(base, "R", "rf", "L", "rx")
    ap(base, "trewnxcof", ["sf", "rf"], key="gf")
    frmv(base, GC, "gf", "L", "gx")
    TG = f"( TRewn ` {GC} )"
    P = ("eq", ("fv", TRR, ("fv", "( TRewn ` S )", "t")), ("fv", TG, "t"))

    def bv(c):
        e = ap(c, "trewnbvar", ["sxS", "a0"], V="_V", A="a")
        l = fv2(c, TRR, e, TR("( BVar ` a )"), "( S ` a )")
        r1 = ap(c, "trewnbvar", ["gx", "a0"], S=GC, V="_V", A="a")
        r2 = ap(c, "fvco3", ["sf", "a0"], G="S", A="NN0", B="( STerm ` M )",
                C="a", F=TRR)
        return S.add("eqtr4d", f"{l} {eqt(S, r1, r2)}")

    def fv(c):
        e = ap(c, "trewnfvar", ["sxS", "a0"], V="_V", A="a")
        l1 = fv2(c, TRR, e, TR("( FVar ` a )"), "( FVar ` a )")
        l2 = ap(c, "trewnfvar", ["rx", "a0"], S="R", V="_V", A="a")
        r = ap(c, "trewnfvar", ["gx", "a0"], S=GC, V="_V", A="a")
        return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")

    def const(k, X):
        def f(c):
            l1 = fv2(c, TRR, ap(c, f"trewn{k}", ["sxS"], V="_V"), TR(X), X)
            l2 = ap(c, f"trewn{k}", ["rx"], S="R", V="_V")
            r = ap(c, f"trewn{k}", ["gx"], S=GC, V="_V")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return f

    def op(k, o):
        def f(c):
            X = f"( a {o} b )"
            e = ap(c, f"trewn{k}", ["sxS", "a0", "b0"], V="_V", A="a", B="b")
            l1 = fv2(c, TRR, e, TR(X), f"( {TR('a')} {o} {TR('b')} )")
            t0 = []
            for v in ("a", "b"):
                ap(c, "trewncl", ["s" + v, "sf"], key="tc" + v, A=v, N="N",
                   S="S", M="M")
                t0.append(gf.tnn0(c, TR(v), "M", "tc" + v, "t0" + v))
            l2 = ap(c, f"trewn{k}", ["rx"] + t0, S="R", V="_V", A=TR("a"),
                    B=TR("b"))
            l3 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( {TR(TR('a'), 'R')} {o} "
                       f"{TR(TR('b'), 'R')} ) = ( {TR('a', GC)} {o} "
                       f"{TR('b', GC)} ) )")
            r = ap(c, f"trewn{k}", ["gx", "a0", "b0"], S=GC, V="_V", A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("pln", "+n"),
                 mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm("trewnxco", "Composition of simultaneous substitutions "
               "~ df-trewn in a semiterm: substituting with ` R ` after "
               "substituting with ` S ` is substituting with the terms of "
               "` S ` substituted with ` R ` .  Proved by structural "
               "induction with ~ stermind .",
               f"|- ( {ph} -> {TR(TR('A'), 'R')} = {TR('A', GC)} )", S.steps,
               ["A", "N", "S", "M", "R", "L"], GTB)


def liftco():
    S = FSteps()
    ph = f"( {SF} /\\ {SR} )"
    c = gf.start(S, ph, [("sf", SF), ("rf", SR)])
    mlevel(S, c, "sf")
    frmv(c, "R", "rf", "L", "rx")
    M1 = "( STerm ` ( M + 1 ) )"
    LS, LR = L("S"), L("R")
    TLR = f"( TRewn ` {LR} )"
    ap(c, "frewnliftf", ["sf"], key="lf", S="S", M="M")
    ap(c, "frewnliftf", ["rf"], key="lrf", S="R", M="L")
    frmv(c, LR, "lrf", "( L + 1 )", "lrx")
    ss = S.a1(c.s, "stermss", f"{M1} C_ NN0")
    ln = ap(c, "fss", ["lf", ss], F=LS, A="NN0", B=M1, C="NN0")
    tf = ap(c, "trewnfn", ["lrx"], S=LR, V="_V")
    F = CO(TLR, LS)
    fn = ap(c, "fnfco", [tf, ln], F=TLR, A="NN0", G=LS, B="NN0")
    ap(c, "trewnxcof", ["sf", "rf"], key="xf")
    frmv(c, GC, "xf", "L", "xv")
    z = S.a1(c.s, "0nn0", "0 e. NN0")
    a = ap(c, "fvco3", ["lf", z], G=LS, A="NN0", B=M1, C="0", F=TLR)
    b = fv2(c, TLR, ap(c, "frewnlift0", ["sxS"], S="S", V="_V"),
            f"( {LS} ` 0 )", "( BVar ` 0 )")
    d = ap(c, "trewnbvar", ["lrx", z], S=LR, V="_V", A="0")
    e = ap(c, "frewnlift0", ["rx"], S="R", V="_V")
    f0 = eqt(S, a, b, d, e)

    def val(ci):
        i1 = ap(ci, "peano2nn0", ["i0"], N="i")
        a = ap(ci, "fvco3", ["lf", i1], G=LS, A="NN0", B=M1, C="( i + 1 )",
               F=TLR)
        sfn = ap(ci, "ffn", ["sf"], F="S", A="NN0", B="( STerm ` M )")
        b = ap(ci, "frewnliftp1", [[sfn, "i0"]], S="S", K="i")
        b = fv2(ci, TLR, b, f"( {LS} ` ( i + 1 ) )", TB("( S ` i )"))
        si = ap(ci, "ffvelcdm", ["sf", "i0"], F="S", A="NN0",
                B="( STerm ` M )", C="i")
        cm = ap(ci, "trewnxlift", [si, "rf"], A="( S ` i )", N="M", S="R",
                M="L")
        r1 = ap(ci, "fvco3", ["xf", "i0"], G=GC, A="NN0", B="( STerm ` L )",
                C="i", F="TBSh")
        r2 = ap(ci, "fvco3", ["sf", "i0"], G="S", A="NN0",
                B="( STerm ` M )", C="i", F=TRR)
        r2 = fv2(ci, "TBSh", r2, f"( {GC} ` i )", f"( {TRR} ` ( S ` i ) )")
        return S.add("eqtr4d", f"{eqt(S, a, b, cm)} {eqt(S, r1, r2)}")
    e = lifteq(c, F, GC, fn, f0, val)
    S.add("eqcomd", e)
    return thm("frewnxliftco", "The lift used by ~ df-frewn under a "
               "quantifier of a composite substitution is the composite of "
               "the lifts, by ~ trewnxlift .",
               f"|- ( {ph} -> {L(GC)} = {F} )", S.steps,
               ["S", "M", "R", "L"], ["i"])


def frewnxco():
    S = FSteps()
    ph = f"( A e. ( SForm ` N ) /\\ {SF} /\\ {SR} )"
    base = gf.start(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF),
                            ("rf", SR)])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    mlevel(S, base, "sf")
    inmap(S, base, "sf", "S", key="sM")
    z = S.a1(base.s, "0nn0", "0 e. NN0")
    r0 = ap(base, "ffvelcdm", ["rf", z], F="R", A="NN0",
            B="( STerm ` L )", C="0")
    ap(base, "stermdm", [r0], key="l", A="( R ` 0 )", N="L")
    inmap(S, base, "rf", "R", M="L", key="rM")
    GT = ("ov", ("fv", "TRewn", "v"), "o.", "w")
    P = ("ral", "z", "NN0", ("ral", "w", SMAP("z"), ("ral", "q", "NN0",
         ("ral", "v", SMAP("q"),
          ("eq", ("fv", ("fv", "FRewn", ("fv", ("fv", "FRewn", "y"), "w")),
                  "v"),
           ("fv", ("fv", "FRewn", "y"), GT))))))
    I = gf.Ind(S, P)
    G = gf.R(GT)

    def pre(d):
        fpre(d)
        if not d.has("gf"):
            ap(d, "elmapi", ["m_v"], key="fv", A="v", B="( STerm ` q )",
               C="NN0")
            ap(d, "frewnlemmap", ["m_v"], key="nv", S="v", M="q")
            ap(d, "trewnxcof", ["fw", "fv"], key="gf", S="w", M="z", R="v",
               L="q")
            inmap(S, d, "gf", G, M="q", key="mG")
            ap(d, "frewnlemmap", ["mG"], key="nG", S=G, M="q")

    def lcong(d, X, new, step):
        return S.cong(d.s, ("fv", ("fv", "FRewn", X), "v"),
                      {X: (new, step)})[1]

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            pre(d)
            t0, tt0, r0, eqs = [], [], [], []
            for v in ("a", "b"):
                ap(d, "trewncl", ["s" + v, "fw"], key="tc" + v, A=v, N="n",
                   S="w", M="z")
                t0.append(gf.tnn0(d, TR(v, "w"), "z", "tc" + v, "t0" + v))
                ap(d, "trewncl", ["tc" + v, "fv"], key="tt" + v,
                   A=TR(v, "w"), N="z", S="v", M="q")
                tt0.append(gf.tnn0(d, TR(TR(v, "w"), "v"), "q", "tt" + v,
                                   "tt0" + v))
                ap(d, "trewncl", ["s" + v, "gf"], key="rc" + v, A=v, N="n",
                   S=G, M="q")
                r0.append(gf.tnn0(d, TR(v, G), "q", "rc" + v, "r0" + v))
                eqs.append(ap(d, "trewnxco", ["s" + v, "fw", "fv"], A=v,
                              N="n", S="w", M="z", R="v", L="q"))
            Y = f"( {TR('a', 'w')} {o} {TR('b', 'w')} )"
            l1 = ap(d, f"frewn{k}", ["nw", ["a0", "b0"], t0], S="w", A="a",
                    B="b")
            l1 = lcong(d, FR(X, "w"), Y, l1)
            l2 = ap(d, f"frewn{k}", ["nv", t0, tt0], S="v", A=TR("a", "w"),
                    B=TR("b", "w"))
            l3 = S.add("oveq12d", " ".join(eqs),
                       f"( {d.s} -> ( {TR(TR('a', 'w'), 'v')} {o} "
                       f"{TR(TR('b', 'w'), 'v')} ) = ( {TR('a', G)} {o} "
                       f"{TR('b', G)} ) )")
            r = ap(d, f"frewn{k}", ["nG", ["a0", "b0"], r0], S=G, A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")
        return gf.intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            pre(d)
            l1 = lcong(d, FR(X, "w"), X, ap(d, f"frewn{k}", ["nw"], S="w"))
            l2 = ap(d, f"frewn{k}", ["nv"], S="v")
            r = ap(d, f"frewn{k}", ["nG"], S=G)
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return gf.intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            pre(d)
            x0, xx0, y0, ih = [], [], [], []
            for v in ("a", "b"):
                ap(d, "frewncl", ["f" + v, "fw"], key="x" + v, A=v, N="n",
                   S="w", M="z")
                x0.append(gf.fnn0(d, FR(v, "w"), "z", "x" + v, "x0" + v))
                ap(d, "frewncl", ["x" + v, "fv"], key="xx" + v,
                   A=FR(v, "w"), N="z", S="v", M="q")
                xx0.append(gf.fnn0(d, FR(FR(v, "w"), "v"), "q", "xx" + v,
                                   "xx0" + v))
                ap(d, "frewncl", ["f" + v, "gf"], key="y" + v, A=v, N="n",
                   S=G, M="q")
                y0.append(gf.fnn0(d, FR(v, G), "q", "y" + v, "y0" + v))
                u = gf.use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "w", "m_w").ral("q", "m_q").ral("v", "m_v")
                ih.append(u.st)
            Y = f"( {FR('a', 'w')} {o} {FR('b', 'w')} )"
            l1 = ap(d, f"frewn{k}", ["nw", ["a0", "b0"], x0], S="w", A="a",
                    B="b")
            l1 = lcong(d, FR(X, "w"), Y, l1)
            l2 = ap(d, f"frewn{k}", ["nv", x0, xx0], S="v", A=FR("a", "w"),
                    B=FR("b", "w"))
            l3 = S.add("oveq12d", " ".join(ih),
                       f"( {d.s} -> ( {FR(FR('a', 'w'), 'v')} {o} "
                       f"{FR(FR('b', 'w'), 'v')} ) = ( {FR('a', G)} {o} "
                       f"{FR('b', G)} ) )")
            r = ap(d, f"frewn{k}", ["nG", ["a0", "b0"], y0], S=G, A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")
        return gf.intro(c, I.px("n", X), body)

    def quant(c, k, qt, sk):
        X = f"( {qt} ` a )"
        N1, Z1, Q1 = "( n + 1 )", "( z + 1 )", "( q + 1 )"

        def body(d):
            pre(d)
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            ap(d, "peano2nn0", ["m_q"], key="q1", N="q")
            ap(d, "frewnliftel", ["m_w"], key="lw", S="w", M="z")
            ap(d, "frewnliftel", ["m_v"], key="lv", S="v", M="q")
            lfw = ap(d, "frewnliftf", ["fw"], S="w", M="z")
            lfv = ap(d, "frewnliftf", ["fv"], S="v", M="q")
            Y = FR("a", L("w"))
            ap(d, "frewncl", ["fa", lfw], key="ya", A="a", N=N1, S=L("w"),
               M=Z1)
            y0 = gf.fnn0(d, Y, Z1, "ya", "y0")
            YY = FR(Y, L("v"))
            ap(d, "frewncl", ["ya", lfv], key="yy", A=Y, N=Z1, S=L("v"),
               M=Q1)
            yy0 = gf.fnn0(d, YY, Q1, "yy", "yy0")
            u = gf.use(d, I.px(N1, "a"), "pa").ral(Z1, "z1").ral(
                L("w"), "lw").ral(Q1, "q1").ral(L("v"), "lv")
            ll = ap(d, "frewnxliftco", ["fw", "fv"], S="w", M="z", R="v",
                    L="q")
            G1 = CO(f"( TRewn ` {L('v')} )", L("w"))
            t = ("fv", ("fv", "FRewn", "a"), G1)
            ih2 = S.cong(d.s, t, {G1: (L(G), S.add("eqcomd", ll))})[1]
            ih = S.add("eqtrd", f"{u.st} {ih2}")
            lg = ap(d, "frewnliftf", ["gf"], S=G, M="q")
            ap(d, "frewncl", ["fa", lg], key="yg", A="a", N=N1, S=L(G),
               M=Q1)
            yg0 = gf.fnn0(d, FR("a", L(G)), Q1, "yg", "yg0")
            l1 = ap(d, f"frewn{k}", ["nw", "a0", y0], S="w", A="a")
            l1 = lcong(d, FR(X, "w"), f"( {qt} ` {Y} )", l1)
            l2 = ap(d, f"frewn{k}", ["nv", y0, yy0], S="v", A=Y)
            l3 = fv2(d, qt, ih, YY, FR("a", L(G)))
            r = ap(d, f"frewn{k}", ["nG", "a0", yg0], S=G, A="a")
            return S.add("eqtr4d", f"{eqt(S, l1, l2, l3)} {r}")
        return gf.intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    gf.Inst(base, I.px("N", "A"), st).ral("M", "m").ral("S", "sM").ral(
        "L", "l").ral("R", "rM")
    return thm("frewnxco", "Composition of simultaneous substitutions "
               "~ df-frewn in a semiformula: substituting with ` R ` after "
               "substituting with ` S ` is substituting with the terms of "
               "` S ` substituted with ` R ` .  Proved by structural "
               "induction with ~ sformind , using ~ frewnxliftco under "
               "quantifiers.",
               f"|- ( {ph} -> {FR(FR('A', 'S'), 'R')} = {FR('A', GC)} )",
               S.steps, ["A", "N", "S", "M", "R", "L"], gf.BV + ["q", "r"])


PART3 = [R_(cof()), R_(trewnxco()), R_(liftco()), R_(frewnxco())]

# Single substitution as a simultaneous substitution.

_R0 = gf.R


def _R(t):
    """Renders trees, also maps-to and conditional operators."""
    if isinstance(t, tuple) and t[0] == "mpt":
        return f"( {t[1]} e. {_R(t[2])} |-> {_R(t[3])} )"
    if isinstance(t, tuple) and t[0] == "if":
        return f"if ( {_R(t[1])} , {_R(t[2])} , {_R(t[3])} )"
    return _R0(t)


gf.R = _R


class MSteps(FSteps):
    """Steps whose congruence also handles maps-to and conditionals."""

    def cong(self, ctx, t, m):
        if isinstance(t, tuple) and t[0] == "mpt":
            b, s = self.cong(ctx, t[3], m)
            if s is None:
                return t, None
            new = ("mpt", t[1], t[2], b)
            return new, self.add("mpteq2dv", s, self.eqf(ctx, t, new))
        if isinstance(t, tuple) and t[0] == "if":
            res = [self.cong(ctx, p, m) for p in t[1:]]
            if all(s is None for _, s in res):
                return t, None
            new = ("if",) + tuple(x for x, _ in res)
            names = [s if s is not None else self.refl(ctx, o)
                     for o, (_, s) in zip(t[1:], res)]
            return new, self.add("ifbieq12d", " ".join(names),
                                 self.eqf(ctx, t, new))
        return super().cong(ctx, t, m)


def UPD(K, U, k="k"):
    return ("mpt", k, "NN0", ("if", ("eq", k, K), U, ("fv", "BVar", k)))


UK = gf.R(UPD("K", "U"))


def updval(c, K, U, X, xk, xn, k="k"):
    """Step ` ( c -> ( UPD ` X ) = if ( X = K , U , ( BVar ` X ) ) ) ` from
    facts ` xk ` : ` X e. NN0 ` and ` xn ` : ` if ( ... ) e. NN0 ` ."""
    S = c.S
    T = UPD(K, U, k)
    new, h = S.eqv(k, X, T[3])
    d = S.add("eqid", "", f"{gf.R(T)} = {gf.R(T)}")
    return S.add("fvmptd3", f"{d} {h} {c.get(xk) if c.has(xk) else xk} "
                 f"{c.get(xn) if c.has(xn) else xn}",
                 f"( {c.s} -> ( {gf.R(T)} ` {X} ) = {gf.R(new)} )")


def ifnn0(c, X, K, U, uk, xk):
    """Step ` ( c -> if ( X = K , U , ( BVar ` X ) ) e. NN0 ) ` ."""
    b = ap(c, "tcbvarcl", [xk], A=X)
    u = c.get(uk) if c.has(uk) else uk
    return c.S.add("ifcld", f"{u} {b}", f"( {c.s} -> if ( {X} = {K} , {U} "
                   f", ( BVar ` {X} ) ) e. NN0 )")


def updmap():
    S = MSteps()
    ph = "U e. NN0"
    c = gf.start(S, ph, [("u0", ph)])
    ck = c.ext("k e. NN0")
    ck.put("k0", "k e. NN0", ck.get("cond"))
    b = ap(ck, "tcbvarcl", ["k0"], A="k")
    i = S.add("ifcld", f"{ck.get('u0')} {b}",
              f"( {ck.s} -> if ( k = K , U , ( BVar ` k ) ) e. NN0 )")
    d = S.add("eqid", "", f"{UK} = {UK}")
    f = S.add("fmptd", f"{i} {d}", f"( {ph} -> {UK} : NN0 --> NN0 )")
    nx = S.add("nn0ex", "")
    e = S.add("elmap", f"{nx} {nx}", f"( {UK} e. {MAP} <-> {UK} : NN0 --> "
              "NN0 )")
    S.add("sylibr", f"{f} {e}")
    t = thm("frewnxupdmap", "The substitution that replaces the bound "
            "variable of index ` K ` by the code ` U ` and keeps the other "
            "bound variables is a function from indices to codes, as "
            "required by ~ df-frewn .",
            f"|- ( {ph} -> {UK} e. {MAP} )", S.steps, ["K", "U"], ["k"])
    return t


def trewnxtsb():
    S = MSteps()
    ph = "( A e. ( STerm ` N ) /\\ K e. NN0 /\\ U e. NN0 )"
    base = termbase(S, ph, [("as", "A e. ( STerm ` N )"), ("kK", "K e. NN0"),
                            ("uU", "U e. NN0")])
    ux = S.add("mptex", S.add("nn0ex", ""), f"{UK} e. _V")
    base.put("ux", f"{UK} e. _V", S.add("a1i", ux, f"( {ph} -> {UK} e. _V )"))
    TU = f"( TRewn ` {UK} )"
    P = ("eq", ("fv", T0, "t"), ("fv", TU, "t"))
    BA = "( BVar ` a )"
    IFA = "if ( a = K , U , ( BVar ` a ) )"

    def bv(c):
        r1 = ap(c, "trewnbvar", ["ux", "a0"], S=UK, V="_V", A="a")
        xn = ifnn0(c, "a", "K", "U", "uU", "a0")
        r2 = updval(c, "K", "U", "a", "a0", xn)
        c2 = c.ext("a = K")
        y1 = fv2(c2, "BVar", c2.get("cond"), "a", "K")
        y1 = fv2(c2, T0, y1, BA, "( BVar ` K )")
        y2 = ap(c2, "tsubstbvar", [["kK", "uU"]])
        g1 = S.add("eqcomd", eqt(S, y1, y2))
        c3 = c.ext("-. a = K")
        ne = S.add("neqned", c3.get("cond"))
        y = ap(c3, "tsubstbvarne", ["kK", "uU", "a0"], A="a")
        g2 = S.add("eqcomd", S.add("mpd", f"{ne} {y}"))
        g = S.add("ifeqda", f"{g1} {g2}",
                  f"( {c.s} -> {IFA} = ( {T0} ` {BA} ) )")
        return S.add("eqtr4d", f"{S.add('eqcomd', g)} {eqt(S, r1, r2)}")

    def fv(c):
        l = ap(c, "tsubstfvar", ["kK", "uU", "a0"], A="a")
        r = ap(c, "trewnfvar", ["ux", "a0"], S=UK, V="_V", A="a")
        return S.add("eqtr4d", f"{l} {r}")

    def const(k, X):
        def f(c):
            l = ap(c, f"tsubst{k}", [["kK", "uU"]])
            r = ap(c, f"trewn{k}", ["ux"], S=UK, V="_V")
            return S.add("eqtr4d", f"{l} {r}")
        return f

    def op(k, o):
        def f(c):
            l1 = ap(c, f"tsubst{k}", [["kK", "uU"], ["a0", "b0"]], A="a",
                    B="b")
            l2 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( ( {T0} ` a ) {o} ( {T0} ` b ) ) = "
                       f"( {TR('a', UK)} {o} {TR('b', UK)} ) )")
            r = ap(c, f"trewn{k}", ["ux", "a0", "b0"], S=UK, V="_V", A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("pln", "+n"),
                 mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    t = thm("trewnxtsb", "Substitution ~ df-tsubst for the bound variable "
            "of index ` K ` in a semiterm is the simultaneous substitution "
            "~ df-trewn of the function replacing index ` K ` by ` U ` and "
            "keeping the other bound variables.  Proved by structural "
            "induction with ~ stermind .",
            f"|- ( {ph} -> ( {T0} ` A ) = {TR('A', UK)} )", S.steps,
            ["A", "N", "K", "U", "k"], GTB)
    t["dvlines"].append("$d k K U $.")
    return t


UK1 = gf.R(UPD("( K + 1 )", "( TBSh ` U )"))


def updlift():
    S = MSteps()
    ph = "( K e. NN0 /\\ U e. ( STerm ` M ) )"
    c = gf.start(S, ph, [("kK", "K e. NN0"), ("uU", "U e. ( STerm ` M )")])
    gf.tnn0(c, "U", "M", "uU", "u0")
    ap(c, "stermoptbshcl", ["uU"], key="tbu", A="U", N="M")
    gf.tnn0(c, TB("U"), "( M + 1 )", "tbu", "tbu0")
    ap(c, "peano2nn0", ["kK"], key="k1", N="K")
    m1 = ap(c, "frewnxupdmap", ["tbu0"], K="( K + 1 )", U=TB("U"))
    f1 = ap(c, "elmapi", [m1], A=UK1, B="NN0", C="NN0")
    fn = ap(c, "ffn", [f1], F=UK1, A="NN0", B="NN0")
    m0 = ap(c, "frewnxupdmap", ["u0"])
    ap(c, "elmapi", [m0], key="uf", A=UK, B="NN0", C="NN0")
    ux = S.add("mptex", S.add("nn0ex", ""), f"{UK} e. _V")
    c.put("xv", f"{UK} e. _V", S.add("a1i", ux, f"( {ph} -> {UK} e. _V )"))
    c.put("z0", "0 e. NN0", S.a1(c.s, "0nn0", "0 e. NN0"))
    xn = ifnn0(c, "0", "( K + 1 )", TB("U"), "tbu0", "z0")
    a = updval(c, "( K + 1 )", TB("U"), "0", "z0", xn)
    k1n = ap(c, "nn0p1nn", ["kK"], N="K")
    ne = S.add("necomd", ap(c, "nnne0", [k1n], A="( K + 1 )"))
    nq = S.add("neneqd", ne)
    b = S.add("iffalsed", nq, f"( {c.s} -> if ( 0 = ( K + 1 ) , {TB('U')} , "
              "( BVar ` 0 ) ) = ( BVar ` 0 ) )")
    f0 = eqt(S, a, b)

    def val(ci):
        ap(ci, "peano2nn0", ["i0"], key="i1", N="i")
        xn = ifnn0(ci, "( i + 1 )", "( K + 1 )", TB("U"), "tbu0",
                    "i1")
        a = updval(ci, "( K + 1 )", TB("U"), "( i + 1 )", "i1", xn)
        r1 = ap(ci, "fvco3", ["uf", "i0"], G=UK, A="NN0", B="NN0", C="i",
                F="TBSh")
        xn = ifnn0(ci, "i", "K", "U", "u0", "i0")
        r2 = updval(ci, "K", "U", "i", "i0", xn)
        IFI = "if ( i = K , U , ( BVar ` i ) )"
        r2 = fv2(ci, "TBSh", r2, f"( {UK} ` i )", IFI)
        r3 = S.add("fvif", "", f"( TBSh ` {IFI} ) = if ( i = K , {TB('U')} "
                   f", {TB('( BVar ` i )')} )")
        r3 = S.add("a1i", r3, f"( {ci.s} -> ( TBSh ` {IFI} ) = if ( i = K , "
                   f"{TB('U')} , {TB('( BVar ` i )')} ) )")
        ic = S.add("nn0cnd", ci.get("i0"))
        kc = S.add("nn0cnd", ci.get("kK"))
        oc = S.a1(ci.s, "ax-1cn", "1 e. CC")
        ad = S.add("addcan2d", f"{ic} {kc} {oc}",
                   f"( {ci.s} -> ( ( i + 1 ) = ( K + 1 ) <-> i = K ) )")
        ad = S.add("bicomd", ad)
        ui = S.add("eqidd", "", f"( {ci.s} -> {TB('U')} = {TB('U')} )")
        bb = ap(ci, "tbshbvar", ["i0"], A="i")
        r4 = S.add("ifbieq12d", f"{ad} {ui} {bb}",
                   f"( {ci.s} -> if ( i = K , {TB('U')} , "
                   f"{TB('( BVar ` i )')} ) = if ( ( i + 1 ) = ( K + 1 ) , "
                   f"{TB('U')} , ( BVar ` ( i + 1 ) ) ) )")
        return S.add("eqtr4d", f"{a} {eqt(S, r1, r2, r3, r4)}")
    e = lifteq(c, UK1, UK, fn, f0, val)
    S.add("eqcomd", e)
    t = thm("frewnxupdlift", "The lift used by ~ df-frewn under a "
            "quantifier of the substitution replacing index ` K ` by ` U ` "
            "replaces index ` K + 1 ` by ` U ` with its bound indices "
            "shifted by ~ df-tbsh .",
            f"|- ( {ph} -> {L(UK)} = {UK1} )", S.steps, ["K", "U", "M", "k"],
            ["i"])
    t["dvlines"].append("$d k K U $.")
    return t


def frewnxfsb():
    S = MSteps()
    ph = "( A e. ( SForm ` N ) /\\ U e. ( STerm ` N ) /\\ K e. NN0 )"
    base = gf.start(S, ph, [("fA", "A e. ( SForm ` N )"),
                            ("uU", "U e. ( STerm ` N )"),
                            ("kK", "K e. NN0")])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    UZT = UPD("z", "w", "i")
    UZ = gf.R(UZT)
    P = ("ral", "z", "NN0", ("ral", "w", ("fv", "STerm", "x"),
         ("eq", ("ov", "z", ("fv", "FSubst", "y"), "w"),
          ("fv", ("fv", "FRewn", "y"), UZT))))
    I = gf.Ind(S, P)

    def FSz(x):
        return f"( z ( FSubst ` {x} ) w )"

    def pre(d):
        w0 = gf.tnn0(d, "w", "n", "m_w", "w0")
        if not d.has("nU"):
            ap(d, "frewnxupdmap", [w0], key="nU", K="z", U="w", k="i")
        return w0

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            w0 = pre(d)
            s0, r0, eqs = [], [], []
            for v in ("a", "b"):
                ap(d, "stermoptsubstcl", ["s" + v, "m_w", "m_z"],
                   key="ts" + v, A=v, N="n", U="w", K="z")
                s0.append(gf.tnn0(d, f"( ( z TSubst w ) ` {v} )", "n",
                                  "ts" + v, "s0" + v))
                e = ap(d, "trewnxtsb", ["s" + v, "m_z", w0], A=v, N="n",
                       K="z", U="w", k="i")
                eqs.append(e)
                r0.append(S.add("eqeltrd", f"{S.add('eqcomd', e)} "
                                f"{d.get(s0[-1])}"))
            l1 = ap(d, f"fsubst{k}", [["m_z", w0], ["a0", "b0"], s0], K="z",
                    U="w", A="a", B="b")
            l2 = S.add("oveq12d", " ".join(eqs),
                       f"( {d.s} -> ( ( ( z TSubst w ) ` a ) {o} ( ( z "
                       f"TSubst w ) ` b ) ) = ( {TR('a', UZ)} {o} "
                       f"{TR('b', UZ)} ) )")
            r = ap(d, f"frewn{k}", ["nU", ["a0", "b0"], r0], S=UZ, A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return gf.intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            w0 = pre(d)
            l = ap(d, f"fsubst{k}", [["m_z", w0]], K="z", U="w")
            r = ap(d, f"frewn{k}", ["nU"], S=UZ)
            return S.add("eqtr4d", f"{l} {r}")
        return gf.intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            w0 = pre(d)
            s0, y0, ih = [], [], []
            for v in ("a", "b"):
                ap(d, "sformopsubstcl", ["f" + v, "m_w", "m_z"],
                   key="fs" + v, A=v, N="n", U="w", K="z")
                s0.append(gf.fnn0(d, FSz(v), "n", "fs" + v, "s0" + v))
                u = gf.use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "w", "m_w")
                ih.append(u.st)
                y0.append(S.add("eqeltrrd", f"{u.st} {d.get(s0[-1])}"))
            l1 = ap(d, f"fsubst{k}", [["m_z", w0], ["a0", "b0"], s0], K="z",
                    U="w", A="a", B="b")
            l2 = S.add("oveq12d", " ".join(ih),
                       f"( {d.s} -> ( {FSz('a')} {o} {FSz('b')} ) = "
                       f"( {FR('a', UZ)} {o} {FR('b', UZ)} ) )")
            r = ap(d, f"frewn{k}", ["nU", ["a0", "b0"], y0], S=UZ, A="a",
                   B="b")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return gf.intro(c, I.px("n", X), body)

    def quant(c, k, qt, sk):
        X = f"( {qt} ` a )"
        N1, Z1 = "( n + 1 )", "( z + 1 )"

        def body(d):
            w0 = pre(d)
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            ap(d, "stermoptbshcl", ["m_w"], key="bw", A="w", N="n")
            FY = f"( ( z + 1 ) ( FSubst ` a ) {TB('w')} )"
            ap(d, "sformopsubstcl", ["fa", "bw", "z1"], key="fy", A="a",
               N=N1, U=TB("w"), K=Z1)
            fy0 = gf.fnn0(d, FY, N1, "fy", "fy0")
            u = gf.use(d, I.px(N1, "a"), "pa").ral(Z1, "z1").ral(TB("w"),
                                                                 "bw")
            ll = ap(d, "frewnxupdlift", ["m_z", "m_w"], K="z", U="w", M="n",
                    k="i")
            U1 = gf.R(UPD(Z1, TB("w"), "i"))
            t = ("fv", ("fv", "FRewn", "a"), U1)
            ih2 = S.cong(d.s, t, {U1: (L(UZ), S.add("eqcomd", ll))})[1]
            ih = S.add("eqtrd", f"{u.st} {ih2}")
            yl0 = S.add("eqeltrrd", f"{ih} {d.get(fy0)}")
            l1 = ap(d, f"fsubst{k}", [["m_z", w0], "a0", fy0], K="z", U="w",
                    A="a")
            l2 = fv2(d, qt, ih, FY, FR("a", L(UZ)))
            r = ap(d, f"frewn{k}", ["nU", "a0", yl0], S=UZ, A="a")
            return S.add("eqtr4d", f"{eqt(S, l1, l2)} {r}")
        return gf.intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    it = gf.Inst(base, I.px("N", "A"), st).ral("K", "kK").ral("U", "uU")
    UI = gf.R(UPD("K", "U", "i"))
    cs = "i = k"
    h = S.cong(cs, UPD("K", "U", "i")[3],
               {"i": ("k", S.add("id", "", f"( {cs} -> {cs} )"))})[1]
    cb = S.add("cbvmptv", h, f"{UI} = {UK}")
    cb = S.add("a1i", cb, f"( {ph} -> {UI} = {UK} )")
    t = ("fv", ("fv", "FRewn", "A"), UI)
    cg = S.cong(ph, t, {UI: (UK, cb)})[1]
    S.add("eqtrd", f"{it.st} {cg}")
    t = thm("frewnxfsb", "Substitution ~ df-fsubst of a semiterm for the "
            "bound variable of index ` K ` in a semiformula is the "
            "simultaneous substitution ~ df-frewn of the function replacing "
            "index ` K ` by ` U ` and keeping the other bound variables.  "
            "Proved by structural induction with ~ sformind , using "
            "~ frewnxupdlift under quantifiers.",
            f"|- ( {ph} -> ( K ( FSubst ` A ) U ) = {FR('A', UK)} )",
            S.steps, ["A", "N", "U", "K"], gf.BV + ["i"])
    t["dvlines"].append("$d k K U $.")
    return t


PART4 = [R_(updmap()), R_(trewnxtsb()), R_(updlift()), R_(frewnxfsb())]


ALL = PART1 + PART2 + PART3 + PART4
