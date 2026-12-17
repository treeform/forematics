"""The Leibniz rule (substitution of provably equal closed terms) for
theories containing the equality axioms ` EQn ` .  Terms of level one by
induction with ~ stermind ; formulas of level one through a family of
closure rules for the property ` L ( P ) ` written out in ~ prvnlcbv
below:  for every theory ` t ` with ` EQn C_ t ` and every two closed
terms ` u ` and ` v ` , if ` t ` proves ` ( u =n v ) ` and the formula ` P `
with ` u ` for the bound variable ` 0 ` , it proves ` P ` with ` v ` ."""
import agent_gr0p as R
import agent_gtcl as G
import agent_glk
from agent_glk import Pf, parse, txt, weq, eqhyp, pclass, close

AUTHOR = "opus"

S0 = "( SForm ` 0 )"
S1 = "( SForm ` 1 )"
H0 = R.H0
LEM = R.LEM
K = R.K
start, finish, split_top, split_eq, conj, eq, chain = (
    R.start, R.finish, R.split_top, R.split_eq, R.conj, R.eq, R.chain)

LEM.update({
    "nn0lt10b": "( N e. NN0 -> ( N < 1 <-> N = 0 ) )",
    "elpwi": "( A e. ~P B -> A C_ B )",
    "elpwg": "( A e. V -> ( A e. ~P B <-> A C_ B ) )",
    "elinel1": "( A e. ( B i^i C ) -> A e. B )",
    "elinel2": "( A e. ( B i^i C ) -> A e. C )",
    "tsubstfvar": G.LEM["tsubstfvar"],
    "tsubstzero": G.LEM["tsubstzero"],
    "tsubstone": G.LEM["tsubstone"],
    "stermfvar": G.LEM["stermfvar"],
    "stermzero": G.LEM["stermzero"],
    "stermone": G.LEM["stermone"],
    "stermind": G.LEM["stermind"],
    "stermoptsubstlw": "( ( A e. ( STerm ` ( K + 1 ) ) /\\ U e. ( STerm ` K"
                       " ) ) -> ( ( K TSubst U ) ` A ) e. ( STerm ` K ) )",
    "fsubsttop": "( ( K e. NN0 /\\ U e. NN0 ) -> ( K ( FSubst ` T.n ) U ) "
                 "= T.n )",
    "sformtop": "( N e. NN0 -> T.n e. ( SForm ` N ) )",
    "fnegan": "( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A /\\n B ) ) = ( "
              "( FNeg ` A ) \\/n ( FNeg ` B ) ) )",
    "fnegor": "( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A \\/n B ) ) = ( "
              "( FNeg ` A ) /\\n ( FNeg ` B ) ) )",
    "fnegne": "( ( A e. NN0 /\\ B e. NN0 ) -> ( FNeg ` ( A =n B ) ) = ( A "
              "=/=n B ) )",
    "vex": "t e. _V",
})

ALL = []


def pwff(t, i):
    """The parser of ` agent_glk ` , also accepting a class in parentheses
    before ` |-n ` ."""
    x = t[i]
    if x in ("A.", "E."):
        v = t[i + 1]
        assert t[i + 2] == "e."
        j, dom = pclass(t, i + 3)
        k, b = pwff(t, j)
        return k, ("ral" if x == "A." else "rex", t[i:k], v, dom, b)
    if x == "(":
        e = close(t, i, "(", ")")
        if e + 1 >= len(t) or t[e + 1] not in ("e.", "C_", "=", "|-n"):
            j, a = pwff(t, i + 1)
            op = t[j]
            k, b = pwff(t, j + 1)
            if op == "/\\" and t[k] == "/\\":
                l, c = pwff(t, k + 1)
                assert t[l] == ")"
                return l + 1, ("an3", t[i:l + 1], a, b, c)
            assert t[k] == ")", t[i:k + 1]
            return k + 1, (op, t[i:k + 1], a, b)
    j, a = pclass(t, i)
    rel = t[j]
    k, b = pclass(t, j + 1)
    return k, ("rel", t[i:k], rel, a, b)


agent_glk.pwff = pwff


def register(t):
    ALL.append(t)
    LEM[t["label"]] = t["concl"][3:]
    return t


def thm(label, text, concl, steps, dv=None):
    if dv is None:
        used = set(concl.split())
        for x in steps:
            used.update(x[3].split())
        bound = [v for v in ("a", "b", "r", "t", "u", "v", "x", "y")
                 if v in used]
        others = sorted(w for w in set(concl.split())
                        if len(w) == 1 and w.isupper())
        dv = dvl(bound, others) if bound else []
    return register(dict(label=label, lean=None, module=None, text=text,
                         hyps=[], concl=concl, steps=steps,
                         dvlines=list(dv)))


def dvl(bound, others):
    """Distinct variable lines for bound variables against the others."""
    b = " ".join(bound)
    lines = [f"$d {b} $."] if len(bound) > 1 else []
    return lines + [f"$d {b} {o} $." for o in others]


def st(x, n):
    return f"{x} e. ( STerm ` {n} )"


def ts(k, u, x):
    return f"( ( {k} TSubst {u} ) ` {x} )"


def fsb(p, u):
    return f"( 0 ( FSubst ` {p} ) {u} )"


def mpc(c, imp):
    """From a known implication fact ` ( a -> b ) ` and ` a ` , ` b ` ."""
    a, b = split_top(imp, "->")
    c.need(a)
    c.add("mpd", [a, imp], b)
    return b


def ex(c, ant, goal):
    """Exports the last hypothesis ` ant ` of the context ` c ` ."""
    p = c.parent
    rhs = f"( {ant} -> {goal} )"
    p.facts[rhs] = c.P.s("ex", [c.get(goal)], f"|- ( {p.s} -> {rhs} )")
    return rhs


def up1(c, x, kind):
    """` x e. ( kind `` ( 0 + 1 ) ) ` from ` x e. ( kind `` 1 ) ` ."""
    rhs = f"{x} e. ( {kind} ` ( 0 + 1 ) )"
    if c.has(rhs):
        return rhs
    e = "( 0 + 1 ) = 1"
    if not c.has(e):
        c.cl("0p1e1", e)
    f = f"( {kind} ` ( 0 + 1 ) ) = ( {kind} ` 1 )"
    if not c.has(f):
        c.add("fveq2d", [e], f)
    c.add("eleqtrrd", [f"{x} e. ( {kind} ` 1 )", f], rhs)
    return rhs


def tinst(c, x, u):
    """` ( ( 0 TSubst u ) `` x ) e. ( STerm `` 0 ) ` for ` x ` of level 1."""
    rhs = st(ts("0", u, x), "0")
    if not c.has(rhs):
        up1(c, x, "STerm")
        c.th("stermoptsubstlw", A=x, U=u, K="0")
    return rhs


def sbsh(c, T):
    """Facts ` T e. _V ` and ` T e. ~P ( SForm `` 0 ) ` ."""
    if not c.has(f"{T} e. _V"):
        c.th("ssexg", A=T, B=S0, C="_V")
    r = f"{T} e. ~P {S0}"
    if not c.has(r):
        bi = c.th("elpwg", A=T, V="_V", B=S0)
        c.add("mpbird", [f"{T} C_ {S0}", bi], r)


# The term part.

def termleib():
    """Provably equal closed terms give provably equal instances of a term
    of level one, by induction with ~ stermind ."""
    pu = conj([st("U", "0"), st("V", "0")])
    parts = [H0, conj([st("A", "1"), pu]), "T |-n ( U =n V )"]
    P, H, c = start(parts)

    def px(X):
        return f"T |-n ( {ts('0', 'U', X)} =n {ts('0', 'V', X)} )"
    SET = f"{{ x e. NN0 | {px('x')} }}"

    def tin(X):
        new, e = eqhyp(P, px("x"), "x", X)
        assert new == px(X)
        return P.s("elrab", [e],
                   f"|- ( {X} e. {SET} <-> ( {X} e. NN0 /\\ {px(X)} ) )")

    def memb(d, X):
        d.need(f"{X} e. NN0")
        cj = f"( {X} e. NN0 /\\ {px(X)} )"
        d.add("jca", [f"{X} e. NN0", px(X)], cj)
        r = f"{X} e. {SET}"
        d.facts[r] = d.P.s("sylibr", [d.get(cj), tin(X)],
                           f"|- ( {d.s} -> {r} )")
        return r

    def unmemb(d, X):
        cj = f"( {X} e. NN0 /\\ {px(X)} )"
        d.facts[cj] = d.P.s("sylib", [d.get(f"{X} e. {SET}"), tin(X)],
                            f"|- ( {d.s} -> {cj} )")
        d.add("simprd", [cj], px(X))
        return px(X)

    def refl(d, X, ex_u, ex_v):
        """Property for ` X ` whose instances both equal the closed ` X ` ."""
        d.th("eqthnprefl", T="T", A=X)
        e = eq(f"( {ts('0', 'U', X)} =n {ts('0', 'V', X)} )", f"( {X} =n {X} )")
        d.add("oveq12d", [ex_u, ex_v], e)
        d.add("breqtrrd", [f"T |-n ( {X} =n {X} )", e], px(X))
        return memb(d, X)

    # Bound variable: only index 0 has level 1.
    b0 = "( BVar ` 0 )"
    eu = c.th("tsubstbvar", K="0", U="U")
    ev = c.th("tsubstbvar", K="0", U="V")
    e = eq(f"( {ts('0', 'U', b0)} =n {ts('0', 'V', b0)} )", "( U =n V )")
    c.add("oveq12d", [eu, ev], e)
    c.add("breqtrrd", ["T |-n ( U =n V )", e], px(b0))
    m0 = memb(c, b0)
    c1 = c.sub("a e. NN0")
    c2 = c1.sub("a < 1")
    bi = c2.th("nn0lt10b", N="a")
    c2.add("mpbid", ["a < 1", bi], "a = 0")
    fb = eq("( BVar ` a )", b0)
    c2.add("fveq2d", ["a = 0"], fb)
    hb = f"( BVar ` a ) e. {SET}"
    c2.add("eqeltrd", [fb, m0], hb)
    imp = ex(c2, "a < 1", hb)
    hb = R.rr(c1, imp, "a", "NN0")
    # Free variables.
    c1 = c.sub("a e. NN0")
    fa = "( FVar ` a )"
    c1.th("stermfvar", N="0", A="a")
    eu = c1.th("tsubstfvar", K="0", U="U", A="a")
    ev = c1.th("tsubstfvar", K="0", U="V", A="a")
    hf = R.rr(c1, refl(c1, fa, eu, ev), "a", "NN0")
    # Constants.
    hc = []
    for X, k in (("0n", "zero"), ("1n", "one")):
        c.th(f"sterm{k}", N="0")
        eu = c.th(f"tsubst{k}", K="0", U="U")
        ev = c.th(f"tsubst{k}", K="0", U="V")
        hc.append(refl(c, X, eu, ev))
    # Sums and products.
    UU = f"( {SET} i^i ( STerm ` 1 ) )"
    ab = f"( a e. {UU} /\\ b e. {UU} )"
    d = c.sub(ab)
    d.splitall(ab)
    for v in ("a", "b"):
        d.th("elinel1", A=v, B=SET, C="( STerm ` 1 )")
        d.th("elinel2", A=v, B=SET, C="( STerm ` 1 )")
        unmemb(d, v)
        tinst(d, v, "U")
        tinst(d, v, "V")
    ms = []
    for o, k, lab in (("+n", "pln", "eqthnpadd"), (".n", "mun", "eqthnpmul")):
        X = f"( a {o} b )"
        eu = d.th(f"tsubst{k}", K="0", U="U", A="a", B="b")
        ev = d.th(f"tsubst{k}", K="0", U="V", A="a", B="b")
        imp = d.th(lab, T="T", A=ts("0", "U", "a"), B=ts("0", "V", "a"),
                   C=ts("0", "U", "b"), D=ts("0", "V", "b"))
        r = mpc(d, imp)
        e = eq(f"( {ts('0', 'U', X)} =n {ts('0', 'V', X)} )",
               r[len("T |-n "):])
        d.add("oveq12d", [eu, ev], e)
        d.add("breqtrrd", [r, e], px(X))
        ms.append(memb(d, X))
    both = f"( {ms[0]} /\\ {ms[1]} )"
    d.add("jca", ms, both)
    ho = f"A. a e. {UU} A. b e. {UU} {both}"
    c.facts[ho] = P.s("ralrimivva", [d.get(both)], f"|- ( {H} -> {ho} )")
    ss = c.th("stermind", N="1", S=SET)
    r = f"A e. {SET}"
    c.add("sseldd", [ss, st("A", "1")], r)
    goal = unmemb(c, "A")
    return thm(
        "prvnltm",
        "Leibniz rule for terms:  if a theory containing the equality "
        "axioms proves that the closed terms ` U ` and ` V ` are equal, it "
        "proves that the instances of a term ` A ` of level one at ` U ` "
        "and at ` V ` are equal.  Proved by induction with ~ stermind , "
        "using ~ eqthnpadd and ~ eqthnpmul .",
        finish(P, H, goal), P.steps,
        dvl(["a", "b", "x"], ["A", "T", "U", "V"]))


# The formula part.

D0 = "( STerm ` 0 )"
DT = f"~P {S0}"
BV = ["r", "t", "u", "v", "x", "y"]


def inner(p, T, U, V):
    return (f"( {T} |-n ( {U} =n {V} ) -> ( {T} |-n {fsb(p, U)} -> "
            f"{T} |-n {fsb(p, V)} ) )")


def body(p, T, U, V):
    return (f"( EQn C_ {T} -> A. {U} e. {D0} A. {V} e. {D0} "
            f"{inner(p, T, U, V)} )")


def LPg(p, T="t", U="u", V="v"):
    """The Leibniz property of the semiformula ` p ` of level one."""
    return f"A. {T} e. {DT} {body(p, T, U, V)}"


def LP(p):
    return LPg(p)


def use(c, p, T, U, V):
    """From the property of ` p ` , the facts for ` T ` , ` U ` , ` V ` and
    ` T |-n ( U =n V ) ` , ` T |-n P[U] ` , the formula ` T |-n P[V] ` ."""
    sbsh(c, T)
    a = c.inst(LP(p), [T])
    b = mpc(c, a)
    d = c.inst(b, [U, V])
    e = mpc(c, d)
    return mpc(c, e)


def impl(c, p, T, U, V):
    """The implication ` T |-n ( P[U] ->n P[V] ) ` from the property of
    ` p ` , by the deduction theorem ~ prvnddedr ."""
    X, Y = fsb(p, U), fsb(p, V)
    sbsh(c, T)
    tp = R.ext(c, T, X)
    c.add("sstrd", [f"EQn C_ {T}", f"{T} C_ {tp}"], f"EQn C_ {tp}")
    R.lift(c, T, tp, f"( {U} =n {V} )")
    use(c, p, tp, U, V)
    imp = c.th("prvnddedr", A=X, T=T, B=Y)
    return mpc(c, imp)


def gen(c, p, bodyf):
    """Proves ` LP ( p ) ` in context ` c ` ; ` bodyf ( d , T , U , V ) `
    proves ` T |-n P[V] ` in a context with the hypotheses of the
    property for the free names ` r ` , ` x ` , ` y ` ."""
    P = c.P
    c1 = c.sub(f"r e. {DT}")
    c2 = c1.sub("EQn C_ r")
    xy = conj([st("x", "0"), st("y", "0")])
    c3 = c2.sub(xy)
    c3.splitall(xy)
    c4 = c3.sub("r |-n ( x =n y )")
    hu = f"r |-n {fsb(p, 'x')}"
    c5 = c4.sub(hu)
    c5.th("elpwi", A="r", B=S0)
    for w in ("x", "y"):
        c5.th("eqthnpstm", A=w, N="1")
    goal = bodyf(c5, "r", "x", "y")
    assert goal == f"r |-n {fsb(p, 'y')}", goal
    i1 = ex(c5, hu, goal)
    i2 = ex(c4, "r |-n ( x =n y )", i1)
    al = f"A. x e. {D0} A. y e. {D0} {i2}"
    c2.facts[al] = P.s("ralrimivva", [c3.get(i2)], f"|- ( {c2.s} -> {al} )")
    i3 = ex(c2, "EQn C_ r", al)
    lr = R.rr(c1, i3, "r", DT)
    assert lr == LPg(p, "r", "x", "y"), lr
    # Rename the bound variables to t , u , v .
    _, h1 = eqhyp(P, inner(p, "r", "x", "y"), "x", "u")
    _, h2 = eqhyp(P, inner(p, "r", "u", "y"), "y", "v")
    a1 = f"A. x e. {D0} A. y e. {D0} {inner(p, 'r', 'x', 'y')}"
    a2 = f"A. u e. {D0} A. v e. {D0} {inner(p, 'r', 'u', 'v')}"
    b1 = P.s("cbvral2vw", [h1, h2], f"|- ( {a1} <-> {a2} )")
    b2 = P.s("imbi2i", [b1], f"|- ( {body(p, 'r', 'x', 'y')} <-> "
             f"{body(p, 'r', 'u', 'v')} )")
    l2 = LPg(p, "r", "u", "v")
    b3 = P.s("ralbii", [b2], f"|- ( {lr} <-> {l2} )")
    _, h3 = eqhyp(P, body(p, "r", "u", "v"), "r", "t")
    b4 = P.s("cbvralvw", [h3], f"|- ( {l2} <-> {LP(p)} )")
    b5 = P.s("bitri", [b3, b4], f"|- ( {lr} <-> {LP(p)} )")
    c.add("sylib", [lr, b5], LP(p))
    return LP(p)


def lthm(label, text, parts, p, bodyf, others):
    P, H, c = start(parts)
    goal = gen(c, p, bodyf)
    return thm(label, text, finish(P, H, goal), P.steps, dvl(BV, others))


def lani():
    parts = [f"T C_ {S0}", conj([f"A e. {S0}", f"B e. {S0}"]),
             conj(["T |-n A", "T |-n B"])]
    P, H, c = start(parts)
    R.theory(c)
    na, nb = "( FNeg ` A )", "( FNeg ` B )"
    c.th("sfnegcl", A="A", N="0")
    c.th("sfnegcl", A="B", N="0")
    X = f"( {na} \\/n {nb} )"
    tp = R.ext(c, "T", X)
    e1 = c.th("eqthnpornim", A=na, B=nb)
    g1 = f"{tp} |-n ( ( FNeg ` {na} ) ->n {nb} )"
    c.add("breqtrrd", [f"{tp} |-n {X}", e1], g1)
    e2 = c.th("sfnegneg", A="A", N="0")
    f = eq(f"( ( FNeg ` {na} ) ->n {nb} )", f"( A ->n {nb} )")
    c.add("oveq1d", [e2], f)
    c.add("breqtrd", [g1, f], f"{tp} |-n ( A ->n {nb} )")
    R.lift(c, "T", tp, "A")
    R.lift(c, "T", tp, "B")
    c.th("prvndmp", B=nb, T=tp, A="A")
    c.th("prvndcon", B="F.n", T=tp, A="B")
    g = c.th("eqthnpraa", A=X, T="T")
    e3 = c.th("fnegor", A=na, B=nb)
    e4 = c.th("sfnegneg", A="B", N="0")
    f2 = eq(f"( ( FNeg ` {na} ) /\\n ( FNeg ` {nb} ) )", "( A /\\n B )")
    c.add("oveq12d", [e2, e4], f2)
    ch = chain(c, e3, f2)
    goal = "T |-n ( A /\\n B )"
    c.add("breqtrd", [g, ch], goal)
    return thm(
        "prvnlani",
        "Introduction of a conjunction:  if ` A ` and ` B ` are provable, "
        "so is ` ( A /\\n B ) ` .  Adding the negation of the conjunction "
        "to ` T ` gives a contradiction, and ~ eqthnpraa concludes.",
        finish(P, H, goal), P.steps)


def lorm():
    parts = [f"T C_ {S0}",
             conj([conj([f"A e. {S0}", f"B e. {S0}"]),
                   conj([f"C e. {S0}", f"D e. {S0}"])]),
             conj([conj(["T |-n ( A ->n C )", "T |-n ( B ->n D )"]),
                   "T |-n ( A \\/n B )"])]
    P, H, c = start(parts)
    R.theory(c)
    Y = "( C \\/n D )"
    c.need(f"{Y} e. {S0}")
    c.th("sfnegcl", A=Y, N="0")
    NY = f"( FNeg ` {Y} )"
    tp = R.ext(c, "T", NY)
    e = c.th("fnegor", A="C", B="D")
    nc, nd = "( FNeg ` C )", "( FNeg ` D )"
    c.add("breqtrd", [f"{tp} |-n {NY}", e], f"{tp} |-n ( {nc} /\\n {nd} )")
    c.th("sfnegcl", A="C", N="0")
    c.th("sfnegcl", A="D", N="0")
    c.th("eqthnpan1", A=nc, B=nd, T=tp)
    c.th("eqthnpan2", A=nc, B=nd, T=tp)
    for x in ("( A ->n C )", "( B ->n D )", "( A \\/n B )"):
        R.lift(c, "T", tp, x)
    c.th("eqthnpmt", T=tp, A="A", B="C")
    c.th("eqthnpmt", T=tp, A="B", B="D")
    c.th("eqthnpnor", T=tp, A="A", B="B")
    c.need(f"( A \\/n B ) e. {S0}")
    c.th("prvndcon", B="F.n", T=tp, A="( A \\/n B )")
    g = c.th("eqthnpraa", A=NY, T="T")
    e2 = c.th("sfnegneg", A=Y, N="0")
    goal = f"T |-n {Y}"
    c.add("breqtrd", [g, e2], goal)
    return thm(
        "prvnlorm",
        "Monotonicity of disjunction:  if ` ( A ->n C ) ` , "
        "` ( B ->n D ) ` and ` ( A \\/n B ) ` are provable, so is "
        "` ( C \\/n D ) ` .  Proved by contradiction with ~ eqthnpmt , "
        "~ eqthnpnor and ~ eqthnpraa .",
        finish(P, H, goal), P.steps)


def lcbv():
    P = Pf()
    _, e = eqhyp(P, LP("A"), "A", "B")
    concl = f"|- ( A = B -> ( {LP('A')} <-> {LP('B')} ) )"
    return thm(
        "prvnlcbv",
        "Equality theorem for the Leibniz property of a semiformula ` A ` "
        "of level one, the right side of the biconditional:  for every "
        "theory ` t ` containing the equality axioms and all closed terms "
        "` u ` and ` v ` , if ` t ` proves ` ( u =n v ) ` and ` A ` with "
        "` u ` substituted for the bound variable ` 0 ` , then ` t ` proves "
        "` A ` with ` v ` substituted.  The theorems up to ~ prvnlnlt show "
        "that the property holds for atomic formulas with terms of level "
        "one and is preserved by negation, conjunction and disjunction.",
        concl, P.steps, dvl(["t", "u", "v"], ["A", "B"]))


def atom(label, op, sb, how, word):
    X = f"( A {op} B )"

    def bodyf(c, T, U, V):
        eu = c.th(sb, A="A", B="B", U=U, K="0", N="1")
        a, b = split_eq(eu)[1][2:-2].split(f" {op} ")
        c.add("breqtrd", [f"{T} |-n {fsb(X, U)}", eu], f"{T} |-n {split_eq(eu)[1]}")
        for x in ("A", "B"):
            for w in (U, V):
                tinst(c, x, w)
            c.th("prvnltm", T=T, A=x, U=U, V=V)
        aU, aV = ts("0", U, "A"), ts("0", V, "A")
        bU, bV = ts("0", U, "B"), ts("0", V, "B")
        ev = c.th(sb, A="A", B="B", U=V, K="0", N="1")
        if op == "=n":
            mpc(c, c.th("eqthnpsym", T=T, A=aU, B=aV))
            mpc(c, c.th("eqthnptr", T=T, A=aV, B=aU, C=bU))
            r = mpc(c, c.th("eqthnptr", T=T, A=aV, B=bU, C=bV))
        else:
            r = mpc(c, c.th("eqthnplt", T=T, A=aU, B=aV, C=bU, D=bV))
        goal = f"{T} |-n {fsb(X, V)}"
        c.add("breqtrrd", [r, ev], goal)
        return goal
    lthm(label,
         f"The Leibniz property ~ prvnlcbv holds for the atomic formula "
         f"{word} of two terms of level one, by ~ prvnltm and {how} .",
         [conj([st("A", "1"), st("B", "1")])], X, bodyf, ["A", "B"])


def const(label, X, lab, word):
    P = Pf()
    c = K(P, "1 e. NN0", parts=["1 e. NN0"])

    def bodyf(d, T, U, V):
        eu = d.th(lab, K="0", U=U)
        d.add("breqtrd", [f"{T} |-n {fsb(X, U)}", eu], f"{T} |-n {X}")
        ev = d.th(lab, K="0", U=V)
        goal = f"{T} |-n {fsb(X, V)}"
        d.add("breqtrrd", [f"{T} |-n {X}", ev], goal)
        return goal
    g = gen(c, X, bodyf)
    s1 = P.s("1nn0", [], "|- 1 e. NN0")
    s2 = P.s("ax-mp", [s1, c.get(g)], f"|- {g}")
    return thm(label,
               f"The Leibniz property ~ prvnlcbv holds for {word}, which "
               "substitution does not change.", f"|- {g}", P.steps,
               dvl(BV, []))


def lneg():
    fp = "( FNeg ` P )"

    def bodyf(c, T, U, V):
        mpc(c, c.th("eqthnpsym", T=T, A=U, B=V))
        impl(c, "P", T, V, U)
        eu = c.th("sfnegopsubst", A="P", U=U, K="0", N="1")
        c.add("breqtrd", [f"{T} |-n {fsb(fp, U)}", eu],
              f"{T} |-n ( FNeg ` {fsb('P', U)} )")
        g = c.th("eqthnpmt", T=T, A=fsb("P", V), B=fsb("P", U))
        ev = c.th("sfnegopsubst", A="P", U=V, K="0", N="1")
        goal = f"{T} |-n {fsb(fp, V)}"
        c.add("breqtrrd", [g, ev], goal)
        return goal
    lthm("prvnlneg",
         "The Leibniz property ~ prvnlcbv is preserved by negation:  the "
         "property for ` P ` with the terms exchanged gives the implication "
         "from ` P ` at ` V ` to ` P ` at ` U ` , and ~ eqthnpmt concludes.",
         [f"P e. {S1}", LP("P")], fp, bodyf, ["P"])


def lbin(label, op, lab, text):
    X = f"( P {op} Q )"

    def bodyf(c, T, U, V):
        pu, qu, pv, qv = (fsb("P", U), fsb("Q", U), fsb("P", V),
                          fsb("Q", V))
        eu = c.th(lab, K="0", U=U, A="P", B="Q")
        c.add("breqtrd", [f"{T} |-n {fsb(X, U)}", eu],
              f"{T} |-n ( {pu} {op} {qu} )")
        if op == "/\\n":
            c.th("eqthnpan1", A=pu, B=qu, T=T)
            c.th("eqthnpan2", A=pu, B=qu, T=T)
            use(c, "P", T, U, V)
            use(c, "Q", T, U, V)
            g = c.th("prvnlani", T=T, A=pv, B=qv)
        else:
            impl(c, "P", T, U, V)
            impl(c, "Q", T, U, V)
            g = c.th("prvnlorm", T=T, A=pu, B=qu, C=pv, D=qv)
        ev = c.th(lab, K="0", U=V, A="P", B="Q")
        goal = f"{T} |-n {fsb(X, V)}"
        c.add("breqtrrd", [g, ev], goal)
        return goal
    lthm(label, text,
         [conj([f"P e. {S1}", f"Q e. {S1}"]), conj([LP("P"), LP("Q")])],
         X, bodyf, ["P", "Q"])


def lnegat(label, op, base, lab, word):
    P, H, c = start([conj([st("A", "1"), st("B", "1")])])
    x = "( A =n B )" if op == "=/=n" else "( A <n B )"
    c.th(base)
    c.need(f"{x} e. {S1}")
    c.th("prvnlneg", P=x)
    e = c.th(lab, A="A", B="B")
    y = f"( A {op} B )"
    bi = c.th("prvnlcbv", A=f"( FNeg ` {x} )", B=y)
    goal = LP(y)
    c.add("mpbid", [LP(f"( FNeg ` {x} )"), bi], goal)
    return thm(label,
               f"The Leibniz property ~ prvnlcbv holds for the atomic "
               f"formula {word} of two terms of level one, the negation of "
               f"~ {base} by ~ prvnlneg .",
               finish(P, H, goal), P.steps)


def lrule():
    parts = [H0, conj([f"P e. {S1}", LP("P")]),
             conj([st("U", "0"), st("V", "0")])]
    P, H, c = start(parts)
    d = c.sub("T |-n ( U =n V )")
    e = d.sub(f"T |-n {fsb('P', 'U')}")
    g = use(e, "P", "T", "U", "V")
    i1 = ex(e, f"T |-n {fsb('P', 'U')}", g)
    i2 = ex(d, "T |-n ( U =n V )", i1)
    return thm("prvnlrul",
               "The Leibniz rule for a formula ` P ` with the property "
               "~ prvnlcbv :  if ` T ` proves ` ( U =n V ) ` and ` P ` at "
               "` U ` , it proves ` P ` at ` V ` .",
               finish(P, H, i2), P.steps)


def lint():
    parts = [H0, conj([f"P e. {S1}", LP("P")]),
             conj([st("U", "0"), st("V", "0")])]
    P, H, c = start(parts)
    R.theory(c)
    E = "( U =n V )"
    tp = R.ext(c, "T", E)
    c.add("sstrd", ["EQn C_ T", f"T C_ {tp}"], f"EQn C_ {tp}")
    i = impl(c, "P", tp, "U", "V")
    goal = mpc(c, c.th("prvnddedr", A=E, T="T", B=i[len(tp) + 5:]))
    return thm("prvnlint",
               "The internal form of the Leibniz rule for a formula ` P ` "
               "with the property ~ prvnlcbv :  ` T ` proves that "
               "` ( U =n V ) ` implies that ` P ` at ` U ` implies ` P ` at "
               "` V ` , by the deduction theorem ~ prvnddedr .",
               finish(P, H, goal), P.steps)


def build():
    termleib()
    lani()
    lorm()
    lcbv()
    atom("prvnleq", "=n", "eqthnpsbeq", "~ eqthnptr", "` ( A =n B ) `")
    atom("prvnllt", "<n", "eqthnpsblt", "~ eqthnplt", "` ( A <n B ) `")
    const("prvnltop", "T.n", "fsubsttop", "the true formula ` T.n `")
    const("prvnlbot", "F.n", "fsubstbot", "the false formula ` F.n `")
    lneg()
    lbin("prvnlan", "/\\n", "fsubstan",
         "The Leibniz property ~ prvnlcbv is preserved by conjunction, "
         "by ~ eqthnpan1 , ~ eqthnpan2 and ~ prvnlani .")
    lbin("prvnlor", "\\/n", "fsubstor",
         "The Leibniz property ~ prvnlcbv is preserved by disjunction:  "
         "the property gives implications for both parts, and ~ prvnlorm "
         "concludes.")
    lnegat("prvnlne", "=/=n", "prvnleq", "fnegeq", "` ( A =/=n B ) `")
    lnegat("prvnlnlt", "-.<n", "prvnllt", "fneglt", "` ( A -.<n B ) `")
    lrule()
    lint()


build()
