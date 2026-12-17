"""The diagonal argument of Goedel's first incompleteness theorem:  a theory
` T ` with ` R0n C_ T C_ ( SForm `` 0 ) ` that is sound for Sigma-1
sentences is consistent, proves exactly the true Sigma-1 sentences, weakly
represents every Sigma-1 definable set of numbers by a Sigma-1 formula of
level 1, and, when the set of formulas ` n ` of level 1 whose diagonal
instance is refuted by ` T ` is Sigma-1 definable, ` T ` is incomplete."""
import re

from agent_glk import Pf
from agent_gr0p import LEM, split_top, conj, eq
from agent_gs1p import C, W, M, D as DM, emap, stdmap
from agent_gd0c import subeq, spec1, spec2, ex, rr, ne_, INST

AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
MOD = "Foundation.FirstOrder.Incompleteness.First"

ALL = []
S0 = "( SForm ` 0 )"
S0T = "( STerm ` 0 )"
Z = "( NN0 X. { 0 } )"
BODY = ("( ( ( 0 Sigma1n a /\\ ( FSh ` a ) = a ) /\\ T |-n a ) -> "
        f"{W} |=n a )")
SND = f"A. a {BODY}"
H3 = f"( R0n C_ T /\\ T C_ {S0} /\\ {SND} )"
R = f"( 0 Consn ( 0 Consn {Z} ) )"
SETV = ["a", "d", "f", "g", "k", "n", "p", "x", "y"]


def DP(p):
    """The renaming of the two indices of ` p ` to index 0."""
    return f"( ( FRewn ` {p} ) ` ( BVar o. {R} ) )"


def SAT(b, a, f):
    return f"{b} ( ( Satn ` {W} ) ` {a} ) {f}"


def SUB(a, k):
    return f"( 0 ( FSubst ` {a} ) ( Numn ` {k} ) )"


def PH(p, s):
    """The defining property of ` p ` for the relation ` ( _I |` s ) ` in
    ~ sigma1relel ."""
    return (f"( ( 2 Sigma1n {p} /\\ ( FSh ` {p} ) = {p} ) /\\ A. x e. NN0 "
            f"A. y e. NN0 ( {SAT(f'( x Consn ( y Consn {Z} ) )', p, Z)} "
            f"<-> x ( _I |` {s} ) y ) )")


def REP(d, s):
    return (f"( ( 1 Sigma1n {d} /\\ ( FSh ` {d} ) = {d} ) /\\ A. k e. NN0 "
            f"( T |-n {SUB(d, 'k')} <-> k e. {s} ) )")


def dvs(t):
    words = set(t["concl"].split())
    for _, h in t["hyps"]:
        words.update(h.split())
    used = set(words)
    for st in t["steps"]:
        used.update(st[3].split())
    bv = [v for v in SETV if v in used]
    cv = sorted(v for v in words if re.fullmatch(r"[A-Z]", v))
    out = []
    if len(bv) > 1:
        out.append("$d " + " ".join(bv) + " $.")
    for b in bv:
        for v in cv:
            out.append(f"$d {b} {v} $.")
    return out


def thm(label, text, concl, steps, hyps=(), lean=None):
    t = dict(label=label, lean=lean, module=MOD if lean else None,
             text=text, hyps=list(hyps), concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    ALL.append(t)
    LEM[label] = concl[3:]
    return t


def start(parts):
    P = Pf()
    H = conj(parts)
    c = C(P, H, parts=parts)
    for p in parts:
        c.splitall(p)
    return P, H, c


def zmap(c):
    """` Z ` is an assignment, also in the standard model."""
    c.th("fconst6g", B="0", C="NN0", A="NN0")
    emap(c, Z)
    stdmap(c, Z)


def sound(c, X):
    """The soundness hypothesis at the formula ` X ` ."""
    body, h = subeq(c.P, BODY, "a", X)
    c.need(f"{X} e. {S0}")
    s = c.P.s("spcgv", [h], f"|- ( {X} e. {S0} -> ( {SND} -> {body} ) )")
    c.add("sylc", [f"{X} e. {S0}", SND, s], body)
    return body


def proved_true(c, X):
    """In ` c ` , with ` X ` a Sigma-1 sentence, ` ( T |-n X -> W |=n X ) ` ."""
    body = sound(c, X)
    hyp, concl = split_top(body, "->")
    c2 = c.sub(f"T |-n {X}")
    c2.need(hyp)
    c2.add("mpd", [hyp, body], concl)
    return ex(c, c2, concl)


def fzo(c):
    one = c.P.s("1nn", [], "|- 1 e. NN")
    lb = c.P.s("lbfzo0", [], "|- ( 0 e. ( 0 ..^ 1 ) <-> 1 e. NN )")
    s = c.P.s("mpbir", [one, lb], "|- 0 e. ( 0 ..^ 1 )")
    c.add("a1i", [s], "0 e. ( 0 ..^ 1 )")


# 1. Consistency and Sigma-1 sentences.

def con():
    P, H, c = start([SND])
    c.th("delta0nbot", N="0")
    c.th("sigma1nd0", N="0", A="F.n")
    c.cl("fshbot", "( FSh ` F.n ) = F.n")
    proved_true(c, "F.n")
    c2 = c.sub("T |-n F.n")
    c2.add("mpd", ["T |-n F.n", f"( T |-n F.n -> {W} |=n F.n )"],
           f"{W} |=n F.n")
    zmap(c2)
    bi = c2.th("satnimodn0", W=W, V="_V", A="F.n", B=Z)
    al = split_top(bi, "<->")[1]
    c2.add("mpbid", [f"{W} |=n F.n", bi], al)
    sat = spec1(c2, al, Z)
    nsat = c2.th("satnbotb", W=W, V="_V", B=Z, F=Z)
    assert nsat == f"-. {sat}", (nsat, sat)
    P.s("pm2.65da", [c2.get(sat), c2.get(nsat)],
        f"|- ( {H} -> -. T |-n F.n )")
    return thm(
        "ginccon",
        "A theory that is sound for Sigma-1 sentences is consistent:  "
        "the sentence ` F.n ` is a Sigma-1 sentence that is false in the "
        "standard model, by ~ satnbotb , so it is not provable.  The "
        "hypothesis is the soundness of ` T ` for Sigma-1 sentences.",
        f"|- ( {H} -> -. T |-n F.n )", P.steps)


def sg1b():
    G = "( 0 Sigma1n A /\\ ( FSh ` A ) = A )"
    P, H, c = start([H3, G])
    c.splitall(c.th("sigma1nsf", N="0", A="A"))
    c.th("ssexg", A="T", B=S0, C="_V")
    a = proved_true(c, "A")
    b = c.th("rznsgsntt", T="T", V="_V", A="A")
    goal = f"( T |-n A <-> {W} |=n A )"
    c.add("impbid", [a, b], goal)
    return thm(
        "gincsg1b",
        "A theory ` T ` extending Cobham's theory ` R0n ` that is sound "
        "for Sigma-1 sentences proves exactly the Sigma-1 sentences that "
        "are true in the standard model:  soundness is the hypothesis, "
        "completeness is ~ rznsgsntt .",
        f"|- ( {H} -> {goal} )", P.steps)


def inst():
    G = "( 1 Sigma1n A /\\ ( FSh ` A ) = A )"
    P, H, c = start([H3, G, "K e. NN0"])
    c.splitall(c.th("sigma1nsf", N="1", A="A"))
    E = "( NN0 X. { K } )"
    NK = "( Numn ` K )"
    I = SUB("A", "K")
    X = INST("A", E)
    c.th("fconst6g", B="K", C="NN0", A="NN0")
    emap(c, E)
    stdmap(c, E)
    c.cl("numnf", "Numn : NN0 --> NN0")
    c.app("ffn", ["Numn : NN0 --> NN0"], "Numn Fn NN0")
    e1 = c.th("fcoconst", F="Numn", X="NN0", Y="K", I="NN0")
    f1 = eq(X, f"( ( FRewn ` A ) ` ( NN0 X. {{ {NK} }} ) )")
    c.add("fveq2d", [e1], f1)
    c.need(f"{NK} e. {S0T}")
    e2 = c.th("prvnlefsb", A="A", U=NK)
    ie = eq(X, I)
    c.add("eqtr4d", [f1, e2], ie)
    # The instance is a Sigma-1 sentence.
    c.th("rznsnumf", E=E)
    c.th("frewncl", A="A", N="1", S=ne_(E), M="0")
    c.add("eqeltrrd", [ie, f"{X} e. {S0}"], f"{I} e. {S0}")
    s1 = c.th("sigma1rs1sb", S=ne_(E), M="0", N="1", A="A")
    c.add("breqtrd", [s1, ie], f"0 Sigma1n {I}")
    c.th("rznsnumtsh", E=E)
    fx = c.th("sigma1rfsh", A="A", N="1", S=ne_(E), M="0")
    f2 = eq(f"( FSh ` {X} )", f"( FSh ` {I} )")
    c.add("fveq2d", [ie], f2)
    f3 = eq(f"( FSh ` {I} )", X)
    c.add("eqtr3d", [f2, fx], f3)
    c.add("eqtrd", [f3, ie], eq(f"( FSh ` {I} )", I))
    bi = c.th("gincsg1b", A=I)
    MI = f"{W} |=n {I}"
    PI = f"T |-n {I}"
    SA = SAT(E, "A", Z)
    zmap(c)
    # From provable to true at the assignment.
    c3 = c.sub(PI)
    c3.add("mpbid", [PI, bi], MI)
    b2 = c3.th("satnimodn0", W=W, V="_V", A=I, B=E)
    al = split_top(b2, "<->")[1]
    c3.add("mpbid", [MI, b2], al)
    sat =c.th("frewnsnum", E=E, A="A", N="1", B=E, F=Z)
    s1_, s2_ = split_top(sat, "<->")
    f4 = eq(f"( ( Satn ` {W} ) ` {X} )", f"( ( Satn ` {W} ) ` {I} )")
    c.add("fveq2d", [ie], f4)
    b3 = f"( {s1_} <-> {SAT(E, I, Z)} )"
    c.add("breqd", [f4], b3)
    sz = spec1(c3, al, Z)
    c3.add("mpbird", [sz, b3], s1_)
    c3.add("mpbid", [s1_, sat], SA)
    i1 = ex(c, c3, SA)
    # From true at the assignment to provable.
    c4 = c.sub(SA)
    tp = c4.th("rznsgcomp", N="1", A="A", E=E, F=Z)
    c4.add("mpd", [SA, tp], f"R0n |-n {X}")
    c4.add("breqtrd", [f"R0n |-n {X}", ie], f"R0n |-n {I}")
    c4.th("ssexg", A="T", B=S0, C="_V")
    c4.th("prvnss", T="R0n", U="T", V="_V", A=I)
    i2 = ex(c, c4, PI)
    goal = f"( {PI} <-> {SA} )"
    c.add("impbid", [i1, i2], goal)
    return thm(
        "gincinst",
        "For a Sigma-1 formula ` A ` of level 1 without free variables and "
        "a theory ` T ` extending ` R0n ` that is sound for Sigma-1 "
        "sentences, ` T ` proves the instance of ` A ` at the numeral of "
        "` K ` exactly when ` A ` holds in the standard model with ` K ` "
        "for its bound variable.  Soundness by ~ gincsg1b , completeness "
        "by ~ rznsgcomp .",
        f"|- ( {H} -> {goal} )", P.steps)


# 2. Weak representability of Sigma-1 definable sets.

def dsat():
    F = "F"
    P, H, c = start([f"P e. ( SForm ` 2 )", "K e. NN0", f"F e. {M}"])
    E = "( NN0 X. { K } )"
    fzo(c)
    c.th("fconst6g", B="K", C="NN0", A="NN0")
    emap(c, E)
    bi = c.th("sigma1rren2", P="P", I="0", J="0", L="1", B=E, F=F)
    e0 = c.th("fvconst2g", B="K", D="NN0", C="0", A="NN0")
    E0 = f"( {E} ` 0 )"
    i1 = eq(f"( {E0} Consn {Z} )", f"( K Consn {Z} )")
    c.add("oveq1d", [e0], i1)
    i2 = eq(f"( {E0} Consn ( {E0} Consn {Z} ) )",
            f"( K Consn ( K Consn {Z} ) )")
    c.add("oveq12d", [e0, i1], i2)
    lhs = f"( {E0} Consn ( {E0} Consn {Z} ) )"
    b2 = (f"( {SAT(lhs, 'P', F)} <-> "
          f"{SAT(f'( K Consn ( K Consn {Z} ) )', 'P', F)} )")
    c.add("breq1d", [i2], b2)
    goal = (f"( {SAT(E, DP('P'), F)} <-> "
            f"{SAT(f'( K Consn ( K Consn {Z} ) )', 'P', F)} )")
    c.add("bitrd", [bi, b2], goal)
    return thm(
        "gincdsat",
        "Renaming both bound variables of a formula ` P ` of level 2 to "
        "the bound variable 0 gives a formula of level 1 that holds at the "
        "constant assignment ` K ` exactly when ` P ` holds at ` K ` and "
        "` K ` , by ~ sigma1rren2 .",
        f"|- ( {H} -> {goal} )", P.steps)


def rep1():
    P, H, c = start([H3, PH("P", "S")])
    fzo(c)
    c.th("sigma1rrf", I="0", J="0", L="1")
    d = DP("P")
    c.splitall(c.th("sigma1rrens", N="2", A="P", R=R, L="1"))
    c.splitall(c.th("sigma1nsf", N="2", A="P"))
    zmap(c)
    ALXY = split_top(PH("P", "S"), "/\\")[1]
    ck = c.sub("k e. NN0")
    r1 = ck.th("gincinst", A=d, K="k")
    r2 = ck.th("gincdsat", P="P", K="k", F=Z)
    r3 = spec2(ck, ALXY, "k", "k")
    r4 = ck.th("brres", C="k", V="NN0", B="k", R="_I", A="S")
    r5 = ck.th("ideqg", B="k", V="NN0", A="k")
    ck.add("eqidd", [], "k = k")
    ck.add("mpbird", ["k = k", r5], "k _I k")
    r6 = "( k e. S <-> ( k e. S /\\ k _I k ) )"
    ck.add("biantrud", ["k _I k"], r6)
    t = f"T |-n {SUB(d, 'k')}"
    cur = r1
    for nxt in (r2, r3, r4):
        new = f"( {t} <-> {split_top(nxt, '<->')[1]} )"
        ck.add("bitrd", [cur, nxt], new)
        cur = new
    fin = f"( {t} <-> k e. S )"
    ck.add("bitr4d", [cur, r6], fin)
    al = rr(ck, fin, "k", "NN0")
    goal = REP(d, "S")
    c.need(goal)
    return thm(
        "gincrep1",
        "Weak representability for a given defining formula:  if ` P ` "
        "is a Sigma-1 formula of level 2 defining the relation "
        "` ( _I |`` S ) ` , then the formula obtained by renaming both of "
        "its bound variables to 0 is a Sigma-1 formula of level 1 whose "
        "numeral instances at ` k ` are provable in ` T ` exactly when "
        "` k e. S ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def rep():
    REL = "( _I |` S ) e. Sigma1Rel"
    P, H, c = start([H3, REL])
    r = c.th("sigma1relel", F="( _I |` S )")
    rhs = split_top(r, "<->")[1]
    c.add("mpbid", [REL, r], rhs)
    c.splitall(rhs)
    PHp = PH("p", "S")
    EX = f"E. p {PHp}"
    assert c.has(EX), EX
    goal = f"E. d {REP('d', 'S')}"
    cp = c.sub(PHp)
    res = cp.th("gincrep1", P="p", S="S")
    w = DP("p")
    _, h = subeq(P, REP("d", "S"), "d", w)
    s = P.s("spcegv", [h], f"|- ( {w} e. _V -> ( {res} -> {goal} ) )")
    cp.need(f"{w} e. _V")
    cp.add("sylc", [f"{w} e. _V", res, s], goal)
    imp = ex(c, cp, goal)
    c.facts[f"( {EX} -> {goal} )"] = P.s(
        "exlimdv", [c.get(imp)], f"|- ( {H} -> ( {EX} -> {goal} ) )")
    c.add("mpd", [EX, f"( {EX} -> {goal} )"], goal)
    return thm(
        "gincrep",
        "Weak representability of Sigma-1 definable sets:  if the set "
        "` S ` of natural numbers is Sigma-1 definable (its identity "
        "relation is in ` Sigma1Rel ` ), then there is a Sigma-1 formula "
        "` d ` of level 1 without free variables such that a theory ` T ` "
        "extending ` R0n ` and sound for Sigma-1 sentences proves the "
        "instance of ` d ` at the numeral of ` k ` exactly when "
        "` k e. S ` .  This corresponds to rePred__weak__representation in "
        "the Foundation library for Lean "
        "(Foundation.FirstOrder.Arithmetic.R0.Representation), where the "
        "set is computably enumerable instead of Sigma-1 definable.",
        f"|- ( {H} -> {goal} )", P.steps)


# 3. The first incompleteness theorem.

RB = ("( ( FSh ` n ) = n /\\ T |-n ( FNeg ` ( 0 ( FSubst ` n ) "
      "( Numn ` n ) ) ) )")
RAB = f"{{ n e. ( SForm ` 1 ) | {RB} }}"


def first():
    REL = "( _I |` D ) e. Sigma1Rel"
    P, H, c = start([H3, REL])
    rep_ = c.th("gincrep", S="D")
    PHd = REP("d", "D")
    g = SUB("d", "d")
    goal = "E. g e. Sentn ( -. T |-n g /\\ -. T |-n ( FNeg ` g ) )"
    cd = c.sub(PHd)
    cd.splitall(PHd)
    cd.splitall(cd.th("sigma1nsf", N="1", A="d"))
    ALK = split_top(PHd, "/\\")[1]
    r1 = spec1(cd, ALK, "d")
    assert r1 == f"( T |-n {g} <-> d e. D )", r1
    e1 = f"( d e. D <-> d e. {RAB} )"
    cd.cl("eleq2i", e1, hyps=["1"])
    bd, h = subeq(P, RB, "n", "d")
    s = P.s("elrab3", [h], f"|- ( d e. ( SForm ` 1 ) -> ( d e. {RAB} <-> "
            f"{bd} ) )")
    e2 = f"( d e. {RAB} <-> {bd} )"
    cd.add("syl", ["d e. ( SForm ` 1 )", s], e2)
    NG = f"T |-n ( FNeg ` {g} )"
    e3 = f"( {NG} <-> {bd} )"
    cd.add("biantrurd", ["( FSh ` d ) = d"], e3)
    a1 = f"( T |-n {g} <-> d e. {RAB} )"
    cd.add("bitrd", [r1, e1], a1)
    a2 = f"( T |-n {g} <-> {bd} )"
    cd.add("bitrd", [a1, e2], a2)
    fix = f"( T |-n {g} <-> {NG} )"
    cd.add("bitr4d", [a2, e3], fix)
    ncon = cd.th("ginccon", T="T")
    cd.need(f"{g} e. {S0}")
    nots = []
    for hyp, ref in ((f"T |-n {g}", "mpbid"), (NG, "mpbird")):
        cx = cd.sub(hyp)
        other = NG if ref == "mpbid" else f"T |-n {g}"
        cx.add(ref, [hyp, fix], other)
        cx.th("prvndcon", B="F.n", A=g, T="T")
        P.s("pm2.65da", [cx.get("T |-n F.n"), cx.get(ncon)],
            f"|- ( {cd.s} -> -. {hyp} )")
        cd.facts[f"-. {hyp}"] = P.steps[-1][0]
        nots.append(f"-. {hyp}")
    both = f"( {nots[0]} /\\ {nots[1]} )"
    cd.add("jca", nots, both)
    # The diagonal instance is a sentence.
    e = cd.th("sformopshsubst", A="d", U="( Numn ` d )", N="1", K="0")
    ts = cd.th("numntsh", N="d")
    fo = "( FSubst ` ( FSh ` d ) ) = ( FSubst ` d )"
    cd.add("fveq2d", ["( FSh ` d ) = d"], fo)
    cd.add("eqidd", [], "0 = 0")
    mid = split_eq_r(e)
    o = eq(mid, g)
    cd.add("oveq123d", [fo, "0 = 0", ts], o)
    sh = eq(f"( FSh ` {g} )", g)
    cd.add("eqtrd", [e, o], sh)
    se = cd.th("rznsentel", A=g)
    cd.need(split_top(se, "<->")[1])
    cd.add("mpbird", [split_top(se, "<->")[1], se], f"{g} e. Sentn")
    ph = "( -. T |-n g /\\ -. T |-n ( FNeg ` g ) )"
    _, h2 = subeq(P, ph, "g", g)
    s2 = P.s("rspcev", [h2], f"|- ( ( {g} e. Sentn /\\ {both} ) -> "
             f"{goal} )")
    cd.use(s2, [f"{g} e. Sentn", both], goal)
    EX = f"E. d {PHd}"
    imp = ex(c, cd, goal)
    c.facts[f"( {EX} -> {goal} )"] = P.s(
        "exlimdv", [c.get(imp)], f"|- ( {H} -> ( {EX} -> {goal} ) )")
    c.add("mpd", [EX, f"( {EX} -> {goal} )"], goal)
    return thm(
        "gincfirst",
        "Goedel's first incompleteness theorem:  a theory ` T ` with "
        "` R0n C_ T C_ ( SForm `` 0 ) ` that is sound for Sigma-1 "
        "sentences, and for which the set ` D ` of formulas ` n ` of "
        "level 1 without free variables whose diagonal instance at their "
        "own numeral is refuted by ` T ` is Sigma-1 definable, has a "
        "sentence that it neither proves nor refutes.  The sentence is the "
        "diagonal instance of a formula weakly representing ` D ` , by "
        "~ gincrep , and ~ ginccon .  In the Lean theorem, ` T ` is "
        "Delta-1 definable and the definability of the diagonal set is "
        "derived from that; here it is a hypothesis.",
        f"|- ( {H} -> {goal} )", P.steps,
        hyps=[("1", f"|- D = {RAB}")], lean="incomplete")


def split_eq_r(s):
    from agent_gr0p import split_eq
    return split_eq(s)[1]


for fn in (con, sg1b, inst, dsat, rep1, rep, first):
    fn()
