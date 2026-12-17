"""Sigma-1 definable relations, part 3:  Goedel's beta function as a
Sigma-1 formula, a characterization of primitive recursion ` prRec ` by
finite sequences and by the beta function, closure of ` Sigma1Rel ` under
primitive recursion, and the inclusions of ` PrimRec ` and ` PartRec ` in
` Sigma1Rel ` .  This follows the definability of computable functions in
the Foundation library for Lean
(Foundation/FirstOrder/Arithmetic/R0/Representation.lean)."""
import os
import re

import agent_gdef1 as G1
import agent_gdef2 as G2
from agent_gdef1 import (W, Z, M, D, X2, C, LEM, split_top, conj, chain, eq,
                         eqhyp, sat, b, consat, ffv, mapf, zm, defs, clean,
                         imp, semctx, finish, exsat, chain_bi, asg, split_eq,
                         idx, cons, full, touv, uvf)
from agent_gdef2 import (start, xdef, pack, fz, idxf, sig2, fshp, fsh2, gev,
                         gtval, gexsat, gconsat, memb, elim, alof, lst,
                         conj2, nn0of)

AUTHOR = "opus"

ALL = []


def thm(label, text, concl, steps, hyps=()):
    assert label.startswith("sigma1p"), label
    t = dict(label=label, lean=None, module=None, text=text,
             hyps=list(hyps), concl=concl, steps=steps)
    t["dvlines"] = dvs(t)
    ALL.append(t)
    LEM[label] = concl[3:]
    return t


SETV = G1.SETV + ["c", "d", "e", "h", "l", "o", "r"]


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
    for x in bv:
        for v in cv:
            out.append(f"$d {x} {v} $.")
    return out


def node(text):
    w = text.split()
    j, n = G1.pclass(w, 0)
    assert j == len(w), text
    return n


def mo(i, d):
    """The modulus ` ( ( ( i + 1 ) x. d ) + 1 ) ` of the beta function."""
    return f"( ( ( {i} + 1 ) x. {d} ) + 1 )"


def beta(c, d, i):
    return f"( {c} mod {mo(i, d)} )"


# 1. The beta function as a formula.

def div():
    P, H, c = start(["( C e. NN0 /\\ D e. NN0 )", "( I e. NN0 /\\ V e. NN0 )"])
    Mo = mo("I", "D")
    X = f"C = ( ( q x. {Mo} ) + V )"
    g = c.th("gbetadiv", C="C", D="D", I="I", V="V")
    c.cl("fz0ssnn0", "( 0 ... C ) C_ NN0")
    r = c.th("rexss", A="( 0 ... C )", B="NN0", ph=X, x="q")
    cq = c.sub("q e. NN0")
    cx = cq.sub(X)
    cx.nn0(Mo)
    cx.th("nn0p1nn", N=f"( ( I + 1 ) x. D )")
    cx.th("nnge1", A=Mo)
    cx.th("nn0ge0", N="q")
    qm = f"( q x. {Mo} )"
    cx.need(f"( ( q e. RR /\\ {Mo} e. RR ) /\\ ( 0 <_ q /\\ 1 <_ {Mo} ) )")
    cx.th("lemulge11", A="q", B=Mo)
    cx.nn0(qm)
    cx.th("nn0addge1", A=qm, N="V")
    s = f"( {qm} + V )"
    cx.nn0(s)
    for t in ("q", qm, s):
        cx.need(f"{t} e. RR")
    cx.add("letrd", [f"q e. RR", f"{qm} e. RR", f"{s} e. RR",
                     f"q <_ {qm}", f"{qm} <_ {s}"], f"q <_ {s}")
    cx.add("breqtrrd", [f"q <_ {s}", X], "q <_ C")
    e = P.s("elfz2nn0", [], "|- ( q e. ( 0 ... C ) <-> ( q e. NN0 /\\ C e. "
            "NN0 /\\ q <_ C ) )")
    t3 = "( q e. NN0 /\\ C e. NN0 /\\ q <_ C )"
    cx.need(t3)
    cx.add("sylibr", [t3, e], "q e. ( 0 ... C )")
    cq.ex(cx, "q e. ( 0 ... C )")
    p = f"( {X} <-> ( q e. ( 0 ... C ) /\\ {X} ) )"
    cq.add("pm4.71rd", [f"( {X} -> q e. ( 0 ... C ) )"], p)
    rb = (f"( E. q e. NN0 {X} <-> E. q e. NN0 ( q e. ( 0 ... C ) /\\ "
          f"{X} ) )")
    c.add("rexbidva", [cq.get(p)], rb)
    e2 = f"( E. q e. ( 0 ... C ) {X} <-> E. q e. NN0 {X} )"
    c.add("bitr4d", [r, rb], e2)
    lhs, rhs = split_top(g, "<->")
    a, _ = split_top(rhs, "/\\")
    new = f"( {a} /\\ E. q e. NN0 {X} )"
    f = f"( {rhs} <-> {new} )"
    c.add("anbi2d", [e2], f)
    goal = chain_bi(c, g, f)
    return thm(
        "sigma1pdiv",
        "The value ` V ` of Goedel's beta function, as in ~ gbetadiv , with "
        "an unbounded quantifier over the quotient ` q ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def fvbr():
    P, H, c = start(["Fun F", "B e. NN0"])
    fa = "( F ` A ) = B"
    cs = c.sub(fa)
    cs.th("nn0cn", A="B")
    cs.add("eqeltrd", [fa, "B e. CC"], "( F ` A ) e. CC")
    G2.ndm(cs, "A", "( F ` A ) e. CC")
    bi = cs.th("funbrfvb", F="F", A="A", B="B")
    cs.bi(bi, fa)
    c.ex(cs, "A F B")
    c.th("funbrfv", F="F", A="A", B="B")
    goal = f"( {fa} <-> A F B )"
    c.add("impbid", [f"( {fa} -> A F B )", f"( A F B -> {fa} )"], goal)
    return thm(
        "sigma1pfvbr",
        "The value of a function ` F ` at ` A ` is a nonnegative integer "
        "` B ` exactly when ` F ` relates ` A ` to ` B ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def bvarg(t):
    """The index ` x ` of a term ` ( BVar ` x ) ` , or None."""
    if t.startswith("( BVar ` ") and t.endswith(" )"):
        x = t[9:-2]
        w = x.split()
        if len(w) == 1 or G1.pclass(w, 0)[0] == len(w):
            return x
    return None


def tsh3(c, t):
    """Proves ` ( TSh ` t ) = t ` and ` ( TSh ` t ) e. NN0 ` ."""
    r = eq(f"( TSh ` {t} )", t)
    if c.has(r):
        return r
    x = bvarg(t)
    if x is not None:
        c.nn0(x)
        c.th("tshbvar", A=x)
    elif t in ("1n", "0n"):
        c.cl("tshone" if t == "1n" else "tshzero", r)
    elif t.startswith("( TBSh ` "):
        return G2.tsh2(c, t)
    else:
        A, o, B = G2.parts3(t)
        e1 = c.th({"+n": "tshpln", ".n": "tshmun"}[o], A=A, B=B)
        ra, rb = tsh3(c, A), tsh3(c, B)
        f = eq(split_eq(e1)[1], t)
        c.add("oveq12d", [ra, rb], f)
        chain(c, e1, f)
    c.nn0(t)
    c.add("eqeltrd", [r, f"{t} e. NN0"], f"( TSh ` {t} ) e. NN0")
    return r


def fshp3(c, f):
    """Proves ` ( ( FSh ` f ) = f /\\ f e. NN0 ) ` ."""
    pr = G2.fpair(f)
    if c.has(pr):
        return pr
    r = eq(f"( FSh ` {f} )", f)
    if c.has(r):
        c.nn0(f)
        return c.need(pr)
    q, bd = G2.qbody(f)
    if q:
        fshp3(c, bd)
        c.th("sigma1mfshex" if q == "E.n" else "sigma1mfshal", A=bd)
        return pr
    A, o, B = G2.parts3(f)
    if o in ("/\\n", "\\/n"):
        fshp3(c, A)
        fshp3(c, B)
        c.th("sigma1mfshan" if o == "/\\n" else "sigma1mfshor", A=A, B=B)
        return pr
    ra, rb = tsh3(c, A), tsh3(c, B)
    e1 = c.th(G2.FSHL[o], A=A, B=B)
    g = eq(split_eq(e1)[1], f)
    c.add("oveq12d", [ra, rb], g)
    chain(c, e1, g)
    c.nn0(f)
    return c.need(pr)


def fsh3(c, f):
    c.splitall(fshp3(c, f))
    return eq(f"( FSh ` {f} )", f)


def sigs(c, n, f):
    """Proves ` n Sigma1n f ` for a level ` n ` given by a numeral or by a
    term such as ` L ` or ` ( L + 1 ) ` ."""
    if re.fullmatch(r"\d+", n):
        return sig2(c, n, f)
    r = f"{n} Sigma1n {f}"
    if c.has(r):
        if not c.has(f"{f} e. ( SForm ` {n} )"):
            c.splitall(c.th("sigma1nsf", N=n, A=f))
        return r
    q, bd = G2.qbody(f)
    n1 = f"( {n} + 1 )"
    if q == "E.n":
        sigs(c, n1, bd)
        c.th("sigma1nexn", N=n, A=bd)
    elif q == "A.n":
        at, _, body = G2.parts3(bd)
        u = split_top(at, "-.<n")[1].split()
        U = " ".join(u[3:-1])
        sigs(c, n1, body)
        c.th("sigma1nbal", U=U, N=n, A=body)
    else:
        A, o, B = G2.parts3(f)
        if o in ("/\\n", "\\/n"):
            sigs(c, n, A)
            sigs(c, n, B)
            c.th("sigma1nan" if o == "/\\n" else "sigma1nor", N=n, A=A,
                 B=B)
        else:
            stm(c, A, n)
            stm(c, B, n)
            c.th(G2.D0[o], A=A, B=B, N=n)
            c.th("sigma1nd0", N=n, A=f)
    c.splitall(c.th("sigma1nsf", N=n, A=f))
    return r


def stm(c, x, L):
    """Proves ` x e. ( STerm ` L ) ` for a term ` x ` and any level."""
    rhs = f"{x} e. ( STerm ` {L} )"
    if c.has(rhs):
        return rhs
    a = bvarg(x)
    if a is not None:
        c.nn0(L)
        c.nn0(a)
        bi = c.th("stermbvar", N=L, A=a)
        c.need(f"{a} < {L}")
        c.add("mpbird", [f"{a} < {L}", bi], rhs)
    elif x in ("1n", "0n"):
        c.th("stermone" if x == "1n" else "stermzero", N=L)
    else:
        A, o, B = G2.parts3(x)
        stm(c, A, L)
        stm(c, B, L)
        c.th({"+n": "stermplncl", ".n": "stermmuncl"}[o], A=A, B=B, N=L)
    return rhs


def shlt(c, x, L):
    """From ` x < L ` , ` ( x + 1 ) < ( L + 1 ) ` ."""
    r = f"( {x} + 1 ) < ( {L} + 1 )"
    if not c.has(r):
        for t in (x, L, "1"):
            c.need(f"{t} e. RR")
        e = c.th("ltadd1", A=x, B=L, C="1")
        c.bi(e, f"{x} < {L}")
    c.nn0(f"( {x} + 1 )")
    return r


def gtv(c, B, t, simp=None):
    """As ~ agent_gdef2 ` gtval ` , with the values of bound variables
    simplified by ` simp ( c , x ) ` , which returns ( value , fact )."""
    lhs = G1.tv(B, t)
    x = bvarg(t)
    if x is not None:
        e = c.th("tvalnbvar", W=W, V="_V", B=B, F=Z, A=x)
        if simp is not None:
            v, f = simp(c, x)
            return v, chain(c, e, f)
        return f"( {B} ` {x} )", e
    if t in ("1n", "0n"):
        return gtval(c, B, t)
    A, o, Bt = G2.parts3(t)
    lab, st, g, op, cl = G1.SOP[o]
    e1 = c.th(lab, W=W, V="_V", B=B, F=Z, A=A, C=Bt)
    va, ea = gtv(c, B, A, simp)
    vb, eb = gtv(c, B, Bt, simp)
    gg_ = f"( {g} ` {W} )"
    if not c.has(eq(gg_, op)):
        s1 = c.P.s(st, [], f"|- {op} = {gg_}")
        s2 = c.P.s("eqcomi", [s1], f"|- {gg_} = {op}")
        c.add("a1i", [s2], eq(gg_, op))
    new = f"( {va} {op} {vb} )"
    f = eq(split_eq(e1)[1], new)
    c.add("oveq123d", [eq(gg_, op), ea, eb], f)
    c.need(f"{new} e. NN0")
    return new, chain(c, e1, f)


def gev2(c, B, f, simp=None):
    """As ~ agent_gdef2 ` gev ` for atoms and conjunctions, with ` simp `
    as in ` gtv ` ; returns ( meaning , fact )."""
    lhs = sat(B, f)
    mem = f"( {B} e. {D} /\\ {Z} e. {D} )"
    A, o, Bt = G2.parts3(f)
    c.nn0(A)
    c.nn0(Bt)
    if o == "/\\n":
        e1 = c.th("satnanb", W=W, V="_V", A=A, C=Bt, B=B, F=Z)
        ma, fa = gev2(c, B, A, simp)
        mb, fb = gev2(c, B, Bt, simp)
        mean = f"( {ma} /\\ {mb} )"
        f2 = f"( {split_top(e1, '<->')[1]} <-> {mean} )"
        c.add("anbi12d", [fa, fb], f2)
        c.add("bitrd", [e1, f2], f"( {lhs} <-> {mean} )")
        return mean, f"( {lhs} <-> {mean} )"
    lab = {"=n": "satneqb", "<n": "satnltb"}[o]
    e1 = c.th(lab, W=W, V="_V", A=A, C=Bt, B=B, F=Z)
    r0 = split_top(split_top(e1, "<->")[1], "/\\")[1]
    bq = f"( {r0} <-> ( {mem} /\\ {r0} ) )"
    c.add("biantrurd", [mem], bq)
    c.add("bitr4d", [e1, bq], f"( {lhs} <-> {r0} )")
    va, ea = gtv(c, B, A, simp)
    vb, eb = gtv(c, B, Bt, simp)
    if o == "=n":
        mean = f"{va} = {vb}"
        f2 = f"( {r0} <-> {mean} )"
        c.add("eqeq12d", [ea, eb], f2)
    else:
        mid = f"{va} ( lt ` {W} ) {vb}"
        f1 = f"( {r0} <-> {mid} )"
        c.add("breq12d", [ea, eb], f1)
        f3 = c.th("stdnlt", A=va, B=vb)
        mean = f"{va} < {vb}"
        f2 = f"( {r0} <-> {mean} )"
        c.add("bitrd", [f1, f3], f2)
    c.add("bitrd", [f"( {lhs} <-> {r0} )", f2], f"( {lhs} <-> {mean} )")
    return mean, f"( {lhs} <-> {mean} )"


def mt(it, d):
    """The term for the modulus of the beta function, for the index term
    ` it ` ."""
    return f"( ( ( {it} +n 1n ) .n {b(d)} ) +n 1n )"


def p1(x):
    return f"( {x} + 1 )"


def betafm(plus):
    """The beta formula and its meaning; with ` plus ` , for the index
    plus one."""
    it, it1 = b("I"), b(p1("I"))
    iv = "( b ` I )"
    if plus:
        it, it1 = f"( {it} +n 1n )", f"( {it1} +n 1n )"
        iv = f"( {iv} + 1 )"
    f = (f"( ( {b('V')} <n {mt(it, 'D')} ) /\\n ( E.n ` ( {b(p1('C'))} =n "
         f"( ( {b(0)} .n {mt(it1, p1('D'))} ) +n {b(p1('V'))} ) ) ) )")
    m = f"( b ` V ) = ( ( b ` C ) mod ( ( ( {iv} + 1 ) x. ( b ` D ) ) + 1 ) )"
    return f, m, iv


BETAF, BETAM, _ = betafm(False)
BETAF1, BETAM1, _ = betafm(True)
HBETA = f"( ( {fz('C')} /\\ {fz('D')} ) /\\ ( {fz('I')} /\\ {fz('V')} ) )"


def betaf(plus=False):
    F_, M_, iv = betafm(plus)
    P, H, c = start([f"( {fz('C')} /\\ {fz('D')} )",
                     f"( {fz('I')} /\\ {fz('V')} )"])
    for i in ("C", "D", "I", "V"):
        idxf(c, i)
        shlt(c, i, "L")
    c.th("nn0p1gt0", N="L")
    sigs(c, "L", F_)
    fsh3(c, F_)
    zm(c)
    cb = c.sub(f"b e. {M}")
    mapf(cb, "b")
    for i in ("C", "D", "I", "V"):
        ffv(cb, "b", "NN0", "NN0", i)
    G1.GS.stdmap(cb, "b")
    cb.need(f"( b e. {D} /\\ {Z} e. {D} )")
    A1, _, E2 = G2.parts3(F_)
    _, bd = G2.qbody(E2)
    cb.nn0(A1)
    cb.nn0(E2)
    e1 = cb.th("satnanb", W=W, V="_V", A=A1, C=E2, B="b", F=Z)
    m1, f1 = gev2(cb, "b", A1)
    inner, r, cq = gexsat(cb, "b", bd, "q")
    Bq = "( q Consn b )"

    def simp(cc, x):
        if x == "0":
            return "q", cc.th("consn0", A="q", B="b", V="_V", W="_V")
        y = " ".join(x.split()[1:-3])
        return (f"( b ` {y} )",
                cc.th("consnp1", A="q", B="b", K=y, V="_V", W="_V"))
    m2, f2 = gev2(cq, Bq, bd, simp)
    rb = f"( E. q e. NN0 {inner} <-> E. q e. NN0 {m2} )"
    cb.add("rexbidva", [cq.get(f2)], rb)
    g2 = chain_bi(cb, r, rb)
    mean = f"( {m1} /\\ E. q e. NN0 {m2} )"
    f3 = f"( {split_top(e1, '<->')[1]} <-> {mean} )"
    cb.add("anbi12d", [f1, g2], f3)
    g3 = chain_bi(cb, e1, f3)
    dv = cb.th("sigma1pdiv", C="( b ` C )", D="( b ` D )", I=iv,
               V="( b ` V )")
    assert split_top(dv, "<->")[1] == mean, (dv, mean)
    g = f"( {sat('b', F_)} <-> {M_} )"
    cb.add("bitr4d", [g3, dv], g)
    cb.rr(g, "b", M)
    goal = xdef(F_, "L", M_)
    c.need(goal)
    if plus:
        return thm(
            "sigma1pbeta1f",
            "The beta function at the successor of an index as a formula:  "
            "a Sigma-1 formula without free variables at any level ` L ` "
            "with indices ` C , D , I , V ` below ` L ` that holds for a "
            "bound assignment ` b ` exactly when the value at ` V ` is the "
            "beta function of the values at ` C ` and ` D ` and the value "
            "at ` I ` plus one, as ~ sigma1pbetaf .",
            f"|- ( {H} -> {goal} )", P.steps)
    return thm(
        "sigma1pbetaf",
        "Goedel's beta function as a formula:  a Sigma-1 formula without "
        "free variables at any level ` L ` with indices ` C , D , I , V ` "
        "below ` L ` that holds for a bound assignment ` b ` exactly when "
        "the value at ` V ` is the beta function of the values at ` C , D ` "
        "and ` I ` .  It is a conjunction of an order atom and an "
        "existential quantifier over the quotient, by ~ sigma1pdiv .",
        f"|- ( {H} -> {goal} )", P.steps)


def beta_ex(plus=False):
    F_, M_, _ = betafm(plus)
    lab = "sigma1pbeta1f" if plus else "sigma1pbetaf"
    P = G1.GS.Pf()
    lem = P.s(lab, [], f"|- ( {HBETA} -> {xdef(F_, 'L', M_)} )")
    k, st = pack(P, HBETA, "L", F_, M_, lem)
    if plus:
        return thm(
            "sigma1pbeta1",
            "There is a Sigma-1 formula ` q ` without free variables at any "
            "level ` L ` that holds for a bound assignment ` b ` exactly "
            "when the value at ` V ` is Goedel's beta function of the values "
            "at ` C , D ` and the value at ` I ` plus one.  This packages "
            "~ sigma1pbeta1f .",
            f"|- {st}", P.steps)
    return thm(
        "sigma1pbeta",
        "There is a Sigma-1 formula ` q ` without free variables at any "
        "level ` L ` that holds for a bound assignment ` b ` exactly when "
        "the value at ` V ` is Goedel's beta function ~ gbeta of the values "
        "at ` C , D ` and ` I ` .  This packages ~ sigma1pbetaf .",
        f"|- {st}", P.steps)


# 2. Primitive recursion through finite sequences and the beta function.

HH = "( F prRec G )"
PM = "( NN0 ^pm NN0 )"
HFG = f"( F e. {PM} /\\ G e. {PM} )"
HAK = "( A e. NN0 /\\ K e. NN0 )"


def ctx(P, parts):
    """A context with the hypotheses ` parts ` ."""
    H = conj(parts)
    c = C(P, H, parts=parts)
    for p in parts:
        c.splitall(p)
    return c


def dmfz():
    P = G1.GS.Pf()
    ph = f"( {HFG} /\\ A e. NN0 )"

    def X(t):
        return f"( A NCPair {t} ) e. dom {HH}"

    def ps(t):
        return f"( {X(t)} -> A. i e. ( 0 ... {t} ) {X('i')} )"
    hs = [eqhyp(P, ps("x"), "x", v)[1] for v in ("0", "y", "( y + 1 )", "K")]
    s1 = P.s("fz0sn", [], "|- ( 0 ... 0 ) = { 0 }")
    s2 = P.s("raleqi", [s1], f"|- ( A. i e. ( 0 ... 0 ) {X('i')} <-> A. i e. "
             f"{{ 0 }} {X('i')} )")
    _, h0 = eqhyp(P, X("i"), "i", "0")
    s3 = P.s("c0ex", [], "|- 0 e. _V")
    s4 = P.s("ralsng", [h0], f"|- ( 0 e. _V -> ( A. i e. {{ 0 }} {X('i')} <-> "
             f"{X('0')} ) )")
    s5 = P.s("ax-mp", [s3, s4], f"|- ( A. i e. {{ 0 }} {X('i')} <-> "
             f"{X('0')} )")
    s6 = P.s("bitri", [s2, s5], f"|- ( A. i e. ( 0 ... 0 ) {X('i')} <-> "
             f"{X('0')} )")
    s7 = P.s("biimpri", [s6], f"|- {ps('0')}")
    base = P.s("a1i", [s7], f"|- ( {ph} -> {ps('0')} )")
    c = ctx(P, [f"( {ph} /\\ y e. NN0 )", ps("y")])
    y1 = "( y + 1 )"
    cs = c.sub(X(y1))
    e = cs.th("prrecdmsuc", F="F", G="G", A="A", K="y")
    cs.splitall(cs.bi(e, X(y1)))
    a1 = cs.mp(ps("y"))
    _, h1 = eqhyp(P, X("i"), "i", y1)
    sg = f"A. i e. {{ {y1} }} {X('i')}"
    s8 = P.s("ralsng", [h1], f"|- ( {y1} e. _V -> ( {sg} <-> {X(y1)} ) )")
    cs.need(f"{y1} e. _V")
    cs.add("syl", [f"{y1} e. _V", s8], f"( {sg} <-> {X(y1)} )")
    cs.bi(f"( {sg} <-> {X(y1)} )", X(y1))
    U = f"( ( 0 ... y ) u. {{ {y1} }} )"
    u = P.s("ralunb", [], f"|- ( A. i e. {U} {X('i')} <-> ( {a1} /\\ {sg} ) )")
    cs.need(f"( {a1} /\\ {sg} )")
    cs.add("sylibr", [f"( {a1} /\\ {sg} )", u], f"A. i e. {U} {X('i')}")
    e2 = cs.th("elnn0uz", N="y")
    cs.bi(e2, "y e. NN0")
    f = cs.th("fzsuc", N="y", M="0")
    r = f"( A. i e. ( 0 ... {y1} ) {X('i')} <-> A. i e. {U} {X('i')} )"
    cs.add("raleqdv", [f], r)
    cs.bi(r, f"A. i e. {U} {X('i')}")
    c.ex(cs, f"A. i e. ( 0 ... {y1} ) {X('i')}")
    ind = P.s("nn0indd", hs + [base, c.get(ps(y1))],
              f"|- ( ( {ph} /\\ K e. NN0 ) -> {ps('K')} )")
    H = f"( {HFG} /\\ {HAK} )"
    P.s("anasss", [ind], f"|- ( {H} -> {ps('K')} )")
    return thm(
        "sigma1pdmfz",
        "If the primitive recursion of two partial functions is defined at "
        "the code of the pair of ` A ` and ` K ` , it is defined at the "
        "codes of the pairs of ` A ` and the numbers up to ` K ` , by "
        "~ prrecdmsuc and induction.",
        f"|- ( {H} -> {ps('K')} )", P.steps)


def gfv(j, v):
    """The term ` ( G ` ( A NCPair ( j NCPair v ) ) ) ` ."""
    return f"( G ` ( A NCPair ( {j} NCPair {v} ) ) )"


def ral(w, a="A", k="K", g="G"):
    """The recursion condition for the values ` w ( j ) ` ."""
    return (f"A. j e. ( 0 ..^ {k} ) ( {g} ` ( {a} NCPair ( j NCPair "
            f"{w('j')} ) ) ) = {w('( j + 1 )')}")


def wf(w):
    return lambda t: f"( {w} ` {t} )"


def bf(c, d):
    return lambda t: beta(c, d, t)


def seqb(w, a="A", k="K", m="M"):
    """The conditions on the values ` w ( j ) ` ."""
    return (f"( ( F ` {a} ) = {w('0')} /\\ ( {ral(w, a, k)} /\\ {m} = "
            f"{w(k)} ) )")


def rwg(c, j, f):
    """From ` f : V = V' ` , ` gfv ( j , V ) = gfv ( j , V' ) ` ."""
    v, v2 = split_eq(f)
    e1 = eq(f"( {j} NCPair {v} )", f"( {j} NCPair {v2} )")
    c.add("oveq2d", [f], e1)
    e2 = eq(f"( A NCPair ( {j} NCPair {v} ) )",
            f"( A NCPair ( {j} NCPair {v2} ) )")
    c.add("oveq2d", [e1], e2)
    e3 = eq(gfv(j, v), gfv(j, v2))
    c.add("fveq2d", [e2], e3)
    return e3


def ind():
    P = G1.GS.Pf()
    W_ = wf("W")
    WE = f"( ( F ` A ) = {W_('0')} /\\ {ral(W_)} )"
    ph = f"( ( {HFG} /\\ {HAK} ) /\\ {WE} )"

    def hv(t):
        return f"( {HH} ` ( A NCPair {t} ) )"

    def ps(t):
        return f"( {t} <_ K -> {hv(t)} = ( W ` {t} ) )"
    hs = [eqhyp(P, ps("x"), "x", v)[1] for v in ("0", "y", "( y + 1 )", "i")]
    c = ctx(P, [f"( {HFG} /\\ {HAK} )", WE])
    e = c.th("prrecfv0", F="F", G="G", A="A")
    e0 = chain(c, e, f"( F ` A ) = {W_('0')}")
    base = c.add("a1d", [e0], ps("0"))
    cy = ctx(P, [f"( {ph} /\\ y e. NN0 )", ps("y")])
    y1 = "( y + 1 )"
    cs = cy.sub(f"{y1} <_ K")
    e = cs.th("nn0ltp1le", M="y", N="K")
    cs.bi(e, f"{y1} <_ K")
    cs.need("( y e. RR /\\ K e. RR )")
    cs.add("ltled", ["y e. RR", "K e. RR", "y < K"], "y <_ K")
    ih = cs.mp(ps("y"))
    e2 = P.s("elfzo0z", [], "|- ( y e. ( 0 ..^ K ) <-> ( y e. NN0 /\\ K e. ZZ "
             "/\\ y < K ) )")
    cs.th("nn0z", N="K")
    t3 = "( y e. NN0 /\\ K e. ZZ /\\ y < K )"
    cs.need(t3)
    cs.add("sylibr", [t3, e2], "y e. ( 0 ..^ K )")
    v = cs.inst(ral(W_), ["y"])
    sc = cs.th("prrecfvsuc", F="F", G="G", A="A", K="y")
    r = rwg(cs, "y", ih)
    chain(cs, sc, r, v)
    cy.ex(cs, split_top(ps(y1), "->")[1])
    step = cy.get(ps(y1))
    sind = P.s("nn0indd", hs + [base, step],
               f"|- ( ( {ph} /\\ i e. NN0 ) -> {ps('i')} )")
    c.need(ph)
    ci = c.sub("i e. ( 0 ... K )")
    e3 = ("( i e. ( 0 ... K ) <-> ( i e. NN0 /\\ K e. NN0 /\\ i <_ K ) )")
    ci.cl("elfz2nn0", e3)
    ci.splitall(ci.bi(e3, "i e. ( 0 ... K )"))
    ci.add("syl2anc", [ph, "i e. NN0", sind], ps("i"))
    g = ci.mp(ps("i"))
    goal = ci.rr(g, "i", "( 0 ... K )")
    return thm(
        "sigma1pind",
        "Lemma for ~ sigma1pseq :  values ` ( W `` j ) ` that satisfy the "
        "recursion of ` ( F prRec G ) ` at ` A ` are its values at the "
        "codes of the pairs of ` A ` and ` j ` , by ~ prrecfv0 , "
        "~ prrecfvsuc and induction.",
        f"|- ( {ph} -> {goal} )", P.steps)


def fval(c, Fm, x, dom, body, t):
    """Proves ` ( Fm ` t ) = body ( t ) ` for ` Fm = ( x e. dom |-> body ) `
    from ` t e. dom ` ."""
    P = c.P
    new, h = G1.ceq(P, f"{x} = {t}", node(body), x, t)
    d = P.s("eqid", [], f"|- {Fm} = {Fm}")
    vx = P.s("fvex" if node(new)[0] == "fv" else "ovex", [], f"|- {new} e. _V")
    s = P.s("fvmpt", [h, d, vx], f"|- ( {t} e. {dom} -> ( {Fm} ` {t} ) = "
            f"{new} )")
    r = eq(f"( {Fm} ` {t} )", new)
    c.add("syl", [f"{t} e. {dom}", s], r)
    return r


def fmap(c, Fm, x, dom, body, cod, prove):
    """Proves ` Fm : dom --> cod ` with ` prove ( cx ) ` showing ` body e.
    cod ` in the sub context for ` x e. dom ` ."""
    cx = c.sub(f"{x} e. {dom}")
    prove(cx)
    d = c.P.s("eqid", [], f"|- {Fm} = {Fm}")
    r = f"{Fm} : {dom} --> {cod}"
    c.facts[r] = c.P.s("fmptd", [cx.get(f"{body} e. {cod}"), d],
                       f"|- ( {c.s} -> {r} )")
    return r


SEQW = "w : ( 0 ... K ) --> NN0"


def seqf(w):
    return f"( {w} : ( 0 ... K ) --> NN0 /\\ {seqb(wf(w))} )"


def exw(c, Fm):
    """From ` seqf ( Fm ) ` , ` E. w seqf ( w ) ` ."""
    P = c.P
    _, h = eqhyp(P, seqf("w"), "w", Fm)
    s = P.s("spcegv", [h], f"|- ( {Fm} e. _V -> ( {seqf(Fm)} -> E. w "
            f"{seqf('w')} ) )")
    fz_ = P.s("ovex", [], "|- ( 0 ... K ) e. _V")
    m = P.s("mptex", [fz_], f"|- {Fm} e. _V")
    c.add("a1i", [m], f"{Fm} e. _V")
    c.need(seqf(Fm))
    r = f"E. w {seqf('w')}"
    c.add("sylc", [f"{Fm} e. _V", seqf(Fm), s], r)
    return r


def seq():
    P, H, c = start([HFG, HAK])
    X = "( A NCPair K )"
    c.cl("prrecfun", f"Fun {HH}")
    c.cl("prrecss", f"{HH} C_ {X2}")
    c.cl("prrecrnss", f"ran {HH} C_ NN0")
    c.th("ncpaircl", A="A", B="K")
    c.th("0elfz", N="K")
    bi = c.th("nn0fz0", N="K")
    c.bi(bi, "K e. NN0")
    br = f"{X} {HH} M"
    c1 = c.sub(br)
    c1.add("ssbrd", [f"{HH} C_ {X2}"], f"( {br} -> {X} {X2} M )")
    c1.mp(f"( {br} -> {X} {X2} M )")
    bx = P.s("brxp", [], f"|- ( {X} {X2} M <-> ( {X} e. NN0 /\\ M e. NN0 ) )")
    c1.add("sylib", [f"{X} {X2} M", bx], f"( {X} e. NN0 /\\ M e. NN0 )")
    c1.splitall(f"( {X} e. NN0 /\\ M e. NN0 )")
    c1.th("breldmg", A=X, B="M", C="NN0", D="NN0", R=HH)
    d = c1.th("sigma1pdmfz", F="F", G="G", A="A", K="K")
    al = c1.mp(d)
    body = f"( {HH} ` ( A NCPair i ) )"
    Fm = f"( i e. ( 0 ... K ) |-> {body} )"

    def prove(cx):
        cx.inst(al, ["i"])
        cx.th("fvelrn", F=HH, A="( A NCPair i )")
        cx.add("sseldd", [f"ran {HH} C_ NN0", f"{body} e. ran {HH}"],
               f"{body} e. NN0")
    fmap(c1, Fm, "i", "( 0 ... K )", body, "NN0", prove)
    w0 = fval(c1, Fm, "i", "( 0 ... K )", body, "0")
    p0 = c1.th("prrecfv0", F="F", G="G", A="A")
    e0 = chain(c1, w0, p0)
    c1.add("eqcomd", [e0], eq("( F ` A )", f"( {Fm} ` 0 )"))
    wk = fval(c1, Fm, "i", "( 0 ... K )", body, "K")
    fb = c1.th("funbrfv", F=HH, A=X, B="M")
    c1.mp(fb)
    ek = chain(c1, wk, f"( {HH} ` {X} ) = M")
    c1.add("eqcomd", [ek], eq("M", f"( {Fm} ` K )"))
    cj = c1.sub("j e. ( 0 ..^ K )")
    cj.th("elfzofz", K="j", M="0", N="K")
    cj.th("fzofzp1", C="j", A="0", B="K")
    cj.th("elfzonn0", K="j", N="K")
    wj1 = fval(cj, Fm, "i", "( 0 ... K )", body, "( j + 1 )")
    wj = fval(cj, Fm, "i", "( 0 ... K )", body, "j")
    sc = cj.th("prrecfvsuc", F="F", G="G", A="A", K="j")
    a, bb = split_eq(wj)
    cj.add("eqcomd", [wj], eq(bb, a))
    r = rwg(cj, "j", eq(bb, a))
    e = chain(cj, wj1, sc, r)
    g = eq(split_eq(e)[1], split_eq(e)[0])
    cj.add("eqcomd", [e], g)
    cj.rr(g, "j", "( 0 ..^ K )")
    ex_ = exw(c1, Fm)
    c.ex(c1, ex_)
    c2 = c.sub(seqf("w"))
    c2.splitall(seqf("w"))
    i_ = c2.th("sigma1pind", F="F", G="G", A="A", K="K", W="w")
    vk = c2.inst(i_, ["K"])
    c2.add("eqtr4d", [vk, eq("M", "( w ` K )")], eq(f"( {HH} ` {X} )", "M"))
    ffv(c2, "w", "( 0 ... K )", "NN0", "K")
    c2.add("eqeltrd", [eq("M", "( w ` K )"), "( w ` K ) e. NN0"], "M e. NN0")
    fv = c2.th("sigma1pfvbr", F=HH, A=X, B="M")
    c2.bi(fv, eq(f"( {HH} ` {X} )", "M"))
    c.ex(c2, br)
    c.facts[f"( {ex_} -> {br} )"] = P.s(
        "exlimdv", [c.get(f"( {seqf('w')} -> {br} )")],
        f"|- ( {H} -> ( {ex_} -> {br} ) )")
    goal = f"( {br} <-> {ex_} )"
    c.add("impbid", [f"( {br} -> {ex_} )", f"( {ex_} -> {br} )"], goal)
    return thm(
        "sigma1pseq",
        "Primitive recursion through finite sequences:  ` ( F prRec G ) ` "
        "relates the code of the pair of ` A ` and ` K ` to ` M ` exactly "
        "when there is a finite sequence ` w ` on ` ( 0 ... K ) ` that "
        "starts with ` ( F `` A ) ` , follows the recursion with ` G ` and "
        "ends with ` M ` .  This holds for partial functions ` F ` and "
        "` G ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def rrj(cm, gm):
    """From ` gm ` in the sub context for ` m e. ( 0 ..^ K ) ` , the
    quantified fact over ` j ` in the parent (the parent may contain a
    quantifier over ` j ` )."""
    P = cm.P
    r = cm.rr(gm, "m", "( 0 ..^ K )")
    p = cm.parent
    gj = tsub(gm, {"m": "j"})
    _, h = eqhyp(P, gm, "m", "j")
    t = f"A. j e. ( 0 ..^ K ) {gj}"
    s = P.s("cbvralvw", [h], f"|- ( {r} <-> {t} )")
    p.add("sylib", [r, s], t)
    return t


def betarec():
    P, H, c = start([HFG, HAK])
    c.th("0elfz", N="K")
    bi = c.th("nn0fz0", N="K")
    c.bi(bi, "K e. NN0")
    s = c.th("sigma1pseq", F="F", G="G", A="A", K="K", M="M")
    EXB = f"E. c e. NN0 E. d e. NN0 {seqb(bf('c', 'd'))}"
    EW = f"E. w {seqf('w')}"
    cw = c.sub(seqf("w"))
    cw.splitall(seqf("w"))
    g = cw.th("gbeta", N="K", F="w")
    ALLB = f"A. i e. ( 0 ... K ) {beta('c', 'd', 'i')} = ( w ` i )"
    ALL2 = f"E. c e. NN0 E. d e. NN0 {ALLB}"
    assert g == ALL2, g
    cc = cw.sub("c e. NN0")
    cd = cc.sub("d e. NN0")
    ca = cd.sub(ALLB)
    b0 = ca.inst(ALLB, ["0"])
    ca.add("eqtr4d", [eq("( F ` A )", "( w ` 0 )"), b0],
           eq("( F ` A )", beta("c", "d", "0")))
    bk = ca.inst(ALLB, ["K"])
    ca.add("eqtr4d", [eq("M", "( w ` K )"), bk], eq("M", beta("c", "d", "K")))
    cj = ca.sub("m e. ( 0 ..^ K )")
    cj.th("elfzofz", K="m", M="0", N="K")
    cj.th("fzofzp1", C="m", A="0", B="K")
    bj = cj.inst(ALLB, ["m"])
    bj1 = cj.inst(ALLB, ["( m + 1 )"])
    rj = cj.inst(ral(wf("w")), ["m"])
    r = rwg(cj, "m", bj)
    e = chain(cj, r, rj)
    g2 = eq(gfv("m", beta("c", "d", "m")), beta("c", "d", "( m + 1 )"))
    cj.add("eqtr4d", [e, bj1], g2)
    rrj(cj, g2)
    B_ = seqb(bf("c", "d"))
    ca.need(B_)
    cd.ex(ca, B_)
    cc.add("reximdva", [cd.get(f"( {ALLB} -> {B_} )")],
           f"( E. d e. NN0 {ALLB} -> E. d e. NN0 {B_} )")
    cw.add("reximdva", [cc.get(f"( E. d e. NN0 {ALLB} -> E. d e. NN0 {B_} )")],
           f"( {ALL2} -> {EXB} )")
    cw.mp(f"( {ALL2} -> {EXB} )")
    c.ex(cw, EXB)
    c.facts[f"( {EW} -> {EXB} )"] = P.s(
        "exlimdv", [c.get(f"( {seqf('w')} -> {EXB} )")],
        f"|- ( {H} -> ( {EW} -> {EXB} ) )")
    c2 = c.sub("( c e. NN0 /\\ d e. NN0 )")
    c2.splitall("( c e. NN0 /\\ d e. NN0 )")
    cb = c2.sub(B_)
    cb.splitall(B_)
    body = beta("c", "d", "i")
    Fm = f"( i e. ( 0 ... K ) |-> {body} )"

    def prove(cx):
        cx.th("elfznn0", K="i", N="K")
        cx.th("gbetamodcl", C="c", D="d", I="i")
    fmap(cb, Fm, "i", "( 0 ... K )", body, "NN0", prove)
    w0 = fval(cb, Fm, "i", "( 0 ... K )", body, "0")
    cb.add("eqtr4d", [eq("( F ` A )", beta("c", "d", "0")), w0],
           eq("( F ` A )", f"( {Fm} ` 0 )"))
    wk = fval(cb, Fm, "i", "( 0 ... K )", body, "K")
    cb.add("eqtr4d", [eq("M", beta("c", "d", "K")), wk],
           eq("M", f"( {Fm} ` K )"))
    cj = cb.sub("m e. ( 0 ..^ K )")
    cj.th("elfzofz", K="m", M="0", N="K")
    cj.th("fzofzp1", C="m", A="0", B="K")
    wj1 = fval(cj, Fm, "i", "( 0 ... K )", body, "( m + 1 )")
    wj = fval(cj, Fm, "i", "( 0 ... K )", body, "m")
    a, bb = split_eq(wj)
    r = rwg(cj, "m", wj)
    rj = cj.inst(ral(bf("c", "d")), ["m"])
    g3 = eq(gfv("m", a), f"( {Fm} ` ( m + 1 ) )")
    e = chain(cj, r, rj)
    cj.add("eqtr4d", [e, wj1], g3)
    rrj(cj, g3)
    exw(cb, Fm)
    c2.ex(cb, EW)
    c.facts[f"( {EXB} -> {EW} )"] = P.s(
        "rexlimdvva", [c2.get(f"( {B_} -> {EW} )")],
        f"|- ( {H} -> ( {EXB} -> {EW} ) )")
    c.add("impbid", [f"( {EW} -> {EXB} )", f"( {EXB} -> {EW} )"],
          f"( {EW} <-> {EXB} )")
    goal = chain_bi(c, s, f"( {EW} <-> {EXB} )")
    return thm(
        "sigma1pbetarec",
        "Primitive recursion through Goedel's beta function:  "
        "` ( F prRec G ) ` relates the code of the pair of ` A ` and ` K ` "
        "to ` M ` exactly when there are ` c ` and ` d ` whose beta values "
        "start with ` ( F `` A ) ` , follow the recursion with ` G ` and "
        "end with ` M ` , by ~ sigma1pseq and ~ gbeta .  This holds for "
        "partial functions ` F ` and ` G ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def exb(a, k, m):
    return f"E. c e. NN0 E. d e. NN0 {seqb(bf('c', 'd'), a, k, m)}"


def pairl():
    P, H, c = start([HFG, "X e. NN0"])
    body = f"( X = ( a NCPair k ) /\\ {exb('a', 'k', 'Y')} )"
    EX = f"E. a e. NN0 E. k e. NN0 {body}"
    br = f"X {HH} Y"
    a0, k0 = "( NC1st ` X )", "( NC2nd ` X )"
    c.th("nc1stcl", N="X")
    c.th("nc2ndcl", N="X")
    e = c.th("ncpair1st2nd", N="X")
    c.add("eqcomd", [e], eq("X", f"( {a0} NCPair {k0} )"))
    c1 = c.sub(br)
    t = f"( {br} <-> ( {a0} NCPair {k0} ) {HH} Y )"
    c1.add("breq1d", [eq("X", f"( {a0} NCPair {k0} )")], t)
    c1.bi(t, br)
    r = c1.th("sigma1pbetarec", F="F", G="G", A=a0, K=k0, M="Y")
    c1.bi(r, f"( {a0} NCPair {k0} ) {HH} Y")
    b1, h1 = eqhyp(P, body, "a", a0)
    b2, h2 = eqhyp(P, b1, "k", k0)
    c1.need(b2)
    c1.app("rspc2ev", [f"{a0} e. NN0", f"{k0} e. NN0", b2], EX, hyps=[h1, h2])
    c.ex(c1, EX)
    c2 = c.sub("( a e. NN0 /\\ k e. NN0 )")
    c2.splitall("( a e. NN0 /\\ k e. NN0 )")
    cb = c2.sub(body)
    cb.splitall(body)
    r = cb.th("sigma1pbetarec", F="F", G="G", A="a", K="k", M="Y")
    cb.bi(r, exb("a", "k", "Y"))
    t = f"( {br} <-> ( a NCPair k ) {HH} Y )"
    cb.add("breq1d", ["X = ( a NCPair k )"], t)
    cb.bi(t, f"( a NCPair k ) {HH} Y")
    c2.ex(cb, br)
    c.facts[f"( {EX} -> {br} )"] = P.s(
        "rexlimdvva", [c2.get(f"( {body} -> {br} )")],
        f"|- ( {H} -> ( {EX} -> {br} ) )")
    goal = f"( {br} <-> {EX} )"
    c.add("impbid", [f"( {br} -> {EX} )", f"( {EX} -> {br} )"], goal)
    return thm(
        "sigma1ppair",
        "Primitive recursion through Goedel's beta function, with the "
        "argument ` X ` written as the code of a pair, by ~ sigma1pbetarec "
        "and ~ ncpair1st2nd .",
        f"|- ( {H} -> {goal} )", P.steps)


# 3. The defining formula of primitive recursion.

def crw(c, n, mp):
    """Rewrites the class node ` n ` with the facts ` t = v ` in ` mp `
    (keyed by ` t ` ); returns ( new text , fact or None )."""
    t = G1.txt(n)
    if t in mp:
        return split_eq(mp[t])[1], mp[t]
    if n[0] == "fv":
        a2, fa = crw(c, n[3], mp)
        if fa is None:
            return t, None
        new = f"( {G1.txt(n[2])} ` {a2} )"
        c.add("fveq2d", [fa], eq(t, new))
        return new, eq(t, new)
    if n[0] == "ov":
        A2, fa = crw(c, n[2], mp)
        B2, fb = crw(c, n[4], mp)
        if fa is None and fb is None:
            return t, None
        new = f"( {A2} {G1.txt(n[3])} {B2} )"
        if fa is None:
            c.add("oveq2d", [fb], eq(t, new))
        elif fb is None:
            c.add("oveq1d", [fa], eq(t, new))
        else:
            c.add("oveq12d", [fa, fb], eq(t, new))
        return new, eq(t, new)
    return t, None


def wrw(c, text, mp):
    """Proves ` ( text <-> text' ) ` for an atomic formula ` text ` ."""
    n = G1.parse(text)
    assert n[0] == "rel", text
    rel, a, bb = n[2:5]
    A2, fa = crw(c, a, mp)
    B2, fb = crw(c, bb, mp)
    r = G1.txt(rel)
    new = f"{A2} {r} {B2}"
    f = f"( {text} <-> {new} )"
    pre = "eqeq" if r == "=" else "breq"
    if fa is None and fb is None:
        c.add("biidd", [], f)
    elif fa is None:
        c.add(pre + "2d", [fb], f)
    elif fb is None:
        c.add(pre + "1d", [fa], f)
    else:
        c.add(pre + "12d", [fa, fb], f)
    return f


def useq3(c, B, q, mean, mp):
    """From ` alof ( q , mean ) ` , ` ( sat ( B , q ) <-> m ) ` with the
    values in ` mp ` substituted; returns ( m , fact )."""
    r = c.inst(alof(q, mean), [B])
    m0 = split_top(r, "<->")[1]
    f = wrw(c, m0, mp)
    g = chain_bi(c, r, f)
    return split_top(g, "<->")[1], g


def vmap(c, hs, base, ks):
    """The facts ` ( L ` k ) = v ` for the list ` L ` of the heads ` hs `
    in front of ` B ` , with ` base [ j ] ` the fact for ` ( B ` j ) ` ."""
    L = lst(hs, "B")
    out = {}
    for k in ks:
        f = gconsat(c, hs, "B", k)
        if k >= len(hs):
            f = chain(c, f, base[k - len(hs)])
        out[f"( {L} ` {k} )"] = f
    return out


def smap(mp, L):
    """The function ` simp ` of ` gtv ` from the facts ` mp ` ."""
    def simp(c, x):
        f = mp[f"( {L} ` {x} )"]
        return split_eq(f)[1], f
    return simp


def nn0v(c, v):
    """Proves ` v e. NN0 ` for a beta value or a pair."""
    if c.has(f"{v} e. NN0"):
        return
    n = node(v)
    if n[0] == "ov" and G1.txt(n[3]) == "mod":
        cc = G1.txt(n[2])
        m = node(G1.txt(n[4]))
        prod = node(G1.txt(m[2]))
        i1 = node(G1.txt(prod[2]))
        for t in (cc, G1.txt(prod[4]), G1.txt(i1[2])):
            nn0v(c, t)
        c.th("gbetamodcl", C=cc, D=G1.txt(prod[4]), I=G1.txt(i1[2]))
    elif n[0] == "ov" and G1.txt(n[3]) == "NCPair":
        nn0v(c, G1.txt(n[2]))
        nn0v(c, G1.txt(n[4]))
        c.th("ncpaircl", A=G1.txt(n[2]), B=G1.txt(n[4]))
    else:
        c.nn0(v)


def lvl(cp, Bp, var, Af, Rf, ma, mr, el=True):
    """For ` ( E.n ` ( Af /\\n Rf ) ) ` at the assignment ` Bp ` :  the
    meanings ` ma ( cv , Bv ) ` and ` mr ( cv , Bv ) ` of the parts give
    the meaning of the quantified formula, with the variable eliminated
    when ` el ` and the meaning of ` Af ` is an equation for it."""
    bd = f"( {Af} /\\n {Rf} )"
    inner, r, cv = gexsat(cp, Bp, bd, var)
    Bv = f"( {var} Consn {Bp} )"
    mA, fA = ma(cv, Bv)
    mR, fR = mr(cv, Bv)
    m = conj2(cv, Bv, Af, Rf, mA, fA, mR, fR)
    mean = split_top(m, "<->")[1]
    rb = f"( E. {var} e. NN0 {inner} <-> E. {var} e. NN0 {mean} )"
    cp.add("rexbidva", [cv.get(m)], rb)
    g = chain_bi(cp, r, rb)
    if el:
        v, val = split_eq(mA)
        assert v == var, mA
        nn0v(cp, val)
        st = elim(cp, var, val, mR)
        g = chain_bi(cp, g, st)
    return split_top(g, "<->")[1], g


def exlvl(cp, Bp, var, bd, mb):
    """For ` ( E.n ` bd ) ` without elimination."""
    inner, r, cv = gexsat(cp, Bp, bd, var)
    Bv = f"( {var} Consn {Bp} )"
    m0, f0 = mb(cv, Bv)
    rb = f"( E. {var} e. NN0 {inner} <-> E. {var} e. NN0 {m0} )"
    cp.add("rexbidva", [cv.get(f0)], rb)
    g = chain_bi(cp, r, rb)
    return split_top(g, "<->")[1], g


def bm(v, c_, d_, i_):
    """The meaning of a beta formula with the given indices."""
    return (f"( b ` {v} ) = ( ( b ` {c_} ) mod ( ( ( ( b ` {i_} ) + 1 ) x. "
            f"( b ` {d_} ) ) + 1 ) )")


def ncm(k, i, j):
    return f"( b ` {k} ) = ( ( b ` {i} ) NCPair ( b ` {j} ) )"


def rnest(xs):
    """Right nested conjunction."""
    return xs[0] if len(xs) == 1 else f"( {xs[0]} /\\ {rnest(xs[1:])} )"


def sigs_(fs):
    return rnest([f"{lv} Sigma1n {q}" for q, lv, _, _ in fs])


def als_(fs):
    return rnest([alof(q, m) for q, _, m, _ in fs])


def startn(parts):
    """As ` start ` with the hypotheses nested to the right."""
    if len(parts) <= 2:
        return start(parts)
    P = G1.GS.Pf()
    H = rnest(parts)
    c = ctx(P, [parts[0], rnest(parts[1:])])
    return P, H, c


def shfz(c, x, L):
    """From the facts of ` idxf ` for ` x ` below ` L ` , the same for
    ` ( x + 1 ) ` below ` ( L + 1 ) ` ."""
    x1, L1 = p1(x), p1(L)
    r = fz(x1, L1)
    if c.has(r):
        return r
    shlt(c, x, L)
    c.nn0(x1)
    if not c.has(f"{L1} e. NN"):
        c.th("peano2nn", A=L)
    c.nn0(L1)
    t3 = f"( {x1} e. NN0 /\\ {L1} e. NN /\\ {x1} < {L1} )"
    c.need(t3)
    e = c.P.s("elfzo0", [], f"|- ( {r} <-> {t3} )")
    c.add("sylibr", [t3, e], r)
    return r


def zfz(c, L):
    """` 0 e. ( 0 ..^ L ) ` from ` L e. NN ` ."""
    r = fz("0", L)
    if c.has(r):
        return r
    c.th("nngt0", A=L)
    t3 = f"( 0 e. NN0 /\\ {L} e. NN /\\ 0 < {L} )"
    c.need(t3)
    e = c.P.s("elfzo0", [], f"|- ( {r} <-> {t3} )")
    c.add("sylibr", [t3, e], r)
    return r


def ofz(c, L):
    """` 1 e. ( 0 ..^ ( L + 1 ) ) ` from ` L e. NN ` ."""
    L1 = p1(L)
    r = fz("1", L1)
    if c.has(r):
        return r
    c.th("nngt0", A=L)
    c.need("0 < " + L)
    shlt(c, "0", L)
    e = c.P.s("0p1e1", [], "|- ( 0 + 1 ) = 1")
    f = f"( ( 0 + 1 ) < {L1} <-> 1 < {L1} )"
    c.add("a1i", [e], "( 0 + 1 ) = 1")
    c.add("breq1d", ["( 0 + 1 ) = 1"], f)
    c.bi(f, f"( 0 + 1 ) < {L1}")
    if not c.has(f"{L1} e. NN"):
        c.th("peano2nn", A=L)
    t3 = f"( 1 e. NN0 /\\ {L1} e. NN /\\ 1 < {L1} )"
    c.need(t3)
    e = c.P.s("elfzo0", [], f"|- ( {r} <-> {t3} )")
    c.add("sylibr", [t3, e], r)
    return r


def xparts(x):
    """The level, formula, meaning and quantified part of an ` xdef ` ."""
    left, al = split_top(x, "/\\")
    sg, _ = split_top(left, "/\\")
    lev, f = sg.split(" Sigma1n ", 1)
    mean = split_top(al[len(f"A. b e. {M} "):], "<->")[1]
    return lev, f, mean


def cval(c, hs, tail, idx):
    """Proves ` ( lst ( hs , tail ) ` idx ) = v ` for a numeral or an
    index ` ( x + 1 ) ` ; returns the fact."""
    if re.fullmatch(r"\d+", idx):
        return gconsat(c, hs, tail, int(idx))
    m = re.fullmatch(r"\( (.*) \+ 1 \)", idx)
    x = m.group(1)
    rest = lst(hs[1:], tail)
    e1 = c.th("consnp1", A=hs[0], B=rest, K=x, V="_V", W="_V")
    if len(hs) > 1:
        return chain(c, e1, cval(c, hs[1:], tail, x))
    return e1


def cmap(c, hs, tail, idxs):
    L = lst(hs, tail)
    return {f"( {L} ` {i} )": cval(c, hs, tail, i) for i in idxs}


QI = ["Q", "A", "J", "C", "D"]
HQ = (f"( ( {fz('Q')} /\\ {fz('A')} ) /\\ ( {fz('J')} /\\ ( {fz('C')} "
      f"/\\ {fz('D')} ) ) )")


def qmean(B):
    return (f"( {B} ` Q ) = ( ( {B} ` A ) NCPair ( ( {B} ` J ) NCPair "
            f"{beta(f'( {B} ` C )', f'( {B} ` D )', f'( {B} ` J )')} ) )")


def qparts(c):
    """The facts on the indices and the parts of the formula for
    ` sigma1pqf ` ; returns ( formula , xdefs )."""
    L1, L2 = p1("L"), p1(p1("L"))
    for x in QI:
        idxf(c, x)
        shfz(c, x, "L")
        shfz(c, p1(x), L1)
    zfz(c, L1)
    zfz(c, L2)
    ofz(c, L1)
    xb = c.th("sigma1pbetaf", L=L1, C=p1("C"), D=p1("D"), I=p1("J"), V="0")
    xn1 = c.th("sigma1mncpf", K="0", I=p1(p1("J")), J="1", L=L2)
    xn2 = c.th("sigma1mncpf", K=p1(p1("Q")), I=p1(p1("A")), J="0", L=L2)
    for x in (xb, xn1, xn2):
        c.splitall(x)
    BB, N1, N2 = (xparts(x)[1] for x in (xb, xn1, xn2))
    QF = f"( E.n ` ( {BB} /\\n ( E.n ` ( {N1} /\\n {N2} ) ) ) )"
    return QF, (xb, xn1, xn2)


def qfl():
    P, H, c = start([HQ, f"B e. {M}"])
    QF, xs = qparts(c)
    (_, BB, mB), (_, N1, mN1), (_, N2, mN2) = (xparts(x) for x in xs)
    sigs(c, "L", QF)
    memb(c, "B")
    mapf(c, "B")
    for x in QI:
        ffv(c, "B", "NN0", "NN0", x)

    def ma(cv, Bv):
        mp = cmap(cv, ["v"], "B", ["0", p1("C"), p1("D"), p1("J")])
        return useq3(cv, Bv, BB, mB, mp)

    def ma1(cp, Bp):
        mp = cmap(cp, ["p", "v"], "B", ["0", "1", p1(p1("J"))])
        return useq3(cp, Bp, N1, mN1, mp)

    def mr1(cp, Bp):
        mp = cmap(cp, ["p", "v"], "B", ["0", p1(p1("Q")), p1(p1("A"))])
        return useq3(cp, Bp, N2, mN2, mp)

    def mr(cv, Bv):
        return lvl(cv, Bv, "p", N1, N2, ma1, mr1)
    _, bd = G2.qbody(QF)
    A_, _, R_ = G2.parts3(bd)
    m, g = lvl(c, "B", "v", A_, R_, ma, mr)
    assert m == qmean("B"), (m, qmean("B"))
    return thm(
        "sigma1pqfl",
        "Lemma for ~ sigma1pqf :  the meaning of the formula for the code "
        "of the pair of a value with the pair of a second value and a beta "
        "value.",
        f"|- ( {H} -> {g} )", P.steps)


def qf():
    P, H, c = start([HQ])
    QF, xs = qparts(c)
    sigs(c, "L", QF)
    fsh3(c, QF)
    cb = c.sub(f"b e. {M}")
    g = cb.th("sigma1pqfl", Q="Q", A="A", J="J", C="C", D="D", L="L", B="b")
    cb.rr(g, "b", M)
    goal = xdef(QF, "L", qmean("b"))
    c.need(goal)
    thm("sigma1pqf",
        "A Sigma-1 formula without free variables at any level ` L ` with "
        "indices ` Q , A , J , C , D ` below ` L ` that holds for a bound "
        "assignment ` b ` exactly when the value at ` Q ` is the code of "
        "the pair of the value at ` A ` with the pair of the value at ` J ` "
        "and the beta value of the values at ` C , D , J ` .  It has two "
        "existential quantifiers, over the beta value and over the inner "
        "pair, and uses ~ sigma1pbetaf and ~ sigma1mncpf .",
        f"|- ( {H} -> {goal} )", P.steps)
    P = G1.GS.Pf()
    lem = P.s("sigma1pqf", [], f"|- ( {H} -> {goal} )")
    k, st = pack(P, H, "L", QF, qmean("b"), lem)
    return thm(
        "sigma1pq",
        "There is a Sigma-1 formula ` q ` without free variables at any "
        "level ` L ` that holds for a bound assignment ` b ` exactly when "
        "the value at ` Q ` is the code of the pair of the value at ` A ` "
        "with the pair of the value at ` J ` and the beta value of the "
        "values at ` C , D , J ` .  This packages ~ sigma1pqf .",
        f"|- {st}", P.steps)


def tsub(text, m):
    return " ".join(m.get(w, w) for w in text.split())


def comp(label, var, letter, m):
    """The ` xdef ` of the formula from the existence theorem ` label `
    instantiated by ` m ` , with the formula named ` letter ` ; returns
    ( existence statement for ` var ` , xdef , level , meaning )."""
    st = tsub(G1.GS.lem(label), dict(m, q=var))
    ant, ex_ = split_top(st, "->")
    assert ex_.startswith(f"E. {var} "), ex_
    xd = tsub(ex_[len(f"E. {var} "):], {var: letter})
    lev, f, mean = xparts(xd)
    assert f == letter
    return st, xd, lev, mean


COMPS = [
    ("sigma1mncp", "l", "L", dict(K="2", I="1", J="0", L="4")),
    ("sigma1pbeta", "e", "E", dict(V="0", C="3", D="2", I="1", L="8")),
    ("sigma1mren", "h", "H", dict(F="F", I="5", J="0", L="8")),
    ("sigma1pbeta", "i", "I", dict(V="5", C="1", D="0", I="2", L="6")),
    ("sigma1pq", "q", "Q", dict(Q="0", A="5", J="1", C="3", D="2", L="8")),
    ("sigma1pbeta1", "s", "S", dict(V="0", C="4", D="3", I="2", L="9")),
    ("sigma1mren", "t", "T", dict(F="G", I="1", J="0", L="9"))]
CX = {}
MN = {}


def setup():
    for x in COMPS:
        CX[x[2]] = comp(*x)
        MN[x[2]] = CX[x[2]][3]


def sgs(ks):
    return rnest([f"{CX[k][2]} Sigma1n {k}" for k in ks])


def als(ks):
    return rnest([alof(k, MN[k]) for k in ks])


Z0 = f"( {b(0)} =n 0n )"
INNER = "( E.n ` ( Q /\\n ( E.n ` ( S /\\n T ) ) ) )"
LOOP = f"( A.n ` ( ( {b(0)} -.<n ( TBSh ` {b(2)} ) ) \\/n {INNER} ) )"
FZ = f"( E.n ` ( {Z0} /\\n ( E.n ` ( E /\\n H ) ) ) )"
BODY6 = f"( {FZ} /\\n ( {LOOP} /\\n I ) )"
BODYK = f"( L /\\n ( E.n ` ( E.n ` {BODY6} ) ) )"
PHI = f"( E.n ` ( E.n ` {BODYK} ) )"
K1 = ["Q", "S", "T"]
K2 = ["E", "H", "I"] + K1
K3 = ["L"] + K2


def bmap(base):
    return {f"( B ` {k} )": f for k, f in base.items()}


def l1():
    base = {0: "( B ` 0 ) = J", 1: "( B ` 1 ) = D", 2: "( B ` 2 ) = C",
            4: "( B ` 4 ) = A"}
    BV = (f"( B e. {M} /\\ ( ( {base[0]} /\\ {base[1]} ) /\\ ( {base[2]} "
          f"/\\ {base[4]} ) ) )")
    P, H, c = startn(["Fun G", sgs(K1), als(K1), BV])
    sig2(c, "7", INNER)
    memb(c, "B")
    for k, v in ((0, "J"), (1, "D"), (2, "C"), (4, "A")):
        nn0of(c, "B", k, v)

    def alm(q, hs, ks):
        def f(cv, Bv):
            return useq3(cv, Bv, q, MN[q], vmap(cv, hs, base, ks))
        return f

    def mt_(cv, Bv):
        m, g = alm("T", ["w", "q"], [1, 0])(cv, Bv)
        assert m == "q G w", m
        cv.need("w e. NN0")
        fv = cv.th("sigma1pfvbr", F="G", A="q", B="w")
        r = f"( {split_top(g, '<->')[0]} <-> ( G ` q ) = w )"
        cv.add("bitr4d", [g, fv], r)
        return "( G ` q ) = w", r

    def mr(cv, Bv):
        return lvl(cv, Bv, "w", "S", "T", alm("S", ["w", "q"], [0, 4, 2, 3]),
                   mt_)
    m, g = lvl(c, "B", "q", "Q", "( E.n ` ( S /\\n T ) )",
               alm("Q", ["q"], [0, 5, 1, 3, 2]), mr)
    goal = eq(gfv("J", beta("C", "D", "J")), beta("C", "D", "( J + 1 )"))
    assert m == goal, (m, goal)
    return thm(
        "sigma1pl1",
        "Lemma for ~ sigma1prrec :  the formula inside the bounded universal "
        "quantifier of the defining formula of primitive recursion, with "
        "existential quantifiers over the argument ` q ` of ` G ` and the "
        "next beta value ` w ` , holds for ` B ` exactly when ` G ` maps "
        "the code of ` A ` with ` J ` and the beta value at ` J ` to the "
        "beta value at ` J + 1 ` .",
        f"|- ( {H} -> {g} )", P.steps)


def l2():
    base = {0: "( B ` 0 ) = D", 1: "( B ` 1 ) = C", 2: "( B ` 2 ) = K",
            3: "( B ` 3 ) = A", 5: "( B ` 5 ) = Y"}
    BV = (f"( B e. {M} /\\ ( ( {base[0]} /\\ {base[1]} ) /\\ ( {base[2]} "
          f"/\\ ( {base[3]} /\\ {base[5]} ) ) ) )")
    P, H, c = startn(["( Fun F /\\ Fun G )", sgs(K2), als(K2), BV])
    sig2(c, "6", BODY6)
    G1.GS.R.up(c, INNER, 6)
    memb(c, "B")
    for k, v in ((0, "D"), (1, "C"), (2, "K"), (3, "A"), (5, "Y")):
        nn0of(c, "B", k, v)

    def alm(q, hs, ks):
        def f(cv, Bv):
            return useq3(cv, Bv, q, MN[q], vmap(cv, hs, base, ks))
        return f

    def mz(cz, Bz):
        mp = vmap(cz, ["z"], base, [0])
        return gev2(cz, Bz, Z0, smap(mp, Bz))

    def mh(cv, Bv):
        m, g = alm("H", ["u", "z"], [5, 0])(cv, Bv)
        assert m == "A F u", m
        cv.need("u e. NN0")
        fv = cv.th("sigma1pfvbr", F="F", A="A", B="u")
        r = f"( {split_top(g, '<->')[0]} <-> ( F ` A ) = u )"
        cv.add("bitr4d", [g, fv], r)
        return "( F ` A ) = u", r

    def mu(cz, Bz):
        return lvl(cz, Bz, "u", "E", "H", alm("E", ["u", "z"], [0, 3, 2, 1]),
                   mh)
    _, bd = G2.qbody(FZ)
    A_, _, R_ = G2.parts3(bd)
    mf, kf = lvl(c, "B", "z", Z0, R_, mz, mu)
    rz = c.th("rznsalsat", E="B", F=Z, A=b(2), N="6", P=INNER, i="j")
    ty0 = c.th("tvalnbvar", W=W, V="_V", B="B", F=Z, A="2")
    ty = chain(c, ty0, base[2])
    cm = c.sub("j e. NN0")
    Bj = "( j Consn B )"
    cm.th("consncl", A="j", X="NN0", B="B")
    vmap(cm, ["j"], base, [0, 1, 2, 4])
    l = cm.th("sigma1pl1", G="G", Q="Q", S="S", T="T", B=Bj, J="j", D="D",
              C="C", A="A")
    GJ = split_top(l, "<->")[1]
    tvB = split_eq(ty)[0]
    lt = f"( j < {tvB} <-> j < K )"
    cm.add("breq2d", [ty], lt)
    imp_ = f"( ( j < {tvB} -> {sat(Bj, INNER)} ) <-> ( j < K -> {GJ} ) )"
    cm.add("imbi12d", [lt, l], imp_)
    lhs, rhs = split_top(imp_, "<->")
    ra = f"( A. j e. NN0 {lhs} <-> A. j e. NN0 {rhs} )"
    c.add("ralbidva", [cm.get(imp_)], ra)
    c.th("nn0z", N="K")
    fz_ = c.th("sigma1mralfzo", N="K", ph=GJ, m="j")
    AL = ral(bf("C", "D"))
    assert split_top(fz_, "<->")[0] == AL, fz_
    k5 = chain_bi(c, rz, ra)
    kl = f"( {split_top(k5, '<->')[0]} <-> {AL} )"
    c.add("bitr4d", [k5, fz_], kl)
    mi, ki = useq3(c, "B", "I", MN["I"], bmap(base))
    s3 = conj2(c, "B", LOOP, "I", AL, kl, mi, ki)
    s2 = conj2(c, "B", FZ, f"( {LOOP} /\\n I )", mf, kf, f"( {AL} /\\ {mi} )",
               s3)
    goal = f"( {sat('B', BODY6)} <-> {seqb(bf('C', 'D'), 'A', 'K', 'Y')} )"
    assert s2 == goal, (s2, goal)
    return thm(
        "sigma1pl2",
        "Lemma for ~ sigma1prrec :  the body of the defining formula of "
        "primitive recursion holds for ` B ` with the values "
        "` D , C , K , A , Y ` at the indices ` 0 , 1 , 2 , 3 , 5 ` exactly "
        "when the beta values of ` C ` and ` D ` start with ` ( F `` A ) ` , "
        "follow the recursion with ` G ` up to ` K ` and end with ` Y ` , by "
        "~ sigma1pl1 and ~ rznsalsat .",
        f"|- ( {H} -> {goal} )", P.steps)


def l3():
    P, H, c = startn(["( Fun F /\\ Fun G )", sgs(K3), als(K3),
                      "( x e. NN0 /\\ y e. NN0 )"])
    sig2(c, "2", PHI)
    _, BA = G2.qbody(PHI)
    ina, ra_, ca = exsat(c, ["x", "y"], BA, "a")
    _, BK = G2.qbody(BA)
    ink, rk, ck = exsat(ca, ["a", "x", "y"], BK, "k")
    xs = ["k", "a", "x", "y"]
    Ek = asg(ck, xs)
    mp = {f"( {Ek} ` {i} )": consat(ck, xs, i) for i in (0, 1, 2)}
    ml, kl = useq3(ck, Ek, "L", MN["L"], mp)
    E2 = f"( E.n ` ( E.n ` {BODY6} ) )"
    inc, rc, cc = exsat(ck, xs, f"( E.n ` {BODY6} )", "c")
    xs5 = ["c"] + xs
    ind_, rd, cd = exsat(cc, xs5, BODY6, "d")
    xs6 = ["d"] + xs5
    E6 = asg(cd, xs6)
    for i in (0, 1, 2, 3, 5):
        consat(cd, xs6, i)
    s0 = cd.th("sigma1pl2", F="F", G="G", E="E", H="H", I="I", Q="Q", S="S",
               T="T", B=E6, D="d", C="c", K="k", A="a", Y="y")
    m6 = split_top(s0, "<->")[1]
    rb = f"( E. d e. NN0 {ind_} <-> E. d e. NN0 {m6} )"
    cc.add("rexbidva", [cd.get(s0)], rb)
    g5 = chain_bi(cc, rd, rb)
    rb = f"( E. c e. NN0 {inc} <-> E. c e. NN0 {split_top(g5, '<->')[1]} )"
    ck.add("rexbidva", [cc.get(g5)], rb)
    g4 = chain_bi(ck, rc, rb)
    mk = conj2(ck, Ek, "L", E2, ml, kl, split_top(g4, "<->")[1], g4)
    rb = f"( E. k e. NN0 {ink} <-> E. k e. NN0 {split_top(mk, '<->')[1]} )"
    ca.add("rexbidva", [ck.get(mk)], rb)
    g2 = chain_bi(ca, rk, rb)
    rb = f"( E. a e. NN0 {ina} <-> E. a e. NN0 {split_top(g2, '<->')[1]} )"
    c.add("rexbidva", [ca.get(g2)], rb)
    g1 = chain_bi(c, ra_, rb)
    body = f"( x = ( a NCPair k ) /\\ {exb('a', 'k', 'y')} )"
    goal = f"( {sat(cons('x', 'y'), PHI)} <-> E. a e. NN0 E. k e. NN0 {body} )"
    assert g1 == goal, (g1, goal)
    return thm(
        "sigma1pl3",
        "Lemma for ~ sigma1prrec :  the defining formula of primitive "
        "recursion holds for ` x ` and ` y ` exactly when ` x ` is the code "
        "of the pair of some ` a ` and ` k ` and there are ` c ` and ` d ` "
        "whose beta values start with ` ( F `` a ) ` , follow the recursion "
        "with ` G ` up to ` k ` and end with ` y ` , by ~ sigma1pl2 .",
        f"|- ( {H} -> {goal} )", P.steps)


H0 = f"( ( F C_ {X2} /\\ Fun F ) /\\ ( G C_ {X2} /\\ Fun G ) )"


def prreclem():
    P, H, c = start([H0, rnest([CX[k][1] for k in K3])])
    for f in ("F", "G"):
        bi = c.th("elpmg", A="NN0", B="NN0", C=f, V="_V", W="_V")
        c.need(f"( Fun {f} /\\ {f} C_ {X2} )")
        c.bi(bi, f"( Fun {f} /\\ {f} C_ {X2} )")
    c.cl("prrecss", f"{HH} C_ {X2}")
    sig2(c, "2", PHI)
    fsh2(c, PHI)
    cx, cy = semctx(clean(c, [f"( ( Fun F /\\ Fun G ) /\\ {HFG} )",
                              f"( {sgs(K3)} /\\ {als(K3)} )"]))
    l3_ = cy.th("sigma1pl3", F="F", G="G", L="L", E="E", H="H", I="I",
                Q="Q", S="S", T="T")
    pr = cy.th("sigma1ppair", F="F", G="G", X="x", Y="y")
    g = f"( {split_top(l3_, '<->')[0]} <-> x {HH} y )"
    cy.add("bitr4d", [l3_, pr], g)
    goal = finish(P, c, cx, cy, PHI, HH, g)
    return thm(
        "sigma1prreclem",
        "Lemma for ~ sigma1prrec :  the primitive recursion of two functions "
        "is defined by a formula with existential quantifiers over ` a , k "
        "` with ` x = ( a NCPair k ) ` and over ` c , d ` , and a bounded "
        "universal quantifier over ` j ` below ` k ` , built from formulas "
        "for ` F ` , ` G ` , the beta function and the pairing.",
        f"|- ( {H} -> {goal} )", P.steps)


def prrec():
    G_ = f"{HH} e. Sigma1Rel"
    P, H, c = start(["( F e. Sigma1Rel /\\ G e. Sigma1Rel )",
                     "( Fun F /\\ Fun G )"])
    vs = {k: v for _, v, k, _ in COMPS}
    xdv = [tsub(CX[k][1], {k: vs[k]}) for k in K3]
    XDv = rnest(xdv)
    s0 = P.s("sigma1prreclem", [], f"|- ( ( {H0} /\\ {XDv} ) -> {G_} )")
    cur = P.s("ex", [s0], f"|- ( {H0} -> ( {XDv} -> {G_} ) )")
    gc = G_
    rest = xdv
    while True:
        x, v = rest[0], vs[K3[len(xdv) - len(rest)]]
        if len(rest) == 1:
            cur = P.s("exlimdv", [cur], f"|- ( {H0} -> ( E. {v} {x} -> "
                      f"{gc} ) )")
            gc = f"( E. {v} {x} -> {gc} )"
            break
        R_ = rnest(rest[1:])
        cur = P.s("expd", [cur], f"|- ( {H0} -> ( {x} -> ( {R_} -> {gc} ) "
                  ") )")
        cur = P.s("exlimdv", [cur], f"|- ( {H0} -> ( E. {v} {x} -> ( {R_} "
                  f"-> {gc} ) ) )")
        cur = P.s("com23", [cur], f"|- ( {H0} -> ( {R_} -> ( E. {v} {x} -> "
                  f"{gc} ) ) )")
        gc = f"( E. {v} {x} -> {gc} )"
        rest = rest[1:]
    for f in ("F", "G"):
        c.th("sigma1relss", F=f)
    c.need(H0)
    c.add("syl", [H0, cur], gc)
    for lab, v, k, m in COMPS:
        st = CX[k][0]
        for i in ("K", "I", "J", "V", "C", "D", "Q", "A"):
            if i in m and i in G1.GS.lem(lab).split():
                idx(c, m[i], m["L"])
        r = c.th(lab, q=v, **m)
        assert r == f"E. {v} {tsub(CX[k][1], {k: v})}", (r, st)
    while gc != G_:
        gc = c.mp(gc)
    return thm(
        "sigma1prrec",
        "Primitive recursion ` prRec ` of the computability part applied to "
        "two Sigma-1 definable partial functions gives a Sigma-1 definable "
        "function:  ` x ( F prRec G ) y ` holds when ` x ` is the code of "
        "the pair of some ` a ` and ` k ` and there are ` c ` and ` d ` "
        "whose beta values ~ gbeta start with ` ( F `` a ) ` , follow the "
        "recursion with ` G ` for the indices below ` k ` and end with "
        "` y ` , see ~ sigma1pbetarec .  The "
        "formulas come from ~ sigma1mren , ~ sigma1mncp , ~ sigma1pbeta , "
        "~ sigma1pbeta1 and ~ sigma1pq .",
        f"|- ( {H} -> {G_} )", P.steps)


def prrecf():
    P, H, c = start(["( F e. Sigma1Rel /\\ G e. Sigma1Rel )",
                     "( F : NN0 --> NN0 /\\ G : NN0 --> NN0 )"])
    for f in ("F", "G"):
        c.th("ffun", F=f, A="NN0", B="NN0")
    g = c.th("sigma1prrec", F="F", G="G")
    return thm(
        "sigma1prrecf",
        "Primitive recursion applied to two Sigma-1 definable functions "
        "from ` NN0 ` to ` NN0 ` gives a Sigma-1 definable function, by "
        "~ sigma1prrec .",
        f"|- ( {H} -> {g} )", P.steps)


def recss(kind):
    """` PrimRec C_ Sigma1Rel ` or ` PartRec C_ Sigma1Rel ` by induction."""
    R = "PrimRec" if kind == "prim" else "PartRec"
    P = G1.GS.Pf()
    ph = "x e. Sigma1Rel"
    vals = ["( NN0 X. { 0 } )", "( n e. NN0 |-> ( n + 1 ) )", "NC1st",
            "NC2nd", "f", "g", "( f o. g )", "( f prPair g )",
            "( f prRec g )"]
    if kind == "part":
        vals.append("( prMin ` f )")
    vals.append("z")
    hs = [eqhyp(P, ph, "x", v)[1] for v in vals]
    for lab, v in (("sigma1r0", vals[0]), ("sigma1rsuc", vals[1]),
                   ("sigma1rnc1", "NC1st"), ("sigma1rnc2", "NC2nd")):
        hs.append(P.s(lab, [], f"|- {v} e. Sigma1Rel"))
    A1 = f"( f e. {R} /\\ g e. {R} )"
    A2 = "( f e. Sigma1Rel /\\ g e. Sigma1Rel )"
    a = P.s("sigma1rco", [], "|- ( ( g e. Sigma1Rel /\\ f e. Sigma1Rel ) -> "
            "( f o. g ) e. Sigma1Rel )")
    a = P.s("ancoms", [a], f"|- ( {A2} -> ( f o. g ) e. Sigma1Rel )")
    hs.append(P.s("adantl", [a], f"|- ( ( {A1} /\\ {A2} ) -> ( f o. g ) e. "
                  "Sigma1Rel )"))
    for lab in ("sigma1rprpairop", "sigma1prrec"):
        c = ctx(P, [A1, A2])
        for f in ("f", "g"):
            if kind == "prim":
                c.th("primrecf", F=f)
                c.th("ffun", F=f, A="NN0", B="NN0")
            else:
                c.th("partrecfun", F=f)
        r = c.th(lab, F="f", G="g")
        hs.append(c.get(r))
    if kind == "part":
        c = ctx(P, [f"f e. {R}", "f e. Sigma1Rel"])
        c.th("partrecfun", F="f")
        r = c.th("sigma1mprmin", F="f")
        hs.append(c.get(r))
    i = P.s(f"{kind}recind", hs, f"|- ( z e. {R} -> z e. Sigma1Rel )")
    P.s("ssriv", [i], f"|- {R} C_ Sigma1Rel")
    if kind == "prim":
        return thm(
            "sigma1pprimrec",
            "Every primitive recursive function ~ df-primrec is Sigma-1 "
            "definable, by induction ~ primrecind with ~ sigma1r0 , "
            "~ sigma1rsuc , ~ sigma1rnc1 , ~ sigma1rnc2 , ~ sigma1rco , "
            "~ sigma1rprpairop and ~ sigma1prrec .",
            f"|- {R} C_ Sigma1Rel", P.steps)
    return thm(
        "sigma1ppartrec",
        "Every partial recursive function ~ df-partrec is Sigma-1 "
        "definable, by induction ~ partrecind with ~ sigma1r0 , "
        "~ sigma1rsuc , ~ sigma1rnc1 , ~ sigma1rnc2 , ~ sigma1rco , "
        "~ sigma1rprpairop , ~ sigma1prrec and ~ sigma1mprmin .",
        f"|- {R} C_ Sigma1Rel", P.steps)


div()
fvbr()
betaf()
beta_ex()
betaf(True)
beta_ex(True)
dmfz()
ind()
seq()
betarec()
pairl()
qfl()
qf()
setup()
l1()
l2()
l3()
prreclem()
prrec()
prrecf()
recss("prim")
recss("part")
