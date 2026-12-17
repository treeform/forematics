"""Sigma-1 definable relations, part 2:  tools that give Sigma-1 formulas
of any level with chosen indices for a Sigma-1 definable relation and for
basic arithmetic facts, and closure of ` Sigma1Rel ` under the
minimization ` prMin ` of the computability part.  This follows the
definability of computable functions in the Foundation library for Lean
(Foundation/FirstOrder/Arithmetic/R0/Representation.lean)."""
import re

import agent_gdef1 as G1
from agent_gdef1 import (W, Z, M, D, X2, C, LEM, split_top, conj, chain, eq,
                         eqhyp, sub, cons, sat, full, ren, b, consat, ffv,
                         mapf, zm, touv, uvf, defs, clean, imp, semctx,
                         finish, exsat, chain_bi, rensyn, rensat, asg, ev,
                         tval, split_eq, idx)

AUTHOR = "opus"

ALL = []


def start(parts):
    P = G1.GS.Pf()
    H = conj(parts)
    c = C(P, H, parts=parts)
    for p in parts:
        c.splitall(p)
    return P, H, c


def thm(label, text, concl, steps, hyps=()):
    assert label.startswith("sigma1m"), label
    t = dict(label=label, lean=None, module=None, text=text,
             hyps=list(hyps), concl=concl, steps=steps)
    t["dvlines"] = G1.dvs(t)
    ALL.append(t)
    LEM[label] = concl[3:]
    return t


def fz(i, L="L"):
    return f"{i} e. ( 0 ..^ {L} )"


def xdef(q, f, mean):
    """The property of a formula ` q ` of level ` f ` with meaning ` mean `
    (in the bound assignment ` b ` )."""
    return (f"( ( {f} Sigma1n {q} /\\ ( FSh ` {q} ) = {q} ) /\\ A. b e. {M} "
            f"( {sat('b', q)} <-> {mean} ) )")


def pack(P, H, lev, Q, mean, lemref):
    """From the step ` lemref ` : ` ( H -> xdef ( Q ) ) ` , proves
    ` ( H -> E. q xdef ( q ) ) ` ; returns the step and the statement."""
    XQ, Xq = xdef(Q, lev, mean), xdef("q", lev, mean)
    a = P.s("simpll", [], f"|- ( {XQ} -> {lev} Sigma1n {Q} )")
    r = P.s("sigma1nrel", [], "|- Rel Sigma1n")
    e = P.s("brrelex2i", [r], f"|- ( {lev} Sigma1n {Q} -> {Q} e. _V )")
    f = P.s("syl", [a, e], f"|- ( {XQ} -> {Q} e. _V )")
    _, h = eqhyp(P, Xq, "q", Q)
    g = P.s("spcegv", [h], f"|- ( {Q} e. _V -> ( {XQ} -> E. q {Xq} ) )")
    k = P.s("mpcom", [f, g], f"|- ( {XQ} -> E. q {Xq} )")
    st = f"( {H} -> E. q {Xq} )"
    return P.s("syl", [lemref, k], f"|- {st}"), st


def idxf(c, i, L="L"):
    """From ` i e. ( 0 ..^ L ) ` , the facts ` i e. NN0 ` , ` i < L ` ,
    ` L e. NN ` and ` L e. NN0 ` ."""
    t3 = f"( {i} e. NN0 /\\ {L} e. NN /\\ {i} < {L} )"
    if c.has(t3):
        return
    e = c.P.s("elfzo0", [], f"|- ( {fz(i, L)} <-> {t3} )")
    c.add("sylib", [fz(i, L), e], t3)
    c.splitall(t3)
    if not c.has(f"{L} e. NN0"):
        c.th("nnnn0", A=L)


# 1. A Sigma-1 definable relation at any level and any two indices.

RIJ = cons("I", "J")
QIJ = ren("P", RIJ)
MIJ = "( b ` I ) F ( b ` J )"
HIJ = f"( {fz('I')} /\\ {fz('J')} )"


def renf():
    P, H, c = start([full("P", "F"), HIJ])
    c.splitall(c.th("sigma1nsf", N="2", A="P"))
    c.th("sigma1rrf", I="I", J="J", L="L")
    c.splitall(c.th("sigma1rrens", N="2", A="P", R=RIJ, L="L"))
    touv(c, "P", "F")
    zm(c)
    for i in ("I", "J"):
        c.th("elfzonn0", K=i, N="L")
    cb = c.sub(f"b e. {M}")
    r = cb.th("sigma1rren2", P="P", I="I", J="J", L="L", B="b", F=Z)
    mapf(cb, "b")
    for i in ("I", "J"):
        ffv(cb, "b", "NN0", "NN0", i)
    d = defs(cb, "P", "F", "( b ` I )", "( b ` J )")
    g = chain_bi(cb, r, d)
    cb.rr(g, "b", M)
    goal = xdef(QIJ, "L", MIJ)
    c.need(goal)
    return thm(
        "sigma1mrenf",
        "A Sigma-1 formula ` P ` of level 2 without free variables that "
        "defines the relation ` F ` , renamed to the indices ` I ` and "
        "` J ` below ` L ` , is a Sigma-1 formula of level ` L ` without "
        "free variables that holds for a bound assignment ` b ` exactly "
        "when ` ( b `` I ) F ( b `` J ) ` , by ~ sigma1rrens and "
        "~ sigma1rren2 .",
        f"|- ( {H} -> {goal} )", P.steps)


def ren_ex():
    P = G1.GS.Pf()
    Hp = f"( {full('p', 'F')} /\\ {HIJ} )"
    Qp = ren("p", RIJ)
    lem = P.s("sigma1mrenf", [], f"|- ( {Hp} -> {xdef(Qp, 'L', MIJ)} )")
    k, st = pack(P, Hp, "L", Qp, MIJ, lem)
    EX = split_top(st, "->")[1]
    a = P.s("ex", [k], f"|- ( {full('p', 'F')} -> ( {HIJ} -> {EX} ) )")
    e = P.s("exlimiv", [a], f"|- ( E. p {full('p', 'F')} -> ( {HIJ} -> "
            f"{EX} ) )")
    r = P.s("sigma1relex", [], f"|- ( F e. Sigma1Rel <-> E. p "
            f"{full('p', 'F')} )")
    s = P.s("sylbi", [r, e], f"|- ( F e. Sigma1Rel -> ( {HIJ} -> {EX} ) )")
    H = f"( F e. Sigma1Rel /\\ {HIJ} )"
    P.s("imp", [s], f"|- ( {H} -> {EX} )")
    return thm(
        "sigma1mren",
        "A Sigma-1 definable relation ` F ` is defined at any level ` L ` "
        "and for any two indices ` I ` and ` J ` below ` L ` by a Sigma-1 "
        "formula ` q ` without free variables:  ` q ` holds for a bound "
        "assignment ` b ` exactly when ` ( b `` I ) F ( b `` J ) ` .  This "
        "packages ~ sigma1mrenf .",
        f"|- ( {H} -> {EX} )", P.steps)


# 2. Evaluation of formulas with indices given by variables.

def bvarg(t):
    m = re.fullmatch(r"\( BVar ` (\S+) \)", t)
    return m.group(1) if m else None


def parts3(t):
    """The parts ` ( A op B ) ` of a binary term or formula."""
    w = t.split()
    j, a = G1.pclass(w, 1)
    o = w[j]
    k, bb = G1.pclass(w, j + 1)
    return G1.txt(a), o, G1.txt(bb)


def tsh2(c, t):
    """Proves ` ( TSh ` t ) = t ` and ` ( TSh ` t ) e. NN0 ` ."""
    r = eq(f"( TSh ` {t} )", t)
    if c.has(r):
        return r
    x = bvarg(t)
    m = re.fullmatch(r"\( TBSh ` \( BVar ` (\d+) \) \)", t)
    if x is not None:
        c.th("tshbvar", A=x)
    elif m:
        k = int(m.group(1))
        e1 = c.th("tbshbvar", A=str(k))
        n = f"( {k} + 1 ) = {k + 1}"
        if not c.has(n):
            c.cl(f"{k}p1e{k + 1}", n)
        b1 = b(k + 1)
        f = eq(f"( BVar ` ( {k} + 1 ) )", b1)
        c.add("fveq2d", [n], f)
        e12 = chain(c, e1, f)
        c.nn0(b1)
        c.add("eqeltrd", [e12, f"{b1} e. NN0"], f"{t} e. NN0")
        e3 = tsh2(c, b1)
        g = eq(f"( TSh ` {t} )", f"( TSh ` {b1} )")
        c.add("fveq2d", [e12], g)
        h = chain(c, g, e3)
        c.add("eqtr4d", [h, e12], r)
    elif t in ("1n", "0n"):
        c.cl("tshone" if t == "1n" else "tshzero", r)
    else:
        A, o, B = parts3(t)
        e1 = c.th({"+n": "tshpln", ".n": "tshmun"}[o], A=A, B=B)
        ra, rb = tsh2(c, A), tsh2(c, B)
        f = eq(split_eq(e1)[1], t)
        c.add("oveq12d", [ra, rb], f)
        chain(c, e1, f)
    c.nn0(t)
    c.add("eqeltrd", [r, f"{t} e. NN0"], f"( TSh ` {t} ) e. NN0")
    return r


def qbody(f):
    """For ` ( Q ` bd ) ` with ` Q ` in ` E.n ` , ` A.n ` , ( Q , bd )."""
    t = f.split()
    if t[0] == "(" and t[2] == "`" and t[1] in ("E.n", "A.n"):
        return t[1], " ".join(t[3:-1])
    return None, None


FSHL = {"/\\n": "fshan", "\\/n": "fshor", "=n": "fsheq", "<n": "fshlt",
        "-.<n": "fshnlt"}


def fpair(f):
    return f"( ( FSh ` {f} ) = {f} /\\ {f} e. NN0 )"


def fshq(q):
    P, H, c = start([fpair("A")])
    G1.fshab(c, "A")
    f = f"( {q} ` A )"
    e1 = c.th("fshex" if q == "E.n" else "fshal", A="A")
    g = eq(split_eq(e1)[1], f)
    c.add("fveq2d", [eq("( FSh ` A )", "A")], g)
    chain(c, e1, g)
    c.nn0(f)
    goal = c.need(fpair(f))
    what = "existential" if q == "E.n" else "universal"
    return thm(
        f"sigma1mfsh{'ex' if q == 'E.n' else 'al'}",
        f"The {what} quantification of a semiformula without free variables "
        "has no free variables.  The hypothesis is used once, which keeps "
        "the expanded proofs of long formulas small.",
        f"|- ( {H} -> {goal} )", P.steps)


def fshb(o):
    P, H, c = start([fpair("A"), fpair("B")])
    G1.fshbin(c, o, "A", "B")
    f = f"( A {o} B )"
    c.nn0(f)
    goal = c.need(fpair(f))
    what = "conjunction" if o == "/\\n" else "disjunction"
    return thm(
        f"sigma1mfsh{'an' if o == '/\\n' else 'or'}",
        f"The {what} of two semiformulas without free variables has no free "
        "variables.  Each hypothesis is used once, which keeps the expanded "
        "proofs of long formulas small.",
        f"|- ( {H} -> {goal} )", P.steps)


def fshp(c, f):
    """Proves ` ( ( FSh ` f ) = f /\\ f e. NN0 ) ` , using each sub fact
    once."""
    pr = fpair(f)
    if c.has(pr):
        return pr
    r = eq(f"( FSh ` {f} )", f)
    if c.has(r):
        c.nn0(f)
        return c.need(pr)
    q, bd = qbody(f)
    if q:
        fshp(c, bd)
        c.th("sigma1mfshex" if q == "E.n" else "sigma1mfshal", A=bd)
        return pr
    A, o, B = parts3(f)
    if o in ("/\\n", "\\/n"):
        fshp(c, A)
        fshp(c, B)
        c.th("sigma1mfshan" if o == "/\\n" else "sigma1mfshor", A=A, B=B)
        return pr
    ra, rb = tsh2(c, A), tsh2(c, B)
    e1 = c.th(FSHL[o], A=A, B=B)
    g = eq(split_eq(e1)[1], f)
    c.add("oveq12d", [ra, rb], g)
    chain(c, e1, g)
    c.nn0(f)
    return c.need(pr)


def fsh2(c, f):
    """Proves ` ( FSh ` f ) = f ` ."""
    c.splitall(fshp(c, f))
    return eq(f"( FSh ` {f} )", f)


D0 = {"=n": "delta0neq", "<n": "delta0nlt", "-.<n": "delta0nnlt"}


def up1(c, n, f):
    """From ` n1 Sigma1n f ` for the numeral ` n1 = n + 1 ` , the fact
    ` ( n + 1 ) Sigma1n f ` ."""
    n1 = str(int(n) + 1)
    sig2(c, n1, f)
    e = f"( {n} + 1 ) = {n1}"
    if not c.has(e):
        c.cl(f"{n}p1e{n1}", e)
    bb = f"( ( {n} + 1 ) Sigma1n {f} <-> {n1} Sigma1n {f} )"
    c.add("breq1d", [e], bb)
    c.bi(bb, f"{n1} Sigma1n {f}")
    return f"( {n} + 1 ) Sigma1n {f}"


def sig2(c, n, f):
    """Proves ` n Sigma1n f ` and ` f e. ( SForm ` n ) ` ."""
    r = f"{n} Sigma1n {f}"
    if c.has(r):
        if not c.has(f"{f} e. ( SForm ` {n} )"):
            c.splitall(c.th("sigma1nsf", N=n, A=f))
        return r
    q, bd = qbody(f)
    if q == "E.n":
        up1(c, n, bd)
        c.th("sigma1nexn", N=n, A=bd)
    elif q == "A.n":
        at, _, body = parts3(bd)
        u = split_top(at, "-.<n")[1].split()
        assert u[1] == "TBSh", at
        U = " ".join(u[3:-1])
        up1(c, n, body)
        c.th("sigma1nbal", U=U, N=n, A=body)
    else:
        A, o, B = parts3(f)
        if o in ("/\\n", "\\/n"):
            sig2(c, n, A)
            sig2(c, n, B)
            c.th("sigma1nan" if o == "/\\n" else "sigma1nor", N=n, A=A, B=B)
        else:
            c.th(D0[o], A=A, B=B, N=n)
            c.th("sigma1nd0", N=n, A=f)
    c.splitall(c.th("sigma1nsf", N=n, A=f))
    return r


SOP = G1.SOP


def gtval(c, B, t):
    """Proves ` ( B ( ( TValn ` W ) ` t ) Z ) = v ` ; returns ( v , fact ).
    The fact ` ( B e. D /\\ Z e. D ) ` must be known."""
    lhs = G1.tv(B, t)
    x = bvarg(t)
    if x is not None:
        e = c.th("tvalnbvar", W=W, V="_V", B=B, F=Z, A=x)
        return f"( {B} ` {x} )", e
    if t in ("1n", "0n"):
        lab, st, v = (("tvalnone", "stdn1", "1") if t == "1n"
                      else ("tvalnzero", "stdn0", "0"))
        e1 = c.th(lab, W=W, V="_V", B=B, F=Z)
        e2 = c.P.s(st, [], f"|- {v} = {split_eq(e1)[1]}")
        c.add("eqtr4di", [e1, e2], eq(lhs, v))
        return v, eq(lhs, v)
    A, o, Bt = parts3(t)
    lab, st, g, op, cl = SOP[o]
    e1 = c.th(lab, W=W, V="_V", B=B, F=Z, A=A, C=Bt)
    va, ea = gtval(c, B, A)
    vb, eb = gtval(c, B, Bt)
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


def gev(c, B, f):
    """Proves ` ( sat ( B , f ) <-> m ) ` for atoms and conjunctions;
    returns ( m , fact )."""
    lhs = sat(B, f)
    mem = f"( {B} e. {D} /\\ {Z} e. {D} )"
    A, o, Bt = parts3(f)
    c.nn0(A)
    c.nn0(Bt)
    if o == "/\\n":
        e1 = c.th("satnanb", W=W, V="_V", A=A, C=Bt, B=B, F=Z)
        ma, fa = gev(c, B, A)
        mb, fb = gev(c, B, Bt)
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
    va, ea = gtval(c, B, A)
    vb, eb = gtval(c, B, Bt)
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


def ncpf(k, i, j):
    """The bounded formula for ` ( B ` k ) = ( ( B ` i ) NCPair
    ( B ` j ) ) ` , from ~ sigma1rncp ."""
    s = f"( {b(i)} +n {b(j)} )"
    two = "( 1n +n 1n )"
    return (f"( ( {two} .n {b(k)} ) =n ( ( {s} .n ( {s} +n 1n ) ) +n "
            f"( {two} .n {b(j)} ) ) )")


def ncpfix(c, m, i, j, k):
    """From ` ( sat <-> m ) ` with ` m ` the polynomial equation of
    ` ncpf ` for the values ` i , j , k ` , ` ( sat <-> k = ( i NCPair
    j ) ) ` ."""
    lhs, mean = split_top(m, "<->")
    r = c.th("sigma1rncp", A=i, B=j, C=k)
    x1, x2 = split_top(r, "<->")
    assert x2 == mean, (x2, mean)
    g = f"( {lhs} <-> {x1} )"
    c.add("bitr4d", [m, r], g)
    return g


ARITH = [
    ("ncp", ["K", "I", "J"], ncpf("K", "I", "J"),
     "( b ` K ) = ( ( b ` I ) NCPair ( b ` J ) )",
     "the value at ` K ` is the code ~ df-ncpair of the pair of the values "
     "at ` I ` and ` J ` (by ~ sigma1rncp )"),
    ("eq0", ["I"], f"( {b('I')} =n 0n )", "( b ` I ) = 0",
     "the value at ` I ` is zero"),
    ("gt0", ["I"], f"( 0n <n {b('I')} )", "0 < ( b ` I )",
     "the value at ` I ` is positive"),
    ("lt", ["I", "J"], f"( {b('I')} <n {b('J')} )",
     "( b ` I ) < ( b ` J )",
     "the value at ` I ` is less than the value at ` J `"),
]


def arithf(name, idxs, f, mean, what):
    parts = [conj([fz(i) for i in idxs])]
    P, H, c = start(parts)
    for i in idxs:
        idxf(c, i)
    sig2(c, "L", f)
    fsh2(c, f)
    zm(c)
    cb = c.sub(f"b e. {M}")
    mapf(cb, "b")
    for i in idxs:
        ffv(cb, "b", "NN0", "NN0", i)
    G1.GS.stdmap(cb, "b")
    cb.need(f"( b e. {D} /\\ {Z} e. {D} )")
    m, e = gev(cb, "b", f)
    if name == "ncp":
        e = ncpfix(cb, e, "( b ` I )", "( b ` J )", "( b ` K )")
    assert split_top(e, "<->")[1] == mean, (e, mean)
    cb.rr(e, "b", M)
    goal = xdef(f, "L", mean)
    c.need(goal)
    lab = f"sigma1m{name}f"
    thm(lab,
        f"A bounded formula without free variables at any level ` L ` "
        f"with indices below ` L ` that holds for a bound assignment ` b ` "
        f"exactly when {what}.",
        f"|- ( {H} -> {goal} )", P.steps)
    P = G1.GS.Pf()
    lem = P.s(lab, [], f"|- ( {H} -> {goal} )")
    k, st = pack(P, H, "L", f, mean, lem)
    thm(f"sigma1m{name}",
        f"There is a Sigma-1 formula ` q ` without free variables at any "
        f"level ` L ` that holds for a bound assignment ` b ` exactly when "
        f"{what}.  This packages ~ {lab} .",
        f"|- {st}", P.steps)


# 3. Facts on function values and minimization.

def ndm(c, x, cl):
    """From ` ( F ` x ) e. CC ` , ` x e. dom F ` ."""
    P = c.P
    d = P.s("eqid", [], "|- dom F = dom F")
    n = P.s("0ncn", [], "|- -. (/) e. CC")
    r = P.s("ndmfvrcl", [d, n], f"|- ( ( F ` {x} ) e. CC -> {x} e. dom F )")
    c.add("syl", [cl, r], f"{x} e. dom F")


def fv0():
    P, H, c = start(["Fun F"])
    fa = "( F ` A ) = 0"
    cs = c.sub(fa)
    cs.cl("0cn", "0 e. CC")
    cs.add("eqeltrd", [fa, "0 e. CC"], "( F ` A ) e. CC")
    ndm(cs, "A", "( F ` A ) e. CC")
    bi = cs.th("funbrfvb", F="F", A="A", B="0")
    cs.bi(bi, fa)
    c.ex(cs, "A F 0")
    c.th("funbrfv", F="F", A="A", B="0")
    goal = f"( {fa} <-> A F 0 )"
    c.add("impbid", [f"( {fa} -> A F 0 )", f"( A F 0 -> {fa} )"], goal)
    return thm(
        "sigma1mfv0",
        "The value of a function ` F ` at ` A ` is zero exactly when ` F ` "
        "relates ` A ` to zero:  a value zero is not the empty set, so "
        "` A ` is in the domain.",
        f"|- ( {H} -> {goal} )", P.steps)


def fvnn():
    P, H, c = start(["Fun F"])
    fa = "( F ` A )"
    nn = f"{fa} e. NN"
    ex_ = "E. w e. NN0 ( A F w /\\ 0 < w )"
    cs = c.sub(nn)
    cs.th("nncn", A=fa)
    ndm(cs, "A", f"{fa} e. CC")
    bi = cs.th("funfvbrb", F="F", A="A")
    cs.bi(bi, "A e. dom F")
    e = cs.th("elnnnn0b", N=fa)
    cs.splitall(cs.bi(e, nn))
    _, h = eqhyp(P, "( A F w /\\ 0 < w )", "w", fa)
    cs.need(f"( A F {fa} /\\ 0 < {fa} )")
    cs.app("rspcev", [f"{fa} e. NN0", f"( A F {fa} /\\ 0 < {fa} )"], ex_,
           hyps=[h])
    c.ex(cs, ex_)
    cw = c.sub("w e. NN0")
    q = "( A F w /\\ 0 < w )"
    cq = cw.sub(q)
    cq.splitall(q)
    e1 = cq.th("funbrfv", F="F", A="A", B="w")
    cq.mp(e1)
    e2 = cq.th("elnnnn0b", N="w")
    cq.need("( w e. NN0 /\\ 0 < w )")
    cq.bi(e2, "( w e. NN0 /\\ 0 < w )")
    cq.add("eqeltrd", [f"{fa} = w", "w e. NN"], nn)
    im = cw.ex(cq, nn)
    P.s("rexlimdva", [cw.get(im)], f"|- ( {H} -> ( {ex_} -> {nn} ) )")
    c.facts[f"( {ex_} -> {nn} )"] = P.steps[-1][0]
    goal = f"( {nn} <-> {ex_} )"
    c.add("impbid", [f"( {nn} -> {ex_} )", f"( {ex_} -> {nn} )"], goal)
    return thm(
        "sigma1mfvnn",
        "The value of a function ` F ` at ` A ` is a positive integer "
        "exactly when ` F ` relates ` A ` to some positive nonnegative "
        "integer.",
        f"|- ( {H} -> {goal} )", P.steps)


PMB = ("( ( F ` ( A NCPair N ) ) = 0 /\\ A. m e. ( 0 ..^ N ) ( F ` ( A "
       "NCPair m ) ) e. NN )")


def prminbr():
    P, H, c = start(["F e. V", "( A e. NN0 /\\ N e. NN0 )"])
    PH = ("( ( x e. NN0 /\\ n e. NN0 ) /\\ ( ( F ` ( x NCPair n ) ) = 0 "
          "/\\ A. m e. ( 0 ..^ n ) ( F ` ( x NCPair m ) ) e. NN ) )")
    AB = f"{{ <. x , n >. | {PH} }}"
    e = c.th("prminval", F="F", V="V")
    bq = f"( A ( prMin ` F ) N <-> A {AB} N )"
    c.add("breqd", [e], bq)
    ph1, h1 = eqhyp(P, PH, "x", "A")
    ph2, h2 = eqhyp(P, ph1, "n", "N")
    h = P.s("sylan9bb", [h1, h2], f"|- ( ( x = A /\\ n = N ) -> ( {PH} <-> "
            f"{ph2} ) )")
    d = P.s("eqid", [], f"|- {AB} = {AB}")
    r = f"( A {AB} N <-> {ph2} )"
    s = P.s("brabga", [h, d], f"|- ( ( A e. NN0 /\\ N e. NN0 ) -> {r} )")
    c.add("syl", ["( A e. NN0 /\\ N e. NN0 )", s], r)
    k = chain_bi(c, bq, r)
    ab = "( A e. NN0 /\\ N e. NN0 )"
    t = f"( {PMB} <-> ( {ab} /\\ {PMB} ) )"
    c.add("biantrurd", [ab], t)
    goal = f"( A ( prMin ` F ) N <-> {PMB} )"
    c.add("bitr4d", [k, t], goal)
    return thm(
        "sigma1mprminbr",
        "The minimization ` ( prMin `` F ) ` relates ` A ` to ` N ` when "
        "` F ` is zero at the code of the pair of ` A ` and ` N ` and "
        "positive at the codes of the pairs of ` A ` and smaller numbers.",
        f"|- ( {H} -> {goal} )", P.steps)


def ralfzo():
    P, H, c = start(["N e. ZZ"])
    a = "( m e. NN0 /\\ m < N )"
    e = P.s("elfzo0z", [], "|- ( m e. ( 0 ..^ N ) <-> ( m e. NN0 /\\ N e. "
            "ZZ /\\ m < N ) )")
    e2 = P.s("3anan32", [], "|- ( ( m e. NN0 /\\ N e. ZZ /\\ m < N ) <-> "
             f"( {a} /\\ N e. ZZ ) )")
    e3 = P.s("bitri", [e, e2], f"|- ( m e. ( 0 ..^ N ) <-> ( {a} /\\ N e. "
             "ZZ ) )")
    t = f"( {a} <-> ( {a} /\\ N e. ZZ ) )"
    c.add("biantrud", ["N e. ZZ"], t)
    u = f"( {a} <-> m e. ( 0 ..^ N ) )"
    c.add("bitr4di", [t, e3], u)
    v = f"( ( {a} -> ph ) <-> ( m e. ( 0 ..^ N ) -> ph ) )"
    c.add("imbi1d", [u], v)
    ie = P.s("impexp", [], f"|- ( ( {a} -> ph ) <-> ( m e. NN0 -> ( m < N "
             "-> ph ) ) )")
    w = "( ( m e. ( 0 ..^ N ) -> ph ) <-> ( m e. NN0 -> ( m < N -> ph ) ) )"
    c.add("bitr3di", [v, ie], w)
    goal = "( A. m e. ( 0 ..^ N ) ph <-> A. m e. NN0 ( m < N -> ph ) )"
    c.add("ralbidv2", [w], goal)
    return thm(
        "sigma1mralfzo",
        "A restricted universal quantifier over ` ( 0 ..^ N ) ` as a "
        "quantifier over the nonnegative integers below ` N ` .",
        f"|- ( {H} -> {goal} )", P.steps)


# 4. Minimization.

def elim(c, v, val, body, dom="NN0"):
    """Proves ` ( E. v e. dom ( v = val /\\ body ) <-> body' ) ` in ` c `
    by ~ ceqsrexv , where ` val e. dom ` is known; returns the fact."""
    new, h = eqhyp(c.P, body, v, val)
    st = f"( E. {v} e. {dom} ( {v} = {val} /\\ {body} ) <-> {new} )"
    s = c.P.s("ceqsrexv", [h], f"|- ( {val} e. {dom} -> {st} )")
    c.need(f"{val} e. {dom}")
    c.add("syl", [f"{val} e. {dom}", s], st)
    return st


def pull(c, v, w, eqn, psi):
    """` ( E. v e. NN0 E. w e. NN0 ( eqn /\\ psi ) <-> E. v e. NN0 ( eqn
    /\\ E. w e. NN0 psi ) ) ` by ~ r19.42v ; returns the fact."""
    P = c.P
    a = P.s("r19.42v", [], f"|- ( E. {w} e. NN0 ( {eqn} /\\ {psi} ) <-> "
            f"( {eqn} /\\ E. {w} e. NN0 {psi} ) )")
    st = (f"( E. {v} e. NN0 E. {w} e. NN0 ( {eqn} /\\ {psi} ) <-> E. {v} "
          f"e. NN0 ( {eqn} /\\ E. {w} e. NN0 {psi} ) )")
    r = P.s("rexbii", [a], f"|- {st}")
    c.add("a1i", [r], st)
    return st


FR = "( b ` 1 ) F ( b ` 0 )"
NC4 = "( b ` 1 ) = ( ( b ` 2 ) NCPair ( b ` 3 ) )"
NC7 = "( b ` 1 ) = ( ( b ` 5 ) NCPair ( b ` 2 ) )"


def hyps(r, s, t, u):
    return [f"( F C_ {X2} /\\ Fun F )",
            f"( {xdef(r, '4', FR)} /\\ {xdef(s, '7', FR)} )",
            f"( {xdef(t, '4', NC4)} /\\ {xdef(u, '7', NC7)} )"]


def alof(q, mean):
    return f"A. b e. {M} ( {sat('b', q)} <-> {mean} )"


A3 = f"( 0n <n {b(0)} )"
BODY7 = f"( U /\\n ( S /\\n {A3} ) )"
E7 = f"( E.n ` {BODY7} )"
INNER5 = f"( E.n ` {E7} )"
AT = f"( {b(0)} -.<n ( TBSh ` {b(3)} ) )"
BAL = f"( A.n ` ( {AT} \\/n {INNER5} ) )"
B3 = f"( {b(0)} =n 0n )"
REST2 = f"( R /\\n {BAL} )"
REST1 = f"( {B3} /\\n {REST2} )"
BODY4 = f"( T /\\n {REST1} )"
E4 = f"( E.n ` {BODY4} )"
PHI = f"( E.n ` {E4} )"
ALS = (f"( ( {alof('R', FR)} /\\ {alof('S', FR)} ) /\\ "
       f"( {alof('T', NC4)} /\\ {alof('U', NC7)} ) )")
SIGS = ("( ( 4 Sigma1n R /\\ 4 Sigma1n T ) /\\ ( 7 Sigma1n S /\\ 7 Sigma1n "
        "U ) )")


def lst(heads, tail):
    out = tail
    for x in reversed(heads):
        out = f"( {x} Consn {out} )"
    return out


def gconsat(c, heads, tail, k):
    """Proves ` ( lst ` k ) = v ` for the list of ` heads ` in front of
    ` tail ` ; returns the fact."""
    L = lst(heads, tail)
    rest = lst(heads[1:], tail)
    if k == 0:
        return c.th("consn0", A=heads[0], B=rest, V="_V", W="_V")
    e1 = c.th("consnp1", A=heads[0], B=rest, K=str(k - 1), V="_V", W="_V")
    if len(heads) > 1:
        e2 = gconsat(c, heads[1:], tail, k - 1)
        e1 = chain(c, e1, e2)
    n = f"( {k - 1} + 1 ) = {k}"
    if not c.has(n):
        c.cl(f"{k - 1}p1e{k}", n)
    f = eq(f"( {L} ` ( {k - 1} + 1 ) )", f"( {L} ` {k} )")
    c.add("fveq2d", [n], f)
    r = eq(f"( {L} ` {k} )", split_eq(e1)[1])
    c.add("eqtr3d", [f, e1], r)
    return r


def memb(c, B):
    """From ` B e. ( NN0 ^m NN0 ) ` , the same in the standard model, and
    the fact ` ( B e. D /\\ Z e. D ) ` ."""
    zm(c)
    e = c.P.s("stdnmap", [], f"|- {M} = {D}")
    if not c.has(f"{B} e. {D}"):
        c.add("eleqtrdi", [f"{B} e. {M}", e], f"{B} e. {D}")
    c.need(f"( {B} e. {M} /\\ {Z} e. {M} )")
    return c.need(f"( {B} e. {D} /\\ {Z} e. {D} )")


def gexsat(c, B, bd, a):
    """For ` sat ( B , ( E.n ` bd ) ) ` , proves ` ( lhs <-> E. a e. NN0
    inner ) ` ; returns ( inner , fact , sub context with ` ( a Consn B ) `
    known as an assignment )."""
    lhs = sat(B, f"( E.n ` {bd} )")
    mem = memb(c, B)
    c.nn0(bd)
    e1 = c.th("satnexb", W=W, V="_V", A=bd, B=B, F=Z, a=a)
    qd = split_top(split_top(e1, "<->")[1], "/\\")[1]
    bq = f"( {qd} <-> ( {mem} /\\ {qd} ) )"
    c.add("biantrurd", [mem], bq)
    c.add("bitr4d", [e1, bq], f"( {lhs} <-> {qd} )")
    Ba = f"( {a} Consn {B} )"
    inner = sat(Ba, bd)
    sb = c.P.s("stdnbas", [], f"|- NN0 = ( Base ` {W} )")
    rq = c.P.s("rexeqi", [sb], f"|- ( E. {a} e. NN0 {inner} <-> {qd} )")
    r = f"( {lhs} <-> E. {a} e. NN0 {inner} )"
    c.add("bitr4di", [f"( {lhs} <-> {qd} )", rq], r)
    ca = c.sub(f"{a} e. NN0")
    ca.th("consncl", A=a, X="NN0", B=B)
    memb(ca, Ba)
    return inner, r, ca


def conj2(cc, E, A, Bf, ma, fa, mb, fb):
    """From ` ( sat ( E , A ) <-> ma ) ` and the same for ` Bf ` , the
    meaning of ` ( A /\\n Bf ) ` ."""
    e1 = cc.th("satnanb", W=W, V="_V", A=A, C=Bf, B=E, F=Z)
    mean = f"( {ma} /\\ {mb} )"
    f2 = f"( {split_top(e1, '<->')[1]} <-> {mean} )"
    cc.add("anbi12d", [fa, fb], f2)
    return chain_bi(cc, e1, f2)


def useq(cc, B, q, mean, vals):
    """From ` alof ( q , mean ) ` , ` ( sat ( B , q ) <-> m ) ` where the
    values ` ( B ` k ) ` are replaced by the facts ` vals [ k ] ` :
    ` ( B ` k ) = v ` ."""
    r = cc.inst(alof(q, mean), [B])
    m0 = split_top(r, "<->")[1]
    val = {k: split_eq(e)[1] for k, e in vals.items()}
    ks = [int(k) for k in re.findall(r"\( b ` (\d) \)", mean)]
    if " F " in mean:
        new = f"{val[1]} F {val[0]}"
        cc.add("breq12d", [vals[1], vals[0]], f"( {m0} <-> {new} )")
    else:
        i, j = ks[1:]
        o = eq(f"( ( {B} ` {i} ) NCPair ( {B} ` {j} ) )",
               f"( {val[i]} NCPair {val[j]} )")
        cc.add("oveq12d", [vals[i], vals[j]], o)
        new = f"{val[1]} = ( {val[i]} NCPair {val[j]} )"
        cc.add("eqeq12d", [vals[1], o], f"( {m0} <-> {new} )")
    return chain_bi(cc, r, f"( {m0} <-> {new} )")


def nn0of(c, B, k, v):
    """From ` ( B ` k ) = v ` , ` v e. NN0 ` ."""
    mapf(c, B)
    ffv(c, B, "NN0", "NN0", str(k))
    c.add("eqeltrrd", [eq(f"( {B} ` {k} )", v), f"( {B} ` {k} ) e. NN0"],
          f"{v} e. NN0")


def l1():
    al2 = f"( {alof('S', FR)} /\\ {alof('U', NC7)} )"
    parts = ["Fun F", f"( ( 7 Sigma1n S /\\ 7 Sigma1n U ) /\\ {al2} )",
             f"( B e. {M} /\\ ( ( B ` 3 ) = X /\\ ( B ` 0 ) = Y ) )"]
    P, H, c = start(parts)
    sig2(c, "5", INNER5)
    nn0of(c, "B", 3, "X")
    nn0of(c, "B", 0, "Y")
    inq, r3, cq = gexsat(c, "B", E7, "q")
    Bq = f"( q Consn B )"
    inw, r4, cw = gexsat(cq, Bq, BODY7, "w")
    Bw = f"( w Consn {Bq} )"
    hd = ["w", "q"]
    vals = {k: gconsat(cw, hd, "B", k) for k in (0, 1, 2, 5)}
    vals[5] = chain(cw, vals[5], "( B ` 3 ) = X")
    vals[2] = chain(cw, vals[2], "( B ` 0 ) = Y")
    j1 = useq(cw, Bw, "U", NC7, vals)
    j2 = useq(cw, Bw, "S", FR, vals)
    mapf(cw, Bw)
    ffv(cw, Bw, "NN0", "NN0", "0")
    _, j3 = gev(cw, Bw, A3)
    m3 = f"( 0 < ( {Bw} ` 0 ) <-> 0 < w )"
    cw.add("breq2d", [vals[0]], m3)
    j3 = chain_bi(cw, j3, m3)
    m23 = conj2(cw, Bw, "S", A3, "q F w", j2, "0 < w", j3)
    Y = "( X NCPair Y )"
    m7 = conj2(cw, Bw, "U", f"( S /\\n {A3} )", f"q = {Y}", j1,
               "( q F w /\\ 0 < w )", m23)
    mean7 = split_top(m7, "<->")[1]
    rb = f"( E. w e. NN0 {inw} <-> E. w e. NN0 {mean7} )"
    cq.add("rexbidva", [cw.get(m7)], rb)
    g4 = chain_bi(cq, r4, rb)
    rb = f"( E. q e. NN0 {inq} <-> E. q e. NN0 {split_top(g4, '<->')[1]} )"
    c.add("rexbidva", [cq.get(g4)], rb)
    g3 = chain_bi(c, r3, rb)
    psi = "( q F w /\\ 0 < w )"
    p1 = pull(c, "q", "w", f"q = {Y}", psi)
    c.th("ncpaircl", A="X", B="Y")
    p2 = elim(c, "q", Y, f"E. w e. NN0 {psi}")
    p3 = c.th("sigma1mfvnn", F="F", A=Y)
    g5 = chain_bi(c, chain_bi(c, g3, p1), p2)
    goal = f"( {sat('B', INNER5)} <-> ( F ` {Y} ) e. NN )"
    c.add("bitr4d", [g5, p3], goal)
    return thm(
        "sigma1mprminl1",
        "Lemma for ~ sigma1mprmin :  the inner part of the defining formula "
        "of the minimization, two existential quantifiers over ` q ` and "
        "` w ` with ` q = ( X NCPair Y ) ` , ` q F w ` and ` 0 < w ` , "
        "holds for ` B ` exactly when ` F ` is positive at "
        "` ( X NCPair Y ) ` .",
        f"|- ( {H} -> {goal} )", P.steps)


def l2():
    parts = ["Fun F", f"( {SIGS} /\\ {ALS} )",
             f"( B e. {M} /\\ ( ( ( B ` 0 ) = A /\\ ( B ` 1 ) = C ) /\\ "
             f"( ( B ` 2 ) = X /\\ ( B ` 3 ) = Y ) ) )"]
    P, H, c = start(parts)
    sig2(c, "4", BODY4)
    G1.GS.R.up(c, INNER5, 4)
    memb(c, "B")
    for k, v in ((0, "A"), (1, "C"), (2, "X"), (3, "Y")):
        nn0of(c, "B", k, v)
    vals = {0: "( B ` 0 ) = A", 1: "( B ` 1 ) = C", 2: "( B ` 2 ) = X",
            3: "( B ` 3 ) = Y"}
    k1 = useq(c, "B", "T", NC4, vals)
    k4 = useq(c, "B", "R", FR, vals)
    _, k3 = gev(c, "B", B3)
    m3 = "( ( B ` 0 ) = 0 <-> A = 0 )"
    c.add("eqeq1d", [vals[0]], m3)
    k3 = chain_bi(c, k3, m3)
    rz = c.th("rznsalsat", E="B", F=Z, A=b(3), N="4", P=INNER5, i="m")
    ty0 = c.th("tvalnbvar", W=W, V="_V", B="B", F=Z, A="3")
    ty = chain(c, ty0, vals[3])
    cm = c.sub("m e. NN0")
    Bm = "( m Consn B )"
    cm.th("consncl", A="m", X="NN0", B="B")
    e3 = chain(cm, gconsat(cm, ["m"], "B", 3), vals[2])
    e0 = gconsat(cm, ["m"], "B", 0)
    l = cm.th("sigma1mprminl1", F="F", S="S", U="U", B=Bm, X="X", Y="m")
    FY = "( F ` ( X NCPair m ) ) e. NN"
    lt = f"( m < {split_eq(ty)[0]} <-> m < Y )"
    cm.add("breq2d", [ty], lt)
    imp_ = (f"( ( m < {split_eq(ty)[0]} -> {sat(Bm, INNER5)} ) <-> "
            f"( m < Y -> {FY} ) )")
    cm.add("imbi12d", [lt, l], imp_)
    lhs, rhs = split_top(imp_, "<->")
    ra = f"( A. m e. NN0 {lhs} <-> A. m e. NN0 {rhs} )"
    c.add("ralbidva", [cm.get(imp_)], ra)
    c.th("nn0z", N="Y")
    fz_ = c.th("sigma1mralfzo", N="Y", ph=FY)
    Rm = f"A. m e. ( 0 ..^ Y ) {FY}"
    k5 = chain_bi(c, rz, ra)
    k5b = f"( {split_top(k5, '<->')[0]} <-> {Rm} )"
    c.add("bitr4d", [k5, fz_], k5b)
    s2 = conj2(c, "B", "R", BAL, "C F A", k4, Rm, k5b)
    s1 = conj2(c, "B", B3, REST2, "A = 0", k3, f"( C F A /\\ {Rm} )", s2)
    s0 = conj2(c, "B", "T", REST1, "C = ( X NCPair Y )", k1,
               f"( A = 0 /\\ ( C F A /\\ {Rm} ) )", s1)
    return thm(
        "sigma1mprminl2",
        "Lemma for ~ sigma1mprmin :  the body of the defining formula of "
        "the minimization holds for ` B ` with the values ` A , C , X , Y ` "
        "at the indices ` 0 , 1 , 2 , 3 ` exactly when ` C ` codes the "
        "pair of ` X ` and ` Y ` , ` A ` is zero, ` C F A ` and ` F ` is "
        "positive at the codes of the pairs of ` X ` and the numbers below "
        "` Y ` , by ~ sigma1mprminl1 and ~ rznsalsat .",
        f"|- ( {H} -> {s0} )", P.steps)


def prminlem():
    P, H, c = start(hyps("R", "S", "T", "U"))
    c.cl("prminss", f"( prMin ` F ) C_ {X2}")
    c.cl("xpex", f"{X2} e. _V", [P.s("nn0ex", [], "|- NN0 e. _V"),
                                 P.s("nn0ex", [], "|- NN0 e. _V")])
    c.add("ssexd", [f"{X2} e. _V", f"F C_ {X2}"], "F e. _V")
    f = PHI
    sig2(c, "2", f)
    fsh2(c, f)
    cx, cy = semctx(clean(c, ["( Fun F /\\ F e. _V )",
                              f"( {SIGS} /\\ {ALS} )",
                              f"{BODY4} e. ( SForm ` 4 )"]))
    inp, r1, cp = exsat(cy, ["x", "y"], E4, "p")
    inz, r2, cz = exsat(cp, ["p", "x", "y"], BODY4, "z")
    xs4 = ["z", "p", "x", "y"]
    B4 = asg(cz, xs4)
    for k in range(4):
        consat(cz, xs4, k)
    s0 = cz.th("sigma1mprminl2", F="F", R="R", S="S", T="T", U="U", B=B4,
               A="z", C="p", X="x", Y="y")
    mean4 = split_top(s0, "<->")[1]
    rb = f"( E. z e. NN0 {inz} <-> E. z e. NN0 {mean4} )"
    cp.add("rexbidva", [cz.get(s0)], rb)
    g2 = chain_bi(cp, r2, rb)
    rb = f"( E. p e. NN0 {inp} <-> E. p e. NN0 {split_top(g2, '<->')[1]} )"
    cy.add("rexbidva", [cp.get(g2)], rb)
    g1 = chain_bi(cy, r1, rb)
    X = "( x NCPair y )"
    Rm = "A. m e. ( 0 ..^ y ) ( F ` ( x NCPair m ) ) e. NN"
    phi = f"( z = 0 /\\ ( p F z /\\ {Rm} ) )"
    q1 = pull(cy, "p", "z", f"p = {X}", phi)
    cy.cl("0nn0", "0 e. NN0")
    q2 = elim(cy, "z", "0", f"( p F z /\\ {Rm} )")
    a2 = (f"( ( p = {X} /\\ E. z e. NN0 {phi} ) <-> ( p = {X} /\\ "
          f"( p F 0 /\\ {Rm} ) ) )")
    cy.add("anbi2d", [q2], a2)
    lhs, rhs = split_top(a2, "<->")
    a3 = f"( E. p e. NN0 {lhs} <-> E. p e. NN0 {rhs} )"
    cy.add("rexbidv", [a2], a3)
    cy.th("ncpaircl", A="x", B="y")
    q3 = elim(cy, "p", X, f"( p F 0 /\\ {Rm} )")
    g7 = chain_bi(cy, chain_bi(cy, chain_bi(cy, g1, q1), a3), q3)
    v0 = cy.th("sigma1mfv0", F="F", A=X)
    a4 = f"( ( ( F ` {X} ) = 0 /\\ {Rm} ) <-> ( {X} F 0 /\\ {Rm} ) )"
    cy.add("anbi1d", [v0], a4)
    pm = cy.th("sigma1mprminbr", F="F", V="_V", A="x", N="y")
    a5 = f"( x ( prMin ` F ) y <-> ( {X} F 0 /\\ {Rm} ) )"
    cy.add("bitrd", [pm, a4], a5)
    g = f"( {sat(cons('x', 'y'), f)} <-> x ( prMin ` F ) y )"
    cy.add("bitr4d", [g7, a5], g)
    goal = finish(P, c, cx, cy, f, "( prMin ` F )", g)
    return thm(
        "sigma1mprminlem",
        "Lemma for ~ sigma1mprmin :  the minimization of a function ` F ` "
        "is defined by a formula with two existential quantifiers over the "
        "code ` p ` of the pair and the value ` z ` , and a bounded "
        "universal quantifier over the smaller numbers ` m ` with two "
        "existential quantifiers inside, built from formulas ` R ` , ` S ` "
        "for ` F ` and ` T ` , ` U ` for the pairing at the right indices.",
        f"|- ( {H} -> {goal} )", P.steps)


def prmin():
    P, H, c = start(["F e. Sigma1Rel", "Fun F"])
    G = "( prMin ` F ) e. Sigma1Rel"
    hs = hyps("g", "s", "t", "u")
    l = P.s("sigma1mprminlem", [], f"|- ( ( {hs[0]} /\\ {hs[1]} /\\ "
            f"{hs[2]} ) -> {G} )")
    a = P.s("3exp", [l], f"|- ( {hs[0]} -> ( {hs[1]} -> ( {hs[2]} -> {G} "
            ") ) )")
    exa = "E. g E. s " + hs[1]
    exb = "E. t E. u " + hs[2]
    e1 = P.s("exlimdvv", [a], f"|- ( {hs[0]} -> ( {exa} -> ( {hs[2]} -> "
             f"{G} ) ) )")
    e2 = P.s("com23", [e1], f"|- ( {hs[0]} -> ( {hs[2]} -> ( {exa} -> "
             f"{G} ) ) )")
    e3 = P.s("exlimdvv", [e2], f"|- ( {hs[0]} -> ( {exb} -> ( {exa} -> "
             f"{G} ) ) )")
    c.th("sigma1relss", F="F")
    c.need(hs[0])
    c.add("syl", [hs[0], e3], f"( {exb} -> ( {exa} -> {G} ) )")
    exs = []
    for lab, m_, lv, v in (("sigma1mren", dict(I="1", J="0"), "4", "g"),
                           ("sigma1mren", dict(I="1", J="0"), "7", "s"),
                           ("sigma1mncp", dict(K="1", I="2", J="3"), "4", "t"),
                           ("sigma1mncp", dict(K="1", I="5", J="2"), "7",
                            "u")):
        for i in m_.values():
            idx(c, i, lv)
        r = c.th(lab, L=lv, q=v, **m_)
        exs.append(r)
    for (x, y), (v1, v2), ex_ in (((exs[0], exs[1]), ("g", "s"), exa),
                                  ((exs[2], exs[3]), ("t", "u"), exb)):
        bd = split_top(ex_[len(f"E. {v1} E. {v2} "):], "/\\")
        e = P.s("eeanv", [], f"|- ( {ex_} <-> ( E. {v1} {bd[0]} /\\ E. {v2} "
                f"{bd[1]} ) )")
        c.need(f"( E. {v1} {bd[0]} /\\ E. {v2} {bd[1]} )")
        c.add("sylibr", [f"( E. {v1} {bd[0]} /\\ E. {v2} {bd[1]} )", e], ex_)
    c.mp(f"( {exb} -> ( {exa} -> {G} ) )")
    c.mp(f"( {exa} -> {G} )")
    return thm(
        "sigma1mprmin",
        "The minimization ` prMin ` of the computability part applied to a "
        "Sigma-1 definable function gives a Sigma-1 definable function:  "
        "` x ( prMin `` F ) n ` holds when some ` p ` and ` z ` have "
        "` p = ( x NCPair n ) ` , ` p F z ` and ` z = 0 ` , and for every "
        "` m ` below ` n ` there are ` q ` and ` w ` with "
        "` q = ( x NCPair m ) ` , ` q F w ` and ` 0 < w ` .  The formulas "
        "for ` F ` and the pairing come from ~ sigma1mren and ~ sigma1mncp .",
        f"|- ( {H} -> {G} )", P.steps)


renf()
ren_ex()
fshq('E.n')
fshq('A.n')
fshb('/\\n')
fshb('\\/n')
fv0()
fvnn()
prminbr()
ralfzo()
for _a in ARITH:
    arithf(*_a)
l1()
l2()
prminlem()
prmin()
