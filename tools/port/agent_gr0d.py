"""The axioms of Cobham's theory ` R0n ` are decidable:  the formulas
` BOrn ` , the sum, product and ` BOrn ` axioms as functions of their
parameters are primitive recursive, the parameters of an axiom are below its
code, so membership in ` R0n ` is a bounded search, and the characteristic
function of ` R0n ` (and of ` EQn ` ) is primitive recursive.

The proof engine of agent_gpr1.py and agent_gpr2.py (parse, Pf, cong, prim,
fvmap, pairsimp) is imported."""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import agent_gpr1 as g  # noqa: E402


def _more():
    """Statements between the cut of agent_gpr1.py and the anchor."""
    text = open(g.SRCFILE, encoding="utf-8").read()
    a = text.find("  Coded syntax is primitive recursive\n")
    b = text.find(" lsetpdconc $p ")
    b = len(text) if b < 0 else b + 20000
    text = re.sub(r"\$\(.*?\$\)", " ", text[a:b], flags=re.S)
    out = {}
    for m in re.finditer(r"(\S+)\s+\$([pae])\s+\|-(.*?)\$[=.]", text,
                         flags=re.S):
        out[m.group(1)] = " ".join(m.group(3).split())
    return out


g._load()
g._STMTS.update(_more())
import agent_gpr2 as g2  # noqa: E402
from agent_gpr1 import (norm, R, T_, imp, split_imp, done, PRM, fvmap,  # noqa
                        FNS, MAC, MACX, rhs_of, vex)

AUTHOR = "opus"
del g.ALL[:]
ALL = g.ALL
T = g.T
pairsimp = g.pairsimp


class Pf(g2.Pf):
    def nn0(self, ctx, t):
        t = T_(t)
        if isinstance(t, tuple) and t[0] == "fv" and t[1] == "Numn":
            n = self.get(ctx, f"{R(t)} e. NN0")
            if n:
                return n
            return self.put(ctx, f"{R(t)} e. NN0", self.use(
                ctx, "numnnn0", [self.nn0(ctx, t[2])], N=R(t[2])))
        return super().nn0(ctx, t)


g.Pf = Pf


def X(s):
    """Expands macros and normalizes."""
    return norm(MACX(norm(s)))


def SUM(m, n):
    return (f"( ( ( Numn ` {m} ) +n ( Numn ` {n} ) ) =n ( Numn ` ( {m} + "
            f"{n} ) ) )")


def MUL(m, n):
    return (f"( ( ( Numn ` {m} ) .n ( Numn ` {n} ) ) =n ( Numn ` ( {m} x. "
            f"{n} ) ) )")


def LTN(n):
    return f"( ( BVar ` 0 ) <n ( Numn ` {n} ) )"


def BOR(n):
    return (f"( A.n ` ( ( {LTN(n)} ->n ( BOrn ` {n} ) ) /\\n ( ( BOrn ` {n} ) "
            f"->n {LTN(n)} ) ) )")


def BOR2(n):
    """The form of ` BOR ` without implications, with the guarded negation."""
    return (f"( A.n ` ( ( ( ( BVar ` 0 ) -.<n ( Numn ` {n} ) ) \\/n ( BOrn ` "
            f"{n} ) ) /\\n ( ( @NEGF ` ( BOrn ` {n} ) ) \\/n {LTN(n)} ) ) )")


def F1(w):
    return f"( NC1st ` {w} )"


def F2(w):
    return f"( NC2nd ` {w} )"


def SUMW(w):
    return SUM(F1(w), F2(w))


def MULW(w):
    return MUL(F1(w), F2(w))


def tsub(s, a, b):
    """Replaces the token ` a ` by ` b ` ."""
    return " ".join(b if t == a else t for t in s.split())


def ctx1(pf, c):
    pf.put(c, c, pf.add("id", [], imp(c, c)))
    return c


def ltchain(pf, ctx, terms, steps):
    """From steps ` t_i R t_(i+1) ` with ` R ` in ` < ` or ` <_ ` (not all
    ` <_ ` ), the step ` t_0 < t_last ` ."""
    cur, strict = steps[0], "<_" not in split_imp(pf.F[steps[0]])[1].split()
    a = terms[0]
    for k in range(1, len(steps)):
        b, c = terms[k], terms[k + 1]
        s = steps[k]
        sl = "<_" not in split_imp(pf.F[s])[1].split()
        if strict and sl:
            ref, rel = "lttrd", "<"
        elif strict:
            ref, rel = "ltletrd", "<"
        elif sl:
            ref, rel = "lelttrd", "<"
        else:
            ref, rel = "letrd", "<_"
        cur = pf.add(ref, [pf.real(ctx, a), pf.real(ctx, b), pf.real(ctx, c),
                           cur, s], imp(ctx, f"{R(T_(a))} {rel} {R(T_(c))}"))
        strict = rel == "<"
    return cur


# ===========================================================================
# 1. Numerals are at least their value.
# ===========================================================================
def _numle():
    pf = Pf()
    P = lambda v: f"{v} <_ ( Numn ` {v} )"

    def subh(v):
        Xe = f"x = {v}"
        i = pf.add("id", [], imp(Xe, Xe))
        f = pf.add("fveq2", [], imp(Xe, f"( Numn ` x ) = ( Numn ` {v} )"))
        return pf.add("breq12d", [i, f], imp(Xe, f"( {P('x')} <-> {P(v)} )"))

    h = [subh(v) for v in ("0", "y", "( y + 1 )", "N")]
    a = pf.add("numnnn0", [], "( 0 e. NN0 -> ( Numn ` 0 ) e. NN0 )")
    a2 = pf.add("ax-mp", [pf.add("0nn0", [], "0 e. NN0"), a],
                "( Numn ` 0 ) e. NN0")
    b = pf.add("nn0ge0", [], "( ( Numn ` 0 ) e. NN0 -> 0 <_ ( Numn ` 0 ) )")
    base = pf.add("ax-mp", [a2, b], P("0"))
    K = f"( y e. NN0 /\\ {P('y')} )"
    pf.put(K, "y e. NN0", pf.add("simpl", [], imp(K, "y e. NN0")))
    le = pf.add("simpr", [], imp(K, P("y")))
    y1 = "( y + 1 )"
    lt = pf.add("ltp1d", [pf.real(K, "y")], imp(K, f"y < {y1}"))
    bi = pf.use(K, "numnlt", [pf.nn0(K, "y"), pf.nn0(K, y1)], N="y", M=y1)
    lt2 = pf.add("mpbid", [lt, bi], imp(K, f"( Numn ` y ) < ( Numn ` {y1} )"))
    lt3 = ltchain(pf, K, ["y", "( Numn ` y )", f"( Numn ` {y1} )"], [le, lt2])
    bi2 = pf.use(K, "nn0ltp1le", [pf.nn0(K, "y"),
                                  pf.nn0(K, f"( Numn ` {y1} )")],
                 M="y", N=f"( Numn ` {y1} )")
    st = pf.add("mpbid", [lt3, bi2], imp(K, P(y1)))
    st2 = pf.add("ex", [st], imp("y e. NN0", imp(P("y"), P(y1))))
    concl = imp("N e. NN0", P("N"))
    q = pf.add("nn0ind", h + [base, st2], concl)
    T("rzndecnumle", "A nonnegative integer is at most its numeral, since "
      "numerals are strictly increasing, ~ numnlt .", concl,
      done(pf, "", q, concl), dv=["$d x y N $."])


_numle()


# ===========================================================================
# 2. ` BOrn ` is primitive recursive.
# ===========================================================================
def _bornf():
    pf = Pf()
    d = pf.lem("df-born")
    S = pf.F[d].split(" = ", 1)[1]
    a = pf.add("0z", [], "0 e. ZZ")
    b = pf.add("ax-mp", [a, pf.add("seqfn", [], imp(
        "0 e. ZZ", f"{S} Fn ( ZZ>= ` 0 )"))], f"{S} Fn ( ZZ>= ` 0 )")
    c = pf.add("fneq1i", [d], f"( BOrn Fn ( ZZ>= ` 0 ) <-> {S} Fn ( ZZ>= ` 0 "
                              ") )")
    e = pf.add("mpbir", [b, c], "BOrn Fn ( ZZ>= ` 0 )")
    f = pf.add("fneq2i", [pf.lem("nn0uz")], "( BOrn Fn NN0 <-> BOrn Fn ( "
                                           "ZZ>= ` 0 ) )")
    h = pf.add("mpbir", [e, f], "BOrn Fn NN0")
    i = pf.lem("bornsform", N="x")
    k = pf.add("sselid", [pf.lem("sformss", N="1"), i],
               "( x e. NN0 -> ( BOrn ` x ) e. NN0 )")
    r = pf.add("rgen", [k], "A. x e. NN0 ( BOrn ` x ) e. NN0")
    ff = pf.lem("ffnfv", F="BOrn", A="NN0", B="NN0")
    concl = "BOrn : NN0 --> NN0"
    q = pf.add("mpbir2an", [h, r, ff], concl)
    T("rzndecbornf", "The formulas ` BOrn ` form a sequence of codes.",
      concl, done(pf, "", q, concl), dv=["$d j x y $."])


_bornf()

BORNG = ("( z e. NN0 |-> ( ( NC2nd ` z ) \\/n ( ( BVar ` 0 ) =n ( Numn ` ( "
         "NC1st ` z ) ) ) ) )")


def _bornpr():
    pf = Pf()
    ph = "T."
    gb = "( ( NC2nd ` z ) \\/n ( ( BVar ` 0 ) =n ( Numn ` ( NC1st ` z ) ) ) )"
    g1 = pf.prim(ph, "z", gb)
    c0 = pf.a1i(ph, pf.lem("fcbotnn0"))
    hf = pf.a1i(ph, pf.lem("rzndecbornf"))
    h0 = pf.a1i(ph, pf.lem("born0"))
    K = pf.ext(ph, "k e. NN0")
    kk = pf.need(K, "k e. NN0")
    pf.put(K, "k e. NN0", kk)
    a = pf.use(K, "bornp1", [kk], N="k")
    pf.put(K, "( BOrn ` k ) e. NN0", pf.add(
        "ffvelcdmd", [pf.a1i(K, pf.lem("rzndecbornf")), kk],
        imp(K, "( BOrn ` k ) e. NN0")))
    v, b2 = fvmap(pf, K, BORNG, "z", gb, "( k NCPair ( BOrn ` k ) )")
    st, b3 = pairsimp(pf, K, b2, [("k", ("fv", "BOrn", "k"))])
    assert R(b3) == rhs_of(pf.F[a]), (R(b3), pf.F[a])
    e = pf.trans(K, [a, pf.comm(pf.trans(K, [v] + st))])
    q = pf.add("primrecmptrec1", [c0, g1, hf, h0, e],
               imp(ph, "BOrn e. PrimRec"))
    q2 = pf.add("mptru", [q], "BOrn e. PrimRec")
    FNS["BOrn"] = "rzndecbornpr"
    T("rzndecbornpr", "The formulas ` BOrn ` are given by a primitive "
      "recursive function, by primitive recursion ~ primrecmptrec1 with "
      "~ born0 and ~ bornp1 .", "BOrn e. PrimRec",
      done(pf, "", q2, "BOrn e. PrimRec"), dv=["$d k z $."])


_bornpr()
g.closed_prim("rzndecbornmpt", "The formulas ` BOrn ` in mapping form are "
              "primitive recursive, ~ rzndecbornpr .", "n", "( BOrn ` n )")
g.closed_prim("rzndecaddmpt", "The sum axiom of Cobham's theory ` R0n ` , "
              "as a function of the Cantor pair of its two parameters, is "
              "primitive recursive.", "w", SUMW("w"))
g.closed_prim("rzndecmulmpt", "The product axiom of Cobham's theory "
              "` R0n ` , as a function of the Cantor pair of its two "
              "parameters, is primitive recursive.", "w", MULW("w"))


# ===========================================================================
# 3. The ` BOrn ` axioms are primitive recursive.
# ===========================================================================
def _borval():
    pf = Pf()
    C = ctx1(pf, "N e. NN0")
    L, B = LTN("N"), "( BOrn ` N )"
    nb = pf.use(C, "bornsform", [pf.need(C, C)], N="N")
    pf.put(C, f"{B} e. NN0", pf.add("sselid", [pf.lem("sformss", N="1"), nb],
                                    imp(C, f"{B} e. NN0")))
    i1 = pf.use(C, "lkndimval", [pf.nn0(C, L), pf.nn0(C, B)], A=L, B=B)
    i2 = pf.use(C, "fneglt", [pf.nn0(C, "( BVar ` 0 )"),
                              pf.nn0(C, "( Numn ` N )")],
                A="( BVar ` 0 )", B="( Numn ` N )")
    s, n1 = pf.cong(C, T_(rhs_of(pf.F[i1])), {
        T_(f"( FNeg ` {L} )"): (i2, T_(rhs_of(pf.F[i2])))})
    e1 = pf.trans(C, [i1, s])
    j1 = pf.use(C, "lkndimval", [pf.nn0(C, B), pf.nn0(C, L)], A=B, B=L)
    j2 = pf.use(C, "prsynfnegval", [nb], A=B, N="1")
    s, n2 = pf.cong(C, T_(rhs_of(pf.F[j1])), {
        T_(f"( FNeg ` {B} )"): (pf.comm(j2), T_(f"( @NEGF ` {B} )"))})
    e2 = pf.trans(C, [j1, s])
    s, n3 = pf.cong(C, T_(BOR("N")), {T_(f"( {L} ->n {B} )"): (e1, n1),
                                     T_(f"( {B} ->n {L} )"): (e2, n2)})
    assert R(n3) == X(BOR2("N")), (R(n3), X(BOR2("N")))
    concl = imp(C, f"{BOR('N')} = {X(BOR2('N'))}")
    T("rzndecborval", "The ` BOrn ` axiom of Cobham's theory without the "
      "implications ` ->n ` , with the negation of ` ( BOrn `` N ) ` given "
      "by the primitive recursive guarded negation ~ prsynfnegval .", concl,
      done(pf, C, s, concl), dv=["$d c N $."])


_borval()


def _bormpt():
    pf = Pf()
    e = pf.lem("rzndecborval", N="n")
    m1, m2 = f"( n e. NN0 |-> {BOR('n')} )", f"( n e. NN0 |-> {X(BOR2('n'))} )"
    a = pf.add("mpteq2ia", [e], f"{m1} = {m2}")
    p = pf.add("mptru", [pf.prim("T.", "n", BOR2("n"))], f"{m2} e. PrimRec")
    concl = f"{m1} e. PrimRec"
    q = pf.add("eqeltri", [a, p], concl)
    T("rzndecbormpt", "The ` BOrn ` axiom of Cobham's theory ` R0n ` , as a "
      "function of its parameter, is primitive recursive.", concl,
      done(pf, "", q, concl), dv=["$d c n $."])


_bormpt()


# ===========================================================================
# 4. The parameters of an axiom are below its code.
# ===========================================================================
def _pairlt(label, ax, op, gt1, gt2, what):
    pf = Pf()
    C = g.ctx_vars(pf, ["M", "N"])
    S = ax("M", "N")
    Xs = f"( ( Numn ` M ) {op} ( Numn ` N ) )"
    nM, nN = "( Numn ` M )", "( Numn ` N )"
    lts = []
    for v, gt in (("M", gt1), ("N", gt2)):
        nv = f"( Numn ` {v} )"
        a = pf.use(C, "rzndecnumle", [pf.nn0(C, v)], N=v)
        b = pf.use(C, gt, [pf.nn0(C, nM), pf.nn0(C, nN)], A=nM, B=nN)
        B2 = S[2:-2].split(" =n ", 1)[1]
        c = pf.use(C, "fceqlt1", [pf.nn0(C, Xs), pf.nn0(C, B2)], A=Xs,
                   B=B2)
        lts.append(ltchain(pf, C, [v, nv, Xs, S], [a, b, c]))
    l1 = pf.mpd(lts[0], pf.use(C, "ncpairlt1", [pf.nn0(C, "M"), pf.nn0(
        C, "N"), pf.nn0(C, S)], A="M", B="N", C=S))
    l2 = pf.mpd(lts[1], pf.use(C, "ncpairlt2", [pf.nn0(C, S), pf.nn0(
        C, "N"), pf.nn0(C, S)], A=S, B="N", C=S))
    q = ltchain(pf, C, ["( M NCPair N )", f"( {S} NCPair N )",
                        f"( {S} NCPair {S} )"], [l1, l2])
    concl = imp(C, f"( M NCPair N ) < ( {S} NCPair {S} )")
    T(label, f"The Cantor pair of the parameters of a {what} axiom of "
      "Cobham's theory is below the pair of the axiom with itself, since "
      "a code is larger than its parts and ~ rzndecnumle .", concl,
      done(pf, C, q, concl))


_pairlt("rzndecaddlt", SUM, "+n", "tcplngt1", "tcplngt2", "sum")
_pairlt("rzndecmullt", MUL, ".n", "tcmungt1", "tcmungt2", "product")


def _borlt():
    pf = Pf()
    C = ctx1(pf, "N e. NN0")
    B = "( BOrn ` N )"
    nb = pf.use(C, "bornsform", [pf.need(C, C)], N="N")
    pf.put(C, f"{B} e. NN0", pf.add("sselid", [pf.lem("sformss", N="1"), nb],
                                    imp(C, f"{B} e. NN0")))
    L, nN, b0 = LTN("N"), "( Numn ` N )", "( BVar ` 0 )"
    NB = X(f"( @NEGF ` {B} )")
    Y = f"( {NB} \\/n {L} )"
    Lf = f"( ( {b0} -.<n {nN} ) \\/n {B} )"
    Z = f"( {Lf} /\\n {Y} )"
    W = f"( A.n ` {Z} )"
    a = pf.use(C, "rzndecnumle", [pf.need(C, C)], N="N")
    b = pf.use(C, "fcltlt2", [pf.nn0(C, b0), pf.nn0(C, nN)], A=b0, B=nN)
    c = pf.use(C, "fcorlt2", [pf.nn0(C, NB), pf.nn0(C, L)], A=NB, B=L)
    d = pf.use(C, "fcanlt2", [pf.nn0(C, Lf), pf.nn0(C, Y)], A=Lf, B=Y)
    e = pf.use(C, "fcallt", [pf.nn0(C, Z)], A=Z)
    lt = ltchain(pf, C, ["N", nN, L, Y, Z, W], [a, b, c, d, e])
    v = pf.use(C, "rzndecborval", [pf.need(C, C)], N="N")
    concl = imp(C, f"N < {BOR('N')}")
    q = pf.add("breqtrrd", [lt, v], concl)
    T("rzndecborlt", "The parameter of a ` BOrn ` axiom of Cobham's theory "
      "is below the axiom.", concl, done(pf, C, q, concl),
      dv=["$d c N $."])


_borlt()


# ===========================================================================
# 5. Bounded witnesses and the characterization of ` R0n ` .
# ===========================================================================
D2 = "( 0 ..^ ( P NCPair P ) )"


def _pairex(label, ax, axw, ltlab, what):
    pf = Pf()
    B0 = g.ctx_vars(pf, ["m", "n"])
    S = ax("m", "n")
    C = pf.ext(B0, f"P = {S}")
    hP = pf.need(C, f"P = {S}")
    w0 = "( m NCPair n )"
    lt = pf.use(C, ltlab, [pf.nn0(C, "m"), pf.nn0(C, "n")], M="m", N="n")
    inr = pf.inres(C, w0, f"( {S} NCPair {S} )", lt)
    eqd, _ = pf.cong(C, T_(D2), {"P": (hP, T_(S))})
    in2 = pf.add("eleqtrrd", [inr, eqd], imp(C, f"{w0} e. {D2}"))
    st, t2 = pairsimp(pf, C, T_(axw(w0)), [("m", "n")])
    assert R(t2) == S
    val = pf.trans(C, [hP, pf.trans(C, st)])
    Xe = f"w = {w0}"
    i = pf.add("id", [], imp(Xe, Xe))
    s, _ = pf.cong(Xe, T_(axw("w")), {"w": (i, T_(w0))})
    h = pf.add("eqeq2d", [s], imp(Xe, f"( P = {axw('w')} <-> P = "
                                      f"{axw(w0)} )"))
    E = f"E. w e. {D2} P = {axw('w')}"
    r = pf.add("rspcev", [h], f"( ( {w0} e. {D2} /\\ P = {axw(w0)} ) -> "
                              f"{E} )")
    j = pf.add("jca", [in2, val], imp(C, f"( {w0} e. {D2} /\\ P = "
                                         f"{axw(w0)} )"))
    k = pf.add("syl", [j, r], imp(C, E))
    k2 = pf.add("ex", [k], imp(B0, imp(f"P = {S}", E)))
    concl = imp(f"E. m e. NN0 E. n e. NN0 P = {S}", E)
    q = pf.add("rexlimivv", [k2], concl)
    T(label, f"A {what} axiom of Cobham's theory is given by a parameter "
      "pair below the Cantor pair of the axiom with itself, ~ "
      f"{ltlab} .", concl, done(pf, "", q, concl),
      dv=["$d m n w P $.", "$d m n w $."])


_pairex("rzndecaddex", SUM, SUMW, "rzndecaddlt", "sum")
_pairex("rzndecmulex", MUL, MULW, "rzndecmullt", "product")


def _borex():
    pf = Pf()
    B0 = ctx1(pf, "n e. NN0")
    S = BOR("n")
    rs = pf.add("sstri", [pf.lem("rznss"), pf.lem("sformss", N="0")],
                "R0n C_ NN0")
    pf.put(B0, f"{S} e. NN0", pf.add("sselid", [rs, pf.use(
        B0, "rznbor", [pf.need(B0, B0)], N="n")], imp(B0, f"{S} e. NN0")))
    C = pf.ext(B0, f"P = {S}")
    hP = pf.need(C, f"P = {S}")
    lt = pf.use(C, "rzndecborlt", [pf.nn0(C, "n")], N="n")
    inr = pf.inres(C, "n", S, lt)
    eqd, _ = pf.cong(C, T_("( 0 ..^ P )"), {"P": (hP, T_(S))})
    in2 = pf.add("eleqtrrd", [inr, eqd], imp(C, "n e. ( 0 ..^ P )"))
    E = f"E. k e. ( 0 ..^ P ) P = {BOR('k')}"
    Xe = "k = n"
    i = pf.add("id", [], imp(Xe, Xe))
    s, _ = pf.cong(Xe, T_(BOR("k")), {"k": (i, "n")})
    h = pf.add("eqeq2d", [s], imp(Xe, f"( P = {BOR('k')} <-> P = {S} )"))
    j = pf.add("jca", [in2, hP], imp(C, f"( n e. ( 0 ..^ P ) /\\ P = {S} )"))
    r = pf.add("rspcev", [h], f"( ( n e. ( 0 ..^ P ) /\\ P = {S} ) -> {E} )")
    k = pf.add("syl", [j, r], imp(C, E))
    k2 = pf.add("ex", [k], imp(B0, imp(f"P = {S}", E)))
    concl = imp(f"E. n e. NN0 P = {S}", E)
    q = pf.add("rexlimiv", [k2], concl)
    T("rzndecborex", "A ` BOrn ` axiom of Cobham's theory is given by a "
      "parameter below the axiom, ~ rzndecborlt .", concl,
      done(pf, "", q, concl), dv=["$d c k n P $."])


_borex()

PSL = f"( P e. EQn \\/ E. w e. {D2} P = {SUMW('w')} )"
PSR = (f"( E. w e. {D2} P = {MULW('w')} \\/ E. k e. ( 0 ..^ P ) P = "
       f"{BOR('k')} )")
PSI = f"( {PSL} \\/ {PSR} )"


def _back(pf, dom, v, axv, lab, args):
    """` ( E. v e. dom P = axv -> P e. R0n ) ` ."""
    C = ctx1(pf, f"{v} e. {dom}")
    pf.put(C, f"{v} e. NN0", pf.use(C, "elfzonn0", [pf.need(C, C)], K=v,
                                    N=dom[8:-2]))
    a = pf.use(C, lab, [pf.nn0(C, x) for x in args], M=args[0],
               N=args[-1]) if len(args) == 2 else \
        pf.use(C, lab, [pf.nn0(C, args[0])], N=args[0])
    e = pf.lem("eleq1", A="P", B=axv, C="R0n")
    b = pf.add("syl5ibrcom", [a, e], imp(C, imp(f"P = {axv}", "P e. R0n")))
    return pf.add("rexlimiv", [b], imp(f"E. {v} e. {dom} P = {axv}",
                                       "P e. R0n"))


def _el():
    pf = Pf()
    ex = {k: pf.lem(f"rzndec{k}ex", P="P") for k in ("add", "mul", "bor")}
    r = pf.lem("rznel", A="P")
    o1 = pf.add("orim2i", [ex["add"]], imp(
        f"( P e. EQn \\/ E. m e. NN0 E. n e. NN0 P = {SUM('m', 'n')} )", PSL))
    o2 = pf.add("orim12i", [ex["mul"], ex["bor"]], imp(
        f"( E. m e. NN0 E. n e. NN0 P = {MUL('m', 'n')} \\/ E. n e. NN0 P "
        f"= {BOR('n')} )", PSR))
    o3 = pf.add("orim12i", [o1, o2], imp(split_imp(pf.F[r])[1], PSI))
    fwd = pf.add("syl", [r, o3], imp("P e. R0n", PSI))
    b1 = pf.add("sseli", [pf.lem("eqthnssrzn")], "( P e. EQn -> P e. R0n )")
    b2 = _back(pf, D2, "w", SUMW("w"), "rznadd", [F1("w"), F2("w")])
    b3 = _back(pf, D2, "w", MULW("w"), "rznmul", [F1("w"), F2("w")])
    b4 = _back(pf, "( 0 ..^ P )", "k", BOR("k"), "rznbor", ["k"])
    j1 = pf.add("jaoi", [b1, b2], imp(PSL, "P e. R0n"))
    j2 = pf.add("jaoi", [b3, b4], imp(PSR, "P e. R0n"))
    j3 = pf.add("jaoi", [j1, j2], imp(PSI, "P e. R0n"))
    concl = f"( P e. R0n <-> {PSI} )"
    q = pf.add("impbii", [fwd, j3], concl)
    T("rzndecel", "Membership in Cobham's theory ` R0n ` by bounded "
      "searches:  a code is in ` R0n ` iff it is an equality axiom, or the "
      "sum or product axiom of the components of a number below its Cantor "
      "pair with itself, or the ` BOrn ` axiom of a number below it.",
      concl, done(pf, "", q, concl), dv=["$d k m n w P $."])


_el()


# ===========================================================================
# 6. The characteristic functions.
# ===========================================================================
def _elements(s):
    """The members of the brace groups ` { a , b , c } ` at top level."""
    tk = s.split()
    out, cur, depth, inside = [], [], 0, False
    for t in tk:
        if t == "{" and not inside:
            inside, depth, cur, grp = True, 0, [], []
            continue
        if inside:
            if t in ("(", "{"):
                depth += 1
            elif t in (")", "}"):
                if t == "}" and depth == 0:
                    grp.append(" ".join(cur))
                    out.append(grp)
                    inside = False
                    continue
                depth -= 1
            if t == "," and depth == 0:
                grp.append(" ".join(cur))
                cur = []
            else:
                cur.append(t)
    return out


def _eqpr():
    pf = Pf()
    d = pf.lem("df-eqthn")
    (E1, E2, E3), (E4, E5, E6) = _elements(pf.F[d].split(" = ", 1)[1])
    E = [E1, E2, E3, E4, E5, E6]
    PR = lambda a, b: f"{{ {a} , {b} }}"
    SN = lambda a: f"{{ {a} }}"
    UL = f"( {PR(E1, E2)} u. {SN(E3)} )"
    UR = f"( {PR(E4, E5)} u. {SN(E6)} )"
    U = f"( {UL} u. {UR} )"
    t1 = pf.lem("df-tp", A=E1, B=E2, C=E3)
    t2 = pf.lem("df-tp", A=E4, B=E5, C=E6)
    u = pf.add("uneq12i", [t1, t2], f"( {{ {E1} , {E2} , {E3} }} u. {{ {E4} "
                                    f", {E5} , {E6} }} ) = {U}")
    eq = pf.add("eqtri", [d, u], f"EQn = {U}")
    sub = pf.add("sstri", [pf.lem("eqthnss"), pf.lem("sformss", N="0")],
                 "EQn C_ NN0")
    for k, e in enumerate(E):
        vx = pf.add("fvex", [], f"{e} e. _V")
        grp, pos = divmod(k, 3)
        small = [PR(E1, E2), SN(E3), PR(E4, E5), SN(E6)][2 * grp + pos // 2]
        a = pf.add({0: "prid1", 1: "prid2", 2: "snid"}[pos], [vx],
                   f"{e} e. {small}")
        half = [UL, UR][grp]
        b = pf.add("ax-mp", [a, pf.add("elun1" if pos < 2 else "elun2", [],
                   imp(f"{e} e. {small}", f"{e} e. {half}"))],
                   f"{e} e. {half}")
        c = pf.add("ax-mp", [b, pf.add("elun1" if grp == 0 else "elun2", [],
                   imp(f"{e} e. {half}", f"{e} e. {U}"))], f"{e} e. {U}")
        f = pf.add("eleqtrri", [c, eq], f"{e} e. EQn")
        h = pf.add("sseli", [sub], f"( {e} e. EQn -> {e} e. NN0 )")
        n = pf.add("ax-mp", [f, h], f"{e} e. NN0")
        pf.put("T.", f"{e} e. NN0", pf.a1i("T.", n))
    el = pf.add("eleq2i", [eq], f"( p e. EQn <-> p e. {U} )")
    ib = pf.add("ifbi", [], f"( ( p e. EQn <-> p e. {U} ) -> if ( p e. EQn , "
                            f"1 , 0 ) = if ( p e. {U} , 1 , 0 ) )")
    i2 = pf.add("ax-mp", [el, ib], f"if ( p e. EQn , 1 , 0 ) = if ( p e. {U} "
                                   ", 1 , 0 )")
    i3 = pf.add("a1i", [i2], imp("p e. NN0", pf.F[i2]))
    M1 = "( p e. NN0 |-> if ( p e. EQn , 1 , 0 ) )"
    M2 = f"( p e. NN0 |-> if ( p e. {U} , 1 , 0 ) )"
    me = pf.add("mpteq2ia", [i3], f"{M1} = {M2}")
    ph = "T."
    ip = pf.prim(ph, "p", "p")
    c = [pf.prim(ph, "p", e) for e in E]
    a1 = pf.use(ph, "lsetpelpair", [ip, c[0], c[1]], x="p", A="p", B=E1,
                C=E2)
    a2 = pf.use(ph, "lsetpelsn", [ip, c[2]], x="p", A="p", B=E3)
    a3 = pf.use(ph, "lsetpelun", [a1, a2], x="p", A="p", U=PR(E1, E2),
                W=SN(E3))
    b1 = pf.use(ph, "lsetpelpair", [ip, c[3], c[4]], x="p", A="p", B=E4,
                C=E5)
    b2 = pf.use(ph, "lsetpelsn", [ip, c[5]], x="p", A="p", B=E6)
    b3 = pf.use(ph, "lsetpelun", [b1, b2], x="p", A="p", U=PR(E4, E5),
                W=SN(E6))
    d3 = pf.use(ph, "lsetpelun", [a3, b3], x="p", A="p", U=UL, W=UR)
    p2 = pf.add("mptru", [d3], f"{M2} e. PrimRec")
    concl = f"{M1} e. PrimRec"
    q = pf.add("eqeltri", [me, p2], concl)
    T("rzndeceqpr", "The characteristic function of the set ` EQn ` of "
      "equality axioms is primitive recursive:  it is a set of six "
      "constants, ~ lsetpelpair , ~ lsetpelsn and ~ lsetpelun .", concl,
      done(pf, "", q, concl))


_eqpr()


def _bex(pf, ph, v, Bd, axv):
    """` ( ph -> ( p e. NN0 |-> if ( E. v e. ( 0 ..^ Bd ) p = ax(v) , 1 ,
    0 ) ) e. PrimRec ) ` by ~ lsetpbex with the test ` F ` built from the
    primitive recursive form ` axv(c) ` of the axiom and its value lemma."""
    body = f"if ( ( NC1st ` z ) = {X(axv[1](F2('z')))} , 1 , 0 )"
    F = f"( z e. NN0 |-> {body} )"
    nf = pf.add("nftru", [], "F/ p T.")
    h1 = pf.prim(ph, "z", body)
    h2 = pf.prim(ph, "p", Bd)
    C = f"( {ph} /\\ ( p e. NN0 /\\ {v} e. NN0 ) )"
    pf.put(C, "p e. NN0", pf.add("simprl", [], imp(C, "p e. NN0")))
    pf.put(C, f"{v} e. NN0", pf.add("simprr", [], imp(C, f"{v} e. NN0")))
    a, b2 = fvmap(pf, C, F, "z", body, f"( p NCPair {v} )")
    st, b3 = pairsimp(pf, C, b2, [("p", v)])
    st = [a] + st
    if axv[2]:
        e = pf.use(C, axv[2], [pf.need(C, f"{v} e. NN0")], N=v)
        s, b3 = pf.cong(C, b3, {T_(axv[1](v)): (pf.comm(e), T_(axv[0](v)))})
        st.append(s)
    ps = f"p = {axv[0](v)}"
    assert R(b3) == f"if ( {ps} , 1 , 0 )", R(b3)
    h3 = pf.trans(C, st)
    return pf.add("lsetpbex", [nf, h1, h2, h3], imp(
        ph, f"( p e. NN0 |-> if ( E. {v} e. ( 0 ..^ {Bd} ) {ps} , 1 , 0 ) ) "
        "e. PrimRec"))


def _pr():
    pf = Pf()
    psi = tsub(PSI, "P", "p")
    el = pf.lem("rzndecel", P="p")
    ib = pf.add("ifbi", [], f"( ( p e. R0n <-> {psi} ) -> if ( p e. R0n , 1 "
                            f", 0 ) = if ( {psi} , 1 , 0 ) )")
    i2 = pf.add("ax-mp", [el, ib], f"if ( p e. R0n , 1 , 0 ) = if ( {psi} , "
                                   "1 , 0 )")
    i3 = pf.add("a1i", [i2], imp("p e. NN0", pf.F[i2]))
    M1 = "( p e. NN0 |-> if ( p e. R0n , 1 , 0 ) )"
    M2 = f"( p e. NN0 |-> if ( {psi} , 1 , 0 ) )"
    me = pf.add("mpteq2ia", [i3], f"{M1} = {M2}")
    ph = "T."
    e = pf.a1i(ph, pf.lem("rzndeceqpr"))
    s = _bex(pf, ph, "w", "( p NCPair p )", (SUMW, SUMW, None))
    m = _bex(pf, ph, "w", "( p NCPair p )", (MULW, MULW, None))
    b = _bex(pf, ph, "k", "p", (BOR, BOR2, "rzndecborval"))
    psl, psr = tsub(PSL, "P", "p"), tsub(PSR, "P", "p")

    def parts(f):
        r = g._top(f, ("\\/",))
        return r[1]

    l1, r1 = parts(psl)
    o1 = pf.use(ph, "lsetpor", [e, s], x="p", ph=l1, ps=r1)
    l2, r2 = parts(psr)
    o2 = pf.use(ph, "lsetpor", [m, b], x="p", ph=l2, ps=r2)
    o3 = pf.use(ph, "lsetpor", [o1, o2], x="p", ph=psl, ps=psr)
    p2 = pf.add("mptru", [o3], f"{M2} e. PrimRec")
    concl = f"{M1} e. PrimRec"
    q = pf.add("eqeltri", [me, p2], concl)
    T("rzndecpr", "The characteristic function of the axioms of Cobham's "
      "theory ` R0n ` is primitive recursive:  membership is the bounded "
      "search ~ rzndecel , decided with ~ lsetpbex and ~ lsetpor .", concl,
      done(pf, "", q, concl), dv=["$d c k p w z $."])


_pr()


def _ex(label, S, prlab, what):
    pf = Pf()
    C = ctx1(pf, "p e. NN0")
    body = f"if ( p e. {S} , 1 , 0 )"
    Mp = f"( p e. NN0 |-> {body} )"
    bx = f"if ( x e. {S} , 1 , 0 )"
    M = f"( x e. NN0 |-> {bx} )"
    Xe = "x = p"
    i = pf.add("id", [], imp(Xe, Xe))
    cb, _ = pf.cong(Xe, T_(bx), {"x": (i, "p")})
    me = pf.add("cbvmptv", [cb], f"{M} = {Mp}")
    mp = pf.add("eqeltri", [me, pf.lem(prlab)], f"{M} e. PrimRec")
    v, _ = fvmap(pf, C, M, "x", bx, "p")
    rg = pf.add("rgen", [v], f"A. p e. NN0 ( {M} ` p ) = {body}")
    Xe = f"t = {M}"
    s = pf.add("fveq1", [], imp(Xe, f"( t ` p ) = ( {M} ` p )"))
    s = pf.add("eqeq1d", [s], imp(Xe, f"( ( t ` p ) = {body} <-> ( {M} ` p "
                                      f") = {body} )"))
    ph = f"A. p e. NN0 ( t ` p ) = {body}"
    s = pf.add("ralbidv", [s], imp(Xe, f"( {ph} <-> {pf.F[rg]} )"))
    r = pf.add("rspcev", [s], f"( ( {M} e. PrimRec /\\ {pf.F[rg]} ) -> "
                              f"E. t e. PrimRec {ph} )")
    concl = f"E. t e. PrimRec {ph}"
    q = pf.add("mp2an", [mp, rg, r], concl)
    T(label, f"The {what} is decidable:  some primitive recursive function "
      "is ` 1 ` exactly at its members, namely ~ " + prlab + " .", concl,
      done(pf, "", q, concl), dv=["$d p t x $."])


_ex("rzndeceqex", "EQn", "rzndeceqpr", "set ` EQn ` of equality axioms")
_ex("rzndecex", "R0n", "rzndecpr", "set ` R0n ` of axioms of Cobham's theory")
