"""Provability in a decidable theory is computably enumerable.  Under three
hypotheses (the derivation checker, negation on formulas and the theory are
primitive recursive), the relation "the pair ` ( l NCPair d ) ` codes a
derivation of ` p ` from the axioms coded by ` l ` " is primitive recursive,
and the set of theorems is the domain of the minimization ` prMin ` of a
primitive recursive function, so it is the domain of a partial recursive
function.

Notes:  the bound variables of the hypotheses (` d ` and ` p ` ) are kept
out of every context in which ` p ` , ` l ` or ` d ` is generalized:  the
evaluation lemma ~ prvnceval has no context at all, and the main lemmas
first produce the explicit function ` RS ` (a mapping in ` x ` whose body
mentions only ` T ` ), so that the step to ` E. r ` needs no renaming."""

AUTHOR = "opus"
ALL = []


def imp(a, b):
    return f"( {a} -> {b} )"


def bi(a, b):
    return f"( {a} <-> {b} )"


def eq(a, b):
    return f"{a} = {b}"


def AND(*xs):
    return "( " + " /\\ ".join(xs) + " )"


class P:
    def __init__(self):
        self.steps = []
        self.k = 0

    def s(self, ref, hyps=(), f=None):
        self.k += 1
        name = f"s{self.k}"
        if isinstance(hyps, str):
            hyps = hyps.split()
        st = (name, ref, " ".join(hyps))
        if f is not None:
            st = st + ("|- " + " ".join(f.split()),)
        self.steps.append(st)
        return name


def T(label, text, concl, pf, dv=(), hyps=()):
    th = dict(label=label, lean=None, text=text, hyps=list(hyps),
              concl="|- " + " ".join(concl.split()), steps=pf.steps,
              dvlines=list(dv))
    ALL.append(th)
    return th


def dvall(*groups):
    out = []
    for g in groups:
        out.append("$d " + " ".join(g) + " $.")
    return out


SF0 = "( SForm ` 0 )"
TS = f"T C_ {SF0}"


def COND(P_, L, D, F="DConcn", H="FNeg"):
    if F == "DConcn":
        Fd = f"( DConcn ` {D} )"
    else:
        Fd = f"( {F} ` {D} )"
    return (f"( {D} e. Drvn /\\ ( ( LSetn ` {L} ) C_ T /\\ ( LSetn ` {Fd} )"
            f" = ( ( {H} \" ( LSetn ` {L} ) ) u. {{ {P_} }} ) ) )")


def E3(P_, L, D, F, H):
    Fd = f"( DConcn ` {D} )" if F == "DConcn" else f"( {F} ` {D} )"
    return (f"( LSetn ` {Fd} ) = ( ( {H} \" ( LSetn ` {L} ) ) u. "
            f"{{ {P_} }} )")


IF = lambda c, a="1", b="0": f"if ( {c} , {a} , {b} )"
DS = "( NC2nd ` ( NC2nd ` x ) )"
LS = "( NC1st ` ( NC2nd ` x ) )"
PS = "( NC1st ` x )"
RS = f"( x e. NN0 |-> {IF(COND(PS, LS, DS))} )"
KC = "A. d e. NN0 ( C ` d ) = if ( d e. Drvn , 1 , 0 )"
KH = f"A. p e. {SF0} ( H ` p ) = ( FNeg ` p )"
KU = "A. p e. NN0 ( U ` p ) = if ( p e. T , 1 , 0 )"
KF = "A. d e. NN ( F ` d ) = ( DConcn ` d )"
K1 = "E. c e. PrimRec A. d e. NN0 ( c ` d ) = if ( d e. Drvn , 1 , 0 )"
K2 = f"E. h e. PrimRec A. p e. {SF0} ( h ` p ) = ( FNeg ` p )"
K3 = "E. t e. PrimRec A. p e. NN0 ( t ` p ) = if ( p e. T , 1 , 0 )"
KD = "E. f e. PrimRec A. d e. NN ( f ` d ) = ( DConcn ` d )"


# ---------------------------------------------------------------------------
def thm_ima():
    pf = P()
    c = f"( H : NN0 --> NN0 /\\ {KH} /\\ S C_ {SF0} )"
    a1 = pf.s("simp1", [], imp(c, "H : NN0 --> NN0"))
    a2 = pf.s("ffn", [], imp("H : NN0 --> NN0", "H Fn NN0"))
    a3 = pf.s("syl", [a1, a2], imp(c, "H Fn NN0"))
    b1 = pf.s("fnegfn", [], "FNeg Fn NN0")
    b2 = pf.s("a1i", [b1], imp(c, "FNeg Fn NN0"))
    s1 = pf.s("simp3", [], imp(c, f"S C_ {SF0}"))
    s2 = pf.s("sformss", [], f"{SF0} C_ NN0")
    s3 = pf.s("a1i", [s2], imp(c, f"{SF0} C_ NN0"))
    s4 = pf.s("sstrd", [s1, s3], imp(c, "S C_ NN0"))
    j1 = pf.s("jca", [a3, b2], imp(c, "( H Fn NN0 /\\ FNeg Fn NN0 )"))
    j2 = pf.s("jca", [j1, s4], imp(c, "( ( H Fn NN0 /\\ FNeg Fn NN0 ) /\\ "
                                      "S C_ NN0 )"))
    R = "( ( H |` S ) = ( FNeg |` S ) <-> A. p e. S ( H ` p ) = ( FNeg ` p ) )"
    f1 = pf.s("fvreseq", [], imp("( ( H Fn NN0 /\\ FNeg Fn NN0 ) /\\ "
                                 "S C_ NN0 )", R))
    f2 = pf.s("syl", [j2, f1], imp(c, R))
    k1 = pf.s("simp2", [], imp(c, KH))
    k2 = pf.s("ssralv", [], imp(f"S C_ {SF0}", imp(
        KH, "A. p e. S ( H ` p ) = ( FNeg ` p )")))
    k3 = pf.s("syl", [s1, k2], imp(c, imp(
        KH, "A. p e. S ( H ` p ) = ( FNeg ` p )")))
    k4 = pf.s("mpd", [k1, k3], imp(c, "A. p e. S ( H ` p ) = ( FNeg ` p )"))
    r1 = pf.s("mpbird", [k4, f2], imp(c, "( H |` S ) = ( FNeg |` S )"))
    r2 = pf.s("rneqd", [r1], imp(c, "ran ( H |` S ) = ran ( FNeg |` S )"))
    d1 = pf.s("df-ima", [], "( H \" S ) = ran ( H |` S )")
    d2 = pf.s("df-ima", [], "( FNeg \" S ) = ran ( FNeg |` S )")
    pf.s("3eqtr4g", [r2, d1, d2], imp(c, "( H \" S ) = ( FNeg \" S )"))
    T("prvnceima", "A function on nonnegative integers that agrees with "
      "the negation ` FNeg ` on formulas has the same image as ` FNeg ` "
      "on every set of formulas.", imp(c, "( H \" S ) = ( FNeg \" S )"),
      pf, dv=dvall(["p", "H"], ["p", "S"]))


thm_ima()


# ---------------------------------------------------------------------------
def thm_cond():
    pf = P()
    c0 = f"( ( {KF} /\\ ( H : NN0 --> NN0 /\\ {KH} ) ) /\\ {TS} )"
    c1 = f"( {c0} /\\ D e. Drvn )"
    SS = "( LSetn ` L ) C_ T"
    c2 = f"( {c1} /\\ {SS} )"
    FD = "( F ` D ) = ( DConcn ` D )"
    a1 = pf.s("simpll", [], imp(c0, KF))
    a2 = pf.s("adantr", [a1], imp(c1, KF))
    b1 = pf.s("drvnnn", [], imp("D e. Drvn", "D e. NN"))
    b2 = pf.s("adantl", [b1], imp(c1, "D e. NN"))
    e1 = pf.s("fveq2", [], imp("d = D", "( F ` d ) = ( F ` D )"))
    e2 = pf.s("fveq2", [], imp("d = D", "( DConcn ` d ) = ( DConcn ` D )"))
    e3 = pf.s("eqeq12d", [e1, e2], imp("d = D", bi(
        "( F ` d ) = ( DConcn ` d )", FD)))
    r1 = pf.s("rspcv", [e3], imp("D e. NN", imp(KF, FD)))
    fd = pf.s("sylc", [b2, a2, r1], imp(c1, FD))
    fd2 = pf.s("adantr", [fd], imp(c2, FD))
    l1 = pf.s("fveq2d", [fd2], imp(c2, "( LSetn ` ( F ` D ) ) = "
                                      "( LSetn ` ( DConcn ` D ) )"))
    s1 = pf.s("simpr", [], imp(c2, SS))
    t1 = pf.s("simpr", [], imp(c0, TS))
    t2 = pf.s("adantr", [t1], imp(c1, TS))
    t3 = pf.s("adantr", [t2], imp(c2, TS))
    s2 = pf.s("sstrd", [s1, t3], imp(c2, f"( LSetn ` L ) C_ {SF0}"))
    h1 = pf.s("simplr", [], imp(c0, f"( H : NN0 --> NN0 /\\ {KH} )"))
    h2 = pf.s("adantr", [h1], imp(c1, f"( H : NN0 --> NN0 /\\ {KH} )"))
    h3 = pf.s("adantr", [h2], imp(c2, f"( H : NN0 --> NN0 /\\ {KH} )"))
    h4 = pf.s("simpld", [h3], imp(c2, "H : NN0 --> NN0"))
    h5 = pf.s("simprd", [h3], imp(c2, KH))
    A3 = f"( H : NN0 --> NN0 /\\ {KH} /\\ ( LSetn ` L ) C_ {SF0} )"
    j = pf.s("3jca", [h4, h5, s2], imp(c2, A3))
    IM = "( H \" ( LSetn ` L ) ) = ( FNeg \" ( LSetn ` L ) )"
    i1 = pf.s("prvnceima", [], imp(A3, IM))
    i2 = pf.s("syl", [j, i1], imp(c2, IM))
    u1 = pf.s("uneq1d", [i2], imp(c2, "( ( H \" ( LSetn ` L ) ) u. { P } ) "
                                      "= ( ( FNeg \" ( LSetn ` L ) ) u. "
                                      "{ P } )"))
    q1 = pf.s("eqeq12d", [l1, u1], imp(c2, bi(E3("P", "L", "D", "F", "H"),
                                              E3("P", "L", "D", "DConcn",
                                                 "FNeg"))))
    q2 = pf.s("pm5.32da", [q1], imp(c1, bi(
        f"( {SS} /\\ {E3('P', 'L', 'D', 'F', 'H')} )",
        f"( {SS} /\\ {E3('P', 'L', 'D', 'DConcn', 'FNeg')} )")))
    concl = imp(c0, bi(COND("P", "L", "D", "F", "H"), COND("P", "L", "D")))
    pf.s("pm5.32da", [q2], concl)
    T("prvncecond", "Under the hypotheses that ` F ` agrees with "
      "` DConcn ` on positive integers and ` H ` with ` FNeg ` on "
      "formulas, the test whether ` D ` codes a derivation of ` P ` from "
      "the axioms of ` T ` coded by ` L ` may use ` F ` and ` H ` "
      "instead.", concl, pf, dv=dvall(["d", "D"], ["d", "F"], ["p", "H"], ["p", "L"]))


thm_cond()


# ---------------------------------------------------------------------------
def thm_eval():
    pf = P()
    c = "( p e. NN0 /\\ l e. NN0 /\\ d e. NN0 )"
    X = "( p NCPair ( l NCPair d ) )"
    c4 = f"( {c} /\\ x = {X} )"
    p1 = pf.s("simp1", [], imp(c, "p e. NN0"))
    l1 = pf.s("simp2", [], imp(c, "l e. NN0"))
    d1 = pf.s("simp3", [], imp(c, "d e. NN0"))
    ld = pf.s("jca", [l1, d1], imp(c, "( l e. NN0 /\\ d e. NN0 )"))
    n1 = pf.s("ncpaircl", [], imp("( l e. NN0 /\\ d e. NN0 )",
                                  "( l NCPair d ) e. NN0"))
    n2 = pf.s("syl", [ld, n1], imp(c, "( l NCPair d ) e. NN0"))
    pq = pf.s("jca", [p1, n2], imp(c, "( p e. NN0 /\\ ( l NCPair d ) e. NN0 )"))
    n3 = pf.s("ncpaircl", [], imp("( p e. NN0 /\\ ( l NCPair d ) e. NN0 )",
                                  f"{X} e. NN0"))
    xin = pf.s("syl", [pq, n3], imp(c, f"{X} e. NN0"))
    # components of X
    e1 = pf.s("nc1stpair", [], imp("( p e. NN0 /\\ ( l NCPair d ) e. NN0 )",
                                   f"( NC1st ` {X} ) = p"))
    e1 = pf.s("syl", [pq, e1], imp(c, f"( NC1st ` {X} ) = p"))
    e2 = pf.s("nc2ndpair", [], imp("( p e. NN0 /\\ ( l NCPair d ) e. NN0 )",
                                   f"( NC2nd ` {X} ) = ( l NCPair d )"))
    e2 = pf.s("syl", [pq, e2], imp(c, f"( NC2nd ` {X} ) = ( l NCPair d )"))
    e3 = pf.s("nc1stpair", [], imp("( l e. NN0 /\\ d e. NN0 )",
                                   "( NC1st ` ( l NCPair d ) ) = l"))
    e3 = pf.s("syl", [ld, e3], imp(c, "( NC1st ` ( l NCPair d ) ) = l"))
    e4 = pf.s("nc2ndpair", [], imp("( l e. NN0 /\\ d e. NN0 )",
                                   "( NC2nd ` ( l NCPair d ) ) = d"))
    e4 = pf.s("syl", [ld, e4], imp(c, "( NC2nd ` ( l NCPair d ) ) = d"))
    e1, e2, e3, e4 = [pf.s("adantr", [e], imp(c4, f)) for e, f in [
        (e1, f"( NC1st ` {X} ) = p"), (e2, f"( NC2nd ` {X} ) = ( l NCPair d )"),
        (e3, "( NC1st ` ( l NCPair d ) ) = l"),
        (e4, "( NC2nd ` ( l NCPair d ) ) = d")]]
    x1 = pf.s("simpr", [], imp(c4, f"x = {X}"))
    f1 = pf.s("fveq2d", [x1], imp(c4, f"( NC1st ` x ) = ( NC1st ` {X} )"))
    P_ = pf.s("eqtrd", [f1, e1], imp(c4, f"{PS} = p"))
    f2 = pf.s("fveq2d", [x1], imp(c4, f"( NC2nd ` x ) = ( NC2nd ` {X} )"))
    f2 = pf.s("eqtrd", [f2, e2], imp(c4, "( NC2nd ` x ) = ( l NCPair d )"))
    f3 = pf.s("fveq2d", [f2], imp(c4, f"{LS} = ( NC1st ` ( l NCPair d ) )"))
    L_ = pf.s("eqtrd", [f3, e3], imp(c4, f"{LS} = l"))
    f4 = pf.s("fveq2d", [f2], imp(c4, f"{DS} = ( NC2nd ` ( l NCPair d ) )"))
    D_ = pf.s("eqtrd", [f4, e4], imp(c4, f"{DS} = d"))
    g1 = pf.s("eleq1d", [D_], imp(c4, bi(f"{DS} e. Drvn", "d e. Drvn")))
    g2 = pf.s("fveq2d", [L_], imp(c4, f"( LSetn ` {LS} ) = ( LSetn ` l )"))
    g3 = pf.s("sseq1d", [g2], imp(c4, bi(f"( LSetn ` {LS} ) C_ T",
                                         "( LSetn ` l ) C_ T")))
    g4 = pf.s("fveq2d", [D_], imp(c4, f"( DConcn ` {DS} ) = ( DConcn ` d )"))
    g5 = pf.s("fveq2d", [g4], imp(c4, f"( LSetn ` ( DConcn ` {DS} ) ) = "
                                      "( LSetn ` ( DConcn ` d ) )"))
    g6 = pf.s("imaeq2d", [g2], imp(c4, f"( FNeg \" ( LSetn ` {LS} ) ) = "
                                       "( FNeg \" ( LSetn ` l ) )"))
    g7 = pf.s("sneqd", [P_], imp(c4, f"{{ {PS} }} = {{ p }}"))
    g8 = pf.s("uneq12d", [g6, g7], imp(
        c4, f"( ( FNeg \" ( LSetn ` {LS} ) ) u. {{ {PS} }} ) = "
            "( ( FNeg \" ( LSetn ` l ) ) u. { p } )"))
    g9 = pf.s("eqeq12d", [g5, g8], imp(c4, bi(
        E3(PS, LS, DS, "DConcn", "FNeg"), E3("p", "l", "d", "DConcn",
                                             "FNeg"))))
    h1 = pf.s("anbi12d", [g3, g9], None)
    h2 = pf.s("anbi12d", [g1, h1], imp(c4, bi(COND(PS, LS, DS),
                                              COND("p", "l", "d"))))
    h3 = pf.s("ifbid", [h2], imp(c4, eq(IF(COND(PS, LS, DS)),
                                        IF(COND("p", "l", "d")))))
    m = pf.s("eqidd", [], imp(c, eq(RS, RS)))
    v1 = pf.s("1ex", [], "1 e. _V")
    v0 = pf.s("c0ex", [], "0 e. _V")
    v = pf.s("ifex", [v1, v0], f"{IF(COND('p', 'l', 'd'))} e. _V")
    v = pf.s("a1i", [v], imp(c, f"{IF(COND('p', 'l', 'd'))} e. _V"))
    concl = imp(c, eq(f"( {RS} ` {X} )", IF(COND("p", "l", "d"))))
    pf.s("fvmptd", [m, h3, xin, v], concl)
    T("prvnceval", "The value of the test of derivations at the "
      "triple ` ( p NCPair ( l NCPair d ) ) ` : 1 when ` d ` codes a "
      "derivation whose conclusion is the negations of the axioms coded "
      "by ` l ` together with ` p ` , and 0 otherwise.", concl, pf,
      dv=dvall(["d", "l", "p", "x"], ["x", "T"]))


thm_eval()


# ---------------------------------------------------------------------------
GK = "( k e. NN0 |-> if ( ( LSetn ` k ) C_ T , 1 , 0 ) )"
AC = f"( C e. PrimRec /\\ {KC} )"
AH = f"( H e. PrimRec /\\ {KH} )"
AU = f"( U e. PrimRec /\\ {KU} )"
AF = f"( F e. PrimRec /\\ {KF} )"
A3 = f"( {AC} /\\ {AH} /\\ {AU} )"
PHI = f"( {A3} /\\ ( {AF} /\\ {TS} ) )"


def PRM(v, b):
    return f"( {v} e. NN0 |-> {b} ) e. PrimRec"


def thm_rp():
    pf = P()
    c = PHI
    a3 = pf.s("simpl", [], imp(c, A3))
    ac = pf.s("simp1d", [a3], imp(c, AC))
    ah = pf.s("simp2d", [a3], imp(c, AH))
    au = pf.s("simp3d", [a3], imp(c, AU))
    af = pf.s("simprl", [], imp(c, AF))
    ts = pf.s("simprr", [], imp(c, TS))
    cpr = pf.s("simpld", [ac], imp(c, "C e. PrimRec"))
    kc = pf.s("simprd", [ac], imp(c, KC))
    hpr = pf.s("simpld", [ah], imp(c, "H e. PrimRec"))
    kh = pf.s("simprd", [ah], imp(c, KH))
    upr = pf.s("simpld", [au], imp(c, "U e. PrimRec"))
    ku = pf.s("simprd", [au], imp(c, KU))
    fpr = pf.s("simpld", [af], imp(c, "F e. PrimRec"))
    kf = pf.s("simprd", [af], imp(c, KF))
    # closed mappings in x
    m0 = pf.s("primrecmptid", [], PRM("x", "x"))
    m2 = pf.s("primrecmpt2nd", [], imp(PRM("x", "x"),
                                       PRM("x", "( NC2nd ` x )")))
    m2 = pf.s("ax-mp", [m0, m2], PRM("x", "( NC2nd ` x )"))
    mD = pf.s("primrecmpt2nd", [], imp(PRM("x", "( NC2nd ` x )"),
                                       PRM("x", DS)))
    mD = pf.s("ax-mp", [m2, mD], PRM("x", DS))
    mL = pf.s("primrecmpt1st", [], imp(PRM("x", "( NC2nd ` x )"),
                                       PRM("x", LS)))
    mL = pf.s("ax-mp", [m2, mL], PRM("x", LS))
    mP = pf.s("primrecmpt1st", [], imp(PRM("x", "x"), PRM("x", PS)))
    mP = pf.s("ax-mp", [m0, mP], PRM("x", PS))
    n1 = pf.s("1nn0", [], "1 e. NN0")
    m1 = pf.s("primrecmptconst", [], imp("1 e. NN0", PRM("x", "1")))
    m1 = pf.s("ax-mp", [n1, m1], PRM("x", "1"))
    n0 = pf.s("0nn0", [], "0 e. NN0")
    mz = pf.s("primrecmptconst", [], imp("0 e. NN0", PRM("x", "0")))
    mz = pf.s("ax-mp", [n0, mz], PRM("x", "0"))
    m1c = pf.s("a1i", [m1], imp(c, PRM("x", "1")))
    mzc = pf.s("a1i", [mz], imp(c, PRM("x", "0")))
    mDc = pf.s("a1i", [mD], imp(c, PRM("x", DS)))
    mLc = pf.s("a1i", [mL], imp(c, PRM("x", LS)))
    mPc = pf.s("a1i", [mP], imp(c, PRM("x", PS)))
    one1 = pf.s("jca", [m1c, mzc], imp(c, f"( {PRM('x', '1')} /\\ "
                                          f"{PRM('x', '0')} )"))

    def co(mA, A, Fn, fnpr):
        j = pf.s("jca", [mA, fnpr], imp(c, f"( {PRM('x', A)} /\\ "
                                           f"{Fn} e. PrimRec )"))
        l = pf.s("primrecmptco", [], imp(f"( {PRM('x', A)} /\\ "
                                         f"{Fn} e. PrimRec )",
                                         PRM("x", f"( {Fn} ` {A} )")))
        return pf.s("syl", [j, l], imp(c, PRM("x", f"( {Fn} ` {A} )")))

    def ifeq(mA, A):
        j = pf.s("jca", [mA, m1c], imp(c, f"( {PRM('x', A)} /\\ "
                                          f"{PRM('x', '1')} )"))
        ante = (f"( ( {PRM('x', A)} /\\ {PRM('x', '1')} ) /\\ ( "
                f"{PRM('x', '1')} /\\ {PRM('x', '0')} ) )")
        j = pf.s("jca", [j, one1], imp(c, ante))
        res = PRM("x", IF(f"{A} = 1"))
        l = pf.s("primrecmptifeq", [], imp(ante, res))
        return pf.s("syl", [j, l], imp(c, res))

    # test 1
    mCD = co(mDc, DS, "C", cpr)
    t1 = ifeq(mCD, f"( C ` {DS} )")
    # test 2
    u1 = pf.s("primrecf", [], imp("U e. PrimRec", "U : NN0 --> NN0"))
    u1 = pf.s("syl", [upr, u1], imp(c, "U : NN0 --> NN0"))
    u2 = pf.s("ffn", [], imp("U : NN0 --> NN0", "U Fn NN0"))
    u2 = pf.s("syl", [u1, u2], imp(c, "U Fn NN0"))
    UM = "( p e. NN0 |-> ( U ` p ) )"
    UI = "( p e. NN0 |-> if ( p e. T , 1 , 0 ) )"
    u3 = pf.s("dffn5", [], bi("U Fn NN0", f"U = {UM}"))
    u3 = pf.s("sylib", [u2, u3], imp(c, f"U = {UM}"))
    e0 = pf.s("eqid", [], "NN0 = NN0")
    u4 = pf.s("mpteq12", [], imp(f"( NN0 = NN0 /\\ {KU} )", f"{UM} = {UI}"))
    u4 = pf.s("mpan", [e0, u4], imp(KU, f"{UM} = {UI}"))
    u4 = pf.s("syl", [ku, u4], imp(c, f"{UM} = {UI}"))
    u5 = pf.s("eqtrd", [u3, u4], imp(c, f"U = {UI}"))
    u6 = pf.s("eqeltrrd", [u5, upr], imp(c, f"{UI} e. PrimRec"))
    g1 = pf.s("lsetpssdec", [], imp(f"{UI} e. PrimRec", f"{GK} e. PrimRec"))
    gpr = pf.s("syl", [u6, g1], imp(c, f"{GK} e. PrimRec"))
    mGL = co(mLc, LS, GK, gpr)
    t2 = ifeq(mGL, f"( {GK} ` {LS} )")
    # test 3
    mFD = co(mDc, DS, "F", fpr)
    e3 = E3(PS, LS, DS, "F", "H")
    j = pf.s("jca", [hpr, mFD], imp(c, f"( H e. PrimRec /\\ "
                                       f"{PRM('x', f'( F ` {DS} )')} )"))
    j2 = pf.s("jca", [mLc, mPc], imp(c, f"( {PRM('x', LS)} /\\ "
                                        f"{PRM('x', PS)} )"))
    j = pf.s("jca", [j, j2], None)
    ante = f"( ( H e. PrimRec /\\ {PRM('x', f'( F ` {DS} )')} ) /\\ ( " \
        f"{PRM('x', LS)} /\\ {PRM('x', PS)} ) )"
    l = pf.s("lsetpeqima", [], imp(ante, PRM("x", IF(e3))))
    t3 = pf.s("syl", [j, l], imp(c, PRM("x", IF(e3))))
    c1 = f"( {GK} ` {LS} ) = 1"
    c0 = f"( C ` {DS} ) = 1"
    j = pf.s("jca", [t2, t3], None)
    l = pf.s("lsetpand", [], imp(f"( {PRM('x', IF(c1))} /\\ "
                                 f"{PRM('x', IF(e3))} )",
                                 PRM("x", IF(f"( {c1} /\\ {e3} )"))))
    t23 = pf.s("syl", [j, l], imp(c, PRM("x", IF(f"( {c1} /\\ {e3} )"))))
    big = f"( {c0} /\\ ( {c1} /\\ {e3} ) )"
    j = pf.s("jca", [t1, t23], None)
    l = pf.s("lsetpand", [], imp(f"( {PRM('x', IF(c0))} /\\ "
                                 f"{PRM('x', IF(f'( {c1} /\\ {e3} )'))} )",
                                 PRM("x", IF(big))))
    t123 = pf.s("syl", [j, l], imp(c, PRM("x", IF(big))))
    # pointwise
    c5 = f"( {c} /\\ x e. NN0 )"
    x0 = pf.s("simpr", [], imp(c5, "x e. NN0"))
    x2 = pf.s("nc2ndcl", [], imp("x e. NN0", "( NC2nd ` x ) e. NN0"))
    x2 = pf.s("syl", [x0, x2], imp(c5, "( NC2nd ` x ) e. NN0"))
    xD = pf.s("nc2ndcl", [], imp("( NC2nd ` x ) e. NN0", f"{DS} e. NN0"))
    xD = pf.s("syl", [x2, xD], imp(c5, f"{DS} e. NN0"))
    xL = pf.s("nc1stcl", [], imp("( NC2nd ` x ) e. NN0", f"{LS} e. NN0"))
    xL = pf.s("syl", [x2, xL], imp(c5, f"{LS} e. NN0"))
    h1 = pf.s("fveq2", [], imp(f"d = {DS}", f"( C ` d ) = ( C ` {DS} )"))
    h2 = pf.s("eleq1", [], imp(f"d = {DS}", bi("d e. Drvn", f"{DS} e. Drvn")))
    h2 = pf.s("ifbid", [h2], imp(f"d = {DS}", eq(IF("d e. Drvn"),
                                                 IF(f"{DS} e. Drvn"))))
    h3 = pf.s("eqeq12d", [h1, h2], None)
    CI = f"( C ` {DS} ) = {IF(f'{DS} e. Drvn')}"
    r1 = pf.s("rspcv", [h3], imp(f"{DS} e. NN0", imp(KC, CI)))
    kc5 = pf.s("adantr", [kc], imp(c5, KC))
    r1 = pf.s("sylc", [xD, kc5, r1], imp(c5, CI))
    r1 = pf.s("eqeq1d", [r1], imp(c5, bi(c0, f"{IF(f'{DS} e. Drvn')} = 1")))
    i1 = pf.s("if10eq1", [], bi(f"{IF(f'{DS} e. Drvn')} = 1", f"{DS} e. Drvn"))
    q0 = pf.s("bitrdi", [r1, i1], imp(c5, bi(c0, f"{DS} e. Drvn")))
    SSL = f"( LSetn ` {LS} ) C_ T"
    k1 = pf.s("fveq2", [], imp(f"k = {LS}", f"( LSetn ` k ) = ( LSetn ` {LS} )"))
    k1 = pf.s("sseq1d", [k1], imp(f"k = {LS}", bi("( LSetn ` k ) C_ T", SSL)))
    k1 = pf.s("ifbid", [k1], imp(f"k = {LS}", eq(IF("( LSetn ` k ) C_ T"),
                                                 IF(SSL))))
    k2 = pf.s("eqid", [], eq(GK, GK))
    v1 = pf.s("1ex", [], "1 e. _V")
    v0 = pf.s("c0ex", [], "0 e. _V")
    k3 = pf.s("ifex", [v1, v0], f"{IF(SSL)} e. _V")
    k4 = pf.s("fvmpt", [k1, k2, k3], imp(f"{LS} e. NN0",
                                         eq(f"( {GK} ` {LS} )", IF(SSL))))
    k4 = pf.s("syl", [xL, k4], imp(c5, eq(f"( {GK} ` {LS} )", IF(SSL))))
    k4 = pf.s("eqeq1d", [k4], imp(c5, bi(c1, f"{IF(SSL)} = 1")))
    i2 = pf.s("if10eq1", [], bi(f"{IF(SSL)} = 1", SSL))
    q1 = pf.s("bitrdi", [k4, i2], imp(c5, bi(c1, SSL)))
    q1 = pf.s("anbi1d", [q1], imp(c5, bi(f"( {c1} /\\ {e3} )",
                                         f"( {SSL} /\\ {e3} )")))
    q2 = pf.s("anbi12d", [q0, q1], imp(c5, bi(big, COND(PS, LS, DS, "F",
                                                         "H"))))
    hf = pf.s("primrecf", [], imp("H e. PrimRec", "H : NN0 --> NN0"))
    hf = pf.s("syl", [hpr, hf], imp(c, "H : NN0 --> NN0"))
    cc = pf.s("jca", [hf, kh], imp(c, f"( H : NN0 --> NN0 /\\ {KH} )"))
    cc = pf.s("jca", [kf, cc], None)
    cc = pf.s("jca", [cc, ts], None)
    c0x = f"( ( {KF} /\\ ( H : NN0 --> NN0 /\\ {KH} ) ) /\\ {TS} )"
    cl = pf.s("prvncecond", [], imp(c0x, bi(COND(PS, LS, DS, "F", "H"),
                                            COND(PS, LS, DS))))
    cl = pf.s("syl", [cc, cl], imp(c, bi(COND(PS, LS, DS, "F", "H"),
                                         COND(PS, LS, DS))))
    cl = pf.s("adantr", [cl], imp(c5, bi(COND(PS, LS, DS, "F", "H"),
                                         COND(PS, LS, DS))))
    q3 = pf.s("bitrd", [q2, cl], imp(c5, bi(big, COND(PS, LS, DS))))
    q4 = pf.s("ifbid", [q3], imp(c5, eq(IF(big), IF(COND(PS, LS, DS)))))
    AQ = f"A. x e. NN0 {IF(big)} = {IF(COND(PS, LS, DS))}"
    q5 = pf.s("ralrimiva", [q4], imp(c, AQ))
    BM = f"( x e. NN0 |-> {IF(big)} )"
    q6 = pf.s("mpteq12", [], imp(f"( NN0 = NN0 /\\ {AQ} )", eq(BM, RS)))
    q6 = pf.s("mpan", [e0, q6], imp(AQ, eq(BM, RS)))
    q6 = pf.s("syl", [q5, q6], imp(c, eq(BM, RS)))
    concl = imp(c, f"{RS} e. PrimRec")
    pf.s("eqeltrrd", [q6, t123], concl)
    T("prvncerp", "The test whether the second component of the second "
      "component of ` x ` codes a derivation of the first component of "
      "` x ` from the axioms coded by the first component of the second "
      "component (see ~ drvnprvn ) is primitive recursive, given primitive "
      "recursive functions ` C ` deciding ` Drvn ` , ` H ` computing "
      "` FNeg ` on formulas, ` U ` deciding ` T ` and ` F ` computing "
      "` DConcn ` on positive integers.",
      concl, pf, dv=dvall(["d", "k", "p", "x"], ["d", "C"], ["d", "F"],
                          ["p", "H"], ["p", "U"], ["k", "p", "x", "T"],
                          ["x", "C"], ["x", "F"], ["x", "H"], ["x", "U"]))


thm_rp()


# ---------------------------------------------------------------------------
def tsub(s, m):
    return " ".join(m.get(t, t) for t in s.split())


KS = f"( {K1} /\\ {K2} /\\ {K3} )"
HYP = f"( {KS} /\\ {TS} )"
SETS = ["c", "d", "f", "h", "k", "l", "n", "p", "r", "t", "x", "z"]


def dvT(vs):
    return dvall(vs) + [f"$d {v} T $." for v in vs]


def thm_rpr():
    pf = P()
    m = {"C": "c", "H": "h", "U": "t", "F": "f"}
    G = f"{RS} e. PrimRec"
    a3, af, ac, ah, au = [tsub(x, m) for x in (A3, AF, AC, AH, AU)]
    X = imp(TS, G)
    s = pf.s("prvncerp", [], imp(tsub(PHI, m), G))
    s = pf.s("ex", [s], imp(a3, imp(f"( {af} /\\ {TS} )", G)))
    s = pf.s("expd", [s], imp(a3, imp(af, X)))
    s = pf.s("com12", [s], imp(af, imp(a3, X)))
    s = pf.s("rexlimiva", [s], imp(KD, imp(a3, X)))
    k = pf.s("lsetpdconc", [], KD)
    s = pf.s("ax-mp", [k, s], imp(a3, X))
    s = pf.s("3exp", [s], imp(ac, imp(ah, imp(au, X))))
    s = pf.s("rexlimiva", [s], imp(K1, imp(ah, imp(au, X))))
    s = pf.s("com12", [s], imp(ah, imp(K1, imp(au, X))))
    s = pf.s("rexlimiva", [s], imp(K2, imp(K1, imp(au, X))))
    s = pf.s("com13", [s], imp(au, imp(K1, imp(K2, X))))
    s = pf.s("rexlimiva", [s], imp(K3, imp(K1, imp(K2, X))))
    s = pf.s("3imp231", [s], imp(KS, X))
    concl = imp(HYP, G)
    pf.s("imp", [s], concl)
    T("prvncerpr", "The test of derivations of ~ prvncerp is primitive "
      "recursive when the set of derivation codes, the negation on "
      "formulas and the theory ` T ` are given by primitive recursive "
      "functions.", concl, pf, dv=dvT(["c", "d", "f", "h", "k", "p", "t",
                                         "x"]))


thm_rpr()

X3 = "( p NCPair ( l NCPair d ) )"
RREL = (f"A. p e. NN0 A. l e. NN0 A. d e. NN0 ( r ` {X3} ) = "
        f"{IF(COND('p', 'l', 'd'))}")


def thm_pr():
    pf = P()
    RV = f"( {RS} ` {X3} ) = {IF(COND('p', 'l', 'd'))}"
    a = pf.s("prvnceval", [], imp("( p e. NN0 /\\ l e. NN0 /\\ d e. NN0 )",
                                  RV))
    b = pf.s("rgen3", [a], f"A. p e. NN0 A. l e. NN0 A. d e. NN0 {RV}")
    e = f"r = {RS}"
    h = pf.s("fveq1", [], imp(e, f"( r ` {X3} ) = ( {RS} ` {X3} )"))
    h = pf.s("eqeq1d", [h], None if False else imp(e, bi(
        f"( r ` {X3} ) = {IF(COND('p', 'l', 'd'))}", RV)))
    h = pf.s("ralbidv", [h], imp(e, bi(
        f"A. d e. NN0 ( r ` {X3} ) = {IF(COND('p', 'l', 'd'))}",
        f"A. d e. NN0 {RV}")))
    h = pf.s("ralbidv", [h], imp(e, bi(
        f"A. l e. NN0 A. d e. NN0 ( r ` {X3} ) = "
        f"{IF(COND('p', 'l', 'd'))}", f"A. l e. NN0 A. d e. NN0 {RV}")))
    h = pf.s("ralbidv", [h], imp(e, bi(RREL, f"A. p e. NN0 A. l e. NN0 "
                                              f"A. d e. NN0 {RV}")))
    G = f"E. r e. PrimRec {RREL}"
    r = pf.s("rspcev", [h], imp(f"( {RS} e. PrimRec /\\ A. p e. NN0 A. l e. "
                                f"NN0 A. d e. NN0 {RV} )", G))
    r = pf.s("mpan2", [b, r], imp(f"{RS} e. PrimRec", G))
    q = pf.s("prvncerpr", [], imp(HYP, f"{RS} e. PrimRec"))
    concl = imp(HYP, G)
    pf.s("syl", [q, r], concl)
    T("prvncepr", "The proof relation of a decidable theory is primitive "
      "recursive:  if the set ` Drvn ` of derivation codes, the negation "
      "` FNeg ` on formulas and the theory ` T ` are given by primitive "
      "recursive functions, a primitive recursive ` r ` has value 1 at "
      "` ( p NCPair ( l NCPair d ) ) ` exactly when ` d ` codes a "
      "derivation whose conclusion consists of ` p ` and the negations "
      "of the axioms of ` T ` coded by ` l ` , and 0 otherwise.  By "
      "~ drvnprvn , ` T |-n p ` holds exactly when such ` l ` and ` d ` "
      "exist.", concl, pf, dv=dvT(SETS))


thm_pr()


def thm_rex():
    pf = P()
    LHS = "E. n e. NN0 ( F ` ( Q NCPair n ) ) = K"
    RHS = "E. l e. NN0 E. d e. NN0 ( F ` ( Q NCPair ( l NCPair d ) ) ) = K"
    A1, B1 = "( NC1st ` n )", "( NC2nd ` n )"
    W = lambda a: f"( F ` ( Q NCPair {a} ) ) = K"
    e = f"l = {A1}"
    h1 = pf.s("oveq1", [], imp(e, f"( l NCPair d ) = ( {A1} NCPair d )"))
    h1 = pf.s("oveq2d", [h1], imp(e, f"( Q NCPair ( l NCPair d ) ) = "
                                     f"( Q NCPair ( {A1} NCPair d ) )"))
    h1 = pf.s("fveq2d", [h1], imp(e, f"( F ` ( Q NCPair ( l NCPair d ) ) ) "
                                     f"= ( F ` ( Q NCPair ( {A1} NCPair d "
                                     ") ) )"))
    h1 = pf.s("eqeq1d", [h1], imp(e, bi(W("( l NCPair d )"),
                                        W(f"( {A1} NCPair d )"))))
    e = f"d = {B1}"
    h2 = pf.s("oveq2", [], imp(e, f"( {A1} NCPair d ) = ( {A1} NCPair {B1} )"))
    h2 = pf.s("oveq2d", [h2], imp(e, f"( Q NCPair ( {A1} NCPair d ) ) = "
                                     f"( Q NCPair ( {A1} NCPair {B1} ) )"))
    h2 = pf.s("fveq2d", [h2], imp(e, f"( F ` ( Q NCPair ( {A1} NCPair d "
                                     f") ) ) = ( F ` ( Q NCPair ( {A1} "
                                     f"NCPair {B1} ) ) )"))
    h2 = pf.s("eqeq1d", [h2], imp(e, bi(W(f"( {A1} NCPair d )"),
                                        W(f"( {A1} NCPair {B1} )"))))
    ps = W(f"( {A1} NCPair {B1} )")
    r = pf.s("rspc2ev", [h1, h2], imp(f"( {A1} e. NN0 /\\ {B1} e. NN0 /\\ "
                                      f"{ps} )", RHS))
    cx = f"( n e. NN0 /\\ {W('n')} )"
    a = pf.s("nc1stcl", [], imp("n e. NN0", f"{A1} e. NN0"))
    a = pf.s("adantr", [a], imp(cx, f"{A1} e. NN0"))
    b = pf.s("nc2ndcl", [], imp("n e. NN0", f"{B1} e. NN0"))
    b = pf.s("adantr", [b], imp(cx, f"{B1} e. NN0"))
    q = pf.s("ncpair1st2nd", [], imp("n e. NN0", f"( {A1} NCPair {B1} ) = n"))
    q = pf.s("oveq2d", [q], imp("n e. NN0", f"( Q NCPair ( {A1} NCPair {B1} "
                                            ") ) = ( Q NCPair n )"))
    q = pf.s("fveq2d", [q], imp("n e. NN0", f"( F ` ( Q NCPair ( {A1} "
                                            f"NCPair {B1} ) ) ) = "
                                            "( F ` ( Q NCPair n ) )"))
    q = pf.s("eqeq1d", [q], imp("n e. NN0", bi(ps, W("n"))))
    q = pf.s("adantr", [q], imp(cx, bi(ps, W("n"))))
    w = pf.s("simpr", [], imp(cx, W("n")))
    q = pf.s("mpbird", [w, q], imp(cx, ps))
    j = pf.s("3jca", [a, b, q], None)
    j = pf.s("syl", [j, r], imp(cx, RHS))
    one = pf.s("rexlimiva", [j], imp(LHS, RHS))
    e = "n = ( l NCPair d )"
    h3 = pf.s("oveq2", [], imp(e, "( Q NCPair n ) = ( Q NCPair ( l NCPair "
                                  "d ) )"))
    h3 = pf.s("fveq2d", [h3], imp(e, "( F ` ( Q NCPair n ) ) = "
                                     "( F ` ( Q NCPair ( l NCPair d ) ) )"))
    h3 = pf.s("eqeq1d", [h3], imp(e, bi(W("n"), W("( l NCPair d )"))))
    r2 = pf.s("rspcev", [h3], imp(f"( ( l NCPair d ) e. NN0 /\\ "
                                  f"{W('( l NCPair d )')} )", LHS))
    c2 = pf.s("ncpaircl", [], imp("( l e. NN0 /\\ d e. NN0 )",
                                  "( l NCPair d ) e. NN0"))
    r2 = pf.s("sylan", [c2, r2], imp(f"( ( l e. NN0 /\\ d e. NN0 ) /\\ "
                                     f"{W('( l NCPair d )')} )", LHS))
    r2 = pf.s("ex", [r2], None)
    two = pf.s("rexlimivv", [r2], imp(RHS, LHS))
    concl = bi(LHS, RHS)
    pf.s("impbii", [one, two], concl)
    T("prvncerex", "A search over all nonnegative integers ` n ` is a "
      "search over all pairs ` ( l NCPair d ) ` .", concl, pf,
      dv=dvall(["d", "l", "n"], ["d", "l", "n", "F"], ["d", "l", "n", "Q"],
               ["d", "l", "n", "K"]))


thm_rex()


# ---------------------------------------------------------------------------
GZ = f"( z e. NN0 |-> if ( ( {RS} ` z ) = 1 , 0 , 1 ) )"
CE = "E. f e. PartRec { p | T |-n p } = dom f"
PSI = ("( ( LSetn ` l ) C_ T /\\ ( LSetn ` ( DConcn ` d ) ) = ( ( FNeg \" "
       "( LSetn ` l ) ) u. { p } ) )")
X1 = f"E. l e. NN0 E. d e. Drvn {PSI}"


def thm_dm():
    pf = P()
    th = f"( {RS} e. PrimRec /\\ {TS} )"
    rpr = pf.s("simpl", [], imp(th, f"{RS} e. PrimRec"))
    ts = pf.s("simpr", [], imp(th, TS))
    m0 = pf.s("primrecmptid", [], PRM("z", "z"))
    m0 = pf.s("a1i", [m0], imp(th, PRM("z", "z")))
    j = pf.s("jca", [m0, rpr], None)
    RZ = f"( {RS} ` z )"
    l = pf.s("primrecmptco", [], imp(f"( {PRM('z', 'z')} /\\ {RS} e. "
                                     "PrimRec )", PRM("z", RZ)))
    mR = pf.s("syl", [j, l], imp(th, PRM("z", RZ)))
    n1 = pf.s("1nn0", [], "1 e. NN0")
    m1 = pf.s("primrecmptconst", [], imp("1 e. NN0", PRM("z", "1")))
    m1 = pf.s("ax-mp", [n1, m1], PRM("z", "1"))
    m1 = pf.s("a1i", [m1], imp(th, PRM("z", "1")))
    n0 = pf.s("0nn0", [], "0 e. NN0")
    mz = pf.s("primrecmptconst", [], imp("0 e. NN0", PRM("z", "0")))
    mz = pf.s("ax-mp", [n0, mz], PRM("z", "0"))
    mz = pf.s("a1i", [mz], imp(th, PRM("z", "0")))
    ante = (f"( ( {PRM('z', RZ)} /\\ {PRM('z', '1')} ) /\\ ( "
            f"{PRM('z', '0')} /\\ {PRM('z', '1')} ) )")
    j1 = pf.s("jca", [mR, m1], None)
    j2 = pf.s("jca", [mz, m1], None)
    j = pf.s("jca", [j1, j2], imp(th, ante))
    l = pf.s("primrecmptifeq", [], imp(ante, f"{GZ} e. PrimRec"))
    gpr = pf.s("syl", [j, l], imp(th, f"{GZ} e. PrimRec"))
    PM = f"( prMin ` {GZ} )"
    l = pf.s("prminpartrec", [], imp(f"{GZ} e. PrimRec", f"{PM} e. PartRec"))
    ppr = pf.s("syl", [gpr, l], imp(th, f"{PM} e. PartRec"))
    l = pf.s("primrecf", [], imp(f"{GZ} e. PrimRec", f"{GZ} : NN0 --> NN0"))
    gf = pf.s("syl", [gpr, l], imp(th, f"{GZ} : NN0 --> NN0"))
    EGZ = f"E. n e. NN0 ( {GZ} ` ( p NCPair n ) ) = 0"
    DM = bi(f"p e. dom {PM}", f"( p e. NN0 /\\ {EGZ} )")
    l = pf.s("prmindmtot", [], imp(f"{GZ} : NN0 --> NN0", DM))
    dm = pf.s("syl", [gf, l], imp(th, DM))
    # (a) provability by derivations
    v1 = pf.s("fvex", [], f"{SF0} e. _V")
    tv = pf.s("ssexg", [], imp(f"( {TS} /\\ {SF0} e. _V )", "T e. _V"))
    tv = pf.s("mpan2", [v1, tv], imp(TS, "T e. _V"))
    tv = pf.s("syl", [ts, tv], imp(th, "T e. _V"))
    pv = pf.s("vex", [], "p e. _V")
    pv = pf.s("a1i", [pv], imp(th, "p e. _V"))
    j = pf.s("3jca", [ts, tv, pv], None)
    l = pf.s("drvnprvn", [], imp(f"( {TS} /\\ T e. _V /\\ p e. _V )",
                                 bi("T |-n p", X1)))
    pa = pf.s("syl", [j, l], imp(th, bi("T |-n p", X1)))
    # (b) derivation codes are numbers
    d1 = pf.s("drvnss", [], "Drvn C_ NN")
    d2 = pf.s("nnssnn0", [], "NN C_ NN0")
    d3 = pf.s("sstri", [d1, d2], "Drvn C_ NN0")
    CND = COND("p", "l", "d")
    EC = f"E. l e. NN0 E. d e. NN0 {CND}"
    l = pf.s("rexss", [], imp("Drvn C_ NN0", bi(
        f"E. d e. Drvn {PSI}", f"E. d e. NN0 {CND}")))
    l = pf.s("ax-mp", [d3, l], bi(f"E. d e. Drvn {PSI}",
                                   f"E. d e. NN0 {CND}"))
    pb = pf.s("rexbii", [l], bi(X1, EC))
    # (c) the test
    RV = f"( {RS} ` {X3} )"
    c3 = "( p e. NN0 /\\ ( l e. NN0 /\\ d e. NN0 ) )"
    a = pf.s("prvnceval", [], imp("( p e. NN0 /\\ l e. NN0 /\\ d e. NN0 )",
                                  f"{RV} = {IF(CND)}"))
    a = pf.s("3expb", [a], imp(c3, f"{RV} = {IF(CND)}"))
    a = pf.s("eqeq1d", [a], imp(c3, bi(f"{RV} = 1", f"{IF(CND)} = 1")))
    i = pf.s("if10eq1", [], bi(f"{IF(CND)} = 1", CND))
    a = pf.s("bitrdi", [a, i], imp(c3, bi(f"{RV} = 1", CND)))
    ER = f"E. l e. NN0 E. d e. NN0 {RV} = 1"
    pc = pf.s("2rexbidva", [a], imp("p e. NN0", bi(ER, EC)))
    # (d) pairs
    EN = f"E. n e. NN0 ( {RS} ` ( p NCPair n ) ) = 1"
    pd = pf.s("prvncerex", [], bi(EN, ER))
    # (e) the minimized function
    Y = "( p NCPair n )"
    cpn = "( p e. NN0 /\\ n e. NN0 )"
    y = pf.s("ncpaircl", [], imp(cpn, f"{Y} e. NN0"))
    GI = f"if ( ( {RS} ` {Y} ) = 1 , 0 , 1 )"
    e = f"z = {Y}"
    h = pf.s("fveq2", [], imp(e, f"{RZ} = ( {RS} ` {Y} )"))
    h = pf.s("eqeq1d", [h], imp(e, bi(f"{RZ} = 1", f"( {RS} ` {Y} ) = 1")))
    h = pf.s("ifbid", [h], imp(e, eq(f"if ( {RZ} = 1 , 0 , 1 )", GI)))
    g = pf.s("eqid", [], eq(GZ, GZ))
    v0 = pf.s("c0ex", [], "0 e. _V")
    v1 = pf.s("1ex", [], "1 e. _V")
    v = pf.s("ifex", [v0, v1], f"{GI} e. _V")
    f = pf.s("fvmpt", [h, g, v], imp(f"{Y} e. NN0", eq(f"( {GZ} ` {Y} )", GI)))
    f = pf.s("syl", [y, f], imp(cpn, eq(f"( {GZ} ` {Y} )", GI)))
    f = pf.s("eqeq1d", [f], imp(cpn, bi(f"( {GZ} ` {Y} ) = 0", f"{GI} = 0")))
    i = pf.s("prlemif01", [], bi(f"{GI} = 0", f"( {RS} ` {Y} ) = 1"))
    f = pf.s("bitrdi", [f, i], imp(cpn, bi(f"( {GZ} ` {Y} ) = 0",
                                           f"( {RS} ` {Y} ) = 1")))
    pe = pf.s("rexbidva", [f], imp("p e. NN0", bi(EGZ, EN)))
    # chain
    y1 = pf.s("bicomd", [pc], imp("p e. NN0", bi(EC, ER)))
    y1 = pf.s("bitrid", [pb, y1], imp("p e. NN0", bi(X1, ER)))
    pd2 = pf.s("bicomi", [pd], bi(ER, EN))
    y2 = pf.s("bitrdi", [y1, pd2], imp("p e. NN0", bi(X1, EN)))
    y3 = pf.s("bitr4d", [y2, pe], imp("p e. NN0", bi(X1, EGZ)))
    c6 = f"( {th} /\\ p e. NN0 )"
    z1 = pf.s("adantr", [pa], imp(c6, bi("T |-n p", X1)))
    z2 = pf.s("adantl", [y3], imp(c6, bi(X1, EGZ)))
    z3 = pf.s("bitrd", [z1, z2], imp(c6, bi("T |-n p", EGZ)))
    z4 = pf.s("pm5.32da", [z3], imp(th, bi("( p e. NN0 /\\ T |-n p )",
                                           f"( p e. NN0 /\\ {EGZ} )")))
    w1 = pf.s("prvnsf", [], imp("T |-n p", f"p e. {SF0}"))
    w2 = pf.s("sformss", [], f"{SF0} C_ NN0")
    w2 = pf.s("sseli", [w2], imp(f"p e. {SF0}", "p e. NN0"))
    w3 = pf.s("syl", [w1, w2], imp("T |-n p", "p e. NN0"))
    w4 = pf.s("pm4.71ri", [w3], bi("T |-n p", "( p e. NN0 /\\ T |-n p )"))
    z5 = pf.s("bitrid", [w4, z4], imp(th, bi("T |-n p",
                                             f"( p e. NN0 /\\ {EGZ} )")))
    z6 = pf.s("bitr4d", [z5, dm], imp(th, bi("T |-n p", f"p e. dom {PM}")))
    z7 = pf.s("eqabcdv", [z6], imp(th, f"{{ p | T |-n p }} = dom {PM}"))
    e = f"f = {PM}"
    h = pf.s("dmeq", [], imp(e, f"dom f = dom {PM}"))
    h = pf.s("eqeq2d", [h], imp(e, bi("{ p | T |-n p } = dom f",
                                      f"{{ p | T |-n p }} = dom {PM}")))
    r = pf.s("rspcev", [h], imp(f"( {PM} e. PartRec /\\ {{ p | T |-n p }} = "
                                f"dom {PM} )", CE))
    j = pf.s("jca", [ppr, z7], None)
    concl = imp(th, CE)
    pf.s("syl", [j, r], concl)
    T("prvncedm", "If the test of derivations of ~ prvncerp is primitive "
      "recursive, the set of theorems of ` T ` is the domain of a partial "
      "recursive function, namely the search ` prMin ` for a pair of "
      "codes of axioms and of a derivation, by ~ drvnprvn and "
      "~ prmindmtot .", concl, pf, dv=dvT(SETS))


thm_dm()


def thm_ce():
    pf = P()
    a = pf.s("prvncerpr", [], imp(HYP, f"{RS} e. PrimRec"))
    b = pf.s("simpr", [], imp(HYP, TS))
    j = pf.s("jca", [a, b], None)
    l = pf.s("prvncedm", [], imp(f"( {RS} e. PrimRec /\\ {TS} )", CE))
    concl = imp(HYP, CE)
    pf.s("syl", [j, l], concl)
    T("prvncece", "The set of theorems of a decidable theory is computably "
      "enumerable:  if the set ` Drvn ` of derivation codes, the negation "
      "` FNeg ` on formulas and the theory ` T ` are given by primitive "
      "recursive functions, the set of formulas provable in ` T ` is the "
      "domain of a partial recursive function.", concl, pf, dv=dvT(SETS))


thm_ce()
