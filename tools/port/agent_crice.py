"""Kleene's recursion theorem (fixed point theorem, in the form of Rogers)
for the lambda term indices ` ( LamFn `` e ) ` , and Rice's theorem."""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import agent_clampr as C  # noqa: E402
from agent_clampr import Pf, imp, norm, parse, R  # noqa: E402

AUTHOR = "opus"
ALL = []


def _loadall():
    """Statements of every label up to the parameter theorem."""
    text = open(C.SRCFILE, encoding="utf-8").read()
    k = text.find(" univsmnfv $p")
    k = text.find("$}", k)
    text = re.sub(r"\$\(.*?\$\)", " ", text[:k], flags=re.S)
    out = {}
    for m in re.finditer(r"(\S+)\s+\$([pae])\s+\|-(.*?)\$[=.]", text,
                         flags=re.S):
        out[m.group(1)] = " ".join(m.group(3).split())
    return out


C._STMTS = _loadall()


def T(*a, **k):
    th = C.T(*a, **k)
    C.ALL.pop()
    ALL.append(th)
    return th


def done(pf, ctx, q, concl):
    return C.done(pf, ctx, q, concl)


UC = ("{ <. p , m >. | ( ( p e. NN0 /\\ m e. NN0 ) /\\ ( NC2nd ` p ) "
      "( LamFn ` ( NC1st ` p ) ) m ) }")
UD = f"U = {UC}"
UTXT = ("The class ` U ` is the universal function of ~ univbr :  it maps "
        "` p ` to the value of the lambda term ` ( NC1st `` p ) ` at the "
        "input ` ( NC2nd `` p ) ` .")
DD = "( r e. NN0 |-> ( ( NC1st ` r ) NCPair ( NC1st ` r ) ) )"
UDD = f"( U o. {DD} )"
HH = f"( {UDD} prPair NC2nd )"
WW = f"( U o. {HH} )"
TT = "T."


def _dprim(pf, ctx):
    """Steps ` ( ctx -> D e. PrimRec ) ` , ` ( ctx -> D e. PartRec ) ` and
    ` ( ctx -> D : NN0 --> NN0 ) ` for the diagonal ` D ` ."""
    a = pf.prim(ctx, "r", "( ( NC1st ` r ) NCPair ( NC1st ` r ) )")
    b = pf.add("sseli", [pf.lem("primrecsspartrec")],
               imp(f"{DD} e. PrimRec", f"{DD} e. PartRec"))
    c = pf.add("syl", [a, b], imp(ctx, f"{DD} e. PartRec"))
    d = pf.use(ctx, "primrecf", [a], F=DD)
    return a, c, d


def _krecwpartrec():
    pf = Pf(hyps=[("u", UD)])
    _, dp, _ = _dprim(pf, TT)
    up = pf.a1i(TT, pf.add("univpartrec", ["u"], "U e. PartRec"))
    a = pf.use(TT, "partrecco", [up, dp], F="U", G=DD)
    b = pf.use(TT, "partrecpair", [a, pf.a1i(TT, pf.lem("partrec2nd"))],
               F=UDD, G="NC2nd")
    c = pf.use(TT, "partrecco", [up, b], F="U", G=HH)
    concl = f"{WW} e. PartRec"
    q = pf.add("mptru", [c], concl)
    return T("krecwpartrec",
             UTXT + "  Lemma for ~ krecfix :  the function that maps "
             "` ( x NCPair n ) ` to the value of ` U ` at the pair of the "
             "value of ` U ` at ` ( x NCPair x ) ` and ` n ` is partial "
             "recursive.", concl, done(pf, "", q, concl), hyps=[("u", UD)],
             dv=["$d m p r $."])


krecwpartrec = _krecwpartrec()


def _krecwbr():
    pf = Pf(hyps=[("u", UD)])
    C0 = "( X e. NN0 /\\ N e. NN0 )"
    pf.put(C0, "X e. NN0", pf.add("simpl", [], imp(C0, "X e. NN0")))
    pf.put(C0, "N e. NN0", pf.add("simpr", [], imp(C0, "N e. NN0")))
    P = "( X NCPair N )"
    XX = "( X NCPair X )"
    _, dp, df = _dprim(pf, C0)
    # ( U o. D ) and NC2nd are sets
    up = pf.add("univpartrec", ["u"], "U e. PartRec")
    _, dp0, _ = _dprim(pf, TT)
    ud0 = pf.use(TT, "partrecco", [pf.a1i(TT, up), dp0], F="U", G=DD)
    ud1 = pf.add("mptru", [ud0], f"{UDD} e. PartRec")
    ude = pf.add("elexi", [ud1], f"{UDD} e. _V")
    n2e = pf.add("elexi", [pf.lem("partrec2nd")], "NC2nd e. _V")
    PS = f"{P} e. ( dom {UDD} i^i dom NC2nd )"
    V = f"( ( {UDD} ` {P} ) NCPair ( NC2nd ` {P} ) )"
    k1 = pf.lem("klnfbrprpair", F=UDD, G="NC2nd", V="_V", W="_V", A=P, B="z")
    k2 = pf.add("mp2an", [ude, n2e, k1], f"( {P} {HH} z <-> ( {PS} /\\ "
                f"{V} = z ) )")
    k3 = pf.add("anbi2i", [pf.lem("eqcom", A=V, B="z")],
                f"( ( {PS} /\\ {V} = z ) <-> ( {PS} /\\ z = {V} ) )")
    k4 = pf.add("bitri", [k2, k3], f"( {P} {HH} z <-> ( {PS} /\\ z = {V} ) )")
    k5 = pf.a1i(C0, k4)
    sb = pf.add("stkbrco", [k5, pf.a1i(C0, pf.lem(
        "ovex", A=f"( {UDD} ` {P} )", B=f"( NC2nd ` {P} )", F="NCPair")),
        pf.nn0(C0, P), pf.a1i(C0, pf.lem("vex", x="y"))],
        imp(C0, f"( {P} {WW} y <-> ( {PS} /\\ {V} U y ) )"))
    # simplify the domain condition
    e1 = pf.lem("elin", A=P, B=f"dom {UDD}", C="dom NC2nd")
    fd2 = pf.add("ax-mp", [pf.lem("nc2ndf"), pf.lem(
        "fdm", F="NC2nd", A="NN0", B="NN0")], "dom NC2nd = NN0")
    e2 = pf.add("eleq2i", [fd2], f"( {P} e. dom NC2nd <-> {P} e. NN0 )")
    e3 = pf.add("mpbird", [pf.nn0(C0, P), pf.a1i(C0, e2)],
                imp(C0, f"{P} e. dom NC2nd"))
    e4 = pf.add("biantrud", [e3], imp(C0, f"( {P} e. dom {UDD} <-> ( {P} e. "
                                      f"dom {UDD} /\\ {P} e. dom NC2nd ) )"))
    e5 = pf.add("bitr4di", [e4, e1], imp(C0, f"( {P} e. dom {UDD} <-> {PS} )"))
    fu = pf.use(C0, "ffun", [df], F=DD, A="NN0", B="NN0")
    fdd = pf.use(C0, "fdm", [df], F=DD, A="NN0", B="NN0")
    pdd = pf.add("eleqtrrd", [pf.nn0(C0, P), fdd], imp(C0, f"{P} e. dom {DD}"))
    e6 = pf.use(C0, "dmfco", [fu, pdd], G=DD, A=P, F="U")
    # the value of the diagonal
    Xr = f"r = {P}"
    i = pf.add("id", [], imp(Xr, Xr))
    h, b2 = pf.cong(Xr, parse("( ( NC1st ` r ) NCPair ( NC1st ` r ) )"),
                    {"r": (i, P)})
    dv = pf.add("fvmptd3", [pf.add("eqid", [], f"{DD} = {DD}"), h,
                            pf.nn0(C0, P), pf.a1i(C0, pf.lem(
                                "ovex", A=f"( NC1st ` {P} )",
                                B=f"( NC1st ` {P} )", F="NCPair"))],
                imp(C0, f"( {DD} ` {P} ) = {R(b2)}"))
    c1 = pf.use(C0, "nc1stpair", [pf.nn0(C0, "X"), pf.nn0(C0, "N")],
                A="X", B="N")
    c2 = pf.add("oveq12d", [c1, c1], imp(C0, f"{R(b2)} = {XX}"))
    dv2 = pf.add("eqtrd", [dv, c2], imp(C0, f"( {DD} ` {P} ) = {XX}"))
    e7 = pf.add("eleq1d", [dv2], imp(C0, f"( ( {DD} ` {P} ) e. dom U <-> "
                                     f"{XX} e. dom U )"))
    e8 = pf.add("bitrd", [e6, e7], imp(C0, f"( {P} e. dom {UDD} <-> "
                                       f"{XX} e. dom U )"))
    e9 = pf.add("bitr3d", [e5, e8], imp(C0, f"( {PS} <-> {XX} e. dom U )"))
    # the value
    f1 = pf.use(C0, "fvco3", [df, pf.nn0(C0, P)], G=DD, A="NN0", B="NN0",
                C=P, F="U")
    f2 = pf.add("fveq2d", [dv2], imp(C0, f"( U ` ( {DD} ` {P} ) ) = "
                                     f"( U ` {XX} )"))
    f3 = pf.add("eqtrd", [f1, f2], imp(C0, f"( {UDD} ` {P} ) = ( U ` {XX} )"))
    c3 = pf.use(C0, "nc2ndpair", [pf.nn0(C0, "X"), pf.nn0(C0, "N")],
                A="X", B="N")
    V2 = f"( ( U ` {XX} ) NCPair N )"
    f4 = pf.add("oveq12d", [f3, c3], imp(C0, f"{V} = {V2}"))
    f5 = pf.add("breq1d", [f4], imp(C0, f"( {V} U y <-> {V2} U y )"))
    g = pf.add("anbi12d", [e9, f5], imp(C0, f"( ( {PS} /\\ {V} U y ) <-> "
                                        f"( {XX} e. dom U /\\ {V2} U y ) )"))
    concl = imp(C0, f"( {P} {WW} y <-> ( {XX} e. dom U /\\ {V2} U y ) )")
    q = pf.add("bitrd", [sb, g], concl)
    return T("krecwbr",
             UTXT + "  Lemma for ~ krecfix :  the function of "
             "~ krecwpartrec is defined at ` ( X NCPair N ) ` exactly when "
             "` U ` is defined at ` ( X NCPair X ) ` and at the pair of that "
             "value and ` N ` , and then it has the value of ` U ` there.",
             concl, done(pf, C0, q, concl), hyps=[("u", UD)],
             dv=["$d m p r $.", "$d r z N $.", "$d r z X $.", "$d r y z U $.",
                 "$d m p y z $.", "$d r y $."])


krecwbr = _krecwbr()


def ALAM(s, t):
    return (f"A. k e. NN0 A. z ( k ( LamFn ` {s} ) z <-> "
            f"k ( LamFn ` {t} ) z )")


def _kreclamfneq():
    pf = Pf()
    AL = ALAM("S", "T")
    K = f"( S e. NN0 /\\ T e. NN0 /\\ {AL} )"
    for k, v in (("1", "S e. NN0"), ("2", "T e. NN0"), ("3", AL)):
        pf.put(K, v, pf.add("simp" + k, [], imp(K, v)))
    rels = []
    nn = []
    for S in ("S", "T"):
        ss = pf.use(K, "lamfnss", [pf.nn0(K, S)], T=S)
        rl = pf.use(K, "relss", [ss], A=f"( LamFn ` {S} )",
                    B="( NN0 X. NN0 )")
        rels.append(pf.add("mpi", [pf.lem("relxp", A="NN0", B="NN0"), rl],
                           imp(K, f"Rel ( LamFn ` {S} )")))
        Y = f"i ( LamFn ` {S} ) j"
        K1 = pf.ext(K, Y)
        lb = pf.use(K1, "lamfnbr", [pf.nn0(K1, S)], T=S, N="i", M="j")
        BETA = f"( {S} LApp ( LNum ` i ) ) ( t* ` LBeta ) ( LNum ` j )"
        d1 = pf.add("mpbid", [pf.need(K1, Y), lb], imp(
            K1, f"( ( i e. NN0 /\\ j e. NN0 ) /\\ {BETA} )"))
        d2 = pf.add("simplld", [d1], imp(K1, "i e. NN0"))
        nn.append(pf.add("ex", [d2], imp(K, imp(Y, "i e. NN0"))))
    K2 = pf.ext(K, "i e. NN0")
    Bk = "( k ( LamFn ` S ) z <-> k ( LamFn ` T ) z )"
    Bi = "( i ( LamFn ` S ) z <-> i ( LamFn ` T ) z )"
    B = "( i ( LamFn ` S ) j <-> i ( LamFn ` T ) j )"
    Xk = "k = i"
    h1 = pf.lem("breq1", A="k", B="i", R="( LamFn ` S )", C="z")
    h2 = pf.lem("breq1", A="k", B="i", R="( LamFn ` T )", C="z")
    h3 = pf.add("bibi12d", [h1, h2], imp(Xk, f"( {Bk} <-> {Bi} )"))
    h4 = pf.add("albidv", [h3], imp(Xk, f"( A. z {Bk} <-> A. z {Bi} )"))
    a0 = pf.use(K2, "rspcv", [pf.need(K2, "i e. NN0")], hyps=[h4], x="k",
                A="i", B="NN0", ph=f"A. z {Bk}", ps=f"A. z {Bi}")
    a = pf.add("mpd", [pf.need(K2, AL), a0], imp(K2, f"A. z {Bi}"))
    Xz = "z = j"
    g1 = pf.lem("breq2", A="z", B="j", C="i", R="( LamFn ` S )")
    g2 = pf.lem("breq2", A="z", B="j", C="i", R="( LamFn ` T )")
    g3 = pf.add("bibi12d", [g1, g2], imp(Xz, f"( {Bi} <-> {B} )"))
    b = pf.use(K2, "spvv", [a], hyps=[g3], x="z", y="j", ph=Bi, ps=B)
    c = pf.add("ex", [b], imp(K, imp("i e. NN0", B)))
    eq = pf.add("pm5.21ndd", [nn[0], nn[1], c], imp(K, B))
    concl = imp(K, "( LamFn ` S ) = ( LamFn ` T )")
    q = pf.add("eqbrrdv", [rels[0], rels[1], eq], concl)
    return T("kreclamfneq",
             "Lemma for ~ krecfix :  two lambda terms define the same "
             "partial function if they have the same values at every "
             "nonnegative integer.", concl, done(pf, K, q, concl),
             dv=["$d i j k z S $.", "$d i j k z T $.", "$d i j k z $."])


kreclamfneq = _kreclamfneq()


def PB(e, a):
    return (f"A. n e. NN0 A. y ( ( ( s ` ( {e} NCPair {a} ) ) NCPair n ) U y "
            f"<-> ( {e} NCPair ( {a} NCPair n ) ) U y )")


def PHI(s):
    assert s == "s"
    return f"A. e e. NN0 A. a e. NN0 {PB('e', 'a')}"


def _pbsub(pf, var, new, e, a, e2, a2):
    """Steps ` ( var = new -> ( PB(e,a) <-> PB(e2,a2) ) ) ` ."""
    X = f"{var} = {new}"
    i = pf.add("id", [], imp(X, X))
    t1 = parse(f"( ( s ` ( {e} NCPair {a} ) ) NCPair n )")
    t2 = parse(f"( {e} NCPair ( {a} NCPair n ) )")
    h1, n1 = pf.cong(X, t1, {var: (i, new)})
    h2, n2 = pf.cong(X, t2, {var: (i, new)})
    b1 = pf.add("breq1d", [h1], imp(X, f"( {R(t1)} U y <-> {R(n1)} U y )"))
    b2 = pf.add("breq1d", [h2], imp(X, f"( {R(t2)} U y <-> {R(n2)} U y )"))
    B1 = f"( {R(t1)} U y <-> {R(t2)} U y )"
    B2 = f"( {R(n1)} U y <-> {R(n2)} U y )"
    b3 = pf.add("bibi12d", [b1, b2], imp(X, f"( {B1} <-> {B2} )"))
    b4 = pf.add("albidv", [b3], imp(X, f"( A. y {B1} <-> A. y {B2} )"))
    return pf.add("ralbidv", [b4], imp(X, f"( {PB(e, a)} <-> {PB(e2, a2)} )"))


GOAL = "E. e e. NN0 ( LamFn ` e ) = ( LamFn ` ( F ` e ) )"
KDV = ["$d a e k n r s v w x y z $.", "$d a e k n r s v w x y z F $.",
       "$d a e k n r s v w x y z U $.", "$d m p a e k n r s v w x y z $.",
       "$d m p F $."]


def _krecfixlem():
    pf = Pf(hyps=[("u", UD)])
    PH = "( F e. PartRec /\\ F : NN0 --> NN0 )"
    pf.put(PH, "F e. PartRec", pf.add("simpl", [], imp(PH, "F e. PartRec")))
    pf.put(PH, "F : NN0 --> NN0", pf.add("simpr", [],
                                         imp(PH, "F : NN0 --> NN0")))
    EQW = f"{WW} = ( LamFn ` w )"
    Q1 = pf.ext(pf.ext(PH, "w e. NN0"), EQW)
    Q2 = pf.ext(pf.ext(Q1, "s e. PrimRec"), PHI("s"))
    pf.put(Q2, "s : NN0 --> NN0", pf.use(Q2, "primrecf", [pf.need(
        Q2, "s e. PrimRec")], F="s"))
    DX = "( x e. NN0 |-> ( s ` ( w NCPair x ) ) )"
    G = f"( F o. {DX} )"
    dp = pf.prim(Q2, "x", "( s ` ( w NCPair x ) )")
    dpp0 = pf.add("sseli", [pf.lem("primrecsspartrec")],
                  imp(f"{DX} e. PrimRec", f"{DX} e. PartRec"))
    dpp = pf.add("syl", [dp, dpp0], imp(Q2, f"{DX} e. PartRec"))
    df = pf.use(Q2, "primrecf", [dp], F=DX)
    gp = pf.use(Q2, "partrecco", [pf.need(Q2, "F e. PartRec"), dpp], F="F",
                G=DX)
    gf = pf.use(Q2, "fco", [pf.need(Q2, "F : NN0 --> NN0"), df], F="F", G=DX,
                A="NN0", B="NN0", C="NN0")
    l1 = pf.add("eleq2i", [pf.lem("lamdefeq")],
                f"( {G} e. LamDef <-> {G} e. PartRec )")
    gl = pf.add("sylibr", [gp, l1], imp(Q2, f"{G} e. LamDef"))
    EQV = f"{G} = ( LamFn ` v )"
    gv = pf.add("sylib", [gl, pf.lem("ellamdef", F=G, t="v")],
                imp(Q2, f"E. v e. NN0 {EQV}"))
    Q3 = pf.ext(pf.ext(Q2, "v e. NN0"), EQV)
    pf.put(Q3, f"{DX} : NN0 --> NN0", pf.get(Q3, f"{DX} : NN0 --> NN0") or
           pf.add("adantr", [pf.add("adantr", [df], imp(
               f"( {Q2} /\\ v e. NN0 )", f"{DX} : NN0 --> NN0"))],
               imp(Q3, f"{DX} : NN0 --> NN0")))
    E = "( s ` ( w NCPair v ) )"
    FE = f"( F ` {E} )"
    Q4 = pf.ext(Q3, "k e. NN0")
    VN = "( v NCPair k )"
    VV = "( v NCPair v )"
    c1 = pf.use(Q4, "univbr", [pf.nn0(Q4, E), pf.nn0(Q4, "k")], hyps=["u"],
                E=E, N="k", M="z")
    # instantiate the parameter theorem
    f6 = _pbsub(pf, "e", "w", "e", "a", "w", "a")
    g6 = _pbsub(pf, "a", "v", "w", "a", "w", "v")
    rs = pf.use(Q4, "rspc2v", [pf.nn0(Q4, "w"), pf.nn0(Q4, "v")],
                hyps=[f6, g6], x="e", y="a", A="w", B="v", C="NN0", D="NN0",
                ph=PB("e", "a"), ch=PB("w", "a"), ps=PB("w", "v"))
    r1 = pf.add("mpd", [pf.need(Q4, PHI("s")), rs], imp(Q4, PB("w", "v")))
    BW = (f"( ( {E} NCPair k ) U z <-> ( w NCPair ( v NCPair k ) ) U z )")
    BN = ("( ( {E} NCPair n ) U y <-> ( w NCPair ( v NCPair n ) ) U y )"
          .replace("{E}", E))
    BK = "( ( {E} NCPair k ) U y <-> ( w NCPair ( v NCPair k ) ) U y )" \
        .replace("{E}", E)
    Xn = "n = k"
    i1 = pf.add("id", [], imp(Xn, Xn))
    m1, _ = pf.cong(Xn, parse(f"( {E} NCPair n )"), {"n": (i1, "k")})
    m2, _ = pf.cong(Xn, parse("( w NCPair ( v NCPair n ) )"),
                    {"n": (i1, "k")})
    m3 = pf.add("breq1d", [m1], imp(Xn, f"( ( {E} NCPair n ) U y <-> "
                                    f"( {E} NCPair k ) U y )"))
    m4 = pf.add("breq1d", [m2], imp(Xn, "( ( w NCPair ( v NCPair n ) ) U y "
                                    "<-> ( w NCPair ( v NCPair k ) ) U y )"))
    m5 = pf.add("bibi12d", [m3, m4], imp(Xn, f"( {BN} <-> {BK} )"))
    m6 = pf.add("albidv", [m5], imp(Xn, f"( A. y {BN} <-> A. y {BK} )"))
    r2 = pf.use(Q4, "rspcv", [pf.nn0(Q4, "k")], hyps=[m6], x="n", A="k",
                B="NN0", ph=f"A. y {BN}", ps=f"A. y {BK}")
    r3 = pf.add("mpd", [r1, r2], imp(Q4, f"A. y {BK}"))
    Xy = "y = z"
    j1 = pf.add("id", [], imp(Xy, Xy))
    n3 = pf.add("breq2d", [j1], imp(Xy, f"( ( {E} NCPair k ) U y <-> "
                                    f"( {E} NCPair k ) U z )"))
    n4 = pf.add("breq2d", [j1], imp(Xy, "( ( w NCPair ( v NCPair k ) ) U y "
                                    "<-> ( w NCPair ( v NCPair k ) ) U z )"))
    n5 = pf.add("bibi12d", [n3, n4], imp(Xy, f"( {BK} <-> {BW} )"))
    c2 = pf.use(Q4, "spvv", [r3], hyps=[n5], x="y", y="z", ph=BK, ps=BW)
    c3 = pf.use(Q4, "univbr", [pf.nn0(Q4, "w"), pf.nn0(Q4, VN)], hyps=["u"],
                E="w", N=VN, M="z")
    c4 = pf.add("breqd", [pf.need(Q4, EQW)], imp(
        Q4, f"( {VN} {WW} z <-> {VN} ( LamFn ` w ) z )"))
    c5 = pf.use(Q4, "krecwbr", [pf.nn0(Q4, "v"), pf.nn0(Q4, "k")],
                hyps=["u"], X="v", N="k", y="z")
    # the diagonal value is defined
    c6 = pf.use(Q4, "univdm", [pf.nn0(Q4, "v"), pf.nn0(Q4, "v")],
                hyps=["u"], E="v", N="v")
    dm1 = pf.add("dmeqd", [pf.need(Q4, EQV)],
                 imp(Q4, f"dom {G} = dom ( LamFn ` v )"))
    dm2 = pf.use(Q4, "fdm", [pf.need(Q4, f"{G} : NN0 --> NN0")], F=G,
                 A="NN0", B="NN0")
    dm3 = pf.add("eqtr3d", [dm1, dm2], imp(Q4, "dom ( LamFn ` v ) = NN0"))
    dm4 = pf.add("eleqtrrd", [pf.nn0(Q4, "v"), dm3],
                 imp(Q4, "v e. dom ( LamFn ` v )"))
    dm5 = pf.add("mpbird", [dm4, c6], imp(Q4, f"{VV} e. dom U"))
    # the diagonal value is F at the fixed point
    u1 = pf.use(Q4, "univfv", [pf.nn0(Q4, "v"), pf.nn0(Q4, "v")],
                hyps=["u"], E="v", N="v")
    u2 = pf.add("fveq1d", [pf.need(Q4, EQV)],
                imp(Q4, f"( {G} ` v ) = ( ( LamFn ` v ) ` v )"))
    u3 = pf.use(Q4, "fvco3", [pf.need(Q4, f"{DX} : NN0 --> NN0"),
                              pf.nn0(Q4, "v")], G=DX, A="NN0", B="NN0",
                C="v", F="F")
    Xx = "x = v"
    ix = pf.add("id", [], imp(Xx, Xx))
    hx, _ = pf.cong(Xx, parse("( s ` ( w NCPair x ) )"), {"x": (ix, "v")})
    u4 = pf.add("fvmptd3", [pf.add("eqid", [], f"{DX} = {DX}"), hx,
                            pf.nn0(Q4, "v"), pf.a1i(Q4, pf.lem(
                                "fvex", F="s", A="( w NCPair v )"))],
                imp(Q4, f"( {DX} ` v ) = {E}"))
    u5 = pf.add("fveq2d", [u4], imp(Q4, f"( F ` ( {DX} ` v ) ) = {FE}"))
    u6 = pf.add("eqtrd", [u3, u5], imp(Q4, f"( {G} ` v ) = {FE}"))
    u7 = pf.add("eqtr3d", [u2, u6], imp(Q4, f"( ( LamFn ` v ) ` v ) = {FE}"))
    u8 = pf.add("eqtrd", [u1, u7], imp(Q4, f"( U ` {VV} ) = {FE}"))
    UV = f"( ( U ` {VV} ) NCPair k )"
    c8a = pf.add("oveq1d", [u8], imp(Q4, f"{UV} = ( {FE} NCPair k )"))
    c8 = pf.add("breq1d", [c8a], imp(Q4, f"( {UV} U z <-> ( {FE} NCPair k )"
                                     " U z )"))
    c6b = pf.add("biantrurd", [dm5], imp(Q4, f"( {UV} U z <-> ( {VV} e. dom "
                                         f"U /\\ {UV} U z ) )"))
    c9 = pf.use(Q4, "univbr", [pf.nn0(Q4, FE), pf.nn0(Q4, "k")], hyps=["u"],
                E=FE, N="k", M="z")
    LE = f"k ( LamFn ` {E} ) z"
    WN = "( w NCPair ( v NCPair k ) ) U z"
    t1 = pf.add("bitr3d", [c1, c2], imp(Q4, f"( {LE} <-> {WN} )"))
    t2 = pf.add("bitrd", [t1, c3], imp(Q4, f"( {LE} <-> {VN} ( LamFn ` w ) "
                                       "z )"))
    t3 = pf.add("bitr4d", [t2, c4], imp(Q4, f"( {LE} <-> {VN} {WW} z )"))
    t4 = pf.add("bitrd", [t3, c5], imp(Q4, f"( {LE} <-> ( {VV} e. dom U /\\ "
                                       f"{UV} U z ) )"))
    t5 = pf.add("bitr4d", [t4, c6b], imp(Q4, f"( {LE} <-> {UV} U z )"))
    t6 = pf.add("bitrd", [t5, c8], imp(Q4, f"( {LE} <-> ( {FE} NCPair k ) "
                                       "U z )"))
    LF = f"k ( LamFn ` {FE} ) z"
    t7 = pf.add("bitrd", [t6, c9], imp(Q4, f"( {LE} <-> {LF} )"))
    a1 = pf.add("alrimiv", [t7], imp(Q4, f"A. z ( {LE} <-> {LF} )"))
    a2 = pf.add("ralrimiva", [a1], imp(Q3, ALAM(E, FE)))
    GL = f"( LamFn ` {E} ) = ( LamFn ` {FE} )"
    eq = pf.use(Q3, "kreclamfneq", [pf.nn0(Q3, E), pf.nn0(Q3, FE), a2],
                S=E, T=FE)
    Xe = f"e = {E}"
    h1 = pf.lem("fveq2", A="e", B=E, F="LamFn")
    h2 = pf.lem("fveq2", A="e", B=E, F="F")
    h3 = pf.add("fveq2d", [h2], imp(Xe, f"( LamFn ` ( F ` e ) ) = "
                                    f"( LamFn ` {FE} )"))
    h4 = pf.add("eqeq12d", [h1, h3], imp(Xe, "( ( LamFn ` e ) = ( LamFn ` "
                                         f"( F ` e ) ) <-> {GL} )"))
    g = pf.use(Q3, "rspcev", [pf.nn0(Q3, E), eq], hyps=[h4], x="e", A=E,
               B="NN0", ph="( LamFn ` e ) = ( LamFn ` ( F ` e ) )", ps=GL)
    z1 = pf.add("r19.29a", [g, gv], imp(Q2, GOAL))
    sm = pf.add("univsmn", ["u"], f"E. s e. PrimRec {PHI('s')}")
    z2 = pf.add("r19.29a", [z1, pf.a1i(Q1, sm)], imp(Q1, GOAL))
    w1 = pf.add("krecwpartrec", ["u"], f"{WW} e. PartRec")
    w2 = pf.add("eleq2i", [pf.lem("lamdefeq")],
                f"( {WW} e. LamDef <-> {WW} e. PartRec )")
    w3 = pf.add("mpbir", [w1, w2], f"{WW} e. LamDef")
    w4 = pf.add("mpbi", [w3, pf.lem("ellamdef", F=WW, t="w")],
                f"E. w e. NN0 {EQW}")
    concl = imp(PH, GOAL)
    q = pf.add("r19.29a", [z2, pf.a1i(PH, w4)], concl)
    return T("krecfixlem",
             UTXT + "  Lemma for ~ krecfix :  with an index ` w ` of the "
             "function of ~ krecwpartrec and the parameter function ` s ` of "
             "~ univsmn , the index ` ( s `` ( w NCPair x ) ) ` runs the "
             "value of ` x ` at ` x ` on its input.  For an index ` v ` of "
             "the composition of ` F ` with this map, the index "
             "` ( s `` ( w NCPair v ) ) ` is a fixed point.",
             concl, done(pf, PH, q, concl), hyps=[("u", UD)], dv=KDV)


krecfixlem = _krecfixlem()


def _krecfix():
    pf = Pf()
    eid = pf.add("eqid", [], f"{UC} = {UC}")
    concl = imp("( F e. PartRec /\\ F : NN0 --> NN0 )", GOAL)
    q = pf.add("krecfixlem", [eid], concl)
    return T("krecfix",
             "Kleene's recursion theorem (fixed point theorem) in the form "
             "of Rogers:  for every total partial recursive function ` F ` "
             "there is a lambda term ` e ` such that ` e ` and ` ( F `` e ) ` "
             "compute the same partial function.  The proof diagonalizes "
             "with the universal function and the parameter theorem "
             "~ univsmn , see ~ krecfixlem .  This is Mathlib's "
             "Nat.Partrec.Code.fixed__point (Roger's fixed point theorem) for "
             "lambda terms as indices.", concl, done(pf, "", q, concl),
             dv=["$d e m p $.", "$d e F $.", "$d m p F $."])


krecfix = _krecfix()


AG = "A. e e. NN0 ( ( G ` e ) = 0 <-> ( LamFn ` e ) e. C )"
PH3 = f"( G e. PartRec /\\ G : NN0 --> NN0 /\\ {AG} )"
RDV = ["$d e k m p t $.", "$d e k m p t A $.", "$d e k m p t B $.",
       "$d e k m p t C $.", "$d e k m p t G $."]


def X(a):
    return f"( LamFn ` {a} ) e. C"


def _ricelem():
    pf = Pf()
    PA = f"( {PH3} /\\ ( A e. NN0 /\\ B e. NN0 ) )"
    PS = f"( {X('A')} /\\ -. {X('B')} )"
    K = f"( {PA} /\\ {PS} )"
    pf.parent[K] = PA
    pf.put(PA, PH3, pf.add("simpl", [], imp(PA, PH3)))
    for k, v in (("1", "G e. PartRec"), ("2", "G : NN0 --> NN0"), ("3", AG)):
        pf.put(PA, v, pf.add("simpl" + k, [], imp(PA, v)))
    pf.put(PA, "A e. NN0", pf.add("simprl", [], imp(PA, "A e. NN0")))
    pf.put(PA, "B e. NN0", pf.add("simprr", [], imp(PA, "B e. NN0")))
    pf.put(K, X("A"), pf.add("simprl", [], imp(K, X("A"))))
    pf.put(K, f"-. {X('B')}", pf.add("simprr", [], imp(K, f"-. {X('B')}")))
    M = "( k e. NN0 |-> if ( k = 0 , B , A ) )"
    FM = f"( {M} o. G )"
    mp = pf.prim(K, "k", "if ( k = 0 , B , A )")
    mpp0 = pf.add("sseli", [pf.lem("primrecsspartrec")],
                  imp(f"{M} e. PrimRec", f"{M} e. PartRec"))
    mpp = pf.add("syl", [mp, mpp0], imp(K, f"{M} e. PartRec"))
    mf = pf.use(K, "primrecf", [mp], F=M)
    fp = pf.use(K, "partrecco", [mpp, pf.need(K, "G e. PartRec")], F=M, G="G")
    ff = pf.use(K, "fco", [mf, pf.need(K, "G : NN0 --> NN0")], F=M, G="G",
                A="NN0", B="NN0", C="NN0")
    pf.put(K, "G : NN0 --> NN0", pf.need(K, "G : NN0 --> NN0"))
    FIX = lambda e: f"( LamFn ` {e} ) = ( LamFn ` ( {FM} ` {e} ) )"
    kf = pf.use(K, "krecfix", [fp, ff], F=FM)
    Xe = "e = t"
    h1 = pf.lem("fveq2", A="e", B="t", F="LamFn")
    h2 = pf.lem("fveq2", A="e", B="t", F=FM)
    h3 = pf.add("fveq2d", [h2], imp(Xe, f"( LamFn ` ( {FM} ` e ) ) = "
                                    f"( LamFn ` ( {FM} ` t ) )"))
    h4 = pf.add("eqeq12d", [h1, h3], imp(Xe, f"( {FIX('e')} <-> "
                                         f"{FIX('t')} )"))
    cb = pf.add("cbvrexvw", [h4], f"( E. e e. NN0 {FIX('e')} <-> "
                f"E. t e. NN0 {FIX('t')} )")
    ex1 = pf.add("sylib", [kf, cb], imp(K, f"E. t e. NN0 {FIX('t')}"))
    # a fixed point gives a contradiction
    Kt = pf.ext(K, "t e. NN0")
    K1 = pf.ext(Kt, FIX("t"))
    Q = "( G ` t ) = 0"
    LT = X("t")
    hq1 = pf.lem("fveq2", A="e", B="t", F="G")
    hq2 = pf.add("eqeq1d", [hq1], imp(Xe, f"( ( G ` e ) = 0 <-> {Q} )"))
    hq3 = pf.add("fveq2d", [pf.add("id", [], imp(Xe, Xe))],
                 imp(Xe, "( LamFn ` e ) = ( LamFn ` t )"))
    hq4 = pf.add("eleq1d", [hq3], imp(Xe, f"( {X('e')} <-> {LT} )"))
    hq5 = pf.add("bibi12d", [hq2, hq4], imp(
        Xe, f"( ( ( G ` e ) = 0 <-> {X('e')} ) <-> ( {Q} <-> {LT} ) )"))
    ag = pf.use(K1, "rspcv", [pf.nn0(K1, "t")], hyps=[hq5], x="e", A="t",
                B="NN0", ph=f"( ( G ` e ) = 0 <-> {X('e')} )",
                ps=f"( {Q} <-> {LT} )")
    q1 = pf.add("mpd", [pf.need(K1, AG), ag], imp(K1, f"( {Q} <-> {LT} )"))
    IF = "if ( ( G ` t ) = 0 , B , A )"
    GT = "( G ` t )"
    v1 = pf.use(K1, "fvco3", [pf.need(K1, "G : NN0 --> NN0"),
                              pf.nn0(K1, "t")], G="G", A="NN0", B="NN0",
                C="t", F=M)
    Xk = f"k = {GT}"
    ik = pf.add("id", [], imp(Xk, Xk))
    hk, _ = pf.cong(Xk, parse("if ( k = 0 , B , A )"), {"k": (ik, GT)})
    v2 = pf.add("fvmptd3", [pf.add("eqid", [], f"{M} = {M}"), hk,
                            pf.nn0(K1, GT), pf.nn0(K1, IF)],
                imp(K1, f"( {M} ` {GT} ) = {IF}"))
    v3 = pf.add("eqtrd", [v1, v2], imp(K1, f"( {FM} ` t ) = {IF}"))
    v4 = pf.add("fveq2d", [v3], imp(K1, f"( LamFn ` ( {FM} ` t ) ) = "
                                    f"( LamFn ` {IF} )"))
    v5 = pf.add("eqtrd", [pf.need(K1, FIX("t")), v4],
                imp(K1, f"( LamFn ` t ) = ( LamFn ` {IF} )"))
    LI = X(IF)
    q2 = pf.add("eleq1d", [v5], imp(K1, f"( {LT} <-> {LI} )"))
    # the two cases of the conditional
    i1 = pf.lem("iftrue", ph=Q, A="B", B="A")
    i2 = pf.add("fveq2d", [i1], imp(Q, f"( LamFn ` {IF} ) = ( LamFn ` B )"))
    i3 = pf.add("eleq1d", [i2], imp(Q, f"( {LI} <-> {X('B')} )"))
    K1q = pf.ext(K1, Q)
    i4 = pf.add("syl", [pf.need(K1q, Q), i3], imp(K1q, f"( {LI} <-> "
                                                  f"{X('B')} )"))
    i5 = pf.add("mtbird", [pf.need(K1q, f"-. {X('B')}"), i4],
                imp(K1q, f"-. {LI}"))
    i6 = pf.add("ex", [i5], imp(K1, imp(Q, f"-. {LI}")))
    i7 = pf.add("con2d", [i6], imp(K1, imp(LI, f"-. {Q}")))
    j1 = pf.lem("iffalse", ph=Q, A="B", B="A")
    j2 = pf.add("fveq2d", [j1], imp(f"-. {Q}", f"( LamFn ` {IF} ) = "
                                    "( LamFn ` A )"))
    j3 = pf.add("eleq1d", [j2], imp(f"-. {Q}", f"( {LI} <-> {X('A')} )"))
    K1n = pf.ext(K1, f"-. {Q}")
    j4 = pf.add("syl", [pf.need(K1n, f"-. {Q}"), j3],
                imp(K1n, f"( {LI} <-> {X('A')} )"))
    j5 = pf.add("mpbird", [pf.need(K1n, X("A")), j4], imp(K1n, LI))
    j6 = pf.add("ex", [j5], imp(K1, imp(f"-. {Q}", LI)))
    q3 = pf.add("impbid", [i7, j6], imp(K1, f"( {LI} <-> -. {Q} )"))
    q4 = pf.add("bitrd", [q1, q2], imp(K1, f"( {Q} <-> {LI} )"))
    q5 = pf.add("bitrd", [q4, q3], imp(K1, f"( {Q} <-> -. {Q} )"))
    k6 = pf.add("ex", [q5], imp(Kt, imp(FIX("t"), f"( {Q} <-> -. {Q} )")))
    k7 = pf.add("mtoi", [pf.lem("pm5.19", ph=Q), k6], imp(Kt, f"-. {FIX('t')}"))
    k8 = pf.add("ralrimiva", [k7], imp(K, f"A. t e. NN0 -. {FIX('t')}"))
    k9 = pf.add("sylib", [k8, pf.lem("ralnex", x="t", A="NN0", ph=FIX("t"))],
                imp(K, f"-. E. t e. NN0 {FIX('t')}"))
    n1 = pf.add("pm2.65da", [ex1, k9], imp(PA, f"-. {PS}"))
    concl = imp(PA, imp(X("A"), X("B")))
    q = pf.add("sylibr", [n1, pf.lem("iman", ph=X("A"), ps=X("B"))], concl)
    return T("ricelem",
             "Lemma for ~ rice :  if a total partial recursive function "
             "` G ` decides for every lambda term ` e ` whether "
             "` ( LamFn `` e ) ` belongs to ` C ` , and the function of the "
             "term ` A ` belongs to ` C ` , then so does the function of "
             "every term ` B ` .  Otherwise the function that maps ` e ` to "
             "` B ` when ` ( G `` e ) = 0 ` and to ` A ` otherwise has no "
             "fixed point, against ~ krecfix .  This is Mathlib's "
             "ComputablePred.rice for lambda terms as indices.", concl,
             done(pf, PA, q, concl), dv=RDV)


ricelem = _ricelem()


DISJ = (f"( A. a e. NN0 -. {X('a')} \\/ A. b e. NN0 {X('b')} )")


def _riceidx():
    pf = Pf()
    pf.put(PH3, PH3, pf.add("id", [], imp(PH3, PH3)))
    P2 = pf.ext(pf.ext(PH3, "a e. NN0"), X("a"))
    P3 = pf.ext(P2, "b e. NN0")
    ab = pf.add("jca", [pf.need(P3, "a e. NN0"), pf.need(P3, "b e. NN0")],
                imp(P3, "( a e. NN0 /\\ b e. NN0 )"))
    rl = pf.use(P3, "ricelem", [pf.need(P3, PH3), ab], A="a", B="b")
    r1 = pf.add("mpd", [pf.need(P3, X("a")), rl], imp(P3, X("b")))
    r2 = pf.add("ralrimiva", [r1], imp(P2, f"A. b e. NN0 {X('b')}"))
    r3 = pf.add("ex", [r2], imp(f"( {PH3} /\\ a e. NN0 )",
                                imp(X("a"), f"A. b e. NN0 {X('b')}")))
    r4 = pf.add("rexlimdva", [r3], imp(PH3, imp(f"E. a e. NN0 {X('a')}",
                                                f"A. b e. NN0 {X('b')}")))
    d = pf.lem("dfrex2", x="a", A="NN0", ph=X("a"))
    r5 = pf.add("biimtrrid", [d, r4], imp(PH3, imp(
        f"-. A. a e. NN0 -. {X('a')}", f"A. b e. NN0 {X('b')}")))
    concl = imp(PH3, DISJ)
    q = pf.add("orrd", [r5], concl)
    return T("riceidx",
             "Rice's theorem for index sets:  if a total partial recursive "
             "function ` G ` decides for every lambda term ` e ` whether "
             "` ( LamFn `` e ) ` belongs to ` C ` , then either no lambda "
             "term or every lambda term defines a function in ` C ` .  By "
             "~ ricelem .", concl, done(pf, PH3, q, concl),
             dv=["$d a b e k m p t $.", "$d a b e k m p t C $.",
                 "$d a b e k m p t G $."])


riceidx = _riceidx()


def _ricesub(pf, Z, neg):
    """Steps ` ( Z -> A. f e. PartRec [-.] f e. C ) ` from
    ` Z = A. b e. NN0 [-.] ( LamFn `` b ) e. C ` ."""
    v = "a" if neg else "b"
    n = "-. " if neg else ""
    Z1 = pf.ext(Z, "f e. PartRec")
    l1 = pf.add("eleq2i", [pf.lem("lamdefeq")],
                "( f e. LamDef <-> f e. PartRec )")
    l2 = pf.add("sylibr", [pf.need(Z1, "f e. PartRec"), l1],
                imp(Z1, "f e. LamDef"))
    EQ = "f = ( LamFn ` t )"
    l3 = pf.add("sylib", [l2, pf.lem("ellamdef", F="f", t="t")],
                imp(Z1, f"E. t e. NN0 {EQ}"))
    Z2 = pf.ext(pf.ext(Z1, "t e. NN0"), EQ)
    Xv = f"{v} = t"
    h1 = pf.lem("fveq2", A=v, B="t", F="LamFn")
    h2 = pf.add("eleq1d", [h1], imp(Xv, f"( {X(v)} <-> {X('t')} )"))
    if neg:
        h2 = pf.add("notbid", [h2], imp(Xv, f"( -. {X(v)} <-> -. {X('t')} )"))
    rs = pf.use(Z2, "rspcv", [pf.nn0(Z2, "t")], hyps=[h2], x=v, A="t",
                B="NN0", ph=f"{n}{X(v)}", ps=f"{n}{X('t')}")
    a1 = pf.add("mpd", [pf.need(Z2, Z), rs], imp(Z2, f"{n}{X('t')}"))
    e1 = pf.add("eleq1d", [pf.need(Z2, EQ)], imp(Z2, f"( f e. C <-> "
                                                f"{X('t')} )"))
    if neg:
        e1 = pf.add("notbid", [e1], imp(Z2, f"( -. f e. C <-> -. {X('t')} )"))
    a2 = pf.add("mpbird", [a1, e1], imp(Z2, f"{n}f e. C"))
    a3 = pf.add("r19.29a", [a2, l3], imp(Z1, f"{n}f e. C"))
    return pf.add("ralrimiva", [a3], imp(Z, f"A. f e. PartRec {n}f e. C"))


def _rice():
    pf = Pf()
    Z1 = f"A. a e. NN0 -. {X('a')}"
    Z2 = f"A. b e. NN0 {X('b')}"
    pf.put(Z1, Z1, pf.add("id", [], imp(Z1, Z1)))
    pf.put(Z2, Z2, pf.add("id", [], imp(Z2, Z2)))
    s1 = _ricesub(pf, Z1, True)
    s2 = _ricesub(pf, Z2, False)
    d1 = pf.add("sylibr", [s1, pf.lem("disj", A="PartRec", B="C", x="f")],
                imp(Z1, "( PartRec i^i C ) = (/)"))
    d2 = pf.add("sylibr", [s2, pf.lem("dfss3", A="PartRec", B="C", x="f")],
                imp(Z2, "PartRec C_ C"))
    OR = "( ( PartRec i^i C ) = (/) \\/ PartRec C_ C )"
    o = pf.add("orim12i", [d1, d2], imp(DISJ, OR))
    concl = imp(PH3, OR)
    q = pf.add("syl", [pf.add("riceidx", [], imp(PH3, DISJ)), o], concl)
    return T("rice",
             "Rice's theorem:  if a total partial recursive function ` G ` "
             "decides for every lambda term ` e ` whether the partial "
             "function ` ( LamFn `` e ) ` belongs to the class ` C ` , then "
             "` C ` contains no partial recursive function or all of them.  "
             "By ~ riceidx , ~ lamdefeq and ~ ellamdef .  Compare Mathlib's "
             "ComputablePred.rice for its codes.", concl,
             done(pf, PH3, q, concl),
             dv=["$d a b e f k m p t $.", "$d a b e f k m p t C $.",
                 "$d a b e f k m p t G $."])


rice = _rice()


def AGX(x):
    return f"A. e e. NN0 ( ( g ` e ) = 0 <-> {x} )"


def NEX(x):
    return f"-. E. g e. PartRec ( g : NN0 --> NN0 /\\ {AGX(x)} )"


def _ricenex():
    pf = Pf()
    K = ("( ( A e. PartRec /\\ A e. C ) /\\ ( B e. PartRec /\\ -. B e. C ) )")
    for lab, f in (("simpll", "A e. PartRec"), ("simplr", "A e. C"),
                   ("simprl", "B e. PartRec"), ("simprr", "-. B e. C")):
        pf.put(K, f, pf.add(lab, [], imp(K, f)))
    a1 = pf.add("jca", [pf.need(K, "A e. PartRec"), pf.need(K, "A e. C")],
                imp(K, "( A e. PartRec /\\ A e. C )"))
    a2 = pf.add("sylibr", [a1, pf.lem("elin", A="A", B="PartRec", C="C")],
                imp(K, "A e. ( PartRec i^i C )"))
    a3 = pf.add("ne0i", [], imp("A e. ( PartRec i^i C )",
                                "( PartRec i^i C ) =/= (/)"))
    a4 = pf.add("syl", [a2, a3], imp(K, "( PartRec i^i C ) =/= (/)"))
    a5 = pf.add("neneqd", [a4], imp(K, "-. ( PartRec i^i C ) = (/)"))
    b1 = pf.lem("ssel", A="PartRec", B="C", C="B")
    b2 = pf.add("com12", [b1], imp("B e. PartRec", imp("PartRec C_ C",
                                                       "B e. C")))
    b3 = pf.add("syl", [pf.need(K, "B e. PartRec"), b2],
                imp(K, imp("PartRec C_ C", "B e. C")))
    b4 = pf.add("mtod", [pf.need(K, "-. B e. C"), b3],
                imp(K, "-. PartRec C_ C"))
    OR = "( ( PartRec i^i C ) = (/) \\/ PartRec C_ C )"
    c1 = pf.add("jca", [a5, b4], imp(K, "( -. ( PartRec i^i C ) = (/) /\\ "
                                     "-. PartRec C_ C )"))
    c2 = pf.add("sylibr", [c1, pf.lem("ioran", ph="( PartRec i^i C ) = (/)",
                                      ps="PartRec C_ C")], imp(K, f"-. {OR}"))
    AGg = AGX("( LamFn ` e ) e. C")
    P3 = f"( g e. PartRec /\\ g : NN0 --> NN0 /\\ {AGg} )"
    r = pf.lem("rice", G="g")
    c3 = pf.add("mtod", [c2, pf.a1i(K, r)], imp(K, f"-. {P3}"))
    REST = f"( g : NN0 --> NN0 /\\ {AGg} )"
    c4 = pf.add("notbii", [pf.lem("3anass", ph="g e. PartRec",
                                  ps="g : NN0 --> NN0", ch=AGg)],
                f"( -. {P3} <-> -. ( g e. PartRec /\\ {REST} ) )")
    c5 = pf.add("sylib", [c3, c4], imp(K, f"-. ( g e. PartRec /\\ {REST} )"))
    c6 = pf.add("sylibr", [c5, pf.lem("imnan", ph="g e. PartRec", ps=REST)],
                imp(K, imp("g e. PartRec", f"-. {REST}")))
    c7 = pf.add("ralrimiv", [c6], imp(K, f"A. g e. PartRec -. {REST}"))
    concl = imp(K, NEX("( LamFn ` e ) e. C"))
    q = pf.add("sylib", [c7, pf.lem("ralnex", x="g", A="PartRec", ph=REST)],
               concl)
    return T("ricenex",
             "Rice's theorem, applied:  if the class ` C ` contains a partial "
             "recursive function ` A ` and misses a partial recursive "
             "function ` B ` , then no total partial recursive function "
             "decides for every lambda term ` e ` whether ` ( LamFn `` e ) ` "
             "belongs to ` C ` .  By ~ rice .", concl, done(pf, K, q, concl),
             dv=["$d e g A $.", "$d e g B $.", "$d e g C $.",
                 "$d a b e f g k m p t $.", "$d a b f g k m p t C $."])


ricenex = _ricenex()


def _rcor(label, CL, x, P, wa, wb, facts, text, ctx="", dv=()):
    """` -. E. g ... ( ( g `` e ) = 0 <-> P(e) ) ` from ~ ricenex with the
    class ` CL = { x | P(x) } ` or a singleton, the witness ` wa ` in it and
    ` wb ` not in it.  ` facts(pf, ctx) ` returns steps for
    ` ( ctx -> wa e. CL ) ` and ` ( ctx -> -. wb e. CL ) ` and the rewriting
    step ` ( ( LamFn `` e ) e. CL <-> P(e) ) ` ."""
    pf = Pf()
    TC = ctx or "T."
    ina, ninb, rw = facts(pf, TC)
    pa = pf.a1i(TC, pf.lem("partrec0" if wa != "(/)" else "partrecempty"))
    pb = pf.a1i(TC, pf.lem("partrec0" if wb != "(/)" else "partrecempty"))
    pa = pf.put(TC, f"{wa} e. PartRec", pa)
    pb = pf.put(TC, f"{wb} e. PartRec", pb)
    K = (f"( ( {wa} e. PartRec /\\ {wa} e. {CL} ) /\\ ( {wb} e. PartRec /\\ "
         f"-. {wb} e. {CL} ) )")
    k1 = pf.add("jca", [pa, ina], imp(TC, f"( {wa} e. PartRec /\\ {wa} e. "
                                     f"{CL} )"))
    k2 = pf.add("jca", [pb, ninb], imp(TC, f"( {wb} e. PartRec /\\ -. {wb} "
                                      f"e. {CL} )"))
    k3 = pf.add("jca", [k1, k2], imp(TC, K))
    LE = f"( LamFn ` e ) e. {CL}"
    PE = P("( LamFn ` e )")
    n1 = pf.use(TC, "ricenex", [k3], A=wa, B=wb, C=CL)
    e1 = pf.add("bibi2i", [rw], f"( ( ( g ` e ) = 0 <-> {LE} ) <-> "
                f"( ( g ` e ) = 0 <-> {PE} ) )")
    e2 = pf.add("ralbii", [e1], f"( {AGX(LE)} <-> {AGX(PE)} )")
    e3 = pf.add("anbi2i", [e2], f"( ( g : NN0 --> NN0 /\\ {AGX(LE)} ) <-> "
                f"( g : NN0 --> NN0 /\\ {AGX(PE)} ) )")
    e4 = pf.add("rexbii", [e3], f"( E. g e. PartRec ( g : NN0 --> NN0 /\\ "
                f"{AGX(LE)} ) <-> E. g e. PartRec ( g : NN0 --> NN0 /\\ "
                f"{AGX(PE)} ) )")
    e5 = pf.add("notbii", [e4], f"( {NEX(LE)} <-> {NEX(PE)} )")
    g = pf.add("sylib", [n1, e5], imp(TC, NEX(PE)))
    if ctx:
        concl = imp(ctx, NEX(PE))
        q = g
    else:
        concl = NEX(PE)
        q = pf.add("mptru", [g], concl)
    return T(label, text, concl, done(pf, ctx, q, concl),
             dv=["$d e f g $.", "$d a b e f g k m p t $."] + list(dv))


def _z0(pf):
    """Closed steps:  ` dom ( NN0 X. { 0 } ) = NN0 ` and
    ` NN0 =/= (/) ` ."""
    s0 = pf.add("snnz", [pf.lem("c0ex")], "{ 0 } =/= (/)")
    d = pf.add("ax-mp", [s0, pf.lem("dmxp", A="NN0", B="{ 0 }")],
               "dom ( NN0 X. { 0 } ) = NN0")
    n = pf.add("ax-mp", [pf.lem("0nn0"), pf.lem("ne0i", A="NN0", B="0")],
               "NN0 =/= (/)")
    return s0, d, n


Z0 = "( NN0 X. { 0 } )"


def _halt_facts(pf, ctx):
    CL = "{ f | N e. dom f }"
    _, d, _ = _z0(pf)
    ex0 = pf.add("elexi", [pf.lem("partrec0")], f"{Z0} e. _V")
    Xf = f"f = {Z0}"
    h = pf.add("eleq2d", [pf.add("dmeq", [], imp(Xf, f"dom f = dom {Z0}"))],
               imp(Xf, f"( N e. dom f <-> N e. dom {Z0} )"))
    el = pf.add("elab", [ex0, h], f"( {Z0} e. {CL} <-> N e. dom {Z0} )")
    m1 = pf.add("eleq2i", [d], f"( N e. dom {Z0} <-> N e. NN0 )")
    m2 = pf.add("bitri", [el, m1], f"( {Z0} e. {CL} <-> N e. NN0 )")
    ina = pf.add("biimpri", [m2], imp(ctx, f"{Z0} e. {CL}"))
    X0 = "f = (/)"
    h0 = pf.add("eleq2d", [pf.add("dmeq", [], imp(X0, "dom f = dom (/)"))],
                imp(X0, "( N e. dom f <-> N e. dom (/) )"))
    el0 = pf.add("elab", [pf.lem("0ex"), h0],
                 f"( (/) e. {CL} <-> N e. dom (/) )")
    m3 = pf.add("eleq2i", [pf.lem("dm0")], "( N e. dom (/) <-> N e. (/) )")
    m4 = pf.add("bitri", [el0, m3], f"( (/) e. {CL} <-> N e. (/) )")
    nb = pf.add("mtbir", [pf.lem("noel", A="N"), m4], f"-. (/) e. {CL}")
    LF = "( LamFn ` e )"
    Xl = f"f = {LF}"
    hl = pf.add("eleq2d", [pf.add("dmeq", [], imp(Xl, f"dom f = dom {LF}"))],
                imp(Xl, f"( N e. dom f <-> N e. dom {LF} )"))
    rw = pf.add("elab", [pf.lem("fvex", F="LamFn", A="e"), hl],
                f"( {LF} e. {CL} <-> N e. dom {LF} )")
    return ina, pf.a1i(ctx, nb), rw


ricehalt = _rcor(
    "ricehalt", "{ f | N e. dom f }", "f", lambda a: f"N e. dom {a}", Z0,
    "(/)", _halt_facts,
    "The halting problem for a fixed input ` N ` is undecidable:  no total "
    "partial recursive function decides for every lambda term ` e ` "
    "whether ` ( LamFn `` e ) ` is defined at ` N ` .  By ~ ricenex with "
    "the constant function ` ( NN0 X. { 0 } ) ` and the empty function.  "
    "This is Mathlib's ComputablePred.halting__problem for lambda terms as "
    "indices.", ctx="N e. NN0", dv=["$d e f g N $."])


def _emp_facts(pf, ctx):
    CL = "{ (/) }"
    ina = pf.a1i(ctx, pf.add("snid", [pf.lem("0ex")], f"(/) e. {CL}"))
    s0, _, n = _z0(pf)
    x1 = pf.add("pm3.2i", [n, s0], "( NN0 =/= (/) /\\ { 0 } =/= (/) )")
    x2 = pf.add("mpbi", [x1, pf.lem("xpnz", A="NN0", B="{ 0 }")],
                f"{Z0} =/= (/)")
    x3 = pf.add("neii", [x2], f"-. {Z0} = (/)")
    ex0 = pf.add("elexi", [pf.lem("partrec0")], f"{Z0} e. _V")
    el = pf.add("elsn", [ex0], f"( {Z0} e. {CL} <-> {Z0} = (/) )")
    nb = pf.add("mtbir", [x3, el], f"-. {Z0} e. {CL}")
    rw = pf.add("elsn", [pf.lem("fvex", F="LamFn", A="e")],
                f"( ( LamFn ` e ) e. {CL} <-> ( LamFn ` e ) = (/) )")
    return ina, pf.a1i(ctx, nb), rw


riceemp = _rcor(
    "riceemp", "{ (/) }", "f", lambda a: f"{a} = (/)", "(/)", Z0,
    _emp_facts,
    "It is undecidable whether a lambda term defines the empty function:  "
    "no total partial recursive function decides for every lambda term "
    "` e ` whether ` ( LamFn `` e ) = (/) ` .  By ~ ricenex .")


def _tot_facts(pf, ctx):
    CL = "{ f | dom f = NN0 }"
    _, d, n = _z0(pf)
    ex0 = pf.add("elexi", [pf.lem("partrec0")], f"{Z0} e. _V")
    Xf = f"f = {Z0}"
    h = pf.add("eqeq1d", [pf.add("dmeq", [], imp(Xf, f"dom f = dom {Z0}"))],
               imp(Xf, f"( dom f = NN0 <-> dom {Z0} = NN0 )"))
    el = pf.add("elab", [ex0, h], f"( {Z0} e. {CL} <-> dom {Z0} = NN0 )")
    ina = pf.a1i(ctx, pf.add("mpbir", [d, el], f"{Z0} e. {CL}"))
    X0 = "f = (/)"
    h0 = pf.add("eqeq1d", [pf.add("dmeq", [], imp(X0, "dom f = dom (/)"))],
                imp(X0, "( dom f = NN0 <-> dom (/) = NN0 )"))
    el0 = pf.add("elab", [pf.lem("0ex"), h0],
                 f"( (/) e. {CL} <-> dom (/) = NN0 )")
    m3 = pf.add("eqeq1i", [pf.lem("dm0")], "( dom (/) = NN0 <-> (/) = NN0 )")
    m4 = pf.add("bitri", [el0, m3], f"( (/) e. {CL} <-> (/) = NN0 )")
    n2 = pf.add("neii", [pf.add("necomi", [n], "(/) =/= NN0")],
                "-. (/) = NN0")
    nb = pf.add("mtbir", [n2, m4], f"-. (/) e. {CL}")
    LF = "( LamFn ` e )"
    Xl = f"f = {LF}"
    hl = pf.add("eqeq1d", [pf.add("dmeq", [], imp(Xl, f"dom f = dom {LF}"))],
                imp(Xl, f"( dom f = NN0 <-> dom {LF} = NN0 )"))
    rw = pf.add("elab", [pf.lem("fvex", F="LamFn", A="e"), hl],
                f"( {LF} e. {CL} <-> dom {LF} = NN0 )")
    return ina, pf.a1i(ctx, nb), rw


ricetot = _rcor(
    "ricetot", "{ f | dom f = NN0 }", "f", lambda a: f"dom {a} = NN0", Z0,
    "(/)", _tot_facts,
    "It is undecidable whether a lambda term defines a total function:  "
    "no total partial recursive function decides for every lambda term "
    "` e ` whether ` ( LamFn `` e ) ` is defined everywhere.  By "
    "~ ricenex .")
