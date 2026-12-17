"""Computational universality:  the universal partial recursive function
that runs the lambda term ` ( NC1st `` p ) ` on the input ` ( NC2nd `` p ) ` ,
the enumeration theorem, the universal Turing machine and the
undecidability of the domain of the universal function."""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import agent_clampr as C  # noqa: E402
from agent_clampr import Pf, imp, norm, parse, R, ISN, DEC, TRI  # noqa

AUTHOR = "opus"
ALL = []


def _loadall():
    """Statements of every label up to the end of the computability part."""
    text = open(C.SRCFILE, encoding="utf-8").read()
    k = text.find(" churchturing $p")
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
UTXT = ("The class ` U ` is the universal function:  it maps "
        "` p ` to the value of the lambda term ` ( NC1st `` p ) ` at the "
        "input ` ( NC2nd `` p ) ` .")


def _univbr():
    pf = Pf(hyps=[("u", UD)])
    P = "( E NCPair N )"
    X = "( p = ( E NCPair N ) /\\ m = M )"
    a1 = pf.add("simpl", [], imp(X, f"p = {P}"))
    a2 = pf.add("fveq2d", [a1], imp(X, f"( NC2nd ` p ) = ( NC2nd ` {P} )"))
    a3 = pf.add("fveq2d", [a1], imp(X, f"( NC1st ` p ) = ( NC1st ` {P} )"))
    a4 = pf.add("fveq2d", [a3], imp(X, f"( LamFn ` ( NC1st ` p ) ) = "
                                    f"( LamFn ` ( NC1st ` {P} ) )"))
    a5 = pf.add("simpr", [], imp(X, "m = M"))
    Y1 = f"( NC2nd ` {P} ) ( LamFn ` ( NC1st ` {P} ) ) M"
    a6 = pf.add("breq123d", [a2, a4, a5], imp(
        X, f"( ( NC2nd ` p ) ( LamFn ` ( NC1st ` p ) ) m <-> {Y1} )"))
    PM = f"( {P} e. NN0 /\\ M e. NN0 )"
    b = pf.add("brab2a", [a6, "u"], f"( {P} U M <-> ( {PM} /\\ {Y1} ) )")
    C0 = "( E e. NN0 /\\ N e. NN0 )"
    pf.put(C0, "E e. NN0", pf.add("simpl", [], imp(C0, "E e. NN0")))
    pf.put(C0, "N e. NN0", pf.add("simpr", [], imp(C0, "N e. NN0")))
    c1 = pf.lem("nc1stpair", A="E", B="N")
    c2 = pf.lem("nc2ndpair", A="E", B="N")
    c3 = pf.add("fveq2d", [c1], imp(C0, f"( LamFn ` ( NC1st ` {P} ) ) = "
                                    "( LamFn ` E )"))
    c0 = pf.add("eqidd", [], imp(C0, "M = M"))
    Y = "N ( LamFn ` E ) M"
    c4 = pf.add("breq123d", [c2, c3, c0], imp(C0, f"( {Y1} <-> {Y} )"))
    C1 = pf.ext(C0, Y)
    lb = pf.use(C1, "lamfnbr", [pf.nn0(C1, "E")], T="E", N="N", M="M")
    BETA = "( E LApp ( LNum ` N ) ) ( t* ` LBeta ) ( LNum ` M )"
    d1 = pf.add("mpbid", [pf.need(C1, Y), lb], imp(
        C1, f"( ( N e. NN0 /\\ M e. NN0 ) /\\ {BETA} )"))
    d2 = pf.add("simplrd", [d1], imp(C1, "M e. NN0"))
    d3 = pf.add("jca", [pf.nn0(C1, P), d2], imp(C1, PM))
    d4 = pf.add("ex", [d3], imp(C0, imp(Y, PM)))
    d5 = pf.add("pm4.71rd", [d4], imp(C0, f"( {Y} <-> ( {PM} /\\ {Y} ) )"))
    d6 = pf.add("anbi2d", [c4], imp(C0, f"( ( {PM} /\\ {Y1} ) <-> "
                                    f"( {PM} /\\ {Y} ) )"))
    d7 = pf.add("bitr4d", [d6, d5], imp(C0, f"( ( {PM} /\\ {Y1} ) <-> {Y} )"))
    concl = imp(C0, f"( {P} U M <-> {Y} )")
    q = pf.add("bitrid", [b, d7], concl)
    return T("univbr",
             UTXT + "  The universal function relates the pair of a term "
             "` E ` and an input ` N ` to the value of ` E ` at ` N ` .",
             concl, done(pf, C0, q, concl), hyps=[("u", UD)],
             dv=["$d m p E $.", "$d m p N $.", "$d m p M $."])


univbr = _univbr()


def _univfun():
    pf = Pf(hyps=[("u", UD)])
    PH = ("( ( p e. NN0 /\\ m e. NN0 ) /\\ ( NC2nd ` p ) "
          "( LamFn ` ( NC1st ` p ) ) m )")
    X = "( NC2nd ` p ) ( LamFn ` ( NC1st ` p ) ) m"
    a1 = pf.add("simpl", [], "( ( p e. NN0 /\\ m e. NN0 ) -> p e. NN0 )")
    a2 = pf.add("anim1i", [a1], f"( {PH} -> ( p e. NN0 /\\ {X} ) )")
    b1 = pf.lem("nc1stcl", N="p")
    b2 = pf.lem("lamfnfun", T="( NC1st ` p )")
    b3 = pf.add("syl", [b1, b2], "( p e. NN0 -> Fun ( LamFn ` ( NC1st ` p )"
                " ) )")
    b4 = pf.lem("funmo", F="( LamFn ` ( NC1st ` p ) )", y="m",
                A="( NC2nd ` p )")
    b5 = pf.add("syl", [b3, b4], f"( p e. NN0 -> E* m {X} )")
    b6 = pf.lem("moanimv", x="m", ph="p e. NN0", ps=X)
    b7 = pf.add("mpbir", [b5, b6], f"E* m ( p e. NN0 /\\ {X} )")
    b8a = pf.add("moimi", [a2], f"( E* m ( p e. NN0 /\\ {X} ) -> E* m {PH} )")
    b8 = pf.add("ax-mp", [b7, b8a], f"E* m {PH}")
    b9 = pf.add("ax-gen", [b8], f"A. p E* m {PH}")
    c1 = pf.lem("funopab", x="p", y="m", ph=PH)
    c2 = pf.add("mpbir", [b9, c1], f"Fun {UC}")
    c3 = pf.add("funeqi", ["u"], f"( Fun U <-> Fun {UC} )")
    concl = "Fun U"
    q = pf.add("mpbir", [c2, c3], concl)
    return T("univfun", UTXT + "  The universal function is a function.",
             concl, done(pf, "", q, concl), hyps=[("u", UD)],
             dv=["$d m p $."])


univfun = _univfun()


def _univfv():
    pf = Pf(hyps=[("u", UD)])
    C0 = "( E e. NN0 /\\ N e. NN0 )"
    P = "( E NCPair N )"
    a = pf.add("univbr", ["u"], imp(C0, f"( {P} U x <-> N ( LamFn ` E ) x )"))
    b = pf.add("iotabidv", [a], imp(C0, f"( iota x {P} U x ) = "
                                    "( iota x N ( LamFn ` E ) x )"))
    c = pf.lem("df-fv", F="U", A=P)
    d = pf.lem("df-fv", F="( LamFn ` E )", A="N")
    concl = imp(C0, f"( U ` {P} ) = ( ( LamFn ` E ) ` N )")
    q = pf.add("3eqtr4g", [b, c, d], concl)
    return T("univfv",
             UTXT + "  The value of the universal function at the pair of "
             "a term ` E ` and an input ` N ` is the value of ` E ` at "
             "` N ` .", concl, done(pf, C0, q, concl), hyps=[("u", UD)],
             dv=["$d m p x E $.", "$d m p x N $.", "$d x U $."])


univfv = _univfv()


IU = "( r e. NN0 |-> ( ( NC1st ` r ) LApp ( LNum ` ( NC2nd ` r ) ) ) )"
INU = f"( {IU} ` p )"
RUNU = (f"{{ <. p , m >. | ( ( p e. NN0 /\\ m e. NN0 ) /\\ E. k e. NN0 "
        f"{TRI('k', INU, 'm', ISN, DEC)} ) }}")


def _univpartrec():
    pf = Pf(hyps=[("u", UD)])
    C1 = "( p e. NN0 /\\ m e. NN0 )"
    pf.put(C1, "p e. NN0", pf.add("simpl", [], imp(C1, "p e. NN0")))
    pf.put(C1, "m e. NN0", pf.add("simpr", [], imp(C1, "m e. NN0")))
    A1 = "( NC1st ` p )"
    A2 = "( NC2nd ` p )"
    TERM = f"( {A1} LApp ( LNum ` {A2} ) )"
    X = f"{A2} ( LamFn ` {A1} ) m"
    BETA = f"{TERM} ( t* ` LBeta ) ( LNum ` m )"
    lb = pf.use(C1, "lamfnbr", [pf.nn0(C1, A1)], T=A1, N=A2, M="m")
    nm = pf.add("jca", [pf.nn0(C1, A2), pf.need(C1, "m e. NN0")],
                imp(C1, f"( {A2} e. NN0 /\\ m e. NN0 )"))
    bt = pf.add("biantrurd", [nm], imp(C1, f"( {BETA} <-> ( ( {A2} e. NN0 "
                                       f"/\\ m e. NN0 ) /\\ {BETA} ) )"))
    xb = pf.add("bitr4d", [lb, bt], imp(C1, f"( {X} <-> {BETA} )"))
    Xr = "r = p"
    i = pf.add("id", [], imp(Xr, Xr))
    h, b2 = pf.cong(Xr, parse("( ( NC1st ` r ) LApp ( LNum ` ( NC2nd ` r ) "
                              ") )"), {"r": (i, "p")})
    iv = pf.add("fvmptd3", [pf.add("eqid", [], f"{IU} = {IU}"), h,
                            pf.nn0(C1, "p"), pf.a1i(C1, pf.add(
                                "ovex", [], f"{TERM} e. _V"))],
                imp(C1, f"{INU} = {TERM}"))
    in0 = pf.add("eqeltrd", [iv, pf.nn0(C1, TERM)], imp(C1, f"{INU} e. NN0"))
    h1 = pf.lem("lnumisn", X="x")
    h2 = pf.lem("lnumdec", M="y")
    lr = pf.use(C1, "lamrunlem", [in0, pf.nn0(C1, "m")], hyps=[h1, h2],
                A=INU, M="m", H=ISN, O=DEC)
    br = pf.add("breq1d", [iv], imp(C1, f"( {INU} ( t* ` LBeta ) ( LNum ` m "
                                    f") <-> {BETA} )"))
    EXK = f"E. k e. NN0 {TRI('k', INU, 'm', ISN, DEC)}"
    bb = pf.add("bitr3d", [br, lr], imp(C1, f"( {BETA} <-> {EXK} )"))
    xe = pf.add("bitrd", [xb, bb], imp(C1, f"( {X} <-> {EXK} )"))
    p5 = pf.add("pm5.32i", [xe], f"( ( {C1} /\\ {X} ) <-> ( {C1} /\\ {EXK} "
                ") )")
    ob = pf.add("opabbii", [p5], f"{UC} = {RUNU}")
    ue = pf.add("eqtri", ["u", ob], f"U = {RUNU}")
    TT = "T."
    ip = pf.prim(TT, "r", "( ( NC1st ` r ) LApp ( LNum ` ( NC2nd ` r ) ) )")
    pr = pf.use(TT, "primrecrun", [pf.fnpr(TT, "LCd"),
                                   pf.a1i(TT, pf.lem("primrecisn")), ip,
                                   pf.a1i(TT, pf.lem("primrecdec"))],
                S="LCd", H=ISN, I=IU, O=DEC, n="p")
    pr2 = pf.add("mptru", [pr], f"{RUNU} e. PartRec")
    concl = "U e. PartRec"
    q = pf.add("eqeltri", [ue, pr2], concl)
    return T("univpartrec",
             UTXT + "  The universal function is partial recursive:  it "
             "runs the complete development ~ df-lcd on the term "
             "` ( ( NC1st `` p ) LApp ( LNum `` ( NC2nd `` p ) ) ) ` until a "
             "Church numeral appears, as in ~ lamfnrun , by ~ lamrunlem and "
             "~ primrecrun .", concl, done(pf, "", q, concl),
             hyps=[("u", UD)],
             dv=["$d a b c i j k m p r u v x y z $."])


univpartrec = _univpartrec()


def GE(e):
    return f"( n e. NN0 |-> ( {e} NCPair n ) )"


def _univco():
    pf = Pf(hyps=[("u", UD)])
    C0 = "E e. NN0"
    pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    G = GE("E")
    BODY = ("( ( n e. NN0 /\\ m e. NN0 ) /\\ ( E LApp ( LNum ` n ) ) "
            "( t* ` LBeta ) ( LNum ` m ) )")
    OPL = f"{{ <. n , m >. | {BODY} }}"
    lv = pf.use(C0, "lamfnval", [pf.need(C0, C0)], T="E")
    r1 = pf.add("releqd", [lv], imp(C0, f"( Rel ( LamFn ` E ) <-> Rel {OPL} )"))
    rel1 = pf.add("mpbiri", [pf.lem("relopab", x="n", y="m", ph=BODY), r1],
                  imp(C0, "Rel ( LamFn ` E )"))
    rel2 = pf.a1i(C0, pf.lem("relco", A="U", B=G))
    Y = "x ( LamFn ` E ) y"
    Z = f"x ( U o. {G} ) y"
    C1 = pf.ext(C0, Y)
    lb = pf.use(C1, "lamfnbr", [pf.nn0(C1, "E")], T="E", N="x", M="y")
    BETA = "( E LApp ( LNum ` x ) ) ( t* ` LBeta ) ( LNum ` y )"
    d1 = pf.add("mpbid", [pf.need(C1, Y), lb], imp(
        C1, f"( ( x e. NN0 /\\ y e. NN0 ) /\\ {BETA} )"))
    d2 = pf.add("simplld", [d1], imp(C1, "x e. NN0"))
    i1 = pf.add("ex", [d2], imp(C0, imp(Y, "x e. NN0")))
    e1 = pf.add("breldm", [pf.lem("vex", x="x"), pf.lem("vex", x="y")],
                imp(Z, f"x e. dom ( U o. {G} )"))
    e2 = pf.lem("dmcoss", A="U", B=G)
    e3 = pf.add("dmmptss", [pf.add("eqid", [], f"{G} = {G}")],
                f"dom {G} C_ NN0")
    e4 = pf.add("sstri", [e2, e3], f"dom ( U o. {G} ) C_ NN0")
    e5 = pf.add("sseli", [e4], imp(f"x e. dom ( U o. {G} )", "x e. NN0"))
    e6 = pf.add("syl", [e1, e5], imp(Z, "x e. NN0"))
    i2 = pf.a1i(C0, e6)
    C2 = pf.ext(C0, "x e. NN0")
    P = "( E NCPair x )"
    m0 = pf.lem("oveq2", A="n", B="x", C="E", F="NCPair")
    m1 = pf.add("stkbrmpt", [m0, pf.lem("ovex", A="E", B="n", F="NCPair"),
                             pf.lem("ovex", A="E", B="x", F="NCPair")],
                imp("x e. NN0", f"( x {G} w <-> w = {P} )"))
    m2 = pf.add("syl", [pf.need(C2, "x e. NN0"), m1],
                imp(C2, f"( x {G} w <-> w = {P} )"))
    yv = pf.a1i(C2, pf.lem("vex", x="y"))
    k = pf.add("stkbrcot", [m2, pf.nn0(C2, P), pf.nn0(C2, "x"), yv],
               imp(C2, f"( {Z} <-> {P} U y )"))
    ub = pf.use(C2, "univbr", [pf.nn0(C2, "E"), pf.nn0(C2, "x")],
                hyps=["u"], E="E", N="x", M="y")
    k2 = pf.add("bitr2d", [k, ub], imp(C2, f"( {Y} <-> {Z} )"))
    i3 = pf.add("ex", [k2], imp(C0, imp("x e. NN0", f"( {Y} <-> {Z} )")))
    eq = pf.add("pm5.21ndd", [i1, i2, i3], imp(C0, f"( {Y} <-> {Z} )"))
    concl = imp(C0, f"( LamFn ` E ) = ( U o. {G} )")
    q = pf.add("eqbrrdv", [rel1, rel2, eq], concl)
    return T("univco",
             UTXT + "  The function defined by the term ` E ` is the "
             "universal function composed with the pairing of ` E ` with "
             "the input.", concl, done(pf, C0, q, concl), hyps=[("u", UD)],
             dv=["$d m n p w x y $.", "$d n w x y E $.", "$d w x y U $.",
                 "$d m p E $."])


univco = _univco()


def PU(u):
    return f"A. f e. PartRec E. e e. NN0 f = ( {u} o. {GE('e')} )"


def _univenum():
    pf = Pf(hyps=[("u", UD)])
    Ge = GE("e")
    a = pf.add("univco", ["u"], imp("e e. NN0",
                                    f"( LamFn ` e ) = ( U o. {Ge} )"))
    b = pf.add("eqeq2d", [a], imp("e e. NN0", f"( f = ( LamFn ` e ) <-> "
                                  f"f = ( U o. {Ge} ) )"))
    c = pf.add("biimpd", [b], imp("e e. NN0", imp("f = ( LamFn ` e )",
                                                  f"f = ( U o. {Ge} )")))
    EX1 = "E. e e. NN0 f = ( LamFn ` e )"
    d = pf.add("reximia", [c], imp(EX1, f"E. e e. NN0 f = ( U o. {Ge} )"))
    el = pf.lem("ellamdef", F="f", t="e")
    el1 = pf.add("biimpi", [el], imp("f e. LamDef", EX1))
    l1 = pf.add("eleq2i", [pf.lem("lamdefeq")],
                "( f e. LamDef <-> f e. PartRec )")
    l2 = pf.add("sylbir", [l1, el1], imp("f e. PartRec", EX1))
    l3 = pf.add("syl", [l2, d], imp("f e. PartRec",
                                    f"E. e e. NN0 f = ( U o. {Ge} )"))
    concl = PU("U")
    q = pf.add("rgen", [l3], concl)
    return T("univenum",
             UTXT + "  Every partial recursive function is the universal "
             "function composed with the pairing of a fixed index with the "
             "input.", concl, done(pf, "", q, concl), hyps=[("u", UD)],
             dv=["$d e f m n p $.", "$d e f U $."])


univenum = _univenum()


def _cochain(pf, A, B, outer, inner="e"):
    """Steps for ` ( A = B -> ( PU(A) <-> PU(B) ) ) ` ."""
    Ge = GE("e")
    X = f"{A} = {B}"
    c1 = pf.lem("coeq1", A=A, B=B, C=Ge)
    c2 = pf.add("eqeq2d", [c1], imp(X, f"( f = ( {A} o. {Ge} ) <-> "
                                    f"f = ( {B} o. {Ge} ) )"))
    c3 = pf.add("rexbidv", [c2], imp(X, f"( E. e e. NN0 f = ( {A} o. {Ge} ) "
                                     f"<-> E. e e. NN0 f = ( {B} o. {Ge} ) )"))
    return pf.add("ralbidv", [c3], imp(X, f"( {PU(A)} <-> {PU(B)} )"))


def _partrecuniv():
    pf = Pf()
    h = _cochain(pf, "u", UC, "f")
    r = pf.add("rspcev", [h], imp(f"( {UC} e. PartRec /\\ {PU(UC)} )",
                                  f"E. u e. PartRec {PU('u')}"))
    eid = pf.add("eqid", [], f"{UC} = {UC}")
    up = pf.add("univpartrec", [eid], f"{UC} e. PartRec")
    ue = pf.add("univenum", [eid], PU(UC))
    concl = f"E. u e. PartRec {PU('u')}"
    q = pf.add("mp2an", [up, ue, r], concl)
    return T("partrecuniv",
             "The enumeration theorem:  there is a universal partial "
             "recursive function, that is one partial recursive function "
             "` u ` that computes every partial recursive function ` f ` "
             "when it is given an index ` e ` of ` f ` paired with the "
             "input.  Here ` u ` runs the lambda term ` e ` , by "
             "~ univpartrec and ~ univenum .", concl, done(pf, "", q, concl),
             dv=["$d e f m n p u $."])


partrecuniv = _partrecuniv()


def _tmuniv():
    pf = Pf()
    eid = pf.add("eqid", [], f"{UC} = {UC}")
    up = pf.add("univpartrec", [eid], f"{UC} e. PartRec")
    ue = pf.add("univenum", [eid], PU(UC))
    t1 = pf.add("eleq2i", [pf.lem("tmcompeq")],
                f"( {UC} e. TMComp <-> {UC} e. PartRec )")
    t2 = pf.add("mpbir", [up, t1], f"{UC} e. TMComp")
    D = "( TMFn ` d )"
    EXD = f"E. d e. TM {UC} = {D}"
    t4 = pf.add("mpbi", [t2, pf.lem("eltmcomp", F=UC)], EXD)
    h = _cochain(pf, UC, D, "f")
    m = pf.add("mpbii", [ue, h], imp(f"{UC} = {D}", PU(D)))
    r = pf.add("reximi", [m], imp(EXD, f"E. d e. TM {PU(D)}"))
    concl = f"E. d e. TM {PU(D)}"
    q = pf.add("ax-mp", [t4, r], concl)
    return T("tmuniv",
             "There is a universal Turing machine:  a single machine ` d ` "
             "that, given the code ` e ` of a program together with its "
             "input, computes every partial recursive function, hence every "
             "Turing computable and every lambda definable function, see "
             "~ univtmtmcomp and ~ univtmlamdef .  The machine computes the "
             "universal function of ~ partrecuniv , which is Turing "
             "computable by ~ tmcompeq .", concl, done(pf, "", q, concl),
             dv=["$d d e f m n p $."])


tmuniv = _tmuniv()


def _cor(label, cls, eqlab, text):
    pf = Pf()
    D = "( TMFn ` d )"
    BODY = f"E. e e. NN0 f = ( {D} o. {GE('e')} )"
    a = pf.add("raleqi", [pf.lem(eqlab)], f"( A. f e. {cls} {BODY} <-> "
               f"A. f e. PartRec {BODY} )")
    b = pf.add("rexbii", [a], f"( E. d e. TM A. f e. {cls} {BODY} <-> "
               f"E. d e. TM A. f e. PartRec {BODY} )")
    concl = f"E. d e. TM A. f e. {cls} {BODY}"
    q = pf.add("mpbir", [pf.lem("tmuniv"), b], concl)
    return T(label, text, concl, done(pf, "", q, concl),
             dv=["$d d e f n $."])


univtmtmcomp = _cor(
    "univtmtmcomp", "TMComp", "tmcompeq",
    "There is a universal Turing machine for the Turing computable "
    "functions:  one machine computes every Turing computable function "
    "from its index and the input.  By ~ tmuniv and ~ tmcompeq .")
univtmlamdef = _cor(
    "univtmlamdef", "LamDef", "lamdefeq",
    "There is a universal Turing machine for the lambda definable "
    "functions:  one machine computes every lambda definable function "
    "from its index and the input.  By ~ tmuniv and ~ lamdefeq .")


def _univdm():
    pf = Pf(hyps=[("u", UD)])
    C0 = "( E e. NN0 /\\ N e. NN0 )"
    pf.put(C0, "E e. NN0", pf.add("simpl", [], imp(C0, "E e. NN0")))
    pf.put(C0, "N e. NN0", pf.add("simpr", [], imp(C0, "N e. NN0")))
    P = "( E NCPair N )"
    a = pf.use(C0, "eldmg", [pf.nn0(C0, P)], A=P, V="NN0", B="U", y="y")
    b = pf.use(C0, "eldmg", [pf.nn0(C0, "N")], A="N", V="NN0",
               B="( LamFn ` E )", y="y")
    c = pf.add("univbr", ["u"], imp(C0, f"( {P} U y <-> N ( LamFn ` E ) y )"))
    c2 = pf.add("exbidv", [c], imp(C0, f"( E. y {P} U y <-> "
                                   "E. y N ( LamFn ` E ) y )"))
    concl = imp(C0, f"( {P} e. dom U <-> N e. dom ( LamFn ` E ) )")
    q = pf.add("3bitr4d", [c2, a, b], concl)
    return T("univdm",
             UTXT + "  The universal function is defined at the pair of a "
             "term ` E ` and an input ` N ` exactly when ` E ` is defined at "
             "` N ` .", concl, done(pf, C0, q, concl), hyps=[("u", UD)],
             dv=["$d m p y E $.", "$d m p y N $.", "$d y U $."])


univdm = _univdm()


def _univhalt():
    pf = Pf(hyps=[("u", UD)])
    D = "( q e. NN0 |-> ( q NCPair q ) )"
    GD = f"( g o. {D} )"
    HF = f"( n e. NN0 |-> if ( ( {GD} ` ( NC1st ` n ) ) = 0 , 1 , 0 ) )"
    M = f"( prMin ` {HF} )"
    AN = "A. n e. NN0 ( ( g ` n ) = 0 <-> n e. dom U )"
    PH = f"( g e. PartRec /\\ ( g : NN0 --> NN0 /\\ {AN} ) )"
    idq = pf.lem("primrecmptid", x="q")
    dp0 = pf.lem("primrecmptpair", x="q", A="q", B="q")
    dp = pf.add("mp2an", [idq, idq, dp0], f"{D} e. PrimRec")
    dpp = pf.add("ax-mp", [dp, pf.add("sseli", [pf.lem("primrecsspartrec")],
                                      imp(f"{D} e. PrimRec",
                                          f"{D} e. PartRec"))],
                 f"{D} e. PartRec")
    df = pf.add("ax-mp", [dp, pf.lem("primrecf", F=D)], f"{D} : NN0 --> NN0")
    g1 = pf.add("simpl", [], imp(PH, "g e. PartRec"))
    g2 = pf.add("simprl", [], imp(PH, "g : NN0 --> NN0"))
    g3 = pf.put(PH, AN, pf.add("simprr", [], imp(PH, AN)))
    c1 = pf.use(PH, "partrecco", [g1, pf.a1i(PH, dpp)], F="g", G=D)
    c2 = pf.use(PH, "fco", [g2, pf.a1i(PH, df)], F="g", G=D, A="NN0",
                B="NN0", C="NN0")
    c3 = pf.use(PH, "partrecsgbarco", [c1, c2], F=GD)
    c4 = pf.use(PH, "partrecmin1", [c3], F=HF)
    l1 = pf.add("eleq2i", [pf.lem("lamdefeq")],
                f"( {M} e. LamDef <-> {M} e. PartRec )")
    c5 = pf.add("sylibr", [c4, l1], imp(PH, f"{M} e. LamDef"))
    EQ = f"{M} = ( LamFn ` e )"
    c6 = pf.add("sylib", [c5, pf.lem("ellamdef", F=M, t="e")],
                imp(PH, f"E. e e. NN0 {EQ}"))
    PC = pf.ext(PH, "e e. NN0")
    EE = "( e NCPair e )"
    DM = f"e e. dom {M}"
    DL = "e e. dom ( LamFn ` e )"
    i1 = pf.use(PC, "prlemhalt2", [pf.nn0(PC, "e")], x="e", F=GD)
    f1 = pf.use(PC, "fvco3", [pf.a1i(PC, df), pf.nn0(PC, "e")], G=D,
                A="NN0", B="NN0", C="e", F="g")
    Xq = "q = e"
    iq = pf.add("id", [], imp(Xq, Xq))
    hq, _ = pf.cong(Xq, parse("( q NCPair q )"), {"q": (iq, "e")})
    dv = pf.add("fvmptd3", [pf.add("eqid", [], f"{D} = {D}"), hq,
                            pf.nn0(PC, "e"), pf.a1i(PC, pf.lem(
                                "ovex", A="e", B="e", F="NCPair"))],
                imp(PC, f"( {D} ` e ) = {EE}"))
    v1 = pf.add("fveq2d", [dv], imp(PC, f"( g ` ( {D} ` e ) ) = "
                                    f"( g ` {EE} )"))
    v2 = pf.add("eqtrd", [f1, v1], imp(PC, f"( {GD} ` e ) = ( g ` {EE} )"))
    v3 = pf.add("neeq1d", [v2], imp(PC, f"( ( {GD} ` e ) =/= 0 <-> "
                                    f"( g ` {EE} ) =/= 0 )"))
    Xn = f"n = {EE}"
    h1 = pf.lem("fveq2", A="n", B=EE, F="g")
    h2 = pf.add("eqeq1d", [h1], imp(Xn, f"( ( g ` n ) = 0 <-> "
                                    f"( g ` {EE} ) = 0 )"))
    h3 = pf.lem("eleq1", A="n", B=EE, C="dom U")
    BN = f"( ( g ` {EE} ) = 0 <-> {EE} e. dom U )"
    h4 = pf.add("bibi12d", [h2, h3], imp(Xn, f"( ( ( g ` n ) = 0 <-> "
                                         f"n e. dom U ) <-> {BN} )"))
    rr = pf.add("rspcv", [h4], imp(f"{EE} e. NN0", imp(AN, BN)))
    r2 = pf.add("syl", [pf.nn0(PC, EE), rr], imp(PC, imp(AN, BN)))
    r3 = pf.add("mpd", [pf.need(PC, AN), r2], imp(PC, BN))
    ud = pf.use(PC, "univdm", [pf.nn0(PC, "e"), pf.nn0(PC, "e")],
                hyps=["u"], E="e", N="e")
    w1 = pf.add("bitrd", [r3, ud], imp(PC, f"( ( g ` {EE} ) = 0 <-> {DL} )"))
    w2 = pf.add("notbid", [w1], imp(PC, f"( -. ( g ` {EE} ) = 0 <-> "
                                    f"-. {DL} )"))
    w3 = pf.lem("df-ne", A=f"( g ` {EE} )", B="0")
    w4 = pf.add("bitrid", [w3, w2], imp(PC, f"( ( g ` {EE} ) =/= 0 <-> "
                                        f"-. {DL} )"))
    w5 = pf.add("bitrd", [i1, v3], imp(PC, f"( {DM} <-> ( g ` {EE} ) "
                                       "=/= 0 )"))
    w6 = pf.add("bitrd", [w5, w4], imp(PC, f"( {DM} <-> -. {DL} )"))
    k1 = pf.lem("dmeq", A=M, B="( LamFn ` e )")
    k2 = pf.add("eleq2d", [k1], imp(EQ, f"( {DM} <-> {DL} )"))
    PE = f"( {PC} /\\ {EQ} )"
    k3 = pf.add("adantl", [k2], imp(PE, f"( {DM} <-> {DL} )"))
    k4 = pf.add("adantr", [w6], imp(PE, f"( {DM} <-> -. {DL} )"))
    k5 = pf.add("bitr3d", [k3, k4], imp(PE, f"( {DL} <-> -. {DL} )"))
    k6 = pf.add("ex", [k5], imp(PC, imp(EQ, f"( {DL} <-> -. {DL} )")))
    k7 = pf.lem("pm5.19", ph=DL)
    k8 = pf.add("mtoi", [k7, k6], imp(PC, f"-. {EQ}"))
    k9 = pf.add("ralrimiva", [k8], imp(PH, f"A. e e. NN0 -. {EQ}"))
    k10 = pf.lem("ralnex", x="e", A="NN0", ph=EQ)
    k11 = pf.add("sylib", [k9, k10], imp(PH, f"-. E. e e. NN0 {EQ}"))
    k12 = pf.add("pm2.65i", [c6, k11], f"-. {PH}")
    k13 = pf.lem("imnan", ph="g e. PartRec",
                 ps=f"( g : NN0 --> NN0 /\\ {AN} )")
    k14 = pf.add("mpbir", [k12, k13], imp("g e. PartRec", f"-. ( g : NN0 "
                                          f"--> NN0 /\\ {AN} )"))
    concl = f"-. E. g e. PartRec ( g : NN0 --> NN0 /\\ {AN} )"
    q = pf.add("nrex", [k14], concl)
    return T("univhalt",
             UTXT + "  The halting problem for the universal function is "
             "undecidable:  no total partial recursive function decides "
             "whether ` U ` is defined at ` n ` .  Otherwise the minimization "
             "of the zero test of the diagonal would be defined at ` x ` "
             "exactly when ` U ` is not defined at ` ( x NCPair x ) ` , and "
             "a lambda term for it gives a contradiction, as in ~ halting .",
             concl, done(pf, "", q, concl), hyps=[("u", UD)],
             dv=["$d e g n q $.", "$d e g n U $.", "$d e m p $."])


univhalt = _univhalt()


def _cut(s, a, b):
    i = s.index(a) + len(a)
    return s[i:s.index(b, i)]


def _sub(s, x, y):
    return " ".join(y if t == x else t for t in s.split())


_LP = C.stmt("lncpairred")
HX = _cut(_LP, "( ( ( H = ", " /\\ W = ")
WX = _sub(_cut(_LP, " /\\ W = ", " ) /\\ C = "), "H", HX)
CX = _sub(_cut(_LP, " ) /\\ C = ", " ) /\\ ( A e. NN0"), "W", WX)


def PCF(c):
    return (f"A. i e. NN0 A. j e. NN0 ( ( {c} LApp ( LNum ` i ) ) LApp "
            f"( LNum ` j ) ) ( t* ` LBeta ) ( LNum ` ( i NCPair j ) )")


def _pcchain(pf, X, c, d):
    """Steps for ` ( X -> ( PCF(c) <-> PCF(d) ) ) ` from ` ( X -> c = d ) `
    given as step ` X ` itself being ` c = d ` ."""
    a1 = pf.lem("oveq1", A=c, B=d, C="( LNum ` i )", F="LApp")
    a2 = pf.add("oveq1d", [a1], imp(X, f"( ( {c} LApp ( LNum ` i ) ) LApp "
                                    f"( LNum ` j ) ) = ( ( {d} LApp ( LNum ` "
                                    "i ) ) LApp ( LNum ` j ) )"))
    a3 = pf.add("breq1d", [a2], imp(X, f"( ( ( {c} LApp ( LNum ` i ) ) LApp "
                                    "( LNum ` j ) ) ( t* ` LBeta ) ( LNum ` "
                                    f"( i NCPair j ) ) <-> ( ( {d} LApp ( LNum"
                                    " ` i ) ) LApp ( LNum ` j ) ) ( t* ` LBeta"
                                    " ) ( LNum ` ( i NCPair j ) ) )"))
    return pf.add("2ralbidv", [a3], imp(X, f"( {PCF(c)} <-> {PCF(d)} )"))


def _univpaircode():
    pf = Pf()
    Cab = "( i e. NN0 /\\ j e. NN0 )"
    pf.put(Cab, "i e. NN0", pf.add("simpl", [], imp(Cab, "i e. NN0")))
    pf.put(Cab, "j e. NN0", pf.add("simpr", [], imp(Cab, "j e. NN0")))
    e1 = pf.add("eqid", [], f"{HX} = {HX}")
    e2 = pf.add("eqid", [], f"{WX} = {WX}")
    e3 = pf.add("eqid", [], f"{CX} = {CX}")
    lr = pf.use(Cab, "lncpairred", [pf.a1i(Cab, e1), pf.a1i(Cab, e2),
                                    pf.a1i(Cab, e3), pf.nn0(Cab, "i"),
                                    pf.nn0(Cab, "j")],
                H=HX, W=WX, C=CX, A="i", B="j")
    al = pf.add("rgen2", [lr], PCF(CX))
    TT = "T."
    lc = pf.use(TT, "lclncpair", [pf.a1i(TT, e1), pf.a1i(TT, e2),
                                  pf.a1i(TT, e3)], H=HX, W=WX, C=CX)
    cn = pf.add("simpld", [lc], imp(TT, f"{CX} e. NN0"))
    cn2 = pf.add("mptru", [cn], f"{CX} e. NN0")
    h = _pcchain(pf, f"c = {CX}", "c", CX)
    r = pf.add("rspcev", [h], imp(f"( {CX} e. NN0 /\\ {PCF(CX)} )",
                                  f"E. c e. NN0 {PCF('c')}"))
    concl = f"E. c e. NN0 {PCF('c')}"
    q = pf.add("mp2an", [cn2, al, r], concl)
    return T("univpaircode",
             "There is a lambda term that computes the Cantor pairing on "
             "Church numerals, by ~ lncpairred .", concl,
             done(pf, "", q, concl), dv=["$d c i j $.", "$d k u $."])


univpaircode = _univpaircode()


def BD(E, A, c="c"):
    return (f"( ( ( LLift ` {E} ) ` 0 ) LApp ( ( ( LLift ` ( {c} LApp "
            f"( LNum ` {A} ) ) ) ` 0 ) LApp ( LVar ` 0 ) ) )")


Q0 = f"( c e. NN0 /\\ {PCF('c')} )"
QQ = f"( {Q0} /\\ ( E e. NN0 /\\ A e. NN0 /\\ N e. NN0 ) )"


def _qput(pf):
    pf.put(QQ, Q0, pf.add("simpl", [], imp(QQ, Q0)))
    pf.put(QQ, "c e. NN0", pf.add("simpll", [], imp(QQ, "c e. NN0")))
    pf.put(QQ, PCF("c"), pf.add("simplr", [], imp(QQ, PCF("c"))))
    for k, v in (("1", "E"), ("2", "A"), ("3", "N")):
        pf.put(QQ, f"{v} e. NN0", pf.add("simpr" + k, [],
                                         imp(QQ, f"{v} e. NN0")))


def _univsmnred():
    pf = Pf()
    _qput(pf)
    LE = "( ( LLift ` E ) ` 0 )"
    CA = "( c LApp ( LNum ` A ) )"
    LC = f"( ( LLift ` {CA} ) ` 0 )"
    V0 = "( LVar ` 0 )"
    B = BD("E", "A")
    UN = "( LNum ` N )"
    R2 = f"( {LC} LApp {V0} )"
    b1 = pf.use(QQ, "lbetasbeta", [pf.nn0(QQ, B), pf.nn0(QQ, UN)], A=B, B=UN)
    z = pf.nn0(QQ, "0")
    s1 = pf.use(QQ, "lsubapp", [pf.nn0(QQ, LE), pf.nn0(QQ, R2), z,
                                pf.nn0(QQ, UN)], A=LE, B=R2, K="0", U=UN)
    s2 = pf.use(QQ, "lsublift", [pf.nn0(QQ, "E"), z, pf.nn0(QQ, UN)],
                T="E", K="0", U=UN)
    s3 = pf.use(QQ, "lsubapp", [pf.nn0(QQ, LC), pf.nn0(QQ, V0), z,
                                pf.nn0(QQ, UN)], A=LC, B=V0, K="0", U=UN)
    s4 = pf.use(QQ, "lsublift", [pf.nn0(QQ, CA), z, pf.nn0(QQ, UN)],
                T=CA, K="0", U=UN)
    s5 = pf.use(QQ, "lsubvareq", [z, pf.nn0(QQ, UN)], K="0", U=UN)
    S = lambda x: f"( 0 ( LSub ` {x} ) {UN} )"
    e2 = pf.add("oveq12d", [s4, s5], imp(QQ, f"( {S(LC)} LApp {S(V0)} ) = "
                                         f"( {CA} LApp {UN} )"))
    e3 = pf.add("eqtrd", [s3, e2], imp(QQ, f"{S(R2)} = ( {CA} LApp {UN} )"))
    e4 = pf.add("oveq12d", [s2, e3], imp(QQ, f"( {S(LE)} LApp {S(R2)} ) = "
                                         f"( E LApp ( {CA} LApp {UN} ) )"))
    e5 = pf.add("eqtrd", [s1, e4], imp(QQ, f"{S(B)} = ( E LApp ( {CA} LApp "
                                       f"{UN} ) )"))
    RED = "( t* ` LBeta )"
    b2 = pf.add("breqtrd", [b1, e5], imp(QQ, f"( ( LAbs ` {B} ) LApp {UN} ) "
                                         f"{RED} ( E LApp ( {CA} LApp {UN} "
                                         ") )"))
    # the pairing term at A and N
    ph = (f"( ( c LApp ( LNum ` i ) ) LApp ( LNum ` j ) ) {RED} "
          "( LNum ` ( i NCPair j ) )")
    ch = (f"( ( c LApp ( LNum ` A ) ) LApp ( LNum ` j ) ) {RED} "
          "( LNum ` ( A NCPair j ) )")
    ps = (f"( ( c LApp ( LNum ` A ) ) LApp ( LNum ` N ) ) {RED} "
          "( LNum ` ( A NCPair N ) )")
    X1 = "i = A"
    f1 = pf.lem("fveq2", A="i", B="A", F="LNum")
    f2 = pf.add("oveq2d", [f1], imp(X1, "( c LApp ( LNum ` i ) ) = "
                                    "( c LApp ( LNum ` A ) )"))
    f3 = pf.add("oveq1d", [f2], imp(X1, "( ( c LApp ( LNum ` i ) ) LApp "
                                    "( LNum ` j ) ) = ( ( c LApp ( LNum ` A"
                                    " ) ) LApp ( LNum ` j ) )"))
    f4 = pf.lem("oveq1", A="i", B="A", C="j", F="NCPair")
    f5 = pf.add("fveq2d", [f4], imp(X1, "( LNum ` ( i NCPair j ) ) = "
                                    "( LNum ` ( A NCPair j ) )"))
    f6 = pf.add("breq12d", [f3, f5], imp(X1, f"( {ph} <-> {ch} )"))
    X2 = "j = N"
    g1 = pf.lem("fveq2", A="j", B="N", F="LNum")
    g2 = pf.add("oveq2d", [g1], imp(X2, "( ( c LApp ( LNum ` A ) ) LApp "
                                    "( LNum ` j ) ) = ( ( c LApp ( LNum ` A"
                                    " ) ) LApp ( LNum ` N ) )"))
    g4 = pf.lem("oveq2", A="j", B="N", C="A", F="NCPair")
    g5 = pf.add("fveq2d", [g4], imp(X2, "( LNum ` ( A NCPair j ) ) = "
                                    "( LNum ` ( A NCPair N ) )"))
    g6 = pf.add("breq12d", [g2, g5], imp(X2, f"( {ch} <-> {ps} )"))
    rs = pf.use(QQ, "rspc2v", [pf.nn0(QQ, "A"), pf.nn0(QQ, "N")],
                hyps=[f6, g6], x="i", y="j", A="A", B="N", C="NN0",
                D="NN0", ph=ph, ch=ch, ps=ps)
    pc = pf.add("mpd", [pf.need(QQ, PCF("c")), rs], imp(QQ, ps))
    b3 = pf.use(QQ, "lbetasapp2", [pc, pf.nn0(QQ, "E")],
                A=f"( {CA} LApp {UN} )", B="( LNum ` ( A NCPair N ) )",
                C="E")
    Y = "( E LApp ( LNum ` ( A NCPair N ) ) )"
    X = f"( ( LAbs ` {B} ) LApp {UN} )"
    concl = imp(QQ, f"{X} {RED} {Y}")
    b4 = pf.use(QQ, "lbetastr", [b2, b3], A=X,
                B=f"( E LApp ( {CA} LApp {UN} ) )", C=Y)
    return T("univsmnred",
             "Lemma for ~ univsmn :  if ` c ` computes the pairing on "
             "Church numerals, the term that applies ` E ` to the pair of "
             "the numeral of ` A ` and its argument, applied to the numeral "
             "of ` N ` , reduces to ` E ` applied to the numeral of "
             "` ( A NCPair N ) ` .", concl, done(pf, QQ, b4, concl),
             dv=["$d c i j $.", "$d i j A $.", "$d i j E $.",
                 "$d i j N $."])


univsmnred = _univsmnred()


def _univsmnbr():
    pf = Pf(hyps=[("u", UD)])
    _qput(pf)
    B = BD("E", "A")
    S = f"( LAbs ` {B} )"
    AN = "( A NCPair N )"
    UN = "( LNum ` N )"
    LM = "( LNum ` M )"
    RED = "( t* ` LBeta )"
    X = f"( {S} LApp {UN} )"
    Y = f"( E LApp ( LNum ` {AN} ) )"
    SU = f"( {S} NCPair N ) U M"
    EU = f"( E NCPair {AN} ) U M"
    ub1 = pf.use(QQ, "univbr", [pf.nn0(QQ, S), pf.nn0(QQ, "N")], hyps=["u"],
                 E=S, N="N", M="M")
    ub2 = pf.use(QQ, "univbr", [pf.nn0(QQ, "E"), pf.nn0(QQ, AN)],
                 hyps=["u"], E="E", N=AN, M="M")
    lb1 = pf.use(QQ, "lamfnbr", [pf.nn0(QQ, S)], T=S, N="N", M="M")
    lb2 = pf.use(QQ, "lamfnbr", [pf.nn0(QQ, "E")], T="E", N=AN, M="M")
    red = pf.add("univsmnred", [], imp(QQ, f"{X} {RED} {Y}"))
    QM = pf.ext(QQ, "M e. NN0")
    XR = f"{X} {RED} {LM}"
    YR = f"{Y} {RED} {LM}"
    QX = pf.ext(QM, XR)
    nf = pf.use(QX, "lnumnf", [pf.need(QX, "M e. NN0")], N="M")
    fw = pf.use(QX, "lbetasnf", [pf.need(QX, f"{X} {RED} {Y}"),
                                 pf.need(QX, XR), nf], A=X, B=Y, C=LM)
    QY = pf.ext(QM, YR)
    bw = pf.use(QY, "lbetastr", [pf.need(QY, f"{X} {RED} {Y}"),
                                 pf.need(QY, YR)], A=X, B=Y, C=LM)
    eqv = pf.add("impbida", [fw, bw], imp(QM, f"( {XR} <-> {YR} )"))
    eqv2 = pf.add("ex", [eqv], imp(QQ, imp("M e. NN0",
                                           f"( {XR} <-> {YR} )")))
    p5 = pf.add("pm5.32d", [eqv2], imp(QQ, f"( ( M e. NN0 /\\ {XR} ) <-> "
                                       f"( M e. NN0 /\\ {YR} ) )"))

    def regroup(K, R):
        z1 = pf.lem("anass", ph=f"{K} e. NN0", ps="M e. NN0", ch=R)
        z2 = pf.add("biantrurd", [pf.nn0(QQ, K)], imp(
            QQ, f"( ( M e. NN0 /\\ {R} ) <-> ( {K} e. NN0 /\\ ( M e. NN0 "
            f"/\\ {R} ) ) )"))
        return pf.add("bitr4di", [z2, z1], imp(
            QQ, f"( ( M e. NN0 /\\ {R} ) <-> ( ( {K} e. NN0 /\\ M e. NN0 ) "
            f"/\\ {R} ) )"))

    zx = regroup("N", XR)
    zy = regroup(AN, YR)
    t1 = pf.add("bitrd", [ub1, lb1], imp(QQ, f"( {SU} <-> ( ( N e. NN0 /\\ "
                                         f"M e. NN0 ) /\\ {XR} ) )"))
    t2 = pf.add("bitr4d", [t1, zx], imp(QQ, f"( {SU} <-> ( M e. NN0 /\\ "
                                        f"{XR} ) )"))
    t3 = pf.add("bitrd", [t2, p5], imp(QQ, f"( {SU} <-> ( M e. NN0 /\\ "
                                       f"{YR} ) )"))
    t4 = pf.add("bitrd", [t3, zy], imp(QQ, f"( {SU} <-> ( ( {AN} e. NN0 /\\ "
                                       f"M e. NN0 ) /\\ {YR} ) )"))
    t5 = pf.add("bitr4d", [t4, lb2], imp(QQ, f"( {SU} <-> {AN} ( LamFn ` E "
                                         ") M )"))
    concl = imp(QQ, f"( {SU} <-> {EU} )")
    t6 = pf.add("bitr4d", [t5, ub2], concl)
    return T("univsmnbr",
             UTXT + "  Lemma for ~ univsmn :  the term that fixes the "
             "first component of the input of ` E ` to ` A ` has the same "
             "values at ` N ` as ` E ` has at ` ( A NCPair N ) ` .  By "
             "~ univsmnred , ~ lbetasnf and ~ lnumnf .", concl,
             done(pf, QQ, t6, concl), hyps=[("u", UD)],
             dv=["$d c i j $.", "$d i j A $.", "$d i j E $.",
                 "$d i j N $.", "$d m p c $.", "$d m p i j $.",
                 "$d m p A $.", "$d m p E $.", "$d m p N $.",
                 "$d m p M $."])


univsmnbr = _univsmnbr()


SBODY = BD("( NC1st ` r )", "( NC2nd ` r )")
SB = f"( r e. NN0 |-> ( LAbs ` {SBODY} ) )"


def PHI(s):
    return (f"A. e e. NN0 A. a e. NN0 A. n e. NN0 A. y ( ( ( {s} ` ( e "
            f"NCPair a ) ) NCPair n ) U y <-> ( e NCPair ( a NCPair n ) ) U y "
            ")")


def _univsmn():
    pf = Pf(hyps=[("u", UD)])
    pf.put(Q0, "c e. NN0", pf.add("simpl", [], imp(Q0, "c e. NN0")))
    pf.put(Q0, PCF("c"), pf.add("simpr", [], imp(Q0, PCF("c"))))
    sp = pf.prim(Q0, "r", f"( LAbs ` {SBODY} )")
    Q1 = f"( {Q0} /\\ ( e e. NN0 /\\ a e. NN0 /\\ n e. NN0 ) )"
    pf.parent[Q1] = Q0
    for k, v in (("1", "e"), ("2", "a"), ("3", "n")):
        pf.put(Q1, f"{v} e. NN0", pf.add("simpr" + k, [],
                                         imp(Q1, f"{v} e. NN0")))
    pf.put(Q1, Q0, pf.add("simpl", [], imp(Q1, Q0)))
    EA = "( e NCPair a )"
    Xr = f"r = {EA}"
    i = pf.add("id", [], imp(Xr, Xr))
    h, b2 = pf.cong(Xr, parse(f"( LAbs ` {SBODY} )"), {"r": (i, parse(EA))})
    fv = pf.add("fvmptd3", [pf.add("eqid", [], f"{SB} = {SB}"), h,
                            pf.nn0(Q1, EA), pf.a1i(Q1, pf.lem(
                                "fvex", F="LAbs", A=R(b2[2])))],
                imp(Q1, f"( {SB} ` {EA} ) = {R(b2)}"))
    c1 = pf.lem("nc1stpair", A="e", B="a")
    c2 = pf.lem("nc2ndpair", A="e", B="a")
    C12 = "( e e. NN0 /\\ a e. NN0 )"
    ea = pf.add("jca", [pf.need(Q1, "e e. NN0"), pf.need(Q1, "a e. NN0")],
                imp(Q1, C12))
    d1 = pf.add("syl", [ea, c1], imp(Q1, f"( NC1st ` {EA} ) = e"))
    d2 = pf.add("syl", [ea, c2], imp(Q1, f"( NC2nd ` {EA} ) = a"))
    rw, b3 = pf.cong(Q1, b2, {parse(f"( NC1st ` {EA} )"): (d1, "e"),
                              parse(f"( NC2nd ` {EA} )"): (d2, "a")})
    S = f"( LAbs ` {BD('e', 'a')} )"
    assert R(b3) == S, R(b3)
    fv2 = pf.add("eqtrd", [fv, rw], imp(Q1, f"( {SB} ` {EA} ) = {S}"))
    o1 = pf.add("oveq1d", [fv2], imp(Q1, f"( ( {SB} ` {EA} ) NCPair n ) = "
                                     f"( {S} NCPair n )"))
    LU = f"( ( {SB} ` {EA} ) NCPair n ) U y"
    MU = f"( {S} NCPair n ) U y"
    RU = "( e NCPair ( a NCPair n ) ) U y"
    o2 = pf.add("breq1d", [o1], imp(Q1, f"( {LU} <-> {MU} )"))
    rb = pf.use(Q1, "univsmnbr", [pf.need(Q1, Q0), pf.nn0(Q1, "e"),
                                  pf.nn0(Q1, "a"), pf.nn0(Q1, "n")],
                hyps=["u"], E="e", A="a", N="n", M="y")
    o3 = pf.add("bitrd", [o2, rb], imp(Q1, f"( {LU} <-> {RU} )"))
    o4 = pf.add("alrimiv", [o3], imp(Q1, f"A. y ( {LU} <-> {RU} )"))
    al = pf.add("ralrimivvva", [o4], imp(Q0, PHI(SB)))
    Xs = f"s = {SB}"
    k1 = pf.lem("fveq1", F="s", G=SB, A=EA)
    k2 = pf.add("oveq1d", [k1], imp(Xs, f"( ( s ` {EA} ) NCPair n ) = "
                                    f"( ( {SB} ` {EA} ) NCPair n )"))
    k3 = pf.add("breq1d", [k2], imp(Xs, f"( ( ( s ` {EA} ) NCPair n ) U y "
                                    f"<-> {LU} )"))
    k4 = pf.add("bibi1d", [k3], imp(Xs, f"( ( ( ( s ` {EA} ) NCPair n ) U y "
                                    f"<-> {RU} ) <-> ( {LU} <-> {RU} ) )"))
    k5 = pf.add("albidv", [k4], imp(Xs, f"( A. y ( ( ( s ` {EA} ) NCPair n "
                                    f") U y <-> {RU} ) <-> A. y ( {LU} <-> "
                                    f"{RU} ) )"))
    k6 = pf.add("ralbidv", [k5], imp(Xs, f"( A. n e. NN0 A. y ( ( ( s ` "
                                     f"{EA} ) NCPair n ) U y <-> {RU} ) <-> "
                                     f"A. n e. NN0 A. y ( {LU} <-> {RU} ) )"))
    k7 = pf.add("2ralbidv", [k6], imp(Xs, f"( {PHI('s')} <-> {PHI(SB)} )"))
    ex = pf.use(Q0, "rspcev", [sp, al], hyps=[k7], x="s", A=SB,
                B="PrimRec", ph=PHI("s"), ps=PHI(SB))
    concl = f"E. s e. PrimRec {PHI('s')}"
    r1 = pf.add("rexlimiva", [ex], imp(f"E. c e. NN0 {PCF('c')}", concl))
    q = pf.add("ax-mp", [pf.add("univpaircode", [], f"E. c e. NN0 "
                                f"{PCF('c')}"), r1], concl)
    return T("univsmn",
             UTXT + "  The parameter theorem (s-m-n theorem) for the "
             "universal function:  a primitive recursive ` s ` computes from "
             "the index ` e ` and a parameter ` a ` an index "
             "` ( s `` ( e NCPair a ) ) ` whose value at ` n ` is the value "
             "of ` e ` at ` ( a NCPair n ) ` , both defined or both "
             "undefined.  The new index is the term that applies ` e ` to "
             "the pairing term of ~ univpaircode at the numeral of ` a ` and "
             "the argument, see ~ univsmnbr .", concl,
             done(pf, "", q, concl), hyps=[("u", UD)],
             dv=["$d a c e i j m n p r s y $.", "$d a c e n s y U $."])


univsmn = _univsmn()


def _univsmnfv():
    pf = Pf(hyps=[("u", UD)])
    X = "( ( s ` ( e NCPair a ) ) NCPair n )"
    Y = "( e NCPair ( a NCPair n ) )"
    AM = f"A. y ( {X} U y <-> {Y} U y )"
    a1 = pf.lem("exbi", x="y", ph=f"{X} U y", ps=f"{Y} U y")
    a2 = pf.add("eldm", [pf.lem("ovex", A="( s ` ( e NCPair a ) )", B="n",
                                F="NCPair")],
                f"( {X} e. dom U <-> E. y {X} U y )")
    a3 = pf.add("eldm", [pf.lem("ovex", A="e", B="( a NCPair n )",
                                F="NCPair")],
                f"( {Y} e. dom U <-> E. y {Y} U y )")
    a4 = pf.add("3bitr4g", [a1, a2, a3], imp(AM, f"( {X} e. dom U <-> "
                                             f"{Y} e. dom U )"))
    b1 = pf.lem("iotabi", x="y", ph=f"{X} U y", ps=f"{Y} U y")
    b2 = pf.lem("df-fv", F="U", A=X, x="y")
    b3 = pf.lem("df-fv", F="U", A=Y, x="y")
    b4 = pf.add("3eqtr4g", [b1, b2, b3], imp(AM, f"( U ` {X} ) = "
                                             f"( U ` {Y} )"))
    W = (f"( ( {X} e. dom U <-> {Y} e. dom U ) /\\ ( U ` {X} ) = "
         f"( U ` {Y} ) )")
    c = pf.add("jca", [a4, b4], imp(AM, W))
    c1 = pf.add("ralimi", [c], imp(f"A. n e. NN0 {AM}", f"A. n e. NN0 {W}"))
    c2 = pf.add("ralimi", [c1], imp(f"A. a e. NN0 A. n e. NN0 {AM}",
                                    f"A. a e. NN0 A. n e. NN0 {W}"))
    c3 = pf.add("ralimi", [c2], imp(PHI("s"), f"A. e e. NN0 A. a e. NN0 "
                                    f"A. n e. NN0 {W}"))
    FIN = f"E. s e. PrimRec A. e e. NN0 A. a e. NN0 A. n e. NN0 {W}"
    c4 = pf.add("reximi", [c3], imp(f"E. s e. PrimRec {PHI('s')}", FIN))
    q = pf.add("ax-mp", [pf.add("univsmn", ["u"],
                                f"E. s e. PrimRec {PHI('s')}"), c4], FIN)
    return T("univsmnfv",
             UTXT + "  The parameter theorem (s-m-n theorem) in terms of "
             "values:  for a primitive recursive ` s ` , the universal "
             "function is defined at ` ( ( s `` ( e NCPair a ) ) NCPair n ) "
             "` exactly when it is defined at ` ( e NCPair ( a NCPair n ) ) "
             "` , and the values agree, by ~ univsmn .", FIN,
             done(pf, "", q, FIN), hyps=[("u", UD)],
             dv=["$d a e m n p s y $.", "$d a e n s y U $."])


univsmnfv = _univsmnfv()
