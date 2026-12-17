"""The universal function ` PRUniv ` for the codes of ~ df-preval is
partial recursive:  a primitive recursive translation from codes to lambda
term indices, built with the parameter theorem ~ univsmn and Kleene's
recursion theorem ~ krecfix ."""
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
    """Statements of every label up to the definition of ` PRUniv ` ."""
    text = open(C.SRCFILE, encoding="utf-8").read()
    k = text.find(" df-pruniv $a")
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
TT = "T."


QT_PAT = None


def QT(n):
    """The predecessor of the integer quarter of ` n ` , cut off at 0."""
    return (f"if ( ( |_ ` ( {n} / 4 ) ) <_ 1 , 0 , ( ( |_ ` ( {n} / 4 ) ) "
            f"- 1 ) )")


class Pf2(C.Pf):
    """Proof builder with rules for division by 4."""

    def _prim(self, ctx, v, t):
        if isinstance(t, tuple) and t[0] == "op" and t[2] == "mod" and \
                t[3] == "4":
            return self.use(ctx, "prtrmptmod4", [self.prim(ctx, v, t[1])],
                            x=v, A=R(t[1]))
        if isinstance(t, tuple) and t[0] == "fv" and t[1] == "|_" and \
                t[2][0] == "op" and t[2][2] == "/" and t[2][3] == "4":
            return self.use(ctx, "prtrmptfl4", [self.prim(ctx, v, t[2][1])],
                            x=v, A=R(t[2][1]))
        return super()._prim(ctx, v, t)

    def cong(self, ctx, t, repl):
        if isinstance(t, tuple) and t[0] == "op" and t[2] == "o." and \
                t not in repl:
            (a, A2), (b, B2) = self.cong(ctx, t[1], repl), \
                self.cong(ctx, t[3], repl)
            if a is None and b is None:
                return None, t
            new = ("op", A2, "o.", B2)
            f = imp(ctx, f"{R(t)} = {R(new)}")
            if a is None:
                return self.add("coeq2d", [b], f), new
            if b is None:
                return self.add("coeq1d", [a], f), new
            return self.add("coeq12d", [a, b], f), new
        return super().cong(ctx, t, repl)

    def nn0(self, ctx, t):
        t = C.T_(t)
        if isinstance(t, tuple) and t[0] == "if":
            m = re.fullmatch(r"if \( \( \|_ ` \( (.*) / 4 \) \) <_ 1 , 0 , "
                             r"\( \( \|_ ` \( (.*) / 4 \) \) - 1 \) \)",
                             R(t))
            if m and m.group(1) == m.group(2):
                n = self.get(ctx, f"{R(t)} e. NN0")
                if n:
                    return n
                N = m.group(1)
                return self.put(ctx, f"{R(t)} e. NN0", self.use(
                    ctx, "prtrqcl", [self.nn0(ctx, N)], N=N))
        return super().nn0(ctx, t)


Pf = Pf2


def LF(x):
    return f"( LamFn ` {x} )"


def simps(pf, K, parts):
    """Registers the conjuncts of a three part conjunction ` K ` ."""
    for k, v in zip(("1", "2", "3"), parts):
        pf.put(K, v, pf.add("simp" + k, [], imp(K, v)))


# ---------------------------------------------------------------------------
# Equality of partial recursive functions.
# ---------------------------------------------------------------------------
def AL2(F, G, n="n", y="y"):
    return f"A. {n} e. NN0 A. {y} ( {n} {F} {y} <-> {n} {G} {y} )"


def _prtrpreq():
    pf = Pf()
    AL = AL2("F", "G", "i", "j")
    K = f"( F e. PartRec /\\ G e. PartRec /\\ {AL} )"
    simps(pf, K, ["F e. PartRec", "G e. PartRec", AL])
    rels, nn = [], []
    for S in ("F", "G"):
        fu = pf.use(K, "partrecfun", [pf.need(K, f"{S} e. PartRec")], F=S)
        rl = pf.use(K, "funrel", [fu], A=S)
        rels.append(rl)
        pf.use(K, "partrecdmss", [pf.need(K, f"{S} e. PartRec")], F=S)
        Y = f"c {S} d"
        K1 = pf.ext(K, Y)
        d = pf.use(K1, "releldm", [pf.need(K1, f"Rel {S}"),
                                   pf.need(K1, Y)], R=S, A="c", B="d")
        d2 = pf.add("sseldd", [pf.need(K1, f"dom {S} C_ NN0"), d],
                    imp(K1, "c e. NN0"))
        nn.append(pf.add("ex", [d2], imp(K, imp(Y, "c e. NN0"))))
    K2 = pf.ext(K, "c e. NN0")
    Bn = "( i F j <-> i G j )"
    Bi = "( c F j <-> c G j )"
    B = "( c F d <-> c G d )"
    h4 = subst_bi(pf, "i", "c", f"A. j {Bn}")
    a0 = pf.use(K2, "rspcv", [pf.need(K2, "c e. NN0")], hyps=[h4], x="i",
                A="c", B="NN0", ph=f"A. j {Bn}", ps=f"A. j {Bi}")
    a = pf.add("mpd", [pf.need(K2, AL), a0], imp(K2, f"A. j {Bi}"))
    g3 = subst_bi(pf, "j", "d", Bi)
    b = pf.use(K2, "spvv", [a], hyps=[g3], x="j", y="d", ph=Bi, ps=B)
    c = pf.add("ex", [b], imp(K, imp("c e. NN0", B)))
    eq = pf.add("pm5.21ndd", [nn[0], nn[1], c], imp(K, B))
    concl = imp(K, "F = G")
    q = pf.add("eqbrrdv", [rels[0], rels[1], eq], concl)
    return T("prtrpreq",
             "Two partial recursive functions are equal if they have the "
             "same values at every nonnegative integer.",
             concl, done(pf, K, q, concl),
             dv=["$d c d i j F $.", "$d c d i j G $.", "$d c d i j $."])




# ---------------------------------------------------------------------------
# Composition with a function, as a relation.
# ---------------------------------------------------------------------------
def _prtrbrco():
    pf = Pf()
    K = "( Fun G /\\ X e. V )"
    pf.put(K, "Fun G", pf.add("simpl", [], imp(K, "Fun G")))
    pf.put(K, "X e. V", pf.add("simpr", [], imp(K, "X e. V")))
    vy = pf.a1i(K, pf.lem("vex", x="y"))
    b1 = pf.use(K, "brcog", [pf.need(K, "X e. V"), vy], A="X", B="y",
                V="V", W="_V", C="H", D="G", x="w")
    D = "X e. dom G"
    GX = "( G ` X )"
    b2 = pf.use(K, "funbrfv2b", [pf.need(K, "Fun G")], F="G", A="X", B="w")
    b3 = pf.add("anbi1d", [b2], imp(K, f"( ( X G w /\\ w H y ) <-> ( ( {D} "
                                    f"/\\ {GX} = w ) /\\ w H y ) )"))
    b4 = pf.add("exbidv", [b3], imp(K, f"( E. w ( X G w /\\ w H y ) <-> "
                                    f"E. w ( ( {D} /\\ {GX} = w ) /\\ w H y ) )"))
    e1 = pf.add("exbii", [pf.lem("anass", ph=D, ps=f"{GX} = w", ch="w H y")],
                f"( E. w ( ( {D} /\\ {GX} = w ) /\\ w H y ) <-> "
                f"E. w ( {D} /\\ ( {GX} = w /\\ w H y ) ) )")
    e2 = pf.lem("19.42v", x="w", ph=D, ps=f"( {GX} = w /\\ w H y )")
    e3 = pf.add("exbii", [pf.add("anbi1i", [pf.lem("eqcom", A=GX, B="w")],
                                 f"( ( {GX} = w /\\ w H y ) <-> ( w = {GX} "
                                 f"/\\ w H y ) )")],
                f"( E. w ( {GX} = w /\\ w H y ) <-> "
                f"E. w ( w = {GX} /\\ w H y ) )")
    e4 = pf.add("ceqsexv", [pf.lem("fvex", F="G", A="X"),
                            pf.lem("breq1", A="w", B=GX, R="H", C="y")],
                f"( E. w ( w = {GX} /\\ w H y ) <-> {GX} H y )")
    e5 = pf.add("bitri", [e3, e4], f"( E. w ( {GX} = w /\\ w H y ) <-> "
                f"{GX} H y )")
    e6 = pf.add("anbi2i", [e5], f"( ( {D} /\\ E. w ( {GX} = w /\\ w H y ) ) "
                f"<-> ( {D} /\\ {GX} H y ) )")
    e7 = pf.add("bitri", [e1, e2], f"( E. w ( ( {D} /\\ {GX} = w ) /\\ w H y "
                f") <-> ( {D} /\\ E. w ( {GX} = w /\\ w H y ) ) )")
    e8 = pf.add("bitri", [e7, e6], f"( E. w ( ( {D} /\\ {GX} = w ) /\\ w H y "
                f") <-> ( {D} /\\ {GX} H y ) )")
    c1 = pf.add("bitrd", [b1, b4], imp(K, f"( X ( H o. G ) y <-> E. w ( ( {D} "
                                       f"/\\ {GX} = w ) /\\ w H y ) )"))
    concl = imp(K, f"( X ( H o. G ) y <-> ( {D} /\\ {GX} H y ) )")
    q = pf.add("bitrdi", [c1, e8], concl)
    return T("prtrbrco",
             "A pair belongs to the composition of a class with a function "
             "exactly when the first component is in the domain of the "
             "function and the value there is related to the second "
             "component.", concl, done(pf, K, q, concl),
             dv=["$d w y G $.", "$d w y H $.", "$d w y X $.", "$d w V $."])


prtrbrco = _prtrbrco()

PM = "( NN0 ^pm NN0 )"


def _prtrrecbr0():
    pf = Pf()
    K = f"( ( F e. {PM} /\\ G e. {PM} ) /\\ A e. NN0 )"
    pf.put(K, f"F e. {PM}", pf.add("simpll", [], imp(K, f"F e. {PM}")))
    pf.put(K, f"G e. {PM}", pf.add("simplr", [], imp(K, f"G e. {PM}")))
    pf.put(K, "A e. NN0", pf.add("simpr", [], imp(K, "A e. NN0")))
    Rr = "( F prRec G )"
    X = "( A NCPair 0 )"
    fr = pf.lem("prrecfun", F="F", G="G")
    s1 = pf.add("ax-mp", [fr, pf.lem("funbrfv2b", F=Rr, A=X, B="Z")],
                f"( {X} {Rr} Z <-> ( {X} e. dom {Rr} /\\ ( {Rr} ` {X} ) = Z ) )")
    args = [pf.need(K, f"F e. {PM}"), pf.need(K, f"G e. {PM}"),
            pf.need(K, "A e. NN0")]
    s2 = pf.use(K, "prrecdm0", args, F="F", G="G", A="A")
    s3 = pf.use(K, "prrecfv0", args, F="F", G="G", A="A")
    s3b = pf.add("eqeq1d", [s3], imp(K, f"( ( {Rr} ` {X} ) = Z <-> "
                                     "( F ` A ) = Z )"))
    s4 = pf.add("anbi12d", [s2, s3b], imp(
        K, f"( ( {X} e. dom {Rr} /\\ ( {Rr} ` {X} ) = Z ) <-> "
        "( A e. dom F /\\ ( F ` A ) = Z ) )"))
    fF = pf.use(K, "pmfun", [pf.need(K, f"F e. {PM}")], F="F", A="NN0",
                B="NN0")
    s5 = pf.use(K, "funbrfv2b", [fF], F="F", A="A", B="Z")
    s6 = pf.add("bitrd", [pf.a1i(K, s1), s4], imp(
        K, f"( {X} {Rr} Z <-> ( A e. dom F /\\ ( F ` A ) = Z ) )"))
    concl = imp(K, f"( {X} {Rr} Z <-> A F Z )")
    q = pf.add("bitr4d", [s6, s5], concl)
    return T("prtrrecbr0",
             "The value of a function defined by primitive recursion of "
             "partial functions at ` ( A NCPair 0 ) ` , as a relation:  it "
             "is the value of ` F ` at ` A ` , and it is defined exactly "
             "when that is.", concl, done(pf, K, q, concl))


prtrrecbr0 = _prtrrecbr0()


def _prtrrecbrsuc():
    pf = Pf()
    CT = f"( ( F e. {PM} /\\ G e. {PM} ) /\\ ( A e. NN0 /\\ K e. NN0 ) )"
    for lab, f in (("simpll", f"F e. {PM}"), ("simplr", f"G e. {PM}"),
                   ("simprl", "A e. NN0"), ("simprr", "K e. NN0")):
        pf.put(CT, f, pf.add(lab, [], imp(CT, f)))
    Rr = "( F prRec G )"
    X = "( A NCPair K )"
    Y = "( A NCPair ( K + 1 ) )"
    V = f"( {Rr} ` {X} )"
    P = f"( A NCPair ( K NCPair {V} ) )"
    Pv = "( A NCPair ( K NCPair v ) )"
    fr = pf.lem("prrecfun", F="F", G="G")
    l1 = pf.add("ax-mp", [fr, pf.lem("funbrfv2b", F=Rr, A=Y, B="Z")],
                f"( {Y} {Rr} Z <-> ( {Y} e. dom {Rr} /\\ ( {Rr} ` {Y} ) = Z ) )")
    args = [pf.need(CT, f"F e. {PM}"), pf.need(CT, f"G e. {PM}"),
            pf.need(CT, "A e. NN0"), pf.need(CT, "K e. NN0")]
    l2 = pf.use(CT, "prrecdmsuc", args, F="F", G="G", A="A", K="K")
    l3 = pf.use(CT, "prrecfvsuc", args, F="F", G="G", A="A", K="K")
    l3b = pf.add("eqeq1d", [l3], imp(CT, f"( ( {Rr} ` {Y} ) = Z <-> "
                                     f"( G ` {P} ) = Z )"))
    Xd = f"{X} e. dom {Rr}"
    Pd = f"{P} e. dom G"
    GP = f"( G ` {P} ) = Z"
    l4 = pf.add("anbi12d", [l2, l3b], imp(
        CT, f"( ( {Y} e. dom {Rr} /\\ ( {Rr} ` {Y} ) = Z ) <-> "
        f"( ( {Xd} /\\ {Pd} ) /\\ {GP} ) )"))
    l5 = pf.lem("anass", ph=Xd, ps=Pd, ch=GP)
    fG = pf.use(CT, "pmfun", [pf.need(CT, f"G e. {PM}")], F="G", A="NN0",
                B="NN0")
    l6 = pf.use(CT, "funbrfv2b", [fG], F="G", A=P, B="Z")
    l7 = pf.add("anbi2d", [l6], imp(CT, f"( ( {Xd} /\\ {P} G Z ) <-> "
                                    f"( {Xd} /\\ ( {Pd} /\\ {GP} ) ) )"))
    MID = f"( {Xd} /\\ {P} G Z )"
    m1 = pf.add("bitrd", [pf.a1i(CT, l1), l4], imp(
        CT, f"( {Y} {Rr} Z <-> ( ( {Xd} /\\ {Pd} ) /\\ {GP} ) )"))
    m2 = pf.add("bitrdi", [m1, l5], imp(
        CT, f"( {Y} {Rr} Z <-> ( {Xd} /\\ ( {Pd} /\\ {GP} ) ) )"))
    m3 = pf.add("bitr4d", [m2, l7], imp(CT, f"( {Y} {Rr} Z <-> {MID} )"))
    # forward
    BODY = f"( {X} {Rr} v /\\ {Pv} G Z )"
    RHS = f"E. v e. NN0 {BODY}"
    C1 = pf.ext(CT, MID)
    xd = pf.add("simpld", [pf.need(C1, MID)], imp(C1, Xd))
    pgz = pf.add("simprd", [pf.need(C1, MID)], imp(C1, f"{P} G Z"))
    frr = pf.a1i(C1, fr)
    vr = pf.use(C1, "fvelrn", [frr, xd], F=Rr, A=X)
    vn = pf.add("sseldd", [pf.a1i(C1, pf.lem("prrecrnss", F="F", G="G")), vr],
                imp(C1, f"{V} e. NN0"))
    fb2 = pf.add("ax-mp", [fr, pf.lem("funfvbrb", F=Rr, A=X)],
                 f"( {Xd} <-> {X} {Rr} {V} )")
    xrv = pf.add("sylib", [xd, fb2], imp(C1, f"{X} {Rr} {V}"))
    bj = pf.add("jca", [xrv, pgz], imp(C1, f"( {X} {Rr} {V} /\\ {P} G Z )"))
    Xv = f"v = {V}"
    i1 = pf.add("id", [], imp(Xv, Xv))
    h1 = pf.add("breq2d", [i1], imp(Xv, f"( {X} {Rr} v <-> {X} {Rr} {V} )"))
    h2, _ = pf.cong(Xv, parse(Pv), {"v": (i1, V)})
    h3 = pf.add("breq1d", [h2], imp(Xv, f"( {Pv} G Z <-> {P} G Z )"))
    h4 = pf.add("anbi12d", [h1, h3], imp(Xv, f"( {BODY} <-> ( {X} {Rr} {V} "
                                         f"/\\ {P} G Z ) )"))
    fw = pf.use(C1, "rspcev", [vn, bj], hyps=[h4], x="v", A=V, B="NN0",
                ph=BODY, ps=f"( {X} {Rr} {V} /\\ {P} G Z )")
    fw2 = pf.add("ex", [fw], imp(CT, imp(MID, RHS)))
    # backward
    C2 = pf.ext(pf.ext(CT, "v e. NN0"), BODY)
    xrv2 = pf.add("simpld", [pf.need(C2, BODY)], imp(C2, f"{X} {Rr} v"))
    pv2 = pf.add("simprd", [pf.need(C2, BODY)], imp(C2, f"{Pv} G Z"))
    rel = pf.add("ax-mp", [fr, pf.lem("funrel", A=Rr)], f"Rel {Rr}")
    xd2 = pf.use(C2, "releldm", [pf.a1i(C2, rel), xrv2], R=Rr, A=X, B="v")
    fv2 = pf.add("ax-mp", [fr, pf.lem("funbrfv", F=Rr, A=X, B="v")],
                 imp(f"{X} {Rr} v", f"{V} = v"))
    vv = pf.add("syl", [xrv2, fv2], imp(C2, f"{V} = v"))
    pp, _ = pf.cong(C2, parse(P), {parse(V): (vv, "v")})
    pg = pf.add("breq1d", [pp], imp(C2, f"( {P} G Z <-> {Pv} G Z )"))
    pg2 = pf.add("mpbird", [pv2, pg], imp(C2, f"{P} G Z"))
    mid2 = pf.add("jca", [xd2, pg2], imp(C2, MID))
    bw = pf.add("ex", [mid2], imp(f"( {CT} /\\ v e. NN0 )", imp(BODY, MID)))
    bw2 = pf.add("rexlimdva", [bw], imp(CT, imp(RHS, MID)))
    m4 = pf.add("impbid", [fw2, bw2], imp(CT, f"( {MID} <-> {RHS} )"))
    concl = imp(CT, f"( {Y} {Rr} Z <-> {RHS} )")
    q = pf.add("bitrd", [m3, m4], concl)
    return T("prtrrecbrsuc",
             "The value of a function defined by primitive recursion of "
             "partial functions at ` ( A NCPair ( K + 1 ) ) ` , as a "
             "relation:  it is the value of ` G ` at the pair of ` A ` , "
             "` K ` and the value ` v ` at ` ( A NCPair K ) ` , and it is "
             "defined exactly when both are.", concl, done(pf, CT, q, concl),
             dv=["$d v A $.", "$d v F $.", "$d v G $.", "$d v K $.",
                 "$d v Z $."])


prtrrecbrsuc = _prtrrecbrsuc()


def regconj(pf, ctx, f, n):
    """Registers ` ( ctx -> f ) ` (step ` n ` ) and all its conjuncts."""
    f = norm(f)
    pf.put(ctx, f, n)
    r = C._top(f, ("/\\",))
    if not r:
        return
    parts = r[1]
    if len(parts) == 2:
        refs = ("simpld", "simprd")
    elif len(parts) == 3:
        refs = ("simp1d", "simp2d", "simp3d")
    else:
        return
    for ref, p in zip(refs, parts):
        regconj(pf, ctx, p, pf.add(ref, [n], imp(ctx, p)))


def hypctx(pf, ctx):
    """Registers ` ctx ` and its conjuncts as facts under ` ctx ` ."""
    regconj(pf, ctx, ctx, pf.add("id", [], imp(ctx, ctx)))


def subst_bi(pf, var, val, form, eqs=()):
    """Step ` ( var = val -> ( form <-> form[val/var] ) ) ` built by
    congruence through quantifiers, connectives and relations."""
    X = f"{var} = {val}"
    i = pf.add("id", [], imp(X, X))
    return _sbi(pf, X, i, var, val, norm(form))[0]


def _swap(s, var, val):
    return " ".join(val if t == var else t for t in s.split())


def _sbi(pf, X, i, var, val, f):
    """Returns (step or None, new formula)."""
    new = _swap(f, var, val)
    if new == f:
        return None, f
    tk = f.split()
    # quantifiers
    if tk[0] in ("A.", "E.") and tk[2] != "e.":
        s, b = _sbi(pf, X, i, var, val, " ".join(tk[2:]))
        ref = "albidv" if tk[0] == "A." else "exbidv"
        return pf.add(ref, [s], imp(X, f"( {f} <-> {new} )")), new
    if tk[0] in ("A.", "E.") and tk[2] == "e.":
        # A. x e. NN0 body, the class is a single token
        s, b = _sbi(pf, X, i, var, val, " ".join(tk[4:]))
        ref = "ralbidv" if tk[0] == "A." else "rexbidv"
        return pf.add(ref, [s], imp(X, f"( {f} <-> {new} )")), new
    for ops, refs in ((("<->",), "bibi12d"), (("->",), "imbi12d"),
                      (("/\\",), "anbi12d")):
        r = C._top(f, ops)
        if r and len(r[1]) == 2:
            a, b = r[1]
            sa, na = _sbi(pf, X, i, var, val, a)
            sb, nb = _sbi(pf, X, i, var, val, b)
            if sa is None:
                sa = pf.add("biidd", [], imp(X, f"( {a} <-> {a} )"))
            if sb is None:
                sb = pf.add("biidd", [], imp(X, f"( {b} <-> {b} )"))
            return pf.add(refs, [sa, sb], imp(X, f"( {f} <-> {new} )")), new
    r = C._top(f, ("/\\",))
    if r and len(r[1]) == 3:
        ss = []
        for a in r[1]:
            sa, na = _sbi(pf, X, i, var, val, a)
            if sa is None:
                sa = pf.add("biidd", [], imp(X, f"( {a} <-> {a} )"))
            ss.append(sa)
        return pf.add("3anbi123d", ss, imp(X, f"( {f} <-> {new} )")), new
    # a relation  A R B  or  A = B  or  A e. B
    # general binary relation with a class token in the middle
    a, rel, b = _relsplit(f)
    sa, na = pf.cong(X, parse(a), {var: (i, val)})
    sb, nb = pf.cong(X, parse(b), {var: (i, val)})
    sr = None
    if var in rel.split():
        sr, nr = pf.cong(X, parse(rel), {var: (i, val)})
    if sr is not None:
        raise ValueError("relation substitution not supported: " + f)
    ra, rb = R(na), R(nb)
    out = f"{ra} {rel} {rb}"
    if rel == "e.":
        refs = ("eleq1d", "eleq2d", "eleq12d")
    elif rel == "=":
        refs = ("eqeq1d", "eqeq2d", "eqeq12d")
    else:
        refs = ("breq1d", "breq2d", "breq12d")
    if sb is None:
        return pf.add(refs[0], [sa], imp(X, f"( {f} <-> {out} )")), out
    if sa is None:
        return pf.add(refs[1], [sb], imp(X, f"( {f} <-> {out} )")), out
    return pf.add(refs[2], [sa, sb], imp(X, f"( {f} <-> {out} )")), out


def _relsplit(f):
    """Splits ` A R B ` at top level into its three parts."""
    tk = f.split()
    parts, cur, depth = [], [], 0
    for t in tk:
        if t in ("(", "{"):
            depth += 1
        elif t in (")", "}"):
            depth -= 1
        cur.append(t)
        if depth == 0:
            parts.append(" ".join(cur))
            cur = []
    if len(parts) != 3:
        raise ValueError("cannot split relation: " + f)
    return parts


def _prtrrecsec():
    pf = Pf()
    R1 = "( F prRec G )"
    R2 = "( H prRec I )"
    HA = "A. w ( A F w <-> B H w )"
    PHI = ("( ( A NCPair ( t NCPair u ) ) G w <-> "
           "( B NCPair ( t NCPair u ) ) I w )")
    HB = f"A. t e. NN0 A. u e. NN0 A. w {PHI}"
    PH = (f"( ( ( F e. {PM} /\\ G e. {PM} ) /\\ ( H e. {PM} /\\ I e. {PM} ) )"
          f" /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( {HA} /\\ {HB} ) )")
    hypctx(pf, PH)

    def ps(k):
        return f"A. z ( ( A NCPair {k} ) {R1} z <-> ( B NCPair {k} ) {R2} z )"
    hs = [subst_bi(pf, "k", v, ps("k")) for v in
          ("0", "l", "( l + 1 )", "K")]
    # base
    b1 = pf.use(PH, "prtrrecbr0", [pf.need(PH, f"F e. {PM}"),
                pf.need(PH, f"G e. {PM}"), pf.need(PH, "A e. NN0")],
                F="F", G="G", A="A", Z="z")
    b2 = pf.use(PH, "prtrrecbr0", [pf.need(PH, f"H e. {PM}"),
                pf.need(PH, f"I e. {PM}"), pf.need(PH, "B e. NN0")],
                F="H", G="I", A="B", Z="z")
    hz = subst_bi(pf, "w", "z", "( A F w <-> B H w )")
    b3 = pf.use(PH, "spvv", [pf.need(PH, HA)], hyps=[hz], x="w", y="z",
                ph="( A F w <-> B H w )", ps="( A F z <-> B H z )")
    b4 = pf.add("bitrd", [b1, b3], imp(PH, f"( ( A NCPair 0 ) {R1} z <-> "
                                       "B H z )"))
    b5 = pf.add("bitr4d", [b4, b2], imp(PH, f"( ( A NCPair 0 ) {R1} z <-> "
                                        f"( B NCPair 0 ) {R2} z )"))
    base = pf.add("alrimiv", [b5], imp(PH, ps("0")))
    # step
    P0 = f"( {PH} /\\ l e. NN0 )"
    pf.parent[P0] = PH
    pf.put(P0, "l e. NN0", pf.add("simpr", [], imp(P0, "l e. NN0")))
    S = pf.ext(P0, ps("l"))
    S2 = pf.ext(S, "v e. NN0")
    c1h = subst_bi(pf, "z", "v", f"( ( A NCPair l ) {R1} z <-> "
                   f"( B NCPair l ) {R2} z )")
    c1 = pf.use(S2, "spvv", [pf.need(S2, ps("l"))], hyps=[c1h], x="z", y="v",
                ph=f"( ( A NCPair l ) {R1} z <-> ( B NCPair l ) {R2} z )",
                ps=f"( ( A NCPair l ) {R1} v <-> ( B NCPair l ) {R2} v )")
    U1 = f"A. u e. NN0 A. w {PHI}"
    U1l = _swap(U1, "t", "l")
    r1h = subst_bi(pf, "t", "l", U1)
    r1 = pf.use(S2, "rspcv", [pf.need(S2, "l e. NN0")], hyps=[r1h], x="t",
                A="l", B="NN0", ph=U1, ps=U1l)
    r1b = pf.add("mpd", [pf.need(S2, HB), r1], imp(S2, U1l))
    W1 = _swap(f"A. w {PHI}", "t", "l")
    W1v = _swap(W1, "u", "v")
    r2h = subst_bi(pf, "u", "v", W1)
    r2 = pf.use(S2, "rspcv", [pf.need(S2, "v e. NN0")], hyps=[r2h], x="u",
                A="v", B="NN0", ph=W1, ps=W1v)
    r2b = pf.add("mpd", [r1b, r2], imp(S2, W1v))
    PW = _swap(_swap(PHI, "t", "l"), "u", "v")
    PZ = _swap(PW, "w", "z")
    r3h = subst_bi(pf, "w", "z", PW)
    r3 = pf.use(S2, "spvv", [r2b], hyps=[r3h], x="w", y="z", ph=PW, ps=PZ)
    BA = f"( ( A NCPair l ) {R1} v /\\ ( A NCPair ( l NCPair v ) ) G z )"
    BB = f"( ( B NCPair l ) {R2} v /\\ ( B NCPair ( l NCPair v ) ) I z )"
    c3 = pf.add("anbi12d", [c1, r3], imp(S2, f"( {BA} <-> {BB} )"))
    c4 = pf.add("rexbidva", [c3], imp(S, f"( E. v e. NN0 {BA} <-> "
                                      f"E. v e. NN0 {BB} )"))
    t1 = pf.use(S, "prtrrecbrsuc", [pf.need(S, f"F e. {PM}"),
                pf.need(S, f"G e. {PM}"), pf.need(S, "A e. NN0"),
                pf.need(S, "l e. NN0")], F="F", G="G", A="A", K="l", Z="z")
    t2 = pf.use(S, "prtrrecbrsuc", [pf.need(S, f"H e. {PM}"),
                pf.need(S, f"I e. {PM}"), pf.need(S, "B e. NN0"),
                pf.need(S, "l e. NN0")], F="H", G="I", A="B", K="l", Z="z")
    BODY = (f"( ( A NCPair ( l + 1 ) ) {R1} z <-> "
            f"( B NCPair ( l + 1 ) ) {R2} z )")
    t3 = pf.add("bitrd", [t1, c4], imp(S, f"( ( A NCPair ( l + 1 ) ) {R1} z "
                                      f"<-> E. v e. NN0 {BB} )"))
    t4 = pf.add("bitr4d", [t3, t2], imp(S, BODY))
    t5 = pf.add("ex", [t4], imp(P0, imp(ps("l"), BODY)))
    t6 = pf.add("alrimd", [pf.lem("nfv", x="z", ph=P0),
                           pf.lem("nfa1", x="z", ph=_inner(ps("l"))), t5],
                imp(P0, imp(ps("l"), ps("( l + 1 )"))))
    step = pf.add("imp", [t6], imp(S, ps("( l + 1 )")))
    concl = imp(f"( {PH} /\\ K e. NN0 )", ps("K"))
    q = pf.add("nn0indd", hs + [base, step], concl)
    return T("prtrrecsec",
             "Primitive recursion of partial functions depends only on the "
             "sections of its arguments:  if ` F ` at ` A ` agrees with "
             "` H ` at ` B ` , and ` G ` at ` ( A NCPair n ) ` agrees with "
             "` I ` at ` ( B NCPair n ) ` for every ` n ` , then "
             "` ( F prRec G ) ` at ` ( A NCPair K ) ` agrees with "
             "` ( H prRec I ) ` at ` ( B NCPair K ) ` .", concl,
             done(pf, f"( {PH} /\\ K e. NN0 )", q, concl),
             dv=["$d k l t u v w z A $.", "$d k l t u v w z B $.",
                 "$d k l t u v w z F $.", "$d k l t u v w z G $.",
                 "$d k l t u v w z H $.", "$d k l t u v w z I $.",
                 "$d k l t u v w z K $.", "$d k l t u v w z $."])


def _inner(f):
    """The body of ` A. z body ` ."""
    tk = f.split()
    assert tk[0] == "A."
    return " ".join(tk[2:])


prtrrecsec = _prtrrecsec()
prtrpreq = _prtrpreq()


# ---------------------------------------------------------------------------
# The parameter theorem for an arbitrary partial recursive function.
# ---------------------------------------------------------------------------
def PHIS(e="e", a="a", n="n", y="y"):
    return (f"( ( ( s ` ( {e} NCPair {a} ) ) NCPair {n} ) U {y} <-> "
            f"( {e} NCPair ( {a} NCPair {n} ) ) U {y} )")


PHI = f"A. e e. NN0 A. a e. NN0 A. n e. NN0 A. y {PHIS()}"


def phi_at(pf, ctx, phistep, e, a, n, y):
    """From ` ( ctx -> PHI ) ` the step ` ( ctx -> PHIS(e,a,n,y) ) ` ."""
    cur = phistep
    body = PHI
    for var, val in (("e", e), ("a", a), ("n", n)):
        tk = body.split()
        inner = " ".join(tk[4:])
        new = _swap(inner, var, val)
        h = subst_bi(pf, var, val, inner)
        r = pf.use(ctx, "rspcv", [pf.nn0(ctx, val)], hyps=[h], x=var, A=val,
                   B="NN0", ph=inner, ps=new)
        cur = pf.add("mpd", [cur, r], imp(ctx, new))
        body = new
    inner = " ".join(body.split()[2:])
    new = _swap(inner, "y", y)
    h = subst_bi(pf, "y", y, inner)
    return pf.use(ctx, "spvv", [cur], hyps=[h], x="y", y=y, ph=inner, ps=new)


def fvmpt(pf, ctx, v, body, arg, mp=None):
    """Step ` ( ctx -> ( ( v e. NN0 |-> body ) ` arg ) = body[arg] ) ` ."""
    mp = mp or f"( {v} e. NN0 |-> {body} )"
    Xr = f"{v} = {arg}"
    i = pf.add("id", [], imp(Xr, Xr))
    h, b2 = pf.cong(Xr, parse(body), {v: (i, parse(arg) if " " in arg
                                          else arg)})
    if h is None:
        raise ValueError("no substitution in " + body)
    return pf.add("fvmptd3", [pf.add("eqid", [], f"{mp} = {mp}"), h,
                              pf.nn0(ctx, arg), sethood(pf, ctx, b2)],
                  imp(ctx, f"( {mp} ` {arg} ) = {R(b2)}")), R(b2)


def sethood(pf, ctx, t):
    """Step ` ( ctx -> t e. _V ) ` for an operation value or a function
    value, else ` ( ctx -> t e. NN0 ) ` ."""
    if isinstance(t, tuple) and t[0] == "op" and isinstance(t[2], str):
        return pf.a1i(ctx, pf.lem("ovex", A=R(t[1]), F=t[2], B=R(t[3])))
    if isinstance(t, tuple) and t[0] == "fv":
        return pf.a1i(ctx, pf.lem("fvex", F=R(t[1]), A=R(t[2])))
    return pf.nn0(ctx, t)


def _prtrcomb():
    pf = Pf(hyps=[("u", UD)])
    H1 = "W e. PartRec"
    H2 = "( x e. NN0 -> G e. PartRec )"
    H3 = "( ( x e. NN0 /\\ i e. NN0 ) -> ( ( x NCPair i ) W j <-> i G j ) )"
    hy = [("u", UD), ("w", H1), ("g", H2), ("h", H3)]
    pf = Pf(hyps=hy)
    l1 = pf.add("eleq2i", [pf.lem("lamdefeq")],
                "( W e. LamDef <-> W e. PartRec )")
    wl = pf.add("mpbir", ["w", l1], "W e. LamDef")
    EQW = "W = ( LamFn ` w )"
    wv = pf.add("mpbi", [wl, pf.lem("ellamdef", F="W", t="w")],
                f"E. w e. NN0 {EQW}")
    Q1 = pf.ext(pf.ext(TT, "w e. NN0"), EQW)
    sm = pf.add("univsmn", ["u"], f"E. s e. PrimRec {PHI}")
    Q2 = pf.ext(pf.ext(Q1, "s e. PrimRec"), PHI)
    pf.put(Q2, "s : NN0 --> NN0", pf.use(Q2, "primrecf", [pf.need(
        Q2, "s e. PrimRec")], F="s"))
    KK = "( d e. NN0 |-> ( s ` ( w NCPair d ) ) )"
    kp = pf.prim(Q2, "d", "( s ` ( w NCPair d ) )")
    pf.put(Q2, f"{KK} : NN0 --> NN0", pf.use(Q2, "primrecf", [kp], F=KK))
    Q3 = pf.ext(Q2, "x e. NN0")
    Q4 = pf.ext(Q3, "i e. NN0")
    E = "( s ` ( w NCPair x ) )"
    KX = f"( {KK} ` x )"
    kx, _ = fvmpt(pf, Q3, "d", "( s ` ( w NCPair d ) )", "x")
    c1 = pf.use(Q4, "univbr", [pf.nn0(Q4, KX), pf.nn0(Q4, "i")], hyps=["u"],
                E=KX, N="i", M="j")
    c2a = pf.add("oveq1d", [pf.get(Q4, f"{KX} = {E}") or
                            pf.add("adantr", [kx], imp(Q4, f"{KX} = {E}"))],
                 imp(Q4, f"( {KX} NCPair i ) = ( {E} NCPair i )"))
    c2 = pf.add("breq1d", [c2a], imp(Q4, f"( ( {KX} NCPair i ) U j <-> "
                                     f"( {E} NCPair i ) U j )"))
    c3 = phi_at(pf, Q4, pf.need(Q4, PHI), "w", "x", "i", "j")
    c4 = pf.use(Q4, "univbr", [pf.nn0(Q4, "w"), pf.nn0(Q4, "( x NCPair i )")],
                hyps=["u"], E="w", N="( x NCPair i )", M="j")
    c5 = pf.add("breqd", [pf.need(Q4, EQW)], imp(
        Q4, "( ( x NCPair i ) W j <-> ( x NCPair i ) ( LamFn ` w ) j )"))
    xi = pf.add("jca", [pf.need(Q4, "x e. NN0"), pf.need(Q4, "i e. NN0")],
                imp(Q4, "( x e. NN0 /\\ i e. NN0 )"))
    c6 = pf.add("syl", [xi, "h"], imp(Q4, "( ( x NCPair i ) W j <-> i G j )"))
    LK = f"( LamFn ` {KX} )"
    t1 = pf.add("bitr3d", [c1, c2], imp(Q4, f"( i {LK} j <-> "
                                        f"( {E} NCPair i ) U j )"))
    t2 = pf.add("bitrd", [t1, c3], imp(Q4, f"( i {LK} j <-> "
                                       "( w NCPair ( x NCPair i ) ) U j )"))
    t3 = pf.add("bitrd", [t2, c4], imp(Q4, f"( i {LK} j <-> "
                                       "( x NCPair i ) ( LamFn ` w ) j )"))
    t4 = pf.add("bitr4d", [t3, c5], imp(Q4, f"( i {LK} j <-> "
                                        "( x NCPair i ) W j )"))
    t5 = pf.add("bitrd", [t4, c6], imp(Q4, f"( i {LK} j <-> i G j )"))
    a1 = pf.add("alrimiv", [t5], imp(Q4, f"A. j ( i {LK} j <-> i G j )"))
    AL = f"A. i e. NN0 A. j ( i {LK} j <-> i G j )"
    a2 = pf.add("ralrimiva", [a1], imp(Q3, AL))
    lp = pf.use(Q3, "lamfnpartrec", [pf.nn0(Q3, KX)], T=KX)
    gp = pf.add("syl", [pf.need(Q3, "x e. NN0"), "g"], imp(Q3, "G e. PartRec"))
    eq = pf.use(Q3, "prtrpreq", [lp, gp, a2], F=LK, G="G")
    GOAL = "A. x e. NN0 ( LamFn ` ( k ` x ) ) = G"
    GK = f"A. x e. NN0 {LK} = G"
    al = pf.add("ralrimiva", [eq], imp(Q2, GK))
    hk = subst_bi(pf, "k", KK, GOAL)
    g = pf.use(Q2, "rspcev", [kp, al], hyps=[hk], x="k", A=KK, B="PrimRec",
               ph=GOAL, ps=GK)
    EG = f"E. k e. PrimRec {GOAL}"
    z1 = pf.add("r19.29a", [g, pf.a1i(Q1, sm)], imp(Q1, EG))
    z2 = pf.add("r19.29a", [z1, pf.a1i(TT, wv)], imp(TT, EG))
    q = pf.add("mptru", [z2], EG)
    return T("prtrcomb",
             UTXT + "  The parameter theorem for an arbitrary partial "
             "recursive function ` W ` of two arguments:  if for every "
             "` x ` the section of ` W ` at ` x ` is the partial recursive "
             "function ` G ` , then a primitive recursive function ` k ` "
             "maps every ` x ` to a lambda term for ` G ` .  By ~ univsmn .",
             EG, done(pf, TT, q, EG), hyps=hy,
             dv=["$d a d e i j k n s w x y W $.",
                 "$d a d e i j k n s w y G $.",
                 "$d a d e i j k n s w x y U $.",
                 "$d m p a d e i j k n s w x y $."])


prtrcomb = _prtrcomb()


# ---------------------------------------------------------------------------
# Helpers for mappings built from the pairing functions.
# ---------------------------------------------------------------------------
def MP(body):
    return f"( r e. NN0 |-> {body} )"


class MapF:
    """Facts for the mapping ` ( var e. NN0 |-> body ) ` , closed when
    ` ctx ` is None and under ` ctx ` otherwise."""

    def __init__(self, pf, body, ctx=None, var="r"):
        self.body, self.ctx, self.var = body, ctx, var
        D = self.D = f"( {var} e. NN0 |-> {body} )"
        if ctx is None:
            p = pf.prim(TT, var, body)
            self.prim = pf.add("mptru", [p], f"{D} e. PrimRec")
            self.f = pf.add("ax-mp", [self.prim, pf.lem("primrecf", F=D)],
                            f"{D} : NN0 --> NN0")
            si = pf.add("sseli", [pf.lem("primrecsspartrec")],
                        imp(f"{D} e. PrimRec", f"{D} e. PartRec"))
            self.pr = pf.add("ax-mp", [self.prim, si], f"{D} e. PartRec")
            self.fun = pf.add("ax-mp", [self.f, pf.lem(
                "ffun", F=D, A="NN0", B="NN0")], f"Fun {D}")
            self.dm = pf.add("ax-mp", [self.f, pf.lem(
                "fdm", F=D, A="NN0", B="NN0")], f"dom {D} = NN0")
        else:
            self.prim = pf.prim(ctx, var, body)
            self.f = pf.put(ctx, f"{D} : NN0 --> NN0", pf.use(
                ctx, "primrecf", [self.prim], F=D))
            si = pf.add("sseli", [pf.lem("primrecsspartrec")],
                        imp(f"{D} e. PrimRec", f"{D} e. PartRec"))
            self.pr = pf.put(ctx, f"{D} e. PartRec", pf.add(
                "syl", [self.prim, si], imp(ctx, f"{D} e. PartRec")))
            self.fun = pf.put(ctx, f"Fun {D}", pf.use(
                ctx, "ffun", [self.f], F=D, A="NN0", B="NN0"))
            self.dm = pf.put(ctx, f"dom {D} = NN0", pf.use(
                ctx, "fdm", [self.f], F=D, A="NN0", B="NN0"))

    def at(self, pf, ctx, which):
        n = getattr(self, which)
        if self.ctx is None:
            return pf.a1i(ctx, n)
        f = C.split_imp(pf.F[n])[1]
        return pf.need(ctx, f)


def _reducible(t):
    return (isinstance(t, tuple) and t[0] == "fv" and t[1] in ("NC1st",
            "NC2nd") and isinstance(t[2], tuple) and t[2][0] == "op" and
            t[2][2] == "NCPair")


def _occ(t, out):
    """Collects innermost reducible subterms."""
    if isinstance(t, str):
        return False
    found = False
    for x in t[1:]:
        if not isinstance(x, str):
            found = _occ(x, out) or found
    if not found and _reducible(t):
        out.append(t)
        return True
    return found


def simp_pairs(pf, ctx, t):
    """Step ` ( ctx -> t = t' ) ` removing ` NC1st ` and ` NC2nd ` of
    explicit pairs, or (None, t)."""
    t = C.T_(t)
    steps = []
    while True:
        occ = []
        _occ(t, occ)
        if not occ:
            break
        repl = {}
        for o in occ:
            a, b = o[2][1], o[2][3]
            lab = "nc1stpair" if o[1] == "NC1st" else "nc2ndpair"
            s = pf.use(ctx, lab, [pf.nn0(ctx, a), pf.nn0(ctx, b)], A=R(a),
                       B=R(b))
            repl[o] = (s, a if o[1] == "NC1st" else b)
        s, t = pf.cong(ctx, t, repl)
        steps.append(s)
    if not steps:
        return None, t
    if len(steps) == 1:
        return steps[0], t
    return pf.trans(ctx, steps), t


def fvval(pf, ctx, mf, X):
    """Step ` ( ctx -> ( D ` X ) = v ) ` with ` v ` simplified."""
    s1, v = fvmpt(pf, ctx, mf.var, mf.body, X, mp=mf.D)
    s2, v2 = simp_pairs(pf, ctx, v)
    if s2 is None:
        return s1, v
    return pf.trans(ctx, [s1, s2]), R(v2)


def brmpt(pf, ctx, H, mf, X, z):
    """Step ` ( ctx -> ( X ( H o. D ) z <-> v H z ) ) ` ."""
    D = mf.D
    b1 = pf.use(ctx, "prtrbrco", [mf.at(pf, ctx, "fun"), pf.nn0(ctx, X)],
                G=D, X=X, V="NN0", H=H, y=z)
    xd = pf.add("eleqtrrd", [pf.nn0(ctx, X), mf.at(pf, ctx, "dm")],
                imp(ctx, f"{X} e. dom {D}"))
    DX = f"( {D} ` {X} )"
    b2 = pf.add("biantrurd", [xd], imp(ctx, f"( {DX} {H} {z} <-> ( {X} e. "
                                       f"dom {D} /\\ {DX} {H} {z} ) )"))
    b3 = pf.add("bitr4d", [b1, b2], imp(ctx, f"( {X} ( {H} o. {D} ) {z} <-> "
                                        f"{DX} {H} {z} )"))
    e, v = fvval(pf, ctx, mf, X)
    b4 = pf.add("breq1d", [e], imp(ctx, f"( {DX} {H} {z} <-> {v} {H} {z} )"))
    return pf.add("bitrd", [b3, b4], imp(ctx, f"( {X} ( {H} o. {D} ) {z} <-> "
                                         f"{v} {H} {z} )")), v


def ucofv(pf, ctx, mf, X):
    """Step ` ( ctx -> ( ( U o. D ) ` X ) = ( ( LamFn ` e ) ` n ) ) ` when
    the value of ` D ` at ` X ` simplifies to ` ( e NCPair n ) ` ."""
    D = mf.D
    a = pf.use(ctx, "fvco3", [pf.a1i(ctx, mf.f), pf.nn0(ctx, X)], G=D,
               A="NN0", B="NN0", C=X, F="U")
    e, v = fvval(pf, ctx, mf, X)
    b = pf.add("fveq2d", [e], imp(ctx, f"( U ` ( {D} ` {X} ) ) = "
                                  f"( U ` {v} )"))
    t = parse(v)
    assert t[0] == "op" and t[2] == "NCPair"
    E, N = R(t[1]), R(t[3])
    c = pf.use(ctx, "univfv", [pf.nn0(ctx, E), pf.nn0(ctx, N)], hyps=["u"],
               E=E, N=N)
    return pf.trans(ctx, [a, b, c]), E, N


def ucodm(pf, ctx, mf, X):
    """Step ` ( ctx -> ( X e. dom ( U o. D ) <-> n e. dom ( LamFn ` e ) ) ) `
    when the value of ` D ` at ` X ` simplifies to ` ( e NCPair n ) ` ."""
    D = mf.D
    xd = pf.add("eleqtrrd", [pf.nn0(ctx, X), pf.a1i(ctx, mf.dm)],
                imp(ctx, f"{X} e. dom {D}"))
    a = pf.use(ctx, "dmfco", [pf.a1i(ctx, mf.fun), xd], G=D, A=X, F="U")
    e, v = fvval(pf, ctx, mf, X)
    b = pf.add("eleq1d", [e], imp(ctx, f"( ( {D} ` {X} ) e. dom U <-> "
                                  f"{v} e. dom U )"))
    t = parse(v)
    E, N = R(t[1]), R(t[3])
    c = pf.use(ctx, "univdm", [pf.nn0(ctx, E), pf.nn0(ctx, N)], hyps=["u"],
               E=E, N=N)
    d = pf.add("bitrd", [a, b], imp(ctx, f"( {X} e. dom ( U o. {D} ) <-> "
                                    f"{v} e. dom U )"))
    return pf.add("bitrd", [d, c], imp(ctx, f"( {X} e. dom ( U o. {D} ) <-> "
                                       f"{N} e. dom ( LamFn ` {E} ) )"))


def uco_pr(pf, mf):
    """Closed step ` ( U o. D ) e. PartRec ` ."""
    up = pf.add("univpartrec", ["u"], "U e. PartRec")
    return pf.add("mp2an", [up, mf.pr, pf.lem("partrecco", F="U", G=mf.D)],
                  f"( U o. {mf.D} ) e. PartRec")


KX = "( x e. NN0 /\\ i e. NN0 )"
XI = "( x NCPair i )"
LA = "( LamFn ` ( NC1st ` x ) )"
LB = "( LamFn ` ( NC2nd ` x ) )"
CDV = ["$d m p r x $.", "$d m p r i $.", "$d m p r j $.", "$d r U $.",
       "$d i j r x $.", "$d i j x U $."]


def kctx(pf):
    pf.put(KX, "x e. NN0", pf.add("simpl", [], imp(KX, "x e. NN0")))
    pf.put(KX, "i e. NN0", pf.add("simpr", [], imp(KX, "i e. NN0")))
    return KX


B_A1 = "( NC1st ` ( NC1st ` r ) )"
B_D1 = "( ( NC1st ` ( NC1st ` r ) ) NCPair ( NC2nd ` r ) )"
B_D2 = "( ( NC2nd ` ( NC1st ` r ) ) NCPair ( NC2nd ` r ) )"
PPC = f"( {MP(B_A1)} prPair ( U o. {MP(B_D2)} ) )"
WC = f"( U o. {PPC} )"
GC = f"( {LA} o. {LB} )"
WP = f"( ( U o. {MP(B_D1)} ) prPair ( U o. {MP(B_D2)} ) )"
GP = f"( {LA} prPair {LB} )"


def _prtrcobr():
    pf = Pf(hyps=[("u", UD)])
    K = kctx(pf)
    a1 = MapF(pf, B_A1)
    d1 = MapF(pf, B_D2)
    A1, D1 = a1.D, d1.D
    UD1 = f"( U o. {D1} )"
    ud1p = uco_pr(pf, d1)
    a1v = pf.add("elexi", [a1.prim], f"{A1} e. _V")
    ud1v = pf.add("elexi", [ud1p], f"{UD1} e. _V")
    DM = f"( dom {A1} i^i dom {UD1} )"
    pfn = pf.add("mp2an", [a1v, ud1v, pf.lem("prpairfn", F=A1, G=UD1, V="_V",
                                              W="_V")], f"{PPC} Fn {DM}")
    pfun = pf.add("ax-mp", [pfn, pf.lem("fnfun", F=PPC, A=DM)], f"Fun {PPC}")
    pdm = pf.add("ax-mp", [pfn, pf.lem("fndm", F=PPC, A=DM)],
                 f"dom {PPC} = {DM}")
    X = XI
    x1 = pf.use(K, "prtrbrco", [pf.a1i(K, pfun), pf.nn0(K, X)], G=PPC, X=X,
                V="NN0", H="U", y="j")
    XdP = f"{X} e. dom {PPC}"
    XdA = f"{X} e. dom {A1}"
    XdU = f"{X} e. dom {UD1}"
    e1 = pf.add("eleq2i", [pdm], f"( {XdP} <-> {X} e. {DM} )")
    e2 = pf.lem("elin", A=X, B=f"dom {A1}", C=f"dom {UD1}")
    da = pf.add("bitri", [e1, e2], f"( {XdP} <-> ( {XdA} /\\ {XdU} ) )")
    xa = pf.add("eleqtrrd", [pf.nn0(K, X), pf.a1i(K, a1.dm)], imp(K, XdA))
    e3 = pf.add("biantrurd", [xa], imp(K, f"( {XdU} <-> ( {XdA} /\\ {XdU} ) )"))
    db = pf.add("bitr4d", [pf.a1i(K, da), e3], imp(K, f"( {XdP} <-> {XdU} )"))
    dc = ucodm(pf, K, d1, X)
    IB = f"i e. dom {LB}"
    dfin = pf.add("bitrd", [db, dc], imp(K, f"( {XdP} <-> {IB} )"))
    K1 = pf.ext(K, XdP)
    xdm = pf.add("eleqtrd", [pf.need(K1, XdP), pf.a1i(K1, pdm)],
                 imp(K1, f"{X} e. {DM}"))
    pv = pf.use(K1, "prpairfv", [pf.a1i(K1, a1v), pf.a1i(K1, ud1v), xdm],
                F=A1, G=UD1, V="_V", W="_V", N=X)
    av, aval = fvval(pf, K1, a1, X)
    uv, E, N = ucofv(pf, K1, d1, X)
    V = f"( {LB} ` i )"
    pv2 = pf.add("oveq12d", [av, uv], imp(K1, f"( ( {A1} ` {X} ) NCPair "
                                          f"( {UD1} ` {X} ) ) = ( {aval} "
                                          f"NCPair {V} )"))
    pv3 = pf.add("eqtrd", [pv, pv2], imp(K1, f"( {PPC} ` {X} ) = ( {aval} "
                                         f"NCPair {V} )"))
    br1 = pf.add("breq1d", [pv3], imp(K1, f"( ( {PPC} ` {X} ) U j <-> "
                                      f"( {aval} NCPair {V} ) U j )"))
    idm = pf.add("mpbid", [pf.need(K1, XdP), pf.add("adantr", [dfin], imp(
        K1, f"( {XdP} <-> {IB} )"))], imp(K1, IB))
    lbp = pf.use(K1, "lamfnpartrec", [pf.nn0(K1, "( NC2nd ` x )")],
                 T="( NC2nd ` x )")
    vn = pf.use(K1, "partrecfvcl", [lbp, idm], F=LB, N="i")
    pf.put(K1, f"{V} e. NN0", vn)
    br2 = pf.use(K1, "univbr", [pf.nn0(K1, aval), vn], hyps=["u"], E=aval,
                 N=V, M="j")
    val = pf.add("bitrd", [br1, br2], imp(K1, f"( ( {PPC} ` {X} ) U j <-> "
                                          f"{V} {LA} j )"))
    m1 = pf.add("pm5.32da", [val], imp(K, f"( ( {XdP} /\\ ( {PPC} ` {X} ) U j"
                                       f" ) <-> ( {XdP} /\\ {V} {LA} j ) )"))
    m2 = pf.add("anbi1d", [dfin], imp(K, f"( ( {XdP} /\\ {V} {LA} j ) <-> "
                                      f"( {IB} /\\ {V} {LA} j ) )"))
    lbf = pf.use(K, "lamfnfun", [pf.nn0(K, "( NC2nd ` x )")],
                 T="( NC2nd ` x )")
    rhs = pf.use(K, "prtrbrco", [lbf, pf.nn0(K, "i")], G=LB, X="i", V="NN0",
                 H=LA, y="j")
    t1 = pf.add("bitrd", [x1, m1], imp(K, f"( {X} {WC} j <-> ( {XdP} /\\ "
                                       f"{V} {LA} j ) )"))
    t2 = pf.add("bitrd", [t1, m2], imp(K, f"( {X} {WC} j <-> ( {IB} /\\ "
                                       f"{V} {LA} j ) )"))
    concl = imp(K, f"( {X} {WC} j <-> i {GC} j )")
    q = pf.add("bitr4d", [t2, rhs], concl)
    return T("prtrcobr",
             UTXT + "  Lemma for ~ prtrco :  a partial recursive function "
             "of ` ( x NCPair i ) ` whose value is the value of the "
             "composition of the functions of the lambda terms "
             "` ( NC1st `` x ) ` and ` ( NC2nd `` x ) ` at ` i ` .", concl,
             done(pf, K, q, concl), hyps=[("u", UD)], dv=CDV)


prtrcobr = _prtrcobr()


def _prtrpabr():
    pf = Pf(hyps=[("u", UD)])
    K = kctx(pf)
    d1 = MapF(pf, B_D1)
    d2 = MapF(pf, B_D2)
    U1, U2 = f"( U o. {d1.D} )", f"( U o. {d2.D} )"
    v1 = pf.add("elexi", [uco_pr(pf, d1)], f"{U1} e. _V")
    v2 = pf.add("elexi", [uco_pr(pf, d2)], f"{U2} e. _V")
    X = XI
    l1 = pf.add("mp2an", [v1, v2, pf.lem("klnfbrprpair", F=U1, G=U2, V="_V",
                                         W="_V", A=X, B="j")],
                f"( {X} {WP} j <-> ( {X} e. ( dom {U1} i^i dom {U2} ) /\\ "
                f"( ( {U1} ` {X} ) NCPair ( {U2} ` {X} ) ) = j ) )")
    fa = pf.lem("fvex", F="LamFn", A="( NC1st ` x )")
    fb = pf.lem("fvex", F="LamFn", A="( NC2nd ` x )")
    r1 = pf.add("mp2an", [fa, fb, pf.lem("klnfbrprpair", F=LA, G=LB, V="_V",
                                         W="_V", A="i", B="j")],
                f"( i {GP} j <-> ( i e. ( dom {LA} i^i dom {LB} ) /\\ "
                f"( ( {LA} ` i ) NCPair ( {LB} ` i ) ) = j ) )")
    da = ucodm(pf, K, d1, X)
    db = ucodm(pf, K, d2, X)
    dab = pf.add("anbi12d", [da, db], imp(
        K, f"( ( {X} e. dom {U1} /\\ {X} e. dom {U2} ) <-> "
        f"( i e. dom {LA} /\\ i e. dom {LB} ) )"))
    e1 = pf.lem("elin", A=X, B=f"dom {U1}", C=f"dom {U2}")
    e2 = pf.lem("elin", A="i", B=f"dom {LA}", C=f"dom {LB}")
    dd = pf.add("bitrid", [e1, dab], imp(
        K, f"( {X} e. ( dom {U1} i^i dom {U2} ) <-> ( i e. dom {LA} /\\ "
        f"i e. dom {LB} ) )"))
    dd2 = pf.add("bitr4di", [dd, e2], imp(
        K, f"( {X} e. ( dom {U1} i^i dom {U2} ) <-> "
        f"i e. ( dom {LA} i^i dom {LB} ) )"))
    fa1, _, _ = ucofv(pf, K, d1, X)
    fb1, _, _ = ucofv(pf, K, d2, X)
    vv = pf.add("oveq12d", [fa1, fb1], imp(
        K, f"( ( {U1} ` {X} ) NCPair ( {U2} ` {X} ) ) = "
        f"( ( {LA} ` i ) NCPair ( {LB} ` i ) )"))
    vv2 = pf.add("eqeq1d", [vv], imp(
        K, f"( ( ( {U1} ` {X} ) NCPair ( {U2} ` {X} ) ) = j <-> "
        f"( ( {LA} ` i ) NCPair ( {LB} ` i ) ) = j )"))
    m = pf.add("anbi12d", [dd2, vv2], imp(
        K, f"( ( {X} e. ( dom {U1} i^i dom {U2} ) /\\ "
        f"( ( {U1} ` {X} ) NCPair ( {U2} ` {X} ) ) = j ) <-> "
        f"( i e. ( dom {LA} i^i dom {LB} ) /\\ "
        f"( ( {LA} ` i ) NCPair ( {LB} ` i ) ) = j ) )"))
    m2 = pf.add("bitrid", [l1, m], imp(
        K, f"( {X} {WP} j <-> ( i e. ( dom {LA} i^i dom {LB} ) /\\ "
        f"( ( {LA} ` i ) NCPair ( {LB} ` i ) ) = j ) )"))
    concl = imp(K, f"( {X} {WP} j <-> i {GP} j )")
    q = pf.add("bitr4di", [m2, r1], concl)
    return T("prtrpabr",
             UTXT + "  Lemma for ~ prtrpa :  a partial recursive function "
             "of ` ( x NCPair i ) ` whose value is the value of the pairing "
             "of the functions of the lambda terms ` ( NC1st `` x ) ` and "
             "` ( NC2nd `` x ) ` at ` i ` .", concl, done(pf, K, q, concl),
             hyps=[("u", UD)], dv=CDV)


prtrpabr = _prtrpabr()


def _prtrminbr():
    pf = Pf()
    OPB = ("( ( x e. NN0 /\\ n e. NN0 ) /\\ ( ( F ` ( x NCPair n ) ) = 0 /\\ "
           "A. m e. ( 0 ..^ n ) ( F ` ( x NCPair m ) ) e. NN ) )")
    OP = f"{{ <. x , n >. | {OPB} }}"
    PH = "( ( F ` ( x NCPair n ) ) = 0 /\\ A. m e. ( 0 ..^ n ) " \
         "( F ` ( x NCPair m ) ) e. NN )"
    PS = "( ( F ` ( A NCPair B ) ) = 0 /\\ A. m e. ( 0 ..^ B ) " \
         "( F ` ( A NCPair m ) ) e. NN )"
    s1 = pf.lem("prminval", F="F", V="V")
    s2 = pf.add("breqd", [s1], imp("F e. V", f"( A ( prMin ` F ) B <-> "
                                   f"A {OP} B )"))
    X2 = "( x = A /\\ n = B )"
    sx = pf.add("simpl", [], imp(X2, "x = A"))
    sn = pf.add("simpr", [], imp(X2, "n = B"))
    rp = {"x": (sx, "A"), "n": (sn, "B")}
    c1, _ = pf.cong(X2, parse("( F ` ( x NCPair n ) )"), rp)
    c1b = pf.add("eqeq1d", [c1], imp(X2, "( ( F ` ( x NCPair n ) ) = 0 <-> "
                                     "( F ` ( A NCPair B ) ) = 0 )"))
    c2, _ = pf.cong(X2, parse("( F ` ( x NCPair m ) )"), rp)
    c2b = pf.add("eleq1d", [c2], imp(X2, "( ( F ` ( x NCPair m ) ) e. NN <-> "
                                     "( F ` ( A NCPair m ) ) e. NN )"))
    c3 = pf.add("oveq2d", [sn], imp(X2, "( 0 ..^ n ) = ( 0 ..^ B )"))
    c4 = pf.add("raleqbidv", [c3, c2b], imp(
        X2, "( A. m e. ( 0 ..^ n ) ( F ` ( x NCPair m ) ) e. NN <-> "
        "A. m e. ( 0 ..^ B ) ( F ` ( A NCPair m ) ) e. NN )"))
    h = pf.add("anbi12d", [c1b, c4], imp(X2, f"( {PH} <-> {PS} )"))
    s3 = pf.add("brab2a", [h, pf.add("eqid", [], f"{OP} = {OP}")],
                f"( A {OP} B <-> ( ( A e. NN0 /\\ B e. NN0 ) /\\ {PS} ) )")
    RM = "A. m e. ( 0 ..^ B ) ( F ` ( A NCPair m ) ) e. NN"
    RC = "A. c e. ( 0 ..^ B ) ( F ` ( A NCPair c ) ) e. NN"
    hc = subst_bi(pf, "m", "c", "( F ` ( A NCPair m ) ) e. NN")
    s4 = pf.add("cbvralvw", [hc], f"( {RM} <-> {RC} )")
    Z = "( F ` ( A NCPair B ) ) = 0"
    s5 = pf.add("anbi2i", [s4], f"( ( {Z} /\\ {RM} ) <-> ( {Z} /\\ {RC} ) )")
    NN = "( A e. NN0 /\\ B e. NN0 )"
    s6 = pf.add("anbi2i", [s5], f"( ( {NN} /\\ ( {Z} /\\ {RM} ) ) <-> "
                f"( {NN} /\\ ( {Z} /\\ {RC} ) ) )")
    s7 = pf.add("bitrdi", [s2, s3], imp("F e. V", f"( A ( prMin ` F ) B <-> "
                                        f"( {NN} /\\ {PS} ) )"))
    concl = imp("F e. V", f"( A ( prMin ` F ) B <-> ( {NN} /\\ ( {Z} /\\ "
                f"{RC} ) ) )")
    q = pf.add("bitrdi", [s7, s6], concl)
    return T("prtrminbr",
             "The minimization ~ df-prmin of a partial function as a "
             "relation:  ` A ` is mapped to ` B ` exactly when ` F ` is zero "
             "at the pair of ` A ` and ` B ` and defined and nonzero at the "
             "pairs of ` A ` and every smaller number.", concl,
             done(pf, "F e. V", q, concl),
             dv=["$d c m n x A $.", "$d c m n x B $.", "$d c m n x F $."])


prtrminbr = _prtrminbr()

B_D3 = ("( ( NC1st ` ( NC1st ` r ) ) NCPair ( ( NC2nd ` ( NC1st ` r ) ) "
        "NCPair ( NC2nd ` r ) ) )")
B_E2 = ("( ( NC2nd ` ( NC1st ` ( NC1st ` r ) ) ) NCPair ( ( NC2nd ` "
        "( NC1st ` r ) ) NCPair ( NC2nd ` r ) ) )")
B_E3 = ("( ( ( NC1st ` r ) NCPair ( NC1st ` ( NC2nd ` r ) ) ) NCPair "
        "( NC2nd ` ( NC2nd ` r ) ) )")
WM = f"( prMin ` ( U o. {MP(B_D3)} ) )"
GM = "( prMin ` ( LamFn ` x ) )"
RR1 = f"( ( U o. {MP(B_D1)} ) prRec ( U o. {MP(B_E2)} ) )"
WR = f"( {RR1} o. {MP(B_E3)} )"
GR = f"( {LA} prRec {LB} )"


def _prtrmnbr():
    pf = Pf(hyps=[("u", UD)])
    K = kctx(pf)
    d3 = MapF(pf, B_D3)
    H = f"( U o. {d3.D} )"
    hv = pf.add("elexi", [uco_pr(pf, d3)], f"{H} e. _V")
    X = XI

    def side(F, A):
        return (f"( ( {A} e. NN0 /\\ j e. NN0 ) /\\ ( ( {F} ` ( {A} NCPair j "
                f") ) = 0 /\\ A. c e. ( 0 ..^ j ) ( {F} ` ( {A} NCPair c ) ) "
                f"e. NN ) )")
    l = pf.add("ax-mp", [hv, pf.lem("prtrminbr", F=H, V="_V", A=X, B="j")],
               f"( {X} ( prMin ` {H} ) j <-> {side(H, X)} )")
    LX = "( LamFn ` x )"
    r = pf.add("ax-mp", [pf.lem("fvex", F="LamFn", A="x"),
                         pf.lem("prtrminbr", F=LX, V="_V", A="i", B="j")],
               f"( i {GM} j <-> {side(LX, 'i')} )")
    NX = f"( {X} e. NN0 /\\ j e. NN0 )"
    K2 = pf.ext(K, NX)
    pf.put(K2, "j e. NN0", pf.add("simprd", [pf.need(K2, NX)],
                                  imp(K2, "j e. NN0")))
    z1a, _, _ = ucofv(pf, K2, d3, f"( {X} NCPair j )")
    z1 = pf.add("eqeq1d", [z1a], imp(
        K2, f"( ( {H} ` ( {X} NCPair j ) ) = 0 <-> ( {LX} ` ( i NCPair j ) ) "
        "= 0 )"))
    K3 = pf.ext(K2, "c e. ( 0 ..^ j )")
    ez = pf.add("elfzonn0", [], imp("c e. ( 0 ..^ j )", "c e. NN0"))
    pf.put(K3, "c e. NN0", pf.add("syl", [pf.need(K3, "c e. ( 0 ..^ j )"),
                                          ez], imp(K3, "c e. NN0")))
    z2a, _, _ = ucofv(pf, K3, d3, f"( {X} NCPair c )")
    z2 = pf.add("eleq1d", [z2a], imp(
        K3, f"( ( {H} ` ( {X} NCPair c ) ) e. NN <-> ( {LX} ` ( i NCPair c ) "
        ") e. NN )"))
    z3 = pf.add("ralbidva", [z2], imp(
        K2, f"( A. c e. ( 0 ..^ j ) ( {H} ` ( {X} NCPair c ) ) e. NN <-> "
        f"A. c e. ( 0 ..^ j ) ( {LX} ` ( i NCPair c ) ) e. NN )"))
    C1 = (f"( ( {H} ` ( {X} NCPair j ) ) = 0 /\\ A. c e. ( 0 ..^ j ) "
          f"( {H} ` ( {X} NCPair c ) ) e. NN )")
    C2 = (f"( ( {LX} ` ( i NCPair j ) ) = 0 /\\ A. c e. ( 0 ..^ j ) "
          f"( {LX} ` ( i NCPair c ) ) e. NN )")
    z4 = pf.add("anbi12d", [z1, z3], imp(K2, f"( {C1} <-> {C2} )"))
    z5 = pf.add("pm5.32da", [z4], imp(K, f"( ( {NX} /\\ {C1} ) <-> "
                                      f"( {NX} /\\ {C2} ) )"))
    NI = "( i e. NN0 /\\ j e. NN0 )"
    z6 = pf.add("2thd", [pf.nn0(K, X), pf.need(K, "i e. NN0")],
                imp(K, f"( {X} e. NN0 <-> i e. NN0 )"))
    z7 = pf.add("anbi1d", [z6], imp(K, f"( {NX} <-> {NI} )"))
    z8 = pf.add("anbi1d", [z7], imp(K, f"( ( {NX} /\\ {C2} ) <-> "
                                    f"( {NI} /\\ {C2} ) )"))
    t1 = pf.add("bitrd", [pf.a1i(K, l), z5], imp(
        K, f"( {X} {WM} j <-> ( {NX} /\\ {C2} ) )"))
    t2 = pf.add("bitrd", [t1, z8], imp(K, f"( {X} {WM} j <-> ( {NI} /\\ "
                                       f"{C2} ) )"))
    concl = imp(K, f"( {X} {WM} j <-> i {GM} j )")
    q = pf.add("bitr4d", [t2, pf.a1i(K, r)], concl)
    return T("prtrmnbr",
             UTXT + "  Lemma for ~ prtrmn :  a partial recursive function "
             "of ` ( x NCPair i ) ` whose value is the value of the "
             "minimization of the function of the lambda term ` x ` at "
             "` i ` .", concl, done(pf, K, q, concl), hyps=[("u", UD)],
             dv=CDV + ["$d c m p r $.", "$d c i j x U $."])


prtrmnbr = _prtrmnbr()


def _prtrrcbr():
    pf = Pf(hyps=[("u", UD)])
    K = kctx(pf)
    e1 = MapF(pf, B_D1)
    e2 = MapF(pf, B_E2)
    e3 = MapF(pf, B_E3)
    F1, G1 = f"( U o. {e1.D} )", f"( U o. {e2.D} )"
    X = XI
    b1, v = brmpt(pf, K, RR1, e3, X, "j")
    I1, I2 = "( NC1st ` i )", "( NC2nd ` i )"
    AP = f"( x NCPair {I1} )"
    assert v == f"( {AP} NCPair {I2} )", v
    pms = []
    for Fx, mf in ((F1, e1), (G1, e2)):
        si = pf.add("sseli", [pf.lem("partrecpm")],
                    imp(f"{Fx} e. PartRec", f"{Fx} e. {PM}"))
        pms.append(pf.a1i(K, pf.add("ax-mp", [uco_pr(pf, mf), si],
                                    f"{Fx} e. {PM}")))
    for c in ("( NC1st ` x )", "( NC2nd ` x )"):
        pms.append(pf.use(K, "lamfnpm", [pf.nn0(K, c)], T=c))
    # sections at the first argument
    a1, va = brmpt(pf, K, "U", e1, AP, "w")
    a2 = pf.use(K, "univbr", [pf.nn0(K, "( NC1st ` x )"), pf.nn0(K, I1)],
                hyps=["u"], E="( NC1st ` x )", N=I1, M="w")
    a3 = pf.add("bitrd", [a1, a2], imp(K, f"( {AP} {F1} w <-> {I1} {LA} w )"))
    HA = pf.add("alrimiv", [a3], imp(K, f"A. w ( {AP} {F1} w <-> "
                                     f"{I1} {LA} w )"))
    K4 = pf.ext(pf.ext(K, "t e. NN0"), "u e. NN0")
    Y = f"( {AP} NCPair ( t NCPair u ) )"
    N2 = f"( {I1} NCPair ( t NCPair u ) )"
    g1, vg = brmpt(pf, K4, "U", e2, Y, "w")
    g2 = pf.use(K4, "univbr", [pf.nn0(K4, "( NC2nd ` x )"), pf.nn0(K4, N2)],
                hyps=["u"], E="( NC2nd ` x )", N=N2, M="w")
    g3 = pf.add("bitrd", [g1, g2], imp(K4, f"( {Y} {G1} w <-> {N2} {LB} w )"))
    g4 = pf.add("alrimiv", [g3], imp(K4, f"A. w ( {Y} {G1} w <-> "
                                     f"{N2} {LB} w )"))
    g5 = pf.add("ralrimiva", [g4], imp(pf.parent[K4], f"A. u e. NN0 A. w ( "
                                       f"{Y} {G1} w <-> {N2} {LB} w )"))
    HB = pf.add("ralrimiva", [g5], imp(K, f"A. t e. NN0 A. u e. NN0 A. w ( "
                                       f"{Y} {G1} w <-> {N2} {LB} w )"))
    sec = pf.use(K, "prtrrecsec", pms + [pf.nn0(K, AP), pf.nn0(K, I1), HA, HB,
                                        pf.nn0(K, I2)],
                 F=F1, G=G1, H=LA, I=LB, A=AP, B=I1, K=I2)
    BZ = f"( ( {AP} NCPair {I2} ) {RR1} z <-> ( {I1} NCPair {I2} ) {GR} z )"
    BJ = _swap(BZ, "z", "j")
    hz = subst_bi(pf, "z", "j", BZ)
    s1 = pf.use(K, "spvv", [sec], hyps=[hz], x="z", y="j", ph=BZ, ps=BJ)
    p1 = pf.use(K, "ncpair1st2nd", [pf.need(K, "i e. NN0")], N="i")
    p2 = pf.add("breq1d", [p1], imp(K, f"( ( {I1} NCPair {I2} ) {GR} j <-> "
                                    f"i {GR} j )"))
    t1 = pf.add("bitrd", [b1, s1], imp(K, f"( {X} {WR} j <-> ( {I1} NCPair "
                                       f"{I2} ) {GR} j )"))
    concl = imp(K, f"( {X} {WR} j <-> i {GR} j )")
    q = pf.add("bitrd", [t1, p2], concl)
    return T("prtrrcbr",
             UTXT + "  Lemma for ~ prtrrc :  a partial recursive function "
             "of ` ( x NCPair i ) ` whose value is the value of the "
             "primitive recursion of the functions of the lambda terms "
             "` ( NC1st `` x ) ` and ` ( NC2nd `` x ) ` at ` i ` .  The "
             "parameter ` x ` is carried along in the first argument, see "
             "~ prtrrecsec .", concl, done(pf, K, q, concl),
             hyps=[("u", UD)],
             dv=CDV + ["$d m p t u w $.", "$d i j r t u w x z $.",
                       "$d t u w z U $."])


prtrrcbr = _prtrrcbr()


def EK(G):
    return f"E. k e. PrimRec A. x e. NN0 ( LamFn ` ( k ` x ) ) = {G}"


def comb_thm(label, W, G, br, wfn, gref, text):
    pf = Pf(hyps=[("u", UD)])
    w = wfn(pf)
    assert pf.F[w] == norm(f"{W} e. PartRec"), pf.F[w]
    XN = "x e. NN0"
    if gref == "partrecmin1":
        lp = pf.use(XN, "lamfnpartrec", [pf.add("id", [], imp(XN, XN))],
                    T="x")
        g = pf.use(XN, gref, [lp], F="( LamFn ` x )")
    else:
        pf.put(XN, XN, pf.add("id", [], imp(XN, XN)))
        la = pf.use(XN, "lamfnpartrec", [pf.nn0(XN, "( NC1st ` x )")],
                    T="( NC1st ` x )")
        lb = pf.use(XN, "lamfnpartrec", [pf.nn0(XN, "( NC2nd ` x )")],
                    T="( NC2nd ` x )")
        g = pf.use(XN, gref, [la, lb], F=LA, G=LB)
    assert pf.F[g] == norm(imp(XN, f"{G} e. PartRec")), pf.F[g]
    h = pf.add(br, ["u"], imp(KX, f"( {XI} {W} j <-> i {G} j )"))
    concl = EK(G)
    q = pf.add("prtrcomb", ["u", w, g, h], concl)
    return T(label, UTXT + "  " + text, concl, done(pf, TT, q, concl),
             hyps=[("u", UD)],
             dv=CDV + ["$d i j k r x $.", "$d i j k x U $.",
                       "$d m p i j k x $.", "$d c t u w z m p r $.",
                       "$d c t u w z r U $."])


def _wc(pf):
    a1 = MapF(pf, B_A1)
    d1 = MapF(pf, B_D2)
    UD1 = f"( U o. {d1.D} )"
    pp = pf.add("mp2an", [a1.pr, uco_pr(pf, d1), pf.lem(
        "partrecpair", F=a1.D, G=UD1)], f"{PPC} e. PartRec")
    up = pf.add("univpartrec", ["u"], "U e. PartRec")
    return pf.add("mp2an", [up, pp, pf.lem("partrecco", F="U", G=PPC)],
                  f"{WC} e. PartRec")


def _wp(pf):
    d1, d2 = MapF(pf, B_D1), MapF(pf, B_D2)
    return pf.add("mp2an", [uco_pr(pf, d1), uco_pr(pf, d2), pf.lem(
        "partrecpair", F=f"( U o. {d1.D} )", G=f"( U o. {d2.D} )")],
        f"{WP} e. PartRec")


def _wm(pf):
    d3 = MapF(pf, B_D3)
    return pf.add("ax-mp", [uco_pr(pf, d3), pf.lem(
        "partrecmin1", F=f"( U o. {d3.D} )")], f"{WM} e. PartRec")


def _wr(pf):
    e1, e2, e3 = MapF(pf, B_D1), MapF(pf, B_E2), MapF(pf, B_E3)
    rr = pf.add("mp2an", [uco_pr(pf, e1), uco_pr(pf, e2), pf.lem(
        "partrecrec", F=f"( U o. {e1.D} )", G=f"( U o. {e2.D} )")],
        f"{RR1} e. PartRec")
    return pf.add("mp2an", [rr, e3.pr, pf.lem("partrecco", F=RR1, G=e3.D)],
                  f"{WR} e. PartRec")


prtrco = comb_thm(
    "prtrco", WC, GC, "prtrcobr", _wc, "partrecco",
    "There is a primitive recursive function ` k ` on lambda terms such "
    "that ` ( k `` ( a NCPair b ) ) ` defines the composition of the "
    "functions defined by ` a ` and ` b ` .  By ~ prtrcomb and "
    "~ prtrcobr .")
prtrpa = comb_thm(
    "prtrpa", WP, GP, "prtrpabr", _wp, "partrecpair",
    "There is a primitive recursive function ` k ` on lambda terms such "
    "that ` ( k `` ( a NCPair b ) ) ` defines the pairing ~ df-prpair of "
    "the functions defined by ` a ` and ` b ` .  By ~ prtrcomb and "
    "~ prtrpabr .")
prtrmn = comb_thm(
    "prtrmn", WM, GM, "prtrmnbr", _wm, "partrecmin1",
    "There is a primitive recursive function ` k ` on lambda terms such "
    "that ` ( k `` x ) ` defines the minimization ~ df-prmin of the "
    "function defined by ` x ` .  By ~ prtrcomb and ~ prtrmnbr .")
prtrrc = comb_thm(
    "prtrrc", WR, GR, "prtrrcbr", _wr, "partrecrec",
    "There is a primitive recursive function ` k ` on lambda terms such "
    "that ` ( k `` ( a NCPair b ) ) ` defines the primitive recursion "
    "~ df-prrec of the functions defined by ` a ` and ` b ` .  By "
    "~ prtrcomb and ~ prtrrcbr .")


# ---------------------------------------------------------------------------
# Arithmetic for the decomposition of codes.
# ---------------------------------------------------------------------------
def modfl4(label, text, base, f, g):
    """` ( x e. NN0 |-> f(A) ) ` is primitive recursive from the two-argument
    form ` base ` with second argument ` 3 ` ."""
    C0 = C.PRM("x", "A")
    pf = Pf()
    pf.dep = {"A"}
    pf.put(C0, C0, pf.add("id", [], imp(C0, C0)))
    X = "( ( A NCPair 3 ) e. NN0 /\\ n = ( A NCPair 3 ) )"
    x1 = pf.add("simpl", [], imp(X, "( A NCPair 3 ) e. NN0"))
    x2 = pf.lem("ncpairnn0b", A="A", B="3")
    x3 = pf.add("sylib", [x1, x2], imp(X, "( A e. NN0 /\\ 3 e. NN0 )"))
    x5 = pf.add("simpr", [], imp(X, "n = ( A NCPair 3 )"))
    x6 = pf.add("fveq2d", [x5], imp(X, "( NC1st ` n ) = "
                                    "( NC1st ` ( A NCPair 3 ) )"))
    x7 = pf.use(X, "nc1stpair", [x3], A="A", B="3")
    e1 = pf.trans(X, [x6, x7])
    y6 = pf.add("fveq2d", [x5], imp(X, "( NC2nd ` n ) = "
                                    "( NC2nd ` ( A NCPair 3 ) )"))
    y7 = pf.use(X, "nc2ndpair", [x3], A="A", B="3")
    e2 = pf.trans(X, [y6, y7])
    y8 = pf.add("oveq1d", [e2], imp(X, "( ( NC2nd ` n ) + 1 ) = ( 3 + 1 )"))
    y9 = pf.use(X, "3p1e4")
    e3 = pf.trans(X, [y8, y9])
    E = parse(base)
    h, E2 = pf.cong(X, E, {
        ("fv", "NC1st", "n"): (e1, "A"),
        ("op", ("fv", "NC2nd", "n"), "+", "1"): (e3, "4")})
    Cc = f("A")
    assert R(E2) == Cc, (R(E2), Cc)
    args = [pf.a1i(C0, pf.lem(g)), pf.prim(C0, "x", "( A NCPair 3 )")]
    q = pf.use(C0, "primrecmptsb1", args, hyps=[h], n="n", x="x",
               A="( A NCPair 3 )", C=Cc, E=base)
    concl = imp(C0, C.PRM("x", Cc))
    return T(label, text, concl, done(pf, C0, q, concl),
             dv=["$d n x $.", "$d n A $."])


prtrmptmod4 = modfl4(
    "prtrmptmod4",
    "The remainder modulo 4 of a primitive recursive function given by a "
    "mapping is primitive recursive, by ~ primrecmod .",
    "( ( NC1st ` n ) mod ( ( NC2nd ` n ) + 1 ) )",
    lambda a: f"( {a} mod 4 )", "primrecmod")

prtrmptfl4 = modfl4(
    "prtrmptfl4",
    "The integer quarter of a primitive recursive function given by a "
    "mapping is primitive recursive, by ~ primrecdiv .",
    "( |_ ` ( ( NC1st ` n ) / ( ( NC2nd ` n ) + 1 ) ) )",
    lambda a: f"( |_ ` ( {a} / 4 ) )", "primrecdiv")


def flq(pf, ctx, N):
    """Steps for ` X = ( |_ ` ( N / 4 ) ) ` :  ` ( ctx -> X e. ZZ ) ` ."""
    nr = pf.add("nn0red", [pf.nn0(ctx, N)], imp(ctx, f"{N} e. RR"))
    dr = pf.add("nndivred", [nr, pf.a1i(ctx, pf.lem("4nn"))],
                imp(ctx, f"( {N} / 4 ) e. RR"))
    return pf.add("flcld", [dr], imp(ctx, f"( |_ ` ( {N} / 4 ) ) e. ZZ"))


def _prtrqcl():
    pf = C.Pf()
    K = "N e. NN0"
    pf.put(K, K, pf.add("id", [], imp(K, K)))
    X = "( |_ ` ( N / 4 ) )"
    xz = flq(pf, K, "N")
    xr = pf.add("zred", [xz], imp(K, f"{X} e. RR"))
    PS = f"{X} <_ 1"
    a = pf.a1i(f"( {K} /\\ {PS} )", pf.lem("0nn0"))
    Kn = f"( {K} /\\ -. {PS} )"
    pf.parent[Kn] = K
    n1 = pf.add("simpr", [], imp(Kn, f"-. {PS}"))
    l1 = pf.add("ltnled", [pf.a1i(Kn, pf.lem("1re")),
                           pf.add("adantr", [xr], imp(Kn, f"{X} e. RR"))],
                imp(Kn, f"( 1 < {X} <-> -. {PS} )"))
    l2 = pf.add("mpbird", [n1, l1], imp(Kn, f"1 < {X}"))
    l3 = pf.add("ltled", [pf.a1i(Kn, pf.lem("1re")), pf.need(Kn, f"{X} e. RR")
                          if pf.get(Kn, f"{X} e. RR") else
                          pf.add("adantr", [xr], imp(Kn, f"{X} e. RR")), l2],
                imp(Kn, f"1 <_ {X}"))
    zs = pf.use(Kn, "znn0sub", [pf.add("1zzd", [], imp(Kn, "1 e. ZZ")),
                                pf.add("adantr", [xz], imp(Kn, f"{X} e. ZZ"))],
                M="1", N=X)
    b = pf.add("mpbid", [l3, zs], imp(Kn, f"( {X} - 1 ) e. NN0"))
    concl = imp(K, f"{QT('N')} e. NN0")
    q = pf.add("ifclda", [a, b], concl)
    return T("prtrqcl",
             "The predecessor of the integer quarter of a nonnegative "
             "integer, cut off at 0, is a nonnegative integer.  For a code "
             "` N ` of a composite partial recursive function it is the "
             "code of the components, see ~ prtrqval .", concl,
             done(pf, K, q, concl))


prtrqcl = _prtrqcl()


def _prtrqval():
    pf = C.Pf()
    K = "( N e. NN0 /\\ 4 <_ N )"
    pf.put(K, "N e. NN0", pf.add("simpl", [], imp(K, "N e. NN0")))
    X = "( |_ ` ( N / 4 ) )"
    Q = f"( {X} - 1 )"
    dec = pf.lem("nn0fl4dec", N="N")
    qn = pf.add("simp1d", [dec], imp(K, f"{Q} e. NN0"))
    xz = flq(pf, K, "N")
    xr = pf.add("zred", [xz], imp(K, f"{X} e. RR"))
    q0 = pf.add("nn0ge0d", [qn], imp(K, f"0 <_ {Q}"))
    sg = pf.add("subge0d", [xr, pf.a1i(K, pf.lem("1re"))],
                imp(K, f"( 0 <_ {Q} <-> 1 <_ {X} )"))
    ge = pf.add("mpbid", [q0, sg], imp(K, f"1 <_ {X}"))
    PS = f"{X} <_ 1"
    K1 = f"( {K} /\\ {PS} )"
    pf.parent[K1] = K
    s1 = pf.add("simpr", [], imp(K1, PS))
    l3 = pf.add("letri3d", [pf.add("adantr", [xr], imp(K1, f"{X} e. RR")),
                            pf.a1i(K1, pf.lem("1re"))],
                imp(K1, f"( {X} = 1 <-> ( {PS} /\\ 1 <_ {X} ) )"))
    jj = pf.add("jca", [s1, pf.add("adantr", [ge], imp(K1, f"1 <_ {X}"))],
                imp(K1, f"( {PS} /\\ 1 <_ {X} )"))
    x1 = pf.add("mpbird", [jj, l3], imp(K1, f"{X} = 1"))
    x2 = pf.add("oveq1d", [x1], imp(K1, f"{Q} = ( 1 - 1 )"))
    x3 = pf.add("eqtrd", [x2, pf.a1i(K1, pf.lem("1m1e0"))],
                imp(K1, f"{Q} = 0"))
    x4 = pf.add("eqcomd", [x3], imp(K1, f"0 = {Q}"))
    i1 = pf.add("ifeq1da", [x4], imp(K, f"{QT('N')} = if ( {PS} , {Q} , "
                                     f"{Q} )"))
    concl = imp(K, f"{QT('N')} = {Q}")
    q = pf.add("eqtrdi", [i1, pf.lem("ifid", ph=PS, A=Q)], concl)
    return T("prtrqval",
             "For a code ` N ` of a composite partial recursive function "
             "(at least 4), the cut off predecessor of its integer quarter "
             "is the code of the components, as in ~ nn0fl4dec .", concl,
             done(pf, K, q, concl))


prtrqval = _prtrqval()


def _prtrlt4():
    pf = C.Pf()
    K = "( N e. NN0 /\\ N < 4 )"
    a = pf.add("simpl", [], imp(K, "N e. NN0"))
    b = pf.add("simpr", [], imp(K, "N < 4"))
    z = pf.a1i(K, pf.lem("4z"))
    e = pf.add("syl3anbrc", [a, z, b, pf.lem("elfzo0z", A="N", B="4")],
               imp(K, "N e. ( 0 ..^ 4 )"))
    f = pf.add("eleqtrdi", [e, pf.lem("fzo0to42pr")],
               imp(K, "N e. ( { 0 , 1 } u. { 2 , 3 } )"))
    g = pf.add("sylib", [f, pf.lem("elun", A="N", B="{ 0 , 1 }",
                                   C="{ 2 , 3 }")],
               imp(K, "( N e. { 0 , 1 } \\/ N e. { 2 , 3 } )"))
    o = pf.add("orim12i", [pf.lem("elpri", A="N", B="0", C="1"),
                           pf.lem("elpri", A="N", B="2", C="3")],
               "( ( N e. { 0 , 1 } \\/ N e. { 2 , 3 } ) -> ( ( N = 0 \\/ "
               "N = 1 ) \\/ ( N = 2 \\/ N = 3 ) ) )")
    concl = imp(K, "( ( N = 0 \\/ N = 1 ) \\/ ( N = 2 \\/ N = 3 ) )")
    q = pf.add("syl", [g, o], concl)
    return T("prtrlt4",
             "A nonnegative integer less than 4 is 0, 1, 2 or 3.", concl,
             done(pf, K, q, concl))


prtrlt4 = _prtrlt4()


# ---------------------------------------------------------------------------
# The translation from codes to lambda terms, by the recursion theorem.
# ---------------------------------------------------------------------------
def SEL(X, c):
    q = QT(c)
    pr = (f"( ( s ` ( {X} NCPair ( NC1st ` {q} ) ) ) NCPair "
          f"( s ` ( {X} NCPair ( NC2nd ` {q} ) ) ) )")
    return (f"if ( {c} = 0 , A , if ( {c} = 1 , B , if ( {c} = 2 , C , "
            f"if ( {c} = 3 , D , {REST(X, c, q)} ) ) ) )")


def REST(X, c, q):
    pr = (f"( ( s ` ( {X} NCPair ( NC1st ` {q} ) ) ) NCPair "
          f"( s ` ( {X} NCPair ( NC2nd ` {q} ) ) ) )")
    return (f"if ( ( {c} mod 4 ) = 0 , ( P ` {pr} ) , if ( ( {c} mod 4 ) = 1 "
            f", ( K ` {pr} ) , if ( ( {c} mod 4 ) = 2 , ( R ` {pr} ) , "
            f"( M ` ( s ` ( {X} NCPair {q} ) ) ) ) ) )")


WB = (f"( {SEL('( NC1st ` r )', '( NC1st ` ( NC2nd ` r ) )')} NCPair "
      "( NC2nd ` ( NC2nd ` r ) ) )")
WMAP = f"( r e. NN0 |-> {WB} )"
WW = f"( U o. {WMAP} )"
FFB = "( s ` ( w NCPair d ) )"
FF = f"( d e. NN0 |-> {FFB} )"
TMB = "( s ` ( v NCPair d ) )"
TM = f"( d e. NN0 |-> {TMB} )"
CMB = [("P", GP), ("K", GC), ("R", GR), ("M", GM)]
BASE = [("A", "0"), ("B", "1"), ("C", "2"), ("D", "3")]


def PSI(c):
    return f"( LamFn ` ( {TM} ` {c} ) ) = ( PREval ` {c} )"


GOALT = ("E. t e. PrimRec A. c e. NN0 ( LamFn ` ( t ` c ) ) = "
         "( PREval ` c )")
LHYPS = ([("u", UD)] +
         [(f"h{F.lower()}", imp("ph", f"( {F} e. PrimRec /\\ A. x e. NN0 "
                                f"( LamFn ` ( {F} ` x ) ) = {G} )"))
          for F, G in CMB] +
         [(f"b{k}", imp("ph", f"( {A} e. NN0 /\\ ( PREval ` {k} ) = "
                        f"( LamFn ` {A} ) )")) for A, k in BASE])


def inst_x(pf, ctx, F, G, Y):
    """From the hypothesis on the combinator ` F ` , the step
    ` ( ctx -> ( LamFn ` ( F ` Y ) ) = G[Y/x] ) ` ."""
    AL = f"A. x e. NN0 ( LamFn ` ( {F} ` x ) ) = {G}"
    body = f"( LamFn ` ( {F} ` x ) ) = {G}"
    new = _swap(body, "x", Y)
    h = subst_bi(pf, "x", Y, body)
    r = pf.use(ctx, "rspcv", [pf.nn0(ctx, Y)], hyps=[h], x="x", A=Y, B="NN0",
               ph=body, ps=new)
    return pf.add("mpd", [pf.need(ctx, AL), r], imp(ctx, new)), new


NE = {("1", "0"): ("ax-1ne0",), ("2", "0"): ("2ne0",),
      ("2", "1"): ("necomi", "1ne2"), ("3", "0"): ("3ne0",),
      ("3", "1"): ("lt", "1", "3"), ("3", "2"): ("lt", "2", "3")}


def ne_const(pf, k, j):
    """Closed step ` k =/= j ` ."""
    how = NE[(k, j)]
    if how[0] == "necomi":
        return pf.add("necomi", [pf.lem(how[1])], f"{k} =/= {j}")
    if how[0] == "lt":
        a, b = how[1], how[2]
        n = pf.add("ltneii", [pf.lem(f"{a}re"), pf.lem(f"{a}lt{b}")],
                   f"{a} =/= {b}")
        return pf.add("necomi", [n], f"{b} =/= {a}")
    return pf.lem(how[0])


def if_skip(pf, ctx, term, l, nes):
    """Steps through the leading tests ` l = j ` of ` term ` that are
    false by the steps ` ( ctx -> l =/= j ) ` ; returns (step, rest)."""
    t = C.T_(term)
    steps = []
    for j, ne in nes:
        assert t[0] == "if" and R(t[1]) == f"{l} = {j}", R(t)
        fa = pf.add("ifnefalse", [], imp(f"{l} =/= {j}",
                                         f"{R(t)} = {R(t[3])}"))
        steps.append(pf.add("syl", [ne, fa], imp(ctx, f"{R(t)} = {R(t[3])}")))
        t = t[3]
    return (pf.trans(ctx, steps) if len(steps) > 1 else steps[0]), t


def fvif_push(pf, ctx, F, t):
    """Step ` ( ctx -> ( F ` t ) = t' ) ` pushing ` F ` into the branches
    of nested conditionals."""
    if not (isinstance(t, tuple) and t[0] == "if"):
        return None, ("fv", F, t)
    c, a, b = t[1], t[2], t[3]
    s1 = pf.a1i(ctx, pf.lem("fvif", F=F, ph=R(c), A=R(a), B=R(b)))
    s2, nb = fvif_push(pf, ctx, F, b)
    new = ("if", c, ("fv", F, a), nb)
    if s2 is None:
        return s1, new
    s3 = pf.add("ifeq2d", [s2], imp(ctx, f"if ( {R(c)} , ( {F} ` {R(a)} ) , "
                                    f"( {F} ` {R(b)} ) ) = {R(new)}"))
    return pf.add("eqtrd", [s1, s3], imp(ctx, f"( {F} ` {R(t)} ) = "
                                         f"{R(new)}")), new


HU = ("u", UD)
HW = ("w", f"W = {WW}")
HS = ("hs", imp("ph", f"( s e. PrimRec /\\ {PHI} )"))
HCB = LHYPS[1:]
FIXV = f"( LamFn ` v ) = ( LamFn ` ( {FF} ` v ) )"
EQW = "W = ( LamFn ` w )"


def KEYF(L):
    return f"( LamFn ` ( {TM} ` {L} ) ) = ( LamFn ` {SEL('v', L)} )"


def IHF(L):
    return f"A. o e. ( 0 ... ( {L} - 1 ) ) {PSI('o')}"


def reghyps(pf, hyps):
    for n, h in hyps:
        if n in ("u", "w"):
            continue
        regconj(pf, "ph", C.split_imp(norm(h))[1], n)
    for F, _ in CMB:
        pf.put("ph", f"{F} : NN0 --> NN0", pf.use(
            "ph", "primrecf", [pf.need("ph", f"{F} e. PrimRec")], F=F))
    pf.put("ph", "s : NN0 --> NN0", pf.use(
        "ph", "primrecf", [pf.need("ph", "s e. PrimRec")], F="s"))


WDEF = f"W = {WW}"


def _prtrkey():
    hyps = [HU, HS] + HCB + [
        ("hw", imp("ph", f"( w e. NN0 /\\ {EQW} )")),
        ("hv", imp("ph", f"( v e. NN0 /\\ {FIXV} )")),
        ("hn", imp("ph", "L e. NN0"))]
    pf = Pf(hyps=hyps)
    reghyps(pf, hyps)
    wmap = MapF(pf, WB, ctx="ph")
    MapF(pf, TMB, ctx="ph", var="d")
    MapF(pf, FFB, ctx="ph", var="d")
    Q4 = "ph"
    L = "L"
    Q5 = pf.ext(Q4, "i e. NN0")
    TL = f"( {TM} ` {L} )"
    E1 = f"( s ` ( v NCPair {L} ) )"
    SL = SEL("v", L)
    LI = f"( {L} NCPair i )"
    k1 = pf.use(Q5, "univbr", [pf.nn0(Q5, TL), pf.nn0(Q5, "i")], hyps=["u"],
                E=TL, N="i", M="j")
    f2, _ = fvmpt(pf, Q5, "d", TMB, L, mp=TM)
    k2a = pf.add("oveq1d", [f2], imp(Q5, f"( {TL} NCPair i ) = "
                                     f"( {E1} NCPair i )"))
    k2 = pf.add("breq1d", [k2a], imp(Q5, f"( ( {TL} NCPair i ) U j <-> "
                                     f"( {E1} NCPair i ) U j )"))
    k3 = phi_at(pf, Q5, pf.need(Q5, PHI), "v", L, "i", "j")
    k4 = pf.use(Q5, "univbr", [pf.nn0(Q5, "v"), pf.nn0(Q5, LI)], hyps=["u"],
                E="v", N=LI, M="j")
    FV = f"( {FF} ` v )"
    k5 = pf.add("breqd", [pf.need(Q5, FIXV)], imp(
        Q5, f"( {LI} ( LamFn ` v ) j <-> {LI} ( LamFn ` {FV} ) j )"))
    k6 = pf.use(Q5, "univbr", [pf.nn0(Q5, FV), pf.nn0(Q5, LI)], hyps=["u"],
                E=FV, N=LI, M="j")
    f7, _ = fvmpt(pf, Q5, "d", FFB, "v", mp=FF)
    E7 = "( s ` ( w NCPair v ) )"
    k7a = pf.add("oveq1d", [f7], imp(Q5, f"( {FV} NCPair {LI} ) = "
                                     f"( {E7} NCPair {LI} )"))
    k7 = pf.add("breq1d", [k7a], imp(Q5, f"( ( {FV} NCPair {LI} ) U j <-> "
                                     f"( {E7} NCPair {LI} ) U j )"))
    k8 = phi_at(pf, Q5, pf.need(Q5, PHI), "w", "v", LI, "j")
    XV = f"( v NCPair {LI} )"
    k9 = pf.use(Q5, "univbr", [pf.nn0(Q5, "w"), pf.nn0(Q5, XV)], hyps=["u"],
                E="w", N=XV, M="j")
    k10 = pf.add("breqd", [pf.need(Q5, EQW)], imp(
        Q5, f"( {XV} W j <-> {XV} ( LamFn ` w ) j )"))
    k11, val = brmpt(pf, Q5, "U", wmap, XV, "j")
    assert val == f"( {SL} NCPair i )", val
    k12 = pf.use(Q5, "univbr", [pf.nn0(Q5, SL), pf.nn0(Q5, "i")], hyps=["u"],
                 E=SL, N="i", M="j")
    LT = f"( LamFn ` {TL} )"
    LS = f"( LamFn ` {SL} )"
    t = pf.add("bitr3d", [k1, k2], imp(Q5, f"( i {LT} j <-> "
                                       f"( {E1} NCPair i ) U j )"))
    t = pf.add("bitrd", [t, k3], imp(Q5, f"( i {LT} j <-> "
                                     f"( v NCPair {LI} ) U j )"))
    t = pf.add("bitrd", [t, k4], imp(Q5, f"( i {LT} j <-> {LI} "
                                     "( LamFn ` v ) j )"))
    t = pf.add("bitrd", [t, k5], imp(Q5, f"( i {LT} j <-> {LI} "
                                     f"( LamFn ` {FV} ) j )"))
    t = pf.add("bitr4d", [t, k6], imp(Q5, f"( i {LT} j <-> "
                                      f"( {FV} NCPair {LI} ) U j )"))
    t = pf.add("bitrd", [t, k7], imp(Q5, f"( i {LT} j <-> "
                                     f"( {E7} NCPair {LI} ) U j )"))
    t = pf.add("bitrd", [t, k8], imp(Q5, f"( i {LT} j <-> "
                                     f"( w NCPair {XV} ) U j )"))
    t = pf.add("bitrd", [t, k9], imp(Q5, f"( i {LT} j <-> {XV} "
                                     "( LamFn ` w ) j )"))
    tA = pf.add("bitr4d", [t, k10], imp(Q5, f"( i {LT} j <-> {XV} W j )"))
    tB = pf.add("bitrd", [k11, k12], imp(Q5, f"( {XV} {WW} j <-> "
                                         f"i {LS} j )"))
    bq = pf.lem("breq", R="W", S=WW, A=XV, B="j")
    Q6 = pf.ext(Q5, WDEF)
    c = pf.add("syl", [pf.need(Q6, WDEF), bq], imp(
        Q6, f"( {XV} W j <-> {XV} {WW} j )"))
    BODY = f"( i {LT} j <-> i {LS} j )"
    t = pf.add("bitrd", [pf.need(Q6, C.split_imp(pf.F[tA])[1]), c],
               imp(Q6, f"( i {LT} j <-> {XV} {WW} j )"))
    t = pf.add("bitrd", [t, pf.need(Q6, C.split_imp(pf.F[tB])[1])],
               imp(Q6, BODY))
    t = pf.add("ex", [t], imp(Q5, imp(WDEF, BODY)))
    a1 = pf.add("alrimdv", [t], imp(Q5, imp(WDEF, f"A. j {BODY}")))
    AL = f"A. i e. NN0 A. j {BODY}"
    a2 = pf.add("ralrimdva", [a1], imp(Q4, imp(WDEF, AL)))
    p1 = pf.use(Q4, "lamfnpartrec", [pf.nn0(Q4, TL)], T=TL)
    p2 = pf.use(Q4, "lamfnpartrec", [pf.nn0(Q4, SL)], T=SL)
    Qw = pf.ext(Q4, WDEF)
    a3 = pf.add("imp", [a2], imp(Qw, AL))
    q0 = pf.use(Qw, "prtrpreq", [pf.need(Qw, f"{LT} e. PartRec"),
                                 pf.need(Qw, f"{LS} e. PartRec"), a3],
                F=LT, G=LS)
    concl = imp("ph", imp(WDEF, KEYF("L")))
    q = pf.add("ex", [q0], concl)
    return T("prtrkey",
             UTXT + "  Lemma for ~ prtrlem :  ` W ` is the interpreter that "
             "maps ` ( x NCPair ( c NCPair n ) ) ` to the value at ` n ` of "
             "the lambda term chosen for the code ` c ` from the "
             "combinators applied to the indices ` ( s `` ( x NCPair q ) ) ` "
             "of the components ` q ` , ` w ` is a lambda term for ` W ` and "
             "` v ` is a fixed point of ` x |-> ( s `` ( w NCPair x ) ) ` .  "
             "Then ` ( s `` ( v NCPair L ) ) ` defines the same function as "
             "the term chosen for the code ` L ` .", concl,
             done(pf, "ph", q, concl), hyps=hyps,
             dv=["$d i j ph $.", "$d i j s v w L U P K R M A B C D $.",
                 "$d i j W $.",
                 "$d i j d r x a e n y $.", "$d m p d r s v w L i j $.",
                 "$d j x $.", "$d r A B C D P K R M s $.",
                 "$d a e n y L U s v w $.",
                 "$d m p A B C D P K R M $."])


prtrkey = _prtrkey()


def _prtrstep():
    hyps = HCB + [("hs", imp("ph", "s e. PrimRec")),
                  ("hv", imp("ph", "v e. NN0")),
                  ("hn", imp("ph", "L e. NN0")),
                  ("hi", imp("ph", IHF("L")))]
    pf = Pf(hyps=hyps)
    for n, h in hyps:
        regconj(pf, "ph", C.split_imp(norm(h))[1], n)
    for F, _ in CMB:
        pf.put("ph", f"{F} : NN0 --> NN0", pf.use(
            "ph", "primrecf", [pf.need("ph", f"{F} e. PrimRec")], F=F))
    pf.put("ph", "s : NN0 --> NN0", pf.use(
        "ph", "primrecf", [pf.need("ph", "s e. PrimRec")], F="s"))
    l = "L"
    Z = "ph"
    IH = IHF(l)
    SL = SEL("v", l)
    LS = f"( LamFn ` {SL} )"
    KEY = KEYF(l)
    GL = f"{LS} = ( PREval ` {l} )"
    lr = pf.put(Z, f"{l} e. RR", pf.add("nn0red", [pf.need(Z, f"{l} e. NN0")],
                                        imp(Z, f"{l} e. RR")))
    # small codes
    Z2 = pf.ext(Z, f"{l} < 4")
    disj = pf.use(Z2, "prtrlt4", [pf.need(Z2, f"{l} e. NN0"),
                                  pf.need(Z2, f"{l} < 4")], N=l)

    def base(ctx, k):
        Zk = pf.ext(ctx, f"{l} = {k}")
        lk = pf.need(Zk, f"{l} = {k}")
        nes = []
        for j in [str(x) for x in range(int(k))]:
            nes.append((j, pf.add("eqnetrd", [lk, pf.a1i(Zk, ne_const(
                pf, k, j))], imp(Zk, f"{l} =/= {j}"))))
        A = BASE[int(k)][0]
        if nes:
            s1, rest = if_skip(pf, Zk, SL, l, nes)
        else:
            s1, rest = None, C.T_(SL)
        it = pf.add("iftrue", [], imp(f"{l} = {k}", f"{R(rest)} = {A}"))
        s2 = pf.add("syl", [lk, it], imp(Zk, f"{R(rest)} = {A}"))
        s3 = pf.trans(Zk, [s1, s2]) if s1 else s2
        s4 = pf.add("fveq2d", [s3], imp(Zk, f"{LS} = ( LamFn ` {A} )"))
        s5 = pf.need(Zk, f"( PREval ` {k} ) = ( LamFn ` {A} )")
        s6 = pf.add("fveq2d", [lk], imp(Zk, f"( PREval ` {l} ) = "
                                        f"( PREval ` {k} )"))
        return pf.trans(Zk, [s4, s5, s6])

    G01 = f"( {l} = 0 \\/ {l} = 1 )"
    G23 = f"( {l} = 2 \\/ {l} = 3 )"
    Za = pf.ext(Z2, G01)
    oa = pf.add("mpjaodan", [base(Za, "0"), base(Za, "1"),
                             pf.need(Za, G01)], imp(Za, GL))
    Zb = pf.ext(Z2, G23)
    ob = pf.add("mpjaodan", [base(Zb, "2"), base(Zb, "3"),
                             pf.need(Zb, G23)], imp(Zb, GL))
    case2 = pf.add("mpjaodan", [oa, ob, disj], imp(Z2, GL))
    # composite codes
    Z1 = pf.ext(Z, f"4 <_ {l}")
    nes = []
    lt4 = {"0": "4pos", "1": "1lt4", "2": "2lt4", "3": "3lt4"}
    for j in "0123":
        jr = pf.a1i(Z1, pf.lem(f"{j}re"))
        a = pf.add("ltletrd", [jr, pf.a1i(Z1, pf.lem("4re")),
                               pf.need(Z1, f"{l} e. RR"),
                               pf.a1i(Z1, pf.lem(lt4[j])),
                               pf.need(Z1, f"4 <_ {l}")],
                   imp(Z1, f"{j} < {l}"))
        nes.append((j, pf.add("gtned", [jr, a], imp(Z1, f"{l} =/= {j}"))))
    s1, rest = if_skip(pf, Z1, SL, l, nes)
    q = f"( ( |_ ` ( {l} / 4 ) ) - 1 )"
    rr = f"( {l} mod 4 )"
    LDEC = f"{l} = ( ( 4 x. ( {q} + 1 ) ) + {rr} )"
    dec = pf.use(Z1, "nn0fl4dec", [pf.need(Z1, f"{l} e. NN0"),
                                   pf.need(Z1, f"4 <_ {l}")], N=l)
    regconj(pf, Z1, C.split_imp(pf.F[dec])[1], dec)
    rn = pf.put(Z1, f"{rr} e. NN0", pf.add("syl", [pf.need(
        Z1, f"{rr} e. ( 0 ..^ 4 )"), pf.lem("elfzonn0", K=rr, N="4")],
        imp(Z1, f"{rr} e. NN0")))
    rl = pf.add("syl", [pf.need(Z1, f"{rr} e. ( 0 ..^ 4 )"), pf.lem(
        "elfzolt2", K=rr, M="0", N="4")], imp(Z1, f"{rr} < 4"))
    qv = pf.use(Z1, "prtrqval", [pf.need(Z1, f"{l} e. NN0"),
                                 pf.need(Z1, f"4 <_ {l}")], N=l)
    s2, rest2 = pf.cong(Z1, rest, {C.T_(QT(l)): (qv, C.T_(q))})
    s3, lfif = fvif_push(pf, Z1, "LamFn", rest2)
    ql = pf.use(Z1, "prevallemlt", [pf.nn0(Z1, q), rn], Q=q, R=rr)
    ql2 = pf.add("breqtrrd", [ql, pf.need(Z1, LDEC)], imp(Z1, f"{q} < {l}"))
    qr = pf.add("nn0red", [pf.nn0(Z1, q)], imp(Z1, f"{q} e. RR"))
    lts = {q: ql2}
    for f, lab in (("NC1st", "nc1stle"), ("NC2nd", "nc2ndle")):
        y = f"( {f} ` {q} )"
        le = pf.use(Z1, lab, [pf.nn0(Z1, q)], N=q)
        yr = pf.add("nn0red", [pf.nn0(Z1, y)], imp(Z1, f"{y} e. RR"))
        lts[y] = pf.add("lelttrd", [yr, qr, pf.need(Z1, f"{l} e. RR"), le,
                                    ql2], imp(Z1, f"{y} < {l}"))
    lz = pf.add("nn0zd", [pf.need(Z1, f"{l} e. NN0")], imp(Z1, f"{l} e. ZZ"))
    fz = pf.use(Z1, "fzoval", [lz], N=l, M="0")

    def lamix(y):
        e1 = pf.add("syl3anbrc", [pf.nn0(Z1, y), lz, lts[y], pf.lem(
            "elfzo0z", A=y, B=l)], imp(Z1, f"{y} e. ( 0 ..^ {l} )"))
        e2 = pf.add("eleqtrd", [e1, fz],
                    imp(Z1, f"{y} e. ( 0 ... ( {l} - 1 ) )"))
        h = subst_bi(pf, "o", y, PSI("o"))
        r = pf.use(Z1, "rspcv", [e2], hyps=[h], x="o", A=y,
                   B=f"( 0 ... ( {l} - 1 ) )", ph=PSI("o"), ps=PSI(y))
        ih = pf.add("mpd", [pf.need(Z1, IH), r], imp(Z1, PSI(y)))
        f1, _ = fvmpt(pf, Z1, "d", TMB, y, mp=TM)
        f2 = pf.add("fveq2d", [f1], imp(Z1, f"( LamFn ` ( {TM} ` {y} ) ) = "
                                        f"( LamFn ` ( s ` ( v NCPair {y} ) ) )"))
        return pf.add("eqtr3d", [f2, ih], imp(
            Z1, f"( LamFn ` ( s ` ( v NCPair {y} ) ) ) = ( PREval ` {y} )"))

    lam = {y: lamix(y) for y in lts}
    lamrep = {C.T_(f"( LamFn ` ( s ` ( v NCPair {y} ) ) )"):
              (lam[y], C.T_(f"( PREval ` {y} )")) for y in lts}
    pr = (f"( ( s ` ( v NCPair ( NC1st ` {q} ) ) ) NCPair "
          f"( s ` ( v NCPair ( NC2nd ` {q} ) ) ) )")
    rep = {}
    for F, G in CMB:
        Y = pr if F != "M" else f"( s ` ( v NCPair {q} ) )"
        i1, g1 = inst_x(pf, Z1, F, G, Y)
        gt = C.T_(_relsplit(g1)[2])
        i2, gt2 = simp_pairs(pf, Z1, gt)
        i3, gt3 = pf.cong(Z1, gt2, lamrep)
        rep[C.T_(f"( LamFn ` ( {F} ` {Y} ) )")] = (
            pf.trans(Z1, [x for x in (i1, i2, i3) if x]), gt3)
    s4, pif = pf.cong(Z1, lfif, rep)
    pc = pf.use(Z1, "prevalcomp", [pf.nn0(Z1, q), rn, rl], Q=q, R=rr)
    pl = pf.add("fveq2d", [pf.need(Z1, LDEC)], imp(
        Z1, f"( PREval ` {l} ) = ( PREval ` ( ( 4 x. ( {q} + 1 ) ) + "
        f"{rr} ) )"))
    f1 = pf.add("fveq2d", [s1], imp(Z1, f"{LS} = ( LamFn ` {R(rest)} )"))
    f2 = pf.add("fveq2d", [s2], imp(Z1, f"( LamFn ` {R(rest)} ) = "
                                    f"( LamFn ` {R(rest2)} )"))
    case1 = pf.trans(Z1, [f1, f2, s3, s4, pc, pl])
    assert pf.F[case1] == imp(Z1, GL), pf.F[case1]
    tri = pf.use(Z, "lelttric", [pf.a1i(Z, pf.lem("4re")), lr], A="4", B=l)
    q0 = pf.add("mpjaodan", [case1, case2, tri], imp(Z, GL))
    Zk = pf.ext(Z, KEY)
    q1 = pf.add("eqtrd", [pf.need(Zk, KEY), pf.need(Zk, GL)], imp(Zk, PSI(l)))
    concl = imp("ph", imp(KEY, PSI("L")))
    q = pf.add("ex", [q1], concl)
    return T("prtrstep",
             "Lemma for ~ prtrlem :  the step of the strong induction on the "
             "code ` L ` .  If ` ( s `` ( v NCPair L ) ) ` defines the same "
             "function as the term chosen for ` L ` from the combinators, "
             "as in ~ prtrkey , and the translation is correct below ` L ` , "
             "then it is correct at ` L ` , by ~ prevalcomp .", concl,
             done(pf, "ph", q, concl), hyps=hyps,
             dv=["$d o d s v L $.", "$d o x $.", "$d d x $.",
                 "$d x s v L P K R M $."])


prtrstep = _prtrstep()


def _prtrlem():
    hyps = [HU, HS] + HCB
    pf = Pf(hyps=hyps)
    reghyps(pf, hyps)
    wmap = MapF(pf, WB, ctx="ph")
    up = pf.a1i("ph", pf.add("univpartrec", ["u"], "U e. PartRec"))
    wp0 = pf.use("ph", "partrecco", [up, wmap.pr], F="U", G=WMAP)
    PH = pf.ext("ph", WDEF)
    wp = pf.add("eqeltrd", [pf.need(PH, WDEF), pf.need(
        PH, f"{WW} e. PartRec")], imp(PH, "W e. PartRec"))
    del wp0
    l1 = pf.add("eleq2i", [pf.lem("lamdefeq")],
                "( W e. LamDef <-> W e. PartRec )")
    wl = pf.add("sylibr", [wp, l1], imp(PH, "W e. LamDef"))
    wv = pf.add("sylib", [wl, pf.lem("ellamdef", F="W", t="w")],
                imp(PH, f"E. w e. NN0 {EQW}"))
    Q2 = pf.ext(pf.ext(PH, "w e. NN0"), EQW)
    ff = MapF(pf, FFB, ctx=Q2, var="d")
    kf = pf.use(Q2, "krecfix", [ff.pr, ff.f], F=FF)
    FIXE = _swap(FIXV, "v", "e")
    cb = pf.add("cbvrexvw", [subst_bi(pf, "e", "v", FIXE)],
                f"( E. e e. NN0 {FIXE} <-> E. v e. NN0 {FIXV} )")
    kv = pf.add("sylib", [kf, cb], imp(Q2, f"E. v e. NN0 {FIXV}"))
    Q3 = pf.ext(pf.ext(Q2, "v e. NN0"), FIXV)
    tm = MapF(pf, TMB, ctx=Q3, var="d")
    Q4 = pf.ext(Q3, "l e. NN0")
    IH = IHF("l")
    Z = pf.ext(Q4, IH)
    hw = pf.add("jca", [pf.need(Z, "w e. NN0"), pf.need(Z, EQW)],
                imp(Z, f"( w e. NN0 /\\ {EQW} )"))
    hv = pf.add("jca", [pf.need(Z, "v e. NN0"), pf.need(Z, FIXV)],
                imp(Z, f"( v e. NN0 /\\ {FIXV} )"))
    hcb = [pf.need(Z, C.split_imp(norm(h))[1]) for _, h in HCB]
    hs = pf.need(Z, C.split_imp(norm(HS[1]))[1])
    key0 = pf.add("prtrkey", ["u", hs] + hcb +
                  [hw, hv, pf.need(Z, "l e. NN0")],
                  imp(Z, imp(WDEF, KEYF("l"))))
    key = pf.add("mpd", [pf.need(Z, WDEF), key0], imp(Z, KEYF("l")))
    stp0 = pf.add("prtrstep", hcb + [pf.need(Z, "s e. PrimRec"),
                                     pf.need(Z, "v e. NN0"),
                                     pf.need(Z, "l e. NN0"),
                                     pf.need(Z, IH)],
                  imp(Z, imp(KEYF("l"), PSI("l"))))
    stp = pf.add("mpd", [key, stp0], imp(Z, PSI("l")))
    st1 = pf.add("ex", [stp], imp(Q4, imp(IH, PSI("l"))))
    st2 = pf.add("expcom", [st1], imp("l e. NN0", imp(Q3, imp(IH, PSI("l")))))
    st3 = pf.add("a2d", [st2], imp("l e. NN0", imp(imp(Q3, IH),
                                                   imp(Q3, PSI("l")))))
    AO = f"A. o e. ( 0 ... ( l - 1 ) ) ( {Q3} -> {PSI('o')} )"
    rv = pf.lem("r19.21v", x="o", A="( 0 ... ( l - 1 ) )", ph=Q3,
                ps=PSI("o"))
    st4 = pf.add("biimtrid", [rv, st3], imp("l e. NN0", imp(
        AO, imp(Q3, PSI("l")))))
    hl = [subst_bi(pf, "l", y, imp(Q3, PSI("l"))) for y in ("o", "c")]
    ind = pf.add("nn0sinds", hl + [st4], imp("c e. NN0", imp(Q3, PSI("c"))))
    al = pf.add("ralrimiv", [pf.add("com12", [ind], imp(Q3, imp(
        "c e. NN0", PSI("c"))))], imp(Q3, f"A. c e. NN0 {PSI('c')}"))
    BT = "A. c e. NN0 ( LamFn ` ( t ` c ) ) = ( PREval ` c )"
    ht = subst_bi(pf, "t", TM, BT)
    g3 = pf.use(Q3, "rspcev", [tm.prim, al], hyps=[ht], x="t", A=TM,
                B="PrimRec", ph=BT, ps=f"A. c e. NN0 {PSI('c')}")
    z1 = pf.add("r19.29a", [g3, kv], imp(Q2, GOALT))
    z2 = pf.add("r19.29a", [z1, wv], imp(PH, GOALT))
    concl = imp("ph", imp(WDEF, GOALT))
    q = pf.add("ex", [z2], concl)
    return T("prtrlem",
             UTXT + "  Lemma for ~ prtrex :  given primitive recursive "
             "combinators ` P ` , ` K ` , ` R ` , ` M ` on lambda terms for "
             "pairing, composition, primitive recursion and minimization, "
             "lambda terms ` A ` , ` B ` , ` C ` , ` D ` for the four basic "
             "functions and the parameter function ` s ` of ~ univsmn , "
             "there is a primitive recursive translation from the codes of "
             "~ df-preval to lambda terms.  The translation is "
             "` ( s `` ( v NCPair c ) ) ` for a fixed point ` v ` (by "
             "~ krecfix ) of the interpreter ` W ` of ~ prtrkey ; strong "
             "induction on the code with ~ prtrstep .", concl,
             done(pf, "ph", q, concl), hyps=hyps,
             dv=["$d a c d e l n o r s t v w y x $.",
                 "$d c d l o r t v w x U P K R M A B C D $.",
                 "$d c l o t v w W $.", "$d c d l o r t v w ph $.",
                 "$d m p c d l o r s t v w x a e n y $.",
                 "$d a e n y U $.", "$d m p A B C D P K R M $.",
                 "$d s U P K R M A B C D $."])


prtrlem = _prtrlem()


# ---------------------------------------------------------------------------
# The translation exists, and the universal function for codes.
# ---------------------------------------------------------------------------
def _prtrex():
    pf = Pf()
    eid = pf.add("eqid", [], f"{UC} = {UC}")
    exs, levels = [], []
    ctx = TT
    combos = [("P", GP, "prtrpa", "f"), ("K", GC, "prtrco", "g"),
              ("R", GR, "prtrrc", "h"), ("M", GM, "prtrmn", "k")]
    bodies = {}
    for F, G, lab, var in combos:
        ex = pf.add(lab, [eid], EK(G))
        body = f"A. x e. NN0 ( LamFn ` ( k ` x ) ) = {G}"
        if var != "k":
            nb = _swap(body, "k", var)
            cb = pf.add("cbvrexvw", [subst_bi(pf, "k", var, body)],
                        f"( E. k e. PrimRec {body} <-> E. {var} e. PrimRec "
                        f"{nb} )")
            ex = pf.add("mpbi", [ex, cb], f"E. {var} e. PrimRec {nb}")
            body = nb
        levels.append((ctx, ex))
        ctx = pf.ext(pf.ext(ctx, f"{var} e. PrimRec"), body)
        bodies[F] = (var, body)
    for (A, k), var in zip(BASE, "bquz"):
        pp = pf.add("ax-mp", [pf.lem(C.DIG[k]), pf.lem("prevalpartrec", C=k)],
                    f"( PREval ` {k} ) e. PartRec")
        l1 = pf.add("eleq2i", [pf.lem("lamdefeq")],
                    f"( ( PREval ` {k} ) e. LamDef <-> ( PREval ` {k} ) e. "
                    "PartRec )")
        ld = pf.add("mpbir", [pp, l1], f"( PREval ` {k} ) e. LamDef")
        body = f"( PREval ` {k} ) = ( LamFn ` {var} )"
        ex = pf.add("mpbi", [ld, pf.lem("ellamdef", F=f"( PREval ` {k} )",
                                        t=var)], f"E. {var} e. NN0 {body}")
        levels.append((ctx, ex))
        ctx = pf.ext(pf.ext(ctx, f"{var} e. NN0"), body)
        bodies[A] = (var, body)
    PHIU = _swap(PHI, "U", UC)
    ex = pf.add("univsmn", [eid], f"E. s e. PrimRec {PHIU}")
    levels.append((ctx, ex))
    ctx = pf.ext(pf.ext(ctx, "s e. PrimRec"), PHIU)
    hss = pf.add("jca", [pf.need(ctx, "s e. PrimRec"), pf.need(ctx, PHIU)],
                 imp(ctx, f"( s e. PrimRec /\\ {PHIU} )"))
    WI = _swap(WW, "U", UC)
    for a, b in (("P", "f"), ("K", "g"), ("R", "h"), ("M", "k"), ("A", "b"),
                 ("B", "q"), ("C", "u"), ("D", "z")):
        WI = _swap(WI, a, b)
    weq = pf.add("eqid", [], f"{WI} = {WI}")
    hs = [eid, hss]
    for F, _ in CMB:
        var, body = bodies[F]
        hs.append(pf.add("jca", [pf.need(ctx, f"{var} e. PrimRec"),
                                 pf.need(ctx, body)],
                         imp(ctx, f"( {var} e. PrimRec /\\ {body} )")))
    for A, _ in BASE:
        var, body = bodies[A]
        hs.append(pf.add("jca", [pf.need(ctx, f"{var} e. NN0"),
                                 pf.need(ctx, body)],
                         imp(ctx, f"( {var} e. NN0 /\\ {body} )")))
    z = pf.add("prtrlem", hs, imp(ctx, imp(f"{WI} = {WI}", GOALT)))
    z = pf.add("mpi", [weq, z], imp(ctx, GOALT))
    for c0, ex in reversed(levels):
        z = pf.add("r19.29a", [z, pf.a1i(c0, ex)], imp(c0, GOALT))
    q = pf.add("mptru", [z], GOALT)
    return T("prtrex",
             "There is a primitive recursive translation ` t ` from the codes "
             "of ~ df-preval to lambda terms:  the lambda term "
             "` ( t `` c ) ` defines the partial recursive function with "
             "code ` c ` .  By ~ prtrlem with the combinators ~ prtrpa , "
             "~ prtrco , ~ prtrrc and ~ prtrmn .", GOALT,
             done(pf, TT, q, GOALT),
             dv=["$d b f g h k q u x z s $.",
                 "$d b f g h k q u x z s t c a e n y $.",
                 "$d m p t c x a e n s y $.", "$d r b f g h k q u z $.",
                 "$d m p b f g h k q u z $.",
                 "$d r a c e n s t x y m p $."])


prtrex = _prtrex()

PUB = "( ( p e. NN0 /\\ m e. NN0 ) /\\ ( NC2nd ` p ) ( PREval ` ( NC1st ` p ) ) m )"


def _prunivbr0():
    pf = Pf()
    X2 = "( p = A /\\ m = B )"
    sp = pf.add("simpl", [], imp(X2, "p = A"))
    sm = pf.add("simpr", [], imp(X2, "m = B"))
    c1, _ = pf.cong(X2, parse("( NC2nd ` p )"), {"p": (sp, "A")})
    c2, _ = pf.cong(X2, parse("( PREval ` ( NC1st ` p ) )"), {"p": (sp, "A")})
    BA = "( NC2nd ` A ) ( PREval ` ( NC1st ` A ) ) B"
    h = pf.add("breq123d", [c1, c2, sm], imp(
        X2, f"( ( NC2nd ` p ) ( PREval ` ( NC1st ` p ) ) m <-> {BA} )"))
    concl = f"( A PRUniv B <-> ( ( A e. NN0 /\\ B e. NN0 ) /\\ {BA} ) )"
    q = pf.add("brab2a", [h, pf.lem("df-pruniv")], concl)
    return T("prunivbr0",
             "The universal function ~ df-pruniv for the codes, as a "
             "relation:  it relates ` A ` to ` B ` when the function with "
             "code ` ( NC1st `` A ) ` relates ` ( NC2nd `` A ) ` to ` B ` .",
             concl, done(pf, "", q, concl), dv=["$d m p A $.", "$d m p B $."])


prunivbr0 = _prunivbr0()


def _prtrbrcl():
    pf = Pf()
    K = "( F e. PartRec /\\ A F B )"
    fp = pf.put(K, "F e. PartRec", pf.add("simpl", [], imp(K, "F e. PartRec")))
    ab = pf.add("simpr", [], imp(K, "A F B"))
    fu = pf.use(K, "partrecfun", [fp], F="F")
    rl = pf.use(K, "funrel", [fu], A="F")
    ad = pf.use(K, "releldm", [rl, ab], R="F", A="A", B="B")
    ds = pf.use(K, "partrecdmss", [fp], F="F")
    an = pf.add("sseldd", [ds, ad], imp(K, "A e. NN0"))
    fv0 = pf.use(K, "funbrfv", [fu], F="F", A="A", B="B")
    fv = pf.add("mpd", [ab, fv0], imp(K, "( F ` A ) = B"))
    fc = pf.use(K, "partrecfvcl", [fp, ad], F="F", N="A")
    bn = pf.add("eqeltrrd", [fv, fc], imp(K, "B e. NN0"))
    concl = imp(K, "( A e. NN0 /\\ B e. NN0 )")
    q = pf.add("jca", [an, bn], concl)
    return T("prtrbrcl",
             "A partial recursive function relates only nonnegative "
             "integers.", concl, done(pf, K, q, concl))


prtrbrcl = _prtrbrcl()


def _prunivbr():
    pf = Pf()
    K = "( C e. NN0 /\\ N e. NN0 )"
    pf.put(K, "C e. NN0", pf.add("simpl", [], imp(K, "C e. NN0")))
    pf.put(K, "N e. NN0", pf.add("simpr", [], imp(K, "N e. NN0")))
    P = "( C NCPair N )"
    B0 = f"( NC2nd ` {P} ) ( PREval ` ( NC1st ` {P} ) ) M"
    Y = "N ( PREval ` C ) M"
    NN = f"( {P} e. NN0 /\\ M e. NN0 )"
    b0 = pf.lem("prunivbr0", A=P, B="M")
    n2 = pf.use(K, "nc2ndpair", [pf.nn0(K, "C"), pf.nn0(K, "N")], A="C",
                B="N")
    n1 = pf.use(K, "nc1stpair", [pf.nn0(K, "C"), pf.nn0(K, "N")], A="C",
                B="N")
    e1 = pf.add("fveq2d", [n1], imp(K, f"( PREval ` ( NC1st ` {P} ) ) = "
                                    "( PREval ` C )"))
    h = pf.add("breq123d", [n2, e1, pf.add("eqidd", [], imp(K, "M = M"))],
               imp(K, f"( {B0} <-> {Y} )"))
    a2 = pf.add("anbi2d", [h], imp(K, f"( ( {NN} /\\ {B0} ) <-> "
                                   f"( {NN} /\\ {Y} ) )"))
    K1 = pf.ext(K, Y)
    pp = pf.use(K1, "prevalpartrec", [pf.need(K1, "C e. NN0")], C="C")
    bc = pf.use(K1, "prtrbrcl", [pp, pf.need(K1, Y)], F="( PREval ` C )",
                A="N", B="M")
    mn = pf.add("simprd", [bc], imp(K1, "M e. NN0"))
    nn = pf.add("jca", [pf.nn0(K1, P), mn], imp(K1, NN))
    d = pf.add("pm4.71rd", [pf.add("ex", [nn], imp(K, imp(Y, NN)))],
               imp(K, f"( {Y} <-> ( {NN} /\\ {Y} ) )"))
    t = pf.add("bitrd", [pf.a1i(K, b0), a2], imp(K, f"( {P} PRUniv M <-> "
                                                f"( {NN} /\\ {Y} ) )"))
    concl = imp(K, f"( {P} PRUniv M <-> {Y} )")
    q = pf.add("bitr4d", [t, d], concl)
    return T("prunivbr",
             "The universal function ~ df-pruniv for the codes relates the "
             "pair of a code ` C ` and an input ` N ` to ` M ` exactly when "
             "the function with code ` C ` relates ` N ` to ` M ` .", concl,
             done(pf, K, q, concl),
             dv=["$d m p C $.", "$d m p N $.", "$d m p M $."])


prunivbr = _prunivbr()

AT = "A. c e. NN0 ( LamFn ` ( t ` c ) ) = ( PREval ` c )"
GTB = "( ( t ` ( NC1st ` r ) ) NCPair ( NC2nd ` r ) )"
GT = f"( r e. NN0 |-> {GTB} )"


def _prtrunivlem():
    pf = Pf(hyps=[("u", UD)])
    Q = f"( t e. PrimRec /\\ {AT} )"
    pf.put(Q, "t e. PrimRec", pf.add("simpl", [], imp(Q, "t e. PrimRec")))
    pf.put(Q, AT, pf.add("simpr", [], imp(Q, AT)))
    pf.put(Q, "t : NN0 --> NN0", pf.use(Q, "primrecf", [pf.need(
        Q, "t e. PrimRec")], F="t"))
    g = MapF(pf, GTB, ctx=Q, var="r")
    OP = f"{{ <. p , m >. | {PUB} }}"
    rel1 = pf.add("mpbir", [pf.lem("relopab", x="p", y="m", ph=PUB),
                            pf.add("releqi", [pf.lem("df-pruniv")],
                                   f"( Rel PRUniv <-> Rel {OP} )")],
                  "Rel PRUniv")
    rel2 = pf.lem("relco", A="U", B=GT)
    LHS = "x PRUniv y"
    RHS = f"x ( U o. {GT} ) y"
    Bx = "( NC2nd ` x ) ( PREval ` ( NC1st ` x ) ) y"
    NN = "( x e. NN0 /\\ y e. NN0 )"
    b0 = pf.lem("prunivbr0", A="x", B="y")
    b1 = pf.add("biimpi", [b0], imp(LHS, f"( {NN} /\\ {Bx} )"))
    a = pf.a1i(Q, pf.add("simplld", [b1], imp(LHS, "x e. NN0")))
    br = pf.use(Q, "prtrbrco", [pf.need(Q, f"Fun {GT}"), pf.a1i(
        Q, pf.lem("vex", x="x"))], G=GT, X="x", V="_V", H="U", y="y")
    Qb = pf.ext(Q, RHS)
    xd = pf.add("simpld", [pf.add("mpbid", [pf.need(Qb, RHS), pf.add(
        "adantr", [br], imp(Qb, f"( {RHS} <-> ( x e. dom {GT} /\\ "
                            f"( {GT} ` x ) U y ) )"))], imp(
        Qb, f"( x e. dom {GT} /\\ ( {GT} ` x ) U y )"))],
        imp(Qb, f"x e. dom {GT}"))
    xn = pf.add("eleqtrd", [xd, pf.need(Qb, f"dom {GT} = NN0")],
                imp(Qb, "x e. NN0"))
    b = pf.add("ex", [xn], imp(Q, imp(RHS, "x e. NN0")))
    Q1 = pf.ext(Q, "x e. NN0")
    X1, X2 = "( NC1st ` x )", "( NC2nd ` x )"
    TX = f"( t ` {X1} )"
    r1, v = brmpt(pf, Q1, "U", g, "x", "y")
    r2 = pf.use(Q1, "univbr", [pf.nn0(Q1, TX), pf.nn0(Q1, X2)], hyps=["u"],
                E=TX, N=X2, M="y")
    body = "( LamFn ` ( t ` c ) ) = ( PREval ` c )"
    h = subst_bi(pf, "c", X1, body)
    rs = pf.use(Q1, "rspcv", [pf.nn0(Q1, X1)], hyps=[h], x="c", A=X1,
                B="NN0", ph=body, ps=_swap(body, "c", X1))
    r3 = pf.add("mpd", [pf.need(Q1, AT), rs], imp(Q1, _swap(body, "c", X1)))
    r4 = pf.add("breqd", [r3], imp(Q1, f"( {X2} ( LamFn ` {TX} ) y <-> {Bx} )"))
    t1 = pf.add("bitrd", [r1, r2], imp(Q1, f"( {RHS} <-> {X2} ( LamFn ` {TX} "
                                       ") y )"))
    t2 = pf.add("bitrd", [t1, r4], imp(Q1, f"( {RHS} <-> {Bx} )"))
    Q1b = pf.ext(Q1, Bx)
    pp = pf.use(Q1b, "prevalpartrec", [pf.nn0(Q1b, X1)], C=X1)
    bc = pf.use(Q1b, "prtrbrcl", [pp, pf.need(Q1b, Bx)],
                F=f"( PREval ` {X1} )", A=X2, B="y")
    yn = pf.add("simprd", [bc], imp(Q1b, "y e. NN0"))
    nn = pf.add("jca", [pf.need(Q1b, "x e. NN0"), yn], imp(Q1b, NN))
    d = pf.add("pm4.71rd", [pf.add("ex", [nn], imp(Q1, imp(Bx, NN)))],
               imp(Q1, f"( {Bx} <-> ( {NN} /\\ {Bx} ) )"))
    t3 = pf.add("bitr4d", [pf.a1i(Q1, b0), d], imp(Q1, f"( {LHS} <-> {Bx} )"))
    t4 = pf.add("bitr4d", [t3, t2], imp(Q1, f"( {LHS} <-> {RHS} )"))
    c = pf.add("ex", [t4], imp(Q, imp("x e. NN0", f"( {LHS} <-> {RHS} )")))
    e = pf.add("pm5.21ndd", [a, b, c], imp(Q, f"( {LHS} <-> {RHS} )"))
    concl = imp(Q, f"PRUniv = ( U o. {GT} )")
    q = pf.add("eqbrrdv", [pf.a1i(Q, rel1), pf.a1i(Q, rel2), e], concl)
    return T("prtrunivlem",
             UTXT + "  Lemma for ~ prunivpartrec :  if the primitive "
             "recursive function ` t ` translates codes into lambda terms, "
             "then the universal function for the codes is the composition "
             "of ` U ` with the translation of the first component.", concl,
             done(pf, Q, q, concl), hyps=[("u", UD)],
             dv=["$d c r t x y $.", "$d m p c r t x y $.", "$d r x y U $.",
                 "$d m p $."])


prtrunivlem = _prtrunivlem()


def _prunivpartrec():
    pf = Pf()
    eid = pf.add("eqid", [], f"{UC} = {UC}")
    Q = pf.ext(pf.ext(TT, "t e. PrimRec"), AT)
    pf.put(Q, "t : NN0 --> NN0", pf.use(Q, "primrecf", [pf.need(
        Q, "t e. PrimRec")], F="t"))
    g = MapF(pf, GTB, ctx=Q, var="r")
    UG = f"( {UC} o. {GT} )"
    lm = pf.add("prtrunivlem", [eid], imp(f"( t e. PrimRec /\\ {AT} )",
                                          f"PRUniv = {UG}"))
    jj = pf.add("jca", [pf.need(Q, "t e. PrimRec"), pf.need(Q, AT)],
                imp(Q, f"( t e. PrimRec /\\ {AT} )"))
    eq = pf.add("syl", [jj, lm], imp(Q, f"PRUniv = {UG}"))
    up = pf.a1i(Q, pf.add("univpartrec", [eid], f"{UC} e. PartRec"))
    pr = pf.use(Q, "partrecco", [up, g.pr], F=UC, G=GT)
    z = pf.add("eqeltrd", [eq, pr], imp(Q, "PRUniv e. PartRec"))
    ex = pf.add("prtrex", [], f"E. t e. PrimRec {AT}")
    z = pf.add("r19.29a", [z, pf.a1i(TT, ex)], imp(TT, "PRUniv e. PartRec"))
    q = pf.add("mptru", [z], "PRUniv e. PartRec")
    th = T("prunivpartrec",
           "The universal function for the codes of partial recursive "
           "functions is partial recursive:  the function that maps the pair "
           "of a code and an input to the value of the coded function there "
           "is partial recursive.  By ~ prtrex and ~ prtrunivlem , with the "
           "universal function ~ univpartrec of lambda terms.",
           "PRUniv e. PartRec", done(pf, TT, q, "PRUniv e. PartRec"),
           dv=["$d c m p r t $."])
    th["lean"] = "Nat.Partrec.Code.eval__part"
    th["module"] = "Mathlib.Computability.PartrecCode"
    return th


prunivpartrec = _prunivpartrec()


def _prunivfv():
    pf = Pf()
    K = "( C e. NN0 /\\ N e. NN0 )"
    P = "( C NCPair N )"
    b = pf.lem("prunivbr", C="C", N="N", M="y")
    i = pf.add("iotabidv", [b], imp(K, f"( iota y {P} PRUniv y ) = "
                                    "( iota y N ( PREval ` C ) y )"))
    d1 = pf.lem("df-fv", F="PRUniv", A=P, x="y")
    d2 = pf.lem("df-fv", F="( PREval ` C )", A="N", x="y")
    concl = imp(K, f"( PRUniv ` {P} ) = ( ( PREval ` C ) ` N )")
    q = pf.trans(K, [pf.a1i(K, d1), i, pf.a1i(K, d2)])
    return T("prunivfv",
             "The value of the universal function ~ df-pruniv for the codes "
             "at the pair of a code ` C ` and an input ` N ` is the value of "
             "the function with code ` C ` at ` N ` .", concl,
             done(pf, K, q, concl),
             dv=["$d y C $.", "$d y N $.", "$d m p y $."])


prunivfv = _prunivfv()


def _prunivco():
    pf = Pf()
    K = "C e. NN0"
    pf.put(K, K, pf.add("id", [], imp(K, K)))
    g = MapF(pf, "( C NCPair n )", ctx=K, var="n")
    PG = f"( PRUniv o. {g.D} )"
    p1 = pf.use(K, "prevalpartrec", [pf.need(K, K)], C="C")
    p2 = pf.use(K, "partrecco", [pf.a1i(K, pf.lem("prunivpartrec")), g.pr],
                F="PRUniv", G=g.D)
    K1 = pf.ext(K, "i e. NN0")
    r1, v = brmpt(pf, K1, "PRUniv", g, "i", "j")
    r2 = pf.use(K1, "prunivbr", [pf.need(K1, K), pf.need(K1, "i e. NN0")],
                C="C", N="i", M="j")
    r3 = pf.add("bitrd", [r1, r2], imp(K1, f"( i {PG} j <-> "
                                       "i ( PREval ` C ) j )"))
    r4 = pf.add("bicomd", [r3], imp(K1, f"( i ( PREval ` C ) j <-> "
                                    f"i {PG} j )"))
    a1 = pf.add("alrimiv", [r4], imp(K1, f"A. j ( i ( PREval ` C ) j <-> "
                                     f"i {PG} j )"))
    a2 = pf.add("ralrimiva", [a1], imp(K, f"A. i e. NN0 A. j ( i ( PREval ` "
                                       f"C ) j <-> i {PG} j )"))
    concl = imp(K, f"( PREval ` C ) = {PG}")
    q = pf.use(K, "prtrpreq", [p1, p2, a2], F="( PREval ` C )", G=PG)
    return T("prunivco",
             "The partial recursive function with code ` C ` is the section "
             "of the universal function ~ df-pruniv at ` C ` .", concl,
             done(pf, K, q, concl), dv=["$d i j n C $.", "$d i j n $."])


prunivco = _prunivco()


def _prunivenum():
    pf = Pf()
    K = "f e. PartRec"
    G = "( PRUniv o. ( n e. NN0 |-> ( c NCPair n ) ) )"
    e1 = pf.add("biimpi", [pf.lem("partreccodeb", F="f")],
                imp(K, "E. c e. NN0 f = ( PREval ` c )"))
    pc = pf.lem("prunivco", C="c")
    Kc = f"( {K} /\\ c e. NN0 )"
    pc2 = pf.add("adantl", [pc], imp(Kc, f"( PREval ` c ) = {G}"))
    e2 = pf.add("eqeq2d", [pc2], imp(Kc, f"( f = ( PREval ` c ) <-> f = {G} )"))
    e3 = pf.add("biimpd", [e2], imp(Kc, imp("f = ( PREval ` c )", f"f = {G}")))
    e4 = pf.add("reximdva", [e3], imp(K, imp("E. c e. NN0 f = ( PREval ` c )",
                                             f"E. c e. NN0 f = {G}")))
    e5 = pf.add("mpd", [e1, e4], imp(K, f"E. c e. NN0 f = {G}"))
    concl = f"A. f e. PartRec E. c e. NN0 f = {G}"
    q = pf.add("rgen", [e5], concl)
    return T("prunivenum",
             "Every partial recursive function is a section of the universal "
             "function ~ df-pruniv for the codes, which is itself partial "
             "recursive by ~ prunivpartrec .  Compare ~ univenum for lambda "
             "terms.", concl, done(pf, "", q, concl), dv=["$d c f n $."])


prunivenum = _prunivenum()
