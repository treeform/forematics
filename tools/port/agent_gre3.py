"""Semantics of simultaneous substitution: the value ~ df-tvaln of a term
rewritten with ` TRewn ` and the satisfaction ~ df-satn of a formula
rewritten with ` FRewn ` are the value and satisfaction of the original
under the bound assignment induced by the substitution.  Terms by
induction with ~ stermind , formulas by induction with ~ sformind over all
levels, substitutions and assignments, and the numeral instance in the
standard model."""
import agent_gsem1 as T1
import agent_gsnd as G

AUTHOR = "opus"
INFRA = ("This is set.mm infrastructure for the semantics of arithmetic, "
         "with no Lean counterpart.")

M = "( ( Base ` W ) ^m NN0 )"
BW = "( Base ` W )"
SR = "W e. SRing"
BOUND = "a b c d e f g h i j k l m n o p q r s t u v w x y z"
CLASSES = "A B C E F L N S W X V"
DV = [f"$d {BOUND} $."] + [f"$d {BOUND} {c} $." for c in CLASSES.split()]
STD = "( CCfld |`s NN0 )"
LIFTS = "( ( BVar ` 0 ) Consn ( TBSh o. S ) )"
R = G.R
SAT = G.SAT
SATT = G.SATT
TV = G.TV
TVT = G.TVT
MB = G.MB
ST = G.ST
SF = G.SF


def thm(label, text, concl, steps, infra=True):
    if not concl.startswith("|- "):
        concl = "|- " + concl
    if infra:
        text = f"{text}  {INFRA}"
    return dict(label=label, lean=None, text=text, hyps=[], concl=concl,
                steps=steps, dvlines=DV)


def INDT(b, s, f):
    """The bound assignment induced by the substitution ` s ` ."""
    return ("mpt", "k", "NN0", TVT(b, ("fv", s, "k"), f))


def IND(b="B", s="S", f="F"):
    return R(INDT(b, s, f))


def LIFT(s):
    return f"( ( BVar ` 0 ) Consn ( TBSh o. {s} ) )"


def P0(s="S", lv="L", b="B", f="F"):
    return (f"( {SR} /\\ {s} : NN0 --> ( STerm ` {lv} ) /\\ ( {MB(b)} /\\ "
            f"{MB(f)} ) )")


def start(S, ph):
    """Context of ` P0 ` with the facts ` w ` , ` sf ` , ` bf ` , ` b ` ,
    ` f ` ."""
    c = G.Ctx(S, ph)
    c.add("w", "simp1", "", SR)
    c.add("sf", "simp2", "", "S : NN0 --> ( STerm ` L )")
    c.add("bf", "simp3", "", f"( {MB('B')} /\\ {MB('F')} )")
    c.add("b", "simpld", c.get("bf"), MB("B"))
    c.add("f", "simprd", c.get("bf"), MB("F"))
    return c


# 1. The induced assignment.

def asg():
    S = G.Steps()
    ph = P0()
    c = start(S, ph)
    ck = c.ext("k e. NN0", "k0")
    sk = S.add("ffvelcdmd", f"{ck.get('sf')} {ck.get('k0')}",
               f"( {ck.s} -> ( S ` k ) e. ( STerm ` L ) )")
    ck.put("sk", "( S ` k ) e. ( STerm ` L )", sk)
    Y = TV("B", "( S ` k )", "F")
    v = ck.thm("v", "tvalncl", ["w", "bf", "sk"], f"( ( {SR} /\\ ( "
               f"{MB('B')} /\\ {MB('F')} ) /\\ ( S ` k ) e. ( STerm ` L ) ) "
               f"-> {Y} e. {BW} )", f"{Y} e. {BW}")
    I = IND()
    f = S.add("fmptd", f"{v} " + S.add("eqid", "", f"{I} = {I}"),
              f"( {ph} -> {I} : NN0 --> {BW} )")
    b = S.add("fvexd", "", f"( {ph} -> {BW} e. _V )")
    n = S.add("a1i", S.add("nn0ex", ""), f"( {ph} -> NN0 e. _V )")
    S.add("elmapdd", f"{b} {n} {f}", f"( {ph} -> {I} e. {M} )")
    return thm("frewnsasg", "The values of the terms ` ( S `` k ) ` of a "
               "substitution into semiterms of level ` L ` under the "
               "assignments ` B ` and ` F ` form again an assignment of "
               "bound variables, the assignment induced by the "
               "substitution.  Used for ~ frewnstval and ~ frewnsat .",
               f"( {ph} -> {I} e. {M} )", S.steps)


# 2. Terms, by induction with ~ stermind .

def tvi2(ctor, Bv, Fv, args):
    m = {"V": "SRing", "B": Bv, "F": Fv, "M": M, "TV": T1.TV}
    m.update(dict(zip(["A", "C"], args)))
    return T1.inst(T1.TVS[ctor], m)


def sidev(c, sd, ctor, args):
    """As ` agent_gsem1.sidev ` , for a semiring ` W ` ."""
    S = c.S
    Bv, Fv, bfk, Tr = sd
    X = T1.cterm(ctor, args)
    if Tr:
        x2 = [Tr["wrap"](a) for a in args]
        e0 = Tr["eq"](c, ctor, args)
        _, s0 = S.cong(c.s, T1.vtree(Bv, Tr["wrap"](X), Fv),
                       {Tr["wrap"](X): (T1.cterm(ctor, x2), e0)})
        nns = [Tr["nn"](c, a) for a in args]
    else:
        x2, s0, nns = args, None, [c.get(a + "0") for a in args]
    keys = ["w", bfk]
    if nns:
        keys.append(S.add("jca", " ".join(nns)))
    e = T1.ap(c, keys, "tvaln" + ctor, tvi2(ctor, Bv, Fv, x2))
    return S.add("eqtrd", f"{s0} {e}") if s0 else e


def gconst(Ls, Rs, ctor):
    def f(c):
        l = sidev(c, Ls, ctor, [])
        r = sidev(c, Rs, ctor, [])
        return c.S.add("eqtr4d", f"{l} {r}")
    return f


def gop(Ls, Rs, ctor):
    def f(c):
        S = c.S
        l = sidev(c, Ls, ctor, ["a", "b"])
        r = sidev(c, Rs, ctor, ["a", "b"])
        la, lb = T1.wrapped(Ls, ["a", "b"])
        ra, rb = T1.wrapped(Rs, ["a", "b"])
        o = T1.OPW[ctor]
        m = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                  f"( {c.s} -> ( {T1.vt(Ls[0], la, Ls[1])} {o} "
                  f"{T1.vt(Ls[0], lb, Ls[1])} ) = ( {T1.vt(Rs[0], ra, Rs[1])} "
                  f"{o} {T1.vt(Rs[0], rb, Rs[1])} ) )")
        return S.add("eqtr4d", f"{S.add('eqtrd', f'{l} {m}')} {r}")
    return f


def rewtrans():
    """The transformation ` ( TRewn `` S ) ` ."""
    def wrap(x):
        return f"( ( TRewn ` S ) ` {x} )"

    def eq(c, ctor, args):
        if not args:
            X = T1.cterm(ctor, [])
            return T1.ap(c, ["sv"], f"trewn{ctor}",
                         f"( S e. _V -> {wrap(X)} = {X} )")
        return T1.ap(c, ["sv", "a0", "b0"], f"trewn{ctor}",
                     f"( ( S e. _V /\\ a e. NN0 /\\ b e. NN0 ) -> "
                     f"{wrap(T1.cterm(ctor, ['a', 'b']))} = "
                     f"{T1.cterm(ctor, [wrap('a'), wrap('b')])} )")

    def nn(c, v):
        s = T1.ap(c, [v + "S", "sf"], "trewncl", f"( ( {v} e. ( STerm ` N ) "
                  f"/\\ S : NN0 --> ( STerm ` L ) ) -> {wrap(v)} e. ( STerm "
                  "` L ) )")
        return T1.ap(c, [s], "stermelnn0", f"( {wrap(v)} e. ( STerm ` L ) "
                     f"-> {wrap(v)} e. NN0 )")
    return dict(wrap=wrap, eq=eq, nn=nn)


def tval():
    S = T1.Steps()
    p0 = P0()
    ph = f"( {p0} /\\ A e. ( STerm ` N ) )"
    base = T1.Ctx(S, ph)
    base.add("p", "simpl", "", p0)
    base.add("w", "simp1d", base.get("p"), SR)
    base.add("sf", "simp2d", base.get("p"), "S : NN0 --> ( STerm ` L )")
    base.add("bf", "simp3d", base.get("p"), f"( {MB('B')} /\\ {MB('F')} )")
    base.add("fm", "simprd", base.get("bf"), MB("F"))
    base.add("hA", "simpr", "", "A e. ( STerm ` N )")
    T1.ap(base, ["hA"], "stermdm", "( A e. ( STerm ` N ) -> N e. NN0 )", "n")
    nx = S.a1(ph, "nn0ex", "NN0 e. _V")
    T1.ap(base, ["sf", nx], "fex", "( ( S : NN0 --> ( STerm ` L ) /\\ NN0 e. "
          "_V ) -> S e. _V )", "sv")
    I = IND()
    T1.ap(base, ["w", "sf", "bf"], "frewnsasg", f"( {p0} -> {I} e. {M} )",
          "im")
    base.add("if", "jca", f"{base.get('im')} {base.get('fm')}",
             f"( {MB(I)} /\\ {MB('F')} )")
    Tr = rewtrans()
    Ls = ("B", "F", "bf", Tr)
    Rs = (I, "F", "if", None)
    P = ("eq", T1.vtree("B", ("fv", ("fv", "TRewn", "S"), "t")),
         T1.vtree(I, "t"))
    BS = ("ov", "B", ("fv", T1.TVT, ("fv", "S", "k")), "F")

    def indval(c, x):
        """Step ` ( c -> ( I ` x ) = ( B ( TV ` ( S ` x ) ) F ) ) ` ."""
        cs = f"k = {x}"
        i = S.add("id", "", f"( {cs} -> {cs} )")
        new, h = S.cong(cs, BS, {"k": (x, i)})
        q = S.add("eqid", "", f"{I} = {I}")
        e = S.add("ovexd", "", f"( {c.s} -> {T1.R(new)} e. _V )")
        return S.add("fvmptd3", f"{q} {h} {c.get('a0')} {e}",
                     f"( {c.s} -> ( {I} ` {x} ) = {T1.R(new)} )")

    def bv(c):
        k = Tr["wrap"]("( BVar ` a )")
        r1 = T1.ap(c, ["sv", "a0"], "trewnbvar", f"( ( S e. _V /\\ a e. NN0 "
                   f") -> {k} = ( S ` a ) )")
        _, s0 = S.cong(c.s, T1.vtree("B", k), {k: ("( S ` a )", r1)})
        e1 = T1.ap(c, ["w", "if", "a0"], "tvalnbvar",
                   tvi2("bvar", I, "F", ["a"]))
        e2 = indval(c, "a")
        return S.add("eqtr4d", f"{s0} {S.add('eqtrd', f'{e1} {e2}')}")

    def fv(c):
        k = Tr["wrap"]("( FVar ` a )")
        r1 = T1.ap(c, ["sv", "a0"], "trewnfvar", f"( ( S e. _V /\\ a e. NN0 "
                   f") -> {k} = ( FVar ` a ) )")
        _, s0 = S.cong(c.s, T1.vtree("B", k), {k: ("( FVar ` a )", r1)})
        e1 = T1.ap(c, ["w", "bf", "a0"], "tvalnfvar",
                   tvi2("fvar", "B", "F", ["a"]))
        e2 = T1.ap(c, ["w", "if", "a0"], "tvalnfvar",
                   tvi2("fvar", I, "F", ["a"]))
        return S.add("eqtr4d", f"{S.add('eqtrd', f'{s0} {e1}')} {e2}")

    cases = dict(bv=bv, fv=fv, zero=gconst(Ls, Rs, "zero"),
                 one=gconst(Ls, Rs, "one"), pln=gop(Ls, Rs, "pln"),
                 mun=gop(Ls, Rs, "mun"))
    st = T1.induct(S, base, "N", P, cases, "A", base.get("hA"))
    S.add("ex", st)
    eq = T1.R(T1.sub(P, {"t": "A"}))
    return thm("frewnstval", "The value ~ df-tvaln of a semiterm after the "
               "simultaneous substitution ~ df-trewn of the terms "
               "` ( S `` k ) ` for the bound variables is the value of the "
               "semiterm under the bound assignment induced by the "
               "substitution, see ~ frewnsasg .  Proved by structural "
               "induction with ~ stermind .",
               f"( {p0} -> ( A e. ( STerm ` N ) -> {eq} ) )", S.steps)


# 3. The induced assignment of the lifted substitution.

def lift():
    S = G.Steps()
    H = f"( ( {MB('B')} /\\ {MB('F')} ) /\\ X e. {BW} )"
    ph = f"( {SR} /\\ S : NN0 --> ( STerm ` L ) /\\ {H} )"
    c = G.Ctx(S, ph)
    c.add("w", "simp1", "", SR)
    c.add("sf", "simp2", "", "S : NN0 --> ( STerm ` L )")
    c.add("h", "simp3", "", H)
    c.add("bf", "simpld", c.get("h"), f"( {MB('B')} /\\ {MB('F')} )")
    c.add("x", "simprd", c.get("h"), f"X e. {BW}")
    c.add("b", "simpld", c.get("bf"), MB("B"))
    c.add("f", "simprd", c.get("bf"), MB("F"))
    XB = "( X Consn B )"
    L1 = "( L + 1 )"
    I0 = IND()
    I1 = IND(XB, LIFTS, "F")
    c.thm("xb", "consncl", ["x", "b"], f"( ( X e. {BW} /\\ {MB('B')} ) -> "
          f"{MB(XB)} )", MB(XB))
    c.pair("xbf", "xb", "f")
    c.thm("lf", "frewnliftf", ["sf"], f"( S : NN0 --> ( STerm ` L ) -> "
          f"{LIFTS} : NN0 --> ( STerm ` {L1} ) )",
          f"{LIFTS} : NN0 --> ( STerm ` {L1} )")
    c.thm("i1", "frewnsasg", ["w", "lf", "xbf"],
          f"( {P0(LIFTS, L1, XB, 'F')} -> {MB(I1)} )", MB(I1))
    c.thm("m0", "frewnsasg", ["w", "sf", "bf"], f"( {P0()} -> {MB(I0)} )",
          MB(I0))
    c.thm("i1f", "elmapi", ["i1"], f"( {MB(I1)} -> {I1} : NN0 --> {BW} )",
          f"{I1} : NN0 --> {BW}")
    c.thm("fn", "ffn", ["i1f"], f"( {I1} : NN0 --> {BW} -> {I1} Fn NN0 )",
          f"{I1} Fn NN0")
    nx = S.add("a1i", S.add("nn0ex", ""), f"( {ph} -> NN0 e. _V )")
    c.put("nx", "NN0 e. _V", nx)
    c.thm("sv", "fex", ["sf", "nx"], "( ( S : NN0 --> ( STerm ` L ) /\\ NN0 "
          "e. _V ) -> S e. _V )", "S e. _V")
    BODY = INDT(XB, LIFTS, "F")[3]

    def val(ctx, x, xk):
        cs = f"k = {x}"
        i = S.add("id", "", f"( {cs} -> {cs} )")
        new, h = S.cong(cs, BODY, {"k": (x, i)})
        q = S.add("eqid", "", f"{I1} = {I1}")
        e = S.add("ovexd", "", f"( {ctx.s} -> {R(new)} e. _V )")
        return S.add("fvmptd3", f"{q} {h} {xk} {e}",
                     f"( {ctx.s} -> ( {I1} ` {x} ) = {R(new)} )")
    # Index 0.
    z = S.add("a1i", S.add("0nn0", ""), f"( {ph} -> 0 e. NN0 )")
    c.put("z", "0 e. NN0", z)
    a = val(c, "0", z)
    l0 = c.thm("l0", "frewnlift0", ["sv"], f"( S e. _V -> ( {LIFTS} ` 0 ) = "
               "( BVar ` 0 ) )", f"( {LIFTS} ` 0 ) = ( BVar ` 0 )")
    t0 = f"( {LIFTS} ` 0 )"
    _, b = S.cong(c.s, TVT(XB, t0, "F"), {t0: ("( BVar ` 0 )", l0)})
    e = c.thm("e0", "tvalnbvar", ["w", "xbf", "z"], f"( ( {SR} /\\ ( "
              f"{MB(XB)} /\\ {MB('F')} ) /\\ 0 e. NN0 ) -> "
              f"{TV(XB, '( BVar ` 0 )', 'F')} = ( {XB} ` 0 ) )",
              f"{TV(XB, '( BVar ` 0 )', 'F')} = ( {XB} ` 0 )")
    d = c.thm("d0", "consn0", ["x", "b"], f"( ( X e. {BW} /\\ {MB('B')} ) -> "
              f"( {XB} ` 0 ) = X )", f"( {XB} ` 0 ) = X")
    f0 = S.add("eqtrd", f"{S.add('eqtrd', f'{a} {b}')} "
               f"{S.add('eqtrd', f'{e} {d}')}")
    # Index i + 1.
    ci = c.ext("i e. NN0", "i0")
    i1 = ci.thm("i1n", "peano2nn0", ["i0"], "( i e. NN0 -> ( i + 1 ) e. NN0 )",
                "( i + 1 ) e. NN0")
    a = val(ci, "( i + 1 )", i1)
    ci.thm("sfn", "ffn", ["sf"], "( S : NN0 --> ( STerm ` L ) -> S Fn NN0 )",
           "S Fn NN0")
    TS = "( TBSh ` ( S ` i ) )"
    lp = ci.thm("lp", "frewnliftp1", ["sfn", "i0"], f"( ( S Fn NN0 /\\ i e. "
                f"NN0 ) -> ( {LIFTS} ` ( i + 1 ) ) = {TS} )",
                f"( {LIFTS} ` ( i + 1 ) ) = {TS}")
    t1 = f"( {LIFTS} ` ( i + 1 ) )"
    _, b = S.cong(ci.s, TVT(XB, t1, "F"), {t1: (TS, lp)})
    e1 = S.add("eqtrd", f"{a} {b}")
    sk = S.add("ffvelcdmd", f"{ci.get('sf')} {ci.get('i0')}",
               f"( {ci.s} -> ( S ` i ) e. ( STerm ` L ) )")
    ci.put("si", "( S ` i ) e. ( STerm ` L )", sk)
    ci.pair("xs", "x", "si")
    e2 = ci.thm("sh", "tvalnsbsh", ["w", "bf", "xs"], f"( ( {SR} /\\ ( "
                f"{MB('B')} /\\ {MB('F')} ) /\\ ( X e. {BW} /\\ ( S ` i ) e. "
                f"( STerm ` L ) ) ) -> {TV('B', '( S ` i )', 'F')} = "
                f"{TV(XB, TS, 'F')} )",
                f"{TV('B', '( S ` i )', 'F')} = {TV(XB, TS, 'F')}")
    cs = "k = i"
    i = S.add("id", "", f"( {cs} -> {cs} )")
    new, h = S.cong(cs, INDT("B", "S", "F")[3], {"k": ("i", i)})
    q = S.add("eqid", "", f"{I0} = {I0}")
    e = S.add("ovexd", "", f"( {ci.s} -> {R(new)} e. _V )")
    e3 = S.add("fvmptd3", f"{q} {h} {ci.get('i0')} {e}",
               f"( {ci.s} -> ( {I0} ` i ) = {R(new)} )")
    v = S.add("eqtr4d", f"{S.add('eqtr4d', f'{e1} {e2}')} {e3}")
    al = S.add("ralrimiva", v, f"( {ph} -> A. i e. NN0 ( {I1} ` ( i + 1 ) ) "
               f"= ( {I0} ` i ) )")
    j1 = S.add("3jca", f"{c.get('fn')} {c.get('x')} {c.get('m0')}")
    j2 = S.add("jca", f"{f0} {al}")
    j = S.add("jca", f"{j1} {j2}")
    S.via("syl", j, "frewnxconsneq",
          f"( ( ( {I1} Fn NN0 /\\ X e. {BW} /\\ {MB(I0)} ) /\\ ( ( {I1} ` 0 "
          f") = X /\\ A. i e. NN0 ( {I1} ` ( i + 1 ) ) = ( {I0} ` i ) ) ) -> "
          f"{I1} = ( X Consn {I0} ) )")
    return thm("frewnslift", "The assignment induced by the lift "
               "` ( ( BVar `` 0 ) Consn ( TBSh o. S ) ) ` of a substitution, "
               "used by ~ df-frewn under a quantifier, with the bound "
               "assignment extended by ` X ` , is the induced assignment of "
               "the substitution extended by ` X ` , by ~ tvalnbvar , "
               "~ consn0 and ~ tvalnsbsh .  Lemma for ~ frewnsquant .",
               f"( {ph} -> {I1} = ( X Consn {I0} ) )", S.steps)


# 4. Formulas, by induction with ~ sformind .  The property: for every
# level ` l ` , substitution ` s ` into semiterms of level ` l ` and
# assignments ` v ` , ` t ` , the rewritten code is satisfied exactly when
# the code is satisfied with the induced bound assignment.

def SMAPT(lv):
    return ("ov", ("fv", "STerm", lv), "^m", "NN0")


def QT(L, X, vs=("l", "s", "v", "t")):
    lv, s, v, t = vs
    return ("ral", lv, "NN0", ("ral", s, SMAPT(lv), ("ral", v, M, (
        "ral", t, M, ("bi", ("br", v, SATT(("fv", ("fv", "FRewn", X), s)),
                             t), ("br", INDT(v, s, t), SATT(X), t))))))


def Q(L, X):
    return R(QT(L, X))


FRESH = ("c", "d", "g", "h")
SFL = "s : NN0 --> ( STerm ` l )"
VT = f"( {MB('v')} /\\ {MB('t')} )"
IV = IND("v", "s", "t")


def qopen(base):
    """Contexts for ` l ` , ` s ` , ` v ` , ` t ` with the induced
    assignment and its membership."""
    c, _ = G.intro(base, QT("N", "A"), 4)
    SM = R(SMAPT("l"))
    c.thm("sf", "elmapi", ["sm"], f"( s e. {SM} -> {SFL} )", SFL)
    c.thm("sn", "frewnlemmap", ["sm"], f"( s e. {SM} -> s e. ( NN0 ^m NN0 "
          ") )", "s e. ( NN0 ^m NN0 )")
    c.pair("vt", "vm", "tm")
    c.thm("im", "frewnsasg", ["w", "sf", "vt"], f"( {P0('s', 'l', 'v', 't')} "
          f"-> {MB(IV)} )", MB(IV))
    c.pair("it", "im", "tm")
    return c


def fr_atom():
    S = G.Steps()
    P = f"( {SR} /\\ {ST('A')} /\\ {ST('C')} )"
    base = G.Ctx(S, P)
    base.add("w", "simp1", "", SR)
    base.add("sA", "simp2", "", ST("A"))
    base.add("sC", "simp3", "", ST("C"))
    for X in "AC":
        G.tnn0(base, "s" + X, X, "N", X + "0")
    base.pair("AC", "A0", "C0")
    c = qopen(base)
    TR = {X: f"( ( TRewn ` s ) ` {X} )" for X in "AC"}
    tv = {}
    for X in "AC":
        c.thm("r" + X, "trewncl", ["s" + X, "sf"], f"( ( {ST(X)} /\\ {SFL} ) "
              f"-> {ST(TR[X], 'l')} )", ST(TR[X], "l"))
        G.tnn0(c, "r" + X, TR[X], "l", "r0" + X)
        EQ = f"{TV('v', TR[X], 't')} = {TV(IV, X, 't')}"
        e = c.thm("q" + X, "frewnstval", ["w", "sf", "vt"],
                  f"( {P0('s', 'l', 'v', 't')} -> ( {ST(X)} -> {EQ} ) )",
                  f"( {ST(X)} -> {EQ} )")
        tv[X] = S.add("mpd", f"{c.get('s' + X)} {e}")
    c.pair("rAC", "r0A", "r0C")
    res = []
    for k, op in G.ATOMS:
        X = f"( A {op} C )"
        Y = f"( {TR['A']} {op} {TR['C']} )"
        LX = f"( ( FRewn ` {X} ) ` s )"
        c.thm("e" + k, f"frewn{k}", ["sn", "AC", "rAC"],
              f"( ( s e. ( NN0 ^m NN0 ) /\\ ( A e. NN0 /\\ C e. NN0 ) /\\ ( "
              f"{TR['A']} e. NN0 /\\ {TR['C']} e. NN0 ) ) -> {LX} = {Y} )",
              f"{LX} = {Y}")
        l1 = G.rewsat(c, c.get("e" + k), "v", LX, Y, "t")
        e = S.via("syl3anc", c.g("w", "r0A", "r0C"), f"satn{k}b",
                  G.satb(k, op, "v", "t", TR["A"], TR["C"], "SRing"))
        X0 = (TV("v", TR["A"], "t"), TV("v", TR["C"], "t"))
        X1 = (TV(IV, "A", "t"), TV(IV, "C", "t"))
        l2 = G.drop(c, e, "vt", G.XATOM(k, *X0))
        mid = G.atomrel(c, k, tv["A"], tv["C"], X0, X1)
        e = S.via("syl3anc", c.g("w", "A0", "C0"), f"satn{k}b",
                  G.satb(k, op, IV, "t", "A", "C", "SRing"))
        rr = G.drop(c, e, "it", G.XATOM(k, *X1))
        res.append(G.close(S, G.chain(S, l1, l2, mid, rr), 4))
    G.conj4(S, res)
    Xs = [Q("N", f"( A {op} C )") for _, op in G.ATOMS]
    return thm("frewnsatom", "Satisfaction of the simultaneous substitution "
               "in an atom is satisfaction of the atom with the induced "
               "bound assignment, by ~ frewnstval .  Lemma for "
               "~ frewnsind .",
               f"( {P} -> ( ( {Xs[0]} /\\ {Xs[1]} ) /\\ ( {Xs[2]} /\\ "
               f"{Xs[3]} ) ) )", S.steps)


def fr_const():
    S = G.Steps()
    base = G.Ctx(S, SR)
    base.add("w", "id", "", SR)
    c = qopen(base)
    res = []
    for C, ref in (("T.n", "frewntop"), ("F.n", "frewnbot")):
        LX = f"( ( FRewn ` {C} ) ` s )"
        c.thm("e" + C, ref, ["sn"], f"( s e. ( NN0 ^m NN0 ) -> {LX} = {C} )",
              f"{LX} = {C}")
        l1 = G.rewsat(c, c.get("e" + C), "v", LX, C, "t")
        if C == "T.n":
            sides = []
            for b, mk in (("v", "vt"), (IV, "it")):
                e = S.via("syl", c.get("w"), "satntopb", f"( {SR} -> ( {b} "
                          f"{SAT(C)} t <-> ( {MB(b)} /\\ {MB('t')} ) ) )")
                sides.append(S.add("mpbird", f"{c.get(mk)} {e}"))
            x = S.add("2thd", " ".join(sides))
        else:
            sides = [S.via("syl", c.get("w"), "satnbotb", f"( {SR} -> -. "
                           f"{b} {SAT(C)} t )") for b in ("v", IV)]
            x = S.add("2falsed", " ".join(sides))
        res.append(G.close(S, S.add("bitrd", f"{l1} {x}"), 4))
    S.add("jca", " ".join(res))
    return thm("frewnsconst", "Simultaneous substitution does not change "
               "true and false, and their satisfaction does not depend on "
               "the bound assignment.  Lemma for ~ frewnsind .",
               f"( {SR} -> ( {Q('N', 'T.n')} /\\ {Q('N', 'F.n')} ) )",
               S.steps)


def fr_bin():
    S = G.Steps()
    P = f"( {SR} /\\ {SF('A')} /\\ {SF('C')} )"
    rA, hA = G.rename(S, QT("N", "A"), list(FRESH))
    rC, hC = G.rename(S, QT("N", "C"), list(FRESH))
    IH = f"( {Q('N', 'A')} /\\ {Q('N', 'C')} )"
    IHR = f"( {R(rA)} /\\ {R(rC)} )"
    base = G.Ctx(S, f"( {P} /\\ {IHR} )")
    base.add("P", "simpl", "", P)
    base.add("w", "simp1d", base.get("P"), SR)
    base.add("fA", "simp2d", base.get("P"), SF("A"))
    base.add("fC", "simp3d", base.get("P"), SF("C"))
    base.add("ih", "simpr", "", IHR)
    base.add("ihA", "simpld", base.get("ih"), R(rA))
    base.add("ihC", "simprd", base.get("ih"), R(rC))
    for X in "AC":
        G.nn0of(base, "f" + X, X, "N", X + "0")
    base.pair("AC", "A0", "C0")
    c = qopen(base)
    FR = {X: f"( ( FRewn ` {X} ) ` s )" for X in "AC"}
    for X in "AC":
        c.thm("q" + X, "frewncl", ["f" + X, "sf"], f"( ( {SF(X)} /\\ {SFL} ) "
              f"-> {SF(FR[X], 'l')} )", SF(FR[X], "l"))
        G.nn0of(c, "q" + X, FR[X], "l", "q0" + X)
    c.pair("qAC", "q0A", "q0C")
    ih = {}
    for X, r in (("A", rA), ("C", rC)):
        ih[X], _ = G.inst(c, c.get("ih" + X), r, [
            ("l", c.get("lm")), ("s", c.get("sm")), ("v", c.get("vm")),
            ("t", c.get("tm"))])
    res = []
    for k, op, ref in G.BINS:
        X = f"( A {op} C )"
        Y = f"( {FR['A']} {op} {FR['C']} )"
        LX = f"( ( FRewn ` {X} ) ` s )"
        c.thm("e" + k, f"frewn{k}", ["sn", "AC", "qAC"],
              f"( ( s e. ( NN0 ^m NN0 ) /\\ ( A e. NN0 /\\ C e. NN0 ) /\\ ( "
              f"{FR['A']} e. NN0 /\\ {FR['C']} e. NN0 ) ) -> {LX} = {Y} )",
              f"{LX} = {Y}")
        l1 = G.rewsat(c, c.get("e" + k), "v", LX, Y, "t")
        l2 = S.via("syl3anc", c.g("w", "q0A", "q0C"), f"satn{k}b",
                   G.satb(k, op, "v", "t", FR["A"], FR["C"], "SRing"))
        mid = S.add(ref, f"{ih['A']} {ih['C']}")
        rr = S.via("syl3anc", c.g("w", "A0", "C0"), f"satn{k}b",
                   G.satb(k, op, IV, "t", "A", "C", "SRing"))
        res.append(G.close(S, G.chain(S, l1, l2, mid, rr), 4))
    fin = S.add("ex", S.add("jca", " ".join(res)))
    Xs = [Q("N", f"( A {op} C )") for _, op, _ in G.BINS]
    CON = f"( {Xs[0]} /\\ {Xs[1]} )"
    bb = S.add("imbi1i", S.add("anbi12i", f"{hA} {hC}"),
               f"( ( {IH} -> {CON} ) <-> ( {IHR} -> {CON} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm("frewnsbin", "Satisfaction of the simultaneous substitution "
               "in a conjunction or a disjunction is satisfaction with the "
               "induced bound assignment if this holds for the parts.  "
               "Lemma for ~ frewnsind .",
               f"( {P} -> ( {IH} -> {CON} ) )", S.steps)


def fr_quant():
    S = G.Steps()
    N1 = "( N + 1 )"
    P = f"( {SR} /\\ N e. NN0 /\\ {SF('A', N1)} )"
    rA, hA = G.rename(S, QT(N1, "A"), list(FRESH))
    IH = Q(N1, "A")
    base = G.Ctx(S, f"( {P} /\\ {R(rA)} )")
    base.add("P", "simpl", "", P)
    base.add("w", "simp1d", base.get("P"), SR)
    base.add("fA", "simp3d", base.get("P"), SF("A", N1))
    base.add("ihA", "simpr", "", R(rA))
    G.nn0of(base, "fA", "A", N1, "A0")
    c = qopen(base)
    L1 = "( l + 1 )"
    LS = LIFT("s")
    c.thm("l1", "peano2nn0", ["lm"], f"( l e. NN0 -> {L1} e. NN0 )",
          f"{L1} e. NN0")
    c.thm("lf", "frewnliftf", ["sf"], f"( {SFL} -> {LS} : NN0 --> ( STerm "
          f"` {L1} ) )", f"{LS} : NN0 --> ( STerm ` {L1} )")
    sv = S.add("fvexd", "", f"( {c.s} -> ( STerm ` {L1} ) e. _V )")
    nx = S.add("a1i", S.add("nn0ex", ""), f"( {c.s} -> NN0 e. _V )")
    c.put("lmap", f"{LS} e. {R(SMAPT(L1))}", S.add(
        "elmapdd", f"{sv} {nx} {c.get('lf')}",
        f"( {c.s} -> {LS} e. {R(SMAPT(L1))} )"))
    Y = f"( ( FRewn ` A ) ` {LS} )"
    c.thm("y", "frewncl", ["fA", "lf"], f"( ( {SF('A', N1)} /\\ {LS} : NN0 "
          f"--> ( STerm ` {L1} ) ) -> {SF(Y, L1)} )", SF(Y, L1))
    G.nn0of(c, "y", Y, L1, "y0")
    ca = c.ext(f"a e. {BW}", "a")
    AV = "( a Consn v )"
    ca.thm("av", "consncl", ["a", "vm"], f"( ( a e. {BW} /\\ {MB('v')} ) -> "
           f"{MB(AV)} )", MB(AV))
    ih, _ = G.inst(ca, ca.get("ihA"), rA, [
        (L1, ca.get("l1")), (LS, ca.get("lmap")), (AV, ca.get("av")),
        ("t", ca.get("tm"))])
    I1 = IND(AV, LS, "t")
    RU = f"( a Consn {IV} )"
    ca.pair("vta", "vt", "a")
    ue = ca.thm("ue", "frewnslift", ["w", "sf", "vta"],
                f"( ( {SR} /\\ {SFL} /\\ ( {VT} /\\ a e. {BW} ) ) -> {I1} = "
                f"{RU} )", f"{I1} = {RU}")
    e2 = S.add("breq1d", ue, f"( {ca.s} -> ( {I1} {SAT('A')} t <-> {RU} "
               f"{SAT('A')} t ) )")
    mida = S.add("bitrd", f"{ih} {e2}")
    res = []
    for k, q, ref, _ in G.QS:
        X = f"( {q} ` A )"
        LX = f"( ( FRewn ` {X} ) ` s )"
        QY = f"( {q} ` {Y} )"
        c.thm("e" + k, f"frewn{k}", ["sn", "A0", "y0"],
              f"( ( s e. ( NN0 ^m NN0 ) /\\ A e. NN0 /\\ {Y} e. NN0 ) -> "
              f"{LX} = {QY} )", f"{LX} = {QY}")
        l1 = G.rewsat(c, c.get("e" + k), "v", LX, QY, "t")
        body, st = G.satq(k, q, "v", "t", Y, "SRing")
        e = S.via("syl2anc", c.g("w", "y0"), f"satn{k}b", st)
        l2 = G.drop(c, e, "vt", body)
        mid = S.add(ref, mida)
        body, st = G.satq(k, q, IV, "t", "A", "SRing")
        e = S.via("syl2anc", c.g("w", "A0"), f"satn{k}b", st)
        rr = G.drop(c, e, "it", body)
        res.append(G.close(S, G.chain(S, l1, l2, mid, rr), 4))
    fin = S.add("ex", S.add("jca", " ".join(res)))
    Xs = [Q("N", f"( {q} ` A )") for _, q, _, _ in G.QS]
    CON = f"( {Xs[0]} /\\ {Xs[1]} )"
    bb = S.add("imbi1i", hA, f"( ( {IH} -> {CON} ) <-> ( {R(rA)} -> "
               f"{CON} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm("frewnsquant", "Satisfaction of the simultaneous "
               "substitution in a quantification is satisfaction with the "
               "induced bound assignment if this holds for the body at all "
               "levels, using the lifted substitution and ~ frewnslift .  "
               "Lemma for ~ frewnsind .",
               f"( {P} -> ( {IH} -> {CON} ) )", S.steps)


def fr_final():
    S = G.Steps()
    p0 = P0()
    ph = f"( {p0} /\\ {SF('A')} )"
    c = G.Ctx(S, ph)
    c.add("p", "simpl", "", p0)
    c.add("w", "simp1d", c.get("p"), SR)
    c.add("sf", "simp2d", c.get("p"), "S : NN0 --> ( STerm ` L )")
    c.add("bf", "simp3d", c.get("p"), f"( {MB('B')} /\\ {MB('F')} )")
    c.add("b", "simpld", c.get("bf"), MB("B"))
    c.add("f", "simprd", c.get("bf"), MB("F"))
    c.add("a", "simpr", "", SF("A"))
    q = c.thm("q", "frewnsind", ["w", "a"], f"( ( {SR} /\\ {SF('A')} ) -> "
              f"{Q('N', 'A')} )", Q("N", "A"))
    z = S.add("a1i", S.add("0nn0", ""), f"( {ph} -> 0 e. NN0 )")
    s0 = S.add("ffvelcdmd", f"{c.get('sf')} {z}",
               f"( {ph} -> ( S ` 0 ) e. ( STerm ` L ) )")
    lv = S.via("syl", s0, "stermdm", "( ( S ` 0 ) e. ( STerm ` L ) -> L e. "
               "NN0 )")
    sv = S.add("fvexd", "", f"( {ph} -> ( STerm ` L ) e. _V )")
    nx = S.add("a1i", S.add("nn0ex", ""), f"( {ph} -> NN0 e. _V )")
    sm = S.add("elmapdd", f"{sv} {nx} {c.get('sf')}",
               f"( {ph} -> S e. {R(SMAPT('L'))} )")
    r, _ = G.inst(c, q, QT("N", "A"), [("L", lv), ("S", sm),
                                        ("B", c.get("b")), ("F", c.get("f"))])
    S.add("ex", r)
    return thm("frewnsat", "Substitution lemma for simultaneous "
               "substitution: the simultaneous substitution ~ df-frewn of "
               "the semiterms ` ( S `` k ) ` of level ` L ` for the bound "
               "variables of a semiformula is satisfied exactly when the "
               "semiformula is satisfied with the bound assignment that "
               "sends ` k ` to the value of ` ( S `` k ) ` .",
               f"( {p0} -> ( {SF('A')} -> ( B {SAT('( ( FRewn ` A ) ` S )')} "
               f"F <-> {IND()} {SAT('A')} F ) ) )", S.steps, infra=False)


# 5. Numerals in the standard model.

def SATS(X):
    return f"( ( Satn ` {STD} ) ` {X} )"


def num():
    S = G.Steps()
    NM = "( NN0 ^m NN0 )"
    MS = f"( ( Base ` {STD} ) ^m NN0 )"
    BFn = f"( B e. {NM} /\\ F e. {NM} )"
    ph = f"( E : NN0 --> NN0 /\\ {SF('A')} /\\ {BFn} )"
    c = G.Ctx(S, ph)
    c.add("e", "simp1", "", "E : NN0 --> NN0")
    c.add("a", "simp2", "", SF("A"))
    c.add("bf", "simp3", "", BFn)
    c.add("b", "simpld", c.get("bf"), f"B e. {NM}")
    c.add("f", "simprd", c.get("bf"), f"F e. {NM}")
    NE = "( Numn o. E )"
    c.put("nf", "Numn : NN0 --> NN0", S.add("a1i", S.add("numnf", ""),
          f"( {ph} -> Numn : NN0 --> NN0 )"))
    c.thm("co", "fco", ["nf", "e"], f"( ( Numn : NN0 --> NN0 /\\ E : NN0 --> "
          f"NN0 ) -> {NE} : NN0 --> NN0 )", f"{NE} : NN0 --> NN0")
    c.thm("fn", "ffn", ["co"], f"( {NE} : NN0 --> NN0 -> {NE} Fn NN0 )",
          f"{NE} Fn NN0")
    ck = c.ext("k e. NN0", "k0")
    v = ck.thm("v", "fvco3", ["e", "k0"], f"( ( E : NN0 --> NN0 /\\ k e. NN0 "
               f") -> ( {NE} ` k ) = ( Numn ` ( E ` k ) ) )",
               f"( {NE} ` k ) = ( Numn ` ( E ` k ) )")
    ck.put("ek", "( E ` k ) e. NN0", S.add(
        "ffvelcdmd", f"{ck.get('e')} {ck.get('k0')}",
        f"( {ck.s} -> ( E ` k ) e. NN0 )"))
    ck.put("z0", "0 e. NN0", S.add("a1i", S.add("0nn0", ""),
                                   f"( {ck.s} -> 0 e. NN0 )"))
    ns = ck.thm("ns", "numnsterm", ["ek", "z0"], "( ( ( E ` k ) e. NN0 /\\ 0 "
                "e. NN0 ) -> ( Numn ` ( E ` k ) ) e. ( STerm ` 0 ) )",
                "( Numn ` ( E ` k ) ) e. ( STerm ` 0 )")
    m = S.add("eqeltrd", f"{v} {ns}",
              f"( {ck.s} -> ( {NE} ` k ) e. ( STerm ` 0 ) )")
    al = S.add("ralrimiva", m, f"( {ph} -> A. k e. NN0 ( {NE} ` k ) e. ( "
               "STerm ` 0 ) )")
    bb = S.add("ffnfv", "", f"( {NE} : NN0 --> ( STerm ` 0 ) <-> ( {NE} Fn "
               f"NN0 /\\ A. k e. NN0 ( {NE} ` k ) e. ( STerm ` 0 ) ) )")
    c.put("nt", f"{NE} : NN0 --> ( STerm ` 0 )",
          S.add("sylanbrc", f"{c.get('fn')} {al} {bb}"))
    mp = S.add("a1i", S.add("stdnmap", ""), f"( {ph} -> {NM} = {MS} )")
    c.put("bs", f"B e. {MS}", S.add("eleqtrd", f"{c.get('b')} {mp}",
                                    f"( {ph} -> B e. {MS} )"))
    c.put("fs", f"F e. {MS}", S.add("eleqtrd", f"{c.get('f')} {mp}",
                                    f"( {ph} -> F e. {MS} )"))
    c.pair("bfs", "bs", "fs")
    c.put("w", f"{STD} e. SRing", S.add("a1i", S.add("nn0srg", ""),
                                        f"( {ph} -> {STD} e. SRing )"))
    TVS = f"( TValn ` {STD} )"
    IS = f"( k e. NN0 |-> ( B ( {TVS} ` ( {NE} ` k ) ) F ) )"
    LHS = f"B {SATS(f'( ( FRewn ` A ) ` {NE} )')} F"
    r = c.thm("r", "frewnsat", ["w", "nt", "bfs"],
              f"( ( {STD} e. SRing /\\ {NE} : NN0 --> ( STerm ` 0 ) /\\ ( "
              f"B e. {MS} /\\ F e. {MS} ) ) -> ( {SF('A')} -> ( {LHS} <-> "
              f"{IS} {SATS('A')} F ) ) )",
              f"( {SF('A')} -> ( {LHS} <-> {IS} {SATS('A')} F ) )")
    r2 = S.add("mpd", f"{c.get('a')} {r}")
    f1 = S.add("fveq2d", v, f"( {ck.s} -> ( {TVS} ` ( {NE} ` k ) ) = ( {TVS} "
               "` ( Numn ` ( E ` k ) ) ) )")
    f2 = S.add("oveqd", f1, f"( {ck.s} -> ( B ( {TVS} ` ( {NE} ` k ) ) F ) "
               f"= ( B ( {TVS} ` ( Numn ` ( E ` k ) ) ) F ) )")
    f3 = ck.thm("nv", "stdnnumstd", ["bf", "ek"], f"( ( {BFn} /\\ ( E ` k ) "
                f"e. NN0 ) -> ( B ( {TVS} ` ( Numn ` ( E ` k ) ) ) F ) = ( E "
                "` k ) )", f"( B ( {TVS} ` ( Numn ` ( E ` k ) ) ) F ) = ( E ` "
                "k )")
    f4 = S.add("eqtrd", f"{f2} {f3}")
    m1 = S.add("mpteq2dva", f4, f"( {ph} -> {IS} = ( k e. NN0 |-> ( E ` k ) "
               ") )")
    m2 = S.add("feqmptd", c.get("e"), f"( {ph} -> E = ( k e. NN0 |-> ( E ` "
               "k ) ) )")
    m = S.add("eqtr4d", f"{m1} {m2}")
    b = S.add("breq1d", m, f"( {ph} -> ( {IS} {SATS('A')} F <-> E "
              f"{SATS('A')} F ) )")
    S.add("bitrd", f"{r2} {b}")
    return thm("frewnsnum", "Satisfaction in the standard model ~ stdnmodn "
               "of a semiformula after substituting the numerals of the "
               "values ` ( E `` k ) ` for its bound variables is "
               "satisfaction of the semiformula with ` E ` as the bound "
               "assignment, by ~ frewnsat and ~ stdnnumstd .",
               f"( {ph} -> ( {LHS} <-> E {SATS('A')} F ) )", S.steps,
               infra=False)


ALL = [asg(), tval(), lift(), fr_atom(), fr_const(), fr_bin(), fr_quant(),
       G.mklem("frewnslem", QT, "frewnsind"),
       G.assemble("frewnsind", "Satisfaction of the simultaneous "
                  "substitution in a semiformula is satisfaction with the "
                  "induced bound assignment, for all levels, substitutions "
                  "and assignments.  The proof is by induction with "
                  "~ sformind .", SR, QT, "frewnslem", "frewnsatom",
                  "frewnsconst", "frewnsbin", "frewnsquant"),
       fr_final(), num()]
for _t in ALL:
    _t["dvlines"] = DV
