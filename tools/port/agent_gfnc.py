"""Negation ` FNeg ` on semiformulas: by induction with ~ sformind , the
negation of a semiformula with ` N ` bound variables is again one, negation
is an involution there, hence injective, and it never fixes a formula."""
AUTHOR = "opus"
INFRA = (
    "This is set.mm infrastructure for codes of formulas, with no Lean "
    "counterpart."
)


class Steps:
    """Collects worksheet steps with fresh names."""

    def __init__(self):
        self.steps = []
        self.n = 0
        self.cache = {}

    def add(self, ref, hyps, formula=None):
        """Adds a step and returns its name."""
        self.n += 1
        name = f"s{self.n}"
        if formula:
            if not formula.startswith("|- "):
                formula = "|- " + formula
            self.steps.append((name, ref, hyps, formula))
        else:
            self.steps.append((name, ref, hyps))
        return name

    def via(self, syl, hyps, ref, stmt):
        """Applies ` syl ` to steps ` hyps ` and an instance of ` ref ` ."""
        r = self.add(ref, "", stmt)
        return self.add(syl, f"{hyps} {r}")

    def a1(self, ctx, ref, stmt):
        """Adds a closed fact ` stmt ` under the context ` ctx ` ."""
        s = self.add(ref, "", stmt)
        return self.add("a1i", s, f"( {ctx} -> {stmt} )")


def rd(t):
    """Renders a context tree of conjunctions."""
    if isinstance(t, str):
        return t
    return "( " + " /\\ ".join(rd(x) for x in t) + " )"


def proj(S, ctx, path):
    """Proves ` ( ctx -> leaf ) ` for the leaf of ` ctx ` at ` path ` ."""
    key = (rd(ctx), tuple(path))
    if key in S.cache:
        return S.cache[key]
    c = rd(ctx)
    s = S.add("id", "", f"( {c} -> {c} )")
    t = ctx
    for i in path:
        if len(t) == 2:
            s = S.add(["simpld", "simprd"][i], s)
        else:
            s = S.add(["simp1d", "simp2d", "simp3d"][i], s)
        t = t[i]
    S.cache[key] = s
    return s


def FN(x):
    return f"( FNeg ` {x} )"


def SF(n):
    return f"( SForm ` {n} )"


def nn0of(S, ctx, step, X, n):
    """From ` ( ctx -> X e. ( SForm ` n ) ) ` proves ` ( ctx -> X e. NN0 ) ` ."""
    key = ("nn0", rd(ctx), X)
    if key in S.cache:
        return S.cache[key]
    ss = S.add("sformss", "", f"{SF(n)} C_ NN0")
    i = S.add("sseli", ss, f"( {X} e. {SF(n)} -> {X} e. NN0 )")
    r = S.add("syl", f"{step} {i}")
    S.cache[key] = r
    return r


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem with no Lean counterpart."""
    out = dict(label=label, lean=None, text=f"{text}  {INFRA}", hyps=[],
               concl=concl, steps=steps)
    if dv:
        out["dvlines"] = dv
    return out


ATOMS = [("eq", "=n", 0, "ne", "=/=n"), ("ne", "=/=n", 1, "eq", "=n"),
         ("lt", "<n", 2, "nlt", "-.<n"), ("nlt", "-.<n", 3, "lt", "<n")]
CONSTS = [("top", "T.n", 4, "bot", "F.n"), ("bot", "F.n", 5, "top", "T.n")]
BINS = [("an", "/\\n", 6, "or", "\\/n"), ("or", "\\/n", 7, "an", "/\\n")]
UNS = [("al", "A.n", 8, "ex", "E.n"), ("ex", "E.n", 9, "al", "A.n")]

# Property 1: closure and involution.
def P1(n, p):
    return f"( {FN(p)} e. {SF(n)} /\\ {FN(FN(p))} = {p} )"


# Property 2: negation is not the identity.
def P2(n, p):
    return f"{FN(p)} =/= {p}"


def R(P):
    return f"{{ <. x , y >. | {P('x', 'y')} }}"


def M(P, n, p):
    return f"<. {n} , {p} >. e. {R(P)}"


def lemma(label, P, which):
    """Membership in the class of pairs with property ` P ` ."""
    S = Steps()
    c = "( x = N /\\ y = A )"
    sx = S.add("simpl", "", f"( {c} -> x = N )")
    sy = S.add("simpr", "", f"( {c} -> y = A )")
    f1 = S.add("fveq2d", sy, f"( {c} -> {FN('y')} = {FN('A')} )")
    if which == 1:
        f2 = S.add("fveq2d", sx, f"( {c} -> {SF('x')} = {SF('N')} )")
        e1 = S.add("eleq12d", f"{f1} {f2}")
        f3 = S.add("fveq2d", f1, f"( {c} -> {FN(FN('y'))} = {FN(FN('A'))} )")
        e2 = S.add("eqeq12d", f"{f3} {sy}")
        b = S.add("anbi12d", f"{e1} {e2}")
    else:
        b = S.add("neeq12d", f"{f1} {sy}")
    concl = (f"( ( N e. _V /\\ A e. _V ) -> ( {M(P, 'N', 'A')} <-> "
             f"{P('N', 'A')} ) )")
    S.add("opelopabga", b, concl)
    what = ("its negation is a semiformula with ` x ` bound variables and "
            "its double negation is ` y ` " if which == 1 else
            "its negation differs from ` y ` ")
    user = "sfnegclinv" if which == 1 else "sfnegneid"
    return thm(label, "Membership of a pair ` <. N , A >. ` in the class of "
               f"pairs ` <. x , y >. ` such that {what}.  Lemma for "
               f"~ {user} .", "|- " + concl, S.steps,
               ["$d x y N $.", "$d x y A $."])


def setex(S, C):
    """Proves ` C e. _V ` for a constructor term."""
    if C in ("T.n", "F.n"):
        n = S.add("fctopnn0" if C == "T.n" else "fcbotnn0", "")
        return S.add("elexi", n, f"{C} e. _V")
    if C.startswith("( A.n") or C.startswith("( E.n"):
        return S.add("fvex", "", f"{C} e. _V")
    if len(C.split()) == 1:
        return S.add("vex", "", f"{C} e. _V")
    return S.add("ovex", "", f"{C} e. _V")


def memb(S, P, lem, n, C):
    """Proves ` ( <. n , C >. e. R <-> P(n,C) ) ` ."""
    key = ("memb", n, C)
    if key in S.cache:
        return S.cache[key]
    a = setex(S, n)
    b = setex(S, C)
    l = S.add(lem, "", f"( ( {n} e. _V /\\ {C} e. _V ) -> ( {M(P, n, C)} "
              f"<-> {P(n, C)} ) )")
    r = S.add("mp2an", f"{a} {b} {l}")
    S.cache[key] = r
    return r


G1 = ("n e. NN0", "a e. ( STerm ` n )", "b e. ( STerm ` n )")
G3 = ("n e. NN0", "a e. ( SForm ` n )", "b e. ( SForm ` n )")
G4 = ("n e. NN0", "a e. ( SForm ` ( n + 1 ) )")
N1 = "( n + 1 )"


def induct(S, P, lem, atom, const, binr, unr):
    """Proves ` ( A e. ( SForm ` N ) -> P(N,A) ) ` with ~ sformind .

    The case functions take the steps object and a context tree and return
    a step proving the property of one constructor under that context.
    """
    # Atoms.
    g = []
    for s, op, t, ns, nop in ATOMS:
        C = f"( a {op} b )"
        c = atom(S, G1, s, op, t, ns, nop)
        m = memb(S, P, lem, "n", C)
        g.append(S.add("sylibr", f"{c} {m}"))
    j1 = S.add("jca", f"{g[0]} {g[1]}")
    j2 = S.add("jca", f"{g[2]} {g[3]}")
    j = S.add("jca", f"{j1} {j2}")
    h1 = S.add("rgen3", j)
    # Constants.
    g = []
    for s, op, t, ns, nop in CONSTS:
        c = const(S, "n e. NN0", s, op, t, ns, nop)
        m = memb(S, P, lem, "n", op)
        g.append(S.add("sylibr", f"{c} {m}"))
    j = S.add("jca", f"{g[0]} {g[1]}")
    h2 = S.add("rgen", j)
    # Binary connectives.
    ctx = (G3, (P("n", "a"), P("n", "b")))
    g = []
    ms = []
    for s, op, t, ns, nop in BINS:
        C = f"( a {op} b )"
        g.append(binr(S, ctx, s, op, t, ns, nop))
        ms.append(memb(S, P, lem, "n", C))
    j = S.add("jca", f"{g[0]} {g[1]}")
    e = S.add("ex", j)
    ma = memb(S, P, lem, "n", "a")
    mb = memb(S, P, lem, "n", "b")
    b1 = S.add("anbi12i", f"{ma} {mb}")
    b2 = S.add("anbi12i", f"{ms[0]} {ms[1]}")
    b = S.add("imbi12i", f"{b1} {b2}")
    r = S.add("sylibr", f"{e} {b}")
    h3 = S.add("rgen3", r)
    # Quantifiers.
    ctx = (G4, P(N1, "a"))
    g = []
    ms = []
    for s, op, t, ns, nop in UNS:
        C = f"( {op} ` a )"
        g.append(unr(S, ctx, s, op, t, ns, nop))
        ms.append(memb(S, P, lem, "n", C))
    j = S.add("jca", f"{g[0]} {g[1]}")
    e = S.add("ex", j)
    ma = memb(S, P, lem, N1, "a")
    b2 = S.add("anbi12i", f"{ms[0]} {ms[1]}")
    b = S.add("imbi12i", f"{ma} {b2}")
    r = S.add("sylibr", f"{e} {b}")
    h4 = S.add("rgen2", r)
    # Apply the induction principle.
    k1 = S.add("pm3.2i", f"{h1} {h2}")
    k2 = S.add("pm3.2i", f"{h3} {h4}")
    k = S.add("pm3.2i", f"{k1} {k2}")
    Rc = R(P)
    G = f"A. n e. NN0 A. p e. ( SForm ` n ) <. n , p >. e. {Rc}"
    ind = S.add("sformind", "", (
        f"( ( ( A. n e. NN0 A. a e. ( STerm ` n ) A. b e. ( STerm ` n ) "
        f"( ( {M(P, 'n', '( a =n b )')} /\\ {M(P, 'n', '( a =/=n b )')} ) "
        f"/\\ ( {M(P, 'n', '( a <n b )')} /\\ {M(P, 'n', '( a -.<n b )')} "
        f") ) /\\ A. n e. NN0 ( {M(P, 'n', 'T.n')} /\\ {M(P, 'n', 'F.n')} "
        f") ) /\\ ( A. n e. NN0 A. a e. ( SForm ` n ) A. b e. ( SForm ` n "
        f") ( ( {M(P, 'n', 'a')} /\\ {M(P, 'n', 'b')} ) -> ( "
        f"{M(P, 'n', '( a /\\n b )')} /\\ {M(P, 'n', '( a \\/n b )')} ) ) "
        f"/\\ A. n e. NN0 A. a e. ( SForm ` ( n + 1 ) ) ( "
        f"{M(P, N1, 'a')} -> ( {M(P, 'n', '( A.n ` a )')} /\\ "
        f"{M(P, 'n', '( E.n ` a )')} ) ) ) ) -> {G} )"))
    gall = S.add("ax-mp", f"{k} {ind}")
    # Specialize to N and A.
    e0 = S.add("id", "", "( n = N -> n = N )")
    e1 = S.add("fveq2d", e0, "( n = N -> ( SForm ` n ) = ( SForm ` N ) )")
    e2 = S.add("opeq1d", e0, "( n = N -> <. n , p >. = <. N , p >. )")
    e3 = S.add("eleq1d", e2, f"( n = N -> ( <. n , p >. e. {Rc} <-> "
               f"<. N , p >. e. {Rc} ) )")
    GN = f"A. p e. ( SForm ` N ) <. N , p >. e. {Rc}"
    e4 = S.add("raleqbidv", f"{e1} {e3}", f"( n = N -> ( A. p e. ( SForm "
               f"` n ) <. n , p >. e. {Rc} <-> {GN} ) )")
    r1 = S.add("rspcv", e4, f"( N e. NN0 -> ( {G} -> {GN} ) )")
    r2 = S.add("mpi", f"{gall} {r1}")
    d = S.add("sfnegdm", "", "( A e. ( SForm ` N ) -> N e. NN0 )")
    r3 = S.add("syl", f"{d} {r2}")
    o = S.add("opeq2", "", "( p = A -> <. N , p >. = <. N , A >. )")
    q = S.add("eleq1d", o, f"( p = A -> ( <. N , p >. e. {Rc} <-> "
              f"<. N , A >. e. {Rc} ) )")
    r4 = S.add("rspcv", q, f"( A e. ( SForm ` N ) -> ( {GN} -> "
               f"<. N , A >. e. {Rc} ) )")
    r5 = S.add("mpd", f"{r3} {r4}")
    nv = S.add("elexd", d, "( A e. ( SForm ` N ) -> N e. _V )")
    av = S.add("elex", "", "( A e. ( SForm ` N ) -> A e. _V )")
    l = S.via("syl2anc", f"{nv} {av}", lem,
              f"( ( N e. _V /\\ A e. _V ) -> ( {M(P, 'N', 'A')} <-> "
              f"{P('N', 'A')} ) )")
    return S.add("mpbid", f"{r5} {l}")


DV = ["$d a b n p x y A $.", "$d a b n p x y N $.", "$d a b n p x y $."]


def sfnegdm():
    S = Steps()
    e = S.add("elfvdm", "", "( A e. ( SForm ` N ) -> N e. dom SForm )")
    d = S.add("df-sform", "", "SForm = ( n e. NN0 |-> { p e. NN0 | "
              "n e. ( FLv ` p ) } )")
    ss = S.add("dmmptss", d, "dom SForm C_ NN0")
    i = S.add("sseli", ss, "( N e. dom SForm -> N e. NN0 )")
    S.add("syl", f"{e} {i}")
    return thm("sfnegdm", "If ` ( SForm `` N ) ` has an element then ` N ` "
               "is a nonnegative integer.",
               "|- ( A e. ( SForm ` N ) -> N e. NN0 )", S.steps,
               ["$d n p $."])


# Cases for property 1.
def atom1(S, ctx, s, op, t, ns, nop):
    n = proj(S, ctx, [0])
    sa = proj(S, ctx, [1])
    sb = proj(S, ctx, [2])
    a = S.via("syl", sa, "stermelnn0", "( a e. ( STerm ` n ) -> a e. NN0 )")
    b = S.via("syl", sb, "stermelnn0", "( b e. ( STerm ` n ) -> b e. NN0 )")
    ab = S.add("jca", f"{a} {b}")
    C, D = f"( a {op} b )", f"( a {nop} b )"
    f = S.via("syl", ab, f"fneg{s}",
              f"( ( a e. NN0 /\\ b e. NN0 ) -> {FN(C)} = {D} )")
    sf = S.via("syl3anc", f"{n} {a} {b}", f"sform{ns}",
               f"( ( n e. NN0 /\\ a e. NN0 /\\ b e. NN0 ) -> ( {D} e. "
               f"{SF('n')} <-> ( a e. ( STerm ` n ) /\\ b e. ( STerm ` n ) "
               f") ) )")
    st = S.add("jca", f"{sa} {sb}")
    m = S.add("mpbird", f"{st} {sf}")
    c = S.add("eqeltrd", f"{f} {m}")
    i = S.via("syl", ab, f"fnegneg{s}",
              f"( ( a e. NN0 /\\ b e. NN0 ) -> {FN(FN(C))} = {C} )")
    return S.add("jca", f"{c} {i}")


def const1(S, ctx, s, op, t, ns, nop):
    f = S.add(f"fneg{s}", "")
    m = S.add(f"sform{ns}", "", f"( n e. NN0 -> {nop} e. {SF('n')} )")
    c = S.add("eqeltrid", f"{f} {m}")
    i = S.a1(ctx, f"fnegneg{s}", f"{FN(FN(op))} = {op}")
    return S.add("jca", f"{c} {i}")


def bin1(S, ctx, s, op, t, ns, nop):
    n = proj(S, ctx, [0, 0])
    fa = proj(S, ctx, [0, 1])
    fb = proj(S, ctx, [0, 2])
    a = nn0of(S, ctx, fa, "a", "n")
    b = nn0of(S, ctx, fb, "b", "n")
    pa = proj(S, ctx, [1, 0])
    pb = proj(S, ctx, [1, 1])
    nfa = S.add("simpld", pa)
    nfb = S.add("simpld", pb)
    ia = S.add("simprd", pa)
    ib = S.add("simprd", pb)
    na = nn0of(S, ctx, nfa, FN("a"), "n")
    nb = nn0of(S, ctx, nfb, FN("b"), "n")
    ab = S.add("jca", f"{a} {b}")
    C = f"( a {op} b )"
    D = f"( {FN('a')} {nop} {FN('b')} )"
    f = S.via("syl", ab, f"fneg{s}",
              f"( ( a e. NN0 /\\ b e. NN0 ) -> {FN(C)} = {D} )")
    sf = S.via("syl3anc", f"{n} {na} {nb}", f"sform{ns}",
               f"( ( n e. NN0 /\\ {FN('a')} e. NN0 /\\ {FN('b')} e. NN0 ) "
               f"-> ( {D} e. {SF('n')} <-> ( {FN('a')} e. {SF('n')} /\\ "
               f"{FN('b')} e. {SF('n')} ) ) )")
    st = S.add("jca", f"{nfa} {nfb}")
    m = S.add("mpbird", f"{st} {sf}")
    c = S.add("eqeltrd", f"{f} {m}")
    nab = S.add("jca", f"{na} {nb}")
    iab = S.add("jca", f"{ia} {ib}")
    i = S.via("syl3anc", f"{ab} {nab} {iab}", f"fnegneg{s}",
              f"( ( ( a e. NN0 /\\ b e. NN0 ) /\\ ( {FN('a')} e. NN0 /\\ "
              f"{FN('b')} e. NN0 ) /\\ ( {FN(FN('a'))} = a /\\ "
              f"{FN(FN('b'))} = b ) ) -> {FN(FN(C))} = {C} )")
    return S.add("jca", f"{c} {i}")


def un1(S, ctx, s, op, t, ns, nop):
    n = proj(S, ctx, [0, 0])
    fa = proj(S, ctx, [0, 1])
    pa = proj(S, ctx, [1])
    nfa = S.add("simpld", pa)
    ia = S.add("simprd", pa)
    a = nn0of(S, ctx, fa, "a", N1)
    na = nn0of(S, ctx, nfa, FN("a"), N1)
    C = f"( {op} ` a )"
    D = f"( {nop} ` {FN('a')} )"
    f = S.via("syl", a, f"fneg{s}", f"( a e. NN0 -> {FN(C)} = {D} )")
    sf = S.via("syl2anc", f"{n} {na}", f"sform{ns}n",
               f"( ( n e. NN0 /\\ {FN('a')} e. NN0 ) -> ( {D} e. {SF('n')} "
               f"<-> {FN('a')} e. {SF(N1)} ) )")
    m = S.add("mpbird", f"{nfa} {sf}")
    c = S.add("eqeltrd", f"{f} {m}")
    i = S.via("syl3anc", f"{a} {na} {ia}", f"fnegneg{s}",
              f"( ( a e. NN0 /\\ {FN('a')} e. NN0 /\\ {FN(FN('a'))} = a ) "
              f"-> {FN(FN(C))} = {C} )")
    return S.add("jca", f"{c} {i}")


# Cases for property 2.
def tagne(S, ctx, C, D, f, td, tc, t, nt):
    """From ` FNeg C = D ` and the tags ` nt ` of ` D ` and ` t ` of ` C `
    proves ` ( ctx -> ( FNeg ` C ) =/= C ) ` ."""
    c = rd(ctx)
    g = S.add("fveq2d", f, f"( {c} -> ( CTag ` {FN(C)} ) = ( CTag ` {D} ) )")
    tt = S.add("eqtrd", f"{g} {td}")
    lo, hi = min(t, nt), max(t, nt)
    re = S.add(f"{lo}re", "")
    lt = S.add(f"{lo}lt{hi}" if lo else "0lt1", "", f"{lo} < {hi}")
    ne = S.add("gtneii" if nt > t else "ltneii", f"{re} {lt}",
               f"{nt} =/= {t}")
    nd = S.add("a1i", ne, f"( {c} -> {nt} =/= {t} )")
    n1 = S.add("eqnetrd", f"{tt} {nd}")
    n2 = S.add("neeqtrrd", f"{n1} {tc}")
    q = S.add("fveq2", "", f"( {FN(C)} = {C} -> ( CTag ` {FN(C)} ) = "
              f"( CTag ` {C} ) )")
    nq = S.add("necon3i", q)
    return S.add("syl", f"{n2} {nq}")


def atom2(S, ctx, s, op, t, ns, nop):
    sa = proj(S, ctx, [1])
    sb = proj(S, ctx, [2])
    a = S.via("syl", sa, "stermelnn0", "( a e. ( STerm ` n ) -> a e. NN0 )")
    b = S.via("syl", sb, "stermelnn0", "( b e. ( STerm ` n ) -> b e. NN0 )")
    ab = S.add("jca", f"{a} {b}")
    C, D = f"( a {op} b )", f"( a {nop} b )"
    AB = "( a e. NN0 /\\ b e. NN0 )"
    f = S.via("syl", ab, f"fneg{s}", f"( {AB} -> {FN(C)} = {D} )")
    nt = t ^ 1
    td = S.via("syl", ab, f"fc{ns}tag", f"( {AB} -> ( CTag ` {D} ) = {nt} )")
    tc = S.via("syl", ab, f"fc{s}tag", f"( {AB} -> ( CTag ` {C} ) = {t} )")
    return tagne(S, ctx, C, D, f, td, tc, t, nt)


def const2(S, ctx, s, op, t, ns, nop):
    f = S.a1(ctx, f"fneg{s}", f"{FN(op)} = {nop}")
    nt = t ^ 1
    td = S.a1(ctx, f"fc{ns}tag", f"( CTag ` {nop} ) = {nt}")
    tc = S.a1(ctx, f"fc{s}tag", f"( CTag ` {op} ) = {t}")
    return tagne(S, ctx, op, nop, f, td, tc, t, nt)


def negnn0(S, ctx, step, X, n):
    """From ` ( ctx -> X e. ( SForm ` n ) ) ` gives ` ( FNeg ` X ) e. NN0 ` ."""
    return S.via("syl", step, "sfnegnn0",
                 f"( {X} e. {SF(n)} -> {FN(X)} e. NN0 )")


def bin2(S, ctx, s, op, t, ns, nop):
    fa = proj(S, ctx, [0, 1])
    fb = proj(S, ctx, [0, 2])
    a = nn0of(S, ctx, fa, "a", "n")
    b = nn0of(S, ctx, fb, "b", "n")
    na = negnn0(S, ctx, fa, "a", "n")
    nb = negnn0(S, ctx, fb, "b", "n")
    ab = S.add("jca", f"{a} {b}")
    nab = S.add("jca", f"{na} {nb}")
    C = f"( a {op} b )"
    D = f"( {FN('a')} {nop} {FN('b')} )"
    AB = "( a e. NN0 /\\ b e. NN0 )"
    NAB = f"( {FN('a')} e. NN0 /\\ {FN('b')} e. NN0 )"
    f = S.via("syl", ab, f"fneg{s}", f"( {AB} -> {FN(C)} = {D} )")
    nt = t ^ 1
    td = S.via("syl", nab, f"fc{ns}tag",
               f"( {NAB} -> ( CTag ` {D} ) = {nt} )")
    tc = S.via("syl", ab, f"fc{s}tag", f"( {AB} -> ( CTag ` {C} ) = {t} )")
    return tagne(S, ctx, C, D, f, td, tc, t, nt)


def un2(S, ctx, s, op, t, ns, nop):
    fa = proj(S, ctx, [0, 1])
    a = nn0of(S, ctx, fa, "a", N1)
    na = negnn0(S, ctx, fa, "a", N1)
    C = f"( {op} ` a )"
    D = f"( {nop} ` {FN('a')} )"
    f = S.via("syl", a, f"fneg{s}", f"( a e. NN0 -> {FN(C)} = {D} )")
    nt = t ^ 1
    td = S.via("syl", na, f"fc{ns}tag",
               f"( {FN('a')} e. NN0 -> ( CTag ` {D} ) = {nt} )")
    tc = S.via("syl", a, f"fc{s}tag", f"( a e. NN0 -> ( CTag ` {C} ) = {t} )")
    return tagne(S, ctx, C, D, f, td, tc, t, nt)


def sfnegclinv():
    S = Steps()
    induct(S, P1, "sfneglem1", atom1, const1, bin1, un1)
    return thm("sfnegclinv", "The negation of a semiformula with ` N ` bound "
               "variables is a semiformula with ` N ` bound variables, and "
               "negating twice gives the semiformula back.  The proof is by "
               "induction with ~ sformind , using the double negation steps "
               "~ fnegnegeq to ~ fnegnegex .",
               f"|- ( A e. {SF('N')} -> {P1('N', 'A')} )", S.steps, DV)


def sfnegcl():
    S = Steps()
    a = S.add("sfnegclinv", "", f"( A e. {SF('N')} -> {P1('N', 'A')} )")
    S.add("simpld", a)
    return thm("sfnegcl", "The semiformulas with ` N ` bound variables are "
               "closed under negation.",
               f"|- ( A e. {SF('N')} -> {FN('A')} e. {SF('N')} )", S.steps)


def sfnegneg():
    S = Steps()
    a = S.add("sfnegclinv", "", f"( A e. {SF('N')} -> {P1('N', 'A')} )")
    S.add("simprd", a)
    return thm("sfnegneg", "Negation is an involution on semiformulas.",
               f"|- ( A e. {SF('N')} -> {FN(FN('A'))} = A )", S.steps)


def sfnegnn0():
    S = Steps()
    a = S.add("sfnegcl", "",
              f"( A e. {SF('N')} -> {FN('A')} e. {SF('N')} )")
    ss = S.add("sformss", "", f"{SF('N')} C_ NN0")
    i = S.add("sseli", ss, f"( {FN('A')} e. {SF('N')} -> {FN('A')} e. NN0 )")
    S.add("syl", f"{a} {i}")
    return thm("sfnegnn0", "The negation of a semiformula is a nonnegative "
               "integer.",
               f"|- ( A e. {SF('N')} -> {FN('A')} e. NN0 )", S.steps)


AB = f"( A e. {SF('N')} /\\ B e. {SF('N')} )"


def sfneg11():
    S = Steps()
    a = S.add("sfnegneg", "", f"( A e. {SF('N')} -> {FN(FN('A'))} = A )")
    ia = S.add("adantr", a, f"( {AB} -> {FN(FN('A'))} = A )")
    b = S.add("sfnegneg", "", f"( B e. {SF('N')} -> {FN(FN('B'))} = B )")
    ib = S.add("adantl", b, f"( {AB} -> {FN(FN('B'))} = B )")
    q = S.a1(AB, "fveq2", f"( {FN('A')} = {FN('B')} -> {FN(FN('A'))} = "
             f"{FN(FN('B'))} )")
    e = S.add("eqeq12d", f"{ia} {ib}")
    fw = S.add("sylibd", f"{q} {e}")
    bw = S.a1(AB, "fveq2", f"( A = B -> {FN('A')} = {FN('B')} )")
    S.add("impbid", f"{fw} {bw}")
    return thm("sfneg11", "Negation is one-to-one on semiformulas.",
               f"|- ( {AB} -> ( {FN('A')} = {FN('B')} <-> A = B ) )",
               S.steps)


def sfnegcon2():
    S = Steps()
    a = S.add("sfnegneg", "", f"( A e. {SF('N')} -> {FN(FN('A'))} = A )")
    ia = S.add("adantr", a, f"( {AB} -> {FN(FN('A'))} = A )")
    b = S.add("sfnegneg", "", f"( B e. {SF('N')} -> {FN(FN('B'))} = B )")
    ib = S.add("adantl", b, f"( {AB} -> {FN(FN('B'))} = B )")
    q = S.a1(AB, "fveq2", f"( {FN('A')} = B -> {FN(FN('A'))} = {FN('B')} )")
    e = S.add("eqeq1d", ia, f"( {AB} -> ( {FN(FN('A'))} = {FN('B')} <-> "
              f"A = {FN('B')} ) )")
    fw = S.add("sylibd", f"{q} {e}")
    r = S.a1(AB, "fveq2", f"( A = {FN('B')} -> {FN('A')} = {FN(FN('B'))} )")
    e2 = S.add("eqeq2d", ib, f"( {AB} -> ( {FN('A')} = {FN(FN('B'))} <-> "
               f"{FN('A')} = B ) )")
    bw = S.add("sylibd", f"{r} {e2}")
    S.add("impbid", f"{fw} {bw}")
    return thm("sfnegcon2", "Moving negation to the other side of an "
               "equation of semiformulas.",
               f"|- ( {AB} -> ( {FN('A')} = B <-> A = {FN('B')} ) )",
               S.steps)


def sfnegneid():
    S = Steps()
    induct(S, P2, "sfneglem2", atom2, const2, bin2, un2)
    return thm("sfnegneid", "Negation never fixes a semiformula, since it "
               "changes the tag of the outermost constructor.  The proof is "
               "by induction with ~ sformind , where the induction "
               "hypothesis is not needed.",
               f"|- ( A e. {SF('N')} -> {P2('N', 'A')} )", S.steps, DV)


ALL = [
    sfnegdm(),
    lemma("sfneglem1", P1, 1),
    sfnegclinv(),
    sfnegcl(),
    sfnegneg(),
    sfnegnn0(),
    sfneg11(),
    sfnegcon2(),
    lemma("sfneglem2", P2, 2),
    sfnegneid(),
]
