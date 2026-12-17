"""Numerals ` Numn ` : values at zero, one and successors, closedness,
invariance under the term operations, strict monotonicity and
injectivity."""
AUTHOR = "opus"
MOD = None
INFRA = (
    "This is set.mm infrastructure for numerals, with no Lean "
    "counterpart."
)

P = "( x e. _V , y e. _V |-> ( x +n 1n ) )"
P2 = "( a e. _V , b e. _V |-> ( a +n 1n ) )"
C1 = "( NN X. { 1n } )"
Q = f"seq 1 ( {P} , {C1} )"


def q(n):
    return f"( {Q} ` {n} )"


def nm(n):
    return f"( Numn ` {n} )"


def body(n):
    return f"if ( {n} = 0 , 0n , {q(n)} )"


def suc(n):
    return f"if ( {n} = 0 , 1n , ( {nm(n)} +n 1n ) )"


class Steps:
    """Collects worksheet steps with fresh names."""

    def __init__(self):
        self.steps = []
        self.n = 0

    def add(self, ref, hyps="", formula=None):
        """Adds a step and returns its name."""
        self.n += 1
        name = f"s{self.n}"
        if formula:
            self.steps.append((name, ref, hyps, formula))
        else:
            self.steps.append((name, ref, hyps))
        return name

    def via(self, syl, hyps, ref, stmt):
        """Applies ` syl ` to steps ` hyps ` and an instance of ` ref ` ."""
        r = self.add(ref, "", "|- " + stmt)
        return self.add(syl, f"{hyps} {r}")

    def a1(self, ctx, ref, stmt):
        """Adds a closed fact ` stmt ` under the context ` ctx ` ."""
        s = self.add(ref, "", "|- " + stmt)
        return self.add("a1i", s, f"|- ( {ctx} -> {stmt} )")


def thm(label, text, concl, S, dv=None):
    """Packs one theorem with no Lean counterpart."""
    out = dict(label=label, lean=None, module=MOD, text=f"{text}  {INFRA}",
               hyps=[], concl=concl, steps=S.steps)
    if dv:
        out["dvlines"] = dv
    return out


def numnval():
    S = Steps()
    d = S.add("df-numn", "", f"|- Numn = ( n e. NN0 |-> {body('n')} )")
    e1 = S.add("id", "", "|- ( n = N -> n = N )")
    e2 = S.add("eqeq1d", e1, "|- ( n = N -> ( n = 0 <-> N = 0 ) )")
    e3 = S.add("eqidd", "", "|- ( n = N -> 0n = 0n )")
    e4 = S.add("fveq2d", e1, f"|- ( n = N -> {q('n')} = {q('N')} )")
    e = S.add("ifbieq12d", f"{e2} {e3} {e4}")
    z = S.add("tczeronn0")
    zv = S.add("elexi", z)
    fv = S.add("fvex", "", f"|- {q('N')} e. _V")
    ix = S.add("ifex", f"{zv} {fv}", f"|- {body('N')} e. _V")
    S.add("fvmpt", f"{e} {d} {ix}",
          f"|- ( N e. NN0 -> {nm('N')} = {body('N')} )")
    return thm("numnval", "The value of the numeral function ~ df-numn at "
               "a nonnegative integer.",
               f"|- ( N e. NN0 -> {nm('N')} = {body('N')} )", S,
               ["$d n x y $.", "$d n N $."])


def numn0():
    S = Steps()
    v = S.add("numnval", "",
              f"|- ( 0 e. NN0 -> {nm('0')} = {body('0')} )")
    a = S.add("0nn0")
    b = S.add("ax-mp", f"{a} {v}")
    t = S.add("eqid", "", "|- 0 = 0")
    i = S.add("iftrue", "", f"|- ( 0 = 0 -> {body('0')} = 0n )")
    c = S.add("ax-mp", f"{t} {i}")
    S.add("eqtri", f"{b} {c}")
    return thm("numn0", "The numeral of zero is the constant ` 0n ` .",
               f"|- {nm('0')} = 0n", S, ["$d x y $."])


def numnnn():
    S = Steps()
    a = S.add("nnnn0", "", "|- ( N e. NN -> N e. NN0 )")
    v = S.via("syl", a, "numnval",
              f"( N e. NN0 -> {nm('N')} = {body('N')} )")
    ne = S.add("nnne0", "", "|- ( N e. NN -> N =/= 0 )")
    nq = S.add("neneqd", ne)
    i = S.add("iffalsed", nq,
              f"|- ( N e. NN -> {body('N')} = {q('N')} )")
    S.add("eqtrd", f"{v} {i}")
    return thm("numnnn", "The numeral of a positive integer is the value "
               "of the sequence in its definition ~ df-numn .",
               f"|- ( N e. NN -> {nm('N')} = {q('N')} )", S, ["$d x y $."])


def numn1():
    S = Steps()
    v = S.add("numnnn", "", f"|- ( 1 e. NN -> {nm('1')} = {q('1')} )")
    a = S.add("1nn")
    b = S.add("ax-mp", f"{a} {v}")
    s = S.add("seq1", "", f"|- ( 1 e. ZZ -> {q('1')} = ( {C1} ` 1 ) )")
    z = S.add("1z")
    c = S.add("ax-mp", f"{z} {s}")
    o = S.add("tconenn0")
    ov = S.add("elexi", o, "|- 1n e. _V")
    f = S.add("fvconst2", ov, f"|- ( 1 e. NN -> ( {C1} ` 1 ) = 1n )")
    a2 = S.add("1nn")
    g = S.add("ax-mp", f"{a2} {f}")
    e = S.add("eqtri", f"{b} {c}")
    S.add("eqtri", f"{e} {g}")
    return thm("numn1", "The numeral of one is the constant ` 1n ` .",
               f"|- {nm('1')} = 1n", S, ["$d x y $."])


def numnp1():
    S = Steps()
    N1 = "( N + 1 )"
    C = f"( {C1} ` {N1} )"
    X = f"( {q('N')} +n 1n )"
    u0 = S.add("elnnuz", "", "|- ( N e. NN <-> N e. ( ZZ>= ` 1 ) )")
    u = S.add("biimpi", u0)
    s = S.via("syl", u, "seqp1", f"( N e. ( ZZ>= ` 1 ) -> {q(N1)} = "
              f"( {q('N')} {P} {C} ) )")
    h1 = S.add("oveq1", "", "|- ( x = a -> ( x +n 1n ) = ( a +n 1n ) )")
    h2 = S.add("eqidd", "", "|- ( y = b -> ( a +n 1n ) = ( a +n 1n ) )")
    cb = S.add("cbvmpov", f"{h1} {h2}", f"|- {P} = {P2}")
    ctx = f"( a = {q('N')} /\\ b = {C} )"
    o1 = S.add("simpl", "", f"|- ( {ctx} -> a = {q('N')} )")
    o2 = S.add("oveq1d", o1, f"|- ( {ctx} -> ( a +n 1n ) = {X} )")
    ov = S.add("ovmpoga", f"{o2} {cb}",
               f"|- ( ( {q('N')} e. _V /\\ {C} e. _V /\\ {X} e. _V ) -> "
               f"( {q('N')} {P} {C} ) = {X} )")
    x1 = S.add("fvex", "", f"|- {q('N')} e. _V")
    x2 = S.add("fvex", "", f"|- {C} e. _V")
    x3 = S.add("ovex", "", f"|- {X} e. _V")
    o = S.add("mp3an", f"{x1} {x2} {x3} {ov}")
    oa = S.add("a1i", o, f"|- ( N e. NN -> ( {q('N')} {P} {C} ) = {X} )")
    p = S.add("peano2nn", "", f"|- ( N e. NN -> {N1} e. NN )")
    r2 = S.via("syl", p, "numnnn", f"( {N1} e. NN -> {nm(N1)} = {q(N1)} )")
    e1 = S.add("eqtrd", f"{r2} {s}")
    e2 = S.add("eqtrd", f"{e1} {oa}")
    r = S.add("numnnn", "", f"|- ( N e. NN -> {nm('N')} = {q('N')} )")
    r3 = S.add("oveq1d", r,
               f"|- ( N e. NN -> ( {nm('N')} +n 1n ) = {X} )")
    S.add("eqtr4d", f"{e2} {r3}")
    return thm("numnp1", "The numeral of a successor of a positive integer "
               "adds the constant ` 1n ` on the right.",
               f"|- ( N e. NN -> {nm(N1)} = ( {nm('N')} +n 1n ) )", S,
               ["$d x y $.", "$d a b x y $.", "$d a b N $."])


def numn2():
    S = Steps()
    v = S.add("numnp1", "", f"|- ( 1 e. NN -> {nm('( 1 + 1 )')} = "
              f"( {nm('1')} +n 1n ) )")
    a = S.add("1nn")
    b = S.add("ax-mp", f"{a} {v}")
    t = S.add("1p1e2")
    c = S.add("fveq2i", t, f"|- {nm('( 1 + 1 )')} = {nm('2')}")
    o = S.add("numn1")
    d = S.add("oveq1i", o, f"|- ( {nm('1')} +n 1n ) = ( 1n +n 1n )")
    S.add("3eqtr3i", f"{b} {c} {d}")
    return thm("numn2", "The numeral of two is ` ( 1n +n 1n ) ` .",
               f"|- {nm('2')} = ( 1n +n 1n )", S, ["$d x y $."])


def numnsuc():
    S = Steps()
    N1 = "( N + 1 )"
    X = f"( {nm('N')} +n 1n )"
    c1 = "( N e. NN0 /\\ N e. NN )"
    a = S.add("simpr", "", f"|- ( {c1} -> N e. NN )")
    p = S.via("syl", a, "numnp1", f"( N e. NN -> {nm(N1)} = {X} )")
    ne = S.via("syl", a, "nnne0", "( N e. NN -> N =/= 0 )")
    nq = S.add("neneqd", ne)
    i = S.add("iffalsed", nq, f"|- ( {c1} -> {suc('N')} = {X} )")
    k1 = S.add("eqtr4d", f"{p} {i}")
    c0 = "( N e. NN0 /\\ N = 0 )"
    a0 = S.add("simpr", "", f"|- ( {c0} -> N = 0 )")
    b = S.add("oveq1d", a0, f"|- ( {c0} -> {N1} = ( 0 + 1 ) )")
    z = S.add("0p1e1")
    d = S.add("eqtrdi", f"{b} {z}")
    e = S.add("fveq2d", d, f"|- ( {c0} -> {nm(N1)} = {nm('1')} )")
    o = S.add("numn1")
    f = S.add("eqtrdi", f"{e} {o}")
    i0 = S.add("iftrued", a0, f"|- ( {c0} -> {suc('N')} = 1n )")
    k0 = S.add("eqtr4d", f"{f} {i0}")
    e0 = S.add("elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )")
    j = S.add("biimpi", e0)
    S.add("mpjaodan", f"{k1} {k0} {j}")
    return thm("numnsuc", "The numeral of a successor, for any "
               "nonnegative integer.  Compare ~ numnp1 .",
               f"|- ( N e. NN0 -> {nm(N1)} = {suc('N')} )", S, ["$d x y $."])


def subst(S, lhs, rhs, v, rel="="):
    """Steps proving ` ( x = v -> ( lhs(x) rel rhs(x) <-> ... ) ) ` .

    ` lhs ` and ` rhs ` are functions of the variable; a side that does
    not depend on it is a plain string."""
    h = f"x = {v}"
    i = S.add("id", "", f"|- ( {h} -> {h} )")
    sl = build(S, i, lhs, v)
    sr = build(S, i, rhs, v)
    if sl and sr:
        ref = "eqeq12d" if rel == "=" else "breq12d"
        return S.add(ref, f"{sl} {sr}")
    if sl:
        L = lhs[0]
        ref = {"=": "eqeq1d", "e.": "eleq1d", "<": "breq1d"}[rel]
        return S.add(ref, sl, f"|- ( {h} -> ( {L('x')} {rel} {rhs} <-> "
                     f"{L(v)} {rel} {rhs} ) )")
    R = rhs[0]
    ref = {"=": "eqeq2d", "<": "breq2d"}[rel]
    return S.add(ref, sr, f"|- ( {h} -> ( {lhs} {rel} {R('x')} <-> "
                 f"{lhs} {rel} {R(v)} ) )")


def build(S, i, f, v):
    """Proves ` ( x = v -> t(x) = t(v) ) ` for a side ` (t, layers) ` ."""
    if isinstance(f, str):
        return None
    t, layers = f
    s = i
    for k in range(len(layers)):
        g, ref = layers[k]
        s = S.add(ref, s, f"|- ( x = {v} -> {g('x')} = {g(v)} )")
    return s


NUMX = (nm, [(nm, "fveq2d")])


def numnsterm():
    S = Steps()
    st = "( STerm ` M )"
    hs = [subst(S, NUMX, st, v, "e.") for v in
          ("0", "y", "( y + 1 )", "N")]
    z = S.add("numn0")
    zs = S.add("stermzero", "", f"|- ( M e. NN0 -> 0n e. {st} )")
    base = S.add("eqeltrid", f"{z} {zs}")
    T = f"( ( M e. NN0 /\\ y e. NN0 ) /\\ {nm('y')} e. {st} )"
    m = S.add("simpll", "", f"|- ( {T} -> M e. NN0 )")
    yy = S.add("simplr", "", f"|- ( {T} -> y e. NN0 )")
    ih = S.add("simpr", "", f"|- ( {T} -> {nm('y')} e. {st} )")
    s = S.via("syl", yy, "numnsuc",
              f"( y e. NN0 -> {nm('( y + 1 )')} = {suc('y')} )")
    o = S.via("syl", m, "stermone", f"( M e. NN0 -> 1n e. {st} )")
    pl = S.via("syl2anc", f"{ih} {o}", "stermplncl",
               f"( ( {nm('y')} e. {st} /\\ 1n e. {st} ) -> "
               f"( {nm('y')} +n 1n ) e. {st} )")
    ic = S.add("ifcld", f"{o} {pl}", f"|- ( {T} -> {suc('y')} e. {st} )")
    step = S.add("eqeltrd", f"{s} {ic}")
    ind = S.add("nn0indd", " ".join(hs) + f" {base} {step}")
    S.add("ancoms", ind)
    return thm("numnsterm", "A numeral is a term without unbound "
               "variables, at every level ` M ` .",
               f"|- ( ( N e. NN0 /\\ M e. NN0 ) -> {nm('N')} e. {st} )", S,
               ["$d x y M $.", "$d x y N $."])


def numnnn0():
    S = Steps()
    a = S.add("0nn0")
    st = S.add("numnsterm", "", f"|- ( ( N e. NN0 /\\ 0 e. NN0 ) -> "
               f"{nm('N')} e. ( STerm ` 0 ) )")
    b = S.add("mpan2", f"{a} {st}")
    S.via("syl", b, "stermelnn0",
          f"( {nm('N')} e. ( STerm ` 0 ) -> {nm('N')} e. NN0 )")
    return thm("numnnn0", "A numeral is a code in ` NN0 ` .",
               f"|- ( N e. NN0 -> {nm('N')} e. NN0 )", S)


def numnf():
    S = Steps()
    d = S.add("df-numn", "", f"|- Numn = ( n e. NN0 |-> {body('n')} )")
    z = S.add("tczeronn0")
    zv = S.add("elexi", z)
    fv = S.add("fvex", "", f"|- {q('n')} e. _V")
    ix = S.add("ifex", f"{zv} {fv}", f"|- {body('n')} e. _V")
    fn = S.add("fnmpti", f"{ix} {d}")
    c = S.add("numnnn0", "", f"|- ( m e. NN0 -> {nm('m')} e. NN0 )")
    r = S.add("rgen", c)
    f = S.add("ffnfv", "", "|- ( Numn : NN0 --> NN0 <-> ( Numn Fn NN0 /\\ "
              f"A. m e. NN0 {nm('m')} e. NN0 ) )")
    S.add("mpbir2an", f"{fn} {r} {f}")
    return thm("numnf", "The numeral function maps ` NN0 ` to ` NN0 ` .",
               "|- Numn : NN0 --> NN0", S, ["$d n x y $."])


def fixthm(label, F, ph, zero, one, pln, plnform, final, what):
    """Proves by induction that ` F ` fixes every numeral."""
    S = Steps()

    def fn(t):
        return f"( {F} ` {t} )"
    FX = (lambda v: fn(nm(v)), [(nm, "fveq2d"), (lambda v: fn(nm(v)),
                                                   "fveq2d")])
    hs = [subst(S, FX, NUMX, v) for v in ("0", "y", "( y + 1 )", "N")]
    z = S.add("numn0")
    zf = S.add("fveq2i", z, f"|- {fn(nm('0'))} = {fn('0n')}")
    za = S.add("a1i", zf, f"|- ( {ph} -> {fn(nm('0'))} = {fn('0n')} )")
    z0 = zero(S, ph)
    zz = S.add("eqtrd", f"{za} {z0}")
    base = S.add("eqtr4di", f"{zz} {z}")
    T = f"( ( {ph} /\\ y e. NN0 ) /\\ {fn(nm('y'))} = {nm('y')} )"
    p = S.add("simpll", "", f"|- ( {T} -> {ph} )")
    yy = S.add("simplr", "", f"|- ( {T} -> y e. NN0 )")
    ih = S.add("simpr", "", f"|- ( {T} -> {fn(nm('y'))} = {nm('y')} )")
    Y1 = nm("( y + 1 )")
    X = f"( {nm('y')} +n 1n )"
    s = S.via("syl", yy, "numnsuc", f"( y e. NN0 -> {Y1} = {suc('y')} )")
    f1 = S.add("fveq2d", s, f"|- ( {T} -> {fn(Y1)} = {fn(suc('y'))} )")
    I2 = f"if ( y = 0 , {fn('1n')} , {fn(X)} )"
    f2 = S.add("fvif", "", f"|- {fn(suc('y'))} = {I2}")
    o1 = one(S, ph)
    o = S.add("syl", f"{p} {o1}")
    nn = S.via("syl", yy, "numnnn0", f"( y e. NN0 -> {nm('y')} e. NN0 )")
    c1 = S.a1(T, "tconenn0", "1n e. NN0")
    pl = pln(S, p, nn, c1)
    r = S.add("oveq12d", f"{ih} {o}",
              f"|- ( {T} -> ( {fn(nm('y'))} +n {fn('1n')} ) = {X} )")
    fx = S.add("eqtrd", f"{pl} {r}")
    ii = S.add("ifeq12d", f"{o} {fx}", f"|- ( {T} -> {I2} = {suc('y')} )")
    e1 = S.add("eqtrdi", f"{f1} {f2}")
    e2 = S.add("eqtrd", f"{e1} {ii}")
    step = S.add("eqtr4d", f"{e2} {s}")
    S.add("nn0indd", " ".join(hs) + f" {base} {step}")
    final(S)
    return S


def numntsh(F, lab, zl, ol, pl, what):
    def zero(S, ph):
        return S.a1(ph, zl, f"( {F} ` 0n ) = 0n")

    def one(S, ph):
        return S.a1(ph, ol, f"( {F} ` 1n ) = 1n")

    X = "( ( Numn ` y ) +n 1n )"

    def pln(S, p, nn, c1):
        return S.via("syl2anc", f"{nn} {c1}", pl,
                     f"( ( ( Numn ` y ) e. NN0 /\\ 1n e. NN0 ) -> "
                     f"( {F} ` {X} ) = ( ( {F} ` ( Numn ` y ) ) +n "
                     f"( {F} ` 1n ) ) )")

    def final(S):
        last = S.steps[-1][0]
        t = S.add("tru")
        S.add("mpan", f"{t} {last}")
    S = fixthm(lab, F, "T.", zero, one, pln, None, final, what)
    return thm(lab, f"A numeral is fixed by {what}.",
               f"|- ( N e. NN0 -> ( {F} ` {nm('N')} ) = {nm('N')} )", S,
               ["$d x y N $."])


def numntsubst():
    F = "( K TSubst U )"
    ph = "( K e. NN0 /\\ U e. NN0 )"

    def zero(S, ph):
        return S.add("tsubstzero", "", f"|- ( {ph} -> ( {F} ` 0n ) = 0n )")

    def one(S, ph):
        return S.add("tsubstone", "", f"|- ( {ph} -> ( {F} ` 1n ) = 1n )")

    X = "( ( Numn ` y ) +n 1n )"

    def pln(S, p, nn, c1):
        return S.via("syl12anc", f"{p} {nn} {c1}", "tsubstpln",
                     f"( ( {ph} /\\ ( ( Numn ` y ) e. NN0 /\\ "
                     f"1n e. NN0 ) ) -> ( {F} ` {X} ) = "
                     f"( ( {F} ` ( Numn ` y ) ) +n ( {F} ` 1n ) ) )")

    def final(S):
        last = S.steps[-1][0]
        S.add("3impa", last)
    S = fixthm("numntsubst", F, ph, zero, one, pln, None, final, "")
    return thm("numntsubst", "Substituting a term for a bound variable "
               "in a numeral leaves it unchanged.",
               f"|- ( ( K e. NN0 /\\ U e. NN0 /\\ N e. NN0 ) -> "
               f"( {F} ` {nm('N')} ) = {nm('N')} )", S,
               ["$d x y N $.", "$d x y K $.", "$d x y U $."])


def numn0lt1():
    S = Steps()
    A, B = "( 2 NPair 0 )", "( 3 NPair 0 )"
    t2, t0, t3 = S.add("2nn0"), S.add("0nn0"), S.add("3nn0")
    tr = S.add("3pm3.2i", f"{t2} {t0} {t3}")
    r2, r3 = S.add("2re"), S.add("3re")
    l23 = S.add("2lt3")
    le0 = S.add("ltlei", f"{r2} {r3}", "|- ( 2 < 3 -> 2 <_ 3 )")
    le = S.add("ax-mp", f"{l23} {le0}")
    pr = S.add("pm3.2i", f"{tr} {le}")
    nl = S.add("npairle1", "", "|- ( ( ( 2 e. NN0 /\\ 0 e. NN0 /\\ "
               f"3 e. NN0 ) /\\ 2 <_ 3 ) -> {A} <_ {B} )")
    ab = S.add("ax-mp", f"{pr} {nl}")
    ca = S.add("npaircl", "", f"|- ( ( 2 e. NN0 /\\ 0 e. NN0 ) -> "
               f"{A} e. NN0 )")
    ca1 = S.add("mp2an", f"{t2} {t0} {ca}")
    cb = S.add("npaircl", "", f"|- ( ( 3 e. NN0 /\\ 0 e. NN0 ) -> "
               f"{B} e. NN0 )")
    cb1 = S.add("mp2an", f"{t3} {t0} {cb}")
    ra = S.add("nn0rei", ca1)
    rb = S.add("nn0rei", cb1)
    one = S.add("1re")
    ad = S.add("leadd1", "", f"|- ( ( {A} e. RR /\\ {B} e. RR /\\ "
               f"1 e. RR ) -> ( {A} <_ {B} <-> ( {A} + 1 ) <_ "
               f"( {B} + 1 ) ) )")
    ad1 = S.add("mp3an", f"{ra} {rb} {one} {ad}")
    lep = S.add("mpbi", f"{ab} {ad1}")
    dz = S.add("df-zeron")
    do = S.add("df-onen")
    bq = S.add("breq12i", f"{dz} {do}",
               f"|- ( 0n <_ 1n <-> ( {A} + 1 ) <_ ( {B} + 1 ) )")
    le01 = S.add("mpbir", f"{lep} {bq}")
    ne = S.add("tczerone1")
    ne2 = S.add("necomi", ne)
    cj = S.add("pm3.2i", f"{le01} {ne2}")
    z = S.add("tczeronn0")
    o = S.add("tconenn0")
    zr = S.add("nn0rei", z)
    orr = S.add("nn0rei", o)
    ll = S.add("ltlen", "", "|- ( ( 0n e. RR /\\ 1n e. RR ) -> ( 0n < 1n "
               "<-> ( 0n <_ 1n /\\ 1n =/= 0n ) ) )")
    ll1 = S.add("mp2an", f"{zr} {orr} {ll}")
    S.add("mpbir", f"{cj} {ll1}")
    return thm("numn0lt1", "The code of the constant zero is less than the "
               "code of the constant one, that is the numeral of zero is "
               "less than the numeral of one.",
               "|- 0n < 1n", S)


def numnltp1():
    S = Steps()
    N1 = "( N + 1 )"
    X = f"( {nm('N')} +n 1n )"
    c1 = "( N e. NN0 /\\ N e. NN )"
    a = S.add("simpr", "", f"|- ( {c1} -> N e. NN )")
    p = S.via("syl", a, "numnp1", f"( N e. NN -> {nm(N1)} = {X} )")
    n0 = S.add("simpl", "", f"|- ( {c1} -> N e. NN0 )")
    nn = S.via("syl", n0, "numnnn0", f"( N e. NN0 -> {nm('N')} e. NN0 )")
    o = S.a1(c1, "tconenn0", "1n e. NN0")
    g = S.via("syl2anc", f"{nn} {o}", "tcplngt1",
              f"( ( {nm('N')} e. NN0 /\\ 1n e. NN0 ) -> {nm('N')} < {X} )")
    k1 = S.add("breqtrrd", f"{g} {p}")
    c0 = "( N e. NN0 /\\ N = 0 )"
    a0 = S.add("simpr", "", f"|- ( {c0} -> N = 0 )")
    f0 = S.add("fveq2d", a0, f"|- ( {c0} -> {nm('N')} = {nm('0')} )")
    z = S.add("numn0")
    f1 = S.add("eqtrdi", f"{f0} {z}")
    b = S.add("oveq1d", a0, f"|- ( {c0} -> {N1} = ( 0 + 1 ) )")
    zp = S.add("0p1e1")
    d = S.add("eqtrdi", f"{b} {zp}")
    e = S.add("fveq2d", d, f"|- ( {c0} -> {nm(N1)} = {nm('1')} )")
    on = S.add("numn1")
    f2 = S.add("eqtrdi", f"{e} {on}")
    lt = S.a1(c0, "numn0lt1", "0n < 1n")
    k0 = S.add("3brtr4d", f"{lt} {f1} {f2}")
    e0 = S.add("elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )")
    j = S.add("biimpi", e0)
    S.add("mpjaodan", f"{k1} {k0} {j}")
    return thm("numnltp1", "The code of a numeral is less than the code of "
               "the next numeral.",
               f"|- ( N e. NN0 -> {nm('N')} < {nm(N1)} )", S)


def numnltadd():
    S = Steps()
    NX = (lambda v: nm(f"( N + {v} )"),
          [(lambda v: f"( N + {v} )", "oveq2d"),
           (lambda v: nm(f"( N + {v} )"), "fveq2d")])
    hs = [subst(S, nm("N"), NX, v, "<") for v in
          ("1", "y", "( y + 1 )", "K")]
    base = S.add("numnltp1", "",
                 f"|- ( N e. NN0 -> {nm('N')} < {nm('( N + 1 )')} )")
    NY = "( N + y )"
    T = f"( ( N e. NN0 /\\ y e. NN ) /\\ {nm('N')} < {nm(NY)} )"
    n = S.add("simpll", "", f"|- ( {T} -> N e. NN0 )")
    yy = S.add("simplr", "", f"|- ( {T} -> y e. NN )")
    ih = S.add("simpr", "", f"|- ( {T} -> {nm('N')} < {nm(NY)} )")
    y0 = S.add("nnnn0d", yy)
    ny = S.add("nn0addcld", f"{n} {y0}", f"|- ( {T} -> {NY} e. NN0 )")
    NY1 = f"( {NY} + 1 )"
    ny1 = S.via("syl", ny, "peano2nn0", f"( {NY} e. NN0 -> {NY1} e. NN0 )")
    l = S.via("syl", ny, "numnltp1",
              f"( {NY} e. NN0 -> {nm(NY)} < {nm(NY1)} )")
    ra = S.add("nn0red", S.via("syl", n, "numnnn0",
                               f"( N e. NN0 -> {nm('N')} e. NN0 )"))
    rb = S.add("nn0red", S.via("syl", ny, "numnnn0",
                               f"( {NY} e. NN0 -> {nm(NY)} e. NN0 )"))
    rc = S.add("nn0red", S.via("syl", ny1, "numnnn0",
                               f"( {NY1} e. NN0 -> {nm(NY1)} e. NN0 )"))
    tr = S.add("lttrd", f"{ra} {rb} {rc} {ih} {l}")
    nc = S.add("nn0cnd", n)
    yc = S.add("nncnd", yy)
    oc = S.add("1cnd", "", f"|- ( {T} -> 1 e. CC )")
    asx = S.add("addassd", f"{nc} {yc} {oc}")
    fa = S.add("fveq2d", asx,
               f"|- ( {T} -> {nm(NY1)} = {nm('( N + ( y + 1 ) )')} )")
    step = S.add("breqtrd", f"{tr} {fa}")
    S.add("nnindd", " ".join(hs) + f" {base} {step}")
    return thm("numnltadd", "The code of a numeral is less than the code "
               "of the numeral of any larger number.",
               f"|- ( ( N e. NN0 /\\ K e. NN ) -> {nm('N')} < "
               f"{nm('( N + K )')} )", S, ["$d x y N $.", "$d x y K $."])


def numnltimp():
    S = Steps()
    C = "( ( N e. NN0 /\\ M e. NN0 ) /\\ N < M )"
    D = "( M - N )"
    n = S.add("simpll", "", f"|- ( {C} -> N e. NN0 )")
    m = S.add("simplr", "", f"|- ( {C} -> M e. NN0 )")
    lt = S.add("simpr", "", f"|- ( {C} -> N < M )")
    nz = S.add("nn0zd", n)
    mz = S.add("nn0zd", m)
    zb = S.via("syl2anc", f"{nz} {mz}", "znnsub",
               f"( ( N e. ZZ /\\ M e. ZZ ) -> ( N < M <-> {D} e. NN ) )")
    dn = S.add("mpbid", f"{lt} {zb}")
    a = S.via("syl2anc", f"{n} {dn}", "numnltadd",
              f"( ( N e. NN0 /\\ {D} e. NN ) -> {nm('N')} < "
              f"{nm(f'( N + {D} )')} )")
    nc = S.add("nn0cnd", n)
    mc = S.add("nn0cnd", m)
    pc = S.via("syl2anc", f"{nc} {mc}", "pncan3",
               f"( ( N e. CC /\\ M e. CC ) -> ( N + {D} ) = M )")
    f = S.add("fveq2d", pc, f"|- ( {C} -> {nm(f'( N + {D} )')} = "
              f"{nm('M')} )")
    b = S.add("breqtrd", f"{a} {f}")
    S.add("ex", b)
    return thm("numnltimp", "The numeral function is strictly increasing "
               "with respect to the order of codes.",
               f"|- ( ( N e. NN0 /\\ M e. NN0 ) -> ( N < M -> {nm('N')} < "
               f"{nm('M')} ) )", S)


def ordthm(label, ref, rel, text):
    S = Steps()
    h1 = S.add("fveq2", "", f"|- ( x = y -> {nm('x')} = {nm('y')} )")
    h2 = S.add("fveq2", "", f"|- ( x = N -> {nm('x')} = {nm('N')} )")
    h3 = S.add("fveq2", "", f"|- ( x = M -> {nm('x')} = {nm('M')} )")
    h4 = S.add("nn0ssre")
    c = S.add("numnnn0", "", f"|- ( x e. NN0 -> {nm('x')} e. NN0 )")
    r = S.add("nn0red", c)
    h5 = S.add("adantl", r, f"|- ( ( T. /\\ x e. NN0 ) -> {nm('x')} "
               "e. RR )")
    i = S.add("numnltimp", "", f"|- ( ( x e. NN0 /\\ y e. NN0 ) -> "
              f"( x < y -> {nm('x')} < {nm('y')} ) )")
    h6 = S.add("adantl", i, f"|- ( ( T. /\\ ( x e. NN0 /\\ y e. NN0 ) ) "
               f"-> ( x < y -> {nm('x')} < {nm('y')} ) )")
    o = S.add(ref, f"{h1} {h2} {h3} {h4} {h5} {h6}",
              f"|- ( ( T. /\\ ( N e. NN0 /\\ M e. NN0 ) ) -> ( N {rel} M "
              f"<-> {nm('N')} {rel} {nm('M')} ) )")
    t = S.add("tru")
    e = S.add("mpan", f"{t} {o}")
    concl = (f"|- ( ( N e. NN0 /\\ M e. NN0 ) -> ( N {rel} M <-> "
             f"{nm('N')} {rel} {nm('M')} ) )")
    if rel == "=":
        S.add("bicomd", e)
        concl = (f"|- ( ( N e. NN0 /\\ M e. NN0 ) -> ( {nm('N')} = "
                 f"{nm('M')} <-> N = M ) )")
    return thm(label, text, concl, S, ["$d x y N $.", "$d x y M $."])


ALL = [
    numnval(), numn0(), numnnn(), numn1(), numnp1(), numn2(), numnsuc(),
    numnsterm(), numnnn0(), numnf(),
    numntsh("TSh", "numntsh", "tshzero", "tshone", "tshpln",
            "the shift ~ df-tsh of free variables"),
    numntsh("TBSh", "numntbsh", "tbshzero", "tbshone", "tbshpln",
            "the shift ~ df-tbsh of bound variables"),
    numntsubst(),
    numn0lt1(), numnltp1(), numnltadd(), numnltimp(),
    ordthm("numnlt", "ltord1", "<", "The numeral function preserves and "
           "reflects the order, comparing codes."),
    ordthm("numn11", "eqord1", "=", "Two numerals are equal exactly when "
           "the numbers are equal: the numeral function is one-to-one."),
]
