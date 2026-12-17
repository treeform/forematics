"""Levels ` FLv ` of codes of formulas and the sets ` SForm ` of codes of
semiformulas:  the unfolding of the recursion, its value on each
constructor, membership of each constructor in ` ( SForm `` N ) ` , the
inversion of a semiformula into its outermost constructor, and structural
induction over semiformulas of all levels."""
AUTHOR = "opus"
MOD = None


def fv(f, a):
    """Returns the function value ` ( f ` a ) ` ."""
    return f"( {f} ` {a} )"


def m(expr):
    """Returns a math string for a comment, with backquotes doubled."""
    return "` " + expr.replace("`", "``") + " `"


def thm(label, text, concl, steps, ante=None, dv=(), hyps=()):
    """Packs one theorem, closed when ` ante ` is given."""
    full = f"|- ( {ante} -> {concl} )" if ante else f"|- {concl}"
    return dict(
        label=label, lean=None, module=MOD, text=text, hyps=list(hyps),
        concl=full, steps=steps, dvlines=list(dv),
    )


def num(n):
    """Returns the set.mm numeral for a small nonnegative integer."""
    return "; 1 0" if n == 10 else str(n)


def ltlab(a, b):
    """Returns the label of the closed fact ` a < b ` ."""
    if a == 0:
        return f"{b}pos"
    return f"{a}lt{b}"


class Proof:
    """A list of worksheet steps with fresh step names."""

    def __init__(self):
        self.steps = []
        self.n = 0

    def raw(self, ref, hyps, stmt):
        """Adds one closed step and returns its name."""
        self.n += 1
        name = f"s{self.n}"
        self.steps.append((name, ref, " ".join(hyps), stmt))
        return name

    def nlt(self, a, b):
        """Closed step ` -. a < b ` for numerals with ` b <_ a ` ."""
        ra = self.raw(f"{b}re", [], f"|- {num(b)} e. RR")
        rb = self.raw(f"{a}re", [], f"|- {num(a)} e. RR")
        lt = self.raw(ltlab(b, a), [], f"|- {num(b)} < {num(a)}")
        i = self.raw("ltnsymi", [ra, rb],
                     f"|- ( {num(b)} < {num(a)} -> -. {num(a)} < {num(b)} )")
        return self.raw("ax-mp", [lt, i], f"|- -. {num(a)} < {num(b)}")

    def neq(self, a, b):
        """Closed step ` -. a = b ` for distinct numerals."""
        lo, hi = min(a, b), max(a, b)
        r = self.raw(f"{lo}re", [], f"|- {num(lo)} e. RR")
        lt = self.raw(ltlab(lo, hi), [], f"|- {num(lo)} < {num(hi)}")
        ne = self.raw("ltneii", [r, lt], f"|- {num(lo)} =/= {num(hi)}")
        if a > b:
            ne = self.raw("necomi", [ne], f"|- {num(a)} =/= {num(b)}")
        return self.raw("neii", [ne], f"|- -. {num(a)} = {num(b)}")

    def done(self, ref, hyps, stmt):
        """Adds the final step and returns the step list."""
        self.raw(ref, hyps, stmt)
        return self.steps


class Ctx:
    """A deduction context ` ph ` with the facts ` ( ph -> ... ) ` proved."""

    def __init__(self, P, s, parent=None, parts=()):
        self.P, self.s, self.parent, self.facts = P, s, parent, {}
        if len(parts) == 1:
            self.facts[parts[0]] = P.raw("id", [], f"|- ( {s} -> {s} )")
        elif len(parts) == 2:
            for p, r in zip(parts, ["simpl", "simpr"]):
                self.facts[p] = P.raw(r, [], f"|- ( {s} -> {p} )")
        elif len(parts) == 3:
            for p, r in zip(parts, ["simp1", "simp2", "simp3"]):
                self.facts[p] = P.raw(r, [], f"|- ( {s} -> {p} )")

    def sub(self, extra):
        """The context ` ( ph /\\ extra ) ` ."""
        c = Ctx(self.P, f"( {self.s} /\\ {extra} )", self)
        c.facts[extra] = self.P.raw("simpr", [], f"|- ( {c.s} -> {extra} )")
        return c

    def get(self, rhs):
        """The step proving ` ( ph -> rhs ) ` , weakened from a parent."""
        if rhs in self.facts:
            return self.facts[rhs]
        if self.parent is None:
            raise KeyError(f"{self.s} -> {rhs}")
        n = self.parent.get(rhs)
        return self.add("adantr", [n], rhs)

    def h(self, x):
        """A hypothesis: a step name, or a formula to look up."""
        return self.get(x) if " " in x else x

    def add(self, ref, hyps, rhs):
        """Adds the step ` ( ph -> rhs ) ` by ` ref ` ."""
        n = self.P.raw(ref, [self.h(x) for x in hyps],
                       f"|- ( {self.s} -> {rhs} )")
        self.facts[rhs] = n
        return n

    def app(self, ref, parts, rhs):
        """Applies the closed ` ( ( parts ) -> rhs ) ` to known facts."""
        if not parts:
            c = self.P.raw(ref, [], f"|- {rhs}")
            return self.add("a1i", [c], rhs)
        if len(parts) == 1:
            c = self.P.raw(ref, [], f"|- ( {parts[0]} -> {rhs} )")
            return self.add("syl", [parts[0], c], rhs)
        an = " /\\ ".join(parts)
        c = self.P.raw(ref, [], f"|- ( ( {an} ) -> {rhs} )")
        return self.use(c, parts, rhs)

    def use(self, c, parts, rhs):
        """Applies the closed step ` c ` to known facts ` parts ` ."""
        r = {1: "syl", 2: "syl2anc", 3: "syl3anc"}[len(parts)]
        if len(parts) == 1:
            return self.add(r, [parts[0], c], rhs)
        return self.add(r, list(parts) + [c], rhs)


TOP = "T.n"
BOT = "F.n"
NN = "e. NN0"


def tag(x):
    return fv("CTag", x)


def R(x):
    """The restriction of ` FLv ` to the integers below ` x ` ."""
    return f"( FLv |` ( 0 ..^ {x} ) )"


def c1(x):
    return f"{tag(x)} < 4"


def a1(x):
    return f"( {fv('TLv', fv('CFst', x))} i^i {fv('TLv', fv('CSnd', x))} )"


def c2(x):
    return f"( {x} = T.n \\/ {x} = F.n )"


def c3(x):
    return f"( {tag(x)} = 6 \\/ {tag(x)} = 7 )"


def a3(x, g):
    return f"( {fv(g, fv('CFst', x))} i^i {fv(g, fv('CSnd', x))} )"


def c4(x):
    return f"( {tag(x)} = 8 \\/ {tag(x)} = 9 )"


def a4(x, g):
    return f"{{ n e. NN0 | ( n + 1 ) e. {fv(g, fv('CArg', x))} }}"


def r3(x, g):
    return f"if ( {c4(x)} , {a4(x, g)} , (/) )"


def r2(x, g):
    return f"if ( {c3(x)} , {a3(x, g)} , {r3(x, g)} )"


def r1(x, g):
    return f"if ( {c2(x)} , NN0 , {r2(x, g)} )"


def D(x, g):
    return f"if ( {c1(x)} , {a1(x)} , {r1(x, g)} )"


def DN(x):
    """The unfolded value of ` ( FLv `` x ) ` ."""
    return D(x, R(x))


DV = ["$d g n x $.", "$d g x N $.", "$d n N $."]


def flvval_thm():
    P = Proof()
    ph = f"( x = N /\\ g = {R('N')} )"
    c = Ctx(P, ph, parts=["x = N", f"g = {R('N')}"])
    hx, hg = "x = N", f"g = {R('N')}"
    tg = c.add("fveq2d", [hx], f"{tag('x')} = {tag('N')}")
    e1 = c.add("breq1d", [tg], f"( {c1('x')} <-> {c1('N')} )")
    fs = c.add("fveq2d", [hx], f"( CFst ` x ) = ( CFst ` N )")
    sn = c.add("fveq2d", [hx], f"( CSnd ` x ) = ( CSnd ` N )")
    tf = c.add("fveq2d", [fs], f"( TLv ` ( CFst ` x ) ) = "
               f"( TLv ` ( CFst ` N ) )")
    ts = c.add("fveq2d", [sn], f"( TLv ` ( CSnd ` x ) ) = "
               f"( TLv ` ( CSnd ` N ) )")
    ea1 = c.add("ineq12d", [tf, ts], f"{a1('x')} = {a1('N')}")
    q1 = c.add("eqeq1d", [hx], "( x = T.n <-> N = T.n )")
    q2 = c.add("eqeq1d", [hx], "( x = F.n <-> N = F.n )")
    e2 = c.add("orbi12d", [q1, q2], f"( {c2('x')} <-> {c2('N')} )")
    q6 = c.add("eqeq1d", [tg], f"( {tag('x')} = 6 <-> {tag('N')} = 6 )")
    q7 = c.add("eqeq1d", [tg], f"( {tag('x')} = 7 <-> {tag('N')} = 7 )")
    e3 = c.add("orbi12d", [q6, q7], f"( {c3('x')} <-> {c3('N')} )")
    gf = c.add("fveq12d", [hg, fs],
               f"{fv('g', fv('CFst', 'x'))} = {fv(R('N'), fv('CFst', 'N'))}")
    gs = c.add("fveq12d", [hg, sn],
               f"{fv('g', fv('CSnd', 'x'))} = {fv(R('N'), fv('CSnd', 'N'))}")
    ea3 = c.add("ineq12d", [gf, gs], f"{a3('x', 'g')} = {a3('N', R('N'))}")
    q8 = c.add("eqeq1d", [tg], f"( {tag('x')} = 8 <-> {tag('N')} = 8 )")
    q9 = c.add("eqeq1d", [tg], f"( {tag('x')} = 9 <-> {tag('N')} = 9 )")
    e4 = c.add("orbi12d", [q8, q9], f"( {c4('x')} <-> {c4('N')} )")
    ag = c.add("fveq2d", [hx], "( CArg ` x ) = ( CArg ` N )")
    ga = c.add("fveq12d", [hg, ag],
               f"{fv('g', fv('CArg', 'x'))} = {fv(R('N'), fv('CArg', 'N'))}")
    el = c.add("eleq2d", [ga], f"( ( n + 1 ) e. {fv('g', fv('CArg', 'x'))} "
               f"<-> ( n + 1 ) e. {fv(R('N'), fv('CArg', 'N'))} )")
    ea4 = c.add("rabbidv", [el], f"{a4('x', 'g')} = {a4('N', R('N'))}")
    i3 = c.add("ifbieq1d", [e4, ea4], f"{r3('x', 'g')} = {r3('N', R('N'))}")
    i2 = c.add("ifbieq12d", [e3, ea3, i3],
               f"{r2('x', 'g')} = {r2('N', R('N'))}")
    i1 = c.add("ifbieq2d", [e2, i2], f"{r1('x', 'g')} = {r1('N', R('N'))}")
    i0 = c.add("ifbieq12d", [e1, ea1, i1], f"{D('x', 'g')} = {DN('N')}")
    df = P.raw("df-flv", [], f"|- FLv = frecs ( < , NN0 , ( x e. _V , "
               f"g e. _V |-> {D('x', 'g')} ) )")
    dn = DN("N")
    v = P.raw("nn0frecsval", [df, i0], f"|- ( ( N e. NN0 /\\ {dn} e. _V ) "
              f"-> ( FLv ` N ) = {dn} )")
    x1 = P.raw("fvex", [], f"|- {fv('TLv', fv('CFst', 'N'))} e. _V")
    x1i = P.raw("inex1", [x1], f"|- {a1('N')} e. _V")
    nx = P.raw("nn0ex", [], "|- NN0 e. _V")
    x3 = P.raw("fvex", [], f"|- {fv(R('N'), fv('CFst', 'N'))} e. _V")
    x3i = P.raw("inex1", [x3], f"|- {a3('N', R('N'))} e. _V")
    x4 = P.raw("rabex", [nx], f"|- {a4('N', R('N'))} e. _V")
    z = P.raw("0ex", [], "|- (/) e. _V")
    y3 = P.raw("ifex", [x4, z], f"|- {r3('N', R('N'))} e. _V")
    y2 = P.raw("ifex", [x3i, y3], f"|- {r2('N', R('N'))} e. _V")
    y1 = P.raw("ifex", [nx, y2], f"|- {r1('N', R('N'))} e. _V")
    y0 = P.raw("ifex", [x1i, y1], f"|- {dn} e. _V")
    return thm(
        "flvval",
        "Unfolding of the recursion ~ df-flv defining the levels of a "
        "number:  the value of ` FLv ` at a nonnegative integer ` N ` , "
        "computed from the values of ` FLv ` below ` N ` .",
        f"( FLv ` N ) = {dn}",
        P.done("mpan2", [y0, v], f"|- ( N e. NN0 -> ( FLv ` N ) = {dn} )"),
        "N e. NN0", DV,
    )


flvval = flvval_thm()

AB = "( A e. NN0 /\\ B e. NN0 )"
ABP = ["A e. NN0", "B e. NN0"]

# Atoms: (label stem, symbol, tag, description).
ATOMS = [
    ("eq", "=n", 0, "an equation"),
    ("ne", "=/=n", 1, "a negated equation"),
    ("lt", "<n", 2, "an order comparison"),
    ("nlt", "-.<n", 3, "a negated order comparison"),
]
BINS = [
    ("an", "/\\n", 6, "a conjunction"),
    ("or", "\\/n", 7, "a disjunction"),
]
QUANTS = [
    ("al", "A.n", 8, "a universal quantification", "aln"),
    ("ex", "E.n", 9, "an existential quantification", "exn"),
]


def unfold(c, X, nn0):
    """Steps ` ( ph -> ( FLv `` X ) = D ) ` from ` ( ph -> X e. NN0 ) ` ."""
    u = c.P.raw("flvval", [], f"|- ( {X} e. NN0 -> ( FLv ` {X} ) = {DN(X)} )")
    return c.add("syl", [nn0, u], f"( FLv ` {X} ) = {DN(X)}")


def chain(c, X, prev, step, new):
    """Extends ` ( FLv `` X ) = ... ` by an equation to ` new ` ."""
    return c.add("eqtrd", [prev, step], f"( FLv ` {X} ) = {new}")


def nottag(c, X, tg, t, k, rel):
    """Steps ` ( ph -> -. ( CTag `` X ) rel k ) ` when the tag is ` t ` ."""
    b = c.add("breq1d" if rel == "<" else "eqeq1d", [tg],
              f"( {tag(X)} {rel} {k} <-> {t} {rel} {k} )")
    n = c.P.nlt(t, k) if rel == "<" else c.P.neq(t, k)
    na = c.add("a1i", [n], f"-. {t} {rel} {k}")
    return c.add("mtbird", [na, b], f"-. {tag(X)} {rel} {k}")


def notor(c, X, tg, t, k1, k2):
    """Steps ` -. ( ( CTag `` X ) = k1 \\/ ( CTag `` X ) = k2 ) ` ."""
    n1 = nottag(c, X, tg, t, k1, "=")
    n2 = nottag(c, X, tg, t, k2, "=")
    j = c.add("jca", [n1, n2], f"( -. {tag(X)} = {k1} /\\ -. {tag(X)} = {k2} )")
    o = c.P.raw("ioran", [], f"|- ( -. ( {tag(X)} = {k1} \\/ {tag(X)} = {k2} )"
                f" <-> ( -. {tag(X)} = {k1} /\\ -. {tag(X)} = {k2} ) )")
    return c.add("sylibr", [j, o],
                 f"-. ( {tag(X)} = {k1} \\/ {tag(X)} = {k2} )")


def nottf(c, X, s, parts):
    """Steps ` -. ( X = T.n \\/ X = F.n ) ` from the constructor facts."""
    a = c.app(f"fc{s}netop", parts, f"{X} =/= T.n")
    b = c.app(f"fc{s}nebot", parts, f"{X} =/= F.n")
    j = c.add("jca", [a, b], f"( {X} =/= T.n /\\ {X} =/= F.n )")
    o = c.P.raw("neanior", [], f"|- ( ( {X} =/= T.n /\\ {X} =/= F.n ) <-> "
                f"-. {c2(X)} )")
    return c.add("sylib", [j, o], f"-. {c2(X)}")


def atom_eq(s, op, t, desc):
    X = f"( A {op} B )"
    P = Proof()
    c = Ctx(P, AB, parts=ABP)
    xn = c.app(f"fc{s}nn0", ABP, f"{X} e. NN0")
    u = unfold(c, X, xn)
    lt = c.app(f"fc{s}taglt", ABP, c1(X))
    e = chain(c, X, u, c.add("iftrued", [lt], f"{DN(X)} = {a1(X)}"), a1(X))
    f = c.app(f"fc{s}fst", ABP, f"( CFst ` {X} ) = A")
    g = c.app(f"fc{s}snd", ABP, f"( CSnd ` {X} ) = B")
    tf = c.add("fveq2d", [f], f"( TLv ` ( CFst ` {X} ) ) = ( TLv ` A )")
    ts = c.add("fveq2d", [g], f"( TLv ` ( CSnd ` {X} ) ) = ( TLv ` B )")
    res = "( ( TLv ` A ) i^i ( TLv ` B ) )"
    ii = c.add("ineq12d", [tf, ts], f"{a1(X)} = {res}")
    steps = P.done("eqtrd", [e, ii], f"|- ( {AB} -> ( FLv ` {X} ) = {res} )")
    return thm(
        f"flv{s}",
        f"The levels of the code {m(X)} of {desc} are the common levels of "
        "the two terms.",
        f"( FLv ` {X} ) = {res}", steps, AB, ["$d n A $.", "$d n B $."],
    )


def bin_eq(s, op, t, desc):
    X = f"( A {op} B )"
    P = Proof()
    c = Ctx(P, AB, parts=ABP)
    xn = c.app(f"fc{s}nn0", ABP, f"{X} e. NN0")
    e = unfold(c, X, xn)
    tg = c.app(f"fc{s}tag", ABP, f"{tag(X)} = {t}")
    n1 = nottag(c, X, tg, t, 4, "<")
    e = chain(c, X, e, c.add("iffalsed", [n1], f"{DN(X)} = {r1(X, R(X))}"),
              r1(X, R(X)))
    n2 = nottf(c, X, s, ABP)
    e = chain(c, X, e, c.add("iffalsed", [n2],
                             f"{r1(X, R(X))} = {r2(X, R(X))}"), r2(X, R(X)))
    o = c.add("orcd" if t == 6 else "olcd", [tg], c3(X))
    e = chain(c, X, e, c.add("iftrued", [o],
                             f"{r2(X, R(X))} = {a3(X, R(X))}"), a3(X, R(X)))
    parts = []
    for f, v, w in [("CFst", "A", "fst"), ("CSnd", "B", "snd")]:
        p = c.app(f"fc{s}{w}", ABP, f"( {f} ` {X} ) = {v}")
        q = c.add("fveq2d", [p], f"{fv(R(X), fv(f, X))} = {fv(R(X), v)}")
        lt = c.app(f"fc{s}lt{1 if v == 'A' else 2}", ABP, f"{v} < {X}")
        r = c.app("nn0frecsres", [f"{X} e. NN0", f"{v} e. NN0", f"{v} < {X}"],
                  f"{fv(R(X), v)} = ( FLv ` {v} )")
        parts.append(c.add("eqtrd", [q, r],
                           f"{fv(R(X), fv(f, X))} = ( FLv ` {v} )"))
    res = "( ( FLv ` A ) i^i ( FLv ` B ) )"
    ii = c.add("ineq12d", parts, f"{a3(X, R(X))} = {res}")
    steps = P.done("eqtrd", [e, ii], f"|- ( {AB} -> ( FLv ` {X} ) = {res} )")
    return thm(
        f"flv{s}",
        f"The levels of the code {m(X)} of {desc} are the common levels of "
        "the two formulas.",
        f"( FLv ` {X} ) = {res}", steps, AB, ["$d n A $.", "$d n B $."],
    )


def quant_eq(s, op, t, desc, lab):
    X = f"( {op} ` A )"
    P = Proof()
    c = Ctx(P, "A e. NN0", parts=["A e. NN0"])
    pa = ["A e. NN0"]
    xn = c.app(f"fc{s}nn0", pa, f"{X} e. NN0")
    e = unfold(c, X, xn)
    tg = c.app(f"fc{s}tag", pa, f"{tag(X)} = {t}")
    n1 = nottag(c, X, tg, t, 4, "<")
    e = chain(c, X, e, c.add("iffalsed", [n1], f"{DN(X)} = {r1(X, R(X))}"),
              r1(X, R(X)))
    n2 = nottf(c, X, s, pa)
    e = chain(c, X, e, c.add("iffalsed", [n2],
                             f"{r1(X, R(X))} = {r2(X, R(X))}"), r2(X, R(X)))
    n3 = notor(c, X, tg, t, 6, 7)
    e = chain(c, X, e, c.add("iffalsed", [n3],
                             f"{r2(X, R(X))} = {r3(X, R(X))}"), r3(X, R(X)))
    o = c.add("orcd" if t == 8 else "olcd", [tg], c4(X))
    e = chain(c, X, e, c.add("iftrued", [o],
                             f"{r3(X, R(X))} = {a4(X, R(X))}"), a4(X, R(X)))
    p = c.app(f"fc{s}arg", pa, f"( CArg ` {X} ) = A")
    q = c.add("fveq2d", [p], f"{fv(R(X), fv('CArg', X))} = {fv(R(X), 'A')}")
    lt = c.app(f"fc{s}lt", pa, f"A < {X}")
    r = c.app("nn0frecsres", [f"{X} e. NN0", "A e. NN0", f"A < {X}"],
              f"{fv(R(X), 'A')} = ( FLv ` A )")
    qr = c.add("eqtrd", [q, r], f"{fv(R(X), fv('CArg', X))} = ( FLv ` A )")
    el = c.add("eleq2d", [qr], f"( ( n + 1 ) e. {fv(R(X), fv('CArg', X))} "
               "<-> ( n + 1 ) e. ( FLv ` A ) )")
    res = "{ n e. NN0 | ( n + 1 ) e. ( FLv ` A ) }"
    rb = c.add("rabbidv", [el], f"{a4(X, R(X))} = {res}")
    steps = P.done("eqtrd", [e, rb],
                   f"|- ( A e. NN0 -> ( FLv ` {X} ) = {res} )")
    return thm(
        f"flv{lab}",
        f"The levels of the code {m(X)} of {desc} are the ` n ` such that "
        "` ( n + 1 ) ` is a level of ` A ` .",
        f"( FLv ` {X} ) = {res}", steps, "A e. NN0", ["$d n A $."],
    )


def const_eq(name, k, t, nlt, word):
    P = Proof()
    xn = P.raw(f"fc{name}nn0", [], f"|- {k} e. NN0")
    u = P.raw("flvval", [], f"|- ( {k} e. NN0 -> ( FLv ` {k} ) = {DN(k)} )")
    e = P.raw("ax-mp", [xn, u], f"|- ( FLv ` {k} ) = {DN(k)}")
    n = P.raw(nlt, [], f"|- -. {c1(k)}")
    f = P.raw("iffalsei", [n], f"|- {DN(k)} = {r1(k, R(k))}")
    q = P.raw("eqid", [], f"|- {k} = {k}")
    o = P.raw("orci" if k == TOP else "olci", [q], f"|- {c2(k)}")
    g = P.raw("iftruei", [o], f"|- {r1(k, R(k))} = NN0")
    e2 = P.raw("eqtri", [e, f], f"|- ( FLv ` {k} ) = {r1(k, R(k))}")
    return thm(
        f"flv{name}",
        f"Every nonnegative integer is a level of the code {m(k)} of "
        f"{word} .",
        f"( FLv ` {k} ) = NN0",
        P.done("eqtri", [e2, g], f"|- ( FLv ` {k} ) = NN0"),
    )


EQS = ([atom_eq(*a) for a in ATOMS]
       + [const_eq("top", TOP, 4, "fctoptagnlt", "true"),
          const_eq("bot", BOT, 5, "fcbottagnlt", "false")]
       + [bin_eq(*b) for b in BINS] + [quant_eq(*q) for q in QUANTS])

SF = "{ p e. NN0 | N e. ( FLv ` p ) }"
DFSF = "|- SForm = ( n e. NN0 |-> { p e. NN0 | n e. ( FLv ` p ) } )"
DFST = "|- STerm = ( n e. NN0 |-> { t e. NN0 | n e. ( TLv ` t ) } )"

sformval = thm(
    "sformval",
    "Value of ` SForm ` of ~ df-sform :  the codes of semiformulas with "
    "` N ` bound variables are the numbers that have ` N ` as a level.",
    f"( SForm ` N ) = {SF}",
    [
        ("e", "eleq1", "", "|- ( n = N -> ( n e. ( FLv ` p ) <-> "
         "N e. ( FLv ` p ) ) )"),
        ("r", "rabbidv", "e", "|- ( n = N -> { p e. NN0 | n e. ( FLv ` p ) }"
         f" = {SF} )"),
        ("df", "df-sform", "", DFSF),
        ("nx", "nn0ex", ""),
        ("rx", "rabex", "nx", f"|- {SF} e. _V"),
        ("qed", "fvmpt", "r df rx", f"|- ( N e. NN0 -> ( SForm ` N ) = {SF} )"),
    ],
    "N e. NN0", ["$d n p $.", "$d n N $.", "$d p N $."],
)

sformel = thm(
    "sformel",
    "Membership in ` ( SForm `` N ) ` :  a code of a semiformula with "
    "` N ` bound variables is a nonnegative integer that has ` N ` as a "
    "level.",
    "( A e. ( SForm ` N ) <-> ( A e. NN0 /\\ N e. ( FLv ` A ) ) )",
    [
        ("v", "sformval", "", f"|- ( N e. NN0 -> ( SForm ` N ) = {SF} )"),
        ("e", "eleq2d", "v", f"|- ( N e. NN0 -> ( A e. ( SForm ` N ) <-> "
         f"A e. {SF} ) )"),
        ("f", "fveq2", "", "|- ( p = A -> ( FLv ` p ) = ( FLv ` A ) )"),
        ("g", "eleq2d", "f", "|- ( p = A -> ( N e. ( FLv ` p ) <-> "
         "N e. ( FLv ` A ) ) )"),
        ("r", "elrab", "g", f"|- ( A e. {SF} <-> ( A e. NN0 /\\ "
         "N e. ( FLv ` A ) ) )"),
        ("qed", "bitrdi", "e r"),
    ],
    "N e. NN0", ["$d p A $.", "$d p N $."],
)

sformss = thm(
    "sformss",
    "The codes of semiformulas are nonnegative integers.",
    "( SForm ` N ) C_ NN0",
    [
        ("s", "ssrab2", "", "|- { p e. NN0 | n e. ( FLv ` p ) } C_ NN0"),
        ("a", "a1i", "s", "|- ( n e. NN0 -> { p e. NN0 | n e. ( FLv ` p ) } "
         "C_ NN0 )"),
        ("r", "rgen", "a"),
        ("df", "df-sform", "", DFSF),
        ("i", "fvmptss", "df", "|- ( A. n e. NN0 { p e. NN0 | "
         "n e. ( FLv ` p ) } C_ NN0 -> ( SForm ` N ) C_ NN0 )"),
        ("qed", "ax-mp", "r i"),
    ],
    None, ["$d n p $.", "$d n N $."],
)

ST = "{ t e. NN0 | N e. ( TLv ` t ) }"

sformsterm = thm(
    "sformsterm",
    "Membership in ` ( STerm `` N ) ` of ~ df-sterm :  a code of a semiterm "
    "with ` N ` bound variables is a nonnegative integer that has ` N ` as "
    "a level.  Used for the atoms of semiformulas.",
    "( A e. ( STerm ` N ) <-> ( A e. NN0 /\\ N e. ( TLv ` A ) ) )",
    [
        ("e0", "eleq1", "", "|- ( n = N -> ( n e. ( TLv ` t ) <-> "
         "N e. ( TLv ` t ) ) )"),
        ("r0", "rabbidv", "e0", "|- ( n = N -> { t e. NN0 | n e. ( TLv ` t ) }"
         f" = {ST} )"),
        ("df", "df-sterm", "", DFST),
        ("nx", "nn0ex", ""),
        ("rx", "rabex", "nx", f"|- {ST} e. _V"),
        ("v", "fvmpt", "r0 df rx", f"|- ( N e. NN0 -> ( STerm ` N ) = {ST} )"),
        ("e", "eleq2d", "v", f"|- ( N e. NN0 -> ( A e. ( STerm ` N ) <-> "
         f"A e. {ST} ) )"),
        ("f", "fveq2", "", "|- ( t = A -> ( TLv ` t ) = ( TLv ` A ) )"),
        ("g", "eleq2d", "f", "|- ( t = A -> ( N e. ( TLv ` t ) <-> "
         "N e. ( TLv ` A ) ) )"),
        ("r", "elrab", "g", f"|- ( A e. {ST} <-> ( A e. NN0 /\\ "
         "N e. ( TLv ` A ) ) )"),
        ("qed", "bitrdi", "e r"),
    ],
    "N e. NN0", ["$d n t $.", "$d n N $.", "$d t A $.", "$d t N $."],
)


def memb(c, v, cls, lvl, fn, ref):
    """Steps ` ( ph -> ( v e. ( cls `` lvl ) <-> lvl e. ( fn `` v ) ) ) ` ."""
    s1 = c.app(ref, [f"{lvl} e. NN0"], f"( {v} e. ( {cls} ` {lvl} ) <-> "
               f"( {v} e. NN0 /\\ {lvl} e. ( {fn} ` {v} ) ) )")
    s2 = c.add("biantrurd", [f"{v} e. NN0"], f"( {lvl} e. ( {fn} ` {v} ) <-> "
               f"( {v} e. NN0 /\\ {lvl} e. ( {fn} ` {v} ) ) )")
    return c.add("bitr4d", [s1, s2], f"( {v} e. ( {cls} ` {lvl} ) <-> "
                 f"{lvl} e. ( {fn} ` {v} ) )")


NAB = "( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 )"
NABP = ["N e. NN0", "A e. NN0", "B e. NN0"]


def atom_mem(s, op, t, desc, bin_=False):
    X = f"( A {op} B )"
    P = Proof()
    c = Ctx(P, NAB, parts=NABP)
    c.app(f"fc{s}nn0", ABP, f"{X} e. NN0")
    lhs = memb(c, X, "SForm", "N", "FLv", "sformel")
    fn, cls, ref = ("FLv", "SForm", "sformel") if bin_ else \
        ("TLv", "STerm", "stermel")
    res = f"( ( {fn} ` A ) i^i ( {fn} ` B ) )"
    f = c.app(f"flv{s}", ABP, f"( FLv ` {X} ) = {res}")
    f2 = c.add("eleq2d", [f], f"( N e. ( FLv ` {X} ) <-> N e. {res} )")
    el = P.raw("elin", [], f"|- ( N e. {res} <-> ( N e. ( {fn} ` A ) /\\ "
               f"N e. ( {fn} ` B ) ) )")
    both = f"( N e. ( {fn} ` A ) /\\ N e. ( {fn} ` B ) )"
    f3 = c.add("bitrdi", [f2, el], f"( N e. ( FLv ` {X} ) <-> {both} )")
    l = c.add("bitrd", [lhs, f3], f"( {X} e. ( SForm ` N ) <-> {both} )")
    ta = memb(c, "A", cls, "N", fn, ref)
    tb = memb(c, "B", cls, "N", fn, ref)
    rhs = f"( A e. ( {cls} ` N ) /\\ B e. ( {cls} ` N ) )"
    an = c.add("anbi12d", [ta, tb], f"( {rhs} <-> {both} )")
    concl = f"( {X} e. ( SForm ` N ) <-> {rhs} )"
    steps = P.done("bitr4d", [l, an], f"|- ( {NAB} -> {concl} )")
    what = "semiformulas" if bin_ else "semiterms"
    return thm(
        f"sform{s}",
        f"The code {m(X)} of {desc} is a semiformula with ` N ` bound "
        f"variables exactly when both parts are {what} with ` N ` bound "
        "variables.",
        concl, steps, NAB,
    )


NA = "( N e. NN0 /\\ A e. NN0 )"


def quant_mem(s, op, t, desc, lab):
    X = f"( {op} ` A )"
    P = Proof()
    c = Ctx(P, NA, parts=["N e. NN0", "A e. NN0"])
    c.app(f"fc{s}nn0", ["A e. NN0"], f"{X} e. NN0")
    lhs = memb(c, X, "SForm", "N", "FLv", "sformel")
    rab = "{ n e. NN0 | ( n + 1 ) e. ( FLv ` A ) }"
    f = c.app(f"flv{lab}", ["A e. NN0"], f"( FLv ` {X} ) = {rab}")
    f2 = c.add("eleq2d", [f], f"( N e. ( FLv ` {X} ) <-> N e. {rab} )")
    o = P.raw("oveq1", [], "|- ( n = N -> ( n + 1 ) = ( N + 1 ) )")
    oe = P.raw("eleq1d", [o], "|- ( n = N -> ( ( n + 1 ) e. ( FLv ` A ) "
               "<-> ( N + 1 ) e. ( FLv ` A ) ) )")
    er = P.raw("elrab", [oe], f"|- ( N e. {rab} <-> ( N e. NN0 /\\ "
               "( N + 1 ) e. ( FLv ` A ) ) )")
    f3 = c.add("bitrdi", [f2, er], f"( N e. ( FLv ` {X} ) <-> ( N e. NN0 /\\ "
               "( N + 1 ) e. ( FLv ` A ) ) )")
    bn = c.add("biantrurd", ["N e. NN0"], "( ( N + 1 ) e. ( FLv ` A ) <-> "
               "( N e. NN0 /\\ ( N + 1 ) e. ( FLv ` A ) ) )")
    f4 = c.add("bitr4d", [f3, bn], f"( N e. ( FLv ` {X} ) <-> "
               "( N + 1 ) e. ( FLv ` A ) )")
    l = c.add("bitrd", [lhs, f4], f"( {X} e. ( SForm ` N ) <-> "
              "( N + 1 ) e. ( FLv ` A ) )")
    c.app("peano2nn0", ["N e. NN0"], "( N + 1 ) e. NN0")
    r = memb(c, "A", "SForm", "( N + 1 )", "FLv", "sformel")
    concl = f"( {X} e. ( SForm ` N ) <-> A e. ( SForm ` ( N + 1 ) ) )"
    steps = P.done("bitr4d", [l, r], f"|- ( {NA} -> {concl} )")
    return thm(
        f"sform{lab}",
        f"The code {m(X)} of {desc} is a semiformula with ` N ` bound "
        "variables exactly when ` A ` is a semiformula with ` ( N + 1 ) ` "
        "bound variables.",
        concl, steps, NA, ["$d n A $.", "$d n N $."],
    )


def const_mem(name, k, word):
    P = Proof()
    c = Ctx(P, "N e. NN0", parts=["N e. NN0"])
    xn = c.app(f"fc{name}nn0", [], f"{k} e. NN0")
    s = c.app("sformel", ["N e. NN0"], f"( {k} e. ( SForm ` N ) <-> "
              f"( {k} e. NN0 /\\ N e. ( FLv ` {k} ) ) )")
    fl = P.raw(f"flv{name}", [], f"|- ( FLv ` {k} ) = NN0")
    e = c.add("eleqtrrdi", ["N e. NN0", fl], f"N e. ( FLv ` {k} )")
    j = c.add("jca", [xn, e], f"( {k} e. NN0 /\\ N e. ( FLv ` {k} ) )")
    steps = P.done("mpbird", [j, s], f"|- ( N e. NN0 -> {k} e. ( SForm ` N ) )")
    return thm(
        f"sform{name}",
        f"The code {m(k)} of {word} is a semiformula with any number of "
        "bound variables.",
        f"{k} e. ( SForm ` N )", steps, "N e. NN0",
    )


MEMS = ([atom_mem(*a) for a in ATOMS]
        + [const_mem("top", TOP, "true"), const_mem("bot", BOT, "false")]
        + [atom_mem(*b, bin_=True) for b in BINS]
        + [quant_mem(*q) for q in QUANTS])

T4 = "( T e. NN0 /\\ T < 4 )"
TD = "( ( T = 0 \\/ T = 1 ) \\/ ( T = 2 \\/ T = 3 ) )"

flvtag4 = thm(
    "flvtag4",
    "A nonnegative integer less than ` 4 ` is ` 0 ` , ` 1 ` , ` 2 ` or "
    "` 3 ` .  Used to split the atoms of formulas by their tag.",
    TD,
    [
        ("a", "simpl", "", f"|- ( {T4} -> T e. NN0 )"),
        ("z", "4z", ""),
        ("b", "a1i", "z", f"|- ( {T4} -> 4 e. ZZ )"),
        ("c", "simpr", "", f"|- ( {T4} -> T < 4 )"),
        ("j", "3jca", "a b c"),
        ("ez", "elfzo0z", "", "|- ( T e. ( 0 ..^ 4 ) <-> ( T e. NN0 /\\ "
         "4 e. ZZ /\\ T < 4 ) )"),
        ("e", "sylibr", "j ez"),
        ("fz", "fzo0to42pr", ""),
        ("f", "eleqtrdi", "e fz"),
        ("u", "elun", "", "|- ( T e. ( { 0 , 1 } u. { 2 , 3 } ) <-> "
         "( T e. { 0 , 1 } \\/ T e. { 2 , 3 } ) )"),
        ("g", "sylib", "f u"),
        ("p1", "elpri", "", "|- ( T e. { 0 , 1 } -> ( T = 0 \\/ T = 1 ) )"),
        ("p2", "elpri", "", "|- ( T e. { 2 , 3 } -> ( T = 2 \\/ T = 3 ) )"),
        ("h", "orim12i", "p1 p2"),
        ("qed", "syl", "g h"),
    ],
    T4,
)



def code(t, a):
    """Returns the code with tag ` t ` and payload ` a ` ."""
    return f"( ( {t} NPair {a} ) + 1 )"


def td(t):
    """The four tags of atoms for ` t ` ."""
    return f"( ( {t} = 0 \\/ {t} = 1 ) \\/ ( {t} = 2 \\/ {t} = 3 ) )"


def adisj(x, a, b):
    """The atoms of ` a ` and ` b ` that ` x ` may be."""
    return (f"( ( {x} = ( {a} =n {b} ) \\/ {x} = ( {a} =/=n {b} ) ) \\/ "
            f"( {x} = ( {a} <n {b} ) \\/ {x} = ( {a} -.<n {b} ) ) )")


def bdisj(x, a, b):
    return f"( {x} = ( {a} /\\n {b} ) \\/ {x} = ( {a} \\/n {b} ) )"


def qdisj(x, a):
    return f"( {x} = ( A.n ` {a} ) \\/ {x} = ( E.n ` {a} ) )"


def goal(x, n):
    """The conclusion of the inversion for ` x ` at level ` n ` ."""
    ga = (f"E. a e. ( STerm ` {n} ) E. b e. ( STerm ` {n} ) "
          f"{adisj(x, 'a', 'b')}")
    gt = c2(x)
    gb = (f"E. a e. ( SForm ` {n} ) E. b e. ( SForm ` {n} ) "
          f"{bdisj(x, 'a', 'b')}")
    gq = f"E. a e. ( SForm ` ( {n} + 1 ) ) {qdisj(x, 'a')}"
    return ga, gt, gb, gq, f"( ( {ga} \\/ {gt} ) \\/ ( {gb} \\/ {gq} ) )"


def subst(P, x, var, val, tree):
    """Proves ` ( var = val -> ( F <-> G ) ) ` for a disjunction of
    equations ` x = term ` ; leaves are (ref, before, after)."""
    if isinstance(tree[0], str):
        ref, tb, ta = tree
        e = P.raw(ref, [], f"|- ( {var} = {val} -> {tb} = {ta} )")
        fb, fa = f"{x} = {tb}", f"{x} = {ta}"
        st = P.raw("eqeq2d", [e], f"|- ( {var} = {val} -> ( {fb} <-> {fa} ) )")
        return st, fb, fa
    s1, b1, a1_ = subst(P, x, var, val, tree[0])
    s2, b2, a2 = subst(P, x, var, val, tree[1])
    fb, fa = f"( {b1} \\/ {b2} )", f"( {a1_} \\/ {a2} )"
    st = P.raw("orbi12d", [s1, s2], f"|- ( {var} = {val} -> ( {fb} <-> {fa} ) )")
    return st, fb, fa


def shape(ctx, x, k, stem, op, args, arg):
    """Steps ` ( ctx -> ( ( CTag `` x ) = k -> x = cons ) ) ` ."""
    t = tag(x)
    s = ctx.sub(f"{t} = {k}")
    o1 = s.add("oveq1d", [f"{t} = {k}"], f"( {t} NPair {arg} ) = ( {k} NPair {arg} )")
    o2 = s.add("oveq1d", [o1], f"{code(t, arg)} = {code(k, arg)}")
    e = s.add("eqtrd", [f"{x} = {code(t, arg)}", o2], f"{x} = {code(k, arg)}")
    cons = f"( {args[0]} {op} {args[1]} )" if len(args) == 2 else \
        f"( {op} ` {args[0]} )"
    v = s.app(f"fc{stem}val", [f"{a} e. NN0" for a in args],
              f"{cons} = {code(k, arg)}")
    r = s.add("eqtr4d", [e, v], f"{x} = {cons}")
    return ctx.add("ex", [r], f"( {t} = {k} -> {x} = {cons} )")


def tagcc(P, x, k1, k2):
    """Closed ` ( ( ( CTag `` x ) = k1 \\/ ... = k2 ) -> ( CTag `` x ) e. CC ) ` ."""
    t = tag(x)
    out = []
    for k in (k1, k2):
        i = P.raw("id", [], f"|- ( {t} = {k} -> {t} = {k} )")
        cc = P.raw(f"{k}cn", [], f"|- {k} e. CC")
        out.append(P.raw("eqeltrdi", [i, cc], f"|- ( {t} = {k} -> {t} e. CC )"))
    return P.raw("jaoi", out, f"|- ( ( {t} = {k1} \\/ {t} = {k2} ) -> {t} e. CC )")


DFTLV = ("|- TLv = frecs ( < , NN0 , ( x e. _V , g e. _V |-> if ( ( CTag ` x"
         " ) = 0 , ( ZZ>= ` ( ( CArg ` x ) + 1 ) ) , if ( ( CTag ` x ) = 1 , "
         "NN0 , if ( ( x = 0n \\/ x = 1n ) , NN0 , if ( ( ( CTag ` x ) = 4 \\/ "
         "( CTag ` x ) = 5 ) , ( ( g ` ( CFst ` x ) ) i^i ( g ` ( CSnd ` x ) ) "
         ") , (/) ) ) ) ) ) )")


def inv_thm():
    X, N = "X", "N"
    P = Proof()
    SX = "X e. ( SForm ` N )"
    c0 = Ctx(P, f"( N e. NN0 /\\ {SX} )", parts=["N e. NN0", SX])
    GA, GT, GB, GQ, G = goal(X, N)
    sb = c0.app("sformel", ["N e. NN0"], f"( {SX} <-> ( X e. NN0 /\\ "
                "N e. ( FLv ` X ) ) )")
    xb = c0.add("mpbid", [SX, sb], "( X e. NN0 /\\ N e. ( FLv ` X ) )")
    xn = c0.add("simpld", [xb], "X e. NN0")
    nf = c0.add("simprd", [xb], "N e. ( FLv ` X )")
    u = unfold(c0, X, xn)
    c0.add("eleqtrd", [nf, u], f"N e. {DN(X)}")
    FA, FB, AG = "( CFst ` X )", "( CSnd ` X )", "( CArg ` X )"
    PFS = f"( {FA} NPair {FB} )"
    T = tag(X)
    RX = R(X)

    # Atoms.
    k1 = c0.sub(c1(X))
    t = k1.add("iftrued", [c1(X)], f"{DN(X)} = {a1(X)}")
    k1.add("eleqtrd", [f"N e. {DN(X)}", t], f"N e. {a1(X)}")
    dft = P.raw("df-tlv", [], DFTLV)
    fn = P.raw("nn0frecs1", [dft], "|- TLv Fn NN0")
    dmi = P.raw("fndm", [], "|- ( TLv Fn NN0 -> dom TLv = NN0 )")
    dm = P.raw("ax-mp", [fn, dmi], "|- dom TLv = NN0")
    for part, el in [(FA, "elinel1"), (FB, "elinel2")]:
        e = k1.app(el, [f"N e. {a1(X)}"], f"N e. ( TLv ` {part} )")
        d = k1.app("elfvdm", [f"N e. ( TLv ` {part} )"],
                   f"{part} e. dom TLv")
        pn = k1.add("eleqtrdi", [d, dm], f"{part} e. NN0")
        ms = k1.app("stermel", ["N e. NN0"], f"( {part} e. ( STerm ` N ) "
                    f"<-> ( {part} e. NN0 /\\ N e. ( TLv ` {part} ) ) )")
        j = k1.add("jca", [pn, e], f"( {part} e. NN0 /\\ "
                   f"N e. ( TLv ` {part} ) )")
        k1.add("mpbird", [j, ms], f"{part} e. ( STerm ` N )")
    tn = k1.app("ctagltnn0", ["X e. NN0", c1(X)], f"{T} e. NN0")
    k1.add("nn0cnd", [tn], f"{T} e. CC")
    k1.add("nn0cnd", [f"{FA} e. NN0"], f"{FA} e. CC")
    cp = k1.app("ccodepair", ["X e. NN0", f"{T} e. CC", f"{FA} e. CC"],
                f"( {FA} e. NN0 /\\ {FB} e. NN0 /\\ X = {code(T, PFS)} )")
    k1.add("simp3d", [cp], f"X = {code(T, PFS)}")
    tags = k1.app("flvtag4", [f"{T} e. NN0", c1(X)], td(T))
    sh = [shape(k1, X, k, s, op, [FA, FB], PFS) for s, op, k, _ in ATOMS]
    ad = [f"X = ( {FA} {op} {FB} )" for _, op, _, _ in ATOMS]
    o01 = k1.add("orim12d", sh[:2], f"( ( {T} = 0 \\/ {T} = 1 ) -> "
                 f"( {ad[0]} \\/ {ad[1]} ) )")
    o23 = k1.add("orim12d", sh[2:], f"( ( {T} = 2 \\/ {T} = 3 ) -> "
                 f"( {ad[2]} \\/ {ad[3]} ) )")
    oa = k1.add("orim12d", [o01, o23], f"( {td(T)} -> {adisj(X, FA, FB)} )")
    k1.add("mpd", [tags, oa], adisj(X, FA, FB))
    def atree(ref, a0, b0, a1_, b1):
        ops = ["=n", "=/=n", "<n", "-.<n"]
        lv = [(ref, f"( {a0} {o} {b0} )", f"( {a1_} {o} {b1} )") for o in ops]
        return ((lv[0], lv[1]), (lv[2], lv[3]))
    h1 = subst(P, X, "a", FA, atree("oveq1", "a", "b", FA, "b"))[0]
    h2 = subst(P, X, "b", FB, atree("oveq2", FA, "b", FA, FB))[0]
    rs = P.raw("rspc2ev", [h1, h2], f"|- ( ( {FA} e. ( STerm ` N ) /\\ "
               f"{FB} e. ( STerm ` N ) /\\ {adisj(X, FA, FB)} ) -> {GA} )")
    ga = k1.use(rs, [f"{FA} e. ( STerm ` N )", f"{FB} e. ( STerm ` N )",
                     adisj(X, FA, FB)], GA)
    o = k1.add("orcd", [ga], f"( {GA} \\/ {GT} )")
    fin1 = k1.add("orcd", [o], G)

    # Not an atom.
    k2 = c0.sub(f"-. {c1(X)}")
    t = k2.add("iffalsed", [f"-. {c1(X)}"], f"{DN(X)} = {r1(X, RX)}")
    k2.add("eleqtrd", [f"N e. {DN(X)}", t], f"N e. {r1(X, RX)}")
    k3 = k2.sub(c2(X))
    o = k3.add("olcd", [c2(X)], f"( {GA} \\/ {GT} )")
    fin3 = k3.add("orcd", [o], G)
    k4 = k2.sub(f"-. {c2(X)}")
    t = k4.add("iffalsed", [f"-. {c2(X)}"], f"{r1(X, RX)} = {r2(X, RX)}")
    k4.add("eleqtrd", [f"N e. {r1(X, RX)}", t], f"N e. {r2(X, RX)}")

    def below(c, part, e):
        """From ` N e. ( R `` part ) ` : the part is below X, in NN0, and
        the restriction is ` FLv ` there."""
        d = c.app("elfvdm", [e], f"{part} e. dom {RX}")
        dmr = P.raw("dmres", [], f"|- dom {RX} = ( ( 0 ..^ X ) i^i dom FLv )")
        d2 = c.add("eleqtrdi", [d, dmr],
                   f"{part} e. ( ( 0 ..^ X ) i^i dom FLv )")
        d3 = c.app("elinel1", [f"{part} e. ( ( 0 ..^ X ) i^i dom FLv )"],
                   f"{part} e. ( 0 ..^ X )")
        c.app("elfzonn0", [f"{part} e. ( 0 ..^ X )"], f"{part} e. NN0")
        return c.app("fvres", [f"{part} e. ( 0 ..^ X )"],
                     f"( {RX} ` {part} ) = ( FLv ` {part} )")

    # Binary connectives.
    k5 = k4.sub(c3(X))
    t = k5.add("iftrued", [c3(X)], f"{r2(X, RX)} = {a3(X, RX)}")
    k5.add("eleqtrd", [f"N e. {r2(X, RX)}", t], f"N e. {a3(X, RX)}")
    for part, el in [(FA, "elinel1"), (FB, "elinel2")]:
        e = k5.app(el, [f"N e. {a3(X, RX)}"], f"N e. ( {RX} ` {part} )")
        fr = below(k5, part, f"N e. ( {RX} ` {part} )")
        e2 = k5.add("eleqtrd", [e, fr], f"N e. ( FLv ` {part} )")
        ms = k5.app("sformel", ["N e. NN0"], f"( {part} e. ( SForm ` N ) "
                    f"<-> ( {part} e. NN0 /\\ N e. ( FLv ` {part} ) ) )")
        j = k5.add("jca", [f"{part} e. NN0", e2], f"( {part} e. NN0 /\\ "
                   f"N e. ( FLv ` {part} ) )")
        k5.add("mpbird", [j, ms], f"{part} e. ( SForm ` N )")
    k5.use(tagcc(P, X, 6, 7), [c3(X)], f"{T} e. CC")
    k5.add("nn0cnd", [f"{FA} e. NN0"], f"{FA} e. CC")
    cp = k5.app("ccodepair", ["X e. NN0", f"{T} e. CC", f"{FA} e. CC"],
                f"( {FA} e. NN0 /\\ {FB} e. NN0 /\\ X = {code(T, PFS)} )")
    k5.add("simp3d", [cp], f"X = {code(T, PFS)}")
    sh = [shape(k5, X, k, s, op, [FA, FB], PFS) for s, op, k, _ in BINS]
    ob = k5.add("orim12d", sh, f"( {c3(X)} -> {bdisj(X, FA, FB)} )")
    k5.add("mpd", [c3(X), ob], bdisj(X, FA, FB))

    def btree(ref, a0, b0, a1_, b1):
        return tuple((ref, f"( {a0} {o} {b0} )", f"( {a1_} {o} {b1} )")
                     for o in ["/\\n", "\\/n"])
    h1 = subst(P, X, "a", FA, btree("oveq1", "a", "b", FA, "b"))[0]
    h2 = subst(P, X, "b", FB, btree("oveq2", FA, "b", FA, FB))[0]
    rs = P.raw("rspc2ev", [h1, h2], f"|- ( ( {FA} e. ( SForm ` N ) /\\ "
               f"{FB} e. ( SForm ` N ) /\\ {bdisj(X, FA, FB)} ) -> {GB} )")
    gb = k5.use(rs, [f"{FA} e. ( SForm ` N )", f"{FB} e. ( SForm ` N )",
                     bdisj(X, FA, FB)], GB)
    o = k5.add("orcd", [gb], f"( {GB} \\/ {GQ} )")
    fin5 = k5.add("olcd", [o], G)

    # Quantifiers.
    k6 = k4.sub(f"-. {c3(X)}")
    t = k6.add("iffalsed", [f"-. {c3(X)}"], f"{r2(X, RX)} = {r3(X, RX)}")
    k6.add("eleqtrd", [f"N e. {r2(X, RX)}", t], f"N e. {r3(X, RX)}")
    k7 = k6.sub(c4(X))
    t = k7.add("iftrued", [c4(X)], f"{r3(X, RX)} = {a4(X, RX)}")
    n7 = k7.add("eleqtrd", [f"N e. {r3(X, RX)}", t], f"N e. {a4(X, RX)}")
    RA = f"( {RX} ` {AG} )"
    o1 = P.raw("oveq1", [], "|- ( n = N -> ( n + 1 ) = ( N + 1 ) )")
    oe = P.raw("eleq1d", [o1], f"|- ( n = N -> ( ( n + 1 ) e. {RA} <-> "
               f"( N + 1 ) e. {RA} ) )")
    er = P.raw("elrab", [oe], f"|- ( N e. {a4(X, RX)} <-> ( N e. NN0 /\\ "
               f"( N + 1 ) e. {RA} ) )")
    b = k7.add("sylib", [n7, er], f"( N e. NN0 /\\ ( N + 1 ) e. {RA} )")
    e = k7.add("simprd", [b], f"( N + 1 ) e. {RA}")
    fr = below(k7, AG, f"( N + 1 ) e. {RA}")
    e2 = k7.add("eleqtrd", [e, fr], f"( N + 1 ) e. ( FLv ` {AG} )")
    k7.app("peano2nn0", ["N e. NN0"], "( N + 1 ) e. NN0")
    ms = k7.app("sformel", ["( N + 1 ) e. NN0"], f"( {AG} e. ( SForm ` "
                f"( N + 1 ) ) <-> ( {AG} e. NN0 /\\ ( N + 1 ) e. "
                f"( FLv ` {AG} ) ) )")
    j = k7.add("jca", [f"{AG} e. NN0", e2], f"( {AG} e. NN0 /\\ "
               f"( N + 1 ) e. ( FLv ` {AG} ) )")
    sa = k7.add("mpbird", [j, ms], f"{AG} e. ( SForm ` ( N + 1 ) )")
    k7.use(tagcc(P, X, 8, 9), [c4(X)], f"{T} e. CC")
    cp = k7.app("ccodetag", ["X e. NN0", f"{T} e. CC"],
                f"( {T} e. NN0 /\\ {AG} e. NN0 /\\ X = {code(T, AG)} )")
    k7.add("simp3d", [cp], f"X = {code(T, AG)}")
    sh = [shape(k7, X, k, s, op, [AG], AG) for s, op, k, _, _ in QUANTS]
    oq = k7.add("orim12d", sh, f"( {c4(X)} -> {qdisj(X, AG)} )")
    k7.add("mpd", [c4(X), oq], qdisj(X, AG))
    h1 = subst(P, X, "a", AG, tuple(
        ("fveq2", f"( {o} ` a )", f"( {o} ` {AG} )") for o in ["A.n", "E.n"]))[0]
    rs = P.raw("rspcev", [h1], f"|- ( ( {AG} e. ( SForm ` ( N + 1 ) ) /\\ "
               f"{qdisj(X, AG)} ) -> {GQ} )")
    gq = k7.use(rs, [f"{AG} e. ( SForm ` ( N + 1 ) )", qdisj(X, AG)], GQ)
    o = k7.add("olcd", [gq], f"( {GB} \\/ {GQ} )")
    fin7 = k7.add("olcd", [o], G)

    # Nothing else has a level.
    k8 = k6.sub(f"-. {c4(X)}")
    t = k8.add("iffalsed", [f"-. {c4(X)}"], f"{r3(X, RX)} = (/)")
    n8 = k8.add("eleqtrd", [f"N e. {r3(X, RX)}", t], "N e. (/)")
    ne = P.raw("noel", [], "|- -. N e. (/)")
    pm = P.raw("pm2.21i", [ne], f"|- ( N e. (/) -> {G} )")
    fin8 = k8.use(pm, ["N e. (/)"], G)
    f6 = P.raw("pm2.61dan", [fin7, fin8], f"|- ( {k6.s} -> {G} )")
    f4 = P.raw("pm2.61dan", [fin5, f6], f"|- ( {k4.s} -> {G} )")
    f2 = P.raw("pm2.61dan", [fin3, f4], f"|- ( {k2.s} -> {G} )")
    steps = P.done("pm2.61dan", [fin1, f2], f"|- ( {c0.s} -> {G} )")
    return thm(
        "sforminv",
        "Inversion for semiformulas:  a semiformula with ` N ` bound "
        "variables is an atom of two semiterms with ` N ` bound variables, "
        "true or false, a conjunction or disjunction of two semiformulas with "
        "` N ` bound variables, or a quantification of a semiformula with "
        "` ( N + 1 ) ` bound variables.  This is the case analysis used in "
        "proofs by induction on semiformulas.",
        G, steps, c0.s,
        ["$d a b n X $.", "$d a b n N $.", "$d a b $.", "$d g x $."],
    )


sforminv = inv_thm()


SFn = "( SForm ` n )"
SF1 = "( SForm ` ( n + 1 ) )"
STn = "( STerm ` n )"
GR = "<. n , m >. e. R"


def body1(n, a, b):
    return (f"( ( <. {n} , ( {a} =n {b} ) >. e. R /\\ "
            f"<. {n} , ( {a} =/=n {b} ) >. e. R ) /\\ "
            f"( <. {n} , ( {a} <n {b} ) >. e. R /\\ "
            f"<. {n} , ( {a} -.<n {b} ) >. e. R ) )")


def psi1(n):
    return (f"A. a e. ( STerm ` {n} ) A. b e. ( STerm ` {n} ) "
            f"{body1(n, 'a', 'b')}")


def psi2(n):
    return f"( <. {n} , T.n >. e. R /\\ <. {n} , F.n >. e. R )"


def body3(n, a, b):
    return (f"( ( <. {n} , {a} >. e. R /\\ <. {n} , {b} >. e. R ) -> "
            f"( <. {n} , ( {a} /\\n {b} ) >. e. R /\\ "
            f"<. {n} , ( {a} \\/n {b} ) >. e. R ) )")


def psi3(n):
    return (f"A. a e. ( SForm ` {n} ) A. b e. ( SForm ` {n} ) "
            f"{body3(n, 'a', 'b')}")


def body4(n, a):
    return (f"( <. ( {n} + 1 ) , {a} >. e. R -> "
            f"( <. {n} , ( A.n ` {a} ) >. e. R /\\ "
            f"<. {n} , ( E.n ` {a} ) >. e. R ) )")


def psi4(n):
    return f"A. a e. ( SForm ` ( {n} + 1 ) ) {body4(n, 'a')}"


def Psi(n):
    return (f"( ( {psi1(n)} /\\ {psi2(n)} ) /\\ "
            f"( {psi3(n)} /\\ {psi4(n)} ) )")


HS = (f"( ( A. n e. NN0 {psi1('n')} /\\ A. n e. NN0 {psi2('n')} ) /\\ "
      f"( A. n e. NN0 {psi3('n')} /\\ A. n e. NN0 {psi4('n')} ) )")


def chi(v):
    return f"A. k e. NN0 ( {v} e. ( SForm ` k ) -> <. k , {v} >. e. R )"


SS = f"{{ p e. NN0 | {chi('p')} }}"
IH = f"( 0 ..^ m ) C_ {SS}"


def ind_thm():
    P = Proof()
    cache = {}

    def elrab_s(v):
        """Closed ` ( v e. S <-> ( v e. NN0 /\\ chi ( v ) ) ) ` ."""
        if v in cache:
            return cache[v]
        e1 = P.raw("eleq1", [], f"|- ( p = {v} -> ( p e. ( SForm ` k ) <-> "
                   f"{v} e. ( SForm ` k ) ) )")
        o = P.raw("opeq2", [], f"|- ( p = {v} -> <. k , p >. = <. k , {v} >. )")
        e2 = P.raw("eleq1d", [o], f"|- ( p = {v} -> ( <. k , p >. e. R <-> "
                   f"<. k , {v} >. e. R ) )")
        ib = P.raw("imbi12d", [e1, e2], f"|- ( p = {v} -> ( ( p e. ( SForm ` k"
                   f" ) -> <. k , p >. e. R ) <-> ( {v} e. ( SForm ` k ) -> "
                   f"<. k , {v} >. e. R ) ) )")
        rb = P.raw("ralbidv", [ib], f"|- ( p = {v} -> ( {chi('p')} <-> "
                   f"{chi(v)} ) )")
        cache[v] = P.raw("elrab", [rb], f"|- ( {v} e. {SS} <-> ( {v} e. NN0 "
                         f"/\\ {chi(v)} ) )")
        return cache[v]

    def chi_inst(c, v, lvl):
        """From ` v e. ( 0 ..^ m ) ` and the induction hypothesis."""
        ss = P.raw("ssel", [], f"|- ( {IH} -> ( {v} e. ( 0 ..^ m ) -> "
                   f"{v} e. {SS} ) )")
        s1 = c.use(ss, [IH], f"( {v} e. ( 0 ..^ m ) -> {v} e. {SS} )")
        s2 = c.add("mpd", [f"{v} e. ( 0 ..^ m )", s1], f"{v} e. {SS}")
        s3 = c.add("sylib", [s2, elrab_s(v)], f"( {v} e. NN0 /\\ {chi(v)} )")
        s4 = c.add("simprd", [s3], chi(v))
        xs = f"( {v} e. ( SForm ` {lvl} ) -> <. {lvl} , {v} >. e. R )"
        f1 = P.raw("fveq2", [], f"|- ( k = {lvl} -> ( SForm ` k ) = "
                   f"( SForm ` {lvl} ) )")
        e1 = P.raw("eleq2d", [f1], f"|- ( k = {lvl} -> ( {v} e. ( SForm ` k )"
                   f" <-> {v} e. ( SForm ` {lvl} ) ) )")
        o1 = P.raw("opeq1", [], f"|- ( k = {lvl} -> <. k , {v} >. = "
                   f"<. {lvl} , {v} >. )")
        e2 = P.raw("eleq1d", [o1], f"|- ( k = {lvl} -> ( <. k , {v} >. e. R "
                   f"<-> <. {lvl} , {v} >. e. R ) )")
        ib = P.raw("imbi12d", [e1, e2], f"|- ( k = {lvl} -> ( ( {v} e. "
                   f"( SForm ` k ) -> <. k , {v} >. e. R ) <-> {xs} ) )")
        rs = P.raw("rspcv", [ib], f"|- ( {lvl} e. NN0 -> ( {chi(v)} -> "
                   f"{xs} ) )")
        s5 = c.use(rs, [f"{lvl} e. NN0"], f"( {chi(v)} -> {xs} )")
        return c.add("mpd", [s4, s5], xs)

    def below(c, v, cons, ref, parts):
        """Steps ` v e. ( 0 ..^ m ) ` from ` m = cons ` ."""
        lt = c.app(ref, parts, f"{v} < {cons}")
        l2 = c.add("breqtrrd", [lt, f"m = {cons}"], f"{v} < m")
        mz = c.add("nn0zd", ["m e. NN0"], "m e. ZZ")
        j = c.add("3jca", [f"{v} e. NN0", mz, l2],
                  f"( {v} e. NN0 /\\ m e. ZZ /\\ {v} < m )")
        ez = P.raw("elfzo0z", [], f"|- ( {v} e. ( 0 ..^ m ) <-> ( {v} e. NN0 "
                   f"/\\ m e. ZZ /\\ {v} < m ) )")
        return c.add("sylibr", [j, ez], f"{v} e. ( 0 ..^ m )")

    def ex2(d1, d2, disj):
        """Closed ` ( A. a A. b ( disj -> GR ) <-> ( E. a E. b disj -> GR ) ) ` ."""
        v1 = P.raw("r19.23v", [], f"|- ( A. b e. {d2} ( {disj} -> {GR} ) <-> "
                   f"( E. b e. {d2} {disj} -> {GR} ) )")
        v2 = P.raw("ralbii", [v1], f"|- ( A. a e. {d1} A. b e. {d2} ( {disj} "
                   f"-> {GR} ) <-> A. a e. {d1} ( E. b e. {d2} {disj} -> {GR} ) )")
        v3 = P.raw("r19.23v", [], f"|- ( A. a e. {d1} ( E. b e. {d2} {disj} "
                   f"-> {GR} ) <-> ( E. a e. {d1} E. b e. {d2} {disj} -> {GR} ) )")
        return P.raw("bitri", [v2, v3], f"|- ( A. a e. {d1} A. b e. {d2} "
                     f"( {disj} -> {GR} ) <-> ( E. a e. {d1} E. b e. {d2} "
                     f"{disj} -> {GR} ) )")

    def hit(c, E, fact):
        """Steps ` ( c -> ( m = E -> GR ) ) ` from ` <. n , E >. e. R ` ."""
        o = P.raw("opeq2", [], f"|- ( m = {E} -> <. n , m >. = <. n , {E} >. )")
        e = P.raw("eleq1d", [o], f"|- ( m = {E} -> ( {GR} <-> "
                  f"<. n , {E} >. e. R ) )")
        return c.add("syl5ibrcom", [fact, e], f"( m = {E} -> {GR} )")

    GA, GT, GB, GQ, GM = goal("m", "n")
    Lm = Ctx(P, f"( m e. NN0 /\\ {IH} )", parts=["m e. NN0", IH])
    L00 = Lm.sub("n e. NN0")
    L0 = L00.sub(f"m e. {SFn}")
    L0.app("sforminv", ["n e. NN0", f"m e. {SFn}"], GM)

    # Atoms, from the instance of the first hypothesis.
    b1 = body1("n", "a", "b")
    Q = Ctx(P, b1, parts=[b1])
    ops = ["=n", "=/=n", "<n", "-.<n"]
    pr = [Q.add("simpld", [b1], f"( <. n , ( a =n b ) >. e. R /\\ "
                f"<. n , ( a =/=n b ) >. e. R )"),
          Q.add("simprd", [b1], f"( <. n , ( a <n b ) >. e. R /\\ "
                f"<. n , ( a -.<n b ) >. e. R )")]
    hs = []
    for i, o in enumerate(ops):
        E = f"( a {o} b )"
        f = Q.add("simpld" if i % 2 == 0 else "simprd", [pr[i // 2]],
                  f"<. n , {E} >. e. R")
        hs.append(hit(Q, E, f))
    ad = adisj("m", "a", "b")
    eqs = [f"m = ( a {o} b )" for o in ops]
    j01 = Q.add("jaod", hs[:2], f"( ( {eqs[0]} \\/ {eqs[1]} ) -> {GR} )")
    j23 = Q.add("jaod", hs[2:], f"( ( {eqs[2]} \\/ {eqs[3]} ) -> {GR} )")
    q = Q.add("jaod", [j01, j23], f"( {ad} -> {GR} )")
    r1 = P.raw("ralimi", [q], f"|- ( A. b e. {STn} {b1} -> A. b e. {STn} "
               f"( {ad} -> {GR} ) )")
    r2 = P.raw("ralimi", [r1], f"|- ( {psi1('n')} -> A. a e. {STn} A. b e. "
               f"{STn} ( {ad} -> {GR} ) )")
    ca = P.raw("sylib", [r2, ex2(STn, STn, ad)], f"|- ( {psi1('n')} -> "
               f"( {GA} -> {GR} ) )")

    # True and false.
    p2 = psi2("n")
    Q2 = Ctx(P, p2, parts=[p2])
    ht = []
    for k, r in [("T.n", "simpld"), ("F.n", "simprd")]:
        f = Q2.add(r, [p2], f"<. n , {k} >. e. R")
        ht.append(hit(Q2, k, f))
    ct = Q2.add("jaod", ht, f"( {GT} -> {GR} )")

    # Binary connectives.
    b3 = body3("n", "a", "b")
    bd = bdisj("m", "a", "b")
    Lb = L0.sub(f"( a e. {SFn} /\\ b e. {SFn} )")
    Lb.add("simpld", [f"( a e. {SFn} /\\ b e. {SFn} )"], f"a e. {SFn}")
    Lb.add("simprd", [f"( a e. {SFn} /\\ b e. {SFn} )"], f"b e. {SFn}")
    ssn = P.raw("sformss", [], f"|- {SFn} C_ NN0")
    for v in "ab":
        si = P.raw("sseli", [ssn], f"|- ( {v} e. {SFn} -> {v} e. NN0 )")
        Lb.use(si, [f"{v} e. {SFn}"], f"{v} e. NN0")
    Lb2 = Lb.sub(b3)
    both = "( <. n , ( a /\\n b ) >. e. R /\\ <. n , ( a \\/n b ) >. e. R )"
    imps = []
    for i, (s, op, t, _) in enumerate(BINS):
        cons = f"( a {op} b )"
        L3 = Lb2.sub(f"m = {cons}")
        for v, w in [("a", 1), ("b", 2)]:
            below(L3, v, cons, f"fc{s}lt{w}", ["a e. NN0", "b e. NN0"])
            ci = chi_inst(L3, v, "n")
            L3.add("mpd", [f"{v} e. {SFn}", ci], f"<. n , {v} >. e. R")
        j = L3.add("jca", ["<. n , a >. e. R", "<. n , b >. e. R"],
                   "( <. n , a >. e. R /\\ <. n , b >. e. R )")
        cc = L3.add("mpd", [j, b3], both)
        r = L3.add("simpld" if i == 0 else "simprd", [cc],
                   f"<. n , {cons} >. e. R")
        o = L3.add("opeq2d", [f"m = {cons}"], f"<. n , m >. = <. n , {cons} >.")
        g = L3.add("eqeltrd", [o, r], GR)
        imps.append(Lb2.add("ex", [g], f"( m = {cons} -> {GR} )"))
    jb = Lb2.add("jaod", imps, f"( {bd} -> {GR} )")
    W = f"( {bd} -> {GR} )"
    eb = Lb.add("ex", [jb], f"( {b3} -> {W} )")
    AB3 = f"A. a e. {SFn} A. b e. {SFn} ( {b3} -> {W} )"
    rb = L0.add("ralrimivva", [eb], AB3)
    m1 = P.raw("ralim", [], f"|- ( A. b e. {SFn} ( {b3} -> {W} ) -> "
               f"( A. b e. {SFn} {b3} -> A. b e. {SFn} {W} ) )")
    m2 = P.raw("ralimi", [m1], f"|- ( {AB3} -> A. a e. {SFn} ( A. b e. {SFn} "
               f"{b3} -> A. b e. {SFn} {W} ) )")
    m3 = P.raw("ralim", [], f"|- ( A. a e. {SFn} ( A. b e. {SFn} {b3} -> "
               f"A. b e. {SFn} {W} ) -> ( {psi3('n')} -> A. a e. {SFn} "
               f"A. b e. {SFn} {W} ) )")
    m4 = P.raw("syl", [m2, m3], f"|- ( {AB3} -> ( {psi3('n')} -> A. a e. "
               f"{SFn} A. b e. {SFn} {W} ) )")
    m5 = P.raw("imbitrdi", [m4, ex2(SFn, SFn, bd)], f"|- ( {AB3} -> "
               f"( {psi3('n')} -> ( {GB} -> {GR} ) ) )")
    L0.use(m5, [AB3], f"( {psi3('n')} -> ( {GB} -> {GR} ) )")

    # Quantifiers.
    b4 = body4("n", "a")
    qd = qdisj("m", "a")
    Lq = L0.sub(f"a e. {SF1}")
    Lq.app("peano2nn0", ["n e. NN0"], "( n + 1 ) e. NN0")
    ss1 = P.raw("sformss", [], f"|- {SF1} C_ NN0")
    si = P.raw("sseli", [ss1], f"|- ( a e. {SF1} -> a e. NN0 )")
    Lq.use(si, [f"a e. {SF1}"], "a e. NN0")
    Lq2 = Lq.sub(b4)
    both = "( <. n , ( A.n ` a ) >. e. R /\\ <. n , ( E.n ` a ) >. e. R )"
    imps = []
    for i, (s, op, t, _, lab) in enumerate(QUANTS):
        cons = f"( {op} ` a )"
        L3 = Lq2.sub(f"m = {cons}")
        below(L3, "a", cons, f"fc{s}lt", ["a e. NN0"])
        ci = chi_inst(L3, "a", "( n + 1 )")
        ra = L3.add("mpd", [f"a e. {SF1}", ci], "<. ( n + 1 ) , a >. e. R")
        cc = L3.add("mpd", [ra, b4], both)
        r = L3.add("simpld" if i == 0 else "simprd", [cc],
                   f"<. n , {cons} >. e. R")
        o = L3.add("opeq2d", [f"m = {cons}"], f"<. n , m >. = <. n , {cons} >.")
        g = L3.add("eqeltrd", [o, r], GR)
        imps.append(Lq2.add("ex", [g], f"( m = {cons} -> {GR} )"))
    jq = Lq2.add("jaod", imps, f"( {qd} -> {GR} )")
    W = f"( {qd} -> {GR} )"
    eq_ = Lq.add("ex", [jq], f"( {b4} -> {W} )")
    A4 = f"A. a e. {SF1} ( {b4} -> {W} )"
    L0.add("ralrimiva", [eq_], A4)
    m1 = P.raw("ralim", [], f"|- ( {A4} -> ( {psi4('n')} -> A. a e. {SF1} "
               f"{W} ) )")
    v1 = P.raw("r19.23v", [], f"|- ( A. a e. {SF1} {W} <-> ( {GQ} -> {GR} ) )")
    m2 = P.raw("imbitrdi", [m1, v1], f"|- ( {A4} -> ( {psi4('n')} -> "
               f"( {GQ} -> {GR} ) ) )")
    L0.use(m2, [A4], f"( {psi4('n')} -> ( {GQ} -> {GR} ) )")

    # All cases at level n.
    Ps = Psi("n")
    L1 = L0.sub(Ps)
    p12 = L1.add("simpld", [Ps], f"( {psi1('n')} /\\ {psi2('n')} )")
    p34 = L1.add("simprd", [Ps], f"( {psi3('n')} /\\ {psi4('n')} )")
    L1.add("simpld", [p12], psi1("n"))
    L1.add("simprd", [p12], psi2("n"))
    L1.add("simpld", [p34], psi3("n"))
    L1.add("simprd", [p34], psi4("n"))
    ja = L1.use(ca, [psi1("n")], f"( {GA} -> {GR} )")
    jt = L1.use(ct, [psi2("n")], f"( {GT} -> {GR} )")
    jb = L1.add("mpd", [psi3("n"), f"( {psi3('n')} -> ( {GB} -> {GR} ) )"],
                f"( {GB} -> {GR} )")
    jq = L1.add("mpd", [psi4("n"), f"( {psi4('n')} -> ( {GQ} -> {GR} ) )"],
                f"( {GQ} -> {GR} )")
    j1 = L1.add("jaod", [ja, jt], f"( ( {GA} \\/ {GT} ) -> {GR} )")
    j2 = L1.add("jaod", [jb, jq], f"( ( {GB} \\/ {GQ} ) -> {GR} )")
    j = L1.add("jaod", [j1, j2], f"( {GM} -> {GR} )")
    g = L1.add("mpd", [GM, j], GR)
    e0 = L0.add("ex", [g], f"( {Ps} -> {GR} )")
    XY = f"( m e. {SFn} -> {GR} )"
    e1 = L00.add("ex", [e0], f"( m e. {SFn} -> ( {Ps} -> {GR} ) )")
    V = f"A. n e. NN0 ( m e. {SFn} -> ( {Ps} -> {GR} ) )"
    Lm.add("ralrimiva", [e1], V)
    p4 = P.raw("pm2.04", [], f"|- ( ( m e. {SFn} -> ( {Ps} -> {GR} ) ) -> "
               f"( {Ps} -> {XY} ) )")
    ri = P.raw("ralimi", [p4], f"|- ( {V} -> A. n e. NN0 ( {Ps} -> {XY} ) )")
    ra = P.raw("ralim", [], f"|- ( A. n e. NN0 ( {Ps} -> {XY} ) -> "
               f"( A. n e. NN0 {Ps} -> A. n e. NN0 {XY} ) )")
    sy = P.raw("syl", [ri, ra], f"|- ( {V} -> ( A. n e. NN0 {Ps} -> "
               f"A. n e. NN0 {XY} ) )")
    a12 = P.raw("r19.26", [], f"|- ( A. n e. NN0 ( {psi1('n')} /\\ "
                f"{psi2('n')} ) <-> ( A. n e. NN0 {psi1('n')} /\\ "
                f"A. n e. NN0 {psi2('n')} ) )")
    a34 = P.raw("r19.26", [], f"|- ( A. n e. NN0 ( {psi3('n')} /\\ "
                f"{psi4('n')} ) <-> ( A. n e. NN0 {psi3('n')} /\\ "
                f"A. n e. NN0 {psi4('n')} ) )")
    aa = P.raw("r19.26", [], f"|- ( A. n e. NN0 {Ps} <-> ( A. n e. NN0 "
               f"( {psi1('n')} /\\ {psi2('n')} ) /\\ A. n e. NN0 "
               f"( {psi3('n')} /\\ {psi4('n')} ) ) )")
    an = P.raw("anbi12i", [a12, a34], f"|- ( ( A. n e. NN0 ( {psi1('n')} "
               f"/\\ {psi2('n')} ) /\\ A. n e. NN0 ( {psi3('n')} /\\ "
               f"{psi4('n')} ) ) <-> {HS} )")
    hb = P.raw("bitri", [aa, an], f"|- ( A. n e. NN0 {Ps} <-> {HS} )")
    hi = P.raw("biimpri", [hb], f"|- ( {HS} -> A. n e. NN0 {Ps} )")
    s5 = P.raw("syl5", [hi, sy], f"|- ( {V} -> ( {HS} -> A. n e. NN0 "
               f"{XY} ) )")
    f1 = P.raw("fveq2", [], "|- ( n = k -> ( SForm ` n ) = ( SForm ` k ) )")
    e1_ = P.raw("eleq2d", [f1], "|- ( n = k -> ( m e. ( SForm ` n ) <-> "
                "m e. ( SForm ` k ) ) )")
    o1 = P.raw("opeq1", [], "|- ( n = k -> <. n , m >. = <. k , m >. )")
    e2_ = P.raw("eleq1d", [o1], "|- ( n = k -> ( <. n , m >. e. R <-> "
                "<. k , m >. e. R ) )")
    ib = P.raw("imbi12d", [e1_, e2_], f"|- ( n = k -> ( {XY} <-> "
               "( m e. ( SForm ` k ) -> <. k , m >. e. R ) ) )")
    cv = P.raw("cbvralvw", [ib], f"|- ( A. n e. NN0 {XY} <-> {chi('m')} )")
    s6 = P.raw("imbitrdi", [s5, cv], f"|- ( {V} -> ( {HS} -> {chi('m')} ) )")
    Lm.use(s6, [V], f"( {HS} -> {chi('m')} )")
    Lm2 = Lm.sub(HS)
    cm = Lm2.add("mpd", [HS, f"( {HS} -> {chi('m')} )"], chi("m"))
    jm = Lm2.add("jca", ["m e. NN0", cm], f"( m e. NN0 /\\ {chi('m')} )")
    ms = Lm2.add("sylibr", [jm, elrab_s("m")], f"m e. {SS}")
    x3 = P.raw("exp31", [ms], f"|- ( m e. NN0 -> ( {IH} -> ( {HS} -> "
               f"m e. {SS} ) ) )")
    c3_ = P.raw("com3r", [x3], f"|- ( {HS} -> ( m e. NN0 -> ( {IH} -> "
                f"m e. {SS} ) ) )")
    AM = f"A. m e. NN0 ( {IH} -> m e. {SS} )"
    rr = P.raw("ralrimiv", [c3_], f"|- ( {HS} -> {AM} )")
    sr = P.raw("ssrab2", [], f"|- {SS} C_ NN0")
    ni = P.raw("nn0frecsind", [], f"|- ( ( {SS} C_ NN0 /\\ {AM} ) -> "
               f"{SS} = NN0 )")
    mp = P.raw("mpan", [sr, ni], f"|- ( {AM} -> {SS} = NN0 )")
    se = P.raw("syl", [rr, mp], f"|- ( {HS} -> {SS} = NN0 )")
    ec = P.raw("eqcomd", [se], f"|- ( {HS} -> NN0 = {SS} )")
    rb2 = P.raw("rabid2", [], f"|- ( NN0 = {SS} <-> A. p e. NN0 {chi('p')} )")
    al = P.raw("sylib", [ec, rb2], f"|- ( {HS} -> A. p e. NN0 {chi('p')} )")
    PK = "( p e. ( SForm ` k ) -> <. k , p >. e. R )"
    rc = P.raw("ralcom", [], f"|- ( A. p e. NN0 {chi('p')} <-> "
               f"A. k e. NN0 A. p e. NN0 {PK} )")
    al2 = P.raw("sylib", [al, rc], f"|- ( {HS} -> A. k e. NN0 A. p e. NN0 "
                f"{PK} )")
    rs = P.raw("sformss", [], "|- ( SForm ` k ) C_ NN0")
    rl = P.raw("ralss", [], "|- ( ( SForm ` k ) C_ NN0 -> ( A. p e. "
               "( SForm ` k ) <. k , p >. e. R <-> A. p e. NN0 "
               f"{PK} ) )")
    rm = P.raw("ax-mp", [rs, rl], "|- ( A. p e. ( SForm ` k ) <. k , p >. "
               f"e. R <-> A. p e. NN0 {PK} )")
    rbi = P.raw("ralbii", [rm], "|- ( A. k e. NN0 A. p e. ( SForm ` k ) "
                f"<. k , p >. e. R <-> A. k e. NN0 A. p e. NN0 {PK} )")
    al3 = P.raw("sylibr", [al2, rbi], f"|- ( {HS} -> A. k e. NN0 A. p e. "
                "( SForm ` k ) <. k , p >. e. R )")
    f2 = P.raw("fveq2", [], "|- ( k = n -> ( SForm ` k ) = ( SForm ` n ) )")
    o2 = P.raw("opeq1", [], "|- ( k = n -> <. k , p >. = <. n , p >. )")
    e3 = P.raw("eleq1d", [o2], "|- ( k = n -> ( <. k , p >. e. R <-> "
               "<. n , p >. e. R ) )")
    rq = P.raw("raleqbidv", [f2, e3], "|- ( k = n -> ( A. p e. ( SForm ` k )"
               " <. k , p >. e. R <-> A. p e. ( SForm ` n ) <. n , p >. e. R"
               " ) )")
    FIN = "A. n e. NN0 A. p e. ( SForm ` n ) <. n , p >. e. R"
    cv2 = P.raw("cbvralvw", [rq], "|- ( A. k e. NN0 A. p e. ( SForm ` k ) "
                f"<. k , p >. e. R <-> {FIN} )")
    steps = P.done("sylib", [al3, cv2], f"|- ( {HS} -> {FIN} )")
    return thm(
        "sformind",
        "Structural induction on semiformulas of all levels at once.  The "
        "property of a semiformula ` p ` with ` n ` bound variables is "
        "` <. n , p >. e. R ` .  If it holds for all atoms of semiterms, for "
        "true and false, is preserved by conjunction and disjunction at each "
        "level, and passes from a semiformula with ` ( n + 1 ) ` bound "
        "variables to its two quantifications with ` n ` bound variables, "
        "then it holds for every semiformula.  The proof is by strong "
        "induction on the code with ~ nn0frecsind , using ~ sforminv .",
        FIN, steps, HS, ["$d a b k m n p R $."],
    )


sformind = ind_thm()

ALL = ([flvval] + EQS + [sformval, sformel, sformss] + MEMS
       + [flvtag4, sforminv, sformind])
