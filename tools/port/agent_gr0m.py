"""Models of the theories of arithmetic:  satisfaction of an implication,
truth of the six equality axioms ` EQn ` in every semiring, the meaning of
` ( BOrn `` N ) ` and the truth of Cobham's theory ` R0n ` in the standard
model ` ( CCfld |`s NN0 ) ` , and the consistency of both theories by
soundness."""
AUTHOR = "opus"
MOD = None

W0 = "( CCfld |`s NN0 )"
NM = "( NN0 ^m NN0 )"
M0 = f"( ( Base ` {W0} ) ^m NN0 )"
MW = "( ( Base ` W ) ^m NN0 )"
BW = "( Base ` W )"
B0W = f"( Base ` {W0} )"


def thm(label, text, concl, steps, dv=()):
    """Packs one theorem with no Lean counterpart."""
    if not concl.startswith("|- "):
        concl = "|- " + concl
    return dict(
        label=label, lean=None, module=MOD, text=text, hyps=[],
        concl=concl, steps=steps, dvlines=list(dv),
    )


class Proof:
    """A list of worksheet steps with fresh step names."""

    def __init__(self):
        self.steps = []
        self.n = 0

    def raw(self, ref, hyps, stmt):
        """Adds one step and returns its name."""
        self.n += 1
        name = f"s{self.n}"
        if not stmt.startswith("|- "):
            stmt = "|- " + stmt
        self.steps.append((name, ref, " ".join(hyps), stmt))
        return name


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

    def has(self, rhs):
        """Tells whether ` ( ph -> rhs ) ` is proved here or in a parent."""
        if rhs in self.facts:
            return True
        return self.parent is not None and self.parent.has(rhs)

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

    def known(self, step, rhs):
        """Weakens the closed step ` step ` proving ` rhs ` ."""
        if self.has(rhs):
            return self.get(rhs)
        return self.add("a1i", [step], rhs)

    def app(self, ref, parts, rhs):
        """Applies the closed ` ( ( parts ) -> rhs ) ` to known facts."""
        if len(parts) == 1:
            c = self.P.raw(ref, [], f"|- ( {parts[0]} -> {rhs} )")
            return self.add("syl", [parts[0], c], rhs)
        an = " /\\ ".join(parts)
        c = self.P.raw(ref, [], f"|- ( ( {an} ) -> {rhs} )")
        r = {2: "syl2anc", 3: "syl3anc"}[len(parts)]
        return self.add(r, list(parts) + [c], rhs)


def R(t):
    """Renders an expression tree as set.mm tokens."""
    if isinstance(t, str):
        return t
    if t[0] == "fv":
        return f"( {t[1]} ` {R(t[2])} )"
    return f"( {R(t[1])} {t[2]} {R(t[3])} )"


def fv(f, a):
    return ("fv", f, a)


def ov(a, op, b):
    return ("ov", a, op, b)


def bv(k):
    return fv("BVar", str(k))


def eq(a, b):
    return ov(a, "=n", b)


def lt(a, b):
    return ov(a, "<n", b)


def imp(a, b):
    return ov(a, "->n", b)


def al(a, k=1):
    for _ in range(k):
        a = fv("A.n", a)
    return a


B0, B1, B2, B3 = bv(0), bv(1), bv(2), bv(3)
AX = [
    al(eq(B0, B0)),
    al(imp(eq(B1, B0), eq(B0, B1)), 2),
    al(imp(eq(B2, B1), imp(eq(B1, B0), eq(B2, B0))), 3),
    al(imp(eq(B3, B2), imp(eq(B1, B0),
                           eq(ov(B3, "+n", B1), ov(B2, "+n", B0)))), 4),
    al(imp(eq(B3, B2), imp(eq(B1, B0),
                           eq(ov(B3, ".n", B1), ov(B2, ".n", B0)))), 4),
    al(imp(eq(B3, B2), imp(eq(B1, B0), imp(lt(B3, B1), lt(B2, B0)))), 4),
]
E = [R(a) for a in AX]
NAMES = ["refl", "sym", "tr", "add", "mul", "lt"]


def sat(x, b="B", f="F", w="W"):
    """Satisfaction of the code ` x ` ."""
    return f"{b} ( ( Satn ` {w} ) ` {x} ) {f}"


def tv(t, b, f="f", w="W"):
    """Value of the term code ` t ` ."""
    return f"( {b} ( ( TValn ` {w} ) ` {R(t)} ) {f} )"


# Satisfaction of an implication.


def imthm():
    P = Proof()
    SA, SC = "A e. ( SForm ` N )", "C e. ( SForm ` N )"
    BF = f"( B e. {MW} /\\ F e. {MW} )"
    s = f"( ( W e. V /\\ ( {SA} /\\ {SC} ) ) /\\ {BF} )"
    c = Ctx(P, s)
    c.facts["W e. V"] = P.raw("simpll", [], f"( {s} -> W e. V )")
    c.facts[SA] = P.raw("simplrl", [], f"( {s} -> {SA} )")
    c.facts[SC] = P.raw("simplrr", [], f"( {s} -> {SC} )")
    c.facts[BF] = P.raw("simpr", [], f"( {s} -> {BF} )")
    ss = P.raw("sformss", [], "( SForm ` N ) C_ NN0")
    c.add("sselid", [ss, SA], "A e. NN0")
    c.add("sselid", [ss, SC], "C e. NN0")
    I, O, FA = "( A ->n C )", "( ( FNeg ` A ) \\/n C )", "( FNeg ` A )"
    e = c.app("lkndimval", ["A e. NN0", "C e. NN0"], f"{I} = {O}")
    e = c.add("fveq2d", [e], f"( ( Satn ` W ) ` {I} ) = "
              f"( ( Satn ` W ) ` {O} )")
    e1 = c.add("breqd", [e], f"( {sat(I)} <-> {sat(O)} )")
    c.app("sfnegnn0", [SA], f"{FA} e. NN0")
    e2 = c.app("satnorb", ["W e. V", f"{FA} e. NN0", "C e. NN0"],
               f"( {sat(O)} <-> ( {sat(FA)} \\/ {sat('C')} ) )")
    e3 = c.app("satnfneg", ["W e. V", SA, BF],
               f"( {sat(FA)} <-> -. {sat('A')} )")
    e4 = c.add("orbi1d", [e3], f"( ( {sat(FA)} \\/ {sat('C')} ) <-> "
               f"( -. {sat('A')} \\/ {sat('C')} ) )")
    e = c.add("3bitrd", [e1, e2, e4], f"( {sat(I)} <-> "
              f"( -. {sat('A')} \\/ {sat('C')} ) )")
    im = P.raw("imor", [], f"( ( {sat('A')} -> {sat('C')} ) <-> "
               f"( -. {sat('A')} \\/ {sat('C')} ) )")
    fin = f"( {sat(I)} <-> ( {sat('A')} -> {sat('C')} ) )"
    c.add("bitr4di", [e, im], fin)
    return thm(
        "eqthnmim",
        "An implication ~ df-imn between semiformulas is satisfied exactly "
        "when satisfaction of the antecedent implies satisfaction of the "
        "consequent.",
        f"( {s} -> {fin} )", P.steps)


def imatomthm(label, kind):
    """Satisfaction of an implication with an atomic antecedent."""
    P = Proof()
    N3 = "( A e. NN0 /\\ C e. NN0 /\\ D e. NN0 )"
    BF = f"( B e. {MW} /\\ F e. {MW} )"
    s = f"( ( W e. V /\\ {N3} ) /\\ {BF} )"
    c = Ctx(P, s)
    c.facts["W e. V"] = P.raw("simpll", [], f"( {s} -> W e. V )")
    for v, r in zip("ACD", ["simplr1", "simplr2", "simplr3"]):
        c.facts[f"{v} e. NN0"] = P.raw(r, [], f"( {s} -> {v} e. NN0 )")
    c.facts[BF] = P.raw("simpr", [], f"( {s} -> {BF} )")
    ta, tc = tv("A", "B", "F"), tv("C", "B", "F")
    if kind == "eq":
        op, nop, ncl, fneg, satn = ("=n", "=/=n", "fcnenn0", "fnegeq",
                                    "satnneb")
        acl = "fceqnn0"
        rel = f"{ta} = {tc}"
        nrel = f"{ta} =/= {tc}"
    else:
        op, nop, ncl, fneg, satn = ("<n", "-.<n", "fcnltnn0", "fneglt",
                                    "satnnltb")
        acl = "fcltnn0"
        rel = f"{ta} ( lt ` W ) {tc}"
        nrel = f"-. {rel}"
    At, Nt = f"( A {op} C )", f"( A {nop} C )"
    I = f"( {At} ->n D )"
    O1 = f"( ( FNeg ` {At} ) \\/n D )"
    O = f"( {Nt} \\/n D )"
    c.app(acl, ["A e. NN0", "C e. NN0"], f"{At} e. NN0")
    c.app(ncl, ["A e. NN0", "C e. NN0"], f"{Nt} e. NN0")
    l = c.app("lkndimval", [f"{At} e. NN0", "D e. NN0"], f"{I} = {O1}")
    g = c.app(fneg, ["A e. NN0", "C e. NN0"], f"( FNeg ` {At} ) = {Nt}")
    o = c.add("oveq1d", [g], f"{O1} = {O}")
    e = c.add("eqtrd", [l, o], f"{I} = {O}")
    e = c.add("fveq2d", [e], f"( ( Satn ` W ) ` {I} ) = "
              f"( ( Satn ` W ) ` {O} )")
    e1 = c.add("breqd", [e], f"( {sat(I)} <-> {sat(O)} )")
    e2 = c.app("satnorb", ["W e. V", f"{Nt} e. NN0", "D e. NN0"],
               f"( {sat(O)} <-> ( {sat(Nt)} \\/ {sat('D')} ) )")
    n1 = c.app(satn, ["W e. V", "A e. NN0", "C e. NN0"],
               f"( {sat(Nt)} <-> ( {BF} /\\ {nrel} ) )")
    n2 = c.add("biantrurd", [BF], f"( {nrel} <-> ( {BF} /\\ {nrel} ) )")
    n3 = c.add("bitr4d", [n1, n2], f"( {sat(Nt)} <-> {nrel} )")
    e3 = c.add("orbi1d", [n3], f"( ( {sat(Nt)} \\/ {sat('D')} ) <-> "
               f"( {nrel} \\/ {sat('D')} ) )")
    e = c.add("3bitrd", [e1, e2, e3], f"( {sat(I)} <-> "
              f"( {nrel} \\/ {sat('D')} ) )")
    fin = f"( {sat(I)} <-> ( {rel} -> {sat('D')} ) )"
    im = P.raw("imor", [], f"( ( {rel} -> {sat('D')} ) <-> "
               f"( -. {rel} \\/ {sat('D')} ) )")
    if kind == "eq":
        d = P.raw("df-ne", [], f"( {nrel} <-> -. {rel} )")
        d = P.raw("orbi1i", [d], f"( ( {nrel} \\/ {sat('D')} ) <-> "
                  f"( -. {rel} \\/ {sat('D')} ) )")
        d = P.raw("bitr4i", [d, im], f"( ( {nrel} \\/ {sat('D')} ) <-> "
                  f"( {rel} -> {sat('D')} ) )")
        c.add("bitrdi", [e, d], fin)
        what = "an equation"
        say = "the values of the two terms are equal"
    else:
        c.add("bitr4di", [e, im], fin)
        what = "a strict inequality"
        say = "the values of the two terms are in the order of the structure"
    return thm(
        label,
        f"An implication ~ df-imn whose antecedent is {what} is satisfied "
        f"exactly when the consequent is satisfied whenever {say}.  "
        "Unlike ~ eqthnmim , the codes need not be semiformulas.",
        f"( {s} -> {fin} )", P.steps)


# The equality axioms hold in every semiring.


class Codes:
    """Closed proofs that closed codes are nonnegative integers."""

    def __init__(self, P):
        self.P, self.memo = P, {}

    def nn0(self, t):
        key = R(t)
        if key in self.memo:
            return self.memo[key]
        P = self.P
        st = f"{key} e. NN0"
        if t[0] == "fv" and t[1] == "BVar":
            k = t[2]
            n = P.raw(f"{k}nn0", [], f"{k} e. NN0")
            s = P.raw("tcbvarcl", [], f"( {k} e. NN0 -> {st} )")
            s = P.raw("ax-mp", [n, s], st)
        elif t[0] == "fv" and t[1] == "A.n":
            a = self.nn0(t[2])
            s = P.raw("fcalnn0", [], f"( {R(t[2])} e. NN0 -> {st} )")
            s = P.raw("ax-mp", [a, s], st)
        else:
            a, b = R(t[1]), R(t[3])
            op = t[2]
            if op == "->n":
                s = self.imnn0(t)
            else:
                x, y = self.nn0(t[1]), self.nn0(t[3])
                ref = {"=n": "fceqnn0", "<n": "fcltnn0", "+n": "tcplnnn",
                       ".n": "tcmunnn"}[op]
                if op in ("+n", ".n"):
                    s = P.raw(ref, [], f"( ( {a} e. NN0 /\\ {b} e. NN0 ) -> "
                              f"{key} e. NN )")
                    s = P.raw("mp2an", [x, y, s], f"{key} e. NN")
                    s = P.raw("nnnn0i", [s], st)
                else:
                    s = P.raw(ref, [], f"( ( {a} e. NN0 /\\ {b} e. NN0 ) -> "
                              f"{st} )")
                    s = P.raw("mp2an", [x, y, s], st)
        self.memo[key] = s
        return s

    def imnn0(self, t):
        """An implication with an atomic antecedent is a number."""
        P = self.P
        at, d = t[1], t[3]
        a, c = R(at[1]), R(at[3])
        x, y = self.nn0(at[1]), self.nn0(at[3])
        nop, ncl, fneg = {"=n": ("=/=n", "fcnenn0", "fnegeq"),
                          "<n": ("-.<n", "fcnltnn0", "fneglt")}[at[2]]
        nt = f"( {a} {nop} {c} )"
        g = P.raw(fneg, [], f"( ( {a} e. NN0 /\\ {c} e. NN0 ) -> "
                  f"( FNeg ` {R(at)} ) = {nt} )")
        g = P.raw("mp2an", [x, y, g], f"( FNeg ` {R(at)} ) = {nt}")
        n = P.raw(ncl, [], f"( ( {a} e. NN0 /\\ {c} e. NN0 ) -> {nt} e. NN0 )")
        n = P.raw("mp2an", [x, y, n], f"{nt} e. NN0")
        fn = P.raw("eqeltri", [g, n], f"( FNeg ` {R(at)} ) e. NN0")
        s = P.raw("rznimnn0", [], f"( ( {R(at)} e. NN0 /\\ {R(d)} e. NN0 /\\ "
                  f"( FNeg ` {R(at)} ) e. NN0 ) -> {R(t)} e. NN0 )")
        return P.raw("mp3an", [self.nn0(at), self.nn0(d), fn, s],
                     f"{R(t)} e. NN0")


def cnn(c, K, t):
    """The fact ` ( ph -> code e. NN0 ) ` ."""
    return c.known(K.nn0(t), f"{R(t)} e. NN0")


def sem(c, K, X, b):
    """Proves ` ( ph -> ( sat <-> P ) ) ` and returns the step and ` P ` ."""
    BF = f"( {b} e. {MW} /\\ f e. {MW} )"
    S = sat(R(X), b, "f")
    if X[2] in ("=n", "<n"):
        ta, tc = tv(X[1], b), tv(X[3], b)
        if X[2] == "=n":
            ref, rel = "satneqb", f"{ta} = {tc}"
        else:
            ref, rel = "satnltb", f"{ta} ( lt ` W ) {tc}"
        cnn(c, K, X[1])
        cnn(c, K, X[3])
        n1 = c.app(ref, ["W e. SRing", f"{R(X[1])} e. NN0",
                         f"{R(X[3])} e. NN0"],
                   f"( {S} <-> ( {BF} /\\ {rel} ) )")
        n2 = c.add("biantrurd", [BF], f"( {rel} <-> ( {BF} /\\ {rel} ) )")
        return c.add("bitr4d", [n1, n2], f"( {S} <-> {rel} )"), rel
    at, d = X[1], X[3]
    ta, tc = tv(at[1], b), tv(at[3], b)
    if at[2] == "=n":
        ref, rel = "eqthnmimeq", f"{ta} = {tc}"
    else:
        ref, rel = "eqthnmimlt", f"{ta} ( lt ` W ) {tc}"
    a, cc, dd = R(at[1]), R(at[3]), R(d)
    N3 = f"( {a} e. NN0 /\\ {cc} e. NN0 /\\ {dd} e. NN0 )"
    for t in (at[1], at[3], d):
        cnn(c, K, t)
    if not c.has(N3):
        c.add("3jca", [f"{a} e. NN0", f"{cc} e. NN0", f"{dd} e. NN0"], N3)
    pre = f"( ( W e. SRing /\\ {N3} ) /\\ {BF} )"
    c.add("jca", [c.add("jca", ["W e. SRing", N3], f"( W e. SRing /\\ {N3} )"),
                  BF], pre)
    SD = sat(dd, b, "f")
    e = c.app(ref, [pre], f"( {S} <-> ( {rel} -> {SD} ) )")
    sd, pd = sem(c, K, d, b)
    i = c.add("imbi2d", [sd], f"( ( {rel} -> {SD} ) <-> ( {rel} -> {pd} ) )")
    pp = f"( {rel} -> {pd} )"
    return c.add("bitrd", [e, i], f"( {S} <-> {pp} )"), pp


def satall(c, K, X, b, vs, body):
    """Proves ` ( ph -> sat ) ` for ` X ` under the assignment ` b ` ."""
    if not (X[0] == "fv" and X[1] == "A.n"):
        return body(c, K, X, b)
    P = c.P
    v = vs[0]
    inner = X[2]
    BF = f"( {b} e. {MW} /\\ f e. {MW} )"
    c2 = c.sub(f"{v} e. {BW}")
    bn = f"( {v} Consn {b} )"
    c2.app("consncl", [f"{v} e. {BW}", f"{b} e. {MW}"], f"{bn} e. {MW}")
    BF2 = f"( {bn} e. {MW} /\\ f e. {MW} )"
    c2.add("jca", [f"{bn} e. {MW}", f"f e. {MW}"], BF2)
    s = satall(c2, K, inner, bn, vs[1:], body)
    A = f"A. {v} e. {BW} {sat(R(inner), bn, 'f')}"
    r = c.add("ralrimiva", [s], A)
    j = c.add("jca", [BF, r], f"( {BF} /\\ {A} )")
    cnn(c, K, inner)
    bi = c.app("satnalb", ["W e. SRing", f"{R(inner)} e. NN0"],
               f"( {sat(R(X), b, 'f')} <-> ( {BF} /\\ {A} ) )")
    del P
    return c.add("mpbird", [j, bi], sat(R(X), b, "f"))


def body_for(i):
    """The final step of the equality axiom ` i ` ."""

    def body(c, K, X, b):
        P = c.P
        s, p = sem(c, K, X, b)
        t = {k: tv(bv(k), b) for k in range(4)}
        if i == 0:
            q = P.raw("eqid", [], f"{t[0]} = {t[0]}")
            q = c.known(q, p)
        elif i == 1:
            q = P.raw("eqcom", [], f"( {t[1]} = {t[0]} <-> {t[0]} = {t[1]} )")
            q = P.raw("biimpi", [q], p)
            q = c.known(q, p)
        elif i == 2:
            q = P.raw("eqtr", [], f"( ( {t[2]} = {t[1]} /\\ {t[1]} = {t[0]} ) "
                      f"-> {t[2]} = {t[0]} )")
            q = P.raw("ex", [q], p)
            q = c.known(q, p)
        elif i == 5:
            L = f"{t[3]} ( lt ` W ) {t[1]}"
            Rr = f"{t[2]} ( lt ` W ) {t[0]}"
            q = P.raw("breq12", [], f"( ( {t[3]} = {t[2]} /\\ {t[1]} = {t[0]} "
                      f") -> ( {L} <-> {Rr} ) )")
            q = P.raw("biimpd", [q], f"( ( {t[3]} = {t[2]} /\\ {t[1]} = {t[0]}"
                      f" ) -> ( {L} -> {Rr} ) )")
            q = P.raw("ex", [q], p)
            q = c.known(q, p)
        else:
            op, ref, slot = {3: ("+n", "tvalnpln", "+g"),
                             4: (".n", "tvalnmun", ".r")}[i]
            BF = f"( {b} e. {MW} /\\ f e. {MW} )"
            ws = f"( {slot} ` W )"
            sides = []
            for x, y in ((B3, B1), (B2, B0)):
                xy = f"( {R(x)} e. NN0 /\\ {R(y)} e. NN0 )"
                c.add("jca", [f"{R(x)} e. NN0", f"{R(y)} e. NN0"], xy)
                sides.append(c.app(ref, ["W e. SRing", BF, xy],
                                   f"{tv(ov(x, op, y), b)} = ( {tv(x, b)} "
                                   f"{ws} {tv(y, b)} )"))
            l3 = f"( {t[3]} {ws} {t[1]} )"
            l2 = f"( {t[2]} {ws} {t[0]} )"
            e = c.add("eqeq12d", sides, f"( {tv(ov(B3, op, B1), b)} = "
                      f"{tv(ov(B2, op, B0), b)} <-> {l3} = {l2} )")
            e = c.add("imbi2d", [e], f"( ( {t[1]} = {t[0]} -> "
                      f"{tv(ov(B3, op, B1), b)} = {tv(ov(B2, op, B0), b)} ) "
                      f"<-> ( {t[1]} = {t[0]} -> {l3} = {l2} ) )")
            p2 = f"( {t[3]} = {t[2]} -> ( {t[1]} = {t[0]} -> {l3} = {l2} ) )"
            e = c.add("imbi2d", [e], f"( {p} <-> {p2} )")
            q = P.raw("oveq12", [], f"( ( {t[3]} = {t[2]} /\\ {t[1]} = {t[0]} "
                      f") -> {l3} = {l2} )")
            q = P.raw("ex", [q], p2)
            q = c.known(q, p2)
            q = c.add("mpbird", [q, e], p)
        return c.add("mpbird", [q, s], sat(R(X), b, "f"))
    return body


SAYS = [
    "reflexivity of equality",
    "symmetry of equality",
    "transitivity of equality",
    "the compatibility of addition with equality",
    "the compatibility of multiplication with equality",
    "the compatibility of the order with equality",
]


def eqaxthm(i):
    P = Proof()
    K = Codes(P)
    X = E[i]
    c0 = Ctx(P, "W e. SRing", parts=["W e. SRing"])
    sf = P.raw(f"eqthn{NAMES[i]}sf", [], f"{X} e. ( SForm ` 0 )")
    c0.known(sf, f"{X} e. ( SForm ` 0 )")
    SB = sat(X, "b", "f")
    AL = f"A. b e. {MW} A. f e. {MW} {SB}"
    m = c0.app("modnsform", ["W e. SRing", f"{X} e. ( SForm ` 0 )"],
               f"( W |=n {X} <-> {AL} )")
    BF = f"( b e. {MW} /\\ f e. {MW} )"
    c1 = c0.sub(BF)
    c1.add("simpld", [BF], f"b e. {MW}")
    c1.add("simprd", [BF], f"f e. {MW}")
    s = satall(c1, K, AX[i], "b", ["x", "y", "z", "u"], body_for(i))
    s = P.raw("ex", [s], f"( W e. SRing -> ( {BF} -> {SB} ) )")
    r = c0.add("ralrimivv", [s], AL)
    c0.add("mpbird", [r, m], f"W |=n {X}")
    return thm(
        f"eqthnm{NAMES[i]}",
        f"The equality axiom ~ eqthn{NAMES[i]} , {SAYS[i]}, is true in "
        "every semiring, where equality is interpreted by equality.",
        f"( W e. SRing -> W |=n {X} )", P.steps,
        dv=["$d b f u x y z W $."])


def eqallthm():
    P = Proof()
    hs = []
    for i in range(6):
        t = P.raw(f"eqthnm{NAMES[i]}", [], f"( W e. SRing -> W |=n {E[i]} )")
        br = P.raw("breq2", [], f"( p = {E[i]} -> ( W |=n p <-> "
                   f"W |=n {E[i]} ) )")
        hs.append(P.raw("syl5ibrcom", [t, br], f"( W e. SRing -> "
                        f"( p = {E[i]} -> W |=n p ) )"))
    d1 = " \\/ ".join(f"p = {E[i]}" for i in range(3))
    d2 = " \\/ ".join(f"p = {E[i]}" for i in range(3, 6))
    j1 = P.raw("3jaod", hs[:3], f"( W e. SRing -> ( ( {d1} ) -> W |=n p ) )")
    j2 = P.raw("3jaod", hs[3:], f"( W e. SRing -> ( ( {d2} ) -> W |=n p ) )")
    D = f"( ( {d1} ) \\/ ( {d2} ) )"
    j = P.raw("jaod", [j1, j2], f"( W e. SRing -> ( {D} -> W |=n p ) )")
    el = P.raw("eqthnel", [], f"( p e. EQn -> {D} )")
    s = P.raw("syl5", [el, j], "( W e. SRing -> ( p e. EQn -> W |=n p ) )")
    P.raw("ralrimiv", [s], "( W e. SRing -> A. p e. EQn W |=n p )")
    return thm(
        "eqthnmall",
        "Every semiring is a model of the equality axioms ~ df-eqthn .",
        "( W e. SRing -> A. p e. EQn W |=n p )", P.steps, dv=["$d p W $."])


# The formula ` BOrn ` in the standard model.


def bornstdthm():
    P = Proof()
    AB = "( A Consn B )"
    PH = f"( A e. NN0 /\\ ( B e. {NM} /\\ F e. {NM} ) )"

    def satb(v):
        return sat(f"( BOrn ` {v} )", AB, "F", W0)

    def Q(v):
        return f"( {satb(v)} <-> A < {v} )"

    def M(v):
        return f"( {PH} -> {Q(v)} )"
    hs = []
    for v in ["0", "y", "( y + 1 )", "N"]:
        f = P.raw("fveq2", [], f"( x = {v} -> ( BOrn ` x ) = ( BOrn ` {v} ) )")
        f = P.raw("fveq2d", [f], f"( x = {v} -> ( ( Satn ` {W0} ) ` "
                  f"( BOrn ` x ) ) = ( ( Satn ` {W0} ) ` ( BOrn ` {v} ) ) )")
        f = P.raw("breqd", [f], f"( x = {v} -> ( {satb('x')} <-> {satb(v)} ) )")
        g = P.raw("breq2", [], f"( x = {v} -> ( A < x <-> A < {v} ) )")
        f = P.raw("bibi12d", [f, g], f"( x = {v} -> ( {Q('x')} <-> {Q(v)} ) )")
        hs.append(P.raw("imbi2d", [f], f"( x = {v} -> ( {M('x')} <-> "
                        f"{M(v)} ) )"))
    # Base case.
    w = P.raw("ovex", [], f"{W0} e. _V")
    nb = P.raw("satnbotb", [], f"( {W0} e. _V -> -. {sat('F.n', AB, 'F', W0)} )")
    nb = P.raw("ax-mp", [w, nb], f"-. {sat('F.n', AB, 'F', W0)}")
    b0 = P.raw("born0", [], "( BOrn ` 0 ) = F.n")
    b0 = P.raw("fveq2i", [b0], f"( ( Satn ` {W0} ) ` ( BOrn ` 0 ) ) = "
               f"( ( Satn ` {W0} ) ` F.n )")
    b0 = P.raw("breqi", [b0], f"( {satb(0)} <-> {sat('F.n', AB, 'F', W0)} )")
    nb = P.raw("mtbir", [nb, b0], f"-. {satb(0)}")
    c = Ctx(P, PH, parts=["A e. NN0", f"( B e. {NM} /\\ F e. {NM} )"])
    c.app("nn0nlt0", ["A e. NN0"], "-. A < 0")
    c.known(nb, f"-. {satb(0)}")
    base = c.add("2falsed", [f"-. {satb(0)}", "-. A < 0"], Q(0))
    # Induction step.
    c0 = Ctx(P, f"( y e. NN0 /\\ {M('y')} )", parts=["y e. NN0", M("y")])
    c = c0.sub(PH)
    c.add("mpd", [PH, M("y")], Q("y"))
    BFN = f"( B e. {NM} /\\ F e. {NM} )"
    c.add("simpld", [PH], "A e. NN0")
    c.add("simprd", [PH], BFN)
    c.add("simpld", [BFN], f"B e. {NM}")
    c.add("simprd", [BFN], f"F e. {NM}")
    mp = P.raw("stdnmap", [], f"{NM} = {M0}")
    c.app("consncl", ["A e. NN0", f"B e. {NM}"], f"{AB} e. {NM}")
    c.add("eleqtrdi", [f"{AB} e. {NM}", mp], f"{AB} e. {M0}")
    c.add("eleqtrdi", [f"F e. {NM}", mp], f"F e. {M0}")
    BF0 = f"( {AB} e. {M0} /\\ F e. {M0} )"
    BFA = f"( {AB} e. {NM} /\\ F e. {NM} )"
    c.add("jca", [f"{AB} e. {M0}", f"F e. {M0}"], BF0)
    c.add("jca", [f"{AB} e. {NM}", f"F e. {NM}"], BFA)
    c.known(w, f"{W0} e. _V")
    EQy = "( ( BVar ` 0 ) =n ( Numn ` y ) )"
    By = "( BOrn ` y )"
    Z = f"( {By} \\/n {EQy} )"
    r = c.app("bornp1", ["y e. NN0"], f"( BOrn ` ( y + 1 ) ) = {Z}")
    r = c.add("fveq2d", [r], f"( ( Satn ` {W0} ) ` ( BOrn ` ( y + 1 ) ) ) = "
              f"( ( Satn ` {W0} ) ` {Z} )")
    e1 = c.add("breqd", [r], f"( {satb('( y + 1 )')} <-> "
               f"{sat(Z, AB, 'F', W0)} )")
    c.app("bornsform", ["y e. NN0"], f"{By} e. ( SForm ` 1 )")
    ss = P.raw("sformss", [], "( SForm ` 1 ) C_ NN0")
    c.add("sselid", [ss, f"{By} e. ( SForm ` 1 )"], f"{By} e. NN0")
    K = Codes(P)
    cnn(c, K, B0)
    c.app("numnnn0", ["y e. NN0"], "( Numn ` y ) e. NN0")
    c.app("fceqnn0", ["( BVar ` 0 ) e. NN0", "( Numn ` y ) e. NN0"],
          f"{EQy} e. NN0")
    SE = sat(EQy, AB, "F", W0)
    e2 = c.app("satnorb", [f"{W0} e. _V", f"{By} e. NN0", f"{EQy} e. NN0"],
               f"( {sat(Z, AB, 'F', W0)} <-> ( {satb('y')} \\/ {SE} ) )")
    t0 = tv(B0, AB, "F", W0)
    tn = tv(fv("Numn", "y"), AB, "F", W0)
    rel = f"{t0} = {tn}"
    n1 = c.app("satneqb", [f"{W0} e. _V", "( BVar ` 0 ) e. NN0",
                           "( Numn ` y ) e. NN0"],
               f"( {SE} <-> ( {BF0} /\\ {rel} ) )")
    n2 = c.add("biantrurd", [BF0], f"( {rel} <-> ( {BF0} /\\ {rel} ) )")
    n3 = c.add("bitr4d", [n1, n2], f"( {SE} <-> {rel} )")
    c.known(P.raw("0nn0", [], "0 e. NN0"), "0 e. NN0")
    v1 = c.app("tvalnbvar", [f"{W0} e. _V", BF0, "0 e. NN0"],
               f"{t0} = ( {AB} ` 0 )")
    v2 = c.app("consn0", ["A e. NN0", f"B e. {NM}"], f"( {AB} ` 0 ) = A")
    v = c.add("eqtrd", [v1, v2], f"{t0} = A")
    u = c.app("stdnnumstd", [BFA, "y e. NN0"], f"{tn} = y")
    n4 = c.add("eqeq12d", [v, u], f"( {rel} <-> A = y )")
    n5 = c.add("bitrd", [n3, n4], f"( {SE} <-> A = y )")
    e3 = c.add("orbi12d", [Q("y"), n5], f"( ( {satb('y')} \\/ {SE} ) <-> "
               "( A < y \\/ A = y ) )")
    e = c.add("3bitrd", [e1, e2, e3], f"( {satb('( y + 1 )')} <-> "
              "( A < y \\/ A = y ) )")
    c.app("nn0re", ["A e. NN0"], "A e. RR")
    c.app("nn0re", ["y e. NN0"], "y e. RR")
    a1 = c.app("leloe", ["A e. RR", "y e. RR"],
               "( A <_ y <-> ( A < y \\/ A = y ) )")
    a2 = c.app("nn0leltp1", ["A e. NN0", "y e. NN0"],
               "( A <_ y <-> A < ( y + 1 ) )")
    a = c.add("bitr3d", [a1, a2], "( ( A < y \\/ A = y ) <-> A < ( y + 1 ) )")
    f = c.add("bitrd", [e, a], Q("( y + 1 )"))
    f = P.raw("ex", [f], f"( {c0.s} -> {M('( y + 1 )')} )")
    st = P.raw("ex", [f], f"( y e. NN0 -> ( {M('y')} -> {M('( y + 1 )')} ) )")
    s = P.raw("nn0ind", hs + [base, st], f"( N e. NN0 -> {M('N')} )")
    s = P.raw("impcom", [s], f"( ( {PH} /\\ N e. NN0 ) -> {Q('N')} )")
    concl = f"( ( A e. NN0 /\\ {BFN} /\\ N e. NN0 ) -> {Q('N')} )"
    P.raw("3impa", [s], concl)
    return thm(
        "rznmborstd",
        "In the standard model of arithmetic, the formula ~ df-born at ` N ` "
        "holds of a value ` A ` of the bound variable of index zero exactly "
        "when ` A ` is less than ` N ` .",
        concl, P.steps,
        dv=[f"$d x y {v} $." for v in "A B F N".split()])


# The standard model satisfies ` R0n ` .


def bornaxthm():
    P = Proof()
    L = "( ( BVar ` 0 ) <n ( Numn ` N ) )"
    Bn = "( BOrn ` N )"
    I1, I2 = f"( {L} ->n {Bn} )", f"( {Bn} ->n {L} )"
    Y = f"( {I1} /\\n {I2} )"
    X = f"( A.n ` {Y} )"
    S1, T1 = "( SForm ` 1 )", "( STerm ` 1 )"
    BFn = f"( b e. {NM} /\\ f e. {NM} )"
    PH = "N e. NN0"
    c = Ctx(P, f"( {PH} /\\ {BFn} )", parts=[PH, BFn])
    c.add("simpld", [BFn], f"b e. {NM}")
    c.add("simprd", [BFn], f"f e. {NM}")
    mp = P.raw("stdnmap", [], f"{NM} = {M0}")
    c.add("eleqtrdi", [f"b e. {NM}", mp], f"b e. {M0}")
    c.add("eleqtrdi", [f"f e. {NM}", mp], f"f e. {M0}")
    BF0 = f"( b e. {M0} /\\ f e. {M0} )"
    c.add("jca", [f"b e. {M0}", f"f e. {M0}"], BF0)
    w = P.raw("ovex", [], f"{W0} e. _V")
    c.known(w, f"{W0} e. _V")
    # Codes and semiformulas, depending only on ` N ` .
    K = Codes(P)
    cnn(c, K, B0)
    c.app("numnnn0", [PH], "( Numn ` N ) e. NN0")
    n1 = P.raw("1nn0", [], "1 e. NN0")
    c.known(n1, "1 e. NN0")
    n0 = P.raw("0nn0", [], "0 e. NN0")
    sb = P.raw("stermbvar", [], f"( ( 1 e. NN0 /\\ 0 e. NN0 ) -> "
               f"( ( BVar ` 0 ) e. {T1} <-> 0 < 1 ) )")
    sb = P.raw("mp2an", [n1, n0, sb], f"( ( BVar ` 0 ) e. {T1} <-> 0 < 1 )")
    sb = P.raw("mpbir", [P.raw("0lt1", [], "0 < 1"), sb],
               f"( BVar ` 0 ) e. {T1}")
    c.known(sb, f"( BVar ` 0 ) e. {T1}")
    c.app("numnsterm", [PH, "1 e. NN0"], f"( Numn ` N ) e. {T1}")
    lb = c.app("sformlt", ["1 e. NN0", "( BVar ` 0 ) e. NN0",
                           "( Numn ` N ) e. NN0"],
               f"( {L} e. {S1} <-> ( ( BVar ` 0 ) e. {T1} /\\ "
               f"( Numn ` N ) e. {T1} ) )")
    lj = c.add("jca", [f"( BVar ` 0 ) e. {T1}", f"( Numn ` N ) e. {T1}"],
               f"( ( BVar ` 0 ) e. {T1} /\\ ( Numn ` N ) e. {T1} )")
    c.add("mpbird", [lj, lb], f"{L} e. {S1}")
    c.app("bornsform", [PH], f"{Bn} e. {S1}")
    c.app("lkndimcln", [f"{L} e. {S1}", f"{Bn} e. {S1}"], f"{I1} e. {S1}")
    c.app("lkndimcln", [f"{Bn} e. {S1}", f"{L} e. {S1}"], f"{I2} e. {S1}")
    ss = P.raw("sformss", [], f"{S1} C_ NN0")
    c.add("sselid", [ss, f"{I1} e. {S1}"], f"{I1} e. NN0")
    c.add("sselid", [ss, f"{I2} e. {S1}"], f"{I2} e. NN0")
    c.app("fcannn0", [f"{I1} e. NN0", f"{I2} e. NN0"], f"{Y} e. NN0")
    c.add("jca", [f"{L} e. {S1}", f"{Bn} e. {S1}"],
          f"( {L} e. {S1} /\\ {Bn} e. {S1} )")
    c.add("jca", [f"{Bn} e. {S1}", f"{L} e. {S1}"],
          f"( {Bn} e. {S1} /\\ {L} e. {S1} )")
    # One value of the quantified variable.
    c2 = c.sub(f"x e. {B0W}")
    bas = P.raw("stdnbas", [], f"NN0 = {B0W}")
    c2.add("eleqtrrdi", [f"x e. {B0W}", bas], "x e. NN0")
    xb = "( x Consn b )"
    c2.app("consncl", ["x e. NN0", f"b e. {NM}"], f"{xb} e. {NM}")
    c2.add("eleqtrdi", [f"{xb} e. {NM}", mp], f"{xb} e. {M0}")
    BFx = f"( {xb} e. {M0} /\\ f e. {M0} )"
    BFxn = f"( {xb} e. {NM} /\\ f e. {NM} )"
    c2.add("jca", [f"{xb} e. {M0}", f"f e. {M0}"], BFx)
    c2.add("jca", [f"{xb} e. {NM}", f"f e. {NM}"], BFxn)

    def s0(x):
        return sat(x, xb, "f", W0)
    sbn = c2.app("rznmborstd", ["x e. NN0", BFn, PH],
                 f"( {s0(Bn)} <-> x < N )")
    t0 = tv(B0, xb, "f", W0)
    tn = tv(fv("Numn", "N"), xb, "f", W0)
    rel = f"{t0} ( lt ` {W0} ) {tn}"
    l1 = c2.app("satnltb", [f"{W0} e. _V", "( BVar ` 0 ) e. NN0",
                            "( Numn ` N ) e. NN0"],
                f"( {s0(L)} <-> ( {BFx} /\\ {rel} ) )")
    l2 = c2.add("biantrurd", [BFx], f"( {rel} <-> ( {BFx} /\\ {rel} ) )")
    l3 = c2.add("bitr4d", [l1, l2], f"( {s0(L)} <-> {rel} )")
    c2.known(n0, "0 e. NN0")
    v1 = c2.app("tvalnbvar", [f"{W0} e. _V", BFx, "0 e. NN0"],
                f"{t0} = ( {xb} ` 0 )")
    v2 = c2.app("consn0", ["x e. NN0", f"b e. {NM}"], f"( {xb} ` 0 ) = x")
    v = c2.add("eqtrd", [v1, v2], f"{t0} = x")
    u = c2.app("stdnnumstd", [BFxn, PH], f"{tn} = N")
    l4 = c2.add("breq12d", [v, u], f"( {rel} <-> x ( lt ` {W0} ) N )")
    l5 = c2.app("stdnlt", ["x e. NN0", PH], f"( x ( lt ` {W0} ) N <-> x < N )")
    l = c2.add("3bitrd", [l3, l4, l5], f"( {s0(L)} <-> x < N )")
    lb = c2.add("bitr4d", [l, sbn], f"( {s0(L)} <-> {s0(Bn)} )")
    pre1 = f"( ( {W0} e. _V /\\ ( {L} e. {S1} /\\ {Bn} e. {S1} ) ) /\\ {BFx} )"
    pre2 = f"( ( {W0} e. _V /\\ ( {Bn} e. {S1} /\\ {L} e. {S1} ) ) /\\ {BFx} )"
    for pre, a, b in ((pre1, L, Bn), (pre2, Bn, L)):
        mid = f"( {W0} e. _V /\\ ( {a} e. {S1} /\\ {b} e. {S1} ) )"
        c2.add("jca", [c2.add("jca", [f"{W0} e. _V",
                                      f"( {a} e. {S1} /\\ {b} e. {S1} )"],
                              mid), BFx], pre)
    i1 = c2.app("eqthnmim", [pre1], f"( {s0(I1)} <-> ( {s0(L)} -> "
                f"{s0(Bn)} ) )")
    i2 = c2.app("eqthnmim", [pre2], f"( {s0(I2)} <-> ( {s0(Bn)} -> "
                f"{s0(L)} ) )")
    h1 = c2.add("biimpd", [lb], f"( {s0(L)} -> {s0(Bn)} )")
    h2 = c2.add("biimprd", [lb], f"( {s0(Bn)} -> {s0(L)} )")
    g1 = c2.add("mpbird", [h1, i1], s0(I1))
    g2 = c2.add("mpbird", [h2, i2], s0(I2))
    an = c2.app("satnanb", [f"{W0} e. _V", f"{I1} e. NN0", f"{I2} e. NN0"],
                f"( {s0(Y)} <-> ( {s0(I1)} /\\ {s0(I2)} ) )")
    g = c2.add("jca", [g1, g2], f"( {s0(I1)} /\\ {s0(I2)} )")
    g = c2.add("mpbird", [g, an], s0(Y))
    A = f"A. x e. {B0W} {s0(Y)}"
    r = c.add("ralrimiva", [g], A)
    j = c.add("jca", [BF0, r], f"( {BF0} /\\ {A} )")
    SX = sat(X, "b", "f", W0)
    bi = c.app("satnalb", [f"{W0} e. _V", f"{Y} e. NN0"],
               f"( {SX} <-> ( {BF0} /\\ {A} ) )")
    sx = c.add("mpbird", [j, bi], SX)
    h2s = c.add("2thd", [sx, PH], f"( {SX} <-> {PH} )")
    h1s = P.raw("rznborsf", [], f"( {PH} -> {X} e. ( SForm ` 0 ) )")
    m = P.raw("stdnmodn", [h1s, h2s], f"( {PH} -> ( {W0} |=n {X} <-> "
              f"{PH} ) )")
    i = P.raw("id", [], f"( {PH} -> {PH} )")
    P.raw("mpbird", [i, m], f"( {PH} -> {W0} |=n {X} )")
    return thm(
        "rznmbor",
        "The axiom ~ rznbor of Cobham's theory, saying that the elements "
        "below the numeral of ` N ` are the smaller numerals, is true in the "
        "standard model of arithmetic.",
        f"( {PH} -> {W0} |=n {X} )", P.steps,
        dv=["$d b f x N $."])


def rzbor(n):
    L = f"( ( BVar ` 0 ) <n ( Numn ` {n} ) )"
    Bn = f"( BOrn ` {n} )"
    return f"( A.n ` ( ( {L} ->n {Bn} ) /\\n ( {Bn} ->n {L} ) ) )"


def rzstdthm():
    P = Proof()
    srg = P.raw("nn0srg", [], f"{W0} e. SRing")
    a = P.raw("eqthnmall", [], f"( {W0} e. SRing -> A. p e. EQn "
              f"{W0} |=n p )")
    a = P.raw("ax-mp", [srg, a], f"A. p e. EQn {W0} |=n p")
    ceq = P.raw("rspec", [a], f"( p e. EQn -> {W0} |=n p )")
    cases = []
    for ref, op, ar in (("stdnmpln", "+n", "+"), ("stdnmmun", ".n", "x.")):
        D = (f"( ( ( Numn ` m ) {op} ( Numn ` n ) ) =n "
             f"( Numn ` ( m {ar} n ) ) )")
        t = P.raw(ref, [], f"( ( m e. NN0 /\\ n e. NN0 ) -> {W0} |=n {D} )")
        br = P.raw("breq2", [], f"( p = {D} -> ( {W0} |=n p <-> "
                   f"{W0} |=n {D} ) )")
        br = P.raw("biimprcd", [br], f"( {W0} |=n {D} -> ( p = {D} -> "
                   f"{W0} |=n p ) )")
        t = P.raw("syl", [t, br], f"( ( m e. NN0 /\\ n e. NN0 ) -> "
                  f"( p = {D} -> {W0} |=n p ) )")
        cases.append((P.raw("rexlimivv", [t], f"( E. m e. NN0 E. n e. NN0 "
                            f"p = {D} -> {W0} |=n p )"),
                      f"E. m e. NN0 E. n e. NN0 p = {D}"))
    D = rzbor("n")
    t = P.raw("rznmbor", [], f"( n e. NN0 -> {W0} |=n {D} )")
    br = P.raw("breq2", [], f"( p = {D} -> ( {W0} |=n p <-> {W0} |=n {D} ) )")
    br = P.raw("biimprcd", [br], f"( {W0} |=n {D} -> ( p = {D} -> "
               f"{W0} |=n p ) )")
    t = P.raw("syl", [t, br], f"( n e. NN0 -> ( p = {D} -> {W0} |=n p ) )")
    cb = P.raw("rexlimiv", [t], f"( E. n e. NN0 p = {D} -> {W0} |=n p )")
    d1 = f"( p e. EQn \\/ {cases[0][1]} )"
    d2 = f"( {cases[1][1]} \\/ E. n e. NN0 p = {D} )"
    j1 = P.raw("jaoi", [ceq, cases[0][0]], f"( {d1} -> {W0} |=n p )")
    j2 = P.raw("jaoi", [cases[1][0], cb], f"( {d2} -> {W0} |=n p )")
    j = P.raw("jaoi", [j1, j2], f"( ( {d1} \\/ {d2} ) -> {W0} |=n p )")
    el = P.raw("rznel", [], f"( p e. R0n -> ( {d1} \\/ {d2} ) )")
    s = P.raw("syl", [el, j], f"( p e. R0n -> {W0} |=n p )")
    P.raw("rgen", [s], f"A. p e. R0n {W0} |=n p")
    return thm(
        "rznmstd",
        "The standard model of arithmetic is a model of Cobham's theory "
        "~ df-rzn .",
        f"A. p e. R0n {W0} |=n p", P.steps, dv=["$d m n p $."])


# Consistency and soundness.


def sndthm():
    P = Proof()
    srg = P.raw("nn0srg", [], f"{W0} e. SRing")
    ss = P.raw("rznss", [], "R0n C_ ( SForm ` 0 )")
    m = P.raw("rznmstd", [], f"A. p e. R0n {W0} |=n p")
    s = P.raw("prvnsnd", [], f"( ( {W0} e. SRing /\\ R0n C_ ( SForm ` 0 ) /\\ "
              f"A. p e. R0n {W0} |=n p ) -> ( R0n |-n A -> {W0} |=n A ) )")
    P.raw("mp3an", [srg, ss, m, s], f"( R0n |-n A -> {W0} |=n A )")
    return thm(
        "rznmsnd",
        "Soundness of Cobham's theory ~ df-rzn for the standard model:  "
        "every formula provable from it is true in the standard model of "
        "arithmetic.",
        f"( R0n |-n A -> {W0} |=n A )", P.steps, dv=["$d p A $."])


def conthm(label, T, ssref, text):
    P = Proof()
    srg = P.raw("nn0srg", [], f"{W0} e. SRing")
    ss = P.raw(ssref, [], f"{T} C_ ( SForm ` 0 )")
    if T == "R0n":
        m = P.raw("rznmstd", [], f"A. p e. R0n {W0} |=n p")
    else:
        m = P.raw("eqthnmall", [], f"( {W0} e. SRing -> A. p e. EQn "
                  f"{W0} |=n p )")
        m = P.raw("ax-mp", [srg, m], f"A. p e. EQn {W0} |=n p")
    s = P.raw("prvnsndcon", [], f"( ( {W0} e. SRing /\\ {T} C_ ( SForm ` 0 ) "
              f"/\\ A. p e. {T} {W0} |=n p ) -> -. {T} |-n F.n )")
    P.raw("mp3an", [srg, ss, m, s], f"-. {T} |-n F.n")
    return thm(label, text, f"-. {T} |-n F.n", P.steps)


ALL = (
    [imthm(), imatomthm("eqthnmimeq", "eq"), imatomthm("eqthnmimlt", "lt")]
    + [eqaxthm(i) for i in range(6)]
    + [eqallthm(), bornstdthm(), bornaxthm(), rzstdthm(), sndthm(),
       conthm("rznmcon", "R0n", "rznss",
              "Cobham's theory ~ df-rzn is consistent:  it does not prove "
              "the false formula, because the standard model of arithmetic "
              "is a model of it."),
       conthm("eqthnmcon", "EQn", "eqthnss",
              "The equality axioms ~ df-eqthn are consistent:  they do not "
              "prove the false formula, because the standard model of "
              "arithmetic is a model of them.")]
)
