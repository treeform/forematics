"""Theories of arithmetic:  the six equality axioms ` EQn ` , the
formulas ` BOrn ` listing the numerals below a number, and Cobham's
theory ` R0n ` :  membership of each axiom, elimination of members, and
that all of them are semiformulas with no free bound variable."""
AUTHOR = "opus"
MOD = None


def m(expr):
    """Returns a math string for a comment, with backquotes doubled."""
    return "` " + expr.replace("`", "``") + " `"


def thm(label, text, concl, steps, dv=()):
    """Packs one theorem with no Lean counterpart."""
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
        """Adds one closed step and returns its name."""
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
        return self.add("a1i", [step], rhs)

    def app(self, ref, parts, rhs):
        """Applies the closed ` ( ( parts ) -> rhs ) ` to known facts."""
        if len(parts) == 1:
            c = self.P.raw(ref, [], f"|- ( {parts[0]} -> {rhs} )")
            return self.add("syl", [parts[0], c], rhs)
        an = " /\\ ".join(parts)
        c = self.P.raw(ref, [], f"|- ( ( {an} ) -> {rhs} )")
        return self.use(c, parts, rhs)

    def use(self, c, parts, rhs):
        """Applies the closed step ` c ` to known facts ` parts ` ."""
        r = {1: "syl", 2: "syl2anc", 3: "syl3anc"}[len(parts)]
        return self.add(r, list(parts) + [c], rhs)


def R(t):
    """Renders an expression tree as set.mm tokens."""
    if isinstance(t, str):
        return t
    if t[0] == "fv":
        return f"( {t[1]} ` {R(t[2])} )"
    return f"( {R(t[1])} {t[2]} {R(t[3])} )"


def has(t, v):
    """Tells whether the tree contains the variable ` v ` ."""
    if isinstance(t, str):
        return t == v
    if t[0] == "fv":
        return has(t[2], v)
    return has(t[1], v) or has(t[3], v)


def sub(t, v, a):
    """Substitutes ` a ` for the variable ` v ` in a tree."""
    if isinstance(t, str):
        return a if t == v else t
    if t[0] == "fv":
        return ("fv", t[1], sub(t[2], v, a))
    return ("ov", sub(t[1], v, a), t[2], sub(t[3], v, a))


def cong(P, t, v, a):
    """Step proving ` ( v = a -> t(v) = t(a) ) ` ."""
    hyp = f"{v} = {a}"
    if isinstance(t, str):
        return P.raw("id", [], f"( {hyp} -> {hyp} )")
    stmt = f"( {hyp} -> {R(t)} = {R(sub(t, v, a))} )"
    if t[0] == "fv":
        return P.raw("fveq2d", [cong(P, t[2], v, a)], stmt)
    l, r = has(t[1], v), has(t[3], v)
    if l and r:
        return P.raw("oveq12d", [cong(P, t[1], v, a), cong(P, t[3], v, a)],
                     stmt)
    if l:
        return P.raw("oveq1d", [cong(P, t[1], v, a)], stmt)
    return P.raw("oveq2d", [cong(P, t[3], v, a)], stmt)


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
T1 = f"{{ {E[0]} , {E[1]} , {E[2]} }}"
T2 = f"{{ {E[3]} , {E[4]} , {E[5]} }}"
EQDF = f"EQn = ( {T1} u. {T2} )"
NAMES = ["refl", "sym", "tr", "add", "mul", "lt"]
SAYS = [
    "reflexivity of equality",
    "symmetry of equality",
    "transitivity of equality",
    "the compatibility of addition with equality",
    "the compatibility of multiplication with equality",
    "the compatibility of the order with equality",
]

FF = ("( x e. _V , y e. _V |-> ( x \\/n ( ( BVar ` 0 ) =n "
      "( Numn ` y ) ) ) )")
GG = "( j e. NN0 |-> if ( j = 0 , F.n , ( j - 1 ) ) )"
SEQ = f"seq 0 ( {FF} , {GG} )"
BDF = f"BOrn = {SEQ}"


def born(n):
    return fv("BOrn", n)


def ksum(a, b):
    return eq(ov(fv("Numn", a), "+n", fv("Numn", b)),
              fv("Numn", ov(a, "+", b)))


def kmul(a, b):
    return eq(ov(fv("Numn", a), ".n", fv("Numn", b)),
              fv("Numn", ov(a, "x.", b)))


def kord(n):
    a = lt(B0, fv("Numn", n))
    return al(ov(imp(a, born(n)), "/\\n", imp(born(n), a)))


PP = f"( m e. NN0 , n e. NN0 |-> {R(ksum('m', 'n'))} )"
MM = f"( m e. NN0 , n e. NN0 |-> {R(kmul('m', 'n'))} )"
BB = f"( n e. NN0 |-> {R(kord('n'))} )"
L1 = f"( EQn u. ran {PP} )"
L2 = f"( ran {MM} u. ran {BB} )"
RDF = f"R0n = ( {L1} u. {L2} )"


def S(n):
    return f"( SForm ` {n} )"


def ST(n):
    return f"( STerm ` {n} )"


class SF:
    """Closed proofs that closed codes are semiterms and semiformulas."""

    def __init__(self, P):
        self.P = P
        self.memo = {}

    def nn0(self, k):
        key = ("nn0", k)
        if key not in self.memo:
            self.memo[key] = self.P.raw(f"{k}nn0", [], f"{k} e. NN0")
        return self.memo[key]

    def lt(self, a, b):
        lab = "0lt1" if (a, b) == (0, 1) else (
            f"{b}pos" if a == 0 else f"{a}lt{b}")
        return self.P.raw(lab, [], f"{a} < {b}")

    def isnn0(self, t, step, n):
        """Step ` t e. NN0 ` from ` step ` proving membership at level n."""
        P = self.P
        if t[0] == "fv" and t[1] == "BVar" or t[2] in ("+n", ".n"):
            i = P.raw("stermelnn0", [], f"( {R(t)} e. {ST(n)} -> "
                      f"{R(t)} e. NN0 )")
            return P.raw("ax-mp", [step, i], f"{R(t)} e. NN0")
        ss = P.raw("sformss", [], f"{S(n)} C_ NN0")
        return P.raw("sselii", [ss, step], f"{R(t)} e. NN0")

    def term(self, t, n):
        key = ("t", R(t), n)
        if key in self.memo:
            return self.memo[key]
        P = self.P
        st = f"{R(t)} e. {ST(n)}"
        if t[0] == "fv":
            k = int(t[2])
            bi = P.raw("stermbvar", [], f"( ( {n} e. NN0 /\\ {k} e. NN0 ) "
                       f"-> ( {st} <-> {k} < {n} ) )")
            b = P.raw("mp2an", [self.nn0(n), self.nn0(k), bi],
                      f"( {st} <-> {k} < {n} )")
            r = P.raw("mpbir", [self.lt(k, n), b], st)
        else:
            ref = {"+n": "stermplncl", ".n": "stermmuncl"}[t[2]]
            a, b = self.term(t[1], n), self.term(t[3], n)
            i = P.raw(ref, [], f"( ( {R(t[1])} e. {ST(n)} /\\ "
                      f"{R(t[3])} e. {ST(n)} ) -> {st} )")
            r = P.raw("mp2an", [a, b, i], st)
        self.memo[key] = r
        return r

    def form(self, f, n):
        key = ("f", R(f), n)
        if key in self.memo:
            return self.memo[key]
        P = self.P
        st = f"{R(f)} e. {S(n)}"
        if f[0] == "fv":
            g = f[2]
            fi = self.form(g, n + 1)
            e = P.raw(f"{n}p1e{n + 1}", [], f"( {n} + 1 ) = {n + 1}")
            fe = P.raw("fveq2i", [e], f"{S(f'( {n} + 1 )')} = {S(n + 1)}")
            fj = P.raw("eleqtrri", [fi, fe],
                       f"{R(g)} e. {S(f'( {n} + 1 )')}")
            gn = self.isnn0(g, fi, n + 1)
            bi = P.raw("sformaln", [], f"( ( {n} e. NN0 /\\ {R(g)} e. NN0 ) "
                       f"-> ( {st} <-> {R(g)} e. {S(f'( {n} + 1 )')} ) )")
            b = P.raw("mp2an", [self.nn0(n), gn, bi],
                      f"( {st} <-> {R(g)} e. {S(f'( {n} + 1 )')} )")
            r = P.raw("mpbir", [fj, b], st)
        elif f[2] == "->n":
            a, b = self.form(f[1], n), self.form(f[3], n)
            i = P.raw("lkndimcln", [], f"( ( {R(f[1])} e. {S(n)} /\\ "
                      f"{R(f[3])} e. {S(n)} ) -> {st} )")
            r = P.raw("mp2an", [a, b, i], st)
        else:
            ref = {"=n": "sformeq", "<n": "sformlt"}[f[2]]
            a, b = self.term(f[1], n), self.term(f[3], n)
            an, bn = self.isnn0(f[1], a, n), self.isnn0(f[3], b, n)
            rhs = f"( {R(f[1])} e. {ST(n)} /\\ {R(f[3])} e. {ST(n)} )"
            bi = P.raw(ref, [], f"( ( {n} e. NN0 /\\ {R(f[1])} e. NN0 /\\ "
                       f"{R(f[3])} e. NN0 ) -> ( {st} <-> {rhs} ) )")
            e = P.raw("mp3an", [self.nn0(n), an, bn, bi],
                      f"( {st} <-> {rhs} )")
            c = P.raw("pm3.2i", [a, b], rhs)
            r = P.raw("mpbir", [c, e], st)
        self.memo[key] = r
        return r


# Membership of each equality axiom in ` EQn ` .


def eqthnmem(i):
    P = Proof()
    x = P.raw("fvex", [], f"{E[i]} e. _V")
    t = P.raw(f"tpid{i % 3 + 1}", [x], f"{E[i]} e. {T1 if i < 3 else T2}")
    if i < 3:
        u = P.raw("elun1", [], f"( {E[i]} e. {T1} -> {E[i]} e. "
                  f"( {T1} u. {T2} ) )")
    else:
        u = P.raw("elun2", [], f"( {E[i]} e. {T2} -> {E[i]} e. "
                  f"( {T1} u. {T2} ) )")
    mm = P.raw("ax-mp", [t, u], f"{E[i]} e. ( {T1} u. {T2} )")
    d = P.raw("df-eqthn", [], EQDF)
    P.raw("eleqtrri", [mm, d], f"{E[i]} e. EQn")
    k = ["first", "second", "third", "fourth", "fifth", "sixth"][i]
    lean = {0: "  It corresponds to the constructor equal of IsR0Axiom "
            "in the Foundation library for Lean, which adds the equality "
            "axioms."}.get(i, "")
    return thm(
        f"eqthn{NAMES[i]}",
        f"The {k} equality axiom, {SAYS[i]}, is a member of the set "
        f"~ df-eqthn of equality axioms.{lean}",
        f"|- {E[i]} e. EQn", P.steps)


def eqthnel():
    P = Proof()
    A = "A"
    d = P.raw("df-eqthn", [], EQDF)
    b1 = P.raw("eleq2i", [d], f"( A e. EQn <-> A e. ( {T1} u. {T2} ) )")
    b2 = P.raw("elun", [], f"( A e. ( {T1} u. {T2} ) <-> "
               f"( A e. {T1} \\/ A e. {T2} ) )")
    b3 = P.raw("bitri", [b1, b2], f"( A e. EQn <-> "
               f"( A e. {T1} \\/ A e. {T2} ) )")
    i = P.raw("biimpi", [b3], f"( A e. EQn -> "
              f"( A e. {T1} \\/ A e. {T2} ) )")
    x = P.raw("elex", [], "( A e. EQn -> A e. _V )")
    o1 = f"( A = {E[0]} \\/ A = {E[1]} \\/ A = {E[2]} )"
    o2 = f"( A = {E[3]} \\/ A = {E[4]} \\/ A = {E[5]} )"
    t1 = P.raw("eltpg", [], f"( A e. _V -> ( A e. {T1} <-> {o1} ) )")
    t2 = P.raw("eltpg", [], f"( A e. _V -> ( A e. {T2} <-> {o2} ) )")
    s1 = P.raw("syl", [x, t1], f"( A e. EQn -> ( A e. {T1} <-> {o1} ) )")
    s2 = P.raw("syl", [x, t2], f"( A e. EQn -> ( A e. {T2} <-> {o2} ) )")
    o = P.raw("orbi12d", [s1, s2], f"( A e. EQn -> ( ( A e. {T1} \\/ "
              f"A e. {T2} ) <-> ( {o1} \\/ {o2} ) ) )")
    P.raw("mpbid", [i, o], f"( A e. EQn -> ( {o1} \\/ {o2} ) )")
    return thm(
        "eqthnel",
        "A member of the set ~ df-eqthn of equality axioms is one of the "
        "six axioms.",
        f"|- ( A e. EQn -> ( ( A = {E[0]} \\/ A = {E[1]} \\/ A = {E[2]} ) "
        f"\\/ ( A = {E[3]} \\/ A = {E[4]} \\/ A = {E[5]} ) ) )", P.steps)


def eqthnsf(i):
    P = Proof()
    SF(P).form(AX[i], 0)
    return thm(
        f"eqthn{NAMES[i]}sf",
        f"The equality axiom ~ eqthn{NAMES[i]} is a semiformula of level "
        "zero, that is a formula with no free bound variable.",
        f"|- {E[i]} e. {S(0)}", P.steps)


def eqthnss():
    P = Proof()
    sf = [P.raw(f"eqthn{n}sf", [], f"{E[i]} e. {S(0)}")
          for i, n in enumerate(NAMES)]
    a = P.raw("tpssi", [], f"( ( {E[0]} e. {S(0)} /\\ {E[1]} e. {S(0)} /\\ "
              f"{E[2]} e. {S(0)} ) -> {T1} C_ {S(0)} )")
    b = P.raw("tpssi", [], f"( ( {E[3]} e. {S(0)} /\\ {E[4]} e. {S(0)} /\\ "
              f"{E[5]} e. {S(0)} ) -> {T2} C_ {S(0)} )")
    a1 = P.raw("mp3an", sf[:3] + [a], f"{T1} C_ {S(0)}")
    b1 = P.raw("mp3an", sf[3:] + [b], f"{T2} C_ {S(0)}")
    u = P.raw("unssi", [a1, b1], f"( {T1} u. {T2} ) C_ {S(0)}")
    d = P.raw("df-eqthn", [], EQDF)
    P.raw("eqsstri", [d, u], f"EQn C_ {S(0)}")
    return thm(
        "eqthnss",
        "The equality axioms ~ df-eqthn are semiformulas of level zero, "
        "that is formulas with no free bound variable.",
        f"|- EQn C_ {S(0)}", P.steps)


def eqthnfi():
    P = Proof()
    a = P.raw("tpfi", [], f"{T1} e. Fin")
    b = P.raw("tpfi", [], f"{T2} e. Fin")
    i = P.raw("unfi", [], f"( ( {T1} e. Fin /\\ {T2} e. Fin ) -> "
              f"( {T1} u. {T2} ) e. Fin )")
    u = P.raw("mp2an", [a, b, i], f"( {T1} u. {T2} ) e. Fin")
    d = P.raw("df-eqthn", [], EQDF)
    P.raw("eqeltri", [d, u], "EQn e. Fin")
    return thm(
        "eqthnfi",
        "The set ~ df-eqthn of equality axioms is finite.",
        "|- EQn e. Fin", P.steps)


# The formulas ` BOrn ` .


def born0():
    P = Proof()
    d = P.raw("df-born", [], BDF)
    f1 = P.raw("fveq1i", [d], f"( BOrn ` 0 ) = ( {SEQ} ` 0 )")
    s1 = P.raw("seq1", [], f"( 0 e. ZZ -> ( {SEQ} ` 0 ) = ( {GG} ` 0 ) )")
    z = P.raw("0z", [], "0 e. ZZ")
    s2 = P.raw("ax-mp", [z, s1], f"( {SEQ} ` 0 ) = ( {GG} ` 0 )")
    it = P.raw("iftrue", [], "( j = 0 -> if ( j = 0 , F.n , ( j - 1 ) ) "
               "= F.n )")
    g = P.raw("eqid", [], f"{GG} = {GG}")
    fb = P.raw("fcbotnn0", [], "F.n e. NN0")
    fe = P.raw("elexi", [fb], "F.n e. _V")
    fm = P.raw("fvmpt", [it, g, fe], f"( 0 e. NN0 -> ( {GG} ` 0 ) = F.n )")
    n0 = P.raw("0nn0", [], "0 e. NN0")
    s3 = P.raw("ax-mp", [n0, fm], f"( {GG} ` 0 ) = F.n")
    P.raw("3eqtri", [f1, s2, s3], "( BOrn ` 0 ) = F.n")
    return thm(
        "born0",
        "The formula ~ df-born at zero is the false formula: no numeral is "
        "below zero.",
        "|- ( BOrn ` 0 ) = F.n", P.steps, dv=["$d j x y $."])


def bornp1():
    P = Proof()
    N = "N"
    c = Ctx(P, "N e. NN0", parts=["N e. NN0"])
    nu = P.raw("nn0uz", [], "NN0 = ( ZZ>= ` 0 )")
    c.add("eleqtrdi", ["N e. NN0", nu], "N e. ( ZZ>= ` 0 )")
    G1 = f"( {GG} ` ( N + 1 ) )"
    sp = c.app("seqp1", ["N e. ( ZZ>= ` 0 )"],
               f"( {SEQ} ` ( N + 1 ) ) = ( ( {SEQ} ` N ) {FF} {G1} )")
    c2 = c.sub("j = ( N + 1 )")
    e1 = c2.add("eqeq1d", ["j = ( N + 1 )"], "( j = 0 <-> ( N + 1 ) = 0 )")
    c2.app("nn0p1nn", ["N e. NN0"], "( N + 1 ) e. NN")
    ne = c2.app("nnne0", ["( N + 1 ) e. NN"], "( N + 1 ) =/= 0")
    nq = c2.add("neneqd", [ne], "-. ( N + 1 ) = 0")
    nj = c2.add("mtbird", [nq, e1], "-. j = 0")
    i1 = c2.add("iffalsed", [nj], "if ( j = 0 , F.n , ( j - 1 ) ) = "
                "( j - 1 )")
    i2 = c2.add("oveq1d", ["j = ( N + 1 )"], "( j - 1 ) = ( ( N + 1 ) - 1 )")
    c2.app("nn0cn", ["N e. NN0"], "N e. CC")
    i3 = c2.app("pncan1", ["N e. CC"], "( ( N + 1 ) - 1 ) = N")
    i4 = c2.add("3eqtrd", [i1, i2, i3], "if ( j = 0 , F.n , ( j - 1 ) ) "
                "= N")
    gd = c.add("eqidd", [], f"{GG} = {GG}")
    p1 = c.app("peano2nn0", ["N e. NN0"], "( N + 1 ) e. NN0")
    gv = c.add("fvmptd", [gd, i4, p1, "N e. NN0"], f"{G1} = N")
    e3 = c.add("oveq2d", [gv], f"( ( {SEQ} ` N ) {FF} {G1} ) = "
               f"( ( {SEQ} ` N ) {FF} N )")
    d = P.raw("df-born", [], BDF)
    bn = P.raw("fveq1i", [d], f"( BOrn ` N ) = ( {SEQ} ` N )")
    bo = P.raw("oveq1i", [bn], f"( ( BOrn ` N ) {FF} N ) = "
               f"( ( {SEQ} ` N ) {FF} N )")
    bp = P.raw("fveq1i", [d], f"( BOrn ` ( N + 1 ) ) = "
               f"( {SEQ} ` ( N + 1 ) )")
    Y = "( ( BVar ` 0 ) =n ( Numn ` y ) )"
    V = "( ( BOrn ` N ) \\/n ( ( BVar ` 0 ) =n ( Numn ` N ) ) )"
    h1 = P.raw("oveq1", [], f"( x = ( BOrn ` N ) -> ( x \\/n {Y} ) = "
               f"( ( BOrn ` N ) \\/n {Y} ) )")
    h2 = cong(P, ov(born("N"), "\\/n", eq(B0, fv("Numn", "y"))), "y", "N")
    h3 = P.raw("eqid", [], f"{FF} = {FF}")
    h4 = P.raw("ovex", [], f"{V} e. _V")
    ov_ = P.raw("ovmpo", [h1, h2, h3, h4], f"( ( ( BOrn ` N ) e. _V /\\ "
                f"N e. _V ) -> ( ( BOrn ` N ) {FF} N ) = {V} )")
    c.add("fvexd", [], "( BOrn ` N ) e. _V")
    c.add("elexd", ["N e. NN0"], "N e. _V")
    ov2 = c.use(ov_, ["( BOrn ` N ) e. _V", "N e. _V"],
                f"( ( BOrn ` N ) {FF} N ) = {V}")
    t1 = c.known(bp, f"( BOrn ` ( N + 1 ) ) = ( {SEQ} ` ( N + 1 ) )")
    t2 = c.add("eqtrd", [t1, sp], f"( BOrn ` ( N + 1 ) ) = "
               f"( ( {SEQ} ` N ) {FF} {G1} )")
    t3 = c.add("eqtrd", [t2, e3], f"( BOrn ` ( N + 1 ) ) = "
               f"( ( {SEQ} ` N ) {FF} N )")
    b2 = c.known(bo, f"( ( BOrn ` N ) {FF} N ) = ( ( {SEQ} ` N ) {FF} N )")
    t4 = c.add("eqtr4d", [t3, b2], f"( BOrn ` ( N + 1 ) ) = "
               f"( ( BOrn ` N ) {FF} N )")
    c.add("eqtrd", [t4, ov2], f"( BOrn ` ( N + 1 ) ) = {V}")
    return thm(
        "bornp1",
        "The recursion step of the formula ~ df-born : the formula at a "
        "successor adds the disjunct saying that the bound variable of "
        "index zero equals the numeral of ` N ` .",
        f"|- ( N e. NN0 -> ( BOrn ` ( N + 1 ) ) = {V} )", P.steps,
        dv=["$d j x y N $."])


def bornsform():
    P = Proof()
    hs = []
    for v in ["0", "y", "( y + 1 )", "N"]:
        f = P.raw("fveq2", [], f"( x = {v} -> ( BOrn ` x ) = "
                  f"( BOrn ` {v} ) )")
        hs.append(P.raw("eleq1d", [f], f"( x = {v} -> ( ( BOrn ` x ) e. "
                        f"{S(1)} <-> ( BOrn ` {v} ) e. {S(1)} ) )"))
    b0 = P.raw("born0", [], "( BOrn ` 0 ) = F.n")
    n1 = P.raw("1nn0", [], "1 e. NN0")
    fbi = P.raw("sformbot", [], f"( 1 e. NN0 -> F.n e. {S(1)} )")
    fb = P.raw("ax-mp", [n1, fbi], f"F.n e. {S(1)}")
    base = P.raw("eqeltri", [b0, fb], f"( BOrn ` 0 ) e. {S(1)}")
    hyp = f"( BOrn ` y ) e. {S(1)}"
    c = Ctx(P, f"( y e. NN0 /\\ {hyp} )", parts=["y e. NN0", hyp])
    X = R(eq(B0, fv("Numn", "y")))
    Z = f"( ( BOrn ` y ) \\/n {X} )"
    r = c.app("bornp1", ["y e. NN0"], f"( BOrn ` ( y + 1 ) ) = {Z}")
    sf = SF(P)
    c.known(sf.term(B0, 1), f"( BVar ` 0 ) e. {ST(1)}")
    c.known(sf.isnn0(B0, sf.term(B0, 1), 1), "( BVar ` 0 ) e. NN0")
    c.known(n1, "1 e. NN0")
    c.app("numnsterm", ["y e. NN0", "1 e. NN0"], f"( Numn ` y ) e. {ST(1)}")
    c.app("numnnn0", ["y e. NN0"], "( Numn ` y ) e. NN0")
    bi = c.app("sformeq", ["1 e. NN0", "( BVar ` 0 ) e. NN0",
                           "( Numn ` y ) e. NN0"],
               f"( {X} e. {S(1)} <-> ( ( BVar ` 0 ) e. {ST(1)} /\\ "
               f"( Numn ` y ) e. {ST(1)} ) )")
    cj = c.add("jca", [f"( BVar ` 0 ) e. {ST(1)}",
                       f"( Numn ` y ) e. {ST(1)}"],
               f"( ( BVar ` 0 ) e. {ST(1)} /\\ ( Numn ` y ) e. {ST(1)} )")
    c.add("mpbird", [cj, bi], f"{X} e. {S(1)}")
    ss = P.raw("sformss", [], f"{S(1)} C_ NN0")
    c.add("sselid", [ss, f"{X} e. {S(1)}"], f"{X} e. NN0")
    c.add("sselid", [ss, hyp], "( BOrn ` y ) e. NN0")
    ob = c.app("sformor", ["1 e. NN0", "( BOrn ` y ) e. NN0", f"{X} e. NN0"],
               f"( {Z} e. {S(1)} <-> ( {hyp} /\\ {X} e. {S(1)} ) )")
    oj = c.add("jca", [hyp, f"{X} e. {S(1)}"],
               f"( {hyp} /\\ {X} e. {S(1)} )")
    o = c.add("mpbird", [oj, ob], f"{Z} e. {S(1)}")
    f = c.add("eqeltrd", [r, o], f"( BOrn ` ( y + 1 ) ) e. {S(1)}")
    st = P.raw("ex", [f], f"( y e. NN0 -> ( {hyp} -> "
               f"( BOrn ` ( y + 1 ) ) e. {S(1)} ) )")
    P.raw("nn0ind", hs + [base, st], f"( N e. NN0 -> ( BOrn ` N ) e. "
          f"{S(1)} )")
    return thm(
        "bornsform",
        "The formula ~ df-born at any number is a semiformula of level one: "
        "its only free bound variable has index zero.",
        f"|- ( N e. NN0 -> ( BOrn ` N ) e. {S(1)} )", P.steps,
        dv=["$d x y N $."])


# Cobham's theory ` R0n ` .


def rzn2(label, kind, ran, first, text):
    """Membership of the numeral sums or products in ` R0n ` ."""
    P = Proof()
    D = R(kind("M", "N"))
    sm = f"E. m e. NN0 E. n e. NN0 {D} = {R(kind('m', 'n'))}"
    a = cong(P, kind("m", "n"), "m", "M")
    h1 = P.raw("eqeq2d", [a], f"( m = M -> ( {D} = {R(kind('m', 'n'))} <-> "
               f"{D} = {R(kind('M', 'n'))} ) )")
    b = cong(P, kind("M", "n"), "n", "N")
    h2 = P.raw("eqeq2d", [b], f"( n = N -> ( {D} = {R(kind('M', 'n'))} <-> "
               f"{D} = {D} ) )")
    r = P.raw("rspc2ev", [h1, h2], f"( ( M e. NN0 /\\ N e. NN0 /\\ "
              f"{D} = {D} ) -> {sm} )")
    c = Ctx(P, "( M e. NN0 /\\ N e. NN0 )", parts=["M e. NN0", "N e. NN0"])
    c.add("eqidd", [], f"{D} = {D}")
    ex = c.use(r, ["M e. NN0", "N e. NN0", f"{D} = {D}"], sm)
    g = P.raw("eqid", [], f"{ran} = {ran}")
    x = P.raw("ovex", [], f"{R(kind('m', 'n'))} e. _V")
    el = P.raw("elrnmpo", [g, x], f"( {D} e. ran {ran} <-> {sm} )")
    c.add("sylibr", [ex, el], f"{D} e. ran {ran}")
    if first:
        c.app("elun2", [f"{D} e. ran {ran}"], f"{D} e. {L1}")
        c.app("elun1", [f"{D} e. {L1}"], f"{D} e. ( {L1} u. {L2} )")
    else:
        c.app("elun1", [f"{D} e. ran {ran}"], f"{D} e. {L2}")
        c.app("elun2", [f"{D} e. {L2}"], f"{D} e. ( {L1} u. {L2} )")
    d = P.raw("df-rzn", [], RDF)
    c.add("eleqtrrdi", [f"{D} e. ( {L1} u. {L2} )", d], f"{D} e. R0n")
    return thm(label, text, f"|- ( ( M e. NN0 /\\ N e. NN0 ) -> {D} e. R0n )",
               P.steps, dv=["$d m n M $.", "$d m n N $."])


def rznadd():
    return rzn2("rznadd", ksum, PP, True,
                "The equation of numerals saying that the sum of the "
                "numerals of ` M ` and ` N ` is the numeral of ` ( M + N ) ` "
                "is an axiom of Cobham's theory ~ df-rzn .  This is the "
                "constructor Omega1 of IsR0Axiom in the Foundation library "
                "for Lean.")


def rznmul():
    return rzn2("rznmul", kmul, MM, False,
                "The equation of numerals saying that the product of the "
                "numerals of ` M ` and ` N ` is the numeral of "
                "` ( M x. N ) ` is an axiom of Cobham's theory ~ df-rzn .  "
                "This is the constructor Omega2 of IsR0Axiom in the "
                "Foundation library for Lean.")


def rznbor():
    P = Proof()
    D = R(kord("N"))
    sm = f"E. n e. NN0 {D} = {R(kord('n'))}"
    a = cong(P, kord("n"), "n", "N")
    h = P.raw("eqeq2d", [a], f"( n = N -> ( {D} = {R(kord('n'))} <-> "
              f"{D} = {D} ) )")
    r = P.raw("rspcev", [h], f"( ( N e. NN0 /\\ {D} = {D} ) -> {sm} )")
    c = Ctx(P, "N e. NN0", parts=["N e. NN0"])
    c.add("eqidd", [], f"{D} = {D}")
    ex = c.use(r, ["N e. NN0", f"{D} = {D}"], sm)
    g = P.raw("eqid", [], f"{BB} = {BB}")
    eb = P.raw("elrnmpt", [g], f"( {D} e. _V -> ( {D} e. ran {BB} <-> "
               f"{sm} ) )")
    x = P.raw("fvex", [], f"{D} e. _V")
    el = P.raw("ax-mp", [x, eb], f"( {D} e. ran {BB} <-> {sm} )")
    c.add("sylibr", [ex, el], f"{D} e. ran {BB}")
    c.app("elun2", [f"{D} e. ran {BB}"], f"{D} e. {L2}")
    c.app("elun2", [f"{D} e. {L2}"], f"{D} e. ( {L1} u. {L2} )")
    d = P.raw("df-rzn", [], RDF)
    c.add("eleqtrrdi", [f"{D} e. ( {L1} u. {L2} )", d], f"{D} e. R0n")
    return thm(
        "rznbor",
        "The sentence saying that the elements below the numeral of ` N ` "
        "are exactly the numerals of the numbers below ` N ` , with the "
        "formula ~ df-born , is an axiom of Cobham's theory ~ df-rzn .  This "
        "is the constructor Omega3 of IsR0Axiom in the Foundation library "
        "for Lean.",
        f"|- ( N e. NN0 -> {D} e. R0n )", P.steps,
        dv=["$d n N $.", "$d m n $."])


def eqthnssrzn():
    P = Proof()
    a = P.raw("ssun1", [], f"EQn C_ {L1}")
    b = P.raw("ssun1", [], f"{L1} C_ ( {L1} u. {L2} )")
    s = P.raw("sstri", [a, b], f"EQn C_ ( {L1} u. {L2} )")
    d = P.raw("df-rzn", [], RDF)
    P.raw("sseqtrri", [s, d], "EQn C_ R0n")
    return thm(
        "eqthnssrzn",
        "The equality axioms ~ df-eqthn are axioms of Cobham's theory "
        "~ df-rzn .  This is the constructor equal of IsR0Axiom in the "
        "Foundation library for Lean.",
        "|- EQn C_ R0n", P.steps, dv=["$d m n $."])


def rznel():
    P = Proof()
    sp = f"E. m e. NN0 E. n e. NN0 A = {R(ksum('m', 'n'))}"
    sm = f"E. m e. NN0 E. n e. NN0 A = {R(kmul('m', 'n'))}"
    so = f"E. n e. NN0 A = {R(kord('n'))}"
    d = P.raw("df-rzn", [], RDF)
    b1 = P.raw("eleq2i", [d], f"( A e. R0n <-> A e. ( {L1} u. {L2} ) )")
    i = P.raw("biimpi", [b1], f"( A e. R0n -> A e. ( {L1} u. {L2} ) )")
    u = P.raw("elun", [], f"( A e. ( {L1} u. {L2} ) <-> "
              f"( A e. {L1} \\/ A e. {L2} ) )")
    j = P.raw("sylib", [i, u], f"( A e. R0n -> ( A e. {L1} \\/ "
              f"A e. {L2} ) )")
    u1 = P.raw("elun", [], f"( A e. {L1} <-> ( A e. EQn \\/ "
               f"A e. ran {PP} ) )")
    g1 = P.raw("eqid", [], f"{PP} = {PP}")
    x1 = P.raw("ovex", [], f"{R(ksum('m', 'n'))} e. _V")
    e1 = P.raw("elrnmpo", [g1, x1], f"( A e. ran {PP} <-> {sp} )")
    o1 = P.raw("orbi2i", [e1], f"( ( A e. EQn \\/ A e. ran {PP} ) <-> "
               f"( A e. EQn \\/ {sp} ) )")
    v1 = P.raw("bitri", [u1, o1], f"( A e. {L1} <-> ( A e. EQn \\/ "
               f"{sp} ) )")
    w1 = P.raw("a1i", [v1], f"( A e. R0n -> ( A e. {L1} <-> "
               f"( A e. EQn \\/ {sp} ) ) )")
    u2 = P.raw("elun", [], f"( A e. {L2} <-> ( A e. ran {MM} \\/ "
               f"A e. ran {BB} ) )")
    g2 = P.raw("eqid", [], f"{MM} = {MM}")
    x2 = P.raw("ovex", [], f"{R(kmul('m', 'n'))} e. _V")
    e2 = P.raw("elrnmpo", [g2, x2], f"( A e. ran {MM} <-> {sm} )")
    w2 = P.raw("a1i", [e2], f"( A e. R0n -> ( A e. ran {MM} <-> {sm} ) )")
    g3 = P.raw("eqid", [], f"{BB} = {BB}")
    e3 = P.raw("elrnmpt", [g3], f"( A e. _V -> ( A e. ran {BB} <-> "
               f"{so} ) )")
    x = P.raw("elex", [], "( A e. R0n -> A e. _V )")
    w3 = P.raw("syl", [x, e3], f"( A e. R0n -> ( A e. ran {BB} <-> "
               f"{so} ) )")
    w4 = P.raw("orbi12d", [w2, w3], f"( A e. R0n -> ( ( A e. ran {MM} \\/ "
               f"A e. ran {BB} ) <-> ( {sm} \\/ {so} ) ) )")
    w5 = P.raw("a1i", [u2], f"( A e. R0n -> ( A e. {L2} <-> "
               f"( A e. ran {MM} \\/ A e. ran {BB} ) ) )")
    w6 = P.raw("bitrd", [w5, w4], f"( A e. R0n -> ( A e. {L2} <-> "
               f"( {sm} \\/ {so} ) ) )")
    w7 = P.raw("orbi12d", [w1, w6], f"( A e. R0n -> ( ( A e. {L1} \\/ "
               f"A e. {L2} ) <-> ( ( A e. EQn \\/ {sp} ) \\/ "
               f"( {sm} \\/ {so} ) ) ) )")
    P.raw("mpbid", [j, w7], f"( A e. R0n -> ( ( A e. EQn \\/ {sp} ) \\/ "
          f"( {sm} \\/ {so} ) ) )")
    return thm(
        "rznel",
        "A member of Cobham's theory ~ df-rzn is an equality axiom, an "
        "equation for the sum or the product of two numerals, or the "
        "sentence of ~ rznbor for some number.  These are the four "
        "constructors equal, Omega1, Omega2 and Omega3 of IsR0Axiom in the "
        "Foundation library for Lean.",
        f"|- ( A e. R0n -> ( ( A e. EQn \\/ {sp} ) \\/ ( {sm} \\/ {so} ) ) )",
        P.steps, dv=["$d m n A $."])


def rzn2sf(label, kind, op, cl, text):
    """The numeral sums or products are sentences of level zero."""
    P = Proof()
    c = Ctx(P, "( M e. NN0 /\\ N e. NN0 )", parts=["M e. NN0", "N e. NN0"])
    c.known(P.raw("0nn0", [], "0 e. NN0"), "0 e. NN0")
    MN = f"( M {op} N )"
    c.app(cl, ["M e. NN0", "N e. NN0"], f"{MN} e. NN0")
    for v in ["M", "N", MN]:
        c.app("numnsterm", [f"{v} e. NN0", "0 e. NN0"],
              f"( Numn ` {v} ) e. {ST(0)}")
    t = kind("M", "N")
    L, Rr = R(t[1]), R(t[3])
    ref = {"+n": "stermplncl", ".n": "stermmuncl"}[t[1][2]]
    c.app(ref, [f"( Numn ` M ) e. {ST(0)}", f"( Numn ` N ) e. {ST(0)}"],
          f"{L} e. {ST(0)}")
    c.app("stermelnn0", [f"{L} e. {ST(0)}"], f"{L} e. NN0")
    c.app("stermelnn0", [f"{Rr} e. {ST(0)}"], f"{Rr} e. NN0")
    bi = c.app("sformeq", ["0 e. NN0", f"{L} e. NN0", f"{Rr} e. NN0"],
               f"( {R(t)} e. {S(0)} <-> ( {L} e. {ST(0)} /\\ "
               f"{Rr} e. {ST(0)} ) )")
    cj = c.add("jca", [f"{L} e. {ST(0)}", f"{Rr} e. {ST(0)}"],
               f"( {L} e. {ST(0)} /\\ {Rr} e. {ST(0)} )")
    c.add("mpbird", [cj, bi], f"{R(t)} e. {S(0)}")
    return thm(label, text, f"|- ( ( M e. NN0 /\\ N e. NN0 ) -> "
               f"{R(t)} e. {S(0)} )", P.steps)


def rznaddsf():
    return rzn2sf("rznaddsf", ksum, "+", "nn0addcl",
                  "The axiom ~ rznadd of Cobham's theory is a semiformula "
                  "of level zero.")


def rznmulsf():
    return rzn2sf("rznmulsf", kmul, "x.", "nn0mulcl",
                  "The axiom ~ rznmul of Cobham's theory is a semiformula "
                  "of level zero.")


def rznborsf():
    P = Proof()
    c = Ctx(P, "N e. NN0", parts=["N e. NN0"])
    sf = SF(P)
    n1 = P.raw("1nn0", [], "1 e. NN0")
    c.known(n1, "1 e. NN0")
    c.known(sf.term(B0, 1), f"( BVar ` 0 ) e. {ST(1)}")
    c.known(sf.isnn0(B0, sf.term(B0, 1), 1), "( BVar ` 0 ) e. NN0")
    c.app("numnsterm", ["N e. NN0", "1 e. NN0"], f"( Numn ` N ) e. {ST(1)}")
    c.app("numnnn0", ["N e. NN0"], "( Numn ` N ) e. NN0")
    X = R(lt(B0, fv("Numn", "N")))
    bi = c.app("sformlt", ["1 e. NN0", "( BVar ` 0 ) e. NN0",
                           "( Numn ` N ) e. NN0"],
               f"( {X} e. {S(1)} <-> ( ( BVar ` 0 ) e. {ST(1)} /\\ "
               f"( Numn ` N ) e. {ST(1)} ) )")
    cj = c.add("jca", [f"( BVar ` 0 ) e. {ST(1)}",
                       f"( Numn ` N ) e. {ST(1)}"],
               f"( ( BVar ` 0 ) e. {ST(1)} /\\ ( Numn ` N ) e. {ST(1)} )")
    c.add("mpbird", [cj, bi], f"{X} e. {S(1)}")
    Bn = "( BOrn ` N )"
    c.app("bornsform", ["N e. NN0"], f"{Bn} e. {S(1)}")
    I1 = f"( {X} ->n {Bn} )"
    I2 = f"( {Bn} ->n {X} )"
    c.app("lkndimcln", [f"{X} e. {S(1)}", f"{Bn} e. {S(1)}"],
          f"{I1} e. {S(1)}")
    c.app("lkndimcln", [f"{Bn} e. {S(1)}", f"{X} e. {S(1)}"],
          f"{I2} e. {S(1)}")
    ss = P.raw("sformss", [], f"{S(1)} C_ NN0")
    c.add("sselid", [ss, f"{I1} e. {S(1)}"], f"{I1} e. NN0")
    c.add("sselid", [ss, f"{I2} e. {S(1)}"], f"{I2} e. NN0")
    K = f"( {I1} /\\n {I2} )"
    ab = c.app("sforman", ["1 e. NN0", f"{I1} e. NN0", f"{I2} e. NN0"],
               f"( {K} e. {S(1)} <-> ( {I1} e. {S(1)} /\\ "
               f"{I2} e. {S(1)} ) )")
    aj = c.add("jca", [f"{I1} e. {S(1)}", f"{I2} e. {S(1)}"],
               f"( {I1} e. {S(1)} /\\ {I2} e. {S(1)} )")
    c.add("mpbird", [aj, ab], f"{K} e. {S(1)}")
    c.add("sselid", [ss, f"{K} e. {S(1)}"], f"{K} e. NN0")
    e = P.raw("0p1e1", [], "( 0 + 1 ) = 1")
    fe = P.raw("fveq2i", [e], f"{S('( 0 + 1 )')} = {S(1)}")
    c.add("eleqtrrdi", [f"{K} e. {S(1)}", fe], f"{K} e. {S('( 0 + 1 )')}")
    c.known(P.raw("0nn0", [], "0 e. NN0"), "0 e. NN0")
    al_ = c.app("sformaln", ["0 e. NN0", f"{K} e. NN0"],
                f"( ( A.n ` {K} ) e. {S(0)} <-> {K} e. {S('( 0 + 1 )')} )")
    c.add("mpbird", [f"{K} e. {S('( 0 + 1 )')}", al_],
          f"( A.n ` {K} ) e. {S(0)}")
    return thm(
        "rznborsf",
        "The axiom ~ rznbor of Cobham's theory is a semiformula of level "
        "zero.",
        f"|- ( N e. NN0 -> ( A.n ` {K} ) e. {S(0)} )", P.steps)


def rzncover(S0, refs):
    """Steps proving ` ( EQn u. .. ) C_ S0 ` from each kind of axiom."""
    P = Proof()
    parts = []
    for ran, kind, ref in [(PP, ksum, refs[1]), (MM, kmul, refs[2])]:
        C = R(kind("m", "n"))
        sm = f"E. m e. NN0 E. n e. NN0 x = {C}"
        g = P.raw("eqid", [], f"{ran} = {ran}")
        x = P.raw("ovex", [], f"{C} e. _V")
        el = P.raw("elrnmpo", [g, x], f"( x e. ran {ran} <-> {sm} )")
        a = P.raw(ref, [], f"( ( m e. NN0 /\\ n e. NN0 ) -> {C} e. {S0} )")
        b = P.raw("eleq1", [], f"( x = {C} -> ( x e. {S0} <-> "
                  f"{C} e. {S0} ) )")
        s = P.raw("syl5ibrcom", [a, b], f"( ( m e. NN0 /\\ n e. NN0 ) -> "
                  f"( x = {C} -> x e. {S0} ) )")
        r = P.raw("rexlimivv", [s], f"( {sm} -> x e. {S0} )")
        y = P.raw("sylbi", [el, r], f"( x e. ran {ran} -> x e. {S0} )")
        parts.append(P.raw("ssriv", [y], f"ran {ran} C_ {S0}"))
    C = R(kord("n"))
    so = f"E. n e. NN0 x = {C}"
    g = P.raw("eqid", [], f"{BB} = {BB}")
    eb = P.raw("elrnmpt", [g], f"( x e. _V -> ( x e. ran {BB} <-> {so} ) )")
    v = P.raw("vex", [], "x e. _V")
    el = P.raw("ax-mp", [v, eb], f"( x e. ran {BB} <-> {so} )")
    a = P.raw(refs[3], [], f"( n e. NN0 -> {C} e. {S0} )")
    b = P.raw("eleq1", [], f"( x = {C} -> ( x e. {S0} <-> {C} e. {S0} ) )")
    s = P.raw("syl5ibrcom", [a, b], f"( n e. NN0 -> ( x = {C} -> "
              f"x e. {S0} ) )")
    r = P.raw("rexlimiv", [s], f"( {so} -> x e. {S0} )")
    y = P.raw("sylbi", [el, r], f"( x e. ran {BB} -> x e. {S0} )")
    pb = P.raw("ssriv", [y], f"ran {BB} C_ {S0}")
    e = P.raw(refs[0], [], f"EQn C_ {S0}")
    u1 = P.raw("unssi", [e, parts[0]], f"{L1} C_ {S0}")
    u2 = P.raw("unssi", [parts[1], pb], f"{L2} C_ {S0}")
    u = P.raw("unssi", [u1, u2], f"( {L1} u. {L2} ) C_ {S0}")
    d = P.raw("df-rzn", [], RDF)
    P.raw("eqsstri", [d, u], f"R0n C_ {S0}")
    return P.steps


def rznss():
    S0 = S(0)
    steps = rzncover(S0, ["eqthnss", "rznaddsf", "rznmulsf", "rznborsf"])
    return thm(
        "rznss",
        "The axioms of Cobham's theory ~ df-rzn are semiformulas of level "
        "zero, that is formulas with no free bound variable.",
        f"|- R0n C_ {S0}", steps, dv=["$d m n x $."])


def rznsent():
    steps = rzncover("Sentn", ["eqthnsent", "rznaddsent", "rznmulsent",
                               "rznborsent"])
    return thm(
        "rznsent",
        "The axioms of Cobham's theory ~ df-rzn are sentences in the sense "
        "of ~ df-sentn .",
        "|- R0n C_ Sentn", steps, dv=["$d m n x $."])


def rznex():
    P = Proof()
    f = P.raw("fvex", [], f"{S(0)} e. _V")
    s = P.raw("rznss", [], f"R0n C_ {S(0)}")
    P.raw("ssexi", [f, s], "R0n e. _V")
    return thm(
        "rznex",
        "Cobham's theory ~ df-rzn is a set.",
        "|- R0n e. _V", P.steps)


# Sentences:  the shift of free variables ` FSh ` fixes every axiom.


def known(c, rhs):
    """Tells whether ` ( ph -> rhs ) ` is proved in ` c ` or a parent."""
    while c is not None:
        if rhs in c.facts:
            return True
        c = c.parent
    return False


NEG = {"=n": ("=/=n", "fnegeq", "fshne", "fcnenn0"),
       "<n": ("-.<n", "fneglt", "fshnlt", "fcnltnn0")}
NN0CL = {"+n": "tcplncl", ".n": "tcmuncl", "=n": "fceqnn0",
         "<n": "fcltnn0", "=/=n": "fcnenn0", "-.<n": "fcnltnn0",
         "/\\n": "fcannn0", "\\/n": "fcornn0", "+": "nn0addcl",
         "x.": "nn0mulcl"}
FSHOP = {"=n": "fsheq", "<n": "fshlt", "=/=n": "fshne", "-.<n": "fshnlt"}


class FX:
    """Deduction proofs that ` FSh ` fixes codes built from the axioms."""

    def __init__(self, c):
        self.c = c
        self.P = c.P

    def nn0(self, t):
        c, P = self.c, self.P
        rhs = f"{R(t)} e. NN0"
        if known(c, rhs):
            return rhs
        if isinstance(t, str):
            c.known(P.raw(f"{t}nn0", [], rhs), rhs)
        elif t[0] == "fv":
            if t[1] == "BVar":
                c.app("tcbvarcl", [self.nn0(t[2])], rhs)
            elif t[1] == "Numn":
                c.app("numnnn0", [self.nn0(t[2])], rhs)
            elif t[1] == "A.n":
                c.app("fcalnn0", [self.nn0(t[2])], rhs)
            elif t[1] == "BOrn":
                c.app("bornsform", [self.nn0(t[2])], f"{R(t)} e. {S(1)}")
                ss = P.raw("sformss", [], f"{S(1)} C_ NN0")
                c.add("sselid", [ss, f"{R(t)} e. {S(1)}"], rhs)
            else:
                raise ValueError(t)
        elif t[2] == "->n":
            self.fneg(t[1])
            c.app("rznimnn0", [self.nn0(t[1]), self.nn0(t[3]),
                               f"( FNeg ` {R(t[1])} ) e. NN0"], rhs)
        else:
            c.app(NN0CL[t[2]], [self.nn0(t[1]), self.nn0(t[3])], rhs)
        return rhs

    def tsh(self, t):
        c = self.c
        rhs = f"( TSh ` {R(t)} ) = {R(t)}"
        if known(c, rhs):
            return rhs
        if t[0] == "fv":
            ref = {"BVar": "tshbvar", "Numn": "numntsh"}[t[1]]
            c.app(ref, [self.nn0(t[2])], rhs)
            return rhs
        ref = {"+n": "tshpln", ".n": "tshmun"}[t[2]]
        mid = f"( ( TSh ` {R(t[1])} ) {t[2]} ( TSh ` {R(t[3])} ) )"
        a = c.app(ref, [self.nn0(t[1]), self.nn0(t[3])],
                  f"( TSh ` {R(t)} ) = {mid}")
        b = c.add("oveq12d", [self.tsh(t[1]), self.tsh(t[3])],
                  f"{mid} = {R(t)}")
        c.add("eqtrd", [a, b], rhs)
        return rhs

    def shnn0(self, t, op):
        """The fact ` ( op `` t ) e. NN0 ` from ` ( op `` t ) = t ` ."""
        rhs = f"( {op} ` {R(t)} ) e. NN0"
        if not known(self.c, rhs):
            eq_ = self.tsh(t) if op == "TSh" else self.fsh(t)
            self.c.add("eqeltrd", [eq_, self.nn0(t)], rhs)
        return rhs

    def pair(self, op, t):
        """The fact ` ( ( a e. NN0 /\ b e. NN0 ) /\ ( .. ) ) ` ."""
        c = self.c
        a, b = t[1], t[3]
        x = c.add("jca", [self.nn0(a), self.nn0(b)],
                  f"( {R(a)} e. NN0 /\\ {R(b)} e. NN0 )")
        y = c.add("jca", [self.shnn0(a, op), self.shnn0(b, op)],
                  f"( ( {op} ` {R(a)} ) e. NN0 /\\ "
                  f"( {op} ` {R(b)} ) e. NN0 )")
        rhs = (f"( ( {R(a)} e. NN0 /\\ {R(b)} e. NN0 ) /\\ "
               f"( ( {op} ` {R(a)} ) e. NN0 /\\ "
               f"( {op} ` {R(b)} ) e. NN0 ) )")
        c.add("jca", [x, y], rhs)
        return rhs

    def fsh(self, f):
        c = self.c
        rhs = f"( FSh ` {R(f)} ) = {R(f)}"
        if known(c, rhs):
            return rhs
        if f[0] == "fv":
            if f[1] == "BOrn":
                c.app("bornfsh", [self.nn0(f[2])], rhs)
                return rhs
            g = f[2]
            a = c.app("fshal", [self.nn0(g), self.shnn0(g, "FSh")],
                      f"( FSh ` {R(f)} ) = ( A.n ` ( FSh ` {R(g)} ) )")
            b = c.add("fveq2d", [self.fsh(g)],
                      f"( A.n ` ( FSh ` {R(g)} ) ) = {R(f)}")
            c.add("eqtrd", [a, b], rhs)
            return rhs
        op = f[2]
        if op == "->n":
            self.fneg(f[1])
            fa = f"( FNeg ` {R(f[1])} )"
            x = c.add("3jca", [self.nn0(f[1]), self.nn0(f[3]),
                               f"{fa} e. NN0"],
                      f"( {R(f[1])} e. NN0 /\\ {R(f[3])} e. NN0 /\\ "
                      f"{fa} e. NN0 )")
            y = c.add("jca", [f"( FSh ` {fa} ) = {fa}", self.fsh(f[3])],
                      f"( ( FSh ` {fa} ) = {fa} /\\ "
                      f"( FSh ` {R(f[3])} ) = {R(f[3])} )")
            z = (f"( ( {R(f[1])} e. NN0 /\\ {R(f[3])} e. NN0 /\\ "
                 f"{fa} e. NN0 ) /\\ ( ( FSh ` {fa} ) = {fa} /\\ "
                 f"( FSh ` {R(f[3])} ) = {R(f[3])} ) )")
            c.add("jca", [x, y], z)
            c.app("rznfshim", [z], rhs)
            return rhs
        sh = "TSh" if op in FSHOP else "FSh"
        ref = FSHOP.get(op, "fshan")
        mid = f"( ( {sh} ` {R(f[1])} ) {op} ( {sh} ` {R(f[3])} ) )"
        a = c.app(ref, [self.pair(sh, f)], f"( FSh ` {R(f)} ) = {mid}")
        go = self.tsh if sh == "TSh" else self.fsh
        b = c.add("oveq12d", [go(f[1]), go(f[3])], f"{mid} = {R(f)}")
        c.add("eqtrd", [a, b], rhs)
        return rhs

    def fneg(self, f):
        """Facts ` ( FNeg `` f ) e. NN0 ` and ` FSh ` fixes it."""
        c = self.c
        fa = f"( FNeg ` {R(f)} )"
        rhs = f"( FSh ` {fa} ) = {fa}"
        if known(c, rhs):
            return rhs
        if f[0] == "fv" and f[1] == "BOrn":
            c.app("bornsform", [self.nn0(f[2])], f"{R(f)} e. {S(1)}")
            c.app("sfnegnn0", [f"{R(f)} e. {S(1)}"], f"{fa} e. NN0")
            c.app("bornfshneg", [self.nn0(f[2])], rhs)
            return rhs
        neg, rn, _, _ = NEG[f[2]]
        g = ov(f[1], neg, f[3])
        e1 = c.app(rn, [self.nn0(f[1]), self.nn0(f[3])], f"{fa} = {R(g)}")
        c.add("eqeltrd", [e1, self.nn0(g)], f"{fa} e. NN0")
        v = c.add("fveq2d", [e1], f"( FSh ` {fa} ) = ( FSh ` {R(g)} )")
        t = c.add("eqtrd", [v, self.fsh(g)], f"( FSh ` {fa} ) = {R(g)}")
        c.add("eqtr4d", [t, e1], rhs)
        return rhs


def rznsentel():
    P = Proof()
    d = P.raw("df-sentn", [], f"Sentn = {{ p e. {S(0)} | "
              "( FSh ` p ) = p }")
    a = P.raw("eleq2i", [d], f"( A e. Sentn <-> A e. {{ p e. {S(0)} | "
              "( FSh ` p ) = p } )")
    f = P.raw("fveq2", [], "( p = A -> ( FSh ` p ) = ( FSh ` A ) )")
    i = P.raw("id", [], "( p = A -> p = A )")
    e = P.raw("eqeq12d", [f, i], "( p = A -> ( ( FSh ` p ) = p <-> "
              "( FSh ` A ) = A ) )")
    b = P.raw("elrab", [e], f"( A e. {{ p e. {S(0)} | ( FSh ` p ) = p }} "
              f"<-> ( A e. {S(0)} /\\ ( FSh ` A ) = A ) )")
    P.raw("bitri", [a, b], f"( A e. Sentn <-> ( A e. {S(0)} /\\ "
          "( FSh ` A ) = A ) )")
    return thm(
        "rznsentel",
        "Membership in the set ~ df-sentn of sentences:  a semiformula of "
        "level zero fixed by the shift of free variables ~ df-fsh .  This "
        "is a helper lemma for the theories of arithmetic.",
        f"|- ( A e. Sentn <-> ( A e. {S(0)} /\\ ( FSh ` A ) = A ) )",
        P.steps, dv=["$d p A $."])


def rznimnn0():
    P = Proof()
    FA = "( FNeg ` A )"
    c = Ctx(P, f"( A e. NN0 /\\ B e. NN0 /\\ {FA} e. NN0 )",
            parts=["A e. NN0", "B e. NN0", f"{FA} e. NN0"])
    e = c.app("lkndimval", ["A e. NN0", "B e. NN0"],
              f"( A ->n B ) = ( {FA} \\/n B )")
    o = c.app("fcornn0", [f"{FA} e. NN0", "B e. NN0"],
              f"( {FA} \\/n B ) e. NN0")
    c.add("eqeltrd", [e, o], "( A ->n B ) e. NN0")
    return thm(
        "rznimnn0",
        "The implication ~ df-imn of two codes is a code when the negation "
        "of the antecedent is.  This is a helper lemma for the theories of "
        "arithmetic.",
        f"|- ( ( A e. NN0 /\\ B e. NN0 /\\ {FA} e. NN0 ) -> "
        "( A ->n B ) e. NN0 )", P.steps)


def rznfshim():
    P = Proof()
    FA = "( FNeg ` A )"
    h1 = f"( A e. NN0 /\\ B e. NN0 /\\ {FA} e. NN0 )"
    h2 = f"( ( FSh ` {FA} ) = {FA} /\\ ( FSh ` B ) = B )"
    c = Ctx(P, f"( {h1} /\\ {h2} )", parts=[h1, h2])
    c.add("simp1d", [h1], "A e. NN0")
    c.add("simp2d", [h1], "B e. NN0")
    c.add("simp3d", [h1], f"{FA} e. NN0")
    c.add("simpld", [h2], f"( FSh ` {FA} ) = {FA}")
    c.add("simprd", [h2], "( FSh ` B ) = B")
    O = f"( {FA} \\/n B )"
    e = c.app("lkndimval", ["A e. NN0", "B e. NN0"], f"( A ->n B ) = {O}")
    v = c.add("fveq2d", [e], f"( FSh ` ( A ->n B ) ) = ( FSh ` {O} )")
    c.add("eqeltrd", [f"( FSh ` {FA} ) = {FA}", f"{FA} e. NN0"],
          f"( FSh ` {FA} ) e. NN0")
    c.add("eqeltrd", ["( FSh ` B ) = B", "B e. NN0"], "( FSh ` B ) e. NN0")
    x = c.add("jca", [f"{FA} e. NN0", "B e. NN0"],
              f"( {FA} e. NN0 /\\ B e. NN0 )")
    y = c.add("jca", [f"( FSh ` {FA} ) e. NN0", "( FSh ` B ) e. NN0"],
              f"( ( FSh ` {FA} ) e. NN0 /\\ ( FSh ` B ) e. NN0 )")
    z = c.add("jca", [x, y], f"( ( {FA} e. NN0 /\\ B e. NN0 ) /\\ "
              f"( ( FSh ` {FA} ) e. NN0 /\\ ( FSh ` B ) e. NN0 ) )")
    mid = f"( ( FSh ` {FA} ) \\/n ( FSh ` B ) )"
    o = c.app("fshor", [f"( ( {FA} e. NN0 /\\ B e. NN0 ) /\\ "
                        f"( ( FSh ` {FA} ) e. NN0 /\\ ( FSh ` B ) e. NN0 ) )"],
              f"( FSh ` {O} ) = {mid}")
    q = c.add("oveq12d", [f"( FSh ` {FA} ) = {FA}", "( FSh ` B ) = B"],
              f"{mid} = {O}")
    t1 = c.add("eqtrd", [v, o], f"( FSh ` ( A ->n B ) ) = {mid}")
    t2 = c.add("eqtrd", [t1, q], f"( FSh ` ( A ->n B ) ) = {O}")
    c.add("eqtr4d", [t2, e], "( FSh ` ( A ->n B ) ) = ( A ->n B )")
    return thm(
        "rznfshim",
        "The shift of free variables ~ df-fsh fixes an implication "
        "~ df-imn when it fixes its consequent and the negation of its "
        "antecedent.  This is a helper lemma for the theories of "
        "arithmetic.",
        f"|- ( ( {h1} /\\ {h2} ) -> ( FSh ` ( A ->n B ) ) = ( A ->n B ) )",
        P.steps)


def tru_fsh(P, f):
    """Closed step ` ( FSh `` f ) = f ` for a closed formula."""
    c = Ctx(P, "T.")
    FX(c).fsh(f)
    return P.raw("mptru", [c.get(f"( FSh ` {R(f)} ) = {R(f)}")],
                 f"( FSh ` {R(f)} ) = {R(f)}")


def eqthnsent():
    P = Proof()
    mem = []
    for i, n in enumerate(NAMES):
        sf = P.raw(f"eqthn{n}sf", [], f"{E[i]} e. {S(0)}")
        fs = tru_fsh(P, AX[i])
        cj = P.raw("pm3.2i", [sf, fs], f"( {E[i]} e. {S(0)} /\\ "
                   f"( FSh ` {E[i]} ) = {E[i]} )")
        bi = P.raw("rznsentel", [], f"( {E[i]} e. Sentn <-> "
                   f"( {E[i]} e. {S(0)} /\\ ( FSh ` {E[i]} ) = {E[i]} ) )")
        mem.append(P.raw("mpbir", [cj, bi], f"{E[i]} e. Sentn"))
    a = P.raw("tpssi", [], f"( ( {E[0]} e. Sentn /\\ {E[1]} e. Sentn /\\ "
              f"{E[2]} e. Sentn ) -> {T1} C_ Sentn )")
    b = P.raw("tpssi", [], f"( ( {E[3]} e. Sentn /\\ {E[4]} e. Sentn /\\ "
              f"{E[5]} e. Sentn ) -> {T2} C_ Sentn )")
    a1 = P.raw("mp3an", mem[:3] + [a], f"{T1} C_ Sentn")
    b1 = P.raw("mp3an", mem[3:] + [b], f"{T2} C_ Sentn")
    u = P.raw("unssi", [a1, b1], f"( {T1} u. {T2} ) C_ Sentn")
    d = P.raw("df-eqthn", [], EQDF)
    P.raw("eqsstri", [d, u], "EQn C_ Sentn")
    return thm(
        "eqthnsent",
        "The equality axioms ~ df-eqthn are sentences in the sense of "
        "~ df-sentn :  the shift of free variables fixes each of them.",
        "|- EQn C_ Sentn", P.steps)


def bornfshgen(label, neg):
    """` FSh ` fixes ` ( BOrn `` N ) ` , or its negation, by induction."""
    P = Proof()

    def T(v):
        b = f"( BOrn ` {v} )"
        return f"( FNeg ` {b} )" if neg else b

    def mot(v):
        return f"( FSh ` {T(v)} ) = {T(v)}"
    hs = []
    for v in ["0", "y", "( y + 1 )", "N"]:
        f = P.raw("fveq2", [], f"( x = {v} -> ( BOrn ` x ) = "
                  f"( BOrn ` {v} ) )")
        if neg:
            f = P.raw("fveq2d", [f], f"( x = {v} -> {T('x')} = {T(v)} )")
        g = P.raw("fveq2d", [f], f"( x = {v} -> ( FSh ` {T('x')} ) = "
                  f"( FSh ` {T(v)} ) )")
        hs.append(P.raw("eqeq12d", [g, f], f"( x = {v} -> ( {mot('x')} <-> "
                        f"{mot(v)} ) )"))
    b0 = P.raw("born0", [], "( BOrn ` 0 ) = F.n")
    if neg:
        n0 = P.raw("fveq2i", [b0], "( FNeg ` ( BOrn ` 0 ) ) = "
                   "( FNeg ` F.n )")
        nb = P.raw("fnegbot", [], "( FNeg ` F.n ) = T.n")
        z = P.raw("eqtri", [n0, nb], f"{T(0)} = T.n")
        top, ref = "T.n", "fshtop"
    else:
        z, top, ref = b0, "F.n", "fshbot"
    f0 = P.raw("fveq2i", [z], f"( FSh ` {T(0)} ) = ( FSh ` {top} )")
    f1 = P.raw(ref, [], f"( FSh ` {top} ) = {top}")
    f2 = P.raw("eqtri", [f0, f1], f"( FSh ` {T(0)} ) = {top}")
    base = P.raw("eqtr4i", [f2, z], mot(0))
    c = Ctx(P, f"( y e. NN0 /\\ {mot('y')} )", parts=["y e. NN0",
                                                       mot("y")])
    fx = FX(c)
    X = eq(B0, fv("Numn", "y"))
    By = "( BOrn ` y )"
    Z = f"( {By} \\/n {R(X)} )"
    r = c.app("bornp1", ["y e. NN0"], f"( BOrn ` ( y + 1 ) ) = {Z}")
    fx.nn0(born("y"))
    fx.nn0(X)
    if not neg:
        c.add("eqeltrd", [mot("y"), f"{By} e. NN0"], f"( FSh ` {By} ) e. NN0")
        fx.shnn0(X, "FSh")
        pr = c.add("jca", [c.add("jca", [f"{By} e. NN0", f"{R(X)} e. NN0"],
                                 f"( {By} e. NN0 /\\ {R(X)} e. NN0 )"),
                           c.add("jca", [f"( FSh ` {By} ) e. NN0",
                                         f"( FSh ` {R(X)} ) e. NN0"],
                                 f"( ( FSh ` {By} ) e. NN0 /\\ "
                                 f"( FSh ` {R(X)} ) e. NN0 )")],
                   f"( ( {By} e. NN0 /\\ {R(X)} e. NN0 ) /\\ "
                   f"( ( FSh ` {By} ) e. NN0 /\\ "
                   f"( FSh ` {R(X)} ) e. NN0 ) )")
        mid = f"( ( FSh ` {By} ) \\/n ( FSh ` {R(X)} ) )"
        a = c.app("fshor", [f"( ( {By} e. NN0 /\\ {R(X)} e. NN0 ) /\\ "
                            f"( ( FSh ` {By} ) e. NN0 /\\ "
                            f"( FSh ` {R(X)} ) e. NN0 ) )"],
                  f"( FSh ` {Z} ) = {mid}")
        b = c.add("oveq12d", [mot("y"), fx.fsh(X)], f"{mid} = {Z}")
        w = c.add("eqtrd", [a, b], f"( FSh ` {Z} ) = {Z}")
        v = c.add("fveq2d", [r], f"( FSh ` ( BOrn ` ( y + 1 ) ) ) = "
                  f"( FSh ` {Z} )")
        t = c.add("eqtrd", [v, w], f"( FSh ` ( BOrn ` ( y + 1 ) ) ) = {Z}")
        f = c.add("eqtr4d", [t, r], mot("( y + 1 )"))
    else:
        c.app("bornsform", ["y e. NN0"], f"{By} e. {S(1)}")
        c.app("sfnegnn0", [f"{By} e. {S(1)}"], f"{T('y')} e. NN0")
        Xn = R(ov(B0, "=/=n", fv("Numn", "y")))
        FB = T("y")
        W = f"( {FB} /\\n {Xn} )"
        n1 = c.add("fveq2d", [r], f"{T('( y + 1 )')} = ( FNeg ` {Z} )")
        n2 = c.app("fnegor", [f"{By} e. NN0", f"{R(X)} e. NN0"],
                   f"( FNeg ` {Z} ) = ( {FB} /\\n ( FNeg ` {R(X)} ) )")
        n3 = c.app("fnegeq", ["( BVar ` 0 ) e. NN0",
                              "( Numn ` y ) e. NN0"],
                   f"( FNeg ` {R(X)} ) = {Xn}")
        n4 = c.add("oveq2d", [n3], f"( {FB} /\\n ( FNeg ` {R(X)} ) ) = {W}")
        e1 = c.add("3eqtrd", [n1, n2, n4], f"{T('( y + 1 )')} = {W}")
        g = ov(B0, "=/=n", fv("Numn", "y"))
        fx.nn0(g)
        fx.shnn0(g, "FSh")
        c.add("eqeltrd", [mot("y"), f"{FB} e. NN0"], f"( FSh ` {FB} ) e. NN0")
        x = c.add("jca", [f"{FB} e. NN0", f"{Xn} e. NN0"],
                  f"( {FB} e. NN0 /\\ {Xn} e. NN0 )")
        y = c.add("jca", [f"( FSh ` {FB} ) e. NN0", f"( FSh ` {Xn} ) e. NN0"],
                  f"( ( FSh ` {FB} ) e. NN0 /\\ ( FSh ` {Xn} ) e. NN0 )")
        pr = (f"( ( {FB} e. NN0 /\\ {Xn} e. NN0 ) /\\ "
              f"( ( FSh ` {FB} ) e. NN0 /\\ ( FSh ` {Xn} ) e. NN0 ) )")
        c.add("jca", [x, y], pr)
        mid = f"( ( FSh ` {FB} ) /\\n ( FSh ` {Xn} ) )"
        a = c.app("fshan", [pr], f"( FSh ` {W} ) = {mid}")
        b = c.add("oveq12d", [mot("y"), fx.fsh(g)], f"{mid} = {W}")
        w = c.add("eqtrd", [a, b], f"( FSh ` {W} ) = {W}")
        v = c.add("fveq2d", [e1], f"( FSh ` {T('( y + 1 )')} ) = "
                  f"( FSh ` {W} )")
        t = c.add("eqtrd", [v, w], f"( FSh ` {T('( y + 1 )')} ) = {W}")
        f = c.add("eqtr4d", [t, e1], mot("( y + 1 )"))
    st = P.raw("ex", [f], f"( y e. NN0 -> ( {mot('y')} -> "
               f"{mot('( y + 1 )')} ) )")
    P.raw("nn0ind", hs + [base, st], f"( N e. NN0 -> {mot('N')} )")
    what = "the negation ~ df-fneg of the formula" if neg else "the formula"
    return thm(
        label,
        f"The shift of free variables ~ df-fsh fixes {what} ~ df-born , "
        "which has no free variable.",
        f"|- ( N e. NN0 -> {mot('N')} )", P.steps, dv=["$d x y N $."])


def rzn2sent(label, kind, sfl, text):
    P = Proof()
    c = Ctx(P, "( M e. NN0 /\\ N e. NN0 )", parts=["M e. NN0", "N e. NN0"])
    t = kind("M", "N")
    D = R(t)
    FX(c).fsh(t)
    c.app(sfl, ["M e. NN0", "N e. NN0"], f"{D} e. {S(0)}")
    j = c.add("jca", [f"{D} e. {S(0)}", f"( FSh ` {D} ) = {D}"],
              f"( {D} e. {S(0)} /\\ ( FSh ` {D} ) = {D} )")
    bi = P.raw("rznsentel", [], f"( {D} e. Sentn <-> ( {D} e. {S(0)} /\\ "
               f"( FSh ` {D} ) = {D} ) )")
    c.add("sylibr", [j, bi], f"{D} e. Sentn")
    return thm(label, text, f"|- ( ( M e. NN0 /\\ N e. NN0 ) -> "
               f"{D} e. Sentn )", P.steps)


def rznborsent():
    P = Proof()
    c = Ctx(P, "N e. NN0", parts=["N e. NN0"])
    t = kord("N")
    D = R(t)
    FX(c).fsh(t)
    c.app("rznborsf", ["N e. NN0"], f"{D} e. {S(0)}")
    j = c.add("jca", [f"{D} e. {S(0)}", f"( FSh ` {D} ) = {D}"],
              f"( {D} e. {S(0)} /\\ ( FSh ` {D} ) = {D} )")
    bi = P.raw("rznsentel", [], f"( {D} e. Sentn <-> ( {D} e. {S(0)} /\\ "
               f"( FSh ` {D} ) = {D} ) )")
    c.add("sylibr", [j, bi], f"{D} e. Sentn")
    return thm("rznborsent",
               "The axiom ~ rznbor of Cobham's theory is a sentence in the "
               "sense of ~ df-sentn .",
               f"|- ( N e. NN0 -> {D} e. Sentn )", P.steps)


ALL = (
    [eqthnmem(i) for i in range(6)]
    + [eqthnel()]
    + [eqthnsf(i) for i in range(6)]
    + [eqthnss(), eqthnfi(), born0(), bornp1(), bornsform(), rznadd(),
       rznmul(), rznbor(), eqthnssrzn(), rznel(), rznaddsf(), rznmulsf(),
       rznborsf(), rznss(), rznex(), rznsentel(), rznimnn0(),
       rznfshim(), eqthnsent(), bornfshgen("bornfsh", False),
       bornfshgen("bornfshneg", True),
       rzn2sent("rznaddsent", ksum, "rznaddsf",
                "The axiom ~ rznadd of Cobham's theory is a sentence in "
                "the sense of ~ df-sentn ."),
       rzn2sent("rznmulsent", kmul, "rznmulsf",
                "The axiom ~ rznmul of Cobham's theory is a sentence in "
                "the sense of ~ df-sentn ."),
       rznborsent(), rznsent()]
)
