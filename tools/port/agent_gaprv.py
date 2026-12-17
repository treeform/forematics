"""Abstract provability: incompleteness and Loeb's theorem from hypotheses."""
import re

AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
MOD = "Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.Basic"

ALLX = "A. x e. S A. y e. S"
HYP = {
    "hi": "|- ( ph -> I : ( S X. S ) --> S )",
    "hmp": f"|- ( ph -> {ALLX} ( ( x e. P /\\ ( x I y ) e. P ) -> "
    "y e. P ) )",
    "hk": f"|- ( ph -> {ALLX} ( x I ( y I x ) ) e. P )",
    "hs": f"|- ( ph -> {ALLX} A. z e. S ( ( x I ( y I z ) ) I "
    "( ( x I y ) I ( x I z ) ) ) e. P )",
    "hz": "|- ( ph -> Z e. S )",
    "hb": "|- ( ph -> B : S --> S )",
    "hd1": "|- ( ph -> A. x e. P ( B ` x ) e. P )",
    "hd2": f"|- ( ph -> {ALLX} ( ( B ` ( x I y ) ) I "
    "( ( B ` x ) I ( B ` y ) ) ) e. P )",
    "hd3": "|- ( ph -> A. x e. S ( ( B ` x ) I ( B ` ( B ` x ) ) ) "
    "e. P )",
    "hg": "|- ( ph -> G e. S )",
    "hg1": "|- ( ph -> ( G I ( ( B ` G ) I Z ) ) e. P )",
    "hg2": "|- ( ph -> ( ( ( B ` G ) I Z ) I G ) e. P )",
    "hdn": "|- ( ph -> A. x e. S ( ( ( x I Z ) I Z ) I x ) e. P )",
    "hkr": "|- ( ph -> A. x e. S ( ( B ` x ) e. P -> x e. P ) )",
    "ha": "|- ( ph -> A e. S )",
    "hc": "|- ( ph -> C e. S )",
    "hd": "|- ( ph -> D e. S )",
    "hkk": "|- ( ph -> K e. S )",
    "hk1": "|- ( ph -> ( K I ( ( B ` K ) I A ) ) e. P )",
    "hk2": "|- ( ph -> ( ( ( B ` K ) I A ) I K ) e. P )",
    "hr": "|- ( ph -> R : S --> S )",
    "hr1": "|- ( ph -> A. x e. P ( R ` x ) e. P )",
    "hros": "|- ( ph -> A. x e. S ( ( x I Z ) e. P -> "
    "( ( R ` x ) I Z ) e. P ) )",
    "hq": "|- ( ph -> Q e. S )",
    "hq1": "|- ( ph -> ( Q I ( ( R ` Q ) I Z ) ) e. P )",
    "hq2": "|- ( ph -> ( ( ( R ` Q ) I Z ) I Q ) e. P )",
}
# Membership hypotheses for atomic sentences.
ATOMS = {"ha": "A", "hc": "C", "hd": "D", "hkk": "K", "hz": "Z",
         "hg": "G", "hq": "Q"}
# Operator hypotheses, ` F : S --> S ` .
OPS = {"hb": "B", "hr": "R"}


def imp(a, b):
    """Returns the term ` ( a I b ) ` ."""
    return ("I", a, b)


def bx(a, f="B"):
    """Returns the term ` ( f ` a ) ` ."""
    return ("fv", f, a)


def r(t):
    """Renders a term or wff tree."""
    if isinstance(t, str):
        return t
    op = t[0]
    if op == "I":
        return f"( {r(t[1])} I {r(t[2])} )"
    if op == "fv":
        return f"( {t[1]} ` {r(t[2])} )"
    if op == "e.":
        return f"{r(t[1])} e. {t[2]}"
    return f"( {r(t[1])} {op} {r(t[2])} )"


def has(t, v):
    """Tells whether a tree contains the atom ` v ` ."""
    if isinstance(t, str):
        return t == v
    return any(has(c, v) for c in t[1:])


def sub(t, v, val):
    """Substitutes ` val ` for the atom ` v ` ."""
    if isinstance(t, str):
        return val if t == v else t
    if t[0] == "fv":
        return ("fv", t[1], sub(t[2], v, val))
    if t[0] == "e.":
        return ("e.", sub(t[1], v, val), t[2])
    return (t[0], sub(t[1], v, val), sub(t[2], v, val))


def body(stmt):
    """Returns the consequent of a hypothesis ` |- ( ph -> X ) ` ."""
    assert stmt.startswith("|- ( ph -> ") and stmt.endswith(" )")
    return stmt[len("|- ( ph -> "):-2]


class Pf:
    """Collects proof steps in the context ` ctx ` ."""

    def __init__(self, ctx="ph", hyps=()):
        self.ctx = ctx
        self.steps = []
        self.n = 0
        self.memo = {}
        self.h = {k: k for k in hyps}

    def raw(self, ref, refs, formula):
        """Adds a step with a full formula and returns its name."""
        self.n += 1
        name = f"s{self.n}"
        self.steps.append((name, ref, " ".join(refs), formula))
        return name

    def add(self, ref, refs, concl):
        """Adds a step ` ( ctx -> concl ) ` ."""
        return self.raw(ref, refs, f"|- ( {self.ctx} -> {r(concl)} )")

    def mem(self, t):
        """Returns a step proving ` t e. S ` ."""
        key = r(t)
        if key in self.memo:
            return self.memo[key]
        if isinstance(t, str):
            name = next(h for h, a in ATOMS.items() if a == t)
            out = self.h[name]
        elif t[0] == "I":
            out = self.add("fovcdmd", [self.h["hi"], self.mem(t[1]),
                                       self.mem(t[2])], ("e.", t, "S"))
        else:
            op = next(h for h, f in OPS.items() if f == t[1])
            out = self.add("ffvelcdmd", [self.h[op], self.mem(t[2])],
                           ("e.", t, "S"))
        self.memo[key] = out
        return out

    def eqt(self, t, v, val):
        """Proves ` ( v = val -> t = t' ) ` ."""
        f = f"|- ( {v} = {r(val)} -> {r(t)} = {r(sub(t, v, val))} )"
        if t == v:
            return self.raw("id", [], f)
        if t[0] == "fv":
            return self.raw("fveq2d", [self.eqt(t[2], v, val)], f)
        a, b = has(t[1], v), has(t[2], v)
        if a and b:
            return self.raw("oveq12d", [self.eqt(t[1], v, val),
                                        self.eqt(t[2], v, val)], f)
        if a:
            return self.raw("oveq1d", [self.eqt(t[1], v, val)], f)
        return self.raw("oveq2d", [self.eqt(t[2], v, val)], f)

    def eqw(self, w, v, val):
        """Proves ` ( v = val -> ( w <-> w' ) ) ` ."""
        f = f"|- ( {v} = {r(val)} -> ( {r(w)} <-> {r(sub(w, v, val))} ) )"
        if w[0] == "e.":
            return self.raw("eleq1d", [self.eqt(w[1], v, val)], f)
        lab = {"->": "imbi", "/\\": "anbi"}[w[0]]
        a, b = has(w[1], v), has(w[2], v)
        if a and b:
            return self.raw(lab + "12d", [self.eqw(w[1], v, val),
                                          self.eqw(w[2], v, val)], f)
        if a:
            return self.raw(lab + "1d", [self.eqw(w[1], v, val)], f)
        return self.raw(lab + "2d", [self.eqw(w[2], v, val)], f)

    def inst(self, hyp, w, binds, dom="S", mems=None):
        """Instantiates ` A. x e. dom ... w ` from ` hyp ` at ` binds ` ."""
        vs = "xyz"[:len(binds)]
        eqs, cur = [], w
        for v, val in zip(vs, binds):
            eqs.append(self.eqw(cur, v, val))
            cur = sub(cur, v, val)
        quant = " ".join(f"A. {v} e. {dom}" for v in vs)
        mems = mems or [self.mem(b) for b in binds]
        ante = " /\\ ".join(f"{r(b)} e. {dom}" for b in binds)
        if len(binds) > 1:
            ante = f"( {ante} )"
        lab = {1: "rspcv", 2: "rspc2v", 3: "rspc3v"}[len(binds)]
        rs = self.raw(lab, eqs, f"|- ( {ante} -> ( {quant} {r(w)} -> "
                      f"{r(cur)} ) )")
        imp_ = ("->", "@", cur)
        fq = f"( {quant} {r(w)} -> {r(cur)} )"
        lab2 = {1: "syl", 2: "syl2anc", 3: "syl3anc"}[len(binds)]
        s = self.raw(lab2, mems + [rs], f"|- ( {self.ctx} -> {fq} )")
        del imp_
        return self.add("mpd", [self.h[hyp], s], cur)

    # Lemma wrappers, in the order of the lemma hypotheses.

    def mp(self, a, c, pa, pac):
        """From ` a ` and ` ( a I c ) ` get ` c ` ."""
        return self.add("aprvmp", [self.h["hmp"], self.mem(a), self.mem(c),
                                   pa, pac], ("e.", c, "P"))

    def k(self, a, c):
        """Axiom K at ` a ` , ` c ` ."""
        return self.add("aprvk", [self.h["hk"], self.mem(a), self.mem(c)],
                        ("e.", imp(a, imp(c, a)), "P"))

    def s(self, a, c, d):
        """Axiom S at ` a ` , ` c ` , ` d ` ."""
        t = imp(imp(a, imp(c, d)), imp(imp(a, c), imp(a, d)))
        return self.add("aprvs", [self.h["hs"], self.mem(a), self.mem(c),
                                  self.mem(d)], ("e.", t, "P"))

    def hil(self, *names):
        """Returns the Hilbert system hypotheses steps."""
        return [self.h[n] for n in names]

    def ident(self, a):
        """Proves ` ( a I a ) ` ."""
        return self.add("aprvid", self.hil("hi", "hmp", "hk", "hs")
                        + [self.mem(a)], ("e.", imp(a, a), "P"))

    def a1(self, a, c, pc):
        """From ` c ` get ` ( a I c ) ` ."""
        return self.add("aprva1d", self.hil("hi", "hmp", "hk")
                        + [self.mem(a), self.mem(c), pc],
                        ("e.", imp(a, c), "P"))

    def mpd(self, a, c, d, p1, p2):
        """From ` ( a I ( c I d ) ) ` and ` ( a I c ) ` get ` ( a I d ) ` ."""
        return self.add("aprvmpd", self.hil("hi", "hmp", "hs")
                        + [self.mem(a), self.mem(c), self.mem(d), p1, p2],
                        ("e.", imp(a, d), "P"))

    def syl(self, a, c, d, p1, p2):
        """From ` ( a I c ) ` and ` ( c I d ) ` get ` ( a I d ) ` ."""
        return self.add("aprvsyl", self.hil("hi", "hmp", "hk", "hs")
                        + [self.mem(a), self.mem(c), self.mem(d), p1, p2],
                        ("e.", imp(a, d), "P"))

    def im1(self, a, c, d, p1):
        """From ` ( a I c ) ` get ` ( ( c I d ) I ( a I d ) ) ` ."""
        return self.add("aprvim1", self.hil("hi", "hmp", "hk", "hs")
                        + [self.mem(a), self.mem(c), self.mem(d), p1],
                        ("e.", imp(imp(c, d), imp(a, d)), "P"))

    def d1(self, a, pa, f="B", hd1="hd1"):
        """Derivability condition D1 at ` a ` ."""
        return self.add("aprvd1", [self.h[hd1], pa], ("e.", bx(a, f), "P"))

    def d2(self, a, c):
        """Derivability condition D2 at ` a ` , ` c ` ."""
        t = imp(bx(imp(a, c)), imp(bx(a), bx(c)))
        return self.add("aprvd2", [self.h["hd2"], self.mem(a),
                                   self.mem(c)], ("e.", t, "P"))

    def d3(self, a):
        """Derivability condition D3 at ` a ` ."""
        return self.add("aprvd3", [self.h["hd3"], self.mem(a)],
                        ("e.", imp(bx(a), bx(bx(a))), "P"))

    def mono(self, a, c, p):
        """From ` ( a I c ) ` get ` ( ( B ` a ) I ( B ` c ) ) ` ."""
        return self.add("aprvmono", self.hil("hi", "hmp", "hb", "hd1", "hd2")
                        + [self.mem(a), self.mem(c), p],
                        ("e.", imp(bx(a), bx(c)), "P"))

    def bb(self, k, a, p1):
        """From the fixed point half ` ( k I ( ( B ` k ) I a ) ) ` get
        ` ( ( B ` k ) I ( B ` a ) ) ` ."""
        return self.add("aprvbb", self.hil("hi", "hmp", "hk", "hs", "hb",
                                           "hd1", "hd2", "hd3")
                        + [self.mem(k), self.mem(a), p1],
                        ("e.", imp(bx(k), bx(a)), "P"))


def stmts(keys):
    """Returns hypothesis pairs for the given short names."""
    return [(k, HYP[k]) for k in keys]


def dvlines(hyps, concl):
    """Distinct variable lines for the bound variables of the hypotheses."""
    text = " ".join(s for _, s in hyps) + " " + concl
    toks = set(text.split())
    sv = [v for v in "xyz" if v in toks]
    if not sv:
        return []
    cv = sorted(t for t in toks if re.fullmatch(r"[A-Z]", t))
    return [f"$d {' '.join(sv)} {c} $." for c in cv + ["ph"]]


def thm(label, lean, text, hyps, extra, concl, steps, module=MOD):
    """Packs one theorem in deduction form."""
    hs = stmts(hyps) + extra
    c = f"|- ( ph -> {concl} )"
    # A backtick inside math mode of a comment is written twice.
    text = re.sub(r"\( ([BR]) ` ", r"( \1 `` ", text)
    out = dict(label=label, lean=lean, module=module, text=text, hyps=hs,
               concl=c, steps=steps)
    d = dvlines(hs, c)
    if d:
        out["dvlines"] = d
    return out


def lift(pf, keys, extra=()):
    """Moves hypotheses into the context ` ( ph /\\ X ) ` with adantr."""
    for k in keys:
        pf.h[k] = pf.raw("adantr", [k], f"|- ( {pf.ctx} -> {body(HYP[k])} )")
    for k, st in extra:
        pf.h[k] = pf.raw("adantr", [k], f"|- ( {pf.ctx} -> {body(st)} )")


A, C, D, K, Z, G, Q = "A", "C", "D", "K", "Z", "G", "Q"
BK, BA, BZ, BG = bx(K), bx(A), bx(Z), bx(G)
CON = imp(BZ, Z)
EP = lambda t: f"{r(t)} e. P"  # noqa: E731
ALL = []

# Modus ponens.
pf = Pf(hyps=["hmp", "ha", "hc", "h1", "h2"])
w = ("->", ("/\\", ("e.", "x", "P"), ("e.", imp("x", "y"), "P")),
     ("e.", "y", "P"))
i = pf.inst("hmp", w, [A, C])
j = pf.add("jca", ["h1", "h2"], ("/\\", ("e.", A, "P"),
                                  ("e.", imp(A, C), "P")))
pf.add("mpd", [j, i], ("e.", C, "P"))
ALL.append(thm(
    "aprvmp", None,
    "Modus ponens in an abstract Hilbert system: the set ` P ` of provable "
    "sentences among the sentences ` S ` is closed under detachment along "
    "the implication operation ` I ` .  Used for the abstract form of the "
    "incompleteness theorems.",
    ["hmp", "ha", "hc"], [("h1", f"|- ( ph -> {EP(A)} )"),
                          ("h2", f"|- ( ph -> {EP(imp(A, C))} )")],
    EP(C), pf.steps))

# Axiom K.
pf = Pf(hyps=["hk", "ha", "hc"])
pf.inst("hk", ("e.", imp("x", imp("y", "x")), "P"), [A, C])
ALL.append(thm(
    "aprvk", None,
    "Instance of the axiom K, ` ( A I ( C I A ) ) ` , of an abstract "
    "Hilbert system with implication ` I ` and provable sentences ` P ` .",
    ["hk", "ha", "hc"], [], EP(imp(A, imp(C, A))), pf.steps))

# Axiom S.
pf = Pf(hyps=["hs", "ha", "hc", "hd"])
w = ("e.", imp(imp("x", imp("y", "z")),
               imp(imp("x", "y"), imp("x", "z"))), "P")
pf.inst("hs", w, [A, C, D])
ALL.append(thm(
    "aprvs", None,
    "Instance of the axiom S (self-distributivity of implication) of an "
    "abstract Hilbert system with implication ` I ` and provable sentences "
    "` P ` .",
    ["hs", "ha", "hc", "hd"], [],
    EP(imp(imp(A, imp(C, D)), imp(imp(A, C), imp(A, D)))), pf.steps))

HIL = ["hi", "hmp", "hk", "hs"]

# Identity.
pf = Pf(hyps=HIL + ["ha"])
AA = imp(A, A)
s1 = pf.s(A, AA, A)
k1 = pf.k(A, AA)
m1 = pf.mp(imp(A, imp(AA, A)), imp(imp(A, AA), AA), k1, s1)
k2 = pf.k(A, A)
pf.mp(imp(A, AA), AA, k2, m1)
ALL.append(thm(
    "aprvid", None,
    "Every sentence implies itself in an abstract Hilbert system with the "
    "axioms K and S, see ~ aprvk and ~ aprvs .",
    HIL + ["ha"], [], EP(AA), pf.steps))

# Weakening.
pf = Pf(hyps=["hi", "hmp", "hk", "ha", "hc", "h1"])
k1 = pf.k(C, A)
pf.mp(C, imp(A, C), "h1", k1)
ALL.append(thm(
    "aprva1d", None,
    "Weakening in an abstract Hilbert system: a provable sentence is "
    "implied by any sentence.  Compare ~ a1d .",
    ["hi", "hmp", "hk", "ha", "hc"], [("h1", f"|- ( ph -> {EP(C)} )")],
    EP(imp(A, C)), pf.steps))

# Modus ponens under an antecedent.
pf = Pf(hyps=["hi", "hmp", "hs", "ha", "hc", "hd", "h1", "h2"])
s1 = pf.s(A, C, D)
m1 = pf.mp(imp(A, imp(C, D)), imp(imp(A, C), imp(A, D)), "h1", s1)
pf.mp(imp(A, C), imp(A, D), "h2", m1)
ALL.append(thm(
    "aprvmpd", None,
    "Modus ponens under an antecedent in an abstract Hilbert system.  "
    "Compare ~ mpd .",
    ["hi", "hmp", "hs", "ha", "hc", "hd"],
    [("h1", f"|- ( ph -> {EP(imp(A, imp(C, D)))} )"),
     ("h2", f"|- ( ph -> {EP(imp(A, C))} )")],
    EP(imp(A, D)), pf.steps))

# Syllogism.
pf = Pf(hyps=HIL + ["ha", "hc", "hd", "h1", "h2"])
w1 = pf.a1(A, imp(C, D), "h2")
pf.mpd(A, C, D, w1, "h1")
ALL.append(thm(
    "aprvsyl", None,
    "Transitivity of implication (syllogism) in an abstract Hilbert "
    "system.  Compare ~ syl .",
    HIL + ["ha", "hc", "hd"],
    [("h1", f"|- ( ph -> {EP(imp(A, C))} )"),
     ("h2", f"|- ( ph -> {EP(imp(C, D))} )")],
    EP(imp(A, D)), pf.steps))

# Swapping antecedents.
pf = Pf(hyps=HIL + ["ha", "hc", "hd", "h1"])
s1 = pf.s(A, C, D)
m1 = pf.mp(imp(A, imp(C, D)), imp(imp(A, C), imp(A, D)), "h1", s1)
k1 = pf.k(C, A)
pf.syl(C, imp(A, C), imp(A, D), k1, m1)
ALL.append(thm(
    "aprvcom", None,
    "Swapping the antecedents of a provable implication in an abstract "
    "Hilbert system.  Compare ~ com12 .",
    HIL + ["ha", "hc", "hd"],
    [("h1", f"|- ( ph -> {EP(imp(A, imp(C, D)))} )")],
    EP(imp(C, imp(A, D))), pf.steps))

# Contraposed syllogism.
pf = Pf(hyps=HIL + ["ha", "hc", "hd", "h1"])
X = imp(C, D)
k1 = pf.k(X, A)
s1 = pf.s(A, C, D)
w1 = pf.a1(X, imp(imp(A, X), imp(imp(A, C), imp(A, D))), s1)
m1 = pf.mpd(X, imp(A, X), imp(imp(A, C), imp(A, D)), w1, k1)
w2 = pf.a1(X, imp(A, C), "h1")
pf.mpd(X, imp(A, C), imp(A, D), m1, w2)
ALL.append(thm(
    "aprvim1", None,
    "A provable implication ` ( A I C ) ` gives the provable implication "
    "` ( ( C I D ) I ( A I D ) ) ` in an abstract Hilbert system.  Compare "
    "~ imim1i .",
    HIL + ["ha", "hc", "hd"],
    [("h1", f"|- ( ph -> {EP(imp(A, C))} )")],
    EP(imp(imp(C, D), imp(A, D))), pf.steps))

# Derivability conditions.
pf = Pf(hyps=["hd1", "h1"])
pf.inst("hd1", ("e.", bx("x"), "P"), [A], dom="P", mems=["h1"])
ALL.append(thm(
    "aprvd1", None,
    "Instance of the derivability condition D1 for an abstract provability "
    "operator ` B ` : if ` A ` is provable then so is ` ( B ` A ) ` , the "
    "sentence stating that ` A ` is provable.",
    ["hd1"], [("h1", f"|- ( ph -> {EP(A)} )")], EP(bx(A)), pf.steps))

pf = Pf(hyps=["hd2", "ha", "hc"])
pf.inst("hd2", ("e.", imp(bx(imp("x", "y")), imp(bx("x"), bx("y"))), "P"),
        [A, C])
ALL.append(thm(
    "aprvd2", None,
    "Instance of the derivability condition D2 for an abstract provability "
    "operator ` B ` : provability is closed under modus ponens, provably.",
    ["hd2", "ha", "hc"], [], EP(imp(bx(imp(A, C)), imp(BA, bx(C)))),
    pf.steps))

pf = Pf(hyps=["hd3", "ha"])
pf.inst("hd3", ("e.", imp(bx("x"), bx(bx("x"))), "P"), [A])
ALL.append(thm(
    "aprvd3", None,
    "Instance of the derivability condition D3 for an abstract provability "
    "operator ` B ` : provability is provably provable.",
    ["hd3", "ha"], [], EP(imp(BA, bx(BA))), pf.steps))

# Monotonicity.
MONO = ["hi", "hmp", "hb", "hd1", "hd2", "ha", "hc"]
pf = Pf(hyps=MONO + ["h1"])
p1 = pf.d1(imp(A, C), "h1")
p2 = pf.d2(A, C)
pf.mp(bx(imp(A, C)), imp(BA, bx(C)), p1, p2)
ALL.append(thm(
    "aprvmono", None,
    "An abstract provability operator satisfying the derivability "
    "conditions D1 and D2 is monotone: a provable implication gives a "
    "provable implication between the provability sentences.",
    MONO, [("h1", f"|- ( ph -> {EP(imp(A, C))} )")],
    EP(imp(BA, bx(C))), pf.steps))

# Kreisel fixed point, the main lemma.
HBL = HIL + ["hb", "hd1", "hd2", "hd3"]
pf = Pf(hyps=HBL + ["hkk", "ha", "hk1"])
X = imp(BK, A)
m1 = pf.mono(K, X, "hk1")
p2 = pf.d2(BK, A)
s1 = pf.syl(BK, bx(X), imp(bx(BK), BA), m1, p2)
p3 = pf.d3(K)
pf.mpd(BK, bx(BK), BA, s1, p3)
ALL.append(thm(
    "aprvbb", None,
    "If ` K ` provably implies that its own provability implies ` A ` , "
    "then the provability of ` K ` provably implies the provability of "
    "` A ` .  This is the main lemma for Loeb's theorem ~ aprvloebd and "
    "the second incompleteness theorem ~ aprvinc2 .",
    HBL + ["hkk", "ha", "hk1"], [], EP(imp(BK, BA)), pf.steps))

# Loeb's theorem.
LOEB = HBL + ["hkk", "ha", "hk1", "hk2"]
pf = Pf(hyps=LOEB + ["h1"])
b1 = pf.bb(K, A, "hk1")
s1 = pf.syl(BK, BA, A, b1, "h1")
kp = pf.mp(imp(BK, A), K, s1, "hk2")
bk = pf.d1(K, kp)
pf.mp(BK, A, bk, s1)
ALL.append(thm(
    "aprvloebd", None,
    "Loeb's theorem in an abstract setting, deduction form: if a sentence "
    "` K ` is provably equivalent to ` ( ( B ` K ) I A ) ` and "
    "` ( ( B ` A ) I A ) ` is provable, then ` A ` is provable.  This is "
    "the abstract form of Loeb's theorem in the Foundation library for "
    "Lean.",
    LOEB, [("h1", f"|- ( ph -> {EP(imp(BA, A))} )")], EP(A), pf.steps))

H1 = imp(BA, A)
pf = Pf(ctx=f"( ph /\\ {EP(H1)} )")
lift(pf, LOEB)
h = pf.add("simpr", [], ("e.", H1, "P"))
pf.h["h1"] = h
z = pf.add("aprvloebd", [pf.h[k] for k in LOEB] + [h], ("e.", A, "P"))
pf.raw("ex", [z], f"|- ( ph -> ( {EP(H1)} -> {EP(A)} ) )")
ALL.append(thm(
    "aprvloeb", None,
    "Loeb's theorem for an abstract provability operator ` B ` satisfying "
    "the derivability conditions: if ` ( B ` A ) ` provably implies ` A ` "
    ", then ` A ` is provable.  The sentence ` K ` is a Kreisel fixed "
    "point of ` ( ( B ` K ) I A ) ` .  See ~ aprvloebd .",
    LOEB, [], f"( {EP(H1)} -> {EP(A)} )", pf.steps))

# Formalized Loeb.
pf = Pf(hyps=LOEB)
b1 = pf.bb(K, A, "hk1")
i1 = pf.im1(BK, BA, A, b1)
s1 = pf.syl(H1, imp(BK, A), K, i1, "hk2")
m1 = pf.mono(H1, K, s1)
pf.syl(bx(H1), BK, BA, m1, b1)
ALL.append(thm(
    "aprvfloeb", None,
    "Formalized Loeb's theorem for an abstract provability operator: "
    "` ( B ` ( ( B ` A ) I A ) ) ` provably implies ` ( B ` A ) ` .  "
    "Compare ~ aprvloeb .",
    LOEB, [], EP(imp(bx(H1), BA)), pf.steps))

# The Goedel sentence is not provable.
GZ = ["hi", "hmp", "hb", "hd1", "hkk", "ha", "hk1"]
pf = Pf(hyps=GZ + ["h1"])
bk = pf.d1(K, "h1")
m1 = pf.mp(K, imp(BK, A), "h1", "hk1")
pf.mp(BK, A, bk, m1)
ALL.append(thm(
    "aprvgzd", None,
    "If ` K ` provably implies that its own provability implies ` A ` , "
    "and ` K ` is provable, then ` A ` is provable.  Uses only the "
    "derivability condition D1.",
    GZ, [("h1", f"|- ( ph -> {EP(K)} )")], EP(A), pf.steps))

INC1 = ["hi", "hmp", "hb", "hd1", "hz", "hg", "hg1"]
pf = Pf(ctx=f"( ph /\\ {EP(G)} )")
lift(pf, INC1)
h = pf.add("simpr", [], ("e.", G, "P"))
z = pf.add("aprvgzd", [pf.h[k] for k in ["hi", "hmp", "hb", "hd1", "hg",
                                         "hz", "hg1"]] + [h], ("e.", Z, "P"))
e = pf.raw("ex", [z], f"|- ( ph -> ( {EP(G)} -> {EP(Z)} ) )")
pf.raw("con3d", [e], f"|- ( ph -> ( -. {EP(Z)} -> -. {EP(G)} ) )")
ALL.append(thm(
    "aprvinc1", None,
    "First incompleteness theorem, first half, in the abstract form of the "
    "Foundation library for Lean: if ` G ` is provably equivalent to "
    "` ( ( B ` G ) I Z ) ` (only one direction is used) and the system is "
    "consistent, then ` G ` is not provable.  The provability operator "
    "` B ` need only satisfy D1.",
    INC1, [], f"( -. {EP(Z)} -> -. {EP(G)} )", pf.steps))

# The negation of the Goedel sentence is not provable.
INC1B = ["hi", "hmp", "hk", "hs", "hb", "hz", "hg", "hg2", "hdn", "hkr"]
GZT = imp(G, Z)
pf = Pf(ctx=f"( ph /\\ {EP(GZT)} )")
lift(pf, INC1B)
h = pf.add("simpr", [], ("e.", GZT, "P"))
s1 = pf.syl(imp(BG, Z), G, Z, pf.h["hg2"], h)
dn = pf.inst("hdn", ("e.", imp(imp(imp("x", Z), Z), "x"), "P"), [BG])
bg = pf.mp(imp(imp(BG, Z), Z), BG, s1, dn)
kr = pf.inst("hkr", ("->", ("e.", bx("x"), "P"), ("e.", "x", "P")), [G])
gp = pf.add("mpd", [bg, kr], ("e.", G, "P"))
z = pf.mp(G, Z, gp, h)
e = pf.raw("ex", [z], f"|- ( ph -> ( {EP(GZT)} -> {EP(Z)} ) )")
pf.raw("con3d", [e], f"|- ( ph -> ( -. {EP(Z)} -> -. {EP(GZT)} ) )")
ALL.append(thm(
    "aprvinc1b", None,
    "First incompleteness theorem, second half, in the abstract form of the "
    "Foundation library for Lean: if ` G ` is a fixed point of "
    "` ( ( B ` G ) I Z ) ` (only one direction is used), double negation "
    "elimination holds and ` B ` satisfies the Kreisel condition, then a "
    "consistent system does not refute ` G ` .",
    INC1B, [], f"( -. {EP(Z)} -> -. {EP(GZT)} )", pf.steps))

# Second incompleteness theorem.
INC2 = HBL + ["hz", "hg", "hg1", "hg2"]
pf = Pf(hyps=INC2)
l1 = pf.add("aprvloeb", [pf.h[k] for k in HBL + ["hg", "hz", "hg1", "hg2"]],
            ("->", ("e.", CON, "P"), ("e.", Z, "P")))
pf.raw("con3d", [l1], f"|- ( ph -> ( -. {EP(Z)} -> -. {EP(CON)} ) )")
ALL.append(thm(
    "aprvinc2", "con__unprovable",
    "Second incompleteness theorem for an abstract provability operator "
    "` B ` satisfying the derivability conditions D1, D2 and D3: a "
    "consistent system does not prove its own consistency statement "
    "` ( ( B ` Z ) I Z ) ` .  The Goedel sentence ` G ` is only used to "
    "apply Loeb's theorem ~ aprvloeb at ` Z ` .",
    INC2, [], f"( -. {EP(Z)} -> -. {EP(CON)} )", pf.steps))

# Formalized first incompleteness theorem.
FINC1 = HBL + ["hz", "hg", "hg1"]
pf = Pf(hyps=FINC1)
b1 = pf.bb(G, Z, "hg1")
pf.im1(BG, BZ, Z, b1)
ALL.append(thm(
    "aprvfinc1", None,
    "Formalized first incompleteness theorem in the abstract form of the "
    "Foundation library for Lean: the consistency statement "
    "` ( ( B ` Z ) I Z ) ` provably implies that the Goedel sentence is "
    "not provable.",
    FINC1, [], EP(imp(CON, imp(BG, Z))), pf.steps))

# Consistency implies the Goedel sentence.
GCON1 = FINC1 + ["hg2"]
pf = Pf(hyps=GCON1)
f1 = pf.add("aprvfinc1", [pf.h[k] for k in FINC1],
            ("e.", imp(CON, imp(BG, Z)), "P"))
pf.syl(CON, imp(BG, Z), G, f1, "hg2")
ALL.append(thm(
    "aprvgcon1", None,
    "The consistency statement ` ( ( B ` Z ) I Z ) ` provably implies the "
    "Goedel sentence ` G ` .  One half of the abstract form of the "
    "equivalence of the Goedel sentence with consistency in the Foundation "
    "library for Lean.",
    GCON1, [], EP(imp(CON, G)), pf.steps))

# Unprovability of a sentence implies consistency, formally.
CONEX = HIL + ["hb", "hd1", "hd2", "hz", "ha", "hdn"]
pf = Pf(hyps=CONEX)
AZ = imp(A, Z)
k1 = pf.k(Z, AZ)
dn = pf.inst("hdn", ("e.", imp(imp(imp("x", Z), Z), "x"), "P"), [A])
s1 = pf.syl(Z, imp(AZ, Z), A, k1, dn)
m1 = pf.mono(Z, A, s1)
pf.im1(BZ, BA, Z, m1)
ALL.append(thm(
    "aprvconex", "formalized__consistent__of__existance__unprovable",
    "If some sentence is not provable then the system is consistent, "
    "provably: ` ( ( B ` A ) I Z ) ` provably implies the consistency "
    "statement ` ( ( B ` Z ) I Z ) ` .  Ex falso quodlibet is derived from "
    "double negation elimination.",
    CONEX, [], EP(imp(imp(BA, Z), CON)), pf.steps))

# The Goedel sentence implies consistency.
GCON2 = HIL + ["hb", "hd1", "hd2", "hz", "hg", "hg1", "hdn"]
pf = Pf(hyps=GCON2)
c1 = pf.add("aprvconex", [pf.h[k] for k in HIL + ["hb", "hd1", "hd2", "hz",
                                                  "hg", "hdn"]],
            ("e.", imp(imp(BG, Z), CON), "P"))
pf.syl(G, imp(BG, Z), CON, "hg1", c1)
ALL.append(thm(
    "aprvgcon2", None,
    "The Goedel sentence ` G ` provably implies the consistency statement "
    "` ( ( B ` Z ) I Z ) ` .  With ~ aprvgcon1 this is the abstract form "
    "of the equivalence of the Goedel sentence with consistency in the "
    "Foundation library for Lean.",
    GCON2, [], EP(imp(G, CON)), pf.steps))

# Consistency is not refutable.
CONU = HBL + ["hz", "hg", "hg1", "hg2", "hdn", "hkr"]
CZ = imp(CON, Z)
pf = Pf(hyps=CONU)
pf.ctx = f"( ph /\\ {EP(CZ)} )"
lift(pf, ["hi", "hmp", "hk", "hs", "hb", "hd1", "hd2", "hz", "hg", "hg1",
          "hdn"])
h = pf.add("simpr", [], ("e.", CZ, "P"))
g2 = pf.add("aprvgcon2", [pf.h[k] for k in GCON2], ("e.", imp(G, CON), "P"))
gz = pf.syl(G, CON, Z, g2, h)
e = pf.raw("ex", [gz], f"|- ( ph -> ( {EP(CZ)} -> {EP(GZT)} ) )")
c = pf.raw("con3d", [e], f"|- ( ph -> ( -. {EP(GZT)} -> -. {EP(CZ)} ) )")
pf.h = {k: k for k in CONU}
i1 = pf.raw("aprvinc1b", INC1B,
            f"|- ( ph -> ( -. {EP(Z)} -> -. {EP(GZT)} ) )")
pf.raw("syld", [i1, c], f"|- ( ph -> ( -. {EP(Z)} -> -. {EP(CZ)} ) )")
ALL.append(thm(
    "aprvconu", "con__unrefutable",
    "A consistent system does not refute its own consistency statement "
    "` ( ( B ` Z ) I Z ) ` , for an abstract provability operator "
    "satisfying the derivability conditions and the Kreisel condition, "
    "with double negation elimination.",
    CONU, [], f"( -. {EP(Z)} -> -. {EP(CZ)} )", pf.steps))

# Formalized second incompleteness theorem.
FINC2 = HBL + ["hz", "hg", "hg1", "hg2"]
pf = Pf(hyps=FINC2)
f1 = pf.add("aprvfloeb", [pf.h[k] for k in HBL + ["hg", "hz", "hg1", "hg2"]],
            ("e.", imp(bx(CON), BZ), "P"))
pf.im1(bx(CON), BZ, Z, f1)
ALL.append(thm(
    "aprvfinc2", None,
    "Formalized second incompleteness theorem for an abstract provability "
    "operator: the consistency statement ` ( ( B ` Z ) I Z ) ` provably "
    "implies that it is not itself provable.  Follows from ~ aprvfloeb .",
    FINC2, [], EP(imp(CON, imp(bx(CON), Z))), pf.steps))

# Rosser variant.
RQ = bx(Q, "R")
QZ = imp(Q, Z)
ROSU = ["hi", "hmp", "hr", "hz", "hq", "hq2", "hros"]
pf = Pf(ctx=f"( ph /\\ {EP(QZ)} )")
lift(pf, ROSU)
h = pf.add("simpr", [], ("e.", QZ, "P"))
ro = pf.inst("hros", ("->", ("e.", imp("x", Z), "P"),
                      ("e.", imp(bx("x", "R"), Z), "P")), [Q])
rz = pf.add("mpd", [h, ro], ("e.", imp(RQ, Z), "P"))
qp = pf.mp(imp(RQ, Z), Q, rz, pf.h["hq2"])
z = pf.mp(Q, Z, qp, h)
e = pf.raw("ex", [z], f"|- ( ph -> ( {EP(QZ)} -> {EP(Z)} ) )")
pf.raw("con3d", [e], f"|- ( ph -> ( -. {EP(Z)} -> -. {EP(QZ)} ) )")
ALL.append(thm(
    "aprvrosu", "unrefutable__rosser",
    "Rosser's variant of the first incompleteness theorem, refutation "
    "half: if the operator ` R ` satisfies the Rosser condition and ` Q ` "
    "is a fixed point of ` ( ( R ` Q ) I Z ) ` (only one direction is "
    "used), then a consistent system does not refute ` Q ` .  No "
    "double negation elimination or Kreisel condition is needed.",
    ROSU, [], f"( -. {EP(Z)} -> -. {EP(QZ)} )", pf.steps))

ROSI = ["hi", "hmp", "hr", "hr1", "hz", "hq", "hq1", "hq2", "hros"]
pf = Pf(hyps=ROSI)
u1 = pf.raw("aprvinc1", ["hi", "hmp", "hr", "hr1", "hz", "hq", "hq1"],
            f"|- ( ph -> ( -. {EP(Z)} -> -. {EP(Q)} ) )")
u2 = pf.raw("aprvrosu", ROSU, f"|- ( ph -> ( -. {EP(Z)} -> -. {EP(QZ)} ) )")
pf.raw("jcad", [u1, u2], f"|- ( ph -> ( -. {EP(Z)} -> ( -. {EP(Q)} /\\ "
       f"-. {EP(QZ)} ) ) )")
ALL.append(thm(
    "aprvrosi", "rosser__independent",
    "Rosser's form of the first incompleteness theorem for an abstract "
    "operator ` R ` satisfying D1 and the Rosser condition: in a "
    "consistent system the fixed point ` Q ` of ` ( ( R ` Q ) I Z ) ` is "
    "neither provable nor refutable.  See ~ aprvinc1 and ~ aprvrosu .",
    ROSI, [], f"( -. {EP(Z)} -> ( -. {EP(Q)} /\\ -. {EP(QZ)} ) )",
    pf.steps))

ROSC = HIL + ["hz", "hros"]
pf = Pf(hyps=ROSC)
i1 = pf.ident(Z)
ro = pf.inst("hros", ("->", ("e.", imp("x", Z), "P"),
                      ("e.", imp(bx("x", "R"), Z), "P")), [Z])
pf.add("mpd", [i1, ro], ("e.", imp(bx(Z, "R"), Z), "P"))
ALL.append(thm(
    "aprvroscon", "kreisel__remark",
    "Kreisel's remark: an operator ` R ` satisfying the Rosser condition "
    "proves its own consistency statement ` ( ( R ` Z ) I Z ) ` , so "
    "Rosser provability cannot satisfy all derivability conditions by "
    "~ aprvinc2 .",
    ROSC, [], EP(imp(bx(Z, "R"), Z)), pf.steps))
