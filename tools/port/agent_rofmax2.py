"""Maximum, minimum and absolute value of real numbers, third pass."""
AUTHOR = "opus"
MGABS = "Mathlib.Algebra.Order.Group.Unbundled.Abs"
MABS = "Mathlib.Algebra.Order.Group.Abs"
MMIN = "Mathlib.Order.MinMax"
MLIN = "Mathlib.Order.Defs.LinearOrder"

MAX = "if ( A <_ B , B , A )"
MIN = "if ( A <_ B , A , B )"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


A1 = [("a", h("A"))]
AB = A1 + [("b", h("B"))]
ABC = AB + [("c", h("C"))]
ABCD = ABC + [("d", h("D"))]


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


def ctx(cond, name, hyp, stmt):
    """Returns an ` adantr ` step in the context of a case split."""
    return (name, "adantr", hyp, f"|- ( ( ph /\\ {cond} ) -> {stmt} )")


def bound(name, lab, x, y, hx, hy, stmt, pre="ph"):
    """Returns steps applying a closed two-variable bound in deduction form."""
    return [
        (name + "i", lab, "", f"|- ( ( {x} e. RR /\\ {y} e. RR ) -> {stmt} )"),
        (name, "syl2anc", f"{hx} {hy} {name}i"),
    ]


def mx(x, y):
    """Renders the maximum of two reals."""
    return f"if ( {r(x)} <_ {r(y)} , {r(y)} , {r(x)} )"


def r(e):
    """Renders a tree of maxima whose leaves are strings."""
    return e if isinstance(e, str) else mx(e[0], e[1])


def leaves(e):
    """Returns the leaves of a tree of maxima."""
    return [e] if isinstance(e, str) else leaves(e[0]) + leaves(e[1])


class Lub:
    """Proves equalities of trees of maxima as least upper bounds."""

    def __init__(self, hyps):
        self.steps = []
        self.cls = {name.upper(): name for name, _ in hyps}
        self.n = 0

    def fresh(self):
        """Returns an unused step name."""
        self.n += 1
        return f"z{self.n}"

    def cl(self, e):
        """Returns the step proving that a tree is real."""
        if e not in self.cls:
            n = self.fresh()
            self.steps.append(
                (n, "ifcld", f"{self.cl(e[1])} {self.cl(e[0])}",
                 f"|- ( ph -> {r(e)} e. RR )"))
            self.cls[e] = n
        return self.cls[e]

    def leaf(self, x, t):
        """Returns the step proving ` x <_ t ` for a leaf ` x ` of ` t `."""
        if t == x:
            n = self.fresh()
            self.steps.append((n, "leidd", self.cl(x)))
            return n
        side, lab = (t[0], "max1") if x in leaves(t[0]) else (t[1], "max2")
        n = self.fresh()
        stmt = f"{r(side)} <_ {r(t)}"
        self.steps += bound(
            n, lab, r(t[0]), r(t[1]), self.cl(t[0]), self.cl(t[1]), stmt)
        if side == x:
            return n
        m = self.leaf(x, side)
        k = self.fresh()
        self.steps.append(
            (k, "letrd", f"{self.cl(x)} {self.cl(side)} {self.cl(t)} {m} {n}"))
        return k

    def le(self, s, t):
        """Returns the step proving ` s <_ t `."""
        if isinstance(s, str):
            return self.leaf(s, t)
        p, q = self.le(s[0], t), self.le(s[1], t)
        n = self.fresh()
        x, y, z = r(s[0]), r(s[1]), r(t)
        self.steps += [
            (n + "i", "maxle", "",
             f"|- ( ( {x} e. RR /\\ {y} e. RR /\\ {z} e. RR ) -> "
             f"( {r(s)} <_ {z} <-> ( {x} <_ {z} /\\ {y} <_ {z} ) ) )"),
            (n + "j", "syl3anc",
             f"{self.cl(s[0])} {self.cl(s[1])} {self.cl(t)} {n}i"),
            (n, "mpbir2and", f"{p} {q} {n}j"),
        ]
        return n

    def eq(self, s, t):
        """Returns the steps proving ` s = t `."""
        p, q = self.le(s, t), self.le(t, s)
        self.steps += [
            ("w1", "letri3d", f"{self.cl(s)} {self.cl(t)}"),
            ("w2", "mpbir2and", f"{p} {q} w1"),
        ]
        return self.steps


def lubthm(label, lean, module, text, s, t):
    """Returns an equality of two trees of maxima over ` A ` , ` B ` , ` C `."""
    return thm(
        label, lean, module, text, ABC, f"|- ( ph -> {r(s)} = {r(t)} )",
        Lub(ABC).eq(s, t),
    )


maxassd = lubthm(
    "maxassd", "max__assoc", MLIN,
    "The maximum of reals is associative.  Compare ~ maxcomd .",
    (("A", "B"), "C"), ("A", ("B", "C")),
)

max12d = lubthm(
    "max12d", "max__left__comm", MLIN,
    "Swap the first two arguments of a nested maximum of reals.  Compare "
    "~ maxassd and ~ un12 .",
    ("A", ("B", "C")), ("B", ("A", "C")),
)

YMX = "if ( C <_ D , D , C )"
lt2maxd = thm(
    "lt2maxd", "max__lt__max", MMIN,
    "The maximum is strictly monotone in both arguments together.  Compare "
    "~ le2maxd .",
    ABCD + [("h1", "|- ( ph -> A < C )"), ("h2", "|- ( ph -> B < D )")],
    f"|- ( ph -> {MAX} < {YMX} )",
    [("y", "ifcld", "d c", f"|- ( ph -> {YMX} e. RR )")]
    + bound("u1", "max1", "C", "D", "c", "d", f"C <_ {YMX}")
    + [("u2", "ltletrd", "a c y h1 u1")]
    + bound("v1", "max2", "C", "D", "c", "d", f"D <_ {YMX}")
    + [
        ("v2", "ltletrd", "b d y h2 v1"),
        ("wi", "maxlt", "", f"|- ( ( A e. RR /\\ B e. RR /\\ {YMX} e. RR ) "
         f"-> ( {MAX} < {YMX} <-> ( A < {YMX} /\\ B < {YMX} ) ) )"),
        ("w", "syl3anc", "a b y wi"),
        ("s", "mpbir2and", "u2 v2 w"),
    ],
)

negabsled = thm(
    "negabsled", "neg__abs__le", MGABS,
    "The negative of the absolute value of a real is at most the real.  "
    "Compare ~ leabsd .",
    A1,
    "|- ( ph -> -u ( abs ` A ) <_ A )",
    [
        ("ac", "recnd", "a"),
        ("r", "abscld", "ac"),
        ("s1", "absled", "a r"),
        ("s2", "leidd", "r"),
        ("s3", "mpbid", "s2 s1"),
        ("s4", "simpld", "s3"),
    ],
)

abseqd = thm(
    "abseqd", "abs__eq", MABS,
    "The absolute value of a real equals a nonnegative real ` B ` exactly "
    "when the real is ` B ` or ` -u B ` .  Compare ~ abseqabsd .",
    AB + [("h", "|- ( ph -> 0 <_ B )")],
    "|- ( ph -> ( ( abs ` A ) = B <-> ( A = B \\/ A = -u B ) ) )",
    [
        ("t1", "absidd", "b h"),
        ("t2", "eqeq2d", "t1",
         "|- ( ph -> ( ( abs ` A ) = ( abs ` B ) <-> ( abs ` A ) = B ) )"),
        ("t3", "abseqabsd", "a b"),
        ("t4", "bitr3d", "t2 t3"),
    ],
)

absnidbd = thm(
    "absnidbd", "abs__eq__neg__self", MABS,
    "The absolute value of a real is its negative exactly when the real is "
    "nonpositive.  Compare ~ absidbd and ~ absnidd .",
    A1,
    "|- ( ph -> ( ( abs ` A ) = -u A <-> A <_ 0 ) )",
    [
        ("ac", "recnd", "a"),
        ("am", "renegcld", "a"),
        ("s2", "absidbd", "am"),
        ("s3", "absnegd", "ac"),
        ("s4", "eqeq1d", "s3", "|- ( ph -> ( ( abs ` -u A ) = -u A <-> "
         "( abs ` A ) = -u A ) )"),
        ("s5", "bitr3d", "s4 s2"),
        ("s6", "le0neg1d", "a"),
        ("s7", "bitr4d", "s5 s6"),
    ],
)

MA = "if ( ( abs ` A ) <_ ( abs ` C ) , ( abs ` C ) , ( abs ` A ) )"
absle2maxd = thm(
    "absle2maxd", "abs__le__max__abs__abs", MABS,
    "The absolute value of a real between two others is at most the larger "
    "of their absolute values.  Compare ~ absmax2difled .",
    ABC + [("h1", "|- ( ph -> A <_ B )"), ("h2", "|- ( ph -> B <_ C )")],
    f"|- ( ph -> ( abs ` B ) <_ {MA} )",
    [
        ("ac", "recnd", "a"),
        ("cc", "recnd", "c"),
        ("ra", "abscld", "ac"),
        ("rc", "abscld", "cc"),
        ("m", "ifcld", "rc ra", f"|- ( ph -> {MA} e. RR )"),
    ]
    + bound("p1", "max2", "( abs ` A )", "( abs ` C )", "ra", "rc",
            f"( abs ` C ) <_ {MA}")
    + bound("p2", "max1", "( abs ` A )", "( abs ` C )", "ra", "rc",
            f"( abs ` A ) <_ {MA}")
    + [
        ("q1", "leabsd", "c"),
        ("q2", "letrd", "b c rc h2 q1"),
        ("q3", "letrd", "b rc m q2 p1"),
        ("r1", "negabsled", "a"),
        ("r2", "lenegd", "ra m"),
        ("r3", "mpbid", "p2 r2"),
        ("mn", "renegcld", "m"),
        ("an", "renegcld", "ra"),
        ("r4", "letrd", "mn an a r3 r1"),
        ("r5", "letrd", "mn a b r4 h1"),
        ("s1", "absled", "b m"),
        ("s", "mpbir2and", "r5 q3 s1"),
    ],
)

MNEG = "if ( A <_ -u A , -u A , A )"
absmaxnegd = thm(
    "absmaxnegd", "abs__eq__max__neg", MGABS,
    "The absolute value of a real is the maximum of the real and its "
    "negative.  Compare ~ reabsifnpos .",
    A1,
    f"|- ( ph -> ( abs ` A ) = {MNEG} )",
    [
        ("ac", "recnd", "a"),
        ("am", "renegcld", "a"),
        ("r", "abscld", "ac"),
        ("m", "ifcld", "am a", f"|- ( ph -> {MNEG} e. RR )"),
    ]
    + bound("u1", "max1", "A", "-u A", "a", "am", f"A <_ {MNEG}")
    + bound("u2", "max2", "A", "-u A", "a", "am", f"-u A <_ {MNEG}")
    + [
        ("u3", "lenegcon1d", "a m u2"),
        ("u4", "absled", "a m"),
        ("u5", "mpbir2and", "u3 u1 u4"),
        ("v1", "leabsd", "a"),
        ("v2", "negabsled", "a"),
        ("v3", "lenegcon1d", "r a v2"),
        ("v4i", "maxle", "", "|- ( ( A e. RR /\\ -u A e. RR /\\ "
         f"( abs ` A ) e. RR ) -> ( {MNEG} <_ ( abs ` A ) <-> "
         "( A <_ ( abs ` A ) /\\ -u A <_ ( abs ` A ) ) ) )"),
        ("v4", "syl3anc", "a am r v4i"),
        ("v5", "mpbir2and", "v1 v3 v4"),
        ("w", "letri3d", "r m"),
        ("s", "mpbir2and", "u5 v5 w"),
    ],
)

EQM = f"{MAX} = A"
maxeq1bd = thm(
    "maxeq1bd", "max__eq__left__iff", MMIN,
    "The maximum of two reals is the first exactly when the second is at "
    "most the first.  Compare ~ xrmaxeq .",
    AB,
    f"|- ( ph -> ( {EQM} <-> B <_ A ) )",
    [
        ("r1", "simpr", "", f"|- ( ( ph /\\ {EQM} ) -> {EQM} )"),
        ctx(EQM, "at", "a", "A e. RR"),
        ctx(EQM, "bt", "b", "B e. RR"),
    ]
    + bound("r2", "max2", "A", "B", "at", "bt", f"B <_ {MAX}")
    + [
        ("r3", "breqtrd", "r2 r1"),
        ("r4", "ex", "r3"),
        ("l1", "simpr", "", "|- ( ( ph /\\ B <_ A ) -> B <_ A )"),
        ctx("B <_ A", "la", "a", "A e. RR"),
        ctx("B <_ A", "lb", "b", "B e. RR"),
        ("ax", "rexrd", "la"),
        ("bx", "rexrd", "lb"),
        ("l2", "xrmaxeq", "", "|- ( ( A e. RR* /\\ B e. RR* /\\ B <_ A ) "
         f"-> {MAX} = A )"),
        ("l3", "syl3anc", "ax bx l1 l2"),
        ("l4", "ex", "l3"),
        ("s", "impbid", "r4 l4"),
    ],
)

EQN = f"{MIN} = A"
mineq1bd = thm(
    "mineq1bd", "min__eq__left__iff", MMIN,
    "The minimum of two reals is the first exactly when the first is at "
    "most the second.  Compare ~ maxeq1bd .",
    AB,
    f"|- ( ph -> ( {EQN} <-> A <_ B ) )",
    [
        ("r1", "simpr", "", f"|- ( ( ph /\\ {EQN} ) -> {EQN} )"),
        ctx(EQN, "at", "a", "A e. RR"),
        ctx(EQN, "bt", "b", "B e. RR"),
    ]
    + bound("r2", "min2", "A", "B", "at", "bt", f"{MIN} <_ B")
    + [
        ("r3", "eqbrtrrd", "r1 r2"),
        ("r4", "ex", "r3"),
        ("l1", "simpr", "", "|- ( ( ph /\\ A <_ B ) -> A <_ B )"),
        ("l2", "iftrued", "l1", f"|- ( ( ph /\\ A <_ B ) -> {EQN} )"),
        ("l3", "ex", "l2"),
        ("s", "impbid", "r4 l3"),
    ],
)

minlemaxd = thm(
    "minlemaxd", "min__le__max", MMIN,
    "The minimum of two reals is at most their maximum.  Compare ~ min1 "
    "and ~ max1 .",
    AB,
    f"|- ( ph -> {MIN} <_ {MAX} )",
    [
        ("x", "ifcld", "a b", f"|- ( ph -> {MIN} e. RR )"),
        ("y", "ifcld", "b a", f"|- ( ph -> {MAX} e. RR )"),
    ]
    + bound("u", "min1", "A", "B", "a", "b", f"{MIN} <_ A")
    + bound("v", "max1", "A", "B", "a", "b", f"A <_ {MAX}")
    + [("s", "letrd", "x a y u v")],
)

NBC = "if ( B <_ C , B , C )"
PAB = "if ( A <_ B , B , A )"
QAC = "if ( A <_ C , C , A )"
LHS = f"if ( A <_ {NBC} , {NBC} , A )"
RHS = f"if ( {PAB} <_ {QAC} , {PAB} , {QAC} )"
T = "B <_ C"
F = "-. B <_ C"
maxmindid = thm(
    "maxmindid", "max__min__distrib__left", MMIN,
    "The maximum distributes over the minimum.  Compare ~ le2maxd .",
    ABC,
    f"|- ( ph -> {LHS} = {RHS} )",
    [
        ("t1", "simpr", "", f"|- ( ( ph /\\ {T} ) -> {T} )"),
        ctx(T, "at", "a", "A e. RR"),
        ctx(T, "bt", "b", "B e. RR"),
        ctx(T, "ct", "c", "C e. RR"),
        ("t2", "iftrued", "t1", f"|- ( ( ph /\\ {T} ) -> {NBC} = B )"),
        ("t3", "breq2d", "t2",
         f"|- ( ( ph /\\ {T} ) -> ( A <_ {NBC} <-> A <_ B ) )"),
        ("ta", "eqidd", "", f"|- ( ( ph /\\ {T} ) -> A = A )"),
        ("t4", "ifbieq12d", "t3 t2 ta"),
        ("t5", "leidd", "at"),
        ("t6", "le2maxd", "at bt at ct t5 t1"),
        ("t7", "iftrued", "t6", f"|- ( ( ph /\\ {T} ) -> {RHS} = {PAB} )"),
        ("t8", "eqtr4d", "t4 t7"),
        ("f1", "simpr", "", f"|- ( ( ph /\\ {F} ) -> {F} )"),
        ctx(F, "af", "a", "A e. RR"),
        ctx(F, "bf", "b", "B e. RR"),
        ctx(F, "cf", "c", "C e. RR"),
        ("f2", "iffalsed", "f1", f"|- ( ( ph /\\ {F} ) -> {NBC} = C )"),
        ("f3", "breq2d", "f2",
         f"|- ( ( ph /\\ {F} ) -> ( A <_ {NBC} <-> A <_ C ) )"),
        ("fa", "eqidd", "", f"|- ( ( ph /\\ {F} ) -> A = A )"),
        ("f4", "ifbieq12d", "f3 f2 fa"),
        ("f5", "ltnled", "cf bf"),
        ("f6", "mpbird", "f1 f5"),
        ("f7", "ltled", "cf bf f6"),
        ("f8", "leidd", "af"),
        ("f9", "le2maxd", "af cf af bf f8 f7"),
        ("p", "ifcld", "bf af", f"|- ( ( ph /\\ {F} ) -> {PAB} e. RR )"),
        ("q", "ifcld", "cf af", f"|- ( ( ph /\\ {F} ) -> {QAC} e. RR )"),
        ("px", "rexrd", "p"),
        ("qx", "rexrd", "q"),
        ("g1", "xrmineq", "", f"|- ( ( {PAB} e. RR* /\\ {QAC} e. RR* /\\ "
         f"{QAC} <_ {PAB} ) -> {RHS} = {QAC} )"),
        ("g2", "syl3anc", "px qx f9 g1"),
        ("g3", "eqtr4d", "f4 g2"),
        ("s", "pm2.61dan", "t8 g3"),
    ],
)

ALL = [
    maxassd, max12d, lt2maxd, negabsled, abseqd, absnidbd, absle2maxd,
    absmaxnegd, maxeq1bd, mineq1bd, minlemaxd, maxmindid,
]
