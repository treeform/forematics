"""Quadratic discriminants: roots and sign conditions."""
AUTHOR = "opus"
MQD = "Mathlib.Algebra.QuadraticDiscriminant"

Q = "( ( A x. ( X ^ 2 ) ) + ( ( B x. X ) + C ) )"
D = "( ( B ^ 2 ) - ( 4 x. ( A x. C ) ) )"
Y = "( ( 2 x. A ) x. X )"
YB = f"( ( {Y} + B ) ^ 2 )"
F = "( 4 x. A )"
N0 = "( -u B / ( 2 x. A ) )"
DV = ["$d x A $.", "$d x B $.", "$d x C $.", "$d x ph $."]


def h(var, cls="CC"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


ABCX = [("a", h("A")), ("b", h("B")), ("c", h("C")), ("x", h("X"))]
AZBCX = [("a", h("A")), ("z", "|- ( ph -> A =/= 0 )"), ("b", h("B")),
         ("c", h("C")), ("x", h("X"))]


def thm(label, lean, text, hyps, concl, steps, dv=None):
    """Packs one theorem."""
    d = dict(
        label=label, lean=lean, module=MQD, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


def dclos(n, a, b, c):
    """Returns steps proving the discriminant is complex, last named n."""
    return [
        (n + "b2", "sqcld", b),
        (n + "4", "4cn", "", "|- 4 e. CC"),
        (n + "4d", "a1i", n + "4", "|- ( ph -> 4 e. CC )"),
        (n + "ac", "mulcld", f"{a} {c}"),
        (n + "s", "mulcld", f"{n}4d {n}ac"),
        (n, "subcld", f"{n}b2 {n}s"),
    ]


quadsqd = thm(
    "quadsqd", None,
    "Completing the square: the square of ` ( ( 2 x. A ) x. X ) + B ` is "
    "` 4 x. A ` times the quadratic plus its discriminant.  Compare "
    "~ quad2 .",
    ABCX,
    f"|- ( ph -> {YB} = ( ( {F} x. {Q} ) + {D} ) )",
    [
        ("two", "2cnd", "", "|- ( ph -> 2 e. CC )"),
        ("fi", "4cn", "", "|- 4 e. CC"),
        ("four", "a1i", "fi", "|- ( ph -> 4 e. CC )"),
        ("ta", "mulcld", "two a"),
        ("y", "mulcld", "ta x"),
        ("x2", "sqcld", "x"),
        ("fa", "mulcld", "four a"),
        ("p", "mulcld", "a x2"),
        ("bx", "mulcld", "b x"),
        ("rc", "addcld", "bx c"),
        ("ac", "mulcld", "a c"),
        ("s4", "mulcld", "four ac"),
        ("fp", "mulcld", "fa p"),
        ("fr", "mulcld", "fa bx"),
        ("u", "addcld", "fp fr"),
        ("b2", "sqcld", "b"),
        ("y1", "sqmuld", "ta x"),
        ("y2", "sqmuld", "two a"),
        ("y3i", "sq2", "", "|- ( 2 ^ 2 ) = 4"),
        ("y3j", "oveq1i", "y3i",
         "|- ( ( 2 ^ 2 ) x. ( A ^ 2 ) ) = ( 4 x. ( A ^ 2 ) )"),
        ("y3", "a1i", "y3j",
         "|- ( ph -> ( ( 2 ^ 2 ) x. ( A ^ 2 ) ) = ( 4 x. ( A ^ 2 ) ) )"),
        ("y4", "eqtrd", "y2 y3"),
        ("y5", "oveq1d", "y4",
         "|- ( ph -> ( ( ( 2 x. A ) ^ 2 ) x. ( X ^ 2 ) ) = "
         "( ( 4 x. ( A ^ 2 ) ) x. ( X ^ 2 ) ) )"),
        ("y6", "eqtrd", "y1 y5"),
        ("p1", "mulassd", "four a a"),
        ("p2", "sqvald", "a"),
        ("p3", "oveq2d", "p2",
         "|- ( ph -> ( 4 x. ( A ^ 2 ) ) = ( 4 x. ( A x. A ) ) )"),
        ("p4", "eqtr4d", "p1 p3"),
        ("p5", "mulassd", "fa a x2"),
        ("p6", "oveq1d", "p4",
         "|- ( ph -> ( ( ( 4 x. A ) x. A ) x. ( X ^ 2 ) ) = "
         "( ( 4 x. ( A ^ 2 ) ) x. ( X ^ 2 ) ) )"),
        ("p7", "eqtr3d", "p5 p6"),
        ("y7", "eqtr4d", "y6 p7"),
        ("r1", "mulassd", "ta x b"),
        ("r2", "mulcomd", "x b"),
        ("r3", "oveq2d", "r2",
         "|- ( ph -> ( ( 2 x. A ) x. ( X x. B ) ) = "
         "( ( 2 x. A ) x. ( B x. X ) ) )"),
        ("r4", "eqtrd", "r1 r3"),
        ("r5", "oveq2d", "r4",
         f"|- ( ph -> ( 2 x. ( {Y} x. B ) ) = "
         "( 2 x. ( ( 2 x. A ) x. ( B x. X ) ) ) )"),
        ("r6", "mulassd", "two ta bx"),
        ("r7", "mulassd", "two two a"),
        ("r8i", "2t2e4", "", "|- ( 2 x. 2 ) = 4"),
        ("r8j", "oveq1i", "r8i", "|- ( ( 2 x. 2 ) x. A ) = ( 4 x. A )"),
        ("r8", "a1i", "r8j", "|- ( ph -> ( ( 2 x. 2 ) x. A ) = ( 4 x. A ) )"),
        ("r9", "eqtr3d", "r7 r8"),
        ("r10", "oveq1d", "r9",
         "|- ( ph -> ( ( 2 x. ( 2 x. A ) ) x. ( B x. X ) ) = "
         "( ( 4 x. A ) x. ( B x. X ) ) )"),
        ("r11", "eqtr3d", "r6 r10"),
        ("r12", "eqtrd", "r5 r11"),
        ("l1", "binom2d", "y b"),
        ("l2", "oveq12d", "y7 r12",
         f"|- ( ph -> ( ( {Y} ^ 2 ) + ( 2 x. ( {Y} x. B ) ) ) = "
         f"( ( {F} x. ( A x. ( X ^ 2 ) ) ) + ( {F} x. ( B x. X ) ) ) )"),
        ("l3", "oveq1d", "l2",
         f"|- ( ph -> ( ( ( {Y} ^ 2 ) + ( 2 x. ( {Y} x. B ) ) ) + "
         f"( B ^ 2 ) ) = ( ( ( {F} x. ( A x. ( X ^ 2 ) ) ) + "
         f"( {F} x. ( B x. X ) ) ) + ( B ^ 2 ) ) )"),
        ("l4", "eqtrd", "l1 l3"),
        ("q1", "adddid", "fa p rc"),
        ("q2", "adddid", "fa bx c"),
        ("q3", "mulassd", "four a c"),
        ("q4", "oveq2d", "q3",
         f"|- ( ph -> ( ( {F} x. ( B x. X ) ) + ( {F} x. C ) ) = "
         f"( ( {F} x. ( B x. X ) ) + ( 4 x. ( A x. C ) ) ) )"),
        ("q5", "eqtrd", "q2 q4"),
        ("q6", "oveq2d", "q5",
         f"|- ( ph -> ( ( {F} x. ( A x. ( X ^ 2 ) ) ) + "
         f"( {F} x. ( ( B x. X ) + C ) ) ) = "
         f"( ( {F} x. ( A x. ( X ^ 2 ) ) ) + ( ( {F} x. ( B x. X ) ) + "
         "( 4 x. ( A x. C ) ) ) ) )"),
        ("q7", "eqtrd", "q1 q6"),
        ("q8", "addassd", "fp fr s4"),
        ("q9", "eqtr4d", "q7 q8"),
        ("q10", "oveq1d", "q9",
         f"|- ( ph -> ( ( {F} x. {Q} ) + {D} ) = "
         f"( ( ( ( {F} x. ( A x. ( X ^ 2 ) ) ) + ( {F} x. ( B x. X ) ) ) "
         f"+ ( 4 x. ( A x. C ) ) ) + {D} ) )"),
        ("q11", "ppncand", "u s4 b2"),
        ("q12", "eqtrd", "q10 q11"),
        ("f", "eqtr4d", "l4 q12"),
    ],
)

discrsqd = thm(
    "discrsqd", "discrim__eq__sq__of__quadratic__eq__zero",
    "If ` X ` is a root of a quadratic, the discriminant is the square of "
    "` ( ( 2 x. A ) x. X ) + B ` .  Compare ~ quadsqd .",
    ABCX + [("h", f"|- ( ph -> {Q} = 0 )")],
    f"|- ( ph -> {D} = {YB} )",
    [
        ("s1", "quadsqd", "a b c x"),
        ("fi", "4cn", "", "|- 4 e. CC"),
        ("four", "a1i", "fi", "|- ( ph -> 4 e. CC )"),
        ("fa", "mulcld", "four a"),
        ("s2", "oveq2d", "h", f"|- ( ph -> ( {F} x. {Q} ) = ( {F} x. 0 ) )"),
        ("s3", "mul01d", "fa"),
        ("s4", "eqtrd", "s2 s3"),
        ("s5", "oveq1d", "s4",
         f"|- ( ph -> ( ( {F} x. {Q} ) + {D} ) = ( 0 + {D} ) )"),
    ] + dclos("d", "a", "b", "c") + [
        ("s6", "addlidd", "d"),
        ("s7", "eqtrd", "s1 s5"),
        ("s8", "eqtrd", "s7 s6"),
        ("s9", "eqcomd", "s8"),
    ],
)

quaddiscrsqd = thm(
    "quaddiscrsqd", "quadratic__eq__zero__iff__discrim__eq__sq",
    "A complex number is a root of a quadratic exactly when the "
    "discriminant is the square of ` ( ( 2 x. A ) x. X ) + B ` .",
    AZBCX,
    f"|- ( ph -> ( {Q} = 0 <-> {D} = {YB} ) )",
    [
        ("fi", "4cn", "", "|- 4 e. CC"),
        ("four", "a1i", "fi", "|- ( ph -> 4 e. CC )"),
        ("fa", "mulcld", "four a"),
        ("f0i", "4ne0", "", "|- 4 =/= 0"),
        ("f0", "a1i", "f0i", "|- ( ph -> 4 =/= 0 )"),
        ("fz", "mulne0d", "four a f0 z"),
        ("x2", "sqcld", "x"),
        ("p", "mulcld", "a x2"),
        ("bx", "mulcld", "b x"),
        ("rc", "addcld", "bx c"),
        ("q", "addcld", "p rc"),
        ("z0", "0cnd", "", "|- ( ph -> 0 e. CC )"),
        ("fq", "mulcld", "fa q"),
    ] + dclos("d", "a", "b", "c") + [
        ("m1", "mulcand", "q z0 fa fz"),
        ("e1", "mul01d", "fa"),
        ("m2", "eqeq2d", "e1",
         f"|- ( ph -> ( ( {F} x. {Q} ) = ( {F} x. 0 ) <-> "
         f"( {F} x. {Q} ) = 0 ) )"),
        ("m3", "bitr3d", "m1 m2"),
        ("a1", "addcan2d", "fq z0 d"),
        ("e2", "addlidd", "d"),
        ("a2", "eqeq2d", "e2",
         f"|- ( ph -> ( ( ( {F} x. {Q} ) + {D} ) = ( 0 + {D} ) <-> "
         f"( ( {F} x. {Q} ) + {D} ) = {D} ) )"),
        ("a3", "bitr3d", "a1 a2"),
        ("s1", "quadsqd", "a b c x"),
        ("a4", "eqeq2d", "s1",
         f"|- ( ph -> ( {D} = {YB} <-> {D} = ( ( {F} x. {Q} ) + {D} ) ) )"),
        ("a5i", "eqcom", "",
         f"|- ( {D} = ( ( {F} x. {Q} ) + {D} ) <-> "
         f"( ( {F} x. {Q} ) + {D} ) = {D} )"),
        ("a5", "a1i", "a5i",
         f"|- ( ph -> ( {D} = ( ( {F} x. {Q} ) + {D} ) <-> "
         f"( ( {F} x. {Q} ) + {D} ) = {D} ) )"),
        ("b1", "bitrd", "m3 a3"),
        ("b2", "bitr4d", "b1 a5"),
        ("b3", "bitr4d", "b2 a4"),
    ],
)

C1 = f"( ph /\\ {Q} = 0 )"


def ctx(cond, name, hyp, stmt):
    """Returns an ` adantr ` step in the context of an extra assumption."""
    return (name, "adantr", hyp, f"|- ( {cond} -> {stmt} )")


quadneq0d = thm(
    "quadneq0d", "quadratic__ne__zero__of__discrim__ne__sq",
    "If the discriminant of a quadratic is not the square of any complex "
    "number, the quadratic has no root.",
    ABCX + [("h", f"|- ( ( ph /\\ y e. CC ) -> {D} =/= ( y ^ 2 ) )")],
    f"|- ( ph -> {Q} =/= 0 )",
    [
        ctx(C1, "a1", "a", "A e. CC"),
        ctx(C1, "b1", "b", "B e. CC"),
        ctx(C1, "c1", "c", "C e. CC"),
        ctx(C1, "x1", "x", "X e. CC"),
        ("h1", "simpr", "", f"|- ( {C1} -> {Q} = 0 )"),
        ("s1", "discrsqd", "a1 b1 c1 x1 h1"),
        ("s2", "ex", "s1"),
        ("s3", "necon3d", "s2"),
        ("r", "ralrimiva", "h", f"|- ( ph -> A. y e. CC {D} =/= ( y ^ 2 ) )"),
        ("u1", "oveq1", "", f"|- ( y = ( {Y} + B ) -> ( y ^ 2 ) = {YB} )"),
        ("u2", "neeq2d", "u1",
         f"|- ( y = ( {Y} + B ) -> ( {D} =/= ( y ^ 2 ) <-> {D} =/= {YB} ) )"),
        ("two", "2cnd", "", "|- ( ph -> 2 e. CC )"),
        ("ta", "mulcld", "two a"),
        ("y", "mulcld", "ta x"),
        ("yb", "addcld", "y b"),
        ("s4", "rspcdva", "u2 r yb"),
        ("s5", "mpd", "s4 s3"),
    ],
    ["$d y A $.", "$d y B $.", "$d y C $.", "$d y X $.", "$d y ph $."],
)

quaddiscr0d = thm(
    "quaddiscr0d", "quadratic__eq__zero__iff__of__discrim__eq__zero",
    "A quadratic with zero discriminant has the single root "
    "` -u B / ( 2 x. A ) ` .  Compare ~ quad2 .",
    AZBCX + [("h", f"|- ( ph -> {D} = 0 )")],
    f"|- ( ph -> ( {Q} = 0 <-> X = {N0} ) )",
    [
        ("z0", "0cnd", "", "|- ( ph -> 0 e. CC )"),
        ("e0i", "sq0", "", "|- ( 0 ^ 2 ) = 0"),
        ("e0", "a1i", "e0i", "|- ( ph -> ( 0 ^ 2 ) = 0 )"),
        ("e", "eqtr4d", "e0 h"),
        ("s1", "quad2", "a z b c x z0 e"),
        ("nb", "negcld", "b"),
        ("e1", "addridd", "nb"),
        ("e2", "oveq1d", "e1",
         f"|- ( ph -> ( ( -u B + 0 ) / ( 2 x. A ) ) = {N0} )"),
        ("e3", "eqeq2d", "e2",
         f"|- ( ph -> ( X = ( ( -u B + 0 ) / ( 2 x. A ) ) <-> X = {N0} ) )"),
        ("e4", "subid1d", "nb"),
        ("e5", "oveq1d", "e4",
         f"|- ( ph -> ( ( -u B - 0 ) / ( 2 x. A ) ) = {N0} )"),
        ("e6", "eqeq2d", "e5",
         f"|- ( ph -> ( X = ( ( -u B - 0 ) / ( 2 x. A ) ) <-> X = {N0} ) )"),
        ("o1", "orbi12d", "e3 e6"),
        ("o2i", "oridm", "", f"|- ( ( X = {N0} \\/ X = {N0} ) <-> X = {N0} )"),
        ("o2", "a1i", "o2i",
         f"|- ( ph -> ( ( X = {N0} \\/ X = {N0} ) <-> X = {N0} ) )"),
        ("s2", "bitrd", "s1 o1"),
        ("s3", "bitrd", "s2 o2"),
    ],
)

discrnegd = thm(
    "discrnegd", "discrim__neg",
    "Negating all coefficients of a quadratic does not change its "
    "discriminant.",
    [("a", h("A")), ("b", h("B")), ("c", h("C"))],
    f"|- ( ph -> ( ( -u B ^ 2 ) - ( 4 x. ( -u A x. -u C ) ) ) = {D} )",
    [
        ("e1", "sqnegd", "b"),
        ("e2", "mul2negd", "a c"),
        ("e3", "oveq2d", "e2",
         "|- ( ph -> ( 4 x. ( -u A x. -u C ) ) = ( 4 x. ( A x. C ) ) )"),
        ("e4", "oveq12d", "e1 e3",
         f"|- ( ph -> ( ( -u B ^ 2 ) - ( 4 x. ( -u A x. -u C ) ) ) = {D} )"),
    ],
)

QX = "( ( ( A x. ( x ^ 2 ) ) + ( B x. x ) ) + C )"
NQX = "( ( ( -u A x. ( x ^ 2 ) ) + ( -u B x. x ) ) + -u C )"
CX = "( ph /\\ x e. RR )"


def negq(rel, flip):
    """Returns steps in context ` CX ` from ` QX rel 0 ` to
    ` 0 rel NQX ` (named k3), using hypothesis h and the lemma flip."""
    return [
        ctx(CX, "a1", "a", "A e. RR"),
        ctx(CX, "b1", "b", "B e. RR"),
        ctx(CX, "c1", "c", "C e. RR"),
        ("x1", "simpr", "", f"|- ( {CX} -> x e. RR )"),
        ("x2", "resqcld", "x1"),
        ("p", "remulcld", "a1 x2"),
        ("r", "remulcld", "b1 x1"),
        ("pr", "readdcld", "p r"),
        ("qx", "readdcld", "pr c1"),
        ("k1", flip, "qx"),
        ("k2", "mpbid", "h k1"),
        ("ac", "recnd", "a1"),
        ("bc", "recnd", "b1"),
        ("cc", "recnd", "c1"),
        ("xc", "recnd", "x1"),
        ("x2c", "recnd", "x2"),
        ("pc", "recnd", "p"),
        ("rc", "recnd", "r"),
        ("prc", "recnd", "pr"),
        ("n1", "negdid", "prc cc"),
        ("n2", "negdid", "pc rc"),
        ("n3", "mulneg1d", "ac x2c"),
        ("n4", "mulneg1d", "bc xc"),
        ("n5", "oveq12d", "n3 n4",
         f"|- ( {CX} -> ( ( -u A x. ( x ^ 2 ) ) + ( -u B x. x ) ) = "
         "( -u ( A x. ( x ^ 2 ) ) + -u ( B x. x ) ) )"),
        ("n6", "eqtr4d", "n2 n5"),
        ("n7", "oveq1d", "n6",
         f"|- ( {CX} -> ( -u ( ( A x. ( x ^ 2 ) ) + ( B x. x ) ) + -u C ) "
         f"= {NQX} )"),
        ("n8", "eqtrd", "n1 n7"),
        ("k3", "breqtrd", "k2 n8"),
    ]


discrle0negd = thm(
    "discrle0negd", "discrim__le__zero__of__nonpos",
    "If a real quadratic is nowhere positive, its discriminant is "
    "nonpositive.  Compare ~ discr .",
    [("a", h("A", "RR")), ("b", h("B", "RR")), ("c", h("C", "RR")),
     ("h", f"|- ( {CX} -> {QX} <_ 0 )")],
    f"|- ( ph -> {D} <_ 0 )",
    negq("<_", "le0neg1d") + [
        ("na", "renegcld", "a"),
        ("nb", "renegcld", "b"),
        ("nc", "renegcld", "c"),
        ("s1", "discr", "na nb nc k3"),
        ("ar", "recnd", "a"),
        ("br", "recnd", "b"),
        ("cr", "recnd", "c"),
        ("s2", "discrnegd", "ar br cr"),
        ("s3", "eqbrtrrd", "s2 s1"),
    ],
    DV,
)

ALL = [
    quadsqd, discrsqd, quaddiscrsqd, quadneq0d, quaddiscr0d, discrnegd,
    discrle0negd,
]
