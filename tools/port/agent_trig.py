"""Algebraic identities for sine, cosine and tangent: squares in terms of
each other, the double angle in squares, tangent squared against cosine
squared, zeros of the sine through the cosine, and two real facts."""
AUTHOR = "opus"
MTRIG = "Mathlib.Analysis.Complex.Trigonometric"
MBASIC = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"
MBOUNDS = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds"

CC = "( A e. CC -> A e. CC )"
TC = "( A e. CC /\\ ( cos ` A ) =/= 0 )"
S = "( sin ` A )"
C = "( cos ` A )"
T = "( tan ` A )"
S2 = f"( {S} ^ 2 )"
C2 = f"( {C} ^ 2 )"
T2 = f"( {T} ^ 2 )"
P = f"( 1 + {T2} )"


def thm(label, lean, text, concl, steps, module=MTRIG):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


def ctx(ph):
    """Steps giving ` A e. CC ` , sine, cosine and their squares under ph."""
    if ph == "A e. CC":
        first = [("a", "id", "", f"|- ( A e. CC -> A e. CC )")]
    else:
        first = [("a", "simpl", "", f"|- ( {ph} -> A e. CC )")]
    return first + [
        ("s", "sincld", "a"),
        ("c", "coscld", "a"),
        ("s2", "sqcld", "s"),
        ("c2", "sqcld", "c"),
        ("one", "1cnd", "", f"|- ( {ph} -> 1 e. CC )"),
        ("e0", "sincossq", "", f"|- ( A e. CC -> ( {S2} + {C2} ) = 1 )"),
        ("e", "syl", "a e0"),
    ]


sinsqcos = thm(
    "sinsqcos", "Complex.sin__sq",
    "The square of the sine is 1 minus the square of the cosine.  A "
    "rearrangement of ~ sincossq .",
    f"|- ( A e. CC -> {S2} = ( 1 - {C2} ) )",
    ctx("A e. CC") + [
        ("b", "subadd2d", "one c2 s2"),
        ("f", "mpbird", "e b"),
        ("r", "eqcomd", "f"),
    ],
)

cossqsin = thm(
    "cossqsin", "Complex.cos__sq'",
    "The square of the cosine is 1 minus the square of the sine.  A "
    "rearrangement of ~ sincossq .",
    f"|- ( A e. CC -> {C2} = ( 1 - {S2} ) )",
    ctx("A e. CC") + [
        ("b", "subaddd", "one s2 c2"),
        ("f", "mpbird", "e b"),
        ("r", "eqcomd", "f"),
    ],
)

cos2tsincos = thm(
    "cos2tsincos", "Complex.cos__two__mul'",
    "Double-angle formula for cosine as a difference of squares.  Compare "
    "~ cos2t and ~ cos2tsin .",
    f"|- ( A e. CC -> ( cos ` ( 2 x. A ) ) = ( {C2} - {S2} ) )",
    ctx("A e. CC") + [
        ("t", "2timesd", "a"),
        ("f", "fveq2d", "t", "|- ( A e. CC -> ( cos ` ( 2 x. A ) ) = "
         "( cos ` ( A + A ) ) )"),
        ("g0", "cosadd", "", f"|- ( ( A e. CC /\\ A e. CC ) -> "
         f"( cos ` ( A + A ) ) = ( ( {C} x. {C} ) - ( {S} x. {S} ) ) )"),
        ("g", "syl2anc", "a a g0"),
        ("qc", "sqvald", "c"),
        ("qs", "sqvald", "s"),
        ("h", "oveq12d", "qc qs", f"|- ( A e. CC -> ( {C2} - {S2} ) = "
         f"( ( {C} x. {C} ) - ( {S} x. {S} ) ) )"),
        ("i", "eqtrd", "f g"),
        ("r", "eqtr4d", "i h"),
    ],
)

C2T = "( cos ` ( 2 x. A ) )"
TC2 = f"( 2 x. {C2} )"
cossqcos2t = thm(
    "cossqcos2t", "Complex.cos__sq",
    "The square of the cosine through the cosine of the double angle.  A "
    "rearrangement of ~ cos2t .",
    f"|- ( A e. CC -> {C2} = ( ( 1 / 2 ) + ( {C2T} / 2 ) ) )",
    ctx("A e. CC") + [
        ("two", "2cnd", "", "|- ( A e. CC -> 2 e. CC )"),
        ("tn0", "2ne0", ""),
        ("tn", "a1i", "tn0", "|- ( A e. CC -> 2 =/= 0 )"),
        ("tc", "mulcld", "two c2"),
        ("ta", "mulcld", "two a"),
        ("x0", "coscld", "ta"),
        ("e1", "cos2t", "", f"|- ( A e. CC -> {C2T} = ( {TC2} - 1 ) )"),
        ("e2", "oveq2d", "e1", f"|- ( A e. CC -> ( 1 + {C2T} ) = "
         f"( 1 + ( {TC2} - 1 ) ) )"),
        ("e3", "pncan3d", "one tc"),
        ("e4", "eqtrd", "e2 e3"),
        ("e5", "oveq1d", "e4", f"|- ( A e. CC -> ( ( 1 + {C2T} ) / 2 ) = "
         f"( {TC2} / 2 ) )"),
        ("e6", "divcan3d", "c2 two tn"),
        ("e7", "eqtrd", "e5 e6"),
        ("e8", "divdird", "one x0 two tn"),
        ("r", "eqtr3d", "e7 e8"),
    ],
)


def abssq(label, lean, text, fn, other, eq):
    """` ( abs ` ( fn ` A ) ) ` as a square root through ` eq ` ."""
    F = f"( {fn} ` A )"
    O = f"( {other} ` A )"
    return thm(
        label, lean, text,
        f"|- ( A e. RR -> ( abs ` {F} ) = "
        f"( sqrt ` ( 1 - ( {O} ^ 2 ) ) ) )",
        [
            ("a", "id", "", "|- ( A e. RR -> A e. RR )"),
            ("f", "re" + fn + "cld", "a"),
            ("b", "absred", "f"),
            ("c", "recnd", "a"),
            ("q0", eq, "", f"|- ( A e. CC -> ( {F} ^ 2 ) = "
             f"( 1 - ( {O} ^ 2 ) ) )"),
            ("q", "syl", "c q0"),
            ("g", "fveq2d", "q", f"|- ( A e. RR -> ( sqrt ` ( {F} ^ 2 ) ) "
             f"= ( sqrt ` ( 1 - ( {O} ^ 2 ) ) ) )"),
            ("r", "eqtrd", "b g"),
        ],
        module=MTRIG,
    )


abssinsqrt = abssq(
    "abssinsqrt", "Real.abs__sin__eq__sqrt__one__sub__cos__sq",
    "The absolute value of the sine of a real is the square root of 1 minus "
    "the square of its cosine.  Compare ~ sinsqcos .",
    "sin", "cos", "sinsqcos",
)

abscossqrt = abssq(
    "abscossqrt", "Real.abs__cos__eq__sqrt__one__sub__sin__sq",
    "The absolute value of the cosine of a real is the square root of 1 "
    "minus the square of its sine.  Compare ~ cossqsin .",
    "cos", "sin", "cossqsin",
)

tanmulcos = thm(
    "tanmulcos", "Complex.tan__mul__cos",
    "The tangent times the cosine is the sine.  Compare ~ tanval .",
    f"|- ( {TC} -> ( {T} x. {C} ) = {S} )",
    [
        ("a", "simpl", "", f"|- ( {TC} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {TC} -> {C} =/= 0 )"),
        ("s", "sincld", "a"),
        ("c", "coscld", "a"),
        ("t", "tanval", "", f"|- ( {TC} -> {T} = ( {S} / {C} ) )"),
        ("m", "oveq1d", "t", f"|- ( {TC} -> ( {T} x. {C} ) = "
         f"( ( {S} / {C} ) x. {C} ) )"),
        ("d", "divcan1d", "s c n"),
        ("r", "eqtrd", "m d"),
    ],
)


def tanctx():
    """Common steps: ` ( ( 1 + t^2 ) x. c^2 ) = 1 ` and its parts."""
    return ctx(TC) + [
        ("n", "simpr", "", f"|- ( {TC} -> {C} =/= 0 )"),
        ("t", "tancld", "a n"),
        ("t2", "sqcld", "t"),
        ("p", "addcld", "one t2"),
        ("tm", "tanmulcos", "", f"|- ( {TC} -> ( {T} x. {C} ) = {S} )"),
        ("q", "sqmuld", "t c"),
        ("q2", "oveq1d", "tm", f"|- ( {TC} -> ( ( {T} x. {C} ) ^ 2 ) = "
         f"{S2} )"),
        ("q3", "eqtr3d", "q q2"),
    ]


tansq1pmulcos = thm(
    "tansq1pmulcos", "Complex.one__add__tan__sq__mul__cos__sq__eq__one",
    "1 plus the square of the tangent, times the square of the cosine, is "
    "1.  Compare ~ sincossq .",
    f"|- ( {TC} -> ( {P} x. {C2} ) = 1 )",
    tanctx() + [
        ("d", "adddird", "one t2 c2"),
        ("m1", "mullidd", "c2"),
        ("o", "oveq12d", "m1 q3", f"|- ( {TC} -> ( ( 1 x. {C2} ) + "
         f"( {T2} x. {C2} ) ) = ( {C2} + {S2} ) )"),
        ("ac", "addcomd", "c2 s2"),
        ("f1", "eqtrd", "d o"),
        ("f2", "eqtrd", "f1 ac"),
        ("r", "eqtrd", "f2 e"),
    ],
)


def recsteps():
    """Steps up to ` ( 1 / ( 1 + t^2 ) ) = c^2 ` and ` ( 1 + t^2 ) =/= 0 ` ."""
    return tanctx() + [
        ("m", "tansq1pmulcos", "", f"|- ( {TC} -> ( {P} x. {C2} ) = 1 )"),
        ("cn", "expne0d", "c n z2"),
        ("f1", "divmul3d", "one p c2 cn"),
        ("m2", "eqcomd", "m"),
        ("f2", "mpbird", "m2 f1"),
        ("f3", "oveq2d", "f2", f"|- ( {TC} -> ( 1 / ( 1 / {C2} ) ) = "
         f"( 1 / {P} ) )"),
        ("f4", "recrecd", "c2 cn"),
        ("rec", "eqtr3d", "f3 f4"),
        ("rn", "recne0d", "c2 cn"),
        ("pn", "eqnetrrd", "f2 rn"),
    ]


def z2():
    """` 2 e. ZZ ` under the tangent context."""
    return [
        ("z0", "2z", ""),
        ("z2", "a1i", "z0", f"|- ( {TC} -> 2 e. ZZ )"),
    ]


rec1ptansq = thm(
    "rec1ptansq", "Complex.inv__one__add__tan__sq",
    "The reciprocal of 1 plus the square of the tangent is the square of the "
    "cosine.  Compare ~ tansq1pmulcos .",
    f"|- ( {TC} -> ( 1 / {P} ) = {C2} )",
    z2() + recsteps()[:-2],
)

tansqdiv1p = thm(
    "tansqdiv1p", "Complex.tan__sq__div__one__add__tan__sq",
    "The square of the tangent divided by 1 plus the square of the tangent "
    "is the square of the sine.  Compare ~ rec1ptansq .",
    f"|- ( {TC} -> ( {T2} / {P} ) = {S2} )",
    z2() + recsteps() + [
        ("g1", "divrecd", "t2 p pn"),
        ("g2", "oveq2d", "rec", f"|- ( {TC} -> ( {T2} x. ( 1 / {P} ) ) = "
         f"( {T2} x. {C2} ) )"),
        ("g3", "eqtrd", "g1 g2"),
        ("r", "eqtrd", "g3 q3"),
    ],
)

sineq0cos = thm(
    "sineq0cos", "Complex.sin__eq__zero__iff__cos__eq",
    "The sine is zero iff the cosine is 1 or -1.  Compare ~ sinsqcos .",
    f"|- ( A e. CC -> ( {S} = 0 <-> ( {C} = 1 \\/ {C} = -u 1 ) ) )",
    ctx("A e. CC") + [
        ("b0", "sqeq0", "", f"|- ( {S} e. CC -> ( {S2} = 0 <-> {S} = 0 ) )"),
        ("b1", "syl", "s b0"),
        ("q", "sinsqcos", "", f"|- ( A e. CC -> {S2} = ( 1 - {C2} ) )"),
        ("b2", "eqeq1d", "q", f"|- ( A e. CC -> ( {S2} = 0 <-> "
         f"( 1 - {C2} ) = 0 ) )"),
        ("b3", "bitr3d", "b1 b2"),
        ("u0", "subeq0", "", f"|- ( ( 1 e. CC /\\ {C2} e. CC ) -> "
         f"( ( 1 - {C2} ) = 0 <-> 1 = {C2} ) )"),
        ("u", "syl2anc", "one c2 u0"),
        ("b4", "bitrd", "b3 u"),
        ("w", "eqcom", "", f"|- ( 1 = {C2} <-> {C2} = 1 )"),
        ("b5", "bitrdi", "b4 w"),
        ("v0", "sqeqor", "", f"|- ( ( {C} e. CC /\\ 1 e. CC ) -> "
         f"( {C2} = ( 1 ^ 2 ) <-> ( {C} = 1 \\/ {C} = -u 1 ) ) )"),
        ("v", "syl2anc", "c one v0"),
        ("k", "sq1", ""),
        ("k2", "eqeq2i", "k", f"|- ( {C2} = ( 1 ^ 2 ) <-> {C2} = 1 )"),
        ("v2", "bitr3id", "k2 v"),
        ("r", "bitrd", "b5 v2"),
    ],
    module=MBASIC,
)

xltsin = thm(
    "xltsin", "Real.lt__sin",
    "A negative real is less than its sine.  The reflection of ~ sinltx .",
    f"|- ( ( A e. RR /\\ A < 0 ) -> A < {S} )",
    [
        ("a", "simpl", "", "|- ( ( A e. RR /\\ A < 0 ) -> A e. RR )"),
        ("l", "simpr", "", "|- ( ( A e. RR /\\ A < 0 ) -> A < 0 )"),
        ("n", "renegcld", "a"),
        ("p1", "lt0neg1d", "a"),
        ("p", "mpbid", "l p1"),
        ("rp", "elrpd", "n p"),
        ("x0", "sinltx", "", "|- ( -u A e. RR+ -> ( sin ` -u A ) < -u A )"),
        ("x", "syl", "rp x0"),
        ("c", "recnd", "a"),
        ("g0", "sinneg", "", f"|- ( A e. CC -> ( sin ` -u A ) = -u {S} )"),
        ("g", "syl", "c g0"),
        ("y", "eqbrtrrd", "g x"),
        ("s", "resincld", "a"),
        ("b", "ltnegd", "a s"),
        ("r", "mpbird", "y b"),
    ],
    module=MBOUNDS,
)

cosabs = thm(
    "cosabs", "Real.cos__abs",
    "The cosine of the absolute value of a real is its cosine.  Compare "
    "~ cosneg .",
    f"|- ( A e. RR -> ( cos ` ( abs ` A ) ) = {C} )",
    [
        ("h1", "simpr", "", "|- ( ( A e. RR /\\ ( abs ` A ) = A ) -> "
         "( abs ` A ) = A )"),
        ("c1", "fveq2d", "h1", "|- ( ( A e. RR /\\ ( abs ` A ) = A ) -> "
         f"( cos ` ( abs ` A ) ) = {C} )"),
        ("h2", "simpr", "", "|- ( ( A e. RR /\\ ( abs ` A ) = -u A ) -> "
         "( abs ` A ) = -u A )"),
        ("c2", "fveq2d", "h2", "|- ( ( A e. RR /\\ ( abs ` A ) = -u A ) -> "
         "( cos ` ( abs ` A ) ) = ( cos ` -u A ) )"),
        ("a2", "simpl", "", "|- ( ( A e. RR /\\ ( abs ` A ) = -u A ) -> "
         "A e. RR )"),
        ("a3", "recnd", "a2"),
        ("g0", "cosneg", "", f"|- ( A e. CC -> ( cos ` -u A ) = {C} )"),
        ("g", "syl", "a3 g0"),
        ("c3", "eqtrd", "c2 g"),
        ("o", "absor", "", "|- ( A e. RR -> ( ( abs ` A ) = A \\/ "
         "( abs ` A ) = -u A ) )"),
        ("r", "mpjaodan", "c1 c3 o"),
    ],
)

ALL = [
    sinsqcos, cossqsin, cos2tsincos, cossqcos2t, abssinsqrt, abscossqrt,
    tanmulcos, tansq1pmulcos, rec1ptansq, tansqdiv1p, sineq0cos, xltsin,
    cosabs,
]
