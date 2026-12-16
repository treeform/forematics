"""Sine and cosine without pi: squares at most 1, the square of the sine
through the double angle, zeros of the cosine through the sine, and the
sine against its argument on either side of 0."""
AUTHOR = "opus"
MTRIG = "Mathlib.Analysis.Complex.Trigonometric"
MBASIC = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"
MBOUNDS = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds"

S = "( sin ` A )"
C = "( cos ` A )"
S2 = f"( {S} ^ 2 )"
C2 = f"( {C} ^ 2 )"


def thm(label, lean, text, concl, steps, module=MTRIG):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


def sqle1(label, lean, text, fn, other, eq):
    """` ( ( fn ` A ) ^ 2 ) <_ 1 ` for a real ` A ` through ` eq ` ."""
    F2 = f"( ( {fn} ` A ) ^ 2 )"
    O2 = f"( ( {other} ` A ) ^ 2 )"
    return thm(
        label, lean, text,
        f"|- ( A e. RR -> {F2} <_ 1 )",
        [
            ("a", "id", "", "|- ( A e. RR -> A e. RR )"),
            ("c", "recnd", "a"),
            ("q0", eq, "", f"|- ( A e. CC -> {F2} = ( 1 - {O2} ) )"),
            ("q", "syl", "c q0"),
            ("o", "re" + other + "cld", "a"),
            ("o2", "resqcld", "o"),
            ("g", "sqge0d", "o"),
            ("one", "1red", "", "|- ( A e. RR -> 1 e. RR )"),
            ("sb", "subge02d", "one o2"),
            ("h", "mpbid", "g sb"),
            ("r", "eqbrtrd", "q h"),
        ],
    )


sinsqle1 = sqle1(
    "sinsqle1", "Real.sin__sq__le__one",
    "The square of the sine of a real is at most 1.  Compare ~ sinbnd .",
    "sin", "cos", "sinsqcos",
)

cossqle1 = sqle1(
    "cossqle1", "Real.cos__sq__le__one",
    "The square of the cosine of a real is at most 1.  Compare ~ cosbnd .",
    "cos", "sin", "cossqsin",
)

X = "( cos ` ( 2 x. A ) )"
sinsqcos2t = thm(
    "sinsqcos2t", "Real.sin__sq__eq__half__sub",
    "The square of the sine through the cosine of the double angle.  "
    "Mathlib states it for reals; here for complex numbers.  Compare "
    "~ cossqcos2t .",
    f"|- ( A e. CC -> {S2} = ( ( 1 / 2 ) - ( {X} / 2 ) ) )",
    [
        ("a", "id", "", "|- ( A e. CC -> A e. CC )"),
        ("q", "sinsqcos", "", f"|- ( A e. CC -> {S2} = ( 1 - {C2} ) )"),
        ("k", "cossqcos2t", "", f"|- ( A e. CC -> {C2} = "
         f"( ( 1 / 2 ) + ( {X} / 2 ) ) )"),
        ("o", "oveq2d", "k", f"|- ( A e. CC -> ( 1 - {C2} ) = "
         f"( 1 - ( ( 1 / 2 ) + ( {X} / 2 ) ) ) )"),
        ("one", "1cnd", "", "|- ( A e. CC -> 1 e. CC )"),
        ("h0", "halfcn", ""),
        ("h", "a1i", "h0", "|- ( A e. CC -> ( 1 / 2 ) e. CC )"),
        ("tw", "2cnd", "", "|- ( A e. CC -> 2 e. CC )"),
        ("tn0", "2ne0", ""),
        ("tn", "a1i", "tn0", "|- ( A e. CC -> 2 =/= 0 )"),
        ("ta", "mulcld", "tw a"),
        ("x0", "coscld", "ta"),
        ("xd", "divcld", "x0 tw tn"),
        ("ss", "subsub4d", "one h xd"),
        ("hh", "1mhlfehlf", ""),
        ("hh2", "oveq1i", "hh", f"|- ( ( 1 - ( 1 / 2 ) ) - ( {X} / 2 ) ) = "
         f"( ( 1 / 2 ) - ( {X} / 2 ) )"),
        ("e1", "eqtrd", "q o"),
        ("e2", "eqtr4d", "e1 ss"),
        ("r", "eqtrdi", "e2 hh2"),
    ],
)

coseq0sin = thm(
    "coseq0sin", "Complex.cos__eq__zero__iff__sin__eq",
    "The cosine is zero iff the sine is 1 or -1.  Compare ~ sineq0cos .",
    f"|- ( A e. CC -> ( {C} = 0 <-> ( {S} = 1 \\/ {S} = -u 1 ) ) )",
    [
        ("a", "id", "", "|- ( A e. CC -> A e. CC )"),
        ("s", "sincld", "a"),
        ("c", "coscld", "a"),
        ("s2", "sqcld", "s"),
        ("c2", "sqcld", "c"),
        ("one", "1cnd", "", "|- ( A e. CC -> 1 e. CC )"),
        ("b0", "sqeq0", "", f"|- ( {C} e. CC -> ( {C2} = 0 <-> {C} = 0 ) )"),
        ("b1", "syl", "c b0"),
        ("q", "cossqsin", "", f"|- ( A e. CC -> {C2} = ( 1 - {S2} ) )"),
        ("b2", "eqeq1d", "q", f"|- ( A e. CC -> ( {C2} = 0 <-> "
         f"( 1 - {S2} ) = 0 ) )"),
        ("b3", "bitr3d", "b1 b2"),
        ("u0", "subeq0", "", f"|- ( ( 1 e. CC /\\ {S2} e. CC ) -> "
         f"( ( 1 - {S2} ) = 0 <-> 1 = {S2} ) )"),
        ("u", "syl2anc", "one s2 u0"),
        ("b4", "bitrd", "b3 u"),
        ("w", "eqcom", "", f"|- ( 1 = {S2} <-> {S2} = 1 )"),
        ("b5", "bitrdi", "b4 w"),
        ("v0", "sqeqor", "", f"|- ( ( {S} e. CC /\\ 1 e. CC ) -> "
         f"( {S2} = ( 1 ^ 2 ) <-> ( {S} = 1 \\/ {S} = -u 1 ) ) )"),
        ("v", "syl2anc", "s one v0"),
        ("k", "sq1", ""),
        ("k2", "eqeq2i", "k", f"|- ( {S2} = ( 1 ^ 2 ) <-> {S2} = 1 )"),
        ("v2", "bitr3id", "k2 v"),
        ("r", "bitrd", "b5 v2"),
    ],
    module=MBASIC,
)

PH = "( A e. RR /\\ 0 <_ A )"
P1 = f"( {PH} /\\ 0 < A )"
P2 = f"( {PH} /\\ 0 = A )"
sinlex = thm(
    "sinlex", "Real.sin__le",
    "The sine of a nonnegative real is at most the real.  The closed form "
    "of ~ sinltx .",
    f"|- ( {PH} -> {S} <_ A )",
    [
        ("a1", "simpll", "", f"|- ( {P1} -> A e. RR )"),
        ("l1", "simpr", "", f"|- ( {P1} -> 0 < A )"),
        ("rp", "elrpd", "a1 l1"),
        ("x0", "sinltx", "", f"|- ( A e. RR+ -> {S} < A )"),
        ("x", "syl", "rp x0"),
        ("s1", "resincld", "a1"),
        ("c1", "ltled", "s1 a1 x"),
        ("e1", "simpr", "", f"|- ( {P2} -> 0 = A )"),
        ("f", "fveq2d", "e1", f"|- ( {P2} -> ( sin ` 0 ) = {S} )"),
        ("z0", "sin0", ""),
        ("z", "a1i", "z0", f"|- ( {P2} -> ( sin ` 0 ) = 0 )"),
        ("g", "eqtr3d", "f z"),
        ("g2", "eqtrd", "g e1"),
        ("a2", "simpll", "", f"|- ( {P2} -> A e. RR )"),
        ("s2", "resincld", "a2"),
        ("c2", "eqled", "s2 g2"),
        ("a", "simpl", "", f"|- ( {PH} -> A e. RR )"),
        ("m", "simpr", "", f"|- ( {PH} -> 0 <_ A )"),
        ("w0", "0re", ""),
        ("w", "a1i", "w0", f"|- ( {PH} -> 0 e. RR )"),
        ("b0", "leloe", "", "|- ( ( 0 e. RR /\\ A e. RR ) -> "
         "( 0 <_ A <-> ( 0 < A \\/ 0 = A ) ) )"),
        ("b", "syl2anc", "w a b0"),
        ("o", "mpbid", "m b"),
        ("r", "mpjaodan", "c1 c2 o"),
    ],
    module=MBOUNDS,
)

PN = "( A e. RR /\\ A <_ 0 )"
xlesin = thm(
    "xlesin", "Real.le__sin",
    "A nonpositive real is at most its sine.  The reflection of ~ sinlex .",
    f"|- ( {PN} -> A <_ {S} )",
    [
        ("a", "simpl", "", f"|- ( {PN} -> A e. RR )"),
        ("l", "simpr", "", f"|- ( {PN} -> A <_ 0 )"),
        ("n", "renegcld", "a"),
        ("p", "le0neg1d", "a"),
        ("q", "mpbid", "l p"),
        ("x0", "sinlex", "", "|- ( ( -u A e. RR /\\ 0 <_ -u A ) -> "
         "( sin ` -u A ) <_ -u A )"),
        ("x", "syl2anc", "n q x0"),
        ("c", "recnd", "a"),
        ("g0", "sinneg", "", f"|- ( A e. CC -> ( sin ` -u A ) = -u {S} )"),
        ("g", "syl", "c g0"),
        ("y", "eqbrtrrd", "g x"),
        ("s", "resincld", "a"),
        ("b", "lenegd", "a s"),
        ("r", "mpbird", "y b"),
    ],
    module=MBOUNDS,
)

ALL = [sinsqle1, cossqle1, sinsqcos2t, coseq0sin, sinlex, xlesin]
