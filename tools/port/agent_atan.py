"""Inverse sine, cosine and tangent, and the tangent: special values,
injectivity, zeros, ordering, the sine and squared cosine of the arctangent,
arctangent as an arcsine, the tangent of arcsine and arccosine, and tangent
of a difference and of a double angle."""
AUTHOR = "opus"
MINV = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse"
MATAN = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan"
MCPX = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex"

H = "( _pi / 2 )"
DA = "dom arctan"


def thm(label, lean, module, text, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


asin0 = thm(
    "asin0", "Real.arcsin__zero", MINV,
    "The arcsine of zero is zero.  Compare ~ atan0 .",
    "|- ( arcsin ` 0 ) = 0",
    [
        ("z", "0cn", ""),
        ("a0", "asinneg", "",
         "|- ( 0 e. CC -> ( arcsin ` -u 0 ) = -u ( arcsin ` 0 ) )"),
        ("a", "ax-mp", "z a0"),
        ("c", "neg0", ""),
        ("d", "fveq2i", "c", "|- ( arcsin ` -u 0 ) = ( arcsin ` 0 )"),
        ("e", "eqtr3i", "d a"),
        ("f0", "asincl", "", "|- ( 0 e. CC -> ( arcsin ` 0 ) e. CC )"),
        ("f", "ax-mp", "z f0"),
        ("g0", "eqneg", "", "|- ( ( arcsin ` 0 ) e. CC -> "
         "( ( arcsin ` 0 ) = -u ( arcsin ` 0 ) <-> ( arcsin ` 0 ) = 0 ) )"),
        ("g", "ax-mp", "f g0"),
        ("r", "mpbi", "e g"),
    ],
)

acos0 = thm(
    "acos0", "Real.arccos__zero", MINV,
    "The arccosine of zero is pi/2.",
    f"|- ( arccos ` 0 ) = {H}",
    [
        ("z", "0cn", ""),
        ("a0", "acosval", "",
         f"|- ( 0 e. CC -> ( arccos ` 0 ) = ( {H} - ( arcsin ` 0 ) ) )"),
        ("a", "ax-mp", "z a0"),
        ("b", "oveq2i", "v",
         f"|- ( {H} - ( arcsin ` 0 ) ) = ( {H} - 0 )"),
        ("h", "halfpire", ""),
        ("hc", "recni", "h"),
        ("s0", "subid1", "", f"|- ( {H} e. CC -> ( {H} - 0 ) = {H} )"),
        ("s", "ax-mp", "hc s0"),
        ("t", "eqtri", "a b"),
        ("r", "eqtri", "t s"),
    ],
)
acos0["steps"].insert(3, ("v", "asin0", ""))

asinneg1 = thm(
    "asinneg1", "Real.arcsin__neg__one", MINV,
    "The arcsine of -1 is -pi/2.  Compare ~ asin1 .",
    f"|- ( arcsin ` -u 1 ) = -u {H}",
    [
        ("o", "ax-1cn", ""),
        ("a0", "asinneg", "",
         "|- ( 1 e. CC -> ( arcsin ` -u 1 ) = -u ( arcsin ` 1 ) )"),
        ("a", "ax-mp", "o a0"),
        ("one", "asin1", ""),
        ("b", "negeqi", "one"),
        ("r", "eqtri", "a b"),
    ],
)

acosneg1 = thm(
    "acosneg1", "Real.arccos__neg__one", MINV,
    "The arccosine of -1 is pi.  Compare ~ acos1 .",
    "|- ( arccos ` -u 1 ) = _pi",
    [
        ("o", "ax-1cn", ""),
        ("a0", "acosneg", "",
         "|- ( 1 e. CC -> ( arccos ` -u 1 ) = ( _pi - ( arccos ` 1 ) ) )"),
        ("a", "ax-mp", "o a0"),
        ("one", "acos1", ""),
        ("b", "oveq2i", "one",
         "|- ( _pi - ( arccos ` 1 ) ) = ( _pi - 0 )"),
        ("p", "picn", ""),
        ("s0", "subid1", "", "|- ( _pi e. CC -> ( _pi - 0 ) = _pi )"),
        ("s", "ax-mp", "p s0"),
        ("t", "eqtri", "a b"),
        ("r", "eqtri", "t s"),
    ],
)

asinacos = thm(
    "asinacos", "Real.arcsin__eq__pi__div__two__sub__arccos", MINV,
    "The arcsine is pi/2 minus the arccosine.  Compare ~ acosval .",
    f"|- ( A e. CC -> ( arcsin ` A ) = ( {H} - ( arccos ` A ) ) )",
    [
        ("a", "acosval", "",
         f"|- ( A e. CC -> ( arccos ` A ) = ( {H} - ( arcsin ` A ) ) )"),
        ("b", "oveq2d", "a",
         f"|- ( A e. CC -> ( {H} - ( arccos ` A ) ) = "
         f"( {H} - ( {H} - ( arcsin ` A ) ) ) )"),
        ("h", "halfpire", ""),
        ("hc", "recni", "h"),
        ("hd", "a1i", "hc", f"|- ( A e. CC -> {H} e. CC )"),
        ("s", "asincl", "", "|- ( A e. CC -> ( arcsin ` A ) e. CC )"),
        ("n", "nncand", "hd s"),
        ("e", "eqtrd", "b n"),
        ("r", "eqcomd", "e"),
    ],
)


def inj(label, lean, module, text, dom, f, g, back, cl):
    """` f ` is injective on ` dom ` because ` g ` undoes it."""
    PH = f"( A e. {dom} /\\ B e. {dom} )"
    FA = f"( {f} ` A )"
    FB = f"( {f} ` B )"
    GA = f"( {g} ` {FA} )"
    GB = f"( {g} ` {FB} )"
    return thm(
        label, lean, module, text,
        f"|- ( {PH} -> ( {FA} = {FB} <-> A = B ) )",
        [
            ("s1", "simpl", "", f"|- ( {PH} -> A e. {dom} )"),
            ("s2", "simpr", "", f"|- ( {PH} -> B e. {dom} )"),
            ("a0", back, "", f"|- ( A e. {dom} -> {GA} = A )"),
            ("a", "syl", "s1 a0"),
            ("b0", back, "", f"|- ( B e. {dom} -> {GB} = B )"),
            ("b", "syl", "s2 b0"),
            ("c", "eqeq12d", "a b"),
            ("d", "fveq2", "", f"|- ( {FA} = {FB} -> {GA} = {GB} )"),
            ("e1", "biimpd", "c"),
            ("e", "syl5", "d e1"),
            ("f0", "fveq2", "", f"|- ( A = B -> {FA} = {FB} )"),
            ("f", "a1i", "f0", f"|- ( {PH} -> ( A = B -> {FA} = {FB} ) )"),
            ("r", "impbid", "e f"),
        ],
    )


asin11 = inj(
    "asin11", "Real.arcsin__inj", MINV,
    "The arcsine is one-to-one.  Mathlib states it on ` ( -u 1 [,] 1 ) ` ; "
    "here it holds on all of ` CC ` by ~ sinasin .",
    "CC", "arcsin", "sin", "sinasin", "asincl",
)

acos11 = inj(
    "acos11", "Real.arccos__inj", MINV,
    "The arccosine is one-to-one.  Mathlib states it on ` ( -u 1 [,] 1 ) ` ; "
    "here it holds on all of ` CC ` by ~ cosacos .",
    "CC", "arccos", "cos", "cosacos", "acoscl",
)

atan11 = inj(
    "atan11", "Real.arctan__inj", MATAN,
    "The arctangent is one-to-one on its domain.  Mathlib states it for "
    "reals.",
    DA, "arctan", "tan", "tanatan", "atancl",
)


def eqval(label, lean, module, text, dom, f, c, v, inj_label, val, zsteps):
    """` ( f ` A ) = v ` exactly when ` A = c ` , where ` ( f ` c ) = v ` ."""
    return thm(
        label, lean, module, text,
        f"|- ( A e. {dom} -> ( ( {f} ` A ) = {v} <-> A = {c} ) )",
        zsteps + [
            ("i0", inj_label, "",
             f"|- ( ( A e. {dom} /\\ {c} e. {dom} ) -> "
             f"( ( {f} ` A ) = ( {f} ` {c} ) <-> A = {c} ) )"),
            ("i", "mpan2", "z i0"),
            ("v", val, ""),
            ("q", "eqeq2i", "v",
             f"|- ( ( {f} ` A ) = ( {f} ` {c} ) <-> ( {f} ` A ) = {v} )"),
            ("r", "bitr3id", "q i"),
        ],
    )


asineq0 = eqval(
    "asineq0", "Real.arcsin__eq__zero__iff", MINV,
    "The arcsine vanishes only at zero.",
    "CC", "arcsin", "0", "0", "asin11", "asin0", [("z", "0cn", "")],
)

acoseqhpi = eqval(
    "acoseqhpi", "Real.arccos__eq__pi__div__two", MINV,
    "The arccosine is pi/2 only at zero.",
    "CC", "arccos", "0", H, "acos11", "acos0", [("z", "0cn", "")],
)

ataneq0 = eqval(
    "ataneq0", "Real.arctan__eq__zero__iff", MATAN,
    "The arctangent vanishes only at zero.",
    DA, "arctan", "0", "0", "atan11", "atan0",
    [
        ("z0", "0re", ""),
        ("z1", "atanre", "", "|- ( 0 e. RR -> 0 e. dom arctan )"),
        ("z", "ax-mp", "z0 z1"),
    ],
)

X = "( arctan ` A )"
Q = "( 1 + ( A ^ 2 ) )"
S = f"( sqrt ` {Q} )"
PA = f"A e. {DA}"


def atanbase():
    """Steps: the arctangent is a complex number with nonzero cosine."""
    return [
        ("x", "atancl", "", f"|- ( {PA} -> {X} e. CC )"),
        ("n", "cosatanne0", "", f"|- ( {PA} -> ( cos ` {X} ) =/= 0 )"),
        ("ta", "tanatan", "", f"|- ( {PA} -> ( tan ` {X} ) = A )"),
    ]


sinatan = thm(
    "sinatan", "Real.sin__arctan", MATAN,
    "The sine of the arctangent.  Compare ~ cosatan .",
    f"|- ( {PA} -> ( sin ` {X} ) = ( A / {S} ) )",
    atanbase() + [
        ("t0", "tanmulcos", "",
         f"|- ( ( {X} e. CC /\\ ( cos ` {X} ) =/= 0 ) -> "
         f"( ( tan ` {X} ) x. ( cos ` {X} ) ) = ( sin ` {X} ) )"),
        ("t", "syl2anc", "x n t0"),
        ("co", "cosatan", "",
         f"|- ( {PA} -> ( cos ` {X} ) = ( 1 / {S} ) )"),
        ("m", "oveq12d", "ta co",
         f"|- ( {PA} -> ( ( tan ` {X} ) x. ( cos ` {X} ) ) = "
         f"( A x. ( 1 / {S} ) ) )"),
        ("e", "eqtr3d", "t m"),
        ("d4", "atandm4", "",
         f"|- ( {PA} <-> ( A e. CC /\\ {Q} =/= 0 ) )"),
        ("d", "biimpi", "d4"),
        ("ac", "simpld", "d"),
        ("qn", "simprd", "d"),
        ("o", "1cnd", "", f"|- ( {PA} -> 1 e. CC )"),
        ("sq", "sqcld", "ac"),
        ("qc", "addcld", "o sq"),
        ("sc", "sqrtcld", "qc"),
        ("sn0", "cnsqrt00", "",
         f"|- ( {Q} e. CC -> ( {S} = 0 <-> {Q} = 0 ) )"),
        ("sn1", "syl", "qc sn0"),
        ("sn2", "necon3bid", "sn1"),
        ("snz", "mpbird", "qn sn2"),
        ("dv", "divrecd", "ac sc snz"),
        ("r", "eqtr4d", "e dv"),
    ],
)

cossqatan = thm(
    "cossqatan", "Real.cos__sq__arctan", MATAN,
    "The square of the cosine of the arctangent.",
    f"|- ( {PA} -> ( ( cos ` {X} ) ^ 2 ) = ( 1 / {Q} ) )",
    atanbase() + [
        ("r0", "rec1ptansq", "",
         f"|- ( ( {X} e. CC /\\ ( cos ` {X} ) =/= 0 ) -> "
         f"( 1 / ( 1 + ( ( tan ` {X} ) ^ 2 ) ) ) = "
         f"( ( cos ` {X} ) ^ 2 ) )"),
        ("r1", "syl2anc", "x n r0"),
        ("a", "oveq1d", "ta",
         f"|- ( {PA} -> ( ( tan ` {X} ) ^ 2 ) = ( A ^ 2 ) )"),
        ("b", "oveq2d", "a",
         f"|- ( {PA} -> ( 1 + ( ( tan ` {X} ) ^ 2 ) ) = {Q} )"),
        ("c", "oveq2d", "b",
         f"|- ( {PA} -> ( 1 / ( 1 + ( ( tan ` {X} ) ^ 2 ) ) ) = "
         f"( 1 / {Q} ) )"),
        ("r", "eqtr3d", "r1 c"),
    ],
)

IOO = f"( -u {H} (,) {H} )"
atanasin = thm(
    "atanasin", "Real.arctan__eq__arcsin", MATAN,
    "The arctangent of a real number as an arcsine.",
    f"|- ( A e. RR -> {X} = ( arcsin ` ( A / {S} ) ) )",
    [
        ("xr", "atanrecl", "", f"|- ( A e. RR -> {X} e. RR )"),
        ("xc", "recnd", "xr"),
        ("re0", "rere", "", f"|- ( {X} e. RR -> ( Re ` {X} ) = {X} )"),
        ("re", "syl", "xr re0"),
        ("bd", "atanbnd", "", f"|- ( A e. RR -> {X} e. {IOO} )"),
        ("bd2", "eqeltrd", "re bd"),
        ("as0", "asinsin", "",
         f"|- ( ( {X} e. CC /\\ ( Re ` {X} ) e. {IOO} ) -> "
         f"( arcsin ` ( sin ` {X} ) ) = {X} )"),
        ("as", "syl2anc", "xc bd2 as0"),
        ("dm", "atanre", "", f"|- ( A e. RR -> {PA} )"),
        ("si0", "sinatan", "",
         f"|- ( {PA} -> ( sin ` {X} ) = ( A / {S} ) )"),
        ("si", "syl", "dm si0"),
        ("f", "fveq2d", "si",
         f"|- ( A e. RR -> ( arcsin ` ( sin ` {X} ) ) = "
         f"( arcsin ` ( A / {S} ) ) )"),
        ("r", "eqtr3d", "as f"),
    ],
)

cosatangt0 = thm(
    "cosatangt0", "Real.cos__arctan__pos", MATAN,
    "The cosine of the arctangent of a real number is positive.",
    f"|- ( A e. RR -> 0 < ( cos ` {X} ) )",
    [
        ("b", "atanbnd", "", f"|- ( A e. RR -> {X} e. {IOO} )"),
        ("c0", "cosq14gt0", "",
         f"|- ( {X} e. {IOO} -> 0 < ( cos ` {X} ) )"),
        ("r", "syl", "b c0"),
    ],
)

T = "( tan ` A )"
P2 = "( A e. CC /\\ ( cos ` A ) =/= 0 /\\ ( cos ` ( 2 x. A ) ) =/= 0 )"
tan2t = thm(
    "tan2t", "Complex.tan__two__mul", MCPX,
    "Double-angle formula for the tangent.  Compare ~ sin2t and ~ tanadd .",
    f"|- ( {P2} -> ( tan ` ( 2 x. A ) ) = "
    f"( ( 2 x. {T} ) / ( 1 - ( {T} ^ 2 ) ) ) )",
    [
        ("a", "simp1", "", f"|- ( {P2} -> A e. CC )"),
        ("b", "simp2", "", f"|- ( {P2} -> ( cos ` A ) =/= 0 )"),
        ("c", "simp3", "", f"|- ( {P2} -> ( cos ` ( 2 x. A ) ) =/= 0 )"),
        ("d0", "2times", "", "|- ( A e. CC -> ( 2 x. A ) = ( A + A ) )"),
        ("d", "syl", "a d0"),
        ("e", "fveq2d", "d",
         f"|- ( {P2} -> ( cos ` ( 2 x. A ) ) = ( cos ` ( A + A ) ) )"),
        ("f", "neeq1d", "e",
         f"|- ( {P2} -> ( ( cos ` ( 2 x. A ) ) =/= 0 <-> "
         "( cos ` ( A + A ) ) =/= 0 ) )"),
        ("g", "mpbid", "c f"),
        ("aa", "jca", "a a"),
        ("bb", "3jca", "b b g"),
        ("ab", "jca", "aa bb"),
        ("h0", "tanadd", "",
         "|- ( ( ( A e. CC /\\ A e. CC ) /\\ ( ( cos ` A ) =/= 0 /\\ "
         "( cos ` A ) =/= 0 /\\ ( cos ` ( A + A ) ) =/= 0 ) ) -> "
         f"( tan ` ( A + A ) ) = ( ( {T} + {T} ) / "
         f"( 1 - ( {T} x. {T} ) ) ) )"),
        ("h", "syl", "ab h0"),
        ("i", "fveq2d", "d",
         f"|- ( {P2} -> ( tan ` ( 2 x. A ) ) = ( tan ` ( A + A ) ) )"),
        ("j", "eqtrd", "i h"),
        ("tc0", "tancl", "",
         f"|- ( ( A e. CC /\\ ( cos ` A ) =/= 0 ) -> {T} e. CC )"),
        ("tc", "syl2anc", "a b tc0"),
        ("k0", "2times", "",
         f"|- ( {T} e. CC -> ( 2 x. {T} ) = ( {T} + {T} ) )"),
        ("k", "syl", "tc k0"),
        ("l0", "sqval", "",
         f"|- ( {T} e. CC -> ( {T} ^ 2 ) = ( {T} x. {T} ) )"),
        ("l", "syl", "tc l0"),
        ("m", "oveq2d", "l",
         f"|- ( {P2} -> ( 1 - ( {T} ^ 2 ) ) = ( 1 - ( {T} x. {T} ) ) )"),
        ("n", "oveq12d", "k m",
         f"|- ( {P2} -> ( ( 2 x. {T} ) / ( 1 - ( {T} ^ 2 ) ) ) = "
         f"( ( {T} + {T} ) / ( 1 - ( {T} x. {T} ) ) ) )"),
        ("r", "eqtr4d", "j n"),
    ],
)

TC = "( A e. CC /\\ ( cos ` A ) =/= 0 )"
taneq0 = thm(
    "taneq0", "Complex.tan__eq__zero__iff'", MCPX,
    "Where it is defined, the tangent vanishes exactly at the integer "
    "multiples of pi.  Compare ~ sineq0 .",
    f"|- ( {TC} -> ( {T} = 0 <-> ( A / _pi ) e. ZZ ) )",
    [
        ("a", "simpl", "", f"|- ( {TC} -> A e. CC )"),
        ("b", "simpr", "", f"|- ( {TC} -> ( cos ` A ) =/= 0 )"),
        ("tv", "tanval", "",
         f"|- ( {TC} -> {T} = ( ( sin ` A ) / ( cos ` A ) ) )"),
        ("e", "eqeq1d", "tv",
         f"|- ( {TC} -> ( {T} = 0 <-> "
         f"( ( sin ` A ) / ( cos ` A ) ) = 0 ) )"),
        ("s", "sincld", "a"),
        ("c", "coscld", "a"),
        ("dz0", "diveq0", "",
         "|- ( ( ( sin ` A ) e. CC /\\ ( cos ` A ) e. CC /\\ "
         "( cos ` A ) =/= 0 ) -> ( ( ( sin ` A ) / ( cos ` A ) ) = 0 "
         "<-> ( sin ` A ) = 0 ) )"),
        ("dz", "syl3anc", "s c b dz0"),
        ("se0", "sineq0", "",
         "|- ( A e. CC -> ( ( sin ` A ) = 0 <-> ( A / _pi ) e. ZZ ) )"),
        ("se", "syl", "a se0"),
        ("r", "3bitrd", "e dz se"),
    ],
)

I1 = "( -u 1 [,] 1 )"


def icc1re(var, ante):
    """Steps from ` ante -> var e. ( -u 1 [,] 1 ) ` (or none) to CC."""
    return [
        ("n1", "neg1rr", ""),
        ("o1", "1re", ""),
        ("ss0", "iccssre", "",
         f"|- ( ( -u 1 e. RR /\\ 1 e. RR ) -> {I1} C_ RR )"),
        ("ss", "mp2an", "n1 o1 ss0"),
    ]


acosrebnd = thm(
    "acosrebnd", None, MINV,
    "Between -1 and 1 the arccosine lies between 0 and pi.  This combines "
    "Mathlib's Real.arccos__nonneg and Real.arccos__le__pi.  Compare "
    "~ asinrebnd .",
    f"|- ( A e. {I1} -> ( arccos ` A ) e. ( 0 [,] _pi ) )",
    icc1re("A", None) + [
        ("ar", "sseli", "ss", f"|- ( A e. {I1} -> A e. RR )"),
        ("ac", "recnd", "ar"),
        ("b0", "acosbnd", "",
         "|- ( A e. CC -> ( Re ` ( arccos ` A ) ) e. ( 0 [,] _pi ) )"),
        ("b", "syl", "ac b0"),
        ("rc", "acosrecl", "", f"|- ( A e. {I1} -> ( arccos ` A ) e. RR )"),
        ("re0", "rere", "", "|- ( ( arccos ` A ) e. RR -> "
         "( Re ` ( arccos ` A ) ) = ( arccos ` A ) )"),
        ("re", "syl", "rc re0"),
        ("r", "eqeltrrd", "re b"),
    ],
)

Y = f"( A - {H} )"
PI = "A e. ( 0 [,] _pi )"
SY = f"( sin ` {Y} )"
reacoscos = thm(
    "reacoscos", "Real.arccos__cos", MINV,
    "The arccosine undoes the cosine between 0 and pi, endpoints "
    "included.  Compare ~ acoscos and ~ reasinsin .",
    f"|- ( {PI} -> ( arccos ` ( cos ` A ) ) = A )",
    [
        ("c1", "df-neg", "", f"|- -u {H} = ( 0 - {H} )"),
        ("c2", "eqcomi", "c1"),
        ("hr", "halfpire", ""),
        ("hc", "recni", "hr"),
        ("pc", "picn", ""),
        ("p2", "pidiv2halves", ""),
        ("c3", "subaddrii", "pc hc hc p2"),
        ("z0", "0re", ""),
        ("pr", "pire", ""),
        ("y", "iccshftli", "z0 pr hr c2 c3",
         f"|- ( {PI} -> {Y} e. ( -u {H} [,] {H} ) )"),
        ("ry0", "reasinsin", "",
         f"|- ( {Y} e. ( -u {H} [,] {H} ) -> "
         f"( arcsin ` {SY} ) = {Y} )"),
        ("ry", "syl", "y ry0"),
        ("ss0", "iccssre", "",
         "|- ( ( 0 e. RR /\\ _pi e. RR ) -> ( 0 [,] _pi ) C_ RR )"),
        ("ss", "mp2an", "z0 pr ss0"),
        ("ar", "sseli", "ss", f"|- ( {PI} -> A e. RR )"),
        ("ac", "recnd", "ar"),
        ("hd", "a1i", "hc", f"|- ( {PI} -> {H} e. CC )"),
        ("yc", "subcld", "ac hd"),
        ("sn0", "sinneg", "",
         f"|- ( {Y} e. CC -> ( sin ` -u {Y} ) = -u {SY} )"),
        ("sn", "syl", "yc sn0"),
        ("ng", "negsubdi2d", "ac hd"),
        ("f1", "fveq2d", "ng",
         f"|- ( {PI} -> ( sin ` -u {Y} ) = ( sin ` ( {H} - A ) ) )"),
        ("sh0", "sinhalfpim", "",
         f"|- ( A e. CC -> ( sin ` ( {H} - A ) ) = ( cos ` A ) )"),
        ("sh", "syl", "ac sh0"),
        ("f2", "eqtrd", "f1 sh"),
        ("f3", "eqtr3d", "sn f2"),
        ("sy", "sincld", "yc"),
        ("an0", "asinneg", "",
         f"|- ( {SY} e. CC -> ( arcsin ` -u {SY} ) = "
         f"-u ( arcsin ` {SY} ) )"),
        ("an", "syl", "sy an0"),
        ("f4", "fveq2d", "f3",
         f"|- ( {PI} -> ( arcsin ` -u {SY} ) = "
         "( arcsin ` ( cos ` A ) ) )"),
        ("f5", "eqtr3d", "f4 an"),
        ("f6", "negeqd", "ry"),
        ("f7", "3eqtrd", "f5 f6 ng"),
        ("cc", "coscld", "ac"),
        ("av0", "acosval", "",
         f"|- ( ( cos ` A ) e. CC -> ( arccos ` ( cos ` A ) ) = "
         f"( {H} - ( arcsin ` ( cos ` A ) ) ) )"),
        ("av", "syl", "cc av0"),
        ("o", "oveq2d", "f7",
         f"|- ( {PI} -> ( {H} - ( arcsin ` ( cos ` A ) ) ) = "
         f"( {H} - ( {H} - A ) ) )"),
        ("nn", "nncand", "hd ac"),
        ("r", "3eqtrd", "av o nn"),
    ],
)

AN0 = "( A e. CC /\\ A =/= 0 )"
R1 = "( sqrt ` ( 1 - ( A ^ 2 ) ) )"
XC = "( arccos ` A )"
tanacos = thm(
    "tanacos", "Real.tan__arccos", MINV,
    "The tangent of the arccosine.  Mathlib needs no hypothesis because "
    "of its junk values.",
    f"|- ( {AN0} -> ( tan ` {XC} ) = ( {R1} / A ) )",
    [
        ("a", "simpl", "", f"|- ( {AN0} -> A e. CC )"),
        ("nz", "simpr", "", f"|- ( {AN0} -> A =/= 0 )"),
        ("xc0", "acoscl", "", f"|- ( A e. CC -> {XC} e. CC )"),
        ("xc", "syl", "a xc0"),
        ("ca0", "cosacos", "", f"|- ( A e. CC -> ( cos ` {XC} ) = A )"),
        ("ca", "syl", "a ca0"),
        ("cn", "neeq1d", "ca", f"|- ( {AN0} -> "
         f"( ( cos ` {XC} ) =/= 0 <-> A =/= 0 ) )"),
        ("cz", "mpbird", "nz cn"),
        ("tv0", "tanval", "",
         f"|- ( ( {XC} e. CC /\\ ( cos ` {XC} ) =/= 0 ) -> "
         f"( tan ` {XC} ) = ( ( sin ` {XC} ) / ( cos ` {XC} ) ) )"),
        ("tv", "syl2anc", "xc cz tv0"),
        ("sa0", "sinacos", "", f"|- ( A e. CC -> ( sin ` {XC} ) = {R1} )"),
        ("sa", "syl", "a sa0"),
        ("o", "oveq12d", "sa ca",
         f"|- ( {AN0} -> ( ( sin ` {XC} ) / ( cos ` {XC} ) ) = "
         f"( {R1} / A ) )"),
        ("r", "eqtrd", "tv o"),
    ],
)

AS1 = "( A e. CC /\\ ( A ^ 2 ) =/= 1 )"
XS = "( arcsin ` A )"
Q1 = "( 1 - ( A ^ 2 ) )"
tanasin = thm(
    "tanasin", "Real.tan__arcsin", MINV,
    "The tangent of the arcsine.  Mathlib needs no hypothesis because of "
    "its junk values.",
    f"|- ( {AS1} -> ( tan ` {XS} ) = ( A / {R1} ) )",
    [
        ("a", "simpl", "", f"|- ( {AS1} -> A e. CC )"),
        ("n1", "simpr", "", f"|- ( {AS1} -> ( A ^ 2 ) =/= 1 )"),
        ("xc0", "asincl", "", f"|- ( A e. CC -> {XS} e. CC )"),
        ("xc", "syl", "a xc0"),
        ("cs0", "cosasin", "", f"|- ( A e. CC -> ( cos ` {XS} ) = {R1} )"),
        ("cs", "syl", "a cs0"),
        ("o", "1cnd", "", f"|- ( {AS1} -> 1 e. CC )"),
        ("sq", "sqcld", "a"),
        ("qc", "subcld", "o sq"),
        ("se0", "subeq0", "",
         f"|- ( ( 1 e. CC /\\ ( A ^ 2 ) e. CC ) -> "
         f"( {Q1} = 0 <-> 1 = ( A ^ 2 ) ) )"),
        ("se", "syl2anc", "o sq se0"),
        ("sne", "necon3bid", "se"),
        ("nc", "necomd", "n1"),
        ("qn", "mpbird", "nc sne"),
        ("sq0", "cnsqrt00", "",
         f"|- ( {Q1} e. CC -> ( {R1} = 0 <-> {Q1} = 0 ) )"),
        ("s1", "syl", "qc sq0"),
        ("s2", "necon3bid", "s1"),
        ("sz", "mpbird", "qn s2"),
        ("cz", "neeq1d", "cs", f"|- ( {AS1} -> "
         f"( ( cos ` {XS} ) =/= 0 <-> {R1} =/= 0 ) )"),
        ("czz", "mpbird", "sz cz"),
        ("tv0", "tanval", "",
         f"|- ( ( {XS} e. CC /\\ ( cos ` {XS} ) =/= 0 ) -> "
         f"( tan ` {XS} ) = ( ( sin ` {XS} ) / ( cos ` {XS} ) ) )"),
        ("tv", "syl2anc", "xc czz tv0"),
        ("sa0", "sinasin", "", f"|- ( A e. CC -> ( sin ` {XS} ) = A )"),
        ("sa", "syl", "a sa0"),
        ("ov", "oveq12d", "sa cs",
         f"|- ( {AS1} -> ( ( sin ` {XS} ) / ( cos ` {XS} ) ) = "
         f"( A / {R1} ) )"),
        ("r", "eqtrd", "tv ov"),
    ],
)

PO = f"( A e. {I1} /\\ B e. {I1} )"
IH = f"( -u {H} [,] {H} )"
asinord = thm(
    "asinord", None, MINV,
    "The arcsine is strictly increasing between -1 and 1.  This is "
    "Mathlib's Real.strictMonoOn__arcsin, stated as an equivalence like "
    "~ atanord .",
    f"|- ( {PO} -> ( A < B <-> ( arcsin ` A ) < ( arcsin ` B ) ) )",
    icc1re("A", None) + [
        ("s1", "simpl", "", f"|- ( {PO} -> A e. {I1} )"),
        ("s2", "simpr", "", f"|- ( {PO} -> B e. {I1} )"),
        ("ba0", "asinrebnd", "", f"|- ( A e. {I1} -> {XS} e. {IH} )"),
        ("ba", "syl", "s1 ba0"),
        ("bb0", "asinrebnd", "",
         f"|- ( B e. {I1} -> ( arcsin ` B ) e. {IH} )"),
        ("bb", "syl", "s2 bb0"),
        ("so0", "sinord", "",
         f"|- ( ( {XS} e. {IH} /\\ ( arcsin ` B ) e. {IH} ) -> "
         f"( {XS} < ( arcsin ` B ) <-> "
         f"( sin ` {XS} ) < ( sin ` ( arcsin ` B ) ) ) )"),
        ("so", "syl2anc", "ba bb so0"),
        ("ar0", "sseli", "ss", f"|- ( A e. {I1} -> A e. RR )"),
        ("ar", "syl", "s1 ar0"),
        ("ac", "recnd", "ar"),
        ("br0", "sseli", "ss", f"|- ( B e. {I1} -> B e. RR )"),
        ("br", "syl", "s2 br0"),
        ("bc", "recnd", "br"),
        ("sa0", "sinasin", "", f"|- ( A e. CC -> ( sin ` {XS} ) = A )"),
        ("sa", "syl", "ac sa0"),
        ("sb0", "sinasin", "",
         "|- ( B e. CC -> ( sin ` ( arcsin ` B ) ) = B )"),
        ("sb", "syl", "bc sb0"),
        ("bq", "breq12d", "sa sb",
         f"|- ( {PO} -> ( ( sin ` {XS} ) < ( sin ` ( arcsin ` B ) ) "
         "<-> A < B ) )"),
        ("e", "bitrd", "so bq"),
        ("r", "bicomd", "e"),
    ],
)

PS = ("( ( A e. CC /\\ B e. CC ) /\\ ( ( cos ` A ) =/= 0 /\\ "
      "( cos ` B ) =/= 0 /\\ ( cos ` ( A - B ) ) =/= 0 ) )")
TA = "( tan ` A )"
TB = "( tan ` B )"
NB = "-u B"
tansub = thm(
    "tansub", "Complex.tan__sub'", MCPX,
    "Subtraction formula for the tangent.  Mathlib does not need the "
    "cosine of ` ( A - B ) ` to be nonzero because of its junk values.  "
    "Compare ~ tanadd .",
    f"|- ( {PS} -> ( tan ` ( A - B ) ) = "
    f"( ( {TA} - {TB} ) / ( 1 + ( {TA} x. {TB} ) ) ) )",
    [
        ("a", "simpll", "", f"|- ( {PS} -> A e. CC )"),
        ("b", "simplr", "", f"|- ( {PS} -> B e. CC )"),
        ("ca", "simpr1", "", f"|- ( {PS} -> ( cos ` A ) =/= 0 )"),
        ("cb", "simpr2", "", f"|- ( {PS} -> ( cos ` B ) =/= 0 )"),
        ("cab", "simpr3", "",
         f"|- ( {PS} -> ( cos ` ( A - B ) ) =/= 0 )"),
        ("nb", "negcld", "b"),
        ("cn0", "cosneg", "",
         f"|- ( B e. CC -> ( cos ` {NB} ) = ( cos ` B ) )"),
        ("cn", "syl", "b cn0"),
        ("cn2", "neeq1d", "cn",
         f"|- ( {PS} -> ( ( cos ` {NB} ) =/= 0 <-> "
         "( cos ` B ) =/= 0 ) )"),
        ("nbz", "mpbird", "cb cn2"),
        ("ns", "negsubd", "a b"),
        ("f", "fveq2d", "ns",
         f"|- ( {PS} -> ( cos ` ( A + {NB} ) ) = ( cos ` ( A - B ) ) )"),
        ("f2", "neeq1d", "f",
         f"|- ( {PS} -> ( ( cos ` ( A + {NB} ) ) =/= 0 <-> "
         "( cos ` ( A - B ) ) =/= 0 ) )"),
        ("g", "mpbird", "cab f2"),
        ("ab", "jca", "a nb"),
        ("cc", "3jca", "ca nbz g"),
        ("abcc", "jca", "ab cc"),
        ("h0", "tanadd", "",
         f"|- ( ( ( A e. CC /\\ {NB} e. CC ) /\\ ( ( cos ` A ) =/= 0 /\\ "
         f"( cos ` {NB} ) =/= 0 /\\ ( cos ` ( A + {NB} ) ) =/= 0 ) ) -> "
         f"( tan ` ( A + {NB} ) ) = ( ( {TA} + ( tan ` {NB} ) ) / "
         f"( 1 - ( {TA} x. ( tan ` {NB} ) ) ) ) )"),
        ("h", "syl", "abcc h0"),
        ("i", "fveq2d", "ns",
         f"|- ( {PS} -> ( tan ` ( A + {NB} ) ) = ( tan ` ( A - B ) ) )"),
        ("j", "eqtr3d", "i h"),
        ("ta0", "tancl", "",
         f"|- ( ( A e. CC /\\ ( cos ` A ) =/= 0 ) -> {TA} e. CC )"),
        ("ta", "syl2anc", "a ca ta0"),
        ("tb0", "tancl", "",
         f"|- ( ( B e. CC /\\ ( cos ` B ) =/= 0 ) -> {TB} e. CC )"),
        ("tb", "syl2anc", "b cb tb0"),
        ("tn0", "tanneg", "",
         f"|- ( ( B e. CC /\\ ( cos ` B ) =/= 0 ) -> "
         f"( tan ` {NB} ) = -u {TB} )"),
        ("tn", "syl2anc", "b cb tn0"),
        ("k1", "oveq2d", "tn",
         f"|- ( {PS} -> ( {TA} + ( tan ` {NB} ) ) = "
         f"( {TA} + -u {TB} ) )"),
        ("k2", "negsubd", "ta tb"),
        ("k", "eqtrd", "k1 k2"),
        ("m1", "oveq2d", "tn",
         f"|- ( {PS} -> ( {TA} x. ( tan ` {NB} ) ) = "
         f"( {TA} x. -u {TB} ) )"),
        ("m2", "mulneg2d", "ta tb"),
        ("m3", "eqtrd", "m1 m2"),
        ("m4", "oveq2d", "m3",
         f"|- ( {PS} -> ( 1 - ( {TA} x. ( tan ` {NB} ) ) ) = "
         f"( 1 - -u ( {TA} x. {TB} ) ) )"),
        ("o", "1cnd", "", f"|- ( {PS} -> 1 e. CC )"),
        ("tt", "mulcld", "ta tb"),
        ("m5", "subnegd", "o tt"),
        ("m", "eqtrd", "m4 m5"),
        ("n", "oveq12d", "k m",
         f"|- ( {PS} -> ( ( {TA} + ( tan ` {NB} ) ) / "
         f"( 1 - ( {TA} x. ( tan ` {NB} ) ) ) ) = "
         f"( ( {TA} - {TB} ) / ( 1 + ( {TA} x. {TB} ) ) ) )"),
        ("r", "eqtrd", "j n"),
    ],
)

ALL = [
    asin0, acos0, asinneg1, acosneg1, asinacos, asin11, acos11, atan11,
    asineq0, acoseqhpi, ataneq0, sinatan, cossqatan, atanasin, cosatangt0,
    tan2t, taneq0, acosrebnd, reacoscos, tanacos, tanasin, asinord, tansub,
]
