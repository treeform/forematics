"""Sine, cosine, tangent and the exponential with pi: square roots on
quarter intervals, subtracting multiples of pi, the tangent at and around
pi, signs on closed intervals, exponentials of imaginary multiples of pi and
the tangent of pi/6."""
AUTHOR = "opus"
MBASIC = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"

H = "( _pi / 2 )"
H3 = f"( 3 x. {H} )"
S = "( sin ` A )"
C = "( cos ` A )"
T = "( tan ` A )"
KP = "( K x. _pi )"
M = "( -u 1 ^ K )"
TC = "( A e. CC /\\ ( cos ` A ) =/= 0 )"


def thm(label, lean, text, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=MBASIC, text=text, hyps=[],
        concl=concl, steps=steps,
    )


def ivlre(ph, lo, hi, bounds):
    """Steps from ` ph ` , an ` A ` in ` ( lo [,] hi ) ` , to ` A e. RR ` ."""
    return bounds + [
        ("h", "id", "", f"|- ( {ph} -> {ph} )"),
        ("e0", "elicc2", "", f"|- ( ( {lo} e. RR /\\ {hi} e. RR ) -> ( {ph} "
         f"<-> ( A e. RR /\\ {lo} <_ A /\\ A <_ {hi} ) ) )"),
        ("e", "mp2an", "lo0 hi0 e0"),
        ("m", "sylib", "h e"),
        ("ar", "simp1d", "m"),
    ]


def sqrtivl(label, lean, text, ph, lo, hi, bounds, fn, other, ge0, absl):
    """` ( fn ` A ) ` as a square root where it is nonnegative."""
    F = f"( {fn} ` A )"
    O = f"( {other} ` A )"
    R = f"( sqrt ` ( 1 - ( {O} ^ 2 ) ) )"
    return thm(
        label, lean, text,
        f"|- ( {ph} -> {F} = {R} )",
        ivlre(ph, lo, hi, bounds) + [
            ("s", "re" + fn + "cld", "ar"),
            ("q", ge0, "", f"|- ( {ph} -> 0 <_ {F} )"),
            ("ab", "absidd", "s q"),
            ("k0", absl, "", f"|- ( A e. RR -> ( abs ` {F} ) = {R} )"),
            ("k", "syl", "ar k0"),
            ("r", "eqtr3d", "ab k"),
        ],
    )


sinq12sqrt = sqrtivl(
    "sinq12sqrt", "Real.sin__eq__sqrt__one__sub__cos__sq",
    "Between 0 and pi the sine is the square root of 1 minus the square of "
    "the cosine.  Compare ~ abssinsqrt .",
    "A e. ( 0 [,] _pi )", "0", "_pi",
    [("lo0", "0re", ""), ("hi0", "pire", "")],
    "sin", "cos", "sinq12ge0", "abssinsqrt",
)

cosq14sqrt = sqrtivl(
    "cosq14sqrt", "Real.cos__eq__sqrt__one__sub__sin__sq",
    "Between -pi/2 and pi/2 the cosine is the square root of 1 minus the "
    "square of the sine.  Compare ~ abscossqrt .",
    f"A e. ( -u {H} [,] {H} )", f"-u {H}", H,
    [("lo0", "neghalfpire", ""), ("hi0", "halfpire", "")],
    "cos", "sin", "cosq14ge0", "abscossqrt",
)

AKC = "( A e. CC /\\ K e. ZZ )"
AM = f"( A - {KP} )"
AN = "( A + ( -u K x. _pi ) )"


def negk(ph, a, z):
    """Steps for ` ( A + ( -u K x. _pi ) ) = ( A - ( K x. _pi ) ) ` ."""
    return [
        ("kc", "zcnd", z),
        ("p0", "picn", ""),
        ("p", "a1i", "p0", f"|- ( {ph} -> _pi e. CC )"),
        ("kp", "mulcld", "kc p"),
        ("nz", "znegcld", z),
        ("q1", "mulneg1d", "kc p"),
        ("q2", "oveq2d", "q1", f"|- ( {ph} -> {AN} = "
         f"( A + -u {KP} ) )"),
        ("q3", "negsubd", f"{a} kp"),
        ("q4", "eqtrd", "q2 q3"),
    ]


def subkpi(label, lean, text, fn):
    """` ( fn ` ( A - ( K x. _pi ) ) ) ` is a power of -1 times ` fn ` ."""
    F = f"( {fn} ` A )"
    MN = "( -u 1 ^ -u K )"
    return thm(
        label, lean, text,
        f"|- ( {AKC} -> ( {fn} ` {AM} ) = ( {M} x. {F} ) )",
        [
            ("a", "simpl", "", f"|- ( {AKC} -> A e. CC )"),
            ("z", "simpr", "", f"|- ( {AKC} -> K e. ZZ )"),
        ] + negk(AKC, "a", "z") + [
            ("q5", "fveq2d", "q4", f"|- ( {AKC} -> ( {fn} ` {AN} ) = "
             f"( {fn} ` {AM} ) )"),
            ("s0", fn + "addkpi", "", f"|- ( ( A e. CC /\\ -u K e. ZZ ) -> "
             f"( {fn} ` {AN} ) = ( {MN} x. {F} ) )"),
            ("s", "syl2anc", "a nz s0"),
            ("e1", "eqtr3d", "q5 s"),
            ("w0", "0z", ""),
            ("w", "a1i", "w0", f"|- ( {AKC} -> 0 e. ZZ )"),
            ("me0", "m1expaddsub", "", "|- ( ( 0 e. ZZ /\\ K e. ZZ ) -> "
             "( -u 1 ^ ( 0 - K ) ) = ( -u 1 ^ ( 0 + K ) ) )"),
            ("me", "syl2anc", "w z me0"),
            ("dn", "df-neg", "", "|- -u K = ( 0 - K )"),
            ("dn2", "oveq2i", "dn", f"|- {MN} = ( -u 1 ^ ( 0 - K ) )"),
            ("pw1", "eqtrid", "dn2 me"),
            ("al", "addlidd", "kc"),
            ("al2", "oveq2d", "al", f"|- ( {AKC} -> ( -u 1 ^ ( 0 + K ) ) = "
             f"{M} )"),
            ("pw", "eqtrd", "pw1 al2"),
            ("o", "oveq1d", "pw", f"|- ( {AKC} -> ( {MN} x. {F} ) = "
             f"( {M} x. {F} ) )"),
            ("r", "eqtrd", "e1 o"),
        ],
    )


sinsubkpi = subkpi(
    "sinsubkpi", "Real.sin__sub__int__mul__pi",
    "Subtracting an integer multiple of pi multiplies the sine by a power "
    "of -1.  Mathlib states it for reals; here for complex numbers.  "
    "Compare ~ sinaddkpi .",
    "sin",
)

cossubkpi = subkpi(
    "cossubkpi", "Real.cos__sub__int__mul__pi",
    "Subtracting an integer multiple of pi multiplies the cosine by a power "
    "of -1.  Mathlib states it for reals; here for complex numbers.  "
    "Compare ~ cosaddkpi .",
    "cos",
)

AP = "( A - _pi )"
tanmpi = thm(
    "tanmpi", "Complex.tan__sub__pi",
    "The tangent is unchanged by subtracting pi.  Mathlib needs no "
    "hypothesis on the cosine.  Compare ~ tanppi .",
    f"|- ( {TC} -> ( tan ` {AP} ) = {T} )",
    [
        ("a", "simpl", "", f"|- ( {TC} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {TC} -> {C} =/= 0 )"),
        ("p0", "picn", ""),
        ("p", "a1i", "p0", f"|- ( {TC} -> _pi e. CC )"),
        ("ap", "subcld", "a p"),
        ("s", "sincld", "a"),
        ("c", "coscld", "a"),
        ("cp0", "cosmpi", "", f"|- ( A e. CC -> ( cos ` {AP} ) = -u {C} )"),
        ("cp", "syl", "a cp0"),
        ("sp0", "sinmpi", "", f"|- ( A e. CC -> ( sin ` {AP} ) = -u {S} )"),
        ("sp", "syl", "a sp0"),
        ("nn", "negne0d", "c n"),
        ("cn", "eqnetrd", "cp nn"),
        ("t0", "tanval", "", f"|- ( ( {AP} e. CC /\\ ( cos ` {AP} ) =/= 0 ) "
         f"-> ( tan ` {AP} ) = ( ( sin ` {AP} ) / ( cos ` {AP} ) ) )"),
        ("t", "syl2anc", "ap cn t0"),
        ("o", "oveq12d", "sp cp", f"|- ( {TC} -> ( ( sin ` {AP} ) / "
         f"( cos ` {AP} ) ) = ( -u {S} / -u {C} ) )"),
        ("d", "div2negd", "s c n"),
        ("tv", "tanval", "", f"|- ( {TC} -> {T} = ( {S} / {C} ) )"),
        ("e1", "eqtrd", "t o"),
        ("e2", "eqtrd", "e1 d"),
        ("r", "eqtr4d", "e2 tv"),
    ],
)

PA = "( _pi - A )"
tanpim = thm(
    "tanpim", "Complex.tan__pi__sub",
    "The tangent of pi minus a number is minus its tangent.  Mathlib needs "
    "no hypothesis on the cosine.  Compare ~ tanmpi .",
    f"|- ( {TC} -> ( tan ` {PA} ) = -u {T} )",
    [
        ("a", "simpl", "", f"|- ( {TC} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {TC} -> {C} =/= 0 )"),
        ("p0", "picn", ""),
        ("p", "a1i", "p0", f"|- ( {TC} -> _pi e. CC )"),
        ("ap", "subcld", "a p"),
        ("c", "coscld", "a"),
        ("cp0", "cosmpi", "", f"|- ( A e. CC -> ( cos ` {AP} ) = -u {C} )"),
        ("cp", "syl", "a cp0"),
        ("nn", "negne0d", "c n"),
        ("cn", "eqnetrd", "cp nn"),
        ("tn0", "tanneg", "", f"|- ( ( {AP} e. CC /\\ ( cos ` {AP} ) =/= 0 ) "
         f"-> ( tan ` -u {AP} ) = -u ( tan ` {AP} ) )"),
        ("tn", "syl2anc", "ap cn tn0"),
        ("ng", "negsubdi2d", "a p"),
        ("f", "fveq2d", "ng", f"|- ( {TC} -> ( tan ` -u {AP} ) = "
         f"( tan ` {PA} ) )"),
        ("ts", "tanmpi", "", f"|- ( {TC} -> ( tan ` {AP} ) = {T} )"),
        ("ts2", "negeqd", "ts"),
        ("e1", "eqtr3d", "f tn"),
        ("r", "eqtrd", "e1 ts2"),
    ],
)

tanpi = thm(
    "tanpi", "Real.tan__pi",
    "The tangent of pi is 0.  Compare ~ sinpi and ~ tankpi .",
    "|- ( tan ` _pi ) = 0",
    [
        ("o", "1z", ""),
        ("t0", "tankpi", "", "|- ( 1 e. ZZ -> ( tan ` ( 1 x. _pi ) ) = 0 )"),
        ("t", "ax-mp", "o t0"),
        ("pc", "picn", ""),
        ("m", "mullidi", "pc"),
        ("f", "fveq2i", "m", "|- ( tan ` ( 1 x. _pi ) ) = ( tan ` _pi )"),
        ("r", "eqtr3i", "f t"),
    ],
)

TK = "( A e. CC /\\ ( cos ` A ) =/= 0 /\\ K e. ZZ )"
tansubkpi = thm(
    "tansubkpi", "Complex.tan__sub__int__mul__pi",
    "The tangent is unchanged by subtracting an integer multiple of pi.  "
    "Mathlib needs no hypothesis on the cosine.  Compare ~ tanaddkpi .",
    f"|- ( {TK} -> ( tan ` {AM} ) = {T} )",
    [
        ("a", "simp1", "", f"|- ( {TK} -> A e. CC )"),
        ("n", "simp2", "", f"|- ( {TK} -> {C} =/= 0 )"),
        ("z", "simp3", "", f"|- ( {TK} -> K e. ZZ )"),
    ] + negk(TK, "a", "z") + [
        ("f", "fveq2d", "q4", f"|- ( {TK} -> ( tan ` {AN} ) = "
         f"( tan ` {AM} ) )"),
        ("t0", "tanaddkpi", "", "|- ( ( A e. CC /\\ ( cos ` A ) =/= 0 /\\ "
         f"-u K e. ZZ ) -> ( tan ` {AN} ) = {T} )"),
        ("t", "syl3anc", "a n nz t0"),
        ("r", "eqtr3d", "f t"),
    ],
)

K2 = "( ( K x. ( 2 x. _pi ) ) + _pi )"
cosk2pippi = thm(
    "cosk2pippi", "Complex.cos__int__mul__two__pi__add__pi",
    "The cosine of an integer multiple of two pi plus pi is -1.  Compare "
    "~ cosper and ~ cospi .",
    f"|- ( K e. ZZ -> ( cos ` {K2} ) = -u 1 )",
    [
        ("k", "id", "", "|- ( K e. ZZ -> K e. ZZ )"),
        ("kc", "zcnd", "k"),
        ("p0", "picn", ""),
        ("p", "a1i", "p0", "|- ( K e. ZZ -> _pi e. CC )"),
        ("tw", "2cnd", "", "|- ( K e. ZZ -> 2 e. CC )"),
        ("tp", "mulcld", "tw p"),
        ("ktp", "mulcld", "kc tp"),
        ("ac", "addcomd", "ktp p"),
        ("f", "fveq2d", "ac", f"|- ( K e. ZZ -> ( cos ` {K2} ) = "
         "( cos ` ( _pi + ( K x. ( 2 x. _pi ) ) ) ) )"),
        ("c0", "cosper", "", "|- ( ( _pi e. CC /\\ K e. ZZ ) -> "
         "( cos ` ( _pi + ( K x. ( 2 x. _pi ) ) ) ) = ( cos ` _pi ) )"),
        ("c", "syl2anc", "p k c0"),
        ("cp", "cospi", ""),
        ("e", "eqtrd", "f c"),
        ("r", "eqtrdi", "e cp"),
    ],
)

PN = "A e. ( -u _pi [,] 0 )"
sinnegle0 = thm(
    "sinnegle0", "Real.sin__nonpos__of__nonpos__of__neg__pi__le",
    "The sine is nonpositive between -pi and 0.  Mathlib has the two "
    "bounds as separate hypotheses.  Compare ~ sinq12ge0 and ~ sinneglt0 .",
    f"|- ( {PN} -> {S} <_ 0 )",
    ivlre(PN, "-u _pi", "0", [
        ("pre", "pire", ""),
        ("lo0", "renegcli", "pre"),
        ("hi0", "0re", ""),
    ]) + [
        ("nl", "a1i", "lo0", f"|- ( {PN} -> -u _pi e. RR )"),
        ("z", "a1i", "hi0", f"|- ( {PN} -> 0 e. RR )"),
        ("i0", "iccneg", "", "|- ( ( -u _pi e. RR /\\ 0 e. RR /\\ A e. RR ) "
         f"-> ( {PN} <-> -u A e. ( -u 0 [,] -u -u _pi ) ) )"),
        ("i", "syl3anc", "nl z ar i0"),
        ("mm", "mpbid", "h i"),
        ("e1", "neg0", ""),
        ("pc", "picn", ""),
        ("e2", "negnegi", "pc"),
        ("e3", "oveq12i", "e1 e2", "|- ( -u 0 [,] -u -u _pi ) = "
         "( 0 [,] _pi )"),
        ("m2", "eleqtrdi", "mm e3"),
        ("q0", "sinq12ge0", "", "|- ( -u A e. ( 0 [,] _pi ) -> "
         "0 <_ ( sin ` -u A ) )"),
        ("q", "syl", "m2 q0"),
        ("ac", "recnd", "ar"),
        ("g0", "sinneg", "", f"|- ( A e. CC -> ( sin ` -u A ) = -u {S} )"),
        ("g", "syl", "ac g0"),
        ("q2", "breqtrd", "q g"),
        ("s", "resincld", "ar"),
        ("l", "le0neg1d", "s"),
        ("r", "mpbird", "q2 l"),
    ],
)

P3 = f"A e. ( {H} [,] {H3} )"
cosq23le0 = thm(
    "cosq23le0", "Real.cos__nonpos__of__pi__div__two__le__of__le",
    "The cosine is nonpositive between pi/2 and 3 pi/2.  Mathlib writes the "
    "upper bound as pi + pi/2.  Compare ~ cosq23lt0 .",
    f"|- ( {P3} -> {C} <_ 0 )",
    ivlre(P3, H, H3, [
        ("lo0", "halfpire", ""),
        ("t3", "3re", ""),
        ("hi0", "remulcli", "t3 lo0"),
    ]) + [
        ("hr", "a1i", "lo0", f"|- ( {P3} -> {H} e. RR )"),
        ("h3r", "a1i", "hi0", f"|- ( {P3} -> {H3} e. RR )"),
        ("pr0", "pire", ""),
        ("pr", "a1i", "pr0", f"|- ( {P3} -> _pi e. RR )"),
        ("hc", "recni", "lo0"),
        ("pc", "picn", ""),
        ("pd", "pidiv2halves", ""),
        ("y3", "subadd2i", "pc hc hc"),
        ("y4", "mpbir", "pd y3"),
        ("y5", "negeqi", "y4"),
        ("y6", "negsubdi2i", "pc hc"),
        ("y", "eqtr3i", "y6 y5"),
        ("d3", "df-3", ""),
        ("x1", "oveq1i", "d3", f"|- {H3} = ( ( 2 + 1 ) x. {H} )"),
        ("c2", "2cn", ""),
        ("c1", "ax-1cn", ""),
        ("x2", "adddiri", "c2 c1 hc"),
        ("x3", "2timesi", "hc"),
        ("x4", "eqtri", "x3 pd"),
        ("x5", "mullidi", "hc"),
        ("x6", "oveq12i", "x4 x5", f"|- ( ( 2 x. {H} ) + ( 1 x. {H} ) ) = "
         f"( _pi + {H} )"),
        ("x7", "addcomi", "pc hc"),
        ("x8", "eqtri", "x1 x2"),
        ("x9", "eqtri", "x8 x6"),
        ("x10", "eqtri", "x9 x7"),
        ("xx", "eqcomi", "x10"),
        ("h3c", "recni", "hi0"),
        ("xs", "subadd2i", "h3c pc hc"),
        ("x", "mpbir", "xx xs"),
        ("i0", "iccshftl", "y x", f"|- ( ( ( {H} e. RR /\\ {H3} e. RR ) /\\ "
         f"( A e. RR /\\ _pi e. RR ) ) -> ( {P3} <-> "
         f"( A - _pi ) e. ( -u {H} [,] {H} ) ) )"),
        ("i", "syl22anc", "hr h3r ar pr i0"),
        ("mm", "mpbid", "h i"),
        ("q0", "cosq14ge0", "", f"|- ( ( A - _pi ) e. ( -u {H} [,] {H} ) -> "
         "0 <_ ( cos ` ( A - _pi ) ) )"),
        ("q", "syl", "mm q0"),
        ("ac", "recnd", "ar"),
        ("g0", "cosmpi", "", f"|- ( A e. CC -> ( cos ` ( A - _pi ) ) = "
         f"-u {C} )"),
        ("g", "syl", "ac g0"),
        ("q2", "breqtrd", "q g"),
        ("c", "recoscld", "ar"),
        ("l", "le0neg1d", "c"),
        ("r", "mpbird", "q2 l"),
    ],
)

IH = f"( _i x. {H} )"
efmhalfpi = thm(
    "efmhalfpi", "Complex.exp__neg__pi__div__two__mul__I",
    "The exponential of ` -u _i ` times half of pi is ` -u _i ` .  Compare "
    "~ efhalfpi .",
    f"|- ( exp ` ( _i x. -u {H} ) ) = -u _i",
    [
        ("hr", "halfpire", ""),
        ("hc", "recni", "hr"),
        ("ic", "ax-icn", ""),
        ("m0", "mulneg2", "", f"|- ( ( _i e. CC /\\ {H} e. CC ) -> "
         f"( _i x. -u {H} ) = -u {IH} )"),
        ("m", "mp2an", "ic hc m0"),
        ("f", "fveq2i", "m", f"|- ( exp ` ( _i x. -u {H} ) ) = "
         f"( exp ` -u {IH} )"),
        ("ih", "mulcli", "ic hc"),
        ("n0", "efneg", "", f"|- ( {IH} e. CC -> ( exp ` -u {IH} ) = "
         f"( 1 / ( exp ` {IH} ) ) )"),
        ("n", "ax-mp", "ih n0"),
        ("e", "efhalfpi", ""),
        ("e2", "oveq2i", "e", f"|- ( 1 / ( exp ` {IH} ) ) = ( 1 / _i )"),
        ("ir", "irec", ""),
        ("g1", "eqtri", "f n"),
        ("g2", "eqtri", "g1 e2"),
        ("r", "eqtri", "g2 ir"),
    ],
)

E = "( exp ` A )"
IP = "( _i x. _pi )"
efaddipi = thm(
    "efaddipi", "Complex.exp__add__pi__mul__I",
    "Adding ` _i ` times pi negates the exponential.  Compare ~ efipi and "
    "~ efimpi .",
    f"|- ( A e. CC -> ( exp ` ( A + {IP} ) ) = -u {E} )",
    [
        ("a", "id", "", "|- ( A e. CC -> A e. CC )"),
        ("ic", "ax-icn", ""),
        ("pc", "picn", ""),
        ("ip0", "mulcli", "ic pc"),
        ("ip", "a1i", "ip0", f"|- ( A e. CC -> {IP} e. CC )"),
        ("e0", "efadd", "", f"|- ( ( A e. CC /\\ {IP} e. CC ) -> "
         f"( exp ` ( A + {IP} ) ) = ( {E} x. ( exp ` {IP} ) ) )"),
        ("e", "syl2anc", "a ip e0"),
        ("o0", "efipi", ""),
        ("o", "oveq2i", "o0", f"|- ( {E} x. ( exp ` {IP} ) ) = "
         f"( {E} x. -u 1 )"),
        ("ea", "efcld", "a"),
        ("n0", "neg1cn", ""),
        ("n1", "a1i", "n0", "|- ( A e. CC -> -u 1 e. CC )"),
        ("mc", "mulcomd", "ea n1"),
        ("mm", "mulm1d", "ea"),
        ("g1", "eqtrdi", "e o"),
        ("g2", "eqtrd", "g1 mc"),
        ("r", "eqtrd", "g2 mm"),
    ],
)

P6 = "( _pi / 6 )"
R3 = "( sqrt ` 3 )"
tan6thpi = thm(
    "tan6thpi", "Real.tan__pi__div__six",
    "The tangent of pi/6 is the reciprocal of the square root of 3.  "
    "Compare ~ sincos6thpi and ~ tan4thpi .",
    f"|- ( tan ` {P6} ) = ( 1 / {R3} )",
    [
        ("pc", "picn", ""),
        ("c6", "6cn", ""),
        ("r6", "6re", ""),
        ("p6", "6pos", ""),
        ("n6", "gt0ne0ii", "r6 p6"),
        ("q", "divcli", "pc c6 n6"),
        ("sc", "sincos6thpi", ""),
        ("s", "simpli", "sc"),
        ("c", "simpri", "sc"),
        ("r3", "3re", ""),
        ("z", "0re", ""),
        ("l0", "ltlei", "z r3", "|- ( 0 < 3 -> 0 <_ 3 )"),
        ("t3", "3pos", ""),
        ("l", "ax-mp", "t3 l0"),
        ("sr0", "sqrtcli", "r3"),
        ("sr", "ax-mp", "l sr0"),
        ("sg0", "sqrtgt0i", "r3"),
        ("sg", "ax-mp", "t3 sg0"),
        ("sn", "gt0ne0ii", "sr sg"),
        ("sq", "recni", "sr"),
        ("c2", "2cn", ""),
        ("n2", "2ne0", ""),
        ("dn", "divne0i", "sq c2 sn n2"),
        ("cn", "eqnetri", "c dn"),
        ("t0", "tanval", "", f"|- ( ( {P6} e. CC /\\ ( cos ` {P6} ) =/= 0 ) "
         f"-> ( tan ` {P6} ) = ( ( sin ` {P6} ) / ( cos ` {P6} ) ) )"),
        ("t", "mp2an", "q cn t0"),
        ("o", "oveq12i", "s c", f"|- ( ( sin ` {P6} ) / ( cos ` {P6} ) ) = "
         f"( ( 1 / 2 ) / ( {R3} / 2 ) )"),
        ("c1", "ax-1cn", ""),
        ("a2", "pm3.2i", "sq sn"),
        ("a3", "pm3.2i", "c2 n2"),
        ("d0", "divcan7", "", f"|- ( ( 1 e. CC /\\ ( {R3} e. CC /\\ "
         f"{R3} =/= 0 ) /\\ ( 2 e. CC /\\ 2 =/= 0 ) ) -> "
         f"( ( 1 / 2 ) / ( {R3} / 2 ) ) = ( 1 / {R3} ) )"),
        ("d", "mp3an", "c1 a2 a3 d0"),
        ("g", "eqtri", "t o"),
        ("r", "eqtri", "g d"),
    ],
)

ALL = [
    sinq12sqrt, cosq14sqrt, sinsubkpi, cossubkpi, tanmpi, tanpim, tanpi,
    tansubkpi, cosk2pippi, sinnegle0, cosq23le0, efmhalfpi, efaddipi,
    tan6thpi,
]
