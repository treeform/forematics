"""Sine, cosine and tangent with pi: shifts by a quarter and a half
period, integer multiples of pi, signs on intervals of negative numbers and
the zeros of the sine and of ` ( ( cos ` A ) - 1 ) ` near 0."""
AUTHOR = "opus"
MBASIC = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"

H = "( _pi / 2 )"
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


twopipos = thm(
    "2pipos", "Real.two__pi__pos",
    "Two times pi is positive.  Compare ~ pipos .",
    "|- 0 < ( 2 x. _pi )",
    [
        ("a", "2re", ""),
        ("b", "pire", ""),
        ("c", "2pos", ""),
        ("d", "pipos", ""),
        ("r", "mulgt0ii", "a b c d"),
    ],
)


def halfshift(label, lean, text, fn, rhs, lem, neg):
    """` ( fn ` ( A - ( _pi / 2 ) ) ) ` through ` lem ` at the negation."""
    X = f"( {H} - A )"
    first = f"( {fn} ` -u {X} )"
    steps = [
        ("a", "id", "", "|- ( A e. CC -> A e. CC )"),
        ("h0", "halfpire", ""),
        ("h1", "recni", "h0"),
        ("h", "a1i", "h1", f"|- ( A e. CC -> {H} e. CC )"),
        ("x", "subcld", "h a"),
        ("n", "negsubdi2d", "h a"),
        ("f", "fveq2d", "n", f"|- ( A e. CC -> {first} = "
         f"( {fn} ` ( A - {H} ) ) )"),
        ("g0", fn + "neg", "", f"|- ( {X} e. CC -> {first} = "
         + (f"-u ( {fn} ` {X} ) )" if neg else f"( {fn} ` {X} ) )")),
        ("g", "syl", "x g0"),
        ("k0", lem, "", f"|- ( A e. CC -> ( {fn} ` {X} ) = "
         + ("( cos ` A ) )" if fn == "sin" else "( sin ` A ) )")),
    ]
    if neg:
        steps.append(("k", "negeqd", "k0", f"|- ( A e. CC -> -u ( {fn} ` "
                      f"{X} ) = {rhs} )"))
    steps += [
        ("e", "eqtr3d", "f g"),
        ("r", "eqtrd", "e k" if neg else "e k0"),
    ]
    return thm(
        label, lean, text,
        f"|- ( A e. CC -> ( {fn} ` ( A - {H} ) ) = {rhs} )",
        steps,
    )


sinmhalfpi = halfshift(
    "sinmhalfpi", "Real.sin__sub__pi__div__two",
    "The sine of a number less pi/2 is the negative of its cosine.  Mathlib "
    "has it for real and complex numbers.  Compare ~ sinhalfpim .",
    "sin", "-u ( cos ` A )", "sinhalfpim", True,
)

cosmhalfpi = halfshift(
    "cosmhalfpi", "Real.cos__sub__pi__div__two",
    "The cosine of a number less pi/2 is its sine.  Mathlib has it for real "
    "and complex numbers.  Compare ~ coshalfpim .",
    "cos", "( sin ` A )", "coshalfpim", False,
)

AP = "( A + _pi )"
tanppi = thm(
    "tanppi", "Complex.tan__add__pi",
    "The tangent has period pi.  Mathlib needs no hypothesis because its "
    "tangent is 0 where the cosine is 0.  Compare ~ sinppi and ~ cosppi .",
    f"|- ( {TC} -> ( tan ` {AP} ) = {T} )",
    [
        ("a", "simpl", "", f"|- ( {TC} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {TC} -> {C} =/= 0 )"),
        ("p0", "picn", ""),
        ("p", "a1i", "p0", f"|- ( {TC} -> _pi e. CC )"),
        ("ap", "addcld", "a p"),
        ("s", "sincld", "a"),
        ("c", "coscld", "a"),
        ("cp0", "cosppi", "", f"|- ( A e. CC -> ( cos ` {AP} ) = -u {C} )"),
        ("cp", "syl", "a cp0"),
        ("sp0", "sinppi", "", f"|- ( A e. CC -> ( sin ` {AP} ) = -u {S} )"),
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

coskpiexp = thm(
    "coskpiexp", "Real.cos__int__mul__pi",
    "The cosine of an integer multiple of pi is a power of -1.  This is "
    "~ demoivre at pi.  Compare ~ coskpi .",
    f"|- ( K e. ZZ -> ( cos ` {KP} ) = {M} )",
    [
        ("k", "id", "", "|- ( K e. ZZ -> K e. ZZ )"),
        ("p0", "picn", ""),
        ("p", "a1i", "p0", "|- ( K e. ZZ -> _pi e. CC )"),
        ("dm0", "demoivre", "", "|- ( ( _pi e. CC /\\ K e. ZZ ) -> "
         "( ( ( cos ` _pi ) + ( _i x. ( sin ` _pi ) ) ) ^ K ) = "
         f"( ( cos ` {KP} ) + ( _i x. ( sin ` {KP} ) ) ) )"),
        ("dm", "syl2anc", "p k dm0"),
        ("c1", "cospi", ""),
        ("s1", "sinpi", ""),
        ("s2", "oveq2i", "s1", "|- ( _i x. ( sin ` _pi ) ) = ( _i x. 0 )"),
        ("i0", "it0e0", ""),
        ("s3", "eqtri", "s2 i0"),
        ("c3", "oveq12i", "c1 s3", "|- ( ( cos ` _pi ) + "
         "( _i x. ( sin ` _pi ) ) ) = ( -u 1 + 0 )"),
        ("n0", "neg1cn", ""),
        ("c4", "addridi", "n0"),
        ("c5", "eqtri", "c3 c4"),
        ("c6", "oveq1i", "c5", "|- ( ( ( cos ` _pi ) + "
         f"( _i x. ( sin ` _pi ) ) ) ^ K ) = {M}"),
        ("g1", "eqtr3id", "c6 dm"),
        ("sk", "sinkpi", "", f"|- ( K e. ZZ -> ( sin ` {KP} ) = 0 )"),
        ("sk2", "oveq2d", "sk", f"|- ( K e. ZZ -> ( _i x. ( sin ` {KP} ) ) "
         "= ( _i x. 0 ) )"),
        ("sk3", "eqtrdi", "sk2 i0"),
        ("kc", "zcnd", "k"),
        ("kp", "mulcld", "kc p"),
        ("cc", "coscld", "kp"),
        ("sk4", "oveq2d", "sk3", f"|- ( K e. ZZ -> ( ( cos ` {KP} ) + "
         f"( _i x. ( sin ` {KP} ) ) ) = ( ( cos ` {KP} ) + 0 ) )"),
        ("ar", "addridd", "cc"),
        ("g2", "eqtrd", "g1 sk4"),
        ("g3", "eqtrd", "g2 ar"),
        ("r", "eqcomd", "g3"),
    ],
)

AK = f"( A + {KP} )"
AKC = "( A e. CC /\\ K e. ZZ )"


def addkpi(label, lean, text, fn):
    """` ( fn ` ( A + ( K x. _pi ) ) ) ` is a power of -1 times ` fn ` ."""
    F = f"( {fn} ` A )"
    steps = [
        ("a", "simpl", "", f"|- ( {AKC} -> A e. CC )"),
        ("z", "simpr", "", f"|- ( {AKC} -> K e. ZZ )"),
        ("kc", "zcnd", "z"),
        ("p0", "picn", ""),
        ("p", "a1i", "p0", f"|- ( {AKC} -> _pi e. CC )"),
        ("kp", "mulcld", "kc p"),
        ("s", "sincld", "a"),
        ("c", "coscld", "a"),
        ("ck0", "coskpiexp", "", f"|- ( K e. ZZ -> ( cos ` {KP} ) = {M} )"),
        ("ck", "syl", "z ck0"),
        ("sk0", "sinkpi", "", f"|- ( K e. ZZ -> ( sin ` {KP} ) = 0 )"),
        ("sk", "syl", "z sk0"),
        ("m0", "m1expcl", "", f"|- ( K e. ZZ -> {M} e. ZZ )"),
        ("mz", "syl", "z m0"),
        ("m", "zcnd", "mz"),
    ]
    if fn == "sin":
        steps += [
            ("sa0", "sinadd", "", f"|- ( ( A e. CC /\\ {KP} e. CC ) -> "
             f"( sin ` {AK} ) = ( ( {S} x. ( cos ` {KP} ) ) + "
             f"( {C} x. ( sin ` {KP} ) ) ) )"),
            ("sa", "syl2anc", "a kp sa0"),
            ("o1", "oveq2d", "ck", f"|- ( {AKC} -> ( {S} x. ( cos ` {KP} ) ) "
             f"= ( {S} x. {M} ) )"),
            ("o2", "oveq2d", "sk", f"|- ( {AKC} -> ( {C} x. ( sin ` {KP} ) ) "
             f"= ( {C} x. 0 ) )"),
            ("o3", "mul01d", "c"),
            ("o4", "eqtrd", "o2 o3"),
            ("o", "oveq12d", "o1 o4", f"|- ( {AKC} -> ( ( {S} x. ( cos ` "
             f"{KP} ) ) + ( {C} x. ( sin ` {KP} ) ) ) = ( ( {S} x. {M} ) + 0 "
             ") )"),
            ("fm", "mulcld", "s m"),
            ("ar", "addridd", "fm"),
            ("mc", "mulcomd", "s m"),
        ]
    else:
        steps += [
            ("sa0", "cosadd", "", f"|- ( ( A e. CC /\\ {KP} e. CC ) -> "
             f"( cos ` {AK} ) = ( ( {C} x. ( cos ` {KP} ) ) - "
             f"( {S} x. ( sin ` {KP} ) ) ) )"),
            ("sa", "syl2anc", "a kp sa0"),
            ("o1", "oveq2d", "ck", f"|- ( {AKC} -> ( {C} x. ( cos ` {KP} ) ) "
             f"= ( {C} x. {M} ) )"),
            ("o2", "oveq2d", "sk", f"|- ( {AKC} -> ( {S} x. ( sin ` {KP} ) ) "
             f"= ( {S} x. 0 ) )"),
            ("o3", "mul01d", "s"),
            ("o4", "eqtrd", "o2 o3"),
            ("o", "oveq12d", "o1 o4", f"|- ( {AKC} -> ( ( {C} x. ( cos ` "
             f"{KP} ) ) - ( {S} x. ( sin ` {KP} ) ) ) = ( ( {C} x. {M} ) - 0 "
             ") )"),
            ("fm", "mulcld", "c m"),
            ("ar", "subid1d", "fm"),
            ("mc", "mulcomd", "c m"),
        ]
    steps += [
        ("e1", "eqtrd", "sa o"),
        ("e2", "eqtrd", "e1 ar"),
        ("r", "eqtrd", "e2 mc"),
    ]
    return thm(
        label, lean, text,
        f"|- ( {AKC} -> ( {fn} ` {AK} ) = ( {M} x. {F} ) )",
        steps,
    )


sinaddkpi = addkpi(
    "sinaddkpi", "Real.sin__add__int__mul__pi",
    "Adding an integer multiple of pi multiplies the sine by a power of -1.  "
    "Mathlib states it for reals; here for complex numbers.  Compare "
    "~ abssinper .",
    "sin",
)

cosaddkpi = addkpi(
    "cosaddkpi", "Real.cos__add__int__mul__pi",
    "Adding an integer multiple of pi multiplies the cosine by a power of "
    "-1.  Mathlib states it for reals; here for complex numbers.  Compare "
    "~ cosper .",
    "cos",
)

tankpi = thm(
    "tankpi", "Complex.tan__int__mul__pi",
    "The tangent of an integer multiple of pi is 0.  Compare ~ sinkpi .",
    f"|- ( K e. ZZ -> ( tan ` {KP} ) = 0 )",
    [
        ("k", "id", "", "|- ( K e. ZZ -> K e. ZZ )"),
        ("kc", "zcnd", "k"),
        ("p0", "picn", ""),
        ("p", "a1i", "p0", "|- ( K e. ZZ -> _pi e. CC )"),
        ("kp", "mulcld", "kc p"),
        ("ck", "coskpiexp", "", f"|- ( K e. ZZ -> ( cos ` {KP} ) = {M} )"),
        ("n0", "neg1cn", ""),
        ("n1", "a1i", "n0", "|- ( K e. ZZ -> -u 1 e. CC )"),
        ("n2", "neg1ne0", ""),
        ("n3", "a1i", "n2", "|- ( K e. ZZ -> -u 1 =/= 0 )"),
        ("mn", "expne0d", "n1 n3 k"),
        ("cn", "eqnetrd", "ck mn"),
        ("t0", "tanval", "", f"|- ( ( {KP} e. CC /\\ ( cos ` {KP} ) =/= 0 ) "
         f"-> ( tan ` {KP} ) = ( ( sin ` {KP} ) / ( cos ` {KP} ) ) )"),
        ("t", "syl2anc", "kp cn t0"),
        ("sk", "sinkpi", "", f"|- ( K e. ZZ -> ( sin ` {KP} ) = 0 )"),
        ("o", "oveq1d", "sk", f"|- ( K e. ZZ -> ( ( sin ` {KP} ) / "
         f"( cos ` {KP} ) ) = ( 0 / ( cos ` {KP} ) ) )"),
        ("cc", "coscld", "kp"),
        ("d", "div0d", "cc cn"),
        ("e", "eqtrd", "t o"),
        ("r", "eqtrd", "e d"),
    ],
)

TK = "( A e. CC /\\ ( cos ` A ) =/= 0 /\\ K e. ZZ )"
tanaddkpi = thm(
    "tanaddkpi", "Complex.tan__add__int__mul__pi",
    "The tangent is unchanged by adding an integer multiple of pi.  Mathlib "
    "needs no hypothesis on the cosine.  Compare ~ tanppi .",
    f"|- ( {TK} -> ( tan ` {AK} ) = {T} )",
    [
        ("a", "simp1", "", f"|- ( {TK} -> A e. CC )"),
        ("n", "simp2", "", f"|- ( {TK} -> {C} =/= 0 )"),
        ("z", "simp3", "", f"|- ( {TK} -> K e. ZZ )"),
        ("kc", "zcnd", "z"),
        ("p0", "picn", ""),
        ("p", "a1i", "p0", f"|- ( {TK} -> _pi e. CC )"),
        ("kp", "mulcld", "kc p"),
        ("ap", "addcld", "a kp"),
        ("s", "sincld", "a"),
        ("c", "coscld", "a"),
        ("ca0", "cosaddkpi", "", f"|- ( {AKC} -> ( cos ` {AK} ) = "
         f"( {M} x. {C} ) )"),
        ("ca", "syl2anc", "a z ca0"),
        ("sa0", "sinaddkpi", "", f"|- ( {AKC} -> ( sin ` {AK} ) = "
         f"( {M} x. {S} ) )"),
        ("sa", "syl2anc", "a z sa0"),
        ("m0", "m1expcl", "", f"|- ( K e. ZZ -> {M} e. ZZ )"),
        ("mz", "syl", "z m0"),
        ("m", "zcnd", "mz"),
        ("n0", "neg1cn", ""),
        ("n1", "a1i", "n0", f"|- ( {TK} -> -u 1 e. CC )"),
        ("n2", "neg1ne0", ""),
        ("n3", "a1i", "n2", f"|- ( {TK} -> -u 1 =/= 0 )"),
        ("mn", "expne0d", "n1 n3 z"),
        ("mcn", "mulne0d", "m c mn n"),
        ("cn", "eqnetrd", "ca mcn"),
        ("t0", "tanval", "", f"|- ( ( {AK} e. CC /\\ ( cos ` {AK} ) =/= 0 ) "
         f"-> ( tan ` {AK} ) = ( ( sin ` {AK} ) / ( cos ` {AK} ) ) )"),
        ("t", "syl2anc", "ap cn t0"),
        ("o", "oveq12d", "sa ca", f"|- ( {TK} -> ( ( sin ` {AK} ) / "
         f"( cos ` {AK} ) ) = ( ( {M} x. {S} ) / ( {M} x. {C} ) ) )"),
        ("d", "divcan5d", "s c m n mn"),
        ("tv0", "tanval", "", f"|- ( {TC} -> {T} = ( {S} / {C} ) )"),
        ("tv", "syl2anc", "a n tv0"),
        ("e1", "eqtrd", "t o"),
        ("e2", "eqtrd", "e1 d"),
        ("r", "eqtr4d", "e2 tv"),
    ],
)


def negivl(ph, lo, lohyp, locn, lore):
    """Steps from ` A e. ( -u lo (,) 0 ) ` to ` -u A e. ( 0 (,) lo ) ` ."""
    return [
        ("h", "id", "", f"|- ( {ph} -> {ph} )"),
        ("ar", "elioore", "", f"|- ( {ph} -> A e. RR )"),
    ] + lore + [
        ("nl", "a1i", "nl0", f"|- ( {ph} -> -u {lo} e. RR )"),
        ("z0", "0re", ""),
        ("z", "a1i", "z0", f"|- ( {ph} -> 0 e. RR )"),
        ("i0", "iooneg", "", f"|- ( ( -u {lo} e. RR /\\ 0 e. RR /\\ A e. RR ) "
         f"-> ( A e. ( -u {lo} (,) 0 ) <-> -u A e. ( -u 0 (,) -u -u {lo} ) "
         ") )"),
        ("i", "syl3anc", "nl z ar i0"),
        ("m", "mpbid", "h i"),
        ("e1", "neg0", ""),
    ] + lohyp + [
        ("e2", "negnegi", locn),
        ("e3", "oveq12i", "e1 e2", f"|- ( -u 0 (,) -u -u {lo} ) = "
         f"( 0 (,) {lo} )"),
        ("m2", "eleqtrdi", "m e3"),
        ("ac", "recnd", "ar"),
    ]


PH1 = "A e. ( -u _pi (,) 0 )"
sinneglt0 = thm(
    "sinneglt0", "Real.sin__neg__of__neg__of__neg__pi__lt",
    "The sine is negative between -pi and 0.  Compare ~ sinq12gt0 and "
    "~ sinq34lt0t .",
    f"|- ( {PH1} -> {S} < 0 )",
    negivl(PH1, "_pi", [("pc", "picn", "")], "pc",
           [("pre", "pire", ""), ("nl0", "renegcli", "pre")]) + [
        ("q0", "sinq12gt0", "", "|- ( -u A e. ( 0 (,) _pi ) -> "
         "0 < ( sin ` -u A ) )"),
        ("q", "syl", "m2 q0"),
        ("g0", "sinneg", "", f"|- ( A e. CC -> ( sin ` -u A ) = -u {S} )"),
        ("g", "syl", "ac g0"),
        ("q2", "breqtrd", "q g"),
        ("s", "resincld", "ar"),
        ("l", "lt0neg1d", "s"),
        ("r", "mpbird", "q2 l"),
    ],
)

PH2 = f"A e. ( -u {H} (,) 0 )"
tanneglt0 = thm(
    "tanneglt0", "Real.tan__neg__of__neg__of__pi__div__two__lt",
    "The tangent is negative between -pi/2 and 0.  Compare ~ tanrpcl .",
    f"|- ( {PH2} -> {T} < 0 )",
    negivl(PH2, H, [("hr", "halfpire", ""), ("hc", "recni", "hr")], "hc",
           [("nl0", "neghalfpire", "")]) + [
        ("q0", "sincosq1sgn", "", f"|- ( -u A e. ( 0 (,) {H} ) -> "
         "( 0 < ( sin ` -u A ) /\\ 0 < ( cos ` -u A ) ) )"),
        ("q", "syl", "m2 q0"),
        ("q2", "simprd", "q"),
        ("g0", "cosneg", "", f"|- ( A e. CC -> ( cos ` -u A ) = {C} )"),
        ("g", "syl", "ac g0"),
        ("q3", "breqtrd", "q2 g"),
        ("cn", "gt0ne0d", "q3"),
        ("t0", "tanrpcl", "", f"|- ( -u A e. ( 0 (,) {H} ) -> "
         "( tan ` -u A ) e. RR+ )"),
        ("t", "syl", "m2 t0"),
        ("t2", "rpgt0d", "t"),
        ("tn0", "tanneg", "", f"|- ( {TC} -> ( tan ` -u A ) = -u {T} )"),
        ("tn", "syl2anc", "ac cn tn0"),
        ("t3", "breqtrd", "t2 tn"),
        ("tr0", "retancl", "", f"|- ( ( A e. RR /\\ {C} =/= 0 ) -> "
         f"{T} e. RR )"),
        ("tr", "syl2anc", "ar cn tr0"),
        ("l", "lt0neg1d", "tr"),
        ("r", "mpbird", "t3 l"),
    ],
)

H3 = f"( 3 x. {H} )"
PH3 = f"A e. ( {H} (,) {H3} )"
cosq23lt0 = thm(
    "cosq23lt0", "Real.cos__neg__of__pi__div__two__lt__of__lt",
    "The cosine is negative between pi/2 and 3 pi/2.  Mathlib writes the "
    "upper bound as pi + pi/2.  Compare ~ sincosq2sgn and ~ sincosq3sgn .",
    f"|- ( {PH3} -> {C} < 0 )",
    [
        ("h", "id", "", f"|- ( {PH3} -> {PH3} )"),
        ("ar", "elioore", "", f"|- ( {PH3} -> A e. RR )"),
        ("pr0", "pire", ""),
        ("pr", "a1i", "pr0", f"|- ( {PH3} -> _pi e. RR )"),
        ("nh0", "neghalfpire", ""),
        ("nh", "a1i", "nh0", f"|- ( {PH3} -> -u {H} e. RR )"),
        ("hr0", "halfpire", ""),
        ("hr", "a1i", "hr0", f"|- ( {PH3} -> {H} e. RR )"),
        ("i0", "iooshf", "", f"|- ( ( ( A e. RR /\\ _pi e. RR ) /\\ "
         f"( -u {H} e. RR /\\ {H} e. RR ) ) -> ( ( A - _pi ) e. "
         f"( -u {H} (,) {H} ) <-> A e. ( ( -u {H} + _pi ) (,) "
         f"( {H} + _pi ) ) ) )"),
        ("i", "syl22anc", "ar pr nh hr i0"),
        ("hc", "recni", "hr0"),
        ("pc", "picn", ""),
        ("nhc", "negcli", "hc"),
        ("y1", "addcomi", "nhc pc"),
        ("y2", "negsubi", "pc hc"),
        ("y3", "subadd2i", "pc hc hc"),
        ("pd", "pidiv2halves", ""),
        ("y4", "mpbir", "pd y3"),
        ("y5", "eqtri", "y1 y2"),
        ("y", "eqtri", "y5 y4"),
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
        ("x", "eqcomi", "x10"),
        ("ee", "oveq12i", "y x", f"|- ( ( -u {H} + _pi ) (,) ( {H} + _pi ) ) "
         f"= ( {H} (,) {H3} )"),
        ("ee2", "eleq2i", "ee", f"|- ( A e. ( ( -u {H} + _pi ) (,) "
         f"( {H} + _pi ) ) <-> {PH3} )"),
        ("i2", "bitrdi", "i ee2"),
        ("m", "mpbird", "h i2"),
        ("q0", "cosq14gt0", "", f"|- ( ( A - _pi ) e. ( -u {H} (,) {H} ) -> "
         "0 < ( cos ` ( A - _pi ) ) )"),
        ("q", "syl", "m q0"),
        ("ac", "recnd", "ar"),
        ("g0", "cosmpi", "", f"|- ( A e. CC -> ( cos ` ( A - _pi ) ) = "
         f"-u {C} )"),
        ("g", "syl", "ac g0"),
        ("q2", "breqtrd", "q g"),
        ("c", "recoscld", "ar"),
        ("l", "lt0neg1d", "c"),
        ("r", "mpbird", "q2 l"),
    ],
)


def zeroiff(label, lean, text, P, pre, ppos, fn, val, eqlem, val0):
    """Inside ` ( -u P (,) P ) ` , ` ( fn ` A ) = val ` iff ` A = 0 ` ."""
    ph = f"A e. ( -u {P} (,) {P} )"
    F = f"( {fn} ` A )"
    Q = f"( A / {P} )"
    E = f"{F} = {val}"
    return thm(
        label, lean, text,
        f"|- ( {ph} -> ( {E} <-> A = 0 ) )",
        [
            ("h", "id", "", f"|- ( {ph} -> {ph} )"),
            ("ar", "elioore", "", f"|- ( {ph} -> A e. RR )"),
            ("ac", "recnd", "ar"),
            ("pr0", pre, ""),
            ("pr", "a1i", "pr0", f"|- ( {ph} -> {P} e. RR )"),
            ("pp0", ppos, ""),
            ("pp", "a1i", "pp0", f"|- ( {ph} -> 0 < {P} )"),
            ("prp", "elrpd", "pr pp"),
            ("pc", "rpcnd", "prp"),
            ("pn", "rpne0d", "prp"),
            ("pg", "rpge0d", "prp"),
            ("ord", "eliooord", "", f"|- ( {ph} -> ( -u {P} < A /\\ A < {P} ) )"),
            ("al0", "abslt", "", f"|- ( ( A e. RR /\\ {P} e. RR ) -> "
             f"( ( abs ` A ) < {P} <-> ( -u {P} < A /\\ A < {P} ) ) )"),
            ("al", "syl2anc", "ar pr al0"),
            ("alt", "mpbird", "ord al"),
            ("ad", "absdivd", "ac pc pn"),
            ("ap0", "absid", "", f"|- ( ( {P} e. RR /\\ 0 <_ {P} ) -> "
             f"( abs ` {P} ) = {P} )"),
            ("ap", "syl2anc", "pr pg ap0"),
            ("ad2", "oveq2d", "ap", f"|- ( {ph} -> ( ( abs ` A ) / "
             f"( abs ` {P} ) ) = ( ( abs ` A ) / {P} ) )"),
            ("ad3", "eqtrd", "ad ad2"),
            ("abr", "abscld", "ac"),
            ("dl0", "divlt1lt", "", f"|- ( ( ( abs ` A ) e. RR /\\ {P} e. RR+ "
             f") -> ( ( ( abs ` A ) / {P} ) < 1 <-> ( abs ` A ) < {P} ) )"),
            ("dl", "syl2anc", "abr prp dl0"),
            ("dlt", "mpbird", "alt dl"),
            ("u", "eqbrtrd", "ad3 dlt"),
            ("e0", eqlem, "", f"|- ( A e. CC -> ( {E} <-> {Q} e. ZZ ) )"),
            ("e", "syl", "ac e0"),
            ("f1", "biimpa", "e"),
            ("z0", "zabs0b", "", f"|- ( {Q} e. ZZ -> ( ( abs ` {Q} ) < 1 "
             f"<-> {Q} = 0 ) )"),
            ("f2", "syl", "f1 z0"),
            ("ua", "adantr", "u", f"|- ( ( {ph} /\\ {E} ) -> "
             f"( abs ` {Q} ) < 1 )"),
            ("f3", "mpbid", "ua f2"),
            ("dq", "diveq0ad", "ac pc pn"),
            ("dqa", "adantr", "dq", f"|- ( ( {ph} /\\ {E} ) -> ( {Q} = 0 "
             "<-> A = 0 ) )"),
            ("f4", "mpbid", "f3 dqa"),
            ("b1", "simpr", "", f"|- ( ( {ph} /\\ A = 0 ) -> A = 0 )"),
            ("b2", "fveq2d", "b1", f"|- ( ( {ph} /\\ A = 0 ) -> {F} = "
             f"( {fn} ` 0 ) )"),
            ("v0", val0, ""),
            ("b3", "eqtrdi", "b2 v0"),
            ("r", "impbida", "f4 b3"),
        ],
    )


sineq0b = zeroiff(
    "sineq0b", "Real.sin__eq__zero__iff__of__lt__of__lt",
    "Between -pi and pi, the sine is 0 only at 0.  Compare ~ sineq0 .",
    "_pi", "pire", "pipos", "sin", "0", "sineq0", "sin0",
)

coseq1b = zeroiff(
    "coseq1b", "Real.cos__eq__one__iff__of__lt__of__lt",
    "Between -2 pi and 2 pi, the cosine is 1 only at 0.  Compare ~ coseq1 .",
    "( 2 x. _pi )", "2pire", "2pipos", "cos", "1", "coseq1", "cos0",
)

ALL = [
    twopipos, sinmhalfpi, cosmhalfpi, tanppi, coskpiexp, sinaddkpi,
    cosaddkpi, tankpi, tanaddkpi, sinneglt0, tanneglt0, cosq23lt0, sineq0b,
    coseq1b,
]
