"""Squares of sums, parity of powers and self-inverse units in rings.

Powers in a ring are group multiples in its multiplicative monoid,
` .^ = ( .g ` ( mulGrp ` R ) ) `, so ` ( 2 .^ X ) ` is Lean's ` a ^ 2 `.
The ring numeral two is ` ( .1. .+ .1. ) ` , as in ~ ringo2times .
"""
AUTHOR = "opus"
RCOMM = "Mathlib.Algebra.Ring.Commute"
RDEFS = "Mathlib.Algebra.Ring.Defs"
RPAR = "Mathlib.Algebra.Ring.Parity"
MG = "( mulGrp ` R )"
POW = f"( .g ` {MG} )"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "t": "|- .x. = ( .r ` R )",
    "p": "|- .+ = ( +g ` R )",
    "m": "|- .- = ( -g ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "n": "|- N = ( invg ` R )",
    "u": "|- U = ( Unit ` R )",
    "i": "|- I = ( invr ` R )",
    "e": f"|- .^ = {POW}",
    "r": "|- ( ph -> R e. Ring )",
    "c": "|- ( ph -> R e. CRing )",
    "dm": "|- ( ph -> R e. Domn )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "xu": "|- ( ph -> X e. U )",
    "k": "|- ( ph -> K e. NN0 )",
    "ev": "|- ( ph -> 2 || K )",
    "od": "|- ( ph -> -. 2 || K )",
    "xy": "|- ( ph -> ( X .x. Y ) = ( Y .x. X ) )",
}

# Internal stand-ins for symbols that do not occur in a statement.
BS = "( Base ` R )"
T = "( .r ` R )"
ONE = "( 1r ` R )"
ZR = "( 0g ` R )"
NG = "( invg ` R )"
N1 = "( N ` .1. )"
D = "( .1. .+ .1. )"
DX = f"( {D} .x. X )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem in deduction form."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


def mgp(b="b", t="t"):
    """Supplies the base set and operation of the multiplicative monoid."""
    return eqid("mg", MG) + [
        ("mb", "mgpbas", f"mg {b}"),
        ("mp", "mgpplusg", f"mg {t}"),
    ]


def sq(n, v, hv, mul=".x.", base="B"):
    """Proves ` ( 2 .^ v ) = ( v .x. v ) ` as step ` n `."""
    return [
        (n + "0", "mulg2", "mb e mp",
         f"|- ( {v} e. {base} -> ( 2 .^ {v} ) = ( {v} {mul} {v} ) )"),
        (n, "syl", f"{hv} {n}0"),
    ]


ringtimes2 = thm(
    "ringtimes2", "mul__two", RDEFS,
    "An element of a ring times two is the element plus itself.  Compare "
    "~ ringo2times .",
    "b p t o r x", f"( X .x. {D} ) = ( X .+ X )",
    [
        ("one", "ringidcld", "b o r"),
        ("di", "ringdid", "b p t r x one one"),
        ("ri", "ringridmd", "b t o r x"),
        ("rr", "oveq12d", "ri ri", "|- ( ph -> ( ( X .x. .1. ) .+ "
         "( X .x. .1. ) ) = ( X .+ X ) )"),
        ("qed", "eqtrd", "di rr"),
    ],
)

XX, XY, YY = "( X .x. X )", "( X .x. Y )", "( Y .x. Y )"
SQRHS = f"( ( ( 2 .^ X ) .+ ( {DX} .x. Y ) ) .+ ( 2 .^ Y ) )"

ringsqaddcom = thm(
    "ringsqaddcom", "Commute.add__sq", RCOMM,
    "The square of a sum of two commuting elements of a ring.  Compare "
    "~ ringdi22 .",
    "b p t o e r x y xy", f"( 2 .^ ( X .+ Y ) ) = {SQRHS}",
    mgp() + [
        ("g", "ringgrpd", "r"),
        ("s", "grpcld", "b p g x y"),
    ] + sq("a", "( X .+ Y )", "s") + [
        ("d22", "ringdi22", "b p t r x y x y"),
        ("yx", "eqcomd", "xy"),
        ("o1", "oveq2d", "yx", f"|- ( ph -> ( {XX} .+ ( Y .x. X ) ) = "
         f"( {XX} .+ {XY} ) )"),
        ("o2", "oveq1d", "o1", f"|- ( ph -> ( ( {XX} .+ ( Y .x. X ) ) .+ "
         f"( {XY} .+ {YY} ) ) = ( ( {XX} .+ {XY} ) .+ ( {XY} .+ {YY} ) ) )"),
        ("xxc", "ringcld", "b t r x x"),
        ("xyc", "ringcld", "b t r x y"),
        ("yyc", "ringcld", "b t r y y"),
        ("xyyy", "grpcld", "b p g xyc yyc"),
        ("xyxy", "grpcld", "b p g xyc xyc"),
        ("as1", "grpassd", "b p g xxc xyc xyyy"),
        ("as2", "grpassd", "b p g xyc xyc yyc"),
        ("as3", "grpassd", "b p g xxc xyxy yyc"),
        ("one", "ringidcld", "b o r"),
        ("dd", "grpcld", "b p g one one"),
        ("t20", "ringo2times", "b p t o", f"|- ( ( R e. Ring /\\ {XY} e. B ) "
         f"-> ( {XY} .+ {XY} ) = ( {D} .x. {XY} ) )"),
        ("t2", "syl2anc", "r xyc t20"),
        ("ass", "ringassd", "b t r dd x y"),
        ("t3", "eqtr4d", "t2 ass"),
    ] + sq("sx", "X", "x") + sq("sy", "Y", "y") + [
        ("sxr", "eqcomd", "sx"),
        ("syr", "eqcomd", "sy"),
        ("f1", "oveq12d", "sxr t3", f"|- ( ph -> ( {XX} .+ ( {XY} .+ {XY} ) ) "
         f"= ( ( 2 .^ X ) .+ ( {DX} .x. Y ) ) )"),
        ("f2", "oveq12d", "f1 syr", f"|- ( ph -> ( ( {XX} .+ ( {XY} .+ {XY} ) "
         f") .+ {YY} ) = {SQRHS} )"),
        ("c1", "eqtrd", "a d22"),
        ("c2", "eqtrd", "c1 o2"),
        ("c3", "eqtrd", "c2 as1"),
        ("as2r", "eqcomd", "as2"),
        ("c4o", "oveq2d", "as2r", f"|- ( ph -> ( {XX} .+ ( {XY} .+ ( {XY} .+ "
         f"{YY} ) ) ) = ( {XX} .+ ( ( {XY} .+ {XY} ) .+ {YY} ) ) )"),
        ("c4", "eqtrd", "c3 c4o"),
        ("c5", "eqtr4d", "c4 as3"),
        ("qed", "eqtrd", "c5 f2"),
    ],
)

crngsqadd = thm(
    "crngsqadd", "add__sq", RDEFS,
    "The square of a sum of two elements of a commutative ring.  Compare "
    "~ ringsqaddcom .",
    "b p t o e c x y", f"( 2 .^ ( X .+ Y ) ) = {SQRHS}",
    [
        ("r", "crngringd", "c"),
        ("cm", "crngcomd", "b t c x y"),
        ("qed", "ringsqaddcom", "b p t o e r x y cm"),
    ],
)

NY = f"( {NG} ` Y )"
SUBRHS = f"( ( ( 2 .^ X ) .- ( {DX} .x. Y ) ) .+ ( 2 .^ Y ) )"

ringsubsqcom = thm(
    "ringsubsqcom", "Commute.sub__sq", RCOMM,
    "The square of a difference of two commuting elements of a ring.  "
    "Compare ~ ringsqaddcom .",
    "b p t m o e r x y xy", f"( 2 .^ ( X .- Y ) ) = {SUBRHS}",
    eqid("n", NG) + mgp() + [
        ("g", "ringgrpd", "r"),
        ("ny", "grpinvcld", "b n g y"),
        ("m2", "ringmneg2", "b t n r x y"),
        ("m1", "ringmneg1", "b t n r y x"),
        ("fx", "fveq2d", "xy", f"|- ( ph -> ( {NG} ` {XY} ) = "
         f"( {NG} ` ( Y .x. X ) ) )"),
        ("cm", "3eqtr4d", "fx m2 m1"),
        ("s", "ringsqaddcom", "b p t o e r x ny cm"),
        ("sv0", "grpsubval", "b p n m", f"|- ( ( X e. B /\\ Y e. B ) -> "
         f"( X .- Y ) = ( X .+ {NY} ) )"),
        ("sv", "syl2anc", "x y sv0"),
        ("sl", "oveq2d", "sv", f"|- ( ph -> ( 2 .^ ( X .- Y ) ) = "
         f"( 2 .^ ( X .+ {NY} ) ) )"),
        ("one", "ringidcld", "b o r"),
        ("dd", "grpcld", "b p g one one"),
        ("dx", "ringcld", "b t r dd x"),
        ("dxy", "ringcld", "b t r dx y"),
        ("m3", "ringmneg2", "b t n r dx y"),
    ] + sq("sx", "X", "x") + [
        ("xx", "ringcld", "b t r x x"),
        ("px", "eqeltrd", "sx xx"),
        ("sv20", "grpsubval", "b p n m", f"|- ( ( ( 2 .^ X ) e. B /\\ "
         f"( {DX} .x. Y ) e. B ) -> ( ( 2 .^ X ) .- ( {DX} .x. Y ) ) = "
         f"( ( 2 .^ X ) .+ ( {NG} ` ( {DX} .x. Y ) ) ) )"),
        ("sv2", "syl2anc", "px dxy sv20"),
        ("ns", "ringnegsq", "b n e r y"),
        ("q1", "oveq2d", "m3", f"|- ( ph -> ( ( 2 .^ X ) .+ ( {DX} .x. {NY} "
         f") ) = ( ( 2 .^ X ) .+ ( {NG} ` ( {DX} .x. Y ) ) ) )"),
        ("q2", "eqtr4d", "q1 sv2"),
        ("q3", "oveq12d", "q2 ns", f"|- ( ph -> ( ( ( 2 .^ X ) .+ ( {DX} .x. "
         f"{NY} ) ) .+ ( 2 .^ {NY} ) ) = {SUBRHS} )"),
        ("qed", "3eqtrd", "sl s q3"),
    ],
)

crngsubsq = thm(
    "crngsubsq", "sub__sq", RCOMM,
    "The square of a difference of two elements of a commutative ring.  "
    "Compare ~ ringsubsqcom .",
    "b p t m o e c x y", f"( 2 .^ ( X .- Y ) ) = {SUBRHS}",
    [
        ("r", "crngringd", "c"),
        ("cm", "crngcomd", "b t c x y"),
        ("qed", "ringsubsqcom", "b p t m o e r x y cm"),
    ],
)


def neg1par(label, lean, text, hyp, val, modlem, modval, mulglem, mulghyps):
    """A power of the negative of the unity with even or odd exponent."""
    return thm(
        label, lean, RPAR, text, f"o n e r k {hyp}",
        f"( K .^ {N1} ) = {val}",
        eqid("b", BS) + eqid("t", T) + mgp() + [
            ("g", "ringgrpd", "r"),
            ("one", "ringidcld", "b o r"),
            ("n1", "grpinvcld", "b n g one"),
            ("id", "ringidval", "mg o"),
            ("md", "ringneg1expmod", "o n e r k"),
            ("kz", "nn0zd", "k"),
            ("e00", modlem, "", f"|- ( K e. ZZ -> ( ( K mod 2 ) = {modval} "
             f"<-> {'' if hyp == 'ev' else '-. '}2 || K ) )"),
            ("e0", "syl", "kz e00"),
            ("m0", "mpbird", f"{hyp} e0"),
            ("f", "oveq1d", "m0", f"|- ( ph -> ( ( K mod 2 ) .^ {N1} ) = "
             f"( {modval} .^ {N1} ) )"),
            ("z0", mulglem, mulghyps, f"|- ( {N1} e. {BS} -> "
             f"( {modval} .^ {N1} ) = {val} )"),
            ("z", "syl", "n1 z0"),
            ("qed", "3eqtrd", "md f z"),
        ],
    )


ringneg1expev = neg1par(
    "ringneg1expev", "Even.neg__one__pow",
    "An even power of the negative of the ring unity is the ring unity.  "
    "Compare ~ ringneg1expmod .",
    "ev", ".1.", "mod2eq0even", "0", "mulg0", "mb id e",
)

ringneg1expodd = neg1par(
    "ringneg1expodd", "Odd.neg__one__pow",
    "An odd power of the negative of the ring unity is the negative of the "
    "ring unity.  Compare ~ ringneg1expmod .",
    "od", N1, "mod2eq1n2dvds", "1", "mulg1", "mb e",
)

N1I = f"( N ` {ONE} )"


def negpar(label, lean, text, hyp, concl, last, val):
    """A power of a negative with even or odd exponent."""
    return thm(
        label, lean, RPAR, text, f"b n e r x k {hyp}", concl,
        eqid("t", T) + eqid("o", ONE) + mgp() + [
            ("a", "ringnegexp", "b t o n e r x k"),
            ("c", f"ringneg1exp{'ev' if hyp == 'ev' else 'odd'}",
             f"o n e r k {hyp}"),
            ("f", "oveq1d", "c", f"|- ( ph -> ( ( K .^ {N1I} ) {T} "
             f"( K .^ X ) ) = ( {val} {T} ( K .^ X ) ) )"),
            ("mnd0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
            ("mnd", "syl", "r mnd0"),
            ("px0", "mulgnn0cl", "mb e", f"|- ( ( {MG} e. Mnd /\\ K e. NN0 "
             "/\\ X e. B ) -> ( K .^ X ) e. B )"),
            ("px", "syl3anc", "mnd k x px0"),
            ("l", last, "b t o n r px" if hyp == "od" else "b t o r px"),
            ("qed", "3eqtrd", "a f l"),
        ],
    )


ringnegexpev = negpar(
    "ringnegexpev", "Even.neg__pow",
    "An even power of the negative of an element of a ring is the same "
    "power of the element.  Compare ~ ringnegexp .",
    "ev", "( K .^ ( N ` X ) ) = ( K .^ X )", "ringlidmd", ONE,
)

ringnegexpodd = negpar(
    "ringnegexpodd", "Odd.neg__pow",
    "An odd power of the negative of an element of a ring is the negative "
    "of the same power of the element.  Compare ~ ringnegexp .",
    "od", "( K .^ ( N ` X ) ) = ( N ` ( K .^ X ) )", "ringnegl", N1I,
)

unitinvself = thm(
    "unitinvself", "Units.inv__eq__self__iff", RCOMM,
    "A unit of a domain is its own inverse iff it is the ring unity or its "
    "negative.  Mathlib states it for rings without zero divisors.  Compare "
    "~ domnmsqeq1 .",
    "b t o u i n dm xu", "( ( I ` X ) = X <-> ( X = .1. \\/ X = "
    f"{N1} ) )",
    eqid("0", ZR) + [
        ("r0", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
        ("r", "syl", "dm r0"),
        ("us", "unitss", "b u"),
        ("x", "sselid", "us xu"),
        ("a", "unitrinveq", "b t o u i r xu x", "|- ( ph -> ( ( X .x. X ) "
         "= .1. <-> ( I ` X ) = X ) )"),
        ("c", "domnmsqeq1", "b 0 t o n dm x"),
        ("qed", "bitr3d", "a c"),
    ],
)

ALL = [
    ringtimes2, ringsqaddcom, crngsqadd, ringsubsqcom, crngsubsq,
    ringneg1expev, ringneg1expodd, ringnegexpev, ringnegexpodd, unitinvself,
]
