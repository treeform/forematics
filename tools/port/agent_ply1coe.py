"""Coefficients of univariate polynomials and constants, from Mathlib."""
AUTHOR = "opus"
BASIC = "Mathlib.Algebra.Polynomial.Basic"
COEFF = "Mathlib.Algebra.Polynomial.Coeff"
HP = ("p", "|- P = ( Poly1 ` R )")
HX = ("x", "|- X = ( var1 ` R )")
HN = ("n", "|- N = ( mulGrp ` P )")
HE = ("e", "|- .^ = ( .g ` N )")
HZ = ("z", "|- .0. = ( 0g ` R )")
HU = ("u", "|- .1. = ( 1r ` R )")
HB = ("b", "|- B = ( Base ` P )")
G = "( .g ` ( mulGrp ` P ) )"
MX = f"( 1 {G} X )"


def dvs(names):
    """Returns the distinct variable lines for the bound variable ` x ` ."""
    return [f"$d x {v} $." for v in names]


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def vr1one(ph, r):
    """Returns steps proving ` ( 1 .^ X ) = X ` under ` ph ` ."""
    return [
        eqid("ne", "( mulGrp ` P )"),
        eqid("ee", G),
        eqid("be", "( Base ` P )"),
        ("mb", "mgpbas", "ne be",
         "|- ( Base ` P ) = ( Base ` ( mulGrp ` P ) )"),
        ("m1i", "mulg1", "mb ee",
         f"|- ( X e. ( Base ` P ) -> {MX} = X )"),
        ("vci", "vr1cl", "x p be",
         "|- ( R e. Ring -> X e. ( Base ` P ) )"),
        ("vc", "syl", f"{r} vci", f"|- ( {ph} -> X e. ( Base ` P ) )"),
        ("m1", "syl", "vc m1i", f"|- ( {ph} -> {MX} = X )"),
    ]


ID = "( x e. NN0 |-> if ( x = 0 , .1. , .0. ) )"
P1 = "( R e. Ring /\\ N e. NN0 )"
coe1idfv = dict(
    label="coe1idfv", lean="coeff__one", module=BASIC,
    text="The coefficients of the unit polynomial: it has coefficient one "
    "in degree zero and zero elsewhere.  Value form of ~ coe1id .",
    dvlines=dvs(["I", "N", "P", "R", ".0.", ".1."]),
    hyps=[HP, ("i", "|- I = ( 1r ` P )"), HZ, HU],
    concl=f"|- ( {P1} -> ( ( coe1 ` I ) ` N ) = "
    "if ( N = 0 , .1. , .0. ) )",
    steps=[
        ("r", "simpl", "", f"|- ( {P1} -> R e. Ring )"),
        ("nn", "simpr", "", f"|- ( {P1} -> N e. NN0 )"),
        ("fi", "coe1id", "p i z u",
         f"|- ( R e. Ring -> ( coe1 ` I ) = {ID} )"),
        ("f", "syl", "r fi"),
        ("e1", "eqeq1", "", "|- ( x = N -> ( x = 0 <-> N = 0 ) )"),
        ("e2", "ifbid", "e1",
         "|- ( x = N -> if ( x = 0 , .1. , .0. ) = "
         "if ( N = 0 , .1. , .0. ) )"),
        ("e3", "adantl", "e2",
         f"|- ( ( {P1} /\\ x = N ) -> if ( x = 0 , .1. , .0. ) = "
         "if ( N = 0 , .1. , .0. ) )"),
        ("c1", "fvexi", "u"),
        ("c0", "fvexi", "z"),
        ("ci", "ifex", "c1 c0",
         "|- if ( N = 0 , .1. , .0. ) e. _V"),
        ("c", "a1i", "ci",
         f"|- ( {P1} -> if ( N = 0 , .1. , .0. ) e. _V )"),
        ("qed", "fvmptd", "f e3 nn c"),
    ],
)

coe1id0 = dict(
    label="coe1id0", lean="Polynomial.coeff__one__zero", module=BASIC,
    text="The unit polynomial has coefficient one in degree zero.",
    hyps=[HP, ("i", "|- I = ( 1r ` P )"), HZ, HU],
    concl="|- ( R e. Ring -> ( ( coe1 ` I ) ` 0 ) = .1. )",
    steps=[
        ("z0", "0nn0", ""),
        ("a", "coe1idfv", "p i z u",
         "|- ( ( R e. Ring /\\ 0 e. NN0 ) -> ( ( coe1 ` I ) ` 0 ) = "
         "if ( 0 = 0 , .1. , .0. ) )"),
        ("b", "mpan2", "z0 a"),
        ("t", "eqid", "", "|- 0 = 0"),
        ("ii", "iftrue", "",
         "|- ( 0 = 0 -> if ( 0 = 0 , .1. , .0. ) = .1. )"),
        ("i2", "ax-mp", "t ii"),
        ("qed", "eqtrdi", "b i2"),
    ],
)

P3 = "( R e. Ring /\\ X e. K /\\ N e. NN0 )"
coe1sclfv = dict(
    label="coe1sclfv", lean="coeff__C", module=BASIC,
    text="The coefficients of a constant polynomial: the constant in "
    "degree zero and zero elsewhere.  Value form of ~ coe1scl .",
    dvlines=dvs(["A", "K", "N", "P", "R", "X", ".0."]),
    hyps=[HP, ("a", "|- A = ( algSc ` P )"), ("k", "|- K = ( Base ` R )"),
          HZ],
    concl=f"|- ( {P3} -> ( ( coe1 ` ( A ` X ) ) ` N ) = "
    "if ( N = 0 , X , .0. ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {P3} -> R e. Ring )"),
        ("xk", "simp2", "", f"|- ( {P3} -> X e. K )"),
        ("nn", "simp3", "", f"|- ( {P3} -> N e. NN0 )"),
        ("fi", "coe1scl", "p a k z",
         "|- ( ( R e. Ring /\\ X e. K ) -> ( coe1 ` ( A ` X ) ) = "
         "( x e. NN0 |-> if ( x = 0 , X , .0. ) ) )"),
        ("f", "syl2anc", "r xk fi"),
        ("e1", "eqeq1", "", "|- ( x = N -> ( x = 0 <-> N = 0 ) )"),
        ("e2", "ifbid", "e1",
         "|- ( x = N -> if ( x = 0 , X , .0. ) = "
         "if ( N = 0 , X , .0. ) )"),
        ("e3", "adantl", "e2",
         f"|- ( ( {P3} /\\ x = N ) -> if ( x = 0 , X , .0. ) = "
         "if ( N = 0 , X , .0. ) )"),
        ("z0i", "ring0cl", "k z", "|- ( R e. Ring -> .0. e. K )"),
        ("z0", "syl", "r z0i"),
        ("ci", "ifcl", "",
         "|- ( ( X e. K /\\ .0. e. K ) -> if ( N = 0 , X , .0. ) e. K )"),
        ("c", "syl2anc", "xk z0 ci"),
        ("qed", "fvmptd", "f e3 nn c"),
    ],
)

P2 = "( R e. Ring /\\ F e. B )"
ply1vs1 = dict(
    label="ply1vs1", lean=None,
    text="Scalar multiplication of a polynomial by the unit of the base "
    "ring leaves it unchanged.  Instance of ~ lmodvs1 .",
    hyps=[HP, HB, ("s", "|- .x. = ( .s ` P )"), HU],
    concl=f"|- ( {P2} -> ( .1. .x. F ) = F )",
    steps=[
        ("r", "simpl", "", f"|- ( {P2} -> R e. Ring )"),
        ("f", "simpr", "", f"|- ( {P2} -> F e. B )"),
        ("li", "ply1lmod", "p", "|- ( R e. Ring -> P e. LMod )"),
        ("l", "syl", "r li"),
        eqid("se", "( Scalar ` P )"),
        eqid("ue", "( 1r ` ( Scalar ` P ) )"),
        ("vi", "lmodvs1", "b se s ue",
         "|- ( ( P e. LMod /\\ F e. B ) -> "
         "( ( 1r ` ( Scalar ` P ) ) .x. F ) = F )"),
        ("v", "syl2anc", "l f vi"),
        ("sci", "ply1sca", "p", "|- ( R e. Ring -> R = ( Scalar ` P ) )"),
        ("sc", "syl", "r sci"),
        ("o1", "fveq2d", "sc",
         f"|- ( {P2} -> ( 1r ` R ) = ( 1r ` ( Scalar ` P ) ) )"),
        ("o", "eqtrid", "u o1"),
        ("m", "oveq1d", "o",
         f"|- ( {P2} -> ( .1. .x. F ) = "
         "( ( 1r ` ( Scalar ` P ) ) .x. F ) )"),
        ("qed", "eqtrd", "m v"),
    ],
)

S = "( .s ` P )"
TM = f"( .1. {S} ( D .^ X ) )"


def monsteps(ph, r, d):
    """Returns steps proving that the unit times ` ( D .^ X ) ` is itself."""
    return [
        eqid("ke", "( Base ` R )"),
        eqid("se", S),
        eqid("be", "( Base ` P )"),
        ("o1i", "ringidcl", "ke u",
         "|- ( R e. Ring -> .1. e. ( Base ` R ) )"),
        ("o1", "syl", f"{r} o1i", f"|- ( {ph} -> .1. e. ( Base ` R ) )"),
        ("mci", "ply1moncl", "p x n e be",
         "|- ( ( R e. Ring /\\ D e. NN0 ) -> "
         "( D .^ X ) e. ( Base ` P ) )"),
        ("mc", "syl2anc", f"{r} {d} mci"),
        ("vi", "ply1vs1", "p be se u",
         "|- ( ( R e. Ring /\\ ( D .^ X ) e. ( Base ` P ) ) -> "
         f"{TM} = ( D .^ X ) )"),
        ("v", "syl2anc", f"{r} mc vi"),
        ("cv", "fveq2d", "v",
         f"|- ( {ph} -> ( coe1 ` {TM} ) = ( coe1 ` ( D .^ X ) ) )"),
    ]


P4 = "( R e. Ring /\\ D e. NN0 /\\ F e. NN0 )"
MON = "( x e. NN0 |-> if ( x = D , .1. , .0. ) )"
coe1monfv = dict(
    label="coe1monfv", lean="coeff__X__pow", module=COEFF,
    text="The coefficients of a power of the variable: one in the degree "
    "of the power and zero elsewhere.",
    dvlines=dvs(["D", "F", "N", "P", "R", "X", ".^", ".0.", ".1."]),
    hyps=[HP, HX, HN, HE, HZ, HU],
    concl=f"|- ( {P4} -> ( ( coe1 ` ( D .^ X ) ) ` F ) = "
    "if ( F = D , .1. , .0. ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {P4} -> R e. Ring )"),
        ("d", "simp2", "", f"|- ( {P4} -> D e. NN0 )"),
        ("fn", "simp3", "", f"|- ( {P4} -> F e. NN0 )"),
    ] + monsteps(P4, "r", "d") + [
        ("tmi", "coe1tm", "z ke p x se n e",
         "|- ( ( R e. Ring /\\ .1. e. ( Base ` R ) /\\ D e. NN0 ) -> "
         f"( coe1 ` {TM} ) = {MON} )"),
        ("tm", "syl3anc", "r o1 d tmi"),
        ("f", "eqtr3d", "cv tm"),
        ("e1", "eqeq1", "", "|- ( x = F -> ( x = D <-> F = D ) )"),
        ("e2", "ifbid", "e1",
         "|- ( x = F -> if ( x = D , .1. , .0. ) = "
         "if ( F = D , .1. , .0. ) )"),
        ("e3", "adantl", "e2",
         f"|- ( ( {P4} /\\ x = F ) -> if ( x = D , .1. , .0. ) = "
         "if ( F = D , .1. , .0. ) )"),
        ("c1", "fvexi", "u"),
        ("c0", "fvexi", "z"),
        ("ci", "ifex", "c1 c0", "|- if ( F = D , .1. , .0. ) e. _V"),
        ("c", "a1i", "ci",
         f"|- ( {P4} -> if ( F = D , .1. , .0. ) e. _V )"),
        ("qed", "fvmptd", "f e3 fn c"),
    ],
)

P5 = "( R e. Ring /\\ D e. NN0 )"
coe1monfv1 = dict(
    label="coe1monfv1", lean="coeff__X__pow__self", module=COEFF,
    text="A power of the variable has coefficient one in its own degree.",
    hyps=[HP, HX, HN, HE, HZ, HU],
    concl=f"|- ( {P5} -> ( ( coe1 ` ( D .^ X ) ) ` D ) = .1. )",
    steps=[
        ("r", "simpl", "", f"|- ( {P5} -> R e. Ring )"),
        ("d", "simpr", "", f"|- ( {P5} -> D e. NN0 )"),
    ] + monsteps(P5, "r", "d") + [
        ("tmi", "coe1tmfv1", "z ke p x se n e",
         "|- ( ( R e. Ring /\\ .1. e. ( Base ` R ) /\\ D e. NN0 ) -> "
         f"( ( coe1 ` {TM} ) ` D ) = .1. )"),
        ("tm", "syl3anc", "r o1 d tmi"),
        ("cw", "fveq1d", "cv",
         f"|- ( {P5} -> ( ( coe1 ` {TM} ) ` D ) = "
         "( ( coe1 ` ( D .^ X ) ) ` D ) )"),
        ("qed", "eqtr3d", "cw tm"),
    ],
)

coe1vr1fv = dict(
    label="coe1vr1fv", lean="coeff__X", module=BASIC,
    text="The coefficients of the variable: one in degree one and zero "
    "elsewhere.",
    hyps=[HP, HX, HZ, HU],
    concl=f"|- ( {P1} -> ( ( coe1 ` X ) ` N ) = "
    "if ( N = 1 , .1. , .0. ) )",
    steps=[
        ("r", "simpl", "", f"|- ( {P1} -> R e. Ring )"),
        ("nn", "simpr", "", f"|- ( {P1} -> N e. NN0 )"),
        ("onei", "1nn0", ""),
        ("one", "a1i", "onei", f"|- ( {P1} -> 1 e. NN0 )"),
    ] + vr1one(P1, "r") + [
        ("ai", "coe1monfv", "p x ne ee z u",
         "|- ( ( R e. Ring /\\ 1 e. NN0 /\\ N e. NN0 ) -> "
         f"( ( coe1 ` {MX} ) ` N ) = if ( N = 1 , .1. , .0. ) )"),
        ("a", "syl3anc", "r one nn ai"),
        ("c1", "fveq2d", "m1",
         f"|- ( {P1} -> ( coe1 ` {MX} ) = ( coe1 ` X ) )"),
        ("c2", "fveq1d", "c1",
         f"|- ( {P1} -> ( ( coe1 ` {MX} ) ` N ) = ( ( coe1 ` X ) ` N ) )"),
        ("qed", "eqtr3d", "c2 a"),
    ],
)

coe1vr11 = dict(
    label="coe1vr11", lean="coeff__X__one", module=BASIC,
    text="The variable has coefficient one in degree one.",
    hyps=[HP, HX, HZ, HU],
    concl="|- ( R e. Ring -> ( ( coe1 ` X ) ` 1 ) = .1. )",
    steps=[
        ("o", "1nn0", ""),
        ("a", "coe1vr1fv", "p x z u",
         "|- ( ( R e. Ring /\\ 1 e. NN0 ) -> ( ( coe1 ` X ) ` 1 ) = "
         "if ( 1 = 1 , .1. , .0. ) )"),
        ("b", "mpan2", "o a"),
        ("t", "eqid", "", "|- 1 = 1"),
        ("ii", "iftrue", "",
         "|- ( 1 = 1 -> if ( 1 = 1 , .1. , .0. ) = .1. )"),
        ("i2", "ax-mp", "t ii"),
        ("qed", "eqtrdi", "b i2"),
    ],
)

coe1vr10 = dict(
    label="coe1vr10", lean="coeff__X__zero", module=BASIC,
    text="The variable has coefficient zero in degree zero.",
    hyps=[HP, HX, HZ, HU],
    concl="|- ( R e. Ring -> ( ( coe1 ` X ) ` 0 ) = .0. )",
    steps=[
        ("o", "0nn0", ""),
        ("a", "coe1vr1fv", "p x z u",
         "|- ( ( R e. Ring /\\ 0 e. NN0 ) -> ( ( coe1 ` X ) ` 0 ) = "
         "if ( 0 = 1 , .1. , .0. ) )"),
        ("b", "mpan2", "o a"),
        ("t0", "0ne1", ""),
        ("t", "neii", "t0"),
        ("ii", "iffalse", "",
         "|- ( -. 0 = 1 -> if ( 0 = 1 , .1. , .0. ) = .0. )"),
        ("i2", "ax-mp", "t ii"),
        ("qed", "eqtrdi", "b i2"),
    ],
)

P6 = "( ( R e. Ring /\\ F e. B ) /\\ X e. NN0 )"
ZY = "( 0g ` Y )"
MY = "( -g ` Y )"
MR = "( -g ` R )"
CF = "( ( coe1 ` F ) ` X )"
coe1negfv = dict(
    label="coe1negfv", lean="coeff__neg", module=BASIC,
    text="The coefficients of the negative of a polynomial are the "
    "negatives of its coefficients.",
    hyps=[("y", "|- Y = ( Poly1 ` R )"), ("b", "|- B = ( Base ` Y )"),
          ("i", "|- I = ( invg ` Y )"), ("n", "|- N = ( invg ` R )")],
    concl=f"|- ( {P6} -> ( ( coe1 ` ( I ` F ) ) ` X ) = ( N ` {CF} ) )",
    steps=[
        ("r", "simpll", "", f"|- ( {P6} -> R e. Ring )"),
        ("f", "simplr", "", f"|- ( {P6} -> F e. B )"),
        ("xn", "simpr", "", f"|- ( {P6} -> X e. NN0 )"),
        ("yri", "ply1ring", "y", "|- ( R e. Ring -> Y e. Ring )"),
        ("yr", "syl", "r yri"),
        ("ygi", "ringgrp", "", "|- ( Y e. Ring -> Y e. Grp )"),
        ("yg", "syl", "yr ygi"),
        eqid("me", MY),
        eqid("ze", ZY),
        ("gi", "grpinvval2", "b me i ze",
         f"|- ( ( Y e. Grp /\\ F e. B ) -> ( I ` F ) = ( {ZY} {MY} F ) )"),
        ("g", "syl2anc", "yg f gi"),
        ("c1", "fveq2d", "g",
         f"|- ( {P6} -> ( coe1 ` ( I ` F ) ) = "
         f"( coe1 ` ( {ZY} {MY} F ) ) )"),
        ("c2", "fveq1d", "c1",
         f"|- ( {P6} -> ( ( coe1 ` ( I ` F ) ) ` X ) = "
         f"( ( coe1 ` ( {ZY} {MY} F ) ) ` X ) )"),
        ("zbi", "grpidcl", "b ze", f"|- ( Y e. Grp -> {ZY} e. B )"),
        ("zb", "syl", "yg zbi"),
        eqid("mr", MR),
        ("si", "coe1subfv", "y b me mr",
         f"|- ( ( ( R e. Ring /\\ {ZY} e. B /\\ F e. B ) /\\ X e. NN0 ) "
         f"-> ( ( coe1 ` ( {ZY} {MY} F ) ) ` X ) = "
         f"( ( ( coe1 ` {ZY} ) ` X ) {MR} {CF} ) )"),
        ("rzf", "3jca", "r zb f"),
        ("s", "syl2anc", "rzf xn si"),
        eqid("zr", "( 0g ` R )"),
        ("czi", "coe1z", "y ze zr",
         f"|- ( R e. Ring -> ( coe1 ` {ZY} ) = "
         "( NN0 X. { ( 0g ` R ) } ) )"),
        ("cz", "syl", "r czi"),
        ("cz2", "fveq1d", "cz",
         f"|- ( {P6} -> ( ( coe1 ` {ZY} ) ` X ) = "
         "( ( NN0 X. { ( 0g ` R ) } ) ` X ) )"),
        ("zv", "fvexi", "zr"),
        ("fci", "fvconst2", "zv",
         "|- ( X e. NN0 -> ( ( NN0 X. { ( 0g ` R ) } ) ` X ) = "
         "( 0g ` R ) )"),
        ("fc", "syl", "xn fci"),
        ("cz3", "eqtrd", "cz2 fc"),
        ("o", "oveq1d", "cz3",
         f"|- ( {P6} -> ( ( ( coe1 ` {ZY} ) ` X ) {MR} {CF} ) = "
         f"( ( 0g ` R ) {MR} {CF} ) )"),
        eqid("kr", "( Base ` R )"),
        eqid("ce", "( coe1 ` F )"),
        ("cfi", "coe1fvalcl", "ce b y kr",
         f"|- ( ( F e. B /\\ X e. NN0 ) -> {CF} e. ( Base ` R ) )"),
        ("cf", "syl2anc", "f xn cfi"),
        ("rgi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("rg", "syl", "r rgi"),
        ("ni", "grpinvval2", "kr mr n zr",
         f"|- ( ( R e. Grp /\\ {CF} e. ( Base ` R ) ) -> "
         f"( N ` {CF} ) = ( ( 0g ` R ) {MR} {CF} ) )"),
        ("nv", "syl2anc", "rg cf ni"),
        ("h1", "eqtrd", "c2 s"),
        ("h2", "eqtrd", "h1 o"),
        ("qed", "eqtr4d", "h2 nv"),
    ],
)

P7 = "( R e. Ring /\\ ( X e. K /\\ Y e. B ) /\\ N e. NN0 )"
OF = "( ( coe1 ` Y ) oF .x. ( NN0 X. { X } ) )"
coe1sclmul2fv = dict(
    label="coe1sclmul2fv", lean="coeff__mul__C", module=COEFF,
    text="The coefficients of a polynomial multiplied on the right by a "
    "constant polynomial.  Value form of ~ coe1sclmul2 .",
    hyps=[HP, HB, ("k", "|- K = ( Base ` R )"),
          ("a", "|- A = ( algSc ` P )"), ("t", "|- .xb = ( .r ` P )"),
          ("u", "|- .x. = ( .r ` R )")],
    concl=f"|- ( {P7} -> ( ( coe1 ` ( Y .xb ( A ` X ) ) ) ` N ) = "
    "( ( ( coe1 ` Y ) ` N ) .x. X ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {P7} -> R e. Ring )"),
        ("xk", "simp2l", "", f"|- ( {P7} -> X e. K )"),
        ("yb", "simp2r", "", f"|- ( {P7} -> Y e. B )"),
        ("nn", "simp3", "", f"|- ( {P7} -> N e. NN0 )"),
        ("mi", "coe1sclmul2", "p b k a t u",
         "|- ( ( R e. Ring /\\ X e. K /\\ Y e. B ) -> "
         f"( coe1 ` ( Y .xb ( A ` X ) ) ) = {OF} )"),
        ("m", "syl3anc", "r xk yb mi"),
        ("m2", "fveq1d", "m",
         f"|- ( {P7} -> ( ( coe1 ` ( Y .xb ( A ` X ) ) ) ` N ) = "
         f"( {OF} ` N ) )"),
        ("nei", "nn0ex", ""),
        ("ne", "a1i", "nei", f"|- ( {P7} -> NN0 e. _V )"),
        eqid("ce", "( coe1 ` Y )"),
        ("cfi", "coe1f", "ce b p k",
         "|- ( Y e. B -> ( coe1 ` Y ) : NN0 --> K )"),
        ("cf", "syl", "yb cfi"),
        ("fni", "ffn", "",
         "|- ( ( coe1 ` Y ) : NN0 --> K -> ( coe1 ` Y ) Fn NN0 )"),
        ("fn", "syl", "cf fni"),
        ("cy", "eqidd", "",
         f"|- ( ( {P7} /\\ N e. NN0 ) -> ( ( coe1 ` Y ) ` N ) = "
         "( ( coe1 ` Y ) ` N ) )"),
        ("oi", "ofc2", "ne xk fn cy",
         f"|- ( ( {P7} /\\ N e. NN0 ) -> ( {OF} ` N ) = "
         "( ( ( coe1 ` Y ) ` N ) .x. X ) )"),
        ("o", "mpdan", "nn oi"),
        ("qed", "eqtrd", "m2 o"),
    ],
)

ONE = "( 1r ` R )"
TM2 = f"( {ONE} {S} ( D .^ X ) )"
CA = "( ( coe1 ` A ) ` Y )"
HR = ("r", "|- ( ph -> R e. Ring )")
HA = ("a", "|- ( ph -> A e. B )")
HY = ("y", "|- ( ph -> Y e. NN0 )")
coe1mulpwfv = dict(
    label="coe1mulpwfv", lean="coeff__mul__X__pow", module=COEFF,
    text="The coefficient of a product with a power of the variable on "
    "the right, shifted by the degree of the power.  Compare "
    "~ coe1pwmulfv .",
    hyps=[HP, HX, HN, HE, HB, ("t", "|- .x. = ( .r ` P )"), HR, HA,
          ("d", "|- ( ph -> D e. NN0 )"), HY],
    concl="|- ( ph -> ( ( coe1 ` ( A .x. ( D .^ X ) ) ) ` ( Y + D ) ) = "
    f"{CA} )",
    steps=[
        eqid("z0", "( 0g ` R )"),
        eqid("ke", "( Base ` R )"),
        eqid("se", S),
        eqid("ur", "( .r ` R )"),
        eqid("ue", ONE),
        ("c1i", "ringidcl", "ke ue",
         f"|- ( R e. Ring -> {ONE} e. ( Base ` R ) )"),
        ("c1", "syl", "r c1i", f"|- ( ph -> {ONE} e. ( Base ` R ) )"),
        ("f", "coe1tmmul2fv", "z0 ke p x se n e b t ur a r c1 d y",
         f"|- ( ph -> ( ( coe1 ` ( A .x. {TM2} ) ) ` ( D + Y ) ) = "
         f"( {CA} ( .r ` R ) {ONE} ) )"),
        ("mci", "ply1moncl", "p x n e b",
         "|- ( ( R e. Ring /\\ D e. NN0 ) -> ( D .^ X ) e. B )"),
        ("mc", "syl2anc", "r d mci"),
        ("vi", "ply1vs1", "p b se ue",
         "|- ( ( R e. Ring /\\ ( D .^ X ) e. B ) -> "
         f"{TM2} = ( D .^ X ) )"),
        ("v", "syl2anc", "r mc vi"),
        ("v3", "oveq2d", "v",
         f"|- ( ph -> ( A .x. {TM2} ) = ( A .x. ( D .^ X ) ) )"),
        ("v4", "fveq2d", "v3",
         f"|- ( ph -> ( coe1 ` ( A .x. {TM2} ) ) = "
         "( coe1 ` ( A .x. ( D .^ X ) ) ) )"),
        ("v5", "fveq1d", "v4",
         f"|- ( ph -> ( ( coe1 ` ( A .x. {TM2} ) ) ` ( D + Y ) ) = "
         "( ( coe1 ` ( A .x. ( D .^ X ) ) ) ` ( D + Y ) ) )"),
        ("dc", "nn0cnd", "d"),
        ("yc", "nn0cnd", "y"),
        ("adi", "addcom", "",
         "|- ( ( D e. CC /\\ Y e. CC ) -> ( D + Y ) = ( Y + D ) )"),
        ("ad", "syl2anc", "dc yc adi"),
        ("a6", "fveq2d", "ad",
         "|- ( ph -> ( ( coe1 ` ( A .x. ( D .^ X ) ) ) ` ( D + Y ) ) = "
         "( ( coe1 ` ( A .x. ( D .^ X ) ) ) ` ( Y + D ) ) )"),
        eqid("ce", "( coe1 ` A )"),
        ("cli", "coe1fvalcl", "ce b p ke",
         f"|- ( ( A e. B /\\ Y e. NN0 ) -> {CA} e. ( Base ` R ) )"),
        ("cl", "syl2anc", "a y cli"),
        ("rid", "ringridm", "ke ur ue",
         f"|- ( ( R e. Ring /\\ {CA} e. ( Base ` R ) ) -> "
         f"( {CA} ( .r ` R ) {ONE} ) = {CA} )"),
        ("ri", "syl2anc", "r cl rid"),
        ("g1", "eqtr3d", "v5 f"),
        ("g2", "eqtrd", "g1 ri"),
        ("qed", "eqtr3d", "a6 g2"),
    ],
)

coe1mulvr1fv = dict(
    label="coe1mulvr1fv", lean="coeff__mul__X", module=COEFF,
    text="The coefficient of a product with the variable on the right, "
    "shifted by one.",
    hyps=[HP, HX, HB, ("t", "|- .x. = ( .r ` P )"), HR, HA, HY],
    concl="|- ( ph -> ( ( coe1 ` ( A .x. X ) ) ` ( Y + 1 ) ) = "
    f"{CA} )",
    steps=[
        ("onei", "1nn0", ""),
        ("one", "a1i", "onei", "|- ( ph -> 1 e. NN0 )"),
    ] + vr1one("ph", "r") + [
        ("f", "coe1mulpwfv", "p x ne ee b t r a one y",
         f"|- ( ph -> ( ( coe1 ` ( A .x. {MX} ) ) ` ( Y + 1 ) ) = "
         f"{CA} )"),
        ("m", "oveq2d", "m1",
         f"|- ( ph -> ( A .x. {MX} ) = ( A .x. X ) )"),
        ("m2", "fveq2d", "m",
         f"|- ( ph -> ( coe1 ` ( A .x. {MX} ) ) = ( coe1 ` ( A .x. X ) ) )"),
        ("m3", "fveq1d", "m2",
         f"|- ( ph -> ( ( coe1 ` ( A .x. {MX} ) ) ` ( Y + 1 ) ) = "
         "( ( coe1 ` ( A .x. X ) ) ` ( Y + 1 ) ) )"),
        ("qed", "eqtr3d", "m3 f"),
    ],
)

coe1vr1mulfv = dict(
    label="coe1vr1mulfv", lean="coeff__X__mul", module=COEFF,
    text="The coefficient of a product with the variable on the left, "
    "shifted by one.",
    hyps=[HP, HX, HB, ("t", "|- .x. = ( .r ` P )"), HR, HA, HY],
    concl="|- ( ph -> ( ( coe1 ` ( X .x. A ) ) ` ( Y + 1 ) ) = "
    f"{CA} )",
    steps=[
        ("onei", "1nn0", ""),
        ("one", "a1i", "onei", "|- ( ph -> 1 e. NN0 )"),
        eqid("z0", "( 0g ` R )"),
    ] + vr1one("ph", "r") + [
        ("f", "coe1pwmulfv", "z0 p x ne ee b t r a one y",
         f"|- ( ph -> ( ( coe1 ` ( {MX} .x. A ) ) ` ( 1 + Y ) ) = "
         f"{CA} )"),
        ("m", "oveq1d", "m1",
         f"|- ( ph -> ( {MX} .x. A ) = ( X .x. A ) )"),
        ("m2", "fveq2d", "m",
         f"|- ( ph -> ( coe1 ` ( {MX} .x. A ) ) = ( coe1 ` ( X .x. A ) ) )"),
        ("m3", "fveq1d", "m2",
         f"|- ( ph -> ( ( coe1 ` ( {MX} .x. A ) ) ` ( 1 + Y ) ) = "
         "( ( coe1 ` ( X .x. A ) ) ` ( 1 + Y ) ) )"),
        ("g1", "eqtr3d", "m3 f"),
        ("c1i", "ax-1cn", ""),
        ("c1", "a1i", "c1i", "|- ( ph -> 1 e. CC )"),
        ("yc", "nn0cnd", "y"),
        ("adi", "addcom", "",
         "|- ( ( 1 e. CC /\\ Y e. CC ) -> ( 1 + Y ) = ( Y + 1 ) )"),
        ("ad", "syl2anc", "c1 yc adi"),
        ("a2", "fveq2d", "ad",
         "|- ( ph -> ( ( coe1 ` ( X .x. A ) ) ` ( 1 + Y ) ) = "
         "( ( coe1 ` ( X .x. A ) ) ` ( Y + 1 ) ) )"),
        ("qed", "eqtr3d", "a2 g1"),
    ],
)

ply1scleq0 = dict(
    label="ply1scleq0", lean="C__eq__zero", module=BASIC,
    text="A constant polynomial is zero exactly when the constant is "
    "zero.  Compare ~ ply1scleq and ~ ply1scln0 .",
    hyps=[HP, ("b", "|- B = ( Base ` R )"), ("a", "|- A = ( algSc ` P )"),
          HZ, ("y", "|- Y = ( 0g ` P )"), HR,
          ("e", "|- ( ph -> E e. B )")],
    concl="|- ( ph -> ( ( A ` E ) = Y <-> E = .0. ) )",
    steps=[
        ("zbi", "ring0cl", "b z", "|- ( R e. Ring -> .0. e. B )"),
        ("zb", "syl", "r zbi"),
        ("q", "ply1scleq", "p b a r e zb",
         "|- ( ph -> ( ( A ` E ) = ( A ` .0. ) <-> E = .0. ) )"),
        ("s0i", "ply1scl0", "p a z y", "|- ( R e. Ring -> ( A ` .0. ) = Y )"),
        ("s0", "syl", "r s0i"),
        ("s1", "eqeq2d", "s0",
         "|- ( ph -> ( ( A ` E ) = ( A ` .0. ) <-> ( A ` E ) = Y ) )"),
        ("qed", "bitr3d", "s1 q"),
    ],
)

ALL = [coe1idfv, coe1id0, coe1sclfv, ply1vs1, coe1monfv, coe1monfv1,
       coe1vr1fv, coe1vr11, coe1vr10, coe1negfv, coe1sclmul2fv,
       coe1mulpwfv, coe1mulvr1fv, coe1vr1mulfv, ply1scleq0]
