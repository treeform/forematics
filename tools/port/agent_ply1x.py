"""Constant coefficients of products with the variable, from Mathlib."""
AUTHOR = "opus"
COEFF = "Mathlib.Algebra.Polynomial.Coeff"
HP = ("p", "|- P = ( Poly1 ` R )")
HX = ("x", "|- X = ( var1 ` R )")
HB = ("b", "|- B = ( Base ` P )")
HT = ("t", "|- .x. = ( .r ` P )")
HZ = ("z", "|- .0. = ( 0g ` R )")
HR = ("r", "|- ( ph -> R e. Ring )")
HA = ("a", "|- ( ph -> A e. B )")
G = "( .g ` ( mulGrp ` P ) )"
MX = f"( 1 {G} X )"
ONE = "( 1r ` R )"
VS = "( .s ` P )"
DV = [f"$d x {v} $." for v in ("A", "B", "P", "R", "X", "ph", ".0.",
                                ".x.")]
CX = "|- ( ( ph /\\ x = 0 ) -> -. 1 <_ x )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def vr1one():
    """Returns steps proving ` ( 1 .^ X ) = X ` and ` X e. B ` ."""
    return [
        eqid("ne", "( mulGrp ` P )"),
        eqid("ee", G),
        ("mb", "mgpbas", "ne b", "|- B = ( Base ` ( mulGrp ` P ) )"),
        ("m1i", "mulg1", "mb ee", f"|- ( X e. B -> {MX} = X )"),
        ("vci", "vr1cl", "x p b", "|- ( R e. Ring -> X e. B )"),
        ("vc", "syl", "r vci", "|- ( ph -> X e. B )"),
        ("m1", "syl", "vc m1i", f"|- ( ph -> {MX} = X )"),
        ("one0", "1nn0", ""),
        ("one", "a1i", "one0", "|- ( ph -> 1 e. NN0 )"),
    ]


def atzero(val):
    """Returns steps evaluating ` if ( 1 <_ x , val , .0. ) ` at zero."""
    return [
        ("s1", "simpr", "", "|- ( ( ph /\\ x = 0 ) -> x = 0 )"),
        ("s2", "breq2d", "s1",
         "|- ( ( ph /\\ x = 0 ) -> ( 1 <_ x <-> 1 <_ 0 ) )"),
        ("z0r", "0re", ""),
        ("o1r", "1re", ""),
        ("ln", "ltnlei", "z0r o1r", "|- ( 0 < 1 <-> -. 1 <_ 0 )"),
        ("l01", "0lt1", ""),
        ("n10", "mpbi", "l01 ln"),
        ("n1a", "a1i", "n10", "|- ( ( ph /\\ x = 0 ) -> -. 1 <_ 0 )"),
        ("s3", "mtbird", "n1a s2", CX),
        ("s4", "iffalsed", "s3",
         f"|- ( ( ph /\\ x = 0 ) -> if ( 1 <_ x , {val} , .0. ) = .0. )"),
        ("n00", "0nn0", ""),
        ("n0", "a1i", "n00", "|- ( ph -> 0 e. NN0 )"),
        eqid("ke", "( Base ` R )"),
        ("zci", "ring0cl", "ke z", "|- ( R e. Ring -> .0. e. ( Base ` R ) )"),
        ("zc", "syl", "r zci"),
    ]


CA = "( ( coe1 ` A ) ` ( x - 1 ) )"
FL = f"( x e. NN0 |-> if ( 1 <_ x , {CA} , .0. ) )"
coe1vr1mul0 = dict(
    label="coe1vr1mul0", lean="Polynomial.coeff__X__mul__zero", module=COEFF,
    text="The constant coefficient of a product with the variable on the "
    "left is zero.",
    hyps=[HP, HX, HB, HT, HZ, HR, HA],
    concl="|- ( ph -> ( ( coe1 ` ( X .x. A ) ) ` 0 ) = .0. )",
    dvlines=DV,
    steps=vr1one() + [
        ("pw", "coe1pwmul", "z p x ne ee b t r a one",
         f"|- ( ph -> ( coe1 ` ( {MX} .x. A ) ) = {FL} )"),
        ("mm", "oveq1d", "m1", f"|- ( ph -> ( {MX} .x. A ) = ( X .x. A ) )"),
        ("mf", "fveq2d", "mm",
         f"|- ( ph -> ( coe1 ` ( {MX} .x. A ) ) = ( coe1 ` ( X .x. A ) ) )"),
        ("pw2", "eqtr3d", "mf pw"),
    ] + atzero(CA) + [
        ("qed", "fvmptd", "pw2 s4 n0 zc"),
    ],
)

CR = f"( ( ( coe1 ` A ) ` ( x - 1 ) ) ( .r ` R ) {ONE} )"
FR = f"( x e. NN0 |-> if ( 1 <_ x , {CR} , .0. ) )"
TM = f"( {ONE} {VS} {MX} )"
coe1mulvr10 = dict(
    label="coe1mulvr10", lean="Polynomial.coeff__mul__X__zero", module=COEFF,
    text="The constant coefficient of a product with the variable on the "
    "right is zero.",
    hyps=[HP, HX, HB, HT, HZ, HR, HA],
    concl="|- ( ph -> ( ( coe1 ` ( A .x. X ) ) ` 0 ) = .0. )",
    dvlines=DV,
    steps=vr1one() + [
        eqid("ke0", "( Base ` R )"),
        eqid("se", VS),
        eqid("ur", "( .r ` R )"),
        eqid("ue", ONE),
        ("c1i", "ringidcl", "ke0 ue",
         f"|- ( R e. Ring -> {ONE} e. ( Base ` R ) )"),
        ("c1", "syl", "r c1i"),
        ("tm", "coe1tmmul2", "z ke0 p x se ne ee b t ur a r c1 one",
         f"|- ( ph -> ( coe1 ` ( A .x. {TM} ) ) = {FR} )"),
        ("mxb", "eqeltrd", "m1 vc", f"|- ( ph -> {MX} e. B )"),
        ("vi", "ply1vs1", "p b se ue",
         f"|- ( ( R e. Ring /\\ {MX} e. B ) -> {TM} = {MX} )"),
        ("v", "syl2anc", "r mxb vi"),
        ("v2", "eqtrd", "v m1"),
        ("v3", "oveq2d", "v2", f"|- ( ph -> ( A .x. {TM} ) = ( A .x. X ) )"),
        ("v4", "fveq2d", "v3",
         f"|- ( ph -> ( coe1 ` ( A .x. {TM} ) ) = ( coe1 ` ( A .x. X ) ) )"),
        ("tm2", "eqtr3d", "v4 tm"),
    ] + atzero(CR) + [
        ("qed", "fvmptd", "tm2 s4 n0 zc"),
    ],
)

ALL = [coe1vr1mul0, coe1mulvr10]
