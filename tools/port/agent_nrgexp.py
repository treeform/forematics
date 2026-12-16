"""Normed rings: the norm of a power, from Mathlib."""
AUTHOR = "opus"
RB = "Mathlib.Analysis.Normed.Ring.Basic"
MG = "( mulGrp ` R )"
ONE = "( 1r ` R )"
MUL = "( .r ` R )"
NZ = "( R e. NrmRing /\\ R e. NzRing )"
PH = f"( {NZ} /\\ A e. X )"
M3 = f"( {NZ} /\\ ( M e. NN0 /\\ A e. X ) )"
NA = "( N ` A )"
YA, Y1A = "( y .^ A )", "( ( y + 1 ) .^ A )"
YAA = f"( {YA} {MUL} A )"
TH = f"( N ` {YA} ) = ( {NA} ^ y )"
CS = f"( ( {PH} /\\ y e. NN0 ) /\\ {TH} )"


def sub(tag, v):
    """Steps proving the substitution hypothesis for the value v."""
    return [
        (tag + "a", "oveq1", "", f"|- ( x = {v} -> ( x .^ A ) = "
         f"( {v} .^ A ) )"),
        (tag + "b", "fveq2d", tag + "a", f"|- ( x = {v} -> "
         f"( N ` ( x .^ A ) ) = ( N ` ( {v} .^ A ) ) )"),
        (tag + "c", "oveq2", "", f"|- ( x = {v} -> ( {NA} ^ x ) = "
         f"( {NA} ^ {v} ) )"),
        (tag, "eqeq12d", f"{tag}b {tag}c"),
    ]


COMMON = [
    ("em", "eqid", "", f"|- {MG} = {MG}"),
    ("eo", "eqid", "", f"|- {ONE} = {ONE}"),
    ("er", "eqid", "", f"|- {MUL} = {MUL}"),
    ("mb", "mgpbas", "em x", f"|- X = ( Base ` {MG} )"),
    ("mo", "ringidval", "em eo", f"|- {ONE} = ( 0g ` {MG} )"),
    ("mp", "mgpplusg", "em er", f"|- {MUL} = ( +g ` {MG} )"),
]

base = [
    ("g", "simpll", "", f"|- ( {PH} -> R e. NrmRing )"),
    ("nz", "simpl", "", f"|- ( {PH} -> {NZ} )"),
    ("a", "simpr", "", f"|- ( {PH} -> A e. X )"),
    ("ngi", "nrgngp", "", "|- ( R e. NrmRing -> R e. NrmGrp )"),
    ("ng", "syl", "g ngi"),
    ("nai", "nmcl", "x n", f"|- ( ( R e. NrmGrp /\\ A e. X ) -> "
     f"{NA} e. RR )"),
    ("na", "syl2anc", "ng a nai"),
    ("nac", "recnd", "na"),
    ("b1i", "mulg0", "mb mo e", f"|- ( A e. X -> ( 0 .^ A ) = {ONE} )"),
    ("b1", "syl", "a b1i"),
    ("b2", "fveq2d", "b1", f"|- ( {PH} -> ( N ` ( 0 .^ A ) ) = "
     f"( N ` {ONE} ) )"),
    ("b3i", "nm1", "n eo", f"|- ( {NZ} -> ( N ` {ONE} ) = 1 )"),
    ("b3", "syl", "nz b3i"),
    ("b4", "exp0d", "nac"),
    ("b5", "eqtrd", "b2 b3"),
    ("base", "eqtr4d", "b5 b4"),
]

step = [
    ("sp", "simpll", "", f"|- ( {CS} -> {PH} )"),
    ("sg", "syl", "sp g"),
    ("sa", "syl", "sp a"),
    ("sn", "simplr", "", f"|- ( {CS} -> y e. NN0 )"),
    ("st", "simpr", "", f"|- ( {CS} -> {TH} )"),
    ("sri", "nrgring", "", "|- ( R e. NrmRing -> R e. Ring )"),
    ("sr", "syl", "sg sri"),
    ("smi", "ringmgp", "em", f"|- ( R e. Ring -> {MG} e. Mnd )"),
    ("sm", "syl", "sr smi"),
    ("e1i", "mulgnn0p1", "mb e mp", f"|- ( ( {MG} e. Mnd /\\ y e. NN0 /\\ "
     f"A e. X ) -> {Y1A} = {YAA} )"),
    ("e1", "syl3anc", "sm sn sa e1i"),
    ("f1", "fveq2d", "e1", f"|- ( {CS} -> ( N ` {Y1A} ) = "
     f"( N ` {YAA} ) )"),
    ("yci", "mulgnn0cl", "mb e", f"|- ( ( {MG} e. Mnd /\\ y e. NN0 /\\ "
     f"A e. X ) -> {YA} e. X )"),
    ("yc", "syl3anc", "sm sn sa yci"),
    ("mmi", "nmmul", "x n er", f"|- ( ( R e. NrmRing /\\ {YA} e. X /\\ "
     f"A e. X ) -> ( N ` {YAA} ) = ( ( N ` {YA} ) x. {NA} ) )"),
    ("mm", "syl3anc", "sg yc sa mmi"),
    ("o", "oveq1d", "st", f"|- ( {CS} -> ( ( N ` {YA} ) x. {NA} ) = "
     f"( ( {NA} ^ y ) x. {NA} ) )"),
    ("snc", "syl", "sp nac"),
    ("x1", "expp1d", "snc sn"),
    ("c1", "3eqtrd", "f1 mm o"),
    ("step", "eqtr4d", "c1 x1"),
]

nmexp = dict(
    label="nmexp", lean="norm__pow", module=RB,
    text="The norm of a power in a nonzero normed ring is the power of the "
    "norm.  In set.mm the norm of a normed ring is multiplicative, while "
    "Mathlib assumes this through NormMulClass and NormOneClass .  The "
    "proof is by induction, see ~ nn0indd .  Compare ~ nmmul and ~ nm1 .",
    hyps=[
        ("x", "|- X = ( Base ` R )"),
        ("n", "|- N = ( norm ` R )"),
        ("e", "|- .^ = ( .g ` ( mulGrp ` R ) )"),
    ],
    concl=f"|- ( {M3} -> ( N ` ( M .^ A ) ) = ( {NA} ^ M ) )",
    steps=COMMON + sub("h0", "0") + sub("hy", "y") + sub("h1", "( y + 1 )")
    + sub("hn", "M") + base + step + [
        ("ind", "nn0indd", "h0 hy h1 hn base step"),
        ("fz", "simpl", "", f"|- ( {M3} -> {NZ} )"),
        ("fm", "simprl", "", f"|- ( {M3} -> M e. NN0 )"),
        ("fa", "simprr", "", f"|- ( {M3} -> A e. X )"),
        ("fp", "jca", "fz fa", f"|- ( {M3} -> {PH} )"),
        ("qed", "syl2anc", "fp fm ind"),
    ],
    dvlines=[f"$d x y {v} $." for v in ("A", "M", "N", "R", "X", ".^")],
)

ALL = [nmexp]
