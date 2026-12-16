"""Ideals that are not prime, from Mathlib."""
AUTHOR = "opus"
PRIME = "Mathlib.RingTheory.Ideal.Prime"
PI = "( PrmIdeal ` R )"
LI = "( LIdeal ` R )"
CP = f"( R e. CRing /\\ P e. {LI} )"
XY = "( x .x. y ) e. P"
OR = "( x e. P \\/ y e. P )"
Q = f"( {XY} -> {OR} )"
AA = f"A. x e. B A. y e. B {Q}"
TR = f"( -. x e. P /\\ -. y e. P /\\ {XY} )"
EE = f"E. x e. B E. y e. B {TR}"
NN = "( -. x e. P /\\ -. y e. P )"

nprmidlc = dict(
    label="nprmidlc", lean="Ideal.not__isPrime__iff", module=PRIME,
    text="An ideal of a commutative ring is not prime iff it is the whole "
    "ring or it contains a product of two elements outside it.  Compare "
    "~ isprmidlc .",
    hyps=[("b", "|- B = ( Base ` R )"), ("t", "|- .x. = ( .r ` R )")],
    concl=f"|- ( {CP} -> ( -. P e. {PI} <-> ( P = B \\/ {EE} ) ) )",
    dvlines=["$d x y $."] + [f"$d x y {v} $." for v in ("B", "P", "R",
                                                          ".x.")],
    steps=[
        ("cr", "simpl", "", f"|- ( {CP} -> R e. CRing )"),
        ("pl", "simpr", "", f"|- ( {CP} -> P e. {LI} )"),
        ("ip", "isprmidlc", "b t",
         f"|- ( R e. CRing -> ( P e. {PI} <-> "
         f"( P e. {LI} /\\ P =/= B /\\ {AA} ) ) )"),
        ("ip2", "syl", "cr ip"),
        ("a3", "3anass", "",
         f"|- ( ( P e. {LI} /\\ P =/= B /\\ {AA} ) <-> "
         f"( P e. {LI} /\\ ( P =/= B /\\ {AA} ) ) )"),
        ("ip3", "bitrdi", "ip2 a3"),
        ("bt", "biantrurd", "pl",
         f"|- ( {CP} -> ( ( P =/= B /\\ {AA} ) <-> "
         f"( P e. {LI} /\\ ( P =/= B /\\ {AA} ) ) ) )"),
        ("ip4", "bitr4d", "ip3 bt"),
        ("ng", "notbid", "ip4"),
        ("i1", "ianor", "",
         f"|- ( -. ( P =/= B /\\ {AA} ) <-> ( -. P =/= B \\/ -. {AA} ) )"),
        ("i2", "nne", "", "|- ( -. P =/= B <-> P = B )"),
        ("c1", "pm4.61", "", f"|- ( -. {Q} <-> ( {XY} /\\ -. {OR} ) )"),
        ("c2", "ioran", "", f"|- ( -. {OR} <-> {NN} )"),
        ("c3", "anbi2i", "c2",
         f"|- ( ( {XY} /\\ -. {OR} ) <-> ( {XY} /\\ {NN} ) )"),
        ("c4", "ancom", "",
         f"|- ( ( {XY} /\\ {NN} ) <-> ( {NN} /\\ {XY} ) )"),
        ("c5", "df-3an", "", f"|- ( {TR} <-> ( {NN} /\\ {XY} ) )"),
        ("c6", "3bitri", "c1 c3 c4"),
        ("c7", "bitr4i", "c6 c5"),
        ("c8", "2rexbii", "c7",
         f"|- ( E. x e. B E. y e. B -. {Q} <-> {EE} )"),
        ("c9", "rexnal2", "",
         f"|- ( E. x e. B E. y e. B -. {Q} <-> -. {AA} )"),
        ("c10", "bitr3i", "c9 c8"),
        ("i3", "orbi12i", "i2 c10"),
        ("i4", "bitri", "i1 i3"),
        ("qed", "bitrdi", "ng i4"),
    ],
)

ALL = [nprmidlc]
