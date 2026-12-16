"""Group multiples in a quotient group from Mathlib."""
AUTHOR = "opus"
QDEFS = "Mathlib.GroupTheory.QuotientGroup.Defs"
NS = "S e. ( NrmSGrp ` G )"
R = "( G ~QG S )"
F = f"( x e. V |-> [ x ] {R} )"
NX = "( N .x. X )"
C = f"( {NS} /\\ N e. ZZ /\\ X e. V )"


def fv(name, arg, cl):
    """Returns steps evaluating the quotient map at an argument."""
    return [
        (f"{name}q", "eceq1", "",
         f"|- ( x = {arg} -> [ x ] {R} = [ {arg} ] {R} )"),
        (f"{name}c", "ecexg", "", f"|- ( {R} e. _V -> [ {arg} ] {R} e. _V )"),
        (f"{name}v", "ax-mp", "rv " + f"{name}c"),
        (f"{name}i", "fvmpt", f"{name}q f {name}v",
         f"|- ( {arg} e. V -> ( {F} ` {arg} ) = [ {arg} ] {R} )"),
        (name, "syl", f"{cl} {name}i"),
    ]


qusmulg = dict(
    label="qusmulg", lean="QuotientGroup.mk__zpow", module=QDEFS,
    text="Value of a group multiple in a quotient group.  Compare ~ qusinv .",
    dvlines=[f"$d x {v} $." for v in ("G", "H", "N", "S", "V", "X", ".x.", ".xb")],
    hyps=[("h", f"|- H = ( G /s {R} )"), ("v", "|- V = ( Base ` G )"),
          ("t", "|- .x. = ( .g ` G )"), ("s", "|- .xb = ( .g ` H )")],
    concl=f"|- ( {C} -> ( N .xb [ X ] {R} ) = [ {NX} ] {R} )",
    steps=[
        ("f", "eqid", "", f"|- {F} = {F}"),
        ("rv", "ovex", "", f"|- {R} e. _V"),
        ("n0", "simp1", "", f"|- ( {C} -> {NS} )"),
        ("n", "simp2", "", f"|- ( {C} -> N e. ZZ )"),
        ("x", "simp3", "", f"|- ( {C} -> X e. V )"),
        ("sgi", "nsgsubg", "", f"|- ( {NS} -> S e. ( SubGrp ` G ) )"),
        ("gi", "subgrcl", "", "|- ( S e. ( SubGrp ` G ) -> G e. Grp )"),
        ("sg", "syl", "n0 sgi"),
        ("g", "syl", "sg gi"),
        ("nxi", "mulgcl", "v t",
         f"|- ( ( G e. Grp /\\ N e. ZZ /\\ X e. V ) -> {NX} e. V )"),
        ("nx", "syl3anc", "g n x nxi"),
        ("hmi", "qusghm", "v h f", f"|- ( {NS} -> {F} e. ( G GrpHom H ) )"),
        ("hm", "syl", "n0 hmi"),
        ("ai", "ghmmulg", "v t s",
         f"|- ( ( {F} e. ( G GrpHom H ) /\\ N e. ZZ /\\ X e. V ) -> "
         f"( {F} ` {NX} ) = ( N .xb ( {F} ` X ) ) )"),
        ("a", "syl3anc", "hm n x ai"),
        *fv("e1", NX, "nx"),
        *fv("e2", "X", "x"),
        ("b", "oveq2d", "e2",
         f"|- ( {C} -> ( N .xb ( {F} ` X ) ) = ( N .xb [ X ] {R} ) )"),
        ("c", "eqtrd", "a b"),
        ("qed", "eqtr3d", "c e1"),
    ],
)

ALL = [qusmulg]
