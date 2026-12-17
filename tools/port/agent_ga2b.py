"""Group actions, second pass: faithful actions through the permutation
representation of ~ galactghm , from Mathlib."""
AUTHOR = "opus"
AFAITH = "Mathlib.Algebra.Group.Action.Faithful"
GA = ".(+) e. ( G GrpAct Y )"
BH = "( Base ` H )"
ZH = "( 0g ` H )"
FU = "( F ` u )"
MU = "( y e. Y |-> ( u .(+) y ) )"
FIXU = "A. y e. Y ( u .(+) y ) = y"
C = f"( {GA} /\\ u e. X )"

gafaith = dict(
    label="gafaith", lean="faithfulSMul__iff", module=AFAITH,
    text="A group action is faithful, which means that its permutation "
    "representation ` F ` of ~ galactghm is injective, iff the identity is "
    "the only group element fixing every point.",
    dvlines=[f"$d u x y {v} $." for v in ("F", "G", "H", "X", "Y", ".0.",
                                           ".(+)")],
    hyps=[("b", "|- X = ( Base ` G )"), ("h", "|- H = ( SymGrp ` Y )"),
          ("f", "|- F = ( x e. X |-> ( y e. Y |-> ( x .(+) y ) ) )"),
          ("zero", "|- .0. = ( 0g ` G )")],
    concl=f"|- ( {GA} -> ( F : X -1-1-> {BH} <-> "
    f"A. u e. X ( {FIXU} -> u = .0. ) ) )",
    steps=[
        ("hm", "galactghm", "b h f", f"|- ( {GA} -> F e. ( G GrpHom H ) )"),
        ("eb", "eqid", "", f"|- {BH} = {BH}"),
        ("ez", "eqid", "", f"|- {ZH} = {ZH}"),
        ("ki", "ghmf1", "b eb zero ez",
         f"|- ( F e. ( G GrpHom H ) -> ( F : X -1-1-> {BH} <-> "
         f"A. u e. X ( {FU} = {ZH} -> u = .0. ) ) )"),
        ("k", "syl", "hm ki"),
        ("fd", "a1i", "f",
         f"|- ( {C} -> F = ( x e. X |-> ( y e. Y |-> ( x .(+) y ) ) ) )"),
        ("s1", "simpr", "", f"|- ( ( {C} /\\ x = u ) -> x = u )"),
        ("s2", "oveq1d", "s1",
         f"|- ( ( {C} /\\ x = u ) -> ( x .(+) y ) = ( u .(+) y ) )"),
        ("s3", "mpteq2dv", "s2",
         f"|- ( ( {C} /\\ x = u ) -> ( y e. Y |-> ( x .(+) y ) ) = {MU} )"),
        ("ux", "simpr", "", f"|- ( {C} -> u e. X )"),
        ("ga", "simpl", "", f"|- ( {C} -> {GA} )"),
        ("yvi", "gaset", "", f"|- ( {GA} -> Y e. _V )"),
        ("yv", "syl", "ga yvi"),
        ("mvi", "mptexg", "", f"|- ( Y e. _V -> {MU} e. _V )"),
        ("mv", "syl", "yv mvi"),
        ("fv", "fvmptd", "fd s3 ux mv", f"|- ( {C} -> {FU} = {MU} )"),
        ("idi", "symgid", "h", f"|- ( Y e. _V -> ( _I |` Y ) = {ZH} )"),
        ("id1", "syl", "yv idi"),
        ("id2", "mptresid", "", "|- ( _I |` Y ) = ( y e. Y |-> y )"),
        ("id3", "eqtr3di", "id1 id2", f"|- ( {C} -> {ZH} = ( y e. Y |-> y ) )"),
        ("e1", "eqeq12d", "fv id3",
         f"|- ( {C} -> ( {FU} = {ZH} <-> {MU} = ( y e. Y |-> y ) ) )"),
        ("ov", "ovex", "", "|- ( u .(+) y ) e. _V"),
        ("ovr", "rgenw", "ov", "|- A. y e. Y ( u .(+) y ) e. _V"),
        ("mbi", "mpteqb", "",
         f"|- ( A. y e. Y ( u .(+) y ) e. _V -> "
         f"( {MU} = ( y e. Y |-> y ) <-> {FIXU} ) )"),
        ("mb", "ax-mp", "ovr mbi"),
        ("e2", "bitrdi", "e1 mb", f"|- ( {C} -> ( {FU} = {ZH} <-> {FIXU} ) )"),
        ("e3", "imbi1d", "e2",
         f"|- ( {C} -> ( ( {FU} = {ZH} -> u = .0. ) <-> "
         f"( {FIXU} -> u = .0. ) ) )"),
        ("e4", "ralbidva", "e3",
         f"|- ( {GA} -> ( A. u e. X ( {FU} = {ZH} -> u = .0. ) <-> "
         f"A. u e. X ( {FIXU} -> u = .0. ) ) )"),
        ("qed", "bitrd", "k e4"),
    ],
)

ALL = [gafaith]
