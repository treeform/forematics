"""The normalizer of any set in an abelian group is the whole group
(Mathlib's Algebra.Group.Subgroup.Basic), with the normalizer written as
in ~ elnmz ."""
AUTHOR = "opus"
SUBG = "Mathlib.Algebra.Group.Subgroup.Basic"
BIC = "( ( x .+ y ) e. S <-> ( y .+ x ) e. S )"
RAB = f"{{ x e. X | A. y e. X {BIC} }}"

ablnmz = dict(
    label="ablnmz", lean="CommGroup.normalizer__eq__top", module=SUBG,
    text="In an abelian group, the normalizer of every set is the whole "
    "group.  Compare ~ ablnsg .",
    hyps=[("x", "|- X = ( Base ` G )"), ("p", "|- .+ = ( +g ` G )"),
          ("n", f"|- N = {RAB}")],
    concl="|- ( G e. Abel -> N = X )",
    steps=[
        ("c0", "ablcom", "x p",
         "|- ( ( G e. Abel /\\ x e. X /\\ y e. X ) -> "
         "( x .+ y ) = ( y .+ x ) )"),
        ("c1", "3expb", "c0"),
        ("c2", "eleq1d", "c1",
         f"|- ( ( G e. Abel /\\ ( x e. X /\\ y e. X ) ) -> {BIC} )"),
        ("c3", "ralrimivva", "c2",
         f"|- ( G e. Abel -> A. x e. X A. y e. X {BIC} )"),
        ("c4", "rabid2", "",
         f"|- ( X = {RAB} <-> A. x e. X A. y e. X {BIC} )"),
        ("c5", "sylibr", "c3 c4"),
        ("c6", "eqtr4di", "c5 n", "|- ( G e. Abel -> X = N )"),
        ("qed", "eqcomd", "c6"),
    ],
    dvlines=["$d x y G $.", "$d x y X $.", "$d x y .+ $.", "$d x y S $."],
)

ALL = [ablnmz]
