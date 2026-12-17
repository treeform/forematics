"""Transposition of square matrices as a map, from Mathlib's
LinearAlgebra.Matrix.Defs."""
AUTHOR = "opus"
DEFS = "Mathlib.LinearAlgebra.Matrix.Defs"
HA = ("a", "|- A = ( N Mat R )")
HB = ("b", "|- B = ( Base ` A )")
HT = ("t", "|- T = ( x e. B |-> tpos x )")
mattposf1 = dict(
    label="mattposf1", lean="Matrix.transpose__injective", module=DEFS,
    text="Transposition is a one-to-one map on square matrices.  Compare "
    "~ mattpos11 .",
    hyps=[HA, HB, HT],
    concl="|- T : B -1-1-> B",
    dvlines=["$d x y A $.", "$d x y B $.", "$d x y N $.", "$d x y R $.",
             "$d y T $."],
    steps=[
        ("e", "tposeq", "", "|- ( x = y -> tpos x = tpos y )"),
        ("f", "f1mpt", "t e", "|- ( T : B -1-1-> B <-> ( A. x e. B "
         "tpos x e. B /\\ A. x e. B A. y e. B ( tpos x = tpos y -> "
         "x = y ) ) )"),
        ("c0", "mattposcl", "a b", "|- ( x e. B -> tpos x e. B )"),
        ("c", "rgen", "c0", "|- A. x e. B tpos x e. B"),
        ("i0", "mattpos11", "a b", "|- ( ( x e. B /\\ y e. B ) -> "
         "( tpos x = tpos y <-> x = y ) )"),
        ("i1", "biimpd", "i0"),
        ("i", "rgen2", "i1", "|- A. x e. B A. y e. B "
         "( tpos x = tpos y -> x = y )"),
        ("qed", "mpbir2an", "c i f"),
    ],
)

ALL = [mattposf1]
