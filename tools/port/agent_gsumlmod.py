"""Finite sums in subspaces and under module homomorphisms."""
AUTHOR = "opus"
MBASIC = "Mathlib.Algebra.Module.Submodule.Basic"
FDEFS = "Mathlib.Algebra.BigOperators.Group.Finset.Defs"
HZ = ("z", "|- .0. = ( 0g ` W )")
HS = ("s", "|- S = ( LSubSp ` W )")
HW = ("w", "|- ( ph -> W e. LMod )")
HU = ("u", "|- ( ph -> U e. S )")
WU = "( W e. LMod /\\ U e. S )"
KST = "K e. ( S LMHom T )"

lssgsumcl = dict(
    label="lssgsumcl", lean="Submodule.sum__mem", module=MBASIC,
    text="A finite sum of vectors of a subspace belongs to the subspace.  "
    "Subspace version of ~ gsumsubgcl .",
    hyps=[HZ, HS, HW, ("a", "|- ( ph -> A e. V )"), HU,
          ("f", "|- ( ph -> F : A --> U )"),
          ("n", "|- ( ph -> F finSupp .0. )")],
    concl="|- ( ph -> ( W gsum F ) e. U )",
    steps=[
        ("gi", "lmodabl", "", "|- ( W e. LMod -> W e. Abel )"),
        ("g", "syl", "w gi"),
        ("ti", "lsssubg", "s", f"|- ( {WU} -> U e. ( SubGrp ` W ) )"),
        ("t", "syl2anc", "w u ti"),
        ("qed", "gsumsubgcl", "z g a t f n"),
    ],
)

E = "( X .x. Y )"
M = f"( k e. A |-> {E} )"
WK = "( ( ph /\\ k e. A ) -> "
lssgsumvscl = dict(
    label="lssgsumvscl", lean="Submodule.sum__smul__mem", module=MBASIC,
    text="A finite sum of multiples of vectors of a subspace belongs to "
    "the subspace.",
    dvlines=[f"$d k {v} $." for v in ("A", "U", "W", "ph", ".x.")],
    hyps=[HZ, HS, ("f", "|- F = ( Scalar ` W )"),
          ("b", "|- B = ( Base ` F )"), ("t", "|- .x. = ( .s ` W )"),
          HW, ("a", "|- ( ph -> A e. Fin )"), HU,
          ("x", f"|- {WK}X e. B )"), ("y", f"|- {WK}Y e. U )")],
    concl=f"|- ( ph -> ( W gsum {M} ) e. U )",
    steps=[
        ("wu", "jca", "w u", f"|- ( ph -> {WU} )"),
        ("wu2", "adantr", "wu", f"|- {WK}{WU} )"),
        ("xy", "jca", "x y", f"|- {WK}( X e. B /\\ Y e. U ) )"),
        ("ci", "lssvscl", "f t b s",
         f"|- ( ( {WU} /\\ ( X e. B /\\ Y e. U ) ) -> {E} e. U )"),
        ("c", "syl2anc", "wu2 xy ci"),
        ("me", "eqid", "", f"|- {M} = {M}"),
        ("mf", "fmptd", "c me", f"|- ( ph -> {M} : A --> U )"),
        ("zv", "fvexi", "z", "|- .0. e. _V"),
        ("zvd", "a1i", "zv", "|- ( ph -> .0. e. _V )"),
        ("ms", "fsuppmptdm", "me a c zvd", f"|- ( ph -> {M} finSupp .0. )"),
        ("qed", "lssgsumcl", "z s w a u mf ms"),
    ],
)

gsumlmhm = dict(
    label="gsumlmhm", lean="map__sum", module=FDEFS,
    text="A module homomorphism maps a finite sum to the sum of the "
    "images.  Module version of ~ gsummhm .",
    hyps=[("b", "|- B = ( Base ` S )"), ("z", "|- .0. = ( 0g ` S )"),
          ("a", "|- ( ph -> A e. V )"),
          ("k", f"|- ( ph -> {KST} )"),
          ("f", "|- ( ph -> F : A --> B )"),
          ("w", "|- ( ph -> F finSupp .0. )")],
    concl="|- ( ph -> ( T gsum ( K o. F ) ) = ( K ` ( S gsum F ) ) )",
    steps=[
        ("s1i", "lmhmlmod1", "", f"|- ( {KST} -> S e. LMod )"),
        ("s1", "syl", "k s1i"),
        ("s2i", "lmodabl", "", "|- ( S e. LMod -> S e. Abel )"),
        ("s2", "syl", "s1 s2i"),
        ("s3i", "ablcmn", "", "|- ( S e. Abel -> S e. CMnd )"),
        ("g", "syl", "s2 s3i"),
        ("t1i", "lmhmlmod2", "", f"|- ( {KST} -> T e. LMod )"),
        ("t1", "syl", "k t1i"),
        ("t2i", "lmodgrp", "", "|- ( T e. LMod -> T e. Grp )"),
        ("t2", "syl", "t1 t2i"),
        ("t3i", "grpmnd", "", "|- ( T e. Grp -> T e. Mnd )"),
        ("h", "syl", "t2 t3i"),
        ("k1i", "lmghm", "", f"|- ( {KST} -> K e. ( S GrpHom T ) )"),
        ("k1", "syl", "k k1i"),
        ("k2i", "ghmmhm", "",
         "|- ( K e. ( S GrpHom T ) -> K e. ( S MndHom T ) )"),
        ("k2", "syl", "k1 k2i"),
        ("qed", "gsummhm", "b z g h a k2 f w"),
    ],
)

ALL = [lssgsumcl, lssgsumvscl, gsumlmhm]
