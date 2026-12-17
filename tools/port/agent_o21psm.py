"""Points at distance zero in a pseudometric space have the same distances
to every point."""
AUTHOR = "opus"
MB = "Mathlib.Topology.MetricSpace.Basic"
PS = "D e. ( PsMet ` X )"
C = f"( {PS} /\\ ( A e. X /\\ B e. X /\\ C e. X ) /\\ ( A D B ) = 0 )"


psmetcongr1 = dict(
    label="psmetcongr1", lean="dist__congr__right", module=MB,
    text="Two points at distance zero in a pseudometric space have the "
    "same distance to a third point.  Compare ~ psmettri .",
    hyps=[],
    concl=f"|- ( {C} -> ( A D C ) = ( B D C ) )",
    steps=[
        ("d", "simp1", "", f"|- ( {C} -> {PS} )"),
        ("a", "simp21", "", f"|- ( {C} -> A e. X )"),
        ("b", "simp22", "", f"|- ( {C} -> B e. X )"),
        ("c", "simp23", "", f"|- ( {C} -> C e. X )"),
        ("h", "simp3", "", f"|- ( {C} -> ( A D B ) = 0 )"),
        ("t10", "psmettri", "",
         f"|- ( ( {PS} /\\ ( A e. X /\\ C e. X /\\ B e. X ) ) -> "
         "( A D C ) <_ ( ( A D B ) +e ( B D C ) ) )"),
        ("t1", "syl13anc", "d a c b t10"),
        ("e1", "oveq1d", "h",
         f"|- ( {C} -> ( ( A D B ) +e ( B D C ) ) = ( 0 +e ( B D C ) ) )"),
        ("bc0", "psmetcl", "",
         f"|- ( ( {PS} /\\ B e. X /\\ C e. X ) -> ( B D C ) e. RR* )"),
        ("bc", "syl3anc", "d b c bc0"),
        ("l1", "xaddlid", "", "|- ( ( B D C ) e. RR* -> "
         "( 0 +e ( B D C ) ) = ( B D C ) )"),
        ("e2", "syl", "bc l1"),
        ("e3", "eqtrd", "e1 e2"),
        ("le1", "breqtrd", "t1 e3"),
        ("t20", "psmettri2", "",
         f"|- ( ( {PS} /\\ ( A e. X /\\ B e. X /\\ C e. X ) ) -> "
         "( B D C ) <_ ( ( A D B ) +e ( A D C ) ) )"),
        ("t2", "syl13anc", "d a b c t20"),
        ("f1", "oveq1d", "h",
         f"|- ( {C} -> ( ( A D B ) +e ( A D C ) ) = ( 0 +e ( A D C ) ) )"),
        ("ac0", "psmetcl", "",
         f"|- ( ( {PS} /\\ A e. X /\\ C e. X ) -> ( A D C ) e. RR* )"),
        ("ac", "syl3anc", "d a c ac0"),
        ("l2", "xaddlid", "", "|- ( ( A D C ) e. RR* -> "
         "( 0 +e ( A D C ) ) = ( A D C ) )"),
        ("f2", "syl", "ac l2"),
        ("f3", "eqtrd", "f1 f2"),
        ("le2", "breqtrd", "t2 f3"),
        ("tr0", "xrletri3", "",
         "|- ( ( ( A D C ) e. RR* /\\ ( B D C ) e. RR* ) -> "
         "( ( A D C ) = ( B D C ) <-> ( ( A D C ) <_ ( B D C ) /\\ "
         "( B D C ) <_ ( A D C ) ) ) )"),
        ("tr", "syl2anc", "ac bc tr0"),
        ("qed", "mpbir2and", "le1 le2 tr"),
    ],
)

psmetcongr2 = dict(
    label="psmetcongr2", lean="dist__congr__left", module=MB,
    text="A third point has the same distance to two points at distance "
    "zero in a pseudometric space.  Compare ~ psmetcongr1 .",
    hyps=[],
    concl=f"|- ( {C} -> ( C D A ) = ( C D B ) )",
    steps=[
        ("d", "simp1", "", f"|- ( {C} -> {PS} )"),
        ("a", "simp21", "", f"|- ( {C} -> A e. X )"),
        ("b", "simp22", "", f"|- ( {C} -> B e. X )"),
        ("c", "simp23", "", f"|- ( {C} -> C e. X )"),
        ("s10", "psmetsym", "",
         f"|- ( ( {PS} /\\ C e. X /\\ A e. X ) -> "
         "( C D A ) = ( A D C ) )"),
        ("s1", "syl3anc", "d c a s10"),
        ("m", "psmetcongr1", "", f"|- ( {C} -> ( A D C ) = ( B D C ) )"),
        ("s20", "psmetsym", "",
         f"|- ( ( {PS} /\\ B e. X /\\ C e. X ) -> "
         "( B D C ) = ( C D B ) )"),
        ("s2", "syl3anc", "d b c s20"),
        ("qed", "3eqtrd", "s1 m s2"),
    ],
)

ALL = [psmetcongr1, psmetcongr2]
