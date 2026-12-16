"""Compact images under functions continuous on a subset.

Mathlib's `ContinuousOn f s` is written
`( F |` A ) e. ( ( J |`t A ) Cn K )`.
"""
AUTHOR = "opus"
CPT = "Mathlib.Topology.Compactness.Compact"
HX = ("1", "|- X = U. J")

JA = "( J |`t A )"
FA = "( F |` A )"
H1 = (f"( ( J e. Top /\\ A C_ X ) /\\ ( {JA} e. Comp /\\ {FA} e. "
      f"( {JA} Cn K ) ) )")
cnrestcmp = dict(
    label="cnrestcmp", lean="IsCompact.image__of__continuousOn",
    module=CPT,
    text="The image of a compact set under a function continuous on it "
    "is compact.  Compare ~ imacmp .",
    hyps=[HX],
    concl=f"|- ( {H1} -> ( K |`t ( F \" A ) ) e. Comp )",
    steps=[
        ("j", "simpll", "", f"|- ( {H1} -> J e. Top )"),
        ("a", "simplr", "", f"|- ( {H1} -> A C_ X )"),
        ("c", "simprl", "", f"|- ( {H1} -> {JA} e. Comp )"),
        ("f", "simprr", "", f"|- ( {H1} -> {FA} e. ( {JA} Cn K ) )"),
        ("u0", "restuni", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> "
         f"A = U. {JA} )"),
        ("u", "syl2anc", "j a u0"),
        ("r0", "oveq2d", "u", f"|- ( {H1} -> ( {JA} |`t A ) = "
         f"( {JA} |`t U. {JA} ) )"),
        ("e", "eqid", "", f"|- U. {JA} = U. {JA}"),
        ("r1", "restid", "e", f"|- ( {JA} e. Comp -> ( {JA} |`t U. {JA} ) "
         f"= {JA} )"),
        ("r2", "syl", "c r1"),
        ("r3", "eqtrd", "r0 r2"),
        ("r4", "eqeltrd", "r3 c"),
        ("m0", "imacmp", "", f"|- ( ( {FA} e. ( {JA} Cn K ) /\\ ( {JA} |`t "
         f"A ) e. Comp ) -> ( K |`t ( {FA} \" A ) ) e. Comp )"),
        ("m1", "syl2anc", "f r4 m0"),
        ("i0", "resima", "", f"|- ( {FA} \" A ) = ( F \" A )"),
        ("i1", "oveq2i", "i0", f"|- ( K |`t ( {FA} \" A ) ) = "
         "( K |`t ( F \" A ) )"),
        ("qed", "eqeltrrid", "i1 m1"),
    ],
)

ALL = [cnrestcmp]
