"""The span of the whole module and of an intersection of two subspaces.
Compare ~ rspbas for ideals."""
AUTHOR = "opus"
SPAN = "Mathlib.LinearAlgebra.Span.Defs"
V = ("v", "|- V = ( Base ` W )")
S = ("s", "|- S = ( LSubSp ` W )")
N = ("n", "|- N = ( LSpan ` W )")

lspbas = dict(
    label="lspbas", lean="Submodule.span__univ", module=SPAN,
    text="The span of the base set of a left module is the base set.  "
    "Compare ~ rspbas .",
    hyps=[V, N],
    concl="|- ( W e. LMod -> ( N ` V ) = V )",
    steps=[
        ("ls", "eqid", "", "|- ( LSubSp ` W ) = ( LSubSp ` W )"),
        ("w", "id", "", "|- ( W e. LMod -> W e. LMod )"),
        ("v0", "lss1", "v ls", "|- ( W e. LMod -> V e. ( LSubSp ` W ) )"),
        ("i0", "lspid", "ls n",
         "|- ( ( W e. LMod /\\ V e. ( LSubSp ` W ) ) -> ( N ` V ) = V )"),
        ("qed", "syl2anc", "w v0 i0"),
    ],
)

C3 = "( W e. LMod /\\ T e. S /\\ U e. S )"
lspin = dict(
    label="lspin", lean="Submodule.span__inter", module=SPAN,
    text="The span of the intersection of two subspaces is the "
    "intersection.  Compare ~ lssincl .",
    hyps=[S, N],
    concl=f"|- ( {C3} -> ( N ` ( T i^i U ) ) = ( T i^i U ) )",
    steps=[
        ("w", "simp1", "", f"|- ( {C3} -> W e. LMod )"),
        ("c0", "lssincl", "s", f"|- ( {C3} -> ( T i^i U ) e. S )"),
        ("i0", "lspid", "s n",
         "|- ( ( W e. LMod /\\ ( T i^i U ) e. S ) -> "
         "( N ` ( T i^i U ) ) = ( T i^i U ) )"),
        ("qed", "syl2anc", "w c0 i0"),
    ],
)

ALL = [lspbas, lspin]
