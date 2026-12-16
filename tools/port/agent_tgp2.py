"""Compact sets under inversion in topological groups."""
AUTHOR = "opus"
GINV = "Mathlib.Topology.Algebra.Group.ContinuousInv"
IJ = ("j", "|- J = ( TopOpen ` G )")
II = ("i", "|- I = ( invg ` G )")

H1 = "( G e. TopGrp /\\ ( J |`t S ) e. Comp )"
tgpinvcmp = dict(
    label="tgpinvcmp", lean="IsCompact.inv", module=GINV,
    text="The image of a compact set under inversion in a topological "
    "group is compact.  Compare ~ tgpinv and ~ imacmp .",
    hyps=[IJ, II],
    concl=f"|- ( {H1} -> ( J |`t ( I \" S ) ) e. Comp )",
    steps=[
        ("c", "tgpinv", "j i"),
        ("m", "imacmp", "", "|- ( ( I e. ( J Cn J ) /\\ ( J |`t S ) e. "
         "Comp ) -> ( J |`t ( I \" S ) ) e. Comp )"),
        ("qed", "sylan", "c m"),
    ],
)

ALL = [tgpinvcmp]
