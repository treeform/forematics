"""Well-founded relations (Mathlib.Order.WellFounded)."""
AUTHOR = "opus"
WF = "Mathlib.Order.WellFounded"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed theorem without hypotheses."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out



FRR = "E. y e. x A. z e. x -. z R y"
FRS = "E. y e. x A. z e. x -. z S y"
XN = "( x C_ A /\\ x =/= (/) )"
frssr = thm(
    "frssr", "WellFounded.mono", WF,
    "A relation contained in a well-founded relation is well-founded.  "
    "Compare ~ frss , which shrinks the domain instead.",
    "|- ( R C_ S -> ( S Fr A -> R Fr A ) )",
    [
        ("s1", "ssbr", "", "|- ( R C_ S -> ( z R y -> z S y ) )"),
        ("s2", "con3d", "s1"),
        ("s3", "ralimdv", "s2",
         "|- ( R C_ S -> ( A. z e. x -. z S y -> A. z e. x -. z R y ) )"),
        ("s4", "reximdv", "s3", f"|- ( R C_ S -> ( {FRS} -> {FRR} ) )"),
        ("s5", "imim2d", "s4",
         f"|- ( R C_ S -> ( ( {XN} -> {FRS} ) -> ( {XN} -> {FRR} ) ) )"),
        ("s6", "alimdv", "s5",
         f"|- ( R C_ S -> ( A. x ( {XN} -> {FRS} ) -> "
         f"A. x ( {XN} -> {FRR} ) ) )"),
        ("s7", "df-fr", "",
         f"|- ( S Fr A <-> A. x ( {XN} -> {FRS} ) )"),
        ("s8", "df-fr", "",
         f"|- ( R Fr A <-> A. x ( {XN} -> {FRR} ) )"),
        ("qed", "3imtr4g", "s6 s7 s8"),
    ],
    dv=["$d x y z A $.", "$d x y z R $.", "$d x y z S $.", "$d x y z $."],
)

ALL = [frssr]
