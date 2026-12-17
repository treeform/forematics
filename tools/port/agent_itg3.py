"""Directed integrals, third pass: the primed form of exchanging the limits
in a difference of two directed integrals, from Mathlib."""
from agent_itg2 import FOUR, DV4, de

AUTHOR = "opus"
IVL = "Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic"

ditgsubcom2 = dict(
    label="ditgsubcom2",
    lean="intervalIntegral.integral__interval__sub__interval__comm'",
    module=IVL,
    text="Exchange limits in a difference of two directed integrals, "
    "reversing both.  Compare ~ ditgsubcom .",
    hyps=FOUR,
    concl=f"|- ( ph -> ( {de('A', 'B')} - {de('C', 'D')} ) = "
    f"( {de('D', 'B')} - {de('C', 'A')} ) )",
    dvlines=DV4,
    steps=[
        ("s", "ditgsubcom", "x y a b c d e i"),
        ("w1", "ditgswap", "x y c a e i"),
        ("w2", "ditgswap", "x y d b e i"),
        ("g1", "ditgcl", "x y c a e i"),
        ("g2", "ditgcl", "x y d b e i"),
        ("o", "oveq12d", "w1 w2",
         f"|- ( ph -> ( {de('A', 'C')} - {de('B', 'D')} ) = "
         f"( -u {de('C', 'A')} - -u {de('D', 'B')} ) )"),
        ("n", "neg2subd", "g1 g2"),
        ("qed", "3eqtrd", "s o n"),
    ],
)

ALL = [ditgsubcom2]
