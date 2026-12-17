"""Limits of complex functions at a point, second pass, from Mathlib."""
from agent_limcfn import H1, H2, dv, comp, fncn

AUTHOR = "opus"
RCL = "Mathlib.Analysis.RCLike.Basic"


def fcj(t):
    """Returns ( * ` t ) ."""
    return f"( * ` {t} )"


limccj = dict(
    label="limccj", lean="Filter.Tendsto.conj", module=RCL,
    text="The complex conjugate of a function has as limit the conjugate "
    "of its limit.  Compare ~ limcco and ~ limcre .",
    hyps=[H1, H2],
    concl="|- ( ph -> ( * ` C ) e. ( ( x e. A |-> ( * ` B ) ) "
    "limCC D ) )",
    steps=comp(fcj, fncn("*", "cjf", "cjcncf", "CC"),
               [("h2", "cjcld", "yc")], "fveq2", "fveq2d"),
    dvlines=dv("x", "A C D ph") + dv("y", "x A B C D ph"),
)

ALL = [limccj]
