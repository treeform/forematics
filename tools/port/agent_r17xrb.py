"""Strict order of extended reals through numbers in between, from Mathlib's
Data.EReal.Basic."""
AUTHOR = "opus"
ERB = "Mathlib.Data.EReal.Basic"
T = "( A e. RR* /\\ B e. RR* )"
BT = "( A < x /\\ x < B )"
DV = ["$d x A $.", "$d x B $."]


def back(dom, elre, src):
    """Returns the steps for the converse direction over dom."""
    tx = f"( {T} /\\ x e. {dom} )"
    return [
        ("a", "simpll", "", f"|- ( {tx} -> A e. RR* )"),
        ("b", "simplr", "", f"|- ( {tx} -> B e. RR* )"),
        ("x0", "simpr", "", f"|- ( {tx} -> x e. {dom} )"),
    ] + elre + [
        ("x", "rexrd", src),
        ("t0", "xrlttr", "", f"|- ( ( A e. RR* /\\ x e. RR* /\\ B e. RR* ) "
         f"-> ( {BT} -> A < B ) )"),
        ("t", "syl3anc", "a x b t0"),
        ("bwd", "rexlimdva", "t",
         f"|- ( {T} -> ( E. x e. {dom} {BT} -> A < B ) )"),
    ]


QB = f"|- ( ( A e. RR* /\\ B e. RR* /\\ A < B ) -> E. x e. QQ {BT} )"
xrltqbtwn = dict(
    label="xrltqbtwn", lean="EReal.lt__iff__exists__rat__btwn", module=ERB,
    text="One extended real is less than another iff a rational number lies "
    "strictly between them.  Compare ~ qbtwnxr .",
    hyps=[],
    concl=f"|- ( {T} -> ( A < B <-> E. x e. QQ {BT} ) )",
    dvlines=DV,
    steps=[
        ("q", "qbtwnxr", "", QB),
        ("q1", "3expa", "q"),
        ("fwd", "ex", "q1"),
    ] + back("QQ", [
        ("xr0", "qre", "", "|- ( x e. QQ -> x e. RR )"),
        ("xr", "syl", "x0 xr0"),
    ], "xr") + [
        ("qed", "impbid", "fwd bwd"),
    ],
)

xrltrebtwn = dict(
    label="xrltrebtwn", lean="EReal.lt__iff__exists__real__btwn", module=ERB,
    text="One extended real is less than another iff a real number lies "
    "strictly between them.  Compare ~ xrltqbtwn .",
    hyps=[],
    concl=f"|- ( {T} -> ( A < B <-> E. x e. RR {BT} ) )",
    dvlines=DV,
    steps=[
        ("q", "qbtwnxr", "", QB),
        ("q1", "3expa", "q"),
        ("s0", "qssre", ""),
        ("s", "ssrexv", "", f"|- ( QQ C_ RR -> ( E. x e. QQ {BT} -> "
         f"E. x e. RR {BT} ) )"),
        ("s1", "ax-mp", "s0 s"),
        ("q2", "syl", "q1 s1"),
        ("fwd", "ex", "q2"),
    ] + back("RR", [], "x0") + [
        ("qed", "impbid", "fwd bwd"),
    ],
)

ALL = [xrltqbtwn, xrltrebtwn]
