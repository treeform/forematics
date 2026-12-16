"""Fourth batch of lattice theorems ported from Lean's Mathlib."""
from theorems import HB, HL, HJ, HM, closure
from theorems2 import JN, MT, DEFS, use3


def weaken(label, lean, text, op, cl, hcl, bound, first):
    """Builds a deduction that weakens an ordering by a join or meet."""
    hyp = "b l j" if op == JN else "b l m"
    xy = f"( X {op} Y )"
    side = "X" if first else "Y"
    ref = "2" if first else "3"
    steps = closure("c", cl, hcl, "1", "2", "3", "X", "Y", op)
    if op == JN:
        steps += use3("a", bound, hyp, "1 2 3", "X", "Y", f"{side} .<_ {xy}")
        steps.append(("qed", "lattrd", f"b l 1 4 {ref} c 5 a"))
        given, concl = f"Z .<_ {side}", f"Z .<_ {xy}"
    else:
        steps += use3("a", bound, hyp, "1 2 3", "X", "Y", f"{xy} .<_ {side}")
        steps.append(("qed", "lattrd", f"b l 1 c {ref} 4 a 5"))
        given, concl = f"{side} .<_ Z", f"{xy} .<_ Z"
    return dict(
        label=label, lean=lean, module=DEFS, text=text,
        hyps=[
            ("b", HB), ("l", HL),
            ("j", HJ) if op == JN else ("m", HM),
            ("1", "|- ( ph -> K e. Lat )"),
            ("2", "|- ( ph -> X e. B )"),
            ("3", "|- ( ph -> Y e. B )"),
            ("4", "|- ( ph -> Z e. B )"),
            ("5", f"|- ( ph -> {given} )"),
        ],
        concl=f"|- ( ph -> {concl} )",
        steps=steps,
    )


latlelej1d = weaken(
    "latlelej1d", "le__sup__of__le__left",
    "An element less than or equal to the first operand of a join is "
    "less than or equal to the join (deduction form).",
    JN, "latjcl", "b j", "latlej1", True,
)
latlelej2d = weaken(
    "latlelej2d", "le__sup__of__le__right",
    "An element less than or equal to the second operand of a join is "
    "less than or equal to the join (deduction form).",
    JN, "latjcl", "b j", "latlej2", False,
)
latmlele1d = weaken(
    "latmlele1d", "inf__le__of__left__le",
    "A meet is less than or equal to any element that its first operand "
    "is less than or equal to (deduction form).",
    MT, "latmcl", "b m", "latmle1", True,
)
latmlele2d = weaken(
    "latmlele2d", "inf__le__of__right__le",
    "A meet is less than or equal to any element that its second "
    "operand is less than or equal to (deduction form).",
    MT, "latmcl", "b m", "latmle2", False,
)

ALL = [latlelej1d, latlelej2d, latmlele1d, latmlele2d]
