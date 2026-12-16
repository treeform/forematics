"""Third batch of lattice theorems ported from Lean's Mathlib."""
from theorems import HB, HL, HJ, HM, D
from theorems2 import E, JN, MT, LAT, DEFS, ESTART, use3


def iff(label, lean, text, op, deduction, a, b, h5, h6, bound, first):
    """Builds the closed biconditional form of a congruence law."""
    l1, l2 = a
    r1, r2 = b
    lhs = f"( {l1} {op} {l2} )"
    rhs = f"( {r1} {op} {r2} )"
    eq = f"{lhs} = {rhs}"
    c = f"( {h5} /\\ {h6} )"
    g = f"( {E} /\\ {c} )"
    f = f"( {E} /\\ {eq} )"
    names = {"X": "x", "Y": "y", "Z": "z"}
    hyp = "b l j" if op == JN else "b l m"
    steps = list(ESTART)
    steps += [
        ("gk", "simpll", "", f"|- ( {g} -> K e. Lat )"),
        ("gx", "simplr1", "", f"|- ( {g} -> X e. B )"),
        ("gy", "simplr2", "", f"|- ( {g} -> Y e. B )"),
        ("gz", "simplr3", "", f"|- ( {g} -> Z e. B )"),
        ("g5", "simprl", "", f"|- ( {g} -> {h5} )"),
        ("g6", "simprr", "", f"|- ( {g} -> {h6} )"),
        ("r", deduction, f"{hyp} gk gx gy gz g5 g6"),
        ("rex", "ex", "r"),
        ("fe", "simpr", "", f"|- ( {f} -> {eq} )"),
    ]
    if op == JN:
        own = l2 if first else l1
        other = r2 if first else r1
        steps += use3("p", bound, hyp, f"k {names[l1]} {names[l2]}",
                      l1, l2, f"{own} .<_ {lhs}")
        steps += [
            ("pf", "adantr", "p", f"|- ( {f} -> {own} .<_ {lhs} )"),
            ("f5", "breqtrd", "pf fe"),
        ]
        steps += use3("q", bound, hyp, f"k {names[r1]} {names[r2]}",
                      r1, r2, f"{other} .<_ {rhs}")
        steps += [
            ("qf", "adantr", "q", f"|- ( {f} -> {other} .<_ {rhs} )"),
            ("f6", "breqtrrd", "qf fe"),
        ]
    else:
        own = l2 if first else l1
        other = r2 if first else r1
        steps += use3("p", bound, hyp, f"k {names[l1]} {names[l2]}",
                      l1, l2, f"{lhs} .<_ {own}")
        steps += [
            ("pf", "adantr", "p", f"|- ( {f} -> {lhs} .<_ {own} )"),
            ("f5", "eqbrtrrd", "fe pf"),
        ]
        steps += use3("q", bound, hyp, f"k {names[r1]} {names[r2]}",
                      r1, r2, f"{rhs} .<_ {other}")
        steps += [
            ("qf", "adantr", "q", f"|- ( {f} -> {rhs} .<_ {other} )"),
            ("f6", "eqbrtrd", "fe qf"),
        ]
    steps += [
        ("fj", "jca", "f5 f6"),
        ("fex", "ex", "fj"),
        ("qed", "impbid", "fex rex"),
    ]
    return dict(
        label=label, lean=lean, module=LAT, text=text,
        hyps=[("b", HB), ("l", HL), ("j", HJ) if op == JN else ("m", HM)],
        concl=f"|- ( {E} -> ( {eq} <-> {c} ) )",
        steps=steps,
    )


latjcongl = iff(
    "latjcongl", "sup__eq__sup__iff__left",
    "Two joins with the same left operand are equal iff each right "
    "operand is less than or equal to the other join.  Closed form of "
    "~ latjcongld .",
    JN, "latjcongld", ("X", "Y"), ("X", "Z"),
    "Y .<_ ( X .\\/ Z )", "Z .<_ ( X .\\/ Y )", "latlej2", True,
)
latjcongr = iff(
    "latjcongr", "sup__eq__sup__iff__right",
    "Two joins with the same right operand are equal iff each left "
    "operand is less than or equal to the other join.  Closed form of "
    "~ latjcongrd .",
    JN, "latjcongrd", ("X", "Z"), ("Y", "Z"),
    "X .<_ ( Y .\\/ Z )", "Y .<_ ( X .\\/ Z )", "latlej1", False,
)
latmcongl = iff(
    "latmcongl", "inf__eq__inf__iff__left",
    "Two meets with the same left operand are equal iff each meet is "
    "less than or equal to the right operand of the other.  Closed form "
    "of ~ latmcongld .",
    MT, "latmcongld", ("X", "Y"), ("X", "Z"),
    "( X ./\\ Z ) .<_ Y", "( X ./\\ Y ) .<_ Z", "latmle2", True,
)
latmcongr = iff(
    "latmcongr", "inf__eq__inf__iff__right",
    "Two meets with the same right operand are equal iff each meet is "
    "less than or equal to the left operand of the other.  Closed form "
    "of ~ latmcongrd .",
    MT, "latmcongrd", ("X", "Z"), ("Y", "Z"),
    "( Y ./\\ Z ) .<_ X", "( X ./\\ Z ) .<_ Y", "latmle1", False,
)

H5 = "( X ./\\ Z ) .<_ ( Y ./\\ Z )"
H6 = "( X .\\/ Z ) .<_ ( Y .\\/ Z )"
C = f"( {H5} /\\ {H6} )"
G = f"( {D} /\\ {C} )"
dlatlecan = dict(
    label="dlatlecan", lean="le__of__inf__le__sup__le", module=DEFS,
    text="Cancellation law for the ordering of a distributive lattice: "
    "an element is less than or equal to another if this holds for "
    "both their meets and their joins with a third element.  Closed "
    "form of ~ dlatlecand .",
    hyps=[("b", HB), ("l", HL), ("j", HJ), ("m", HM)],
    concl=f"|- ( {D} -> ( {C} -> X .<_ Y ) )",
    steps=[
        ("gk", "simpll", "", f"|- ( {G} -> K e. DLat )"),
        ("gx", "simplr1", "", f"|- ( {G} -> X e. B )"),
        ("gy", "simplr2", "", f"|- ( {G} -> Y e. B )"),
        ("gz", "simplr3", "", f"|- ( {G} -> Z e. B )"),
        ("g5", "simprl", "", f"|- ( {G} -> {H5} )"),
        ("g6", "simprr", "", f"|- ( {G} -> {H6} )"),
        ("r", "dlatlecand", "b l j m gk gx gy gz g5 g6"),
        ("qed", "ex", "r"),
    ],
)

ALL = [latjcongl, latjcongr, latmcongl, latmcongr, dlatlecan]
