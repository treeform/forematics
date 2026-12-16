"""Sixth batch: bounds of complete lattices, ported from Lean's Mathlib."""
from theorems import HB, HL, HJ, HM, closure
from theorems2 import JN, MT, use3, use13

BASIC = "Mathlib.Order.BoundedOrder.Basic"
BLAT = "Mathlib.Order.BoundedOrder.Lattice"
H0 = "|- .0. = ( 0. ` K )"
H1 = "|- .1. = ( 1. ` K )"
GL = "( glb ` K )"
LU = "( lub ` K )"
LE = "( le ` K )"
A = "( K e. CLat /\\ X e. B )"
P3 = "( K e. CLat /\\ X e. B /\\ Y e. B )"


def bound_cl(label, bound, hyp, name, val, fn, cl, old, word):
    """Builds closure of the least or greatest element."""
    return dict(
        label=label, lean=None, module=None,
        text=f"The {word} element of a complete lattice belongs to its "
        f"base set.  Version of ~ {old} for the main part of the "
        "database, needed by the theorems ported from Lean's Mathlib "
        "that follow.  In Mathlib this element is part of the "
        "\"CompleteLattice\" structure.",
        hyps=[("b", HB), (name, hyp)],
        concl=f"|- ( K e. CLat -> {bound} e. B )",
        steps=[
            ("e", "eqid", "", f"|- {fn} = {fn}"),
            ("v", val, f"b e {name}",
             f"|- ( K e. CLat -> {bound} = ( {fn} ` B ) )"),
            ("ss", "ssid", "", "|- B C_ B"),
            ("ci", cl, "b e",
             f"|- ( ( K e. CLat /\\ B C_ B ) -> ( {fn} ` B ) e. B )"),
            ("c", "mpan2", "ss ci"),
            ("qed", "eqeltrd", "v c"),
        ],
    )


clat0cl = bound_cl("clat0cl", ".0.", H0, "0", "p0val", GL, "clatglbcl",
                   "clatp0cl", "least")
clat1cl = bound_cl("clat1cl", ".1.", H1, "1", "p1val", LU, "clatlubcl",
                   "clatp1cl", "greatest")

DOM = [
    ("eu", "eqid", "", f"|- {LU} = {LU}"),
    ("eg", "eqid", "", f"|- {GL} = {GL}"),
    ("ic", "isclat", "b eu eg", f"|- ( K e. CLat <-> ( K e. Poset /\\ "
     f"( dom {LU} = ~P B /\\ dom {GL} = ~P B ) ) )"),
    ("d1", "simprbi", "ic"),
    ("bv", "fvex", "", "|- ( Base ` K ) e. _V"),
    ("be", "eqeltri", "b bv"),
    ("pw", "pwid", "be"),
    ("pwd", "a1i", "pw", "|- ( K e. CLat -> B e. ~P B )"),
    ("k", "simpl", "", f"|- ( {A} -> K e. CLat )"),
    ("x", "simpr", "", f"|- ( {A} -> X e. B )"),
]

clat0le = dict(
    label="clat0le", lean="bot__le", module=BASIC,
    text="The least element of a complete lattice is less than or equal "
    "to every element.",
    hyps=[("b", HB), ("l", HL), ("0", H0)],
    concl=f"|- ( {A} -> .0. .<_ X )",
    steps=DOM + [
        ("d2", "simprd", "d1"),
        ("d3", "eleqtrrd", "pwd d2"),
        ("d4", "adantr", "d3", f"|- ( {A} -> B e. dom {GL} )"),
        ("qed", "p0le", "b eg l 0 k x d4"),
    ],
)

clatle1 = dict(
    label="clatle1", lean="le__top", module=BASIC,
    text="Every element of a complete lattice is less than or equal to "
    "the greatest element.",
    hyps=[("b", HB), ("l", HL), ("1", H1)],
    concl=f"|- ( {A} -> X .<_ .1. )",
    steps=DOM + [
        ("d2", "simpld", "d1"),
        ("d3", "eleqtrrd", "pwd d2"),
        ("d4", "adantr", "d3", f"|- ( {A} -> B e. dom {LU} )"),
        ("qed", "ple1", "b eu l 1 k x d4"),
    ],
)

ASTART = [
    ("e", "eqid", "", f"|- {LE} = {LE}"),
    ("k", "simpl", "", f"|- ( {A} -> K e. CLat )"),
    ("x", "simpr", "", f"|- ( {A} -> X e. B )"),
    ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
    ("kl", "syl", "k cl"),
]


def absorb(label, lean, text, bound, op, lemma, low, lhs, rhs):
    """Builds an identity for a join or meet with a bound."""
    zero = bound == ".0."
    name = "0" if zero else "1"
    hop = ("j", HJ) if op == JN else ("m", HM)
    small, big = (bound, "X") if zero else ("X", bound)
    facts = "kl z x" if zero else "kl x z"
    steps = ASTART + [
        ("zi", "clat0cl" if zero else "clat1cl", f"b {name}",
         f"|- ( K e. CLat -> {bound} e. B )"),
        ("z", "syl", "k zi"),
        ("le", "clat0le" if zero else "clatle1", f"b e {name}",
         f"|- ( {A} -> {small} {LE} {big} )"),
    ]
    steps += use3("q", lemma, f"b e {hop[0]}", facts, small, big,
                  f"( {small} {LE} {big} <-> {lhs} = {rhs} )")
    steps.append(("qed", "mpbid", "le q"))
    return dict(
        label=label, lean=lean, module=BLAT, text=text,
        hyps=[("b", HB), hop, (name, H0 if zero else H1)],
        concl=f"|- ( {A} -> {lhs} = {rhs} )",
        steps=steps,
    )


clatj01 = absorb(
    "clatj01", "sup__bot__eq",
    "The join of an element of a complete lattice with the least "
    "element is the element itself.",
    ".0.", JN, "latleeqj2", True, "( X .\\/ .0. )", "X")
clatj02 = absorb(
    "clatj02", "bot__sup__eq",
    "The join of the least element of a complete lattice with an "
    "element is that element.",
    ".0.", JN, "latleeqj1", True, "( .0. .\\/ X )", "X")
clatm01 = absorb(
    "clatm01", "inf__bot__eq",
    "The meet of an element of a complete lattice with the least "
    "element is the least element.",
    ".0.", MT, "latleeqm2", True, "( X ./\\ .0. )", ".0.")
clatm02 = absorb(
    "clatm02", "bot__inf__eq",
    "The meet of the least element of a complete lattice with an "
    "element is the least element.",
    ".0.", MT, "latleeqm1", True, "( .0. ./\\ X )", ".0.")
clatj11 = absorb(
    "clatj11", "sup__top__eq",
    "The join of an element of a complete lattice with the greatest "
    "element is the greatest element.",
    ".1.", JN, "latleeqj1", False, "( X .\\/ .1. )", ".1.")
clatj12 = absorb(
    "clatj12", "top__sup__eq",
    "The join of the greatest element of a complete lattice with an "
    "element is the greatest element.",
    ".1.", JN, "latleeqj2", False, "( .1. .\\/ X )", ".1.")
clatm11 = absorb(
    "clatm11", "inf__top__eq",
    "The meet of an element of a complete lattice with the greatest "
    "element is the element itself.",
    ".1.", MT, "latleeqm1", False, "( X ./\\ .1. )", "X")
clatm12 = absorb(
    "clatm12", "top__inf__eq",
    "The meet of the greatest element of a complete lattice with an "
    "element is that element.",
    ".1.", MT, "latleeqm2", False, "( .1. ./\\ X )", "X")

LSTART = [
    ("k", "simpl", "", f"|- ( {A} -> K e. CLat )"),
    ("x", "simpr", "", f"|- ( {A} -> X e. B )"),
    ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
    ("kl", "syl", "k cl"),
]

clatle0 = dict(
    label="clatle0", lean="le__bot__iff", module=BASIC,
    text="An element of a complete lattice is less than or equal to the "
    "least element iff it is the least element.",
    hyps=[("b", HB), ("l", HL), ("0", H0)],
    concl=f"|- ( {A} -> ( X .<_ .0. <-> X = .0. ) )",
    steps=LSTART + [
        ("zi", "clat0cl", "b 0", "|- ( K e. CLat -> .0. e. B )"),
        ("z", "syl", "k zi"),
        ("le", "clat0le", "b l 0", f"|- ( {A} -> .0. .<_ X )"),
        ("n", "biantrud", "le", f"|- ( {A} -> ( X .<_ .0. <-> "
         "( X .<_ .0. /\\ .0. .<_ X ) ) )"),
    ]
    + use3("s", "latasymb", "b l", "kl x z", "X", ".0.",
           "( ( X .<_ .0. /\\ .0. .<_ X ) <-> X = .0. )")
    + [("qed", "bitrd", "n s")],
)

clat1le = dict(
    label="clat1le", lean="top__le__iff", module=BASIC,
    text="The greatest element of a complete lattice is less than or "
    "equal to an element iff that element is the greatest element.",
    hyps=[("b", HB), ("l", HL), ("1", H1)],
    concl=f"|- ( {A} -> ( .1. .<_ X <-> X = .1. ) )",
    steps=LSTART + [
        ("zi", "clat1cl", "b 1", "|- ( K e. CLat -> .1. e. B )"),
        ("z", "syl", "k zi"),
        ("le", "clatle1", "b l 1", f"|- ( {A} -> X .<_ .1. )"),
        ("n", "biantrurd", "le", f"|- ( {A} -> ( .1. .<_ X <-> "
         "( X .<_ .1. /\\ .1. .<_ X ) ) )"),
    ]
    + use3("s", "latasymb", "b l", "kl x z", "X", ".1.",
           "( ( X .<_ .1. /\\ .1. .<_ X ) <-> X = .1. )")
    + [("qed", "bitrd", "n s")],
)

PSTART = [
    ("e", "eqid", "", f"|- {LE} = {LE}"),
    ("k", "simp1", "", f"|- ( {P3} -> K e. CLat )"),
    ("x", "simp2", "", f"|- ( {P3} -> X e. B )"),
    ("y", "simp3", "", f"|- ( {P3} -> Y e. B )"),
    ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
    ("kl", "syl", "k cl"),
]


def both(label, lean, text, bound, op, cl, hcl, iff, glb, order):
    """Builds the law for a join or meet that equals a bound."""
    zero = bound == ".0."
    name = "0" if zero else "1"
    hop = ("j", HJ) if op == JN else ("m", HM)
    c = f"( X {op} Y )"

    def rel(a):
        return f"{a} {LE} {bound}" if zero else f"{bound} {LE} {a}"

    def inst(n, a):
        return [
            (n + "i", iff, f"b e {name}", f"|- ( ( K e. CLat /\\ {a} e. B ) "
             f"-> ( {rel(a)} <-> {a} = {bound} ) )"),
        ]

    steps = PSTART + [
        ("zi", "clat0cl" if zero else "clat1cl", f"b {name}",
         f"|- ( K e. CLat -> {bound} e. B )"),
        ("z", "syl", "k zi"),
    ]
    steps += closure("c", cl, hcl, "kl", "x", "y", "X", "Y", op)
    steps += inst("e1", c) + [("e1", "syl2anc", "k c e1i")]
    pair = f"( {rel('X')} /\\ {rel('Y')} )"
    if zero:
        steps += use13("e2", glb, f"b e {hop[0]}", "kl x y z", "X", "Y",
                       bound, f"( {pair} <-> {rel(c)} )")
    else:
        steps += use13("e2", glb, f"b e {hop[0]}", "kl z x y", bound, "X",
                       "Y", f"( {pair} <-> {rel(c)} )")
    steps += inst("e3", "X") + [("e3", "syl2anc", "k x e3i")]
    steps += inst("e4", "Y") + [("e4", "syl2anc", "k y e4i")]
    steps += [
        ("e5", "anbi12d", "e3 e4"),
        ("e6", "bitr3d", "e2 e5"),
        ("qed", "bitr3d", "e1 e6"),
    ]
    return dict(
        label=label, lean=lean, module=BLAT, text=text,
        hyps=[("b", HB), hop, (name, H0 if zero else H1)],
        concl=f"|- ( {P3} -> ( {c} = {bound} <-> "
        f"( X = {bound} /\\ Y = {bound} ) ) )",
        steps=steps,
    )


clatjeq0 = both(
    "clatjeq0", "sup__eq__bot__iff",
    "The join of two elements of a complete lattice is the least "
    "element iff both elements are the least element.",
    ".0.", JN, "latjcl", "b j", "clatle0", "latjle12", True)
clatmeq1 = both(
    "clatmeq1", "inf__eq__top__iff",
    "The meet of two elements of a complete lattice is the greatest "
    "element iff both elements are the greatest element.",
    ".1.", MT, "latmcl", "b m", "clat1le", "latlem12", False)

ALL = [
    clat0cl, clat1cl, clat0le, clatle1, clatj01, clatj02, clatm01,
    clatm02, clatj11, clatj12, clatm11, clatm12, clatle0, clat1le,
    clatjeq0, clatmeq1,
]
