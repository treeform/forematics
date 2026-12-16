"""Fifth batch: meet rearrangements for every lattice, from Mathlib."""
from theorems import HB, HJ, HM, closure
from theorems2 import E, JN, MT, DEFS, ESTART, use3, use13

Q = "( K e. Lat /\\ ( X e. B /\\ Y e. B ) /\\ ( Z e. B /\\ W e. B ) )"
NOTE = "  Unlike ~ {old} , this holds in every lattice."


def m(a, b):
    """Returns the meet of two expressions."""
    return f"( {a} ./\\ {b} )"


def thm(label, lean, text, concl, steps, op=MT, ante=E, start=ESTART):
    """Packs one closed theorem of this batch."""
    return dict(
        label=label, lean=lean, module=DEFS, text=text,
        hyps=[("b", HB), ("j", HJ) if op == JN else ("m", HM)],
        concl=f"|- ( {ante} -> {concl} )",
        steps=list(start) + steps,
    )


latmlcom = thm(
    "latmlcom", "inf__left__comm",
    "Swap the first two operands of a nested lattice meet."
    + NOTE.format(old="latm12"),
    f"{m('X', m('Y', 'Z'))} = {m('Y', m('X', 'Z'))}",
    use3("c", "latmcom", "b m", "k x y", "X", "Y",
         f"{m('X', 'Y')} = {m('Y', 'X')}")
    + [("o", "oveq1d", "c", f"|- ( {E} -> {m(m('X', 'Y'), 'Z')} = "
        f"{m(m('Y', 'X'), 'Z')} )")]
    + use13("a1", "latmass", "b m", "k x y z", "X", "Y", "Z",
            f"{m(m('X', 'Y'), 'Z')} = {m('X', m('Y', 'Z'))}")
    + use13("a2", "latmass", "b m", "k y x z", "Y", "X", "Z",
            f"{m(m('Y', 'X'), 'Z')} = {m('Y', m('X', 'Z'))}")
    + [("qed", "3eqtr3d", "o a1 a2")],
)

latmrcom = thm(
    "latmrcom", "inf__right__comm",
    "Swap the last two operands of a nested lattice meet."
    + NOTE.format(old="latm32"),
    f"{m(m('X', 'Y'), 'Z')} = {m(m('X', 'Z'), 'Y')}",
    use3("c", "latmcom", "b m", "k y z", "Y", "Z",
         f"{m('Y', 'Z')} = {m('Z', 'Y')}")
    + [("o", "oveq2d", "c", f"|- ( {E} -> {m('X', m('Y', 'Z'))} = "
        f"{m('X', m('Z', 'Y'))} )")]
    + use13("a1", "latmass", "b m", "k x y z", "X", "Y", "Z",
            f"{m(m('X', 'Y'), 'Z')} = {m('X', m('Y', 'Z'))}")
    + use13("a2", "latmass", "b m", "k x z y", "X", "Z", "Y",
            f"{m(m('X', 'Z'), 'Y')} = {m('X', m('Z', 'Y'))}")
    + [("qed", "3eqtr4d", "o a1 a2")],
)


def rot(label, lean, word, op, ass, com, cl, hyp):
    """Builds a rotation of three operands to the left."""
    def o(a, b):
        return f"( {a} {op} {b} )"
    return thm(
        label, lean,
        f"Rotate the three operands of a lattice {word} to the left.",
        f"{o(o('X', 'Y'), 'Z')} = {o(o('Y', 'Z'), 'X')}",
        use13("a", ass, hyp, "k x y z", "X", "Y", "Z",
              f"{o(o('X', 'Y'), 'Z')} = {o('X', o('Y', 'Z'))}")
        + closure("yz", cl, hyp, "k", "y", "z", "Y", "Z", op)
        + use3("c", com, hyp, "k x yz", "X", o("Y", "Z"),
               f"{o('X', o('Y', 'Z'))} = {o(o('Y', 'Z'), 'X')}")
        + [("qed", "eqtrd", "a c")],
        op=op,
    )


latjlrot = rot("latjlrot", "sup__rotate", "join", JN,
               "latjass", "latjcom", "latjcl", "b j")
latmlrot = rot("latmlrot", "inf__rotate", "meet", MT,
               "latmass", "latmcom", "latmcl", "b m")


def rot2(label, lean, word, op, lcom, com, hyp):
    """Builds a rotation of three right nested operands."""
    def o(a, b):
        return f"( {a} {op} {b} )"
    return thm(
        label, lean,
        f"Rotate the three operands of a right nested lattice {word}.",
        f"{o('X', o('Y', 'Z'))} = {o('Y', o('Z', 'X'))}",
        use13("a", lcom, hyp, "k x y z", "X", "Y", "Z",
              f"{o('X', o('Y', 'Z'))} = {o('Y', o('X', 'Z'))}")
        + use3("c", com, hyp, "k x z", "X", "Z",
               f"{o('X', 'Z')} = {o('Z', 'X')}")
        + [
            ("o", "oveq2d", "c", f"|- ( {E} -> {o('Y', o('X', 'Z'))} = "
             f"{o('Y', o('Z', 'X'))} )"),
            ("qed", "eqtrd", "a o"),
        ],
        op=op,
    )


latjlrot2 = rot2("latjlrot2", "sup__rotate'", "join", JN,
                 "latj12", "latjcom", "b j")
latmlrot2 = rot2("latmlrot2", "inf__rotate'", "meet", MT,
                 "latmlcom", "latmcom", "b m")

latmswap = thm(
    "latmswap", "inf__left__right__swap",
    "Swap the outer operands of a nested lattice meet.",
    f"{m(m('X', 'Y'), 'Z')} = {m(m('Z', 'Y'), 'X')}",
    use13("a", "latmlrot", "b m", "k x y z", "X", "Y", "Z",
          f"{m(m('X', 'Y'), 'Z')} = {m(m('Y', 'Z'), 'X')}")
    + use3("c", "latmcom", "b m", "k y z", "Y", "Z",
           f"{m('Y', 'Z')} = {m('Z', 'Y')}")
    + [
        ("o", "oveq1d", "c", f"|- ( {E} -> {m(m('Y', 'Z'), 'X')} = "
         f"{m(m('Z', 'Y'), 'X')} )"),
        ("qed", "eqtrd", "a o"),
    ],
)

QSTART = [
    ("k", "simp1", "", f"|- ( {Q} -> K e. Lat )"),
    ("x", "simp2l", "", f"|- ( {Q} -> X e. B )"),
    ("y", "simp2r", "", f"|- ( {Q} -> Y e. B )"),
    ("z", "simp3l", "", f"|- ( {Q} -> Z e. B )"),
    ("w", "simp3r", "", f"|- ( {Q} -> W e. B )"),
]
ZW = m("Z", "W")
YW = m("Y", "W")
latm4com = thm(
    "latm4com", "inf__inf__inf__comm",
    "Swap the two inner operands of a lattice meet of four elements."
    + NOTE.format(old="latm4"),
    f"{m(m('X', 'Y'), ZW)} = {m(m('X', 'Z'), YW)}",
    use13("l", "latmlcom", "b m", "k y z w", "Y", "Z", "W",
          f"{m('Y', ZW)} = {m('Z', YW)}")
    + [("o", "oveq2d", "l", f"|- ( {Q} -> {m('X', m('Y', ZW))} = "
        f"{m('X', m('Z', YW))} )")]
    + closure("zw", "latmcl", "b m", "k", "z", "w", "Z", "W", MT)
    + closure("yw", "latmcl", "b m", "k", "y", "w", "Y", "W", MT)
    + use13("a1", "latmass", "b m", "k x y zw", "X", "Y", ZW,
            f"{m(m('X', 'Y'), ZW)} = {m('X', m('Y', ZW))}")
    + use13("a2", "latmass", "b m", "k x z yw", "X", "Z", YW,
            f"{m(m('X', 'Z'), YW)} = {m('X', m('Z', YW))}")
    + [("qed", "3eqtr4d", "o a1 a2")],
    ante=Q, start=QSTART,
)


def four(a, b, c, d):
    """Returns the instance of latm4com for four operands."""
    return (
        f"|- ( ( K e. Lat /\\ ( {a} e. B /\\ {b} e. B ) /\\ ( {c} e. B /\\ "
        f"{d} e. B ) ) -> {m(m(a, b), m(c, d))} = {m(m(a, c), m(b, d))} )"
    )


latmmdi = thm(
    "latmmdi", "inf__inf__distrib__left",
    "Lattice meet distributes over itself from the left."
    + NOTE.format(old="latmmdiN"),
    f"{m('X', m('Y', 'Z'))} = {m(m('X', 'Y'), m('X', 'Z'))}",
    [
        ("idi", "latmidm", "b m",
         f"|- ( ( K e. Lat /\\ X e. B ) -> {m('X', 'X')} = X )"),
        ("id", "syl2anc", "k x idi"),
        ("o", "oveq1d", "id", f"|- ( {E} -> {m(m('X', 'X'), m('Y', 'Z'))} "
         f"= {m('X', m('Y', 'Z'))} )"),
        ("fi", "latm4com", "b m", four("X", "X", "Y", "Z")),
        ("f", "syl122anc", "k x x y z fi"),
        ("qed", "eqtr3d", "o f"),
    ],
)

latmmdi2 = thm(
    "latmmdi2", "inf__inf__distrib__right",
    "Lattice meet distributes over itself from the right."
    + NOTE.format(old="latmmdir"),
    f"{m(m('X', 'Y'), 'Z')} = {m(m('X', 'Z'), m('Y', 'Z'))}",
    [
        ("idi", "latmidm", "b m",
         f"|- ( ( K e. Lat /\\ Z e. B ) -> {m('Z', 'Z')} = Z )"),
        ("id", "syl2anc", "k z idi"),
        ("o", "oveq2d", "id", f"|- ( {E} -> {m(m('X', 'Y'), m('Z', 'Z'))} "
         f"= {m(m('X', 'Y'), 'Z')} )"),
        ("fi", "latm4com", "b m", four("X", "Y", "Z", "Z")),
        ("f", "syl122anc", "k x y z z fi"),
        ("qed", "eqtr3d", "o f"),
    ],
)

ALL = [
    latmlcom, latmrcom, latjlrot, latmlrot, latjlrot2, latmlrot2,
    latmswap, latm4com, latmmdi, latmmdi2,
]
