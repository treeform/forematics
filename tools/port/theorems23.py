"""Twenty-third batch: abelian group identities from Mathlib."""
from theorems20 import GBASIC, HB, HP, HN, HM, inv, add, sub

A3 = "( G e. Abel /\\ X e. B /\\ Y e. B )"
AQ = "( G e. Abel /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"
A4 = "( G e. Abel /\\ ( X e. B /\\ Y e. B ) /\\ ( Z e. B /\\ W e. B ) )"
MINUS = "( -g ` G )"
ZERO = "( 0g ` G )"
NAMES = {"b": HB, "p": HP, "n": HN, "m": HM}
AG = [("ag", "ablgrp", "", "|- ( G e. Abel -> G e. Grp )")]
S3 = [
    ("a", "simp1", "", f"|- ( {A3} -> G e. Abel )"),
    ("x", "simp2", "", f"|- ( {A3} -> X e. B )"),
    ("y", "simp3", "", f"|- ( {A3} -> Y e. B )"),
] + AG + [("g", "syl", "a ag")]
SQ = [
    ("a", "simpl", "", f"|- ( {AQ} -> G e. Abel )"),
    ("x", "simpr1", "", f"|- ( {AQ} -> X e. B )"),
    ("y", "simpr2", "", f"|- ( {AQ} -> Y e. B )"),
    ("z", "simpr3", "", f"|- ( {AQ} -> Z e. B )"),
] + AG + [("g", "syl", "a ag")]
S4 = [
    ("a", "simp1", "", f"|- ( {A4} -> G e. Abel )"),
    ("x", "simp2l", "", f"|- ( {A4} -> X e. B )"),
    ("y", "simp2r", "", f"|- ( {A4} -> Y e. B )"),
    ("z", "simp3l", "", f"|- ( {A4} -> Z e. B )"),
    ("w", "simp3r", "", f"|- ( {A4} -> W e. B )"),
] + AG + [("g", "syl", "a ag")]


def thm(label, lean, text, hyps, ante, concl, steps):
    """Packs one closed abelian group theorem."""
    start = {A3: S3, AQ: SQ, A4: S4}[ante]
    return dict(
        label=label, lean=lean, module=GBASIC, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=start + steps,
    )


def g3(n, ref, hyp, a, b, fa, fb, concl):
    """Applies a group lemma with two elements."""
    return [
        (n + "i", ref, hyp,
         f"|- ( ( G e. Grp /\\ {a} e. B /\\ {b} e. B ) -> {concl} )"),
        (n, "syl3anc", f"g {fa} {fb} {n}i"),
    ]


def g13(n, ref, hyp, a, b, c, fa, fb, fc, concl):
    """Applies a group lemma with three elements."""
    return [
        (n + "i", ref, hyp, f"|- ( ( G e. Grp /\\ ( {a} e. B /\\ {b} e. B "
         f"/\\ {c} e. B ) ) -> {concl} )"),
        (n, "syl13anc", f"g {fa} {fb} {fc} {n}i"),
    ]


def com(n, a, b, fa, fb):
    """Applies commutativity to two elements."""
    return [
        (n + "i", "ablcom", "b p", f"|- ( ( G e. Abel /\\ {a} e. B /\\ "
         f"{b} e. B ) -> {add(a, b)} = {add(b, a)} )"),
        (n, "syl3anc", f"a {fa} {fb} {n}i"),
    ]


def ncl(n, a, fa):
    """Returns the closure steps of an inverse."""
    return [
        (n + "i", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ {a} e. B ) -> {inv(a)} e. B )"),
        (n, "syl2anc", f"g {fa} {n}i"),
    ]


def scl(n, a, b, fa, fb, minus=".-", hyp="b m"):
    """Returns the closure steps of a difference."""
    return g3(n, "grpsubcl", hyp, a, b, fa, fb, f"( {a} {minus} {b} ) e. B")


def subval(n, a, b, fa, fb, minus=".-", hyp="b p n m"):
    """Unfolds a difference into a sum with an inverse."""
    return [
        (n + "i", "grpsubval", hyp, f"|- ( ( {a} e. B /\\ {b} e. B ) -> "
         f"( {a} {minus} {b} ) = {add(a, inv(b))} )"),
        (n, "syl2anc", f"{fa} {fb} {n}i"),
    ]


XMY, YMX = sub("X", "Y"), sub("Y", "X")
NX, NY = inv("X"), inv("Y")
S2 = ("s2", "ablsub2inv", "b m n a x y")

ablinvsub = thm(
    "ablinvsub", "inv__div'",
    "The inverse of a difference in an abelian group is the difference "
    "of the inverses.",
    "bmn", A3, f"{inv(XMY)} = {sub(NX, NY)}",
    g3("is", "grpinvsub", "b m n", "X", "Y", "x", "y",
       f"{inv(XMY)} = {YMX}") + [S2, ("qed", "eqtr4d", "is s2")],
)

ablsubinvadd = thm(
    "ablsubinvadd", "div__eq__inv__mul",
    "A difference in an abelian group is the sum of the inverse of the "
    "second element with the first.",
    "bpnm", A3, f"{XMY} = {add(NY, 'X')}",
    subval("sv", "X", "Y", "x", "y") + ncl("ny", "Y", "y")
    + com("c", "X", NY, "x", "ny") + [("qed", "eqtrd", "sv c")],
)

ablinvaddeqsub = thm(
    "ablinvaddeqsub", "inv__mul__eq__div",
    "The sum of the inverse of an element of an abelian group with "
    "another element is their difference in the opposite order.",
    "bpnm", A3, f"{add(NX, 'Y')} = {YMX}",
    subval("sv", "Y", "X", "y", "x") + ncl("nx", "X", "x")
    + com("c", "Y", NX, "y", "nx") + [("qed", "eqtr2d", "sv c")],
)

ablinvaddsub = thm(
    "ablinvaddsub", "inv__mul'",
    "The inverse of a sum in an abelian group is the inverse of the "
    "first element minus the second.",
    "bpnm", A3, f"{inv(add('X', 'Y'))} = {sub(NX, 'Y')}",
    [("ia", "ablinvadd", "b p n",
      f"|- ( {A3} -> {inv(add('X', 'Y'))} = {add(NX, NY)} )")]
    + ncl("nx", "X", "x") + subval("sv", NX, "Y", "nx", "y")
    + [("qed", "eqtr4d", "ia sv")],
)

ablinvsubinv = thm(
    "ablinvsubinv", "inv__inv__div__inv",
    "The inverse of a difference of inverses in an abelian group is "
    "the difference of the original elements.",
    "bmn", A3, f"{inv(sub(NX, NY))} = {XMY}",
    [S2, ("f", "fveq2d", "s2",
          f"|- ( {A3} -> {inv(sub(NX, NY))} = {inv(YMX)} )")]
    + g3("is", "grpinvsub", "b m n", "Y", "X", "y", "x",
         f"{inv(YMX)} = {XMY}") + [("qed", "eqtrd", "f is")],
)

YMZ, XMZ, ZMY, ZMX = sub("Y", "Z"), sub("X", "Z"), sub("Z", "Y"), sub("Z", "X")
XY, YX, XZ, ZX, YZ, ZY = (add("X", "Y"), add("Y", "X"), add("X", "Z"),
                          add("Z", "X"), add("Y", "Z"), add("Z", "Y"))

abladdsub12 = thm(
    "abladdsub12", "mul__div__left__comm",
    "Swap the first summand with the first element of a difference in "
    "an abelian group.",
    "bpm", AQ, f"{add('X', YMZ)} = {add('Y', XMZ)}",
    g13("a1", "grpaddsubass", "b p m", "X", "Y", "Z", "x", "y", "z",
        f"{sub(XY, 'Z')} = {add('X', YMZ)}")
    + g13("a2", "grpaddsubass", "b p m", "Y", "X", "Z", "y", "x", "z",
          f"{sub(YX, 'Z')} = {add('Y', XMZ)}")
    + com("c", "X", "Y", "x", "y") + [
        ("o", "oveq1d", "c", f"|- ( {AQ} -> {sub(XY, 'Z')} = "
         f"{sub(YX, 'Z')} )"),
        ("qed", "3eqtr3d", "o a1 a2"),
    ],
)


def ab13(n, ref, a, b, c, fa, fb, fc, concl):
    """Applies an abelian lemma with three elements."""
    return [
        (n + "i", ref, "b p m", f"|- ( ( G e. Abel /\\ ( {a} e. B /\\ "
         f"{b} e. B /\\ {c} e. B ) ) -> {concl} )"),
        (n, "syl13anc", f"a {fa} {fb} {fc} {n}i"),
    ]


ablsubaddcom = thm(
    "ablsubaddcom", "div__mul__comm",
    "Swap the first element of a difference with a summand added to it "
    "in an abelian group.",
    "bpm", AQ, f"{add(XMY, 'Z')} = {add(ZMY, 'X')}",
    ab13("b1", "abladdsub", "X", "Z", "Y", "x", "z", "y",
         f"{sub(XZ, 'Y')} = {add(XMY, 'Z')}")
    + ab13("b2", "abladdsub", "Z", "X", "Y", "z", "x", "y",
           f"{sub(ZX, 'Y')} = {add(ZMY, 'X')}")
    + com("c", "X", "Z", "x", "z") + [
        ("o", "oveq1d", "c", f"|- ( {AQ} -> {sub(XZ, 'Y')} = "
         f"{sub(ZX, 'Y')} )"),
        ("qed", "3eqtr3d", "o b1 b2"),
    ],
)

ZMW, WMZ = sub("Z", "W"), sub("W", "Z")
XW = add("X", "W")
LHS4 = sub(XMY, ZMW)
ablsubsubadd4 = thm(
    "ablsubsubadd4", "div__div__div__eq",
    "A difference of two differences in an abelian group as a single "
    "difference of sums.",
    "bpm", A4, f"{LHS4} = {sub(XW, YZ)}",
    [
        ("s4i", "ablsub4", "b p m", "|- ( ( G e. Abel /\\ ( X e. B /\\ "
         f"W e. B ) /\\ ( Y e. B /\\ Z e. B ) ) -> {sub(XW, YZ)} = "
         f"{add(XMY, WMZ)} )"),
        ("s4", "syl122anc", "a x w y z s4i"),
    ] + scl("sc", "X", "Y", "x", "y")
    + g13("ss", "grpsubsub", "b p m", XMY, "Z", "W", "sc", "z", "w",
          f"{LHS4} = {add(XMY, WMZ)}")
    + [("qed", "eqtr4d", "ss s4")],
)

YMW = sub("Y", "W")
ablsubsub4com = thm(
    "ablsubsub4com", "div__div__div__comm",
    "Swap the two inner elements of a difference of two differences in "
    "an abelian group.",
    "bpm", A4, f"{LHS4} = {sub(XMZ, YMW)}",
    [
        ("e1", "ablsubsubadd4", "b p m",
         f"|- ( {A4} -> {LHS4} = {sub(XW, YZ)} )"),
        ("e2i", "ablsubsubadd4", "b p m", "|- ( ( G e. Abel /\\ ( X e. B "
         f"/\\ Z e. B ) /\\ ( Y e. B /\\ W e. B ) ) -> {sub(XMZ, YMW)} = "
         f"{sub(XW, ZY)} )"),
        ("e2", "syl122anc", "a x z y w e2i"),
    ] + com("c", "Y", "Z", "y", "z") + [
        ("o", "oveq2d", "c",
         f"|- ( {A4} -> {sub(XW, YZ)} = {sub(XW, ZY)} )"),
        ("e3", "eqtrd", "e1 o"),
        ("qed", "eqtr4d", "e3 e2"),
    ],
)

ablnpncan2 = thm(
    "ablnpncan2", "div__eq__div__mul__div",
    "Split a difference in an abelian group at a third element.",
    "bpm", AQ, f"{XMY} = {add(ZMY, XMZ)}",
    scl("c1", "X", "Z", "x", "z") + scl("c2", "Z", "Y", "z", "y")
    + g13("np", "grpnpncan", "b p m", "X", "Z", "Y", "x", "z", "y",
          f"{add(XMZ, ZMY)} = {XMY}")
    + com("c", XMZ, ZMY, "c1", "c2") + [("qed", "eqtr3d", "np c")],
)

ablsubsubcan = dict(
    label="ablsubsubcan", lean="div__div__cancel__left", module=GBASIC,
    text="Subtracting from a difference in an abelian group its own "
    "first element leaves the inverse of the second.",
    hyps=[("b", HB), ("m", HM), ("n", HN)],
    concl=f"|- ( {A3} -> {sub(XMY, 'X')} = {NY} )",
    steps=S3 + [
        ("ez", "eqid", "", f"|- {ZERO} = {ZERO}"),
        ("s32", "ablsub32", "b m a x y x"),
        ("idi", "grpsubid", "b ez m",
         f"|- ( ( G e. Grp /\\ X e. B ) -> {sub('X', 'X')} = {ZERO} )"),
        ("id", "syl2anc", "g x idi"),
        ("o", "oveq1d", "id", f"|- ( {A3} -> {sub(sub('X', 'X'), 'Y')} = "
         f"{sub(ZERO, 'Y')} )"),
        ("vi", "grpinvval2", "b m n ez",
         f"|- ( ( G e. Grp /\\ Y e. B ) -> {NY} = {sub(ZERO, 'Y')} )"),
        ("v", "syl2anc", "g y vi"),
        ("e1", "eqtrd", "s32 o"),
        ("qed", "eqtr4d", "e1 v"),
    ],
)

ableqsubadd = thm(
    "ableqsubadd", "eq__div__iff__mul__eq''",
    "An element of an abelian group equals a difference iff adding it "
    "to the subtracted element gives the first element of the "
    "difference.",
    "bpm", AQ, f"( X = {YMZ} <-> {ZX} = Y )",
    ab13("sa", "ablsubadd", "Y", "Z", "X", "y", "z", "x",
         f"( {YMZ} = X <-> {ZX} = Y )") + [
        ("ec", "eqcom", "", f"|- ( X = {YMZ} <-> {YMZ} = X )"),
        ("qed", "bitrid", "ec sa"),
    ],
)

ablsubaddcanl = thm(
    "ablsubaddcanl", "div__mul__cancel__left",
    "Subtracting from an element of an abelian group a sum that starts "
    "with it leaves the inverse of the other summand.",
    "bpnm", A3, f"{sub('X', XY)} = {NY}",
    g3("r", "grpsubaddcanr", "b p n m", "X", "Y", "x", "y",
       f"{sub('X', YX)} = {NY}") + com("c", "X", "Y", "x", "y") + [
        ("o", "oveq2d", "c",
         f"|- ( {A3} -> {sub('X', XY)} = {sub('X', YX)} )"),
        ("qed", "eqtrd", "o r"),
    ],
)


def pncan3(n, a, b, fa, fb, minus=".-", hyp="b p m"):
    """Applies the cancellation law ablpncan3."""
    return [
        (n + "i", "ablpncan3", hyp, f"|- ( ( G e. Abel /\\ ( {a} e. B /\\ "
         f"{b} e. B ) ) -> ( {a} .+ ( {b} {minus} {a} ) ) = {b} )"),
        (n, "syl12anc", f"a {fa} {fb} {n}i"),
    ]


YGX = f"( Y {MINUS} X )"
abladdaddinvcan = dict(
    label="abladdaddinvcan", lean="mul__mul__inv__cancel'__right",
    module=GBASIC,
    text="Adding to an element of an abelian group the sum of another "
    "element and its own inverse gives the other element.",
    hyps=[("b", HB), ("p", HP), ("n", HN)],
    concl=f"|- ( {A3} -> {add('X', add('Y', NX))} = Y )",
    steps=S3 + [("em", "eqid", "", f"|- {MINUS} = {MINUS}")]
    + subval("sv", "Y", "X", "y", "x", MINUS, "b p n em") + [
        ("o", "oveq2d", "sv", f"|- ( {A3} -> ( X .+ {YGX} ) = "
         f"{add('X', add('Y', NX))} )"),
    ] + pncan3("pc", "X", "Y", "x", "y", MINUS, "b p em")
    + [("qed", "eqtr3d", "o pc")],
)

abladdsubcan = thm(
    "abladdsubcan", "mul__mul__div__cancel",
    "Cancellation of an added element against the same element "
    "subtracted in the next summand, in an abelian group.",
    "bpm", AQ, f"{add(XZ, YMZ)} = {XY}",
    scl("sc", "Y", "Z", "y", "z") + [
        ("asi", "grpass", "b p", "|- ( ( G e. Grp /\\ ( X e. B /\\ Z e. B "
         f"/\\ {YMZ} e. B ) ) -> {add(XZ, YMZ)} = "
         f"{add('X', add('Z', YMZ))} )"),
        ("as", "syl13anc", "g x z sc asi"),
    ] + pncan3("pc", "Z", "Y", "z", "y") + [
        ("o", "oveq2d", "pc",
         f"|- ( {AQ} -> {add('X', add('Z', YMZ))} = {XY} )"),
        ("qed", "eqtrd", "as o"),
    ],
)

ablsubaddcan = thm(
    "ablsubaddcan", "div__mul__mul__cancel",
    "Cancellation of a subtracted element against the same element "
    "added in the next summand, in an abelian group.",
    "bpm", AQ, f"{add(XMZ, YZ)} = {XY}",
    com("c", "Y", "Z", "y", "z") + [
        ("o1", "oveq2d", "c",
         f"|- ( {AQ} -> {add(XMZ, YZ)} = {add(XMZ, ZY)} )"),
    ] + scl("sc", "X", "Z", "x", "z") + [
        ("asi", "grpass", "b p", f"|- ( ( G e. Grp /\\ ( {XMZ} e. B /\\ "
         f"Z e. B /\\ Y e. B ) ) -> {add(add(XMZ, 'Z'), 'Y')} = "
         f"{add(XMZ, ZY)} )"),
        ("as", "syl13anc", "g sc z y asi"),
    ] + g3("np", "grpnpcan", "b p m", "X", "Z", "x", "z",
           f"{add(XMZ, 'Z')} = X") + [
        ("o2", "oveq1d", "np",
         f"|- ( {AQ} -> {add(add(XMZ, 'Z'), 'Y')} = {XY} )"),
        ("e1", "eqtr3d", "as o2"),
        ("qed", "eqtrd", "o1 e1"),
    ],
)

ablnpncan3 = thm(
    "ablnpncan3", "div__mul__div__cancel'",
    "Cancellation law for the sum of two differences in an abelian "
    "group.  Version of ~ grpnpncan with the summands swapped.",
    "bpm", AQ, f"{add(XMY, ZMX)} = {ZMY}",
    scl("c1", "X", "Y", "x", "y") + scl("c2", "Z", "X", "z", "x")
    + com("c", XMY, ZMX, "c1", "c2")
    + g13("np", "grpnpncan", "b p m", "Z", "X", "Y", "z", "x", "y",
          f"{add(ZMX, XMY)} = {ZMY}")
    + [("qed", "eqtrd", "c np")],
)


def gcl(n, a, b, fa, fb):
    """Returns the closure steps of a sum."""
    return g3(n, "grpcl", "b p", a, b, fa, fb, f"{add(a, b)} e. B")


abladdsubsubcan = thm(
    "abladdsubsubcan", "mul__div__div__cancel",
    "Subtracting from a sum in an abelian group a difference that "
    "starts with its first summand.",
    "bpm", AQ, f"{sub(XY, XMZ)} = {YZ}",
    gcl("xy", "X", "Y", "x", "y")
    + g13("ss", "grpsubsub", "b p m", XY, "X", "Z", "xy", "x", "z",
          f"{sub(XY, XMZ)} = {add(XY, ZMX)}")
    + com("c", "X", "Y", "x", "y") + [
        ("o1", "oveq1d", "c",
         f"|- ( {AQ} -> {add(XY, ZMX)} = {add(YX, ZMX)} )"),
    ] + scl("sc", "Z", "X", "z", "x") + [
        ("asi", "grpass", "b p", "|- ( ( G e. Grp /\\ ( Y e. B /\\ X e. B "
         f"/\\ {ZMX} e. B ) ) -> {add(YX, ZMX)} = "
         f"{add('Y', add('X', ZMX))} )"),
        ("as", "syl13anc", "g y x sc asi"),
    ] + pncan3("pc", "X", "Z", "x", "z") + [
        ("o2", "oveq2d", "pc",
         f"|- ( {AQ} -> {add('Y', add('X', ZMX))} = {YZ} )"),
        ("e1", "3eqtrd", "ss o1 as"),
        ("qed", "eqtrd", "e1 o2"),
    ],
)

ablsubeqsub = thm(
    "ablsubeqsub", "div__eq__div__iff__mul__eq__mul",
    "Two differences in an abelian group are equal iff the cross sums "
    "are equal.",
    "bpm", A4, f"( {XMY} = {ZMW} <-> {XW} = {ZY} )",
    [
        ("s4i", "abladdsub4", "b p m", "|- ( ( G e. Abel /\\ ( X e. B /\\ "
         f"W e. B ) /\\ ( Y e. B /\\ Z e. B ) ) -> ( {XW} = {YZ} <-> "
         f"{XMY} = {ZMW} ) )"),
        ("s4", "syl122anc", "a x w y z s4i"),
    ] + com("c", "Y", "Z", "y", "z") + [
        ("e", "eqeq2d", "c",
         f"|- ( {A4} -> ( {XW} = {YZ} <-> {XW} = {ZY} ) )"),
        ("qed", "bitr3d", "s4 e"),
    ],
)

ALL = [
    ablinvsub, ablsubinvadd, ablinvaddeqsub, ablinvaddsub, ablinvsubinv,
    abladdsub12, ablsubaddcom, ablsubsubadd4, ablsubsub4com, ablnpncan2,
    ablsubsubcan, ableqsubadd, ablsubaddcanl, abladdaddinvcan,
    abladdsubcan, ablsubaddcan, ablnpncan3, abladdsubsubcan, ablsubeqsub,
]
