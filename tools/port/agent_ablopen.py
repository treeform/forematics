"""Open abelian group rows: cross sums, reciprocals and inverses."""
from theorems20 import GBASIC, HB, HP, HN, HZ, HM, inv, add, sub
from theorems23 import A3, AQ, A4, S3, SQ, S4, g3, com, scl, subval

AUTHOR = "opus"
NAMES = {"b": HB, "p": HP, "n": HN, "o": HZ, "m": HM}


def thm(label, lean, text, hyps, ante, concl, steps):
    """Packs one closed abelian group theorem."""
    start = {A3: S3, AQ: SQ, A4: S4}[ante]
    return dict(
        label=label, lean=lean, module=GBASIC, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=start + steps,
    )


IN = "( invg ` G )"
EN = ("en", "eqid", "", f"|- {IN} = {IN}")


def ninv(a):
    """Returns the group inverse of an expression, written with invg."""
    return f"( {IN} ` {a} )"


def val2(n, a, fa):
    """Returns steps writing an inverse as a subtraction from zero."""
    return [
        (n + "i", "grpinvval2", "b m en o", f"|- ( ( G e. Grp /\\ {a} e. B "
         f") -> {ninv(a)} = {sub('.0.', a)} )"),
        (n, "syl2anc", f"g {fa} {n}i"),
    ]


XMY, ZMW = sub("X", "Y"), sub("Z", "W")
XMZ, YMW = sub("X", "Z"), sub("Y", "W")
XW, ZY, YZ = add("X", "W"), add("Z", "Y"), add("Y", "Z")
NX, NY, NW = inv("X"), inv("Y"), inv("W")
CROSS = ("e1", "ablsubeqsub", "b p m",
         f"|- ( {A4} -> ( {XMY} = {ZMW} <-> {XW} = {ZY} ) )")

ablsubeqsub23 = thm(
    "ablsubeqsub23", "div__eq__div__iff__div__eq__div",
    "Two differences in an abelian group are equal iff the differences "
    "with the middle elements swapped are equal.",
    "bpm", A4, f"( {XMY} = {ZMW} <-> {XMZ} = {YMW} )",
    [
        CROSS,
        ("e2i", "ablsubeqsub", "b p m", "|- ( ( G e. Abel /\\ ( X e. B /\\ "
         "Z e. B ) /\\ ( Y e. B /\\ W e. B ) ) -> "
         f"( {XMZ} = {YMW} <-> {XW} = {YZ} ) )"),
        ("e2", "syl122anc", "a x z y w e2i"),
    ] + com("c", "Z", "Y", "z", "y") + [
        ("e3", "eqeq2d", "c",
         f"|- ( {A4} -> ( {XW} = {ZY} <-> {XW} = {YZ} ) )"),
        ("t", "bitrd", "e1 e3"),
        ("qed", "bitr4d", "t e2"),
    ],
)

abladdinveq = thm(
    "abladdinveq", "mul__inv__eq__mul__inv__iff__mul__eq__mul",
    "Two sums with inverses in an abelian group are equal iff the cross "
    "sums are equal.  Version of ~ ablsubeqsub with the subtractions "
    "unfolded.",
    "bpnm", A4, f"( {add('X', NY)} = {add('Z', NW)} <-> {XW} = {ZY} )",
    subval("s1", "X", "Y", "x", "y") + subval("s2", "Z", "W", "z", "w")
    + [
        ("e", "eqeq12d", "s1 s2"),
        CROSS,
        ("qed", "bitr3d", "e e1"),
    ],
)


def invadd(n, a, b, fa, fb, nh="n", iv=inv):
    """Writes a difference as the inverse of the subtrahend plus the rest."""
    return [
        (n + "i", "ablsubinvadd", f"b p {nh} m", f"|- ( ( G e. Abel /\\ "
         f"{a} e. B /\\ {b} e. B ) -> {sub(a, b)} = {add(iv(b), a)} )"),
        (n, "syl3anc", f"a {fa} {fb} {n}i"),
    ]


ablinvaddeq = thm(
    "ablinvaddeq", "inv__mul__eq__inv__mul__iff__mul__eq__mul",
    "Two sums starting with inverses in an abelian group are equal iff "
    "the cross sums are equal.",
    "bpnm", A4, f"( {add(NY, 'X')} = {add(NW, 'Z')} <-> {XW} = {ZY} )",
    invadd("s1", "X", "Y", "x", "y") + invadd("s2", "Z", "W", "z", "w")
    + [
        ("e", "eqeq12d", "s1 s2"),
        CROSS,
        ("qed", "bitr3d", "e e1"),
    ],
)

ZX, ZY0 = sub(".0.", "X"), sub(".0.", "Y")
XY = add("X", "Y")
abl0subadd = thm(
    "abl0subadd", "one__div__mul__one__div",
    "The sum of the differences from the identity of two elements of an "
    "abelian group is the difference from the identity of their sum.",
    "bpom", A3, f"{add(ZX, ZY0)} = {sub('.0.', XY)}",
    [EN] + g3("xy", "grpcl", "b p", "X", "Y", "x", "y", f"{XY} e. B") + [
        ("iai", "ablinvadd", "b p en",
         f"|- ( {A3} -> {ninv(XY)} = {add(ninv('X'), ninv('Y'))} )"),
    ] + val2("vx", "X", "x") + val2("vy", "Y", "y")
    + val2("vs", XY, "xy") + [
        ("o", "oveq12d", "vx vy", f"|- ( {A3} -> "
         f"{add(ninv('X'), ninv('Y'))} = {add(ZX, ZY0)} )"),
        ("e1", "eqtrd", "iai o"),
        ("qed", "eqtr3d", "e1 vs"),
    ],
)

abl0subaddsub = thm(
    "abl0subaddsub", "one__div__mul__eq__div",
    "The difference from the identity of an element of an abelian group "
    "plus a second element is the difference of the second and the "
    "first.",
    "bpom", A3, f"{add(ZX, 'Y')} = {sub('Y', 'X')}",
    [EN] + invadd("s", "Y", "X", "y", "x", "en", ninv)
    + val2("vx", "X", "x") + [
        ("o", "oveq1d", "vx",
         f"|- ( {A3} -> {add(ninv('X'), 'Y')} = {add(ZX, 'Y')} )"),
        ("e", "eqtrd", "s o"),
        ("qed", "eqcomd", "e"),
    ],
)

ablsubaddsub0 = thm(
    "ablsubaddsub0", "div__mul__eq__div__mul__one__div",
    "Subtracting a sum in an abelian group is subtracting the first "
    "summand and adding the difference from the identity of the second.",
    "bpom", AQ, f"{sub('X', YZ)} = {add(XMY, sub('.0.', 'Z'))}",
    [
        ("s4", "ablsubsub4", "b p m a x y z"),
    ] + scl("c", "X", "Y", "x", "y")
    + g3("sa", "grpsubadd0sub", "b o m p", XMY, "Z", "c", "z",
         f"{sub(XMY, 'Z')} = {add(XMY, sub('.0.', 'Z'))}") + [
        ("qed", "eqtr3d", "s4 sa"),
    ],
)

YX = add("Y", "X")
ablinvsubcom = thm(
    "ablinvsubcom", "inv__div__comm",
    "The inverse of one element of an abelian group minus a second "
    "equals the inverse of the second minus the first.",
    "bpnm", A3, f"{sub(NX, 'Y')} = {sub(NY, 'X')}",
    com("c", "X", "Y", "x", "y") + [
        ("f", "fveq2d", "c", f"|- ( {A3} -> {inv(XY)} = {inv(YX)} )"),
        ("e1", "ablinvaddsub", "b p n m",
         f"|- ( {A3} -> {inv(XY)} = {sub(NX, 'Y')} )"),
        ("e2i", "ablinvaddsub", "b p n m", "|- ( ( G e. Abel /\\ Y e. B /\\ "
         f"X e. B ) -> {inv(YX)} = {sub(NY, 'X')} )"),
        ("e2", "syl3anc", "a y x e2i"),
        ("qed", "3eqtr3d", "f e1 e2"),
    ],
)

ALL = [
    ablsubeqsub23, abladdinveq, ablinvaddeq, abl0subadd, abl0subaddsub,
    ablsubaddsub0, ablinvsubcom,
]
