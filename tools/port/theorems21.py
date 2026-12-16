"""Twenty-first batch: more group laws for inverses and subtraction."""
from theorems20 import (
    GBASIC, HB, HP, HN, HZ, HM, G3, GQ, G2, START3, STARTQ, inv, add, sub,
    invcl, invinv, gcl,
)

IN = "( invg ` G )"
ZERO = "( 0g ` G )"
START2 = [
    ("g", "simpl", "", f"|- ( {G2} -> G e. Grp )"),
    ("x", "simpr", "", f"|- ( {G2} -> X e. B )"),
]


def thm(label, lean, text, hyps, ante, concl, steps, **more):
    """Packs one closed group theorem."""
    names = {"b": HB, "p": HP, "n": HN, "z": HZ, "m": HM}
    return dict(
        label=label, lean=lean, module=GBASIC, text=text,
        hyps=[(c, names[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps, **more
    )


grp0eqinv = thm(
    "grp0eqinv", "one__eq__inv",
    "The identity of a group equals the inverse of an element iff the "
    "element is the identity.",
    "bzn", G2, f"( .0. = {inv('X')} <-> X = .0. )",
    [
        ("e", "grpinveq0", "b z n",
         f"|- ( {G2} -> ( {inv('X')} = .0. <-> X = .0. ) )"),
        ("ec", "eqcom", "", f"|- ( .0. = {inv('X')} <-> {inv('X')} = .0. )"),
        ("qed", "bitrid", "ec e"),
    ],
)

grpinvne0 = thm(
    "grpinvne0", "inv__ne__one",
    "The inverse of a group element differs from the identity iff the "
    "element does.  Biconditional version of ~ grpinvnz .",
    "bzn", G2, f"( {inv('X')} =/= .0. <-> X =/= .0. )",
    [
        ("e", "grpinveq0", "b z n",
         f"|- ( {G2} -> ( {inv('X')} = .0. <-> X = .0. ) )"),
        ("qed", "necon3bid", "e"),
    ],
)

XY = add("X", "Y")
grpconjeq0 = thm(
    "grpconjeq0", "conj__eq__one__iff",
    "A conjugate of a group element is the identity iff the element is "
    "the identity.",
    "bpzn", G3, f"( {add(XY, inv('X'))} = .0. <-> Y = .0. )",
    START3 + gcl("xy", "X", "Y", "x", "y") + [
        ("ai", "grpmulinveq0", "b p z n", f"|- ( ( G e. Grp /\\ {XY} e. B "
         f"/\\ X e. B ) -> ( {add(XY, inv('X'))} = .0. <-> {XY} = X ) )"),
        ("a", "syl3anc", "g xy x ai"),
        ("c", "grpidrcan", "b p z", f"|- ( {G3} -> ( {XY} = X <-> Y = .0. ) )"),
        ("qed", "bitrd", "a c"),
    ],
)

YX = add("Y", "X")
grpsubaddcanr = thm(
    "grpsubaddcanr", "div__mul__cancel__right",
    "Subtracting from a group element a sum that ends with it leaves "
    "the inverse of the other summand.",
    "bpnm", G3, f"{sub('X', YX)} = {inv('Y')}",
    START3 + gcl("yx", "Y", "X", "y", "x") + [
        ("isi", "grpinvsub", "b m n", f"|- ( ( G e. Grp /\\ {YX} e. B /\\ "
         f"X e. B ) -> {inv(sub(YX, 'X'))} = {sub('X', YX)} )"),
        ("is", "syl3anc", "g yx x isi"),
        ("pci", "grppncan", "b p m", "|- ( ( G e. Grp /\\ Y e. B /\\ "
         f"X e. B ) -> {sub(YX, 'X')} = Y )"),
        ("pc", "syl3anc", "g y x pci"),
        ("f", "fveq2d", "pc",
         f"|- ( {G3} -> {inv(sub(YX, 'X'))} = {inv('Y')} )"),
        ("qed", "eqtr3d", "is f"),
    ],
)

NYZ = add(inv("Y"), "Z")
grpaddinvaddcan = thm(
    "grpaddinvaddcan", "mul__mul__inv__mul__cancel",
    "Cancellation of a group element against its inverse in the middle "
    "of a sum of two sums.",
    "bpn", GQ, f"{add(XY, NYZ)} = {add('X', 'Z')}",
    STARTQ + invcl("ny", "Y", "y") + gcl("nz", inv("Y"), "Z", "ny", "z") + [
        ("asi", "grpass", "b p", "|- ( ( G e. Grp /\\ ( X e. B /\\ Y e. B "
         f"/\\ {NYZ} e. B ) ) -> {add(XY, NYZ)} = "
         f"{add('X', add('Y', NYZ))} )"),
        ("as", "syl13anc", "g x y nz asi"),
        ("ci", "grpasscan1", "b p n", "|- ( ( G e. Grp /\\ Y e. B /\\ "
         f"Z e. B ) -> {add('Y', NYZ)} = Z )"),
        ("c", "syl3anc", "g y z ci"),
        ("o", "oveq2d", "c", f"|- ( {GQ} -> {add('X', add('Y', NYZ))} = "
         f"{add('X', 'Z')} )"),
        ("qed", "eqtrd", "as o"),
    ],
)

XNY = add("X", inv("Y"))
YZ = add("Y", "Z")
grpaddinvaddcan2 = thm(
    "grpaddinvaddcan2", "mul__inv__mul__mul__cancel",
    "Cancellation of the inverse of a group element against the "
    "element in the middle of a sum of two sums.",
    "bpn", GQ, f"{add(XNY, YZ)} = {add('X', 'Z')}",
    STARTQ + invcl("ny", "Y", "y") + gcl("yz", "Y", "Z", "y", "z") + [
        ("asi", "grpass", "b p", f"|- ( ( G e. Grp /\\ ( X e. B /\\ "
         f"{inv('Y')} e. B /\\ {YZ} e. B ) ) -> {add(XNY, YZ)} = "
         f"{add('X', add(inv('Y'), YZ))} )"),
        ("as", "syl13anc", "g x ny yz asi"),
        ("ci", "grpinvmulcanl", "b p n", "|- ( ( G e. Grp /\\ Y e. B /\\ "
         f"Z e. B ) -> {add(inv('Y'), YZ)} = Z )"),
        ("c", "syl3anc", "g y z ci"),
        ("o", "oveq2d", "c", f"|- ( {GQ} -> "
         f"{add('X', add(inv('Y'), YZ))} = {add('X', 'Z')} )"),
        ("qed", "eqtrd", "as o"),
    ],
)

SUBVAL = [
    ("svi", "grpsubval", "b p n m", "|- ( ( X e. B /\\ Y e. B ) -> "
     f"{sub('X', 'Y')} = {XNY} )"),
    ("sv", "syl2anc", "x y svi"),
]

grpsubeqid = thm(
    "grpsubeqid", "div__eq__self",
    "Subtracting a group element leaves another element unchanged iff "
    "the subtracted element is the identity.",
    "bpznm", G3, f"( {sub('X', 'Y')} = X <-> Y = .0. )",
    START3 + invcl("ny", "Y", "y") + SUBVAL + [
        ("e", "eqeq1d", "sv",
         f"|- ( {G3} -> ( {sub('X', 'Y')} = X <-> {XNY} = X ) )"),
        ("iri", "grpidrcan", "b p z", f"|- ( ( G e. Grp /\\ X e. B /\\ "
         f"{inv('Y')} e. B ) -> ( {XNY} = X <-> {inv('Y')} = .0. ) )"),
        ("ir", "syl3anc", "g x ny iri"),
        ("i0i", "grpinveq0", "b z n", "|- ( ( G e. Grp /\\ Y e. B ) -> "
         f"( {inv('Y')} = .0. <-> Y = .0. ) )"),
        ("i0", "syl2anc", "g y i0i"),
        ("qed", "3bitrd", "e ir i0"),
    ],
)

grpsubeqinv = thm(
    "grpsubeqinv", "div__eq__inv__self",
    "A group difference equals the inverse of the subtracted element "
    "iff the first element is the identity.",
    "bpznm", G3, f"( {sub('X', 'Y')} = {inv('Y')} <-> X = .0. )",
    START3 + invcl("ny", "Y", "y") + SUBVAL + [
        ("e", "eqeq1d", "sv", f"|- ( {G3} -> ( {sub('X', 'Y')} = "
         f"{inv('Y')} <-> {XNY} = {inv('Y')} ) )"),
        ("ili", "grpidlcan", "b p z", f"|- ( ( G e. Grp /\\ {inv('Y')} "
         f"e. B /\\ X e. B ) -> ( {XNY} = {inv('Y')} <-> X = .0. ) )"),
        ("il", "syl3anc", "g ny x ili"),
        ("qed", "bitrd", "e il"),
    ],
)

ZY = add("Z", "Y")
grpsubeqadd = thm(
    "grpsubeqadd", "div__eq__iff__eq__mul",
    "A group difference equals an element iff the first element is the "
    "sum of that element and the subtracted one.  Version of "
    "~ grpsubadd with the second equation reversed.",
    "bpm", GQ, f"( {sub('X', 'Y')} = Z <-> X = {ZY} )",
    [
        ("sa", "grpsubadd", "b p m",
         f"|- ( {GQ} -> ( {sub('X', 'Y')} = Z <-> {ZY} = X ) )"),
        ("ec", "eqcom", "", f"|- ( {ZY} = X <-> X = {ZY} )"),
        ("qed", "bitrdi", "sa ec"),
    ],
)

YMZ = sub("Y", "Z")
grpeqsubadd = thm(
    "grpeqsubadd", "eq__div__iff__mul__eq'",
    "A group element equals a difference iff adding the subtracted "
    "element to it gives the first element of the difference.",
    "bpm", GQ, f"( X = {YMZ} <-> {add('X', 'Z')} = Y )",
    STARTQ + [
        ("sai", "grpsubadd", "b p m", "|- ( ( G e. Grp /\\ ( Y e. B /\\ "
         f"Z e. B /\\ X e. B ) ) -> ( {YMZ} = X <-> "
         f"{add('X', 'Z')} = Y ) )"),
        ("sa", "syl13anc", "g y z x sai"),
        ("ec", "eqcom", "", f"|- ( X = {YMZ} <-> {YMZ} = X )"),
        ("qed", "bitrid", "ec sa"),
    ],
)

grpinvsubl = thm(
    "grpinvsubl", "inv__div__left",
    "Subtracting a group element from the inverse of another gives the "
    "inverse of their sum in the opposite order.",
    "bpnm", G3, f"{sub(inv('X'), 'Y')} = {inv(YX)}",
    START3 + invcl("nx", "X", "x") + [
        ("svi", "grpsubval", "b p n m", f"|- ( ( {inv('X')} e. B /\\ "
         f"Y e. B ) -> {sub(inv('X'), 'Y')} = "
         f"{add(inv('X'), inv('Y'))} )"),
        ("sv", "syl2anc", "nx y svi"),
        ("iai", "grpinvadd", "b p n", "|- ( ( G e. Grp /\\ Y e. B /\\ "
         f"X e. B ) -> {inv(YX)} = {add(inv('X'), inv('Y'))} )"),
        ("ia", "syl3anc", "g y x iai"),
        ("qed", "eqtr4d", "sv ia"),
    ],
)

XMY = sub("X", "Y")
grp0subsub = thm(
    "grp0subsub", "one__div__div",
    "Subtracting a group difference from the identity swaps the two "
    "elements of the difference.",
    "bzm", G3, f"{sub('.0.', XMY)} = {sub('Y', 'X')}",
    START3 + [
        ("en", "eqid", "", f"|- {IN} = {IN}"),
        ("sci", "grpsubcl", "b m", f"|- ( {G3} -> {XMY} e. B )"),
        ("vi", "grpinvval2", "b m en z", f"|- ( ( G e. Grp /\\ {XMY} e. B ) "
         f"-> ( {IN} ` {XMY} ) = {sub('.0.', XMY)} )"),
        ("v", "syl2anc", "g sci vi"),
        ("is", "grpinvsub", "b m en",
         f"|- ( {G3} -> ( {IN} ` {XMY} ) = {sub('Y', 'X')} )"),
        ("qed", "eqtr3d", "v is"),
    ],
)

NX = f"( {IN} ` X )"
grp0sub0sub = thm(
    "grp0sub0sub", "one__div__one__div",
    "Subtracting a group element from the identity twice gives the "
    "element back.",
    "bzm", G2, f"{sub('.0.', sub('.0.', 'X'))} = X",
    START2 + [
        ("en", "eqid", "", f"|- {IN} = {IN}"),
        ("v1", "grpinvval2", "b m en z",
         f"|- ( {G2} -> {NX} = {sub('.0.', 'X')} )"),
        ("nc", "grpinvcl", "b en", f"|- ( {G2} -> {NX} e. B )"),
        ("v2i", "grpinvval2", "b m en z", f"|- ( ( G e. Grp /\\ {NX} e. B ) "
         f"-> ( {IN} ` {NX} ) = {sub('.0.', NX)} )"),
        ("v2", "syl2anc", "g nc v2i"),
        ("ii", "grpinvinv", "b en", f"|- ( {G2} -> ( {IN} ` {NX} ) = X )"),
        ("o", "oveq2d", "v1", f"|- ( {G2} -> {sub('.0.', NX)} = "
         f"{sub('.0.', sub('.0.', 'X'))} )"),
        ("e1", "eqtr3d", "v2 ii"),
        ("qed", "eqtr3d", "o e1"),
    ],
)

XZ = add("X", "Z")
grpsubsubadd = thm(
    "grpsubsubadd", "div__div__eq__mul__div",
    "Subtracting a group difference adds its second element before "
    "subtracting its first.  Compare ~ grpsubsub .",
    "bpm", GQ, f"{sub('X', YMZ)} = {sub(XZ, 'Y')}",
    STARTQ + [
        ("ss", "grpsubsub", "b p m", f"|- ( {GQ} -> {sub('X', YMZ)} = "
         f"{add('X', sub('Z', 'Y'))} )"),
        ("aai", "grpaddsubass", "b p m", "|- ( ( G e. Grp /\\ ( X e. B /\\ "
         f"Z e. B /\\ Y e. B ) ) -> {sub(XZ, 'Y')} = "
         f"{add('X', sub('Z', 'Y'))} )"),
        ("aa", "syl13anc", "g x z y aai"),
        ("qed", "eqtr4d", "ss aa"),
    ],
)

ZMW = sub("Z", "W")
grpsubeqsubd = dict(
    label="grpsubeqsubd", lean="eq__iff__eq__of__div__eq__div",
    module=GBASIC,
    text="If two group differences are equal, the elements of the "
    "first are equal iff the elements of the second are (deduction "
    "form).",
    hyps=[
        ("b", HB), ("m", HM),
        ("1", "|- ( ph -> G e. Grp )"),
        ("2", "|- ( ph -> X e. B )"),
        ("3", "|- ( ph -> Y e. B )"),
        ("4", "|- ( ph -> Z e. B )"),
        ("5", "|- ( ph -> W e. B )"),
        ("6", f"|- ( ph -> {XMY} = {ZMW} )"),
    ],
    concl="|- ( ph -> ( X = Y <-> Z = W ) )",
    steps=[
        ("ez", "eqid", "", f"|- {ZERO} = {ZERO}"),
        ("e1i", "grpsubeq0", "b ez m", "|- ( ( G e. Grp /\\ X e. B /\\ "
         f"Y e. B ) -> ( {XMY} = {ZERO} <-> X = Y ) )"),
        ("e1", "syl3anc", "1 2 3 e1i"),
        ("e2i", "grpsubeq0", "b ez m", "|- ( ( G e. Grp /\\ Z e. B /\\ "
         f"W e. B ) -> ( {ZMW} = {ZERO} <-> Z = W ) )"),
        ("e2", "syl3anc", "1 4 5 e2i"),
        ("q", "eqeq1d", "6",
         f"|- ( ph -> ( {XMY} = {ZERO} <-> {ZMW} = {ZERO} ) )"),
        ("b1", "bitr3d", "e1 q"),
        ("qed", "bitrd", "b1 e2"),
    ],
)

ALL = [
    grp0eqinv, grpinvne0, grpconjeq0, grpsubaddcanr, grpaddinvaddcan,
    grpaddinvaddcan2, grpsubeqid, grpsubeqinv, grpsubeqadd, grpeqsubadd,
    grpinvsubl, grp0subsub, grp0sub0sub, grpsubsubadd, grpsubeqsubd,
]
