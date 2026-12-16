"""Commuting elements of monoids and groups (Mathlib Commute lemmas).

Mathlib's ` Commute a b ` is written here as the hypothesis
` ( X .+ Y ) = ( Y .+ X ) ` , as in ~ mndmulgcomr .
"""
AUTHOR = "opus"
CDEFS = "Mathlib.Algebra.Group.Commute.Defs"
CBASIC = "Mathlib.Algebra.Group.Commute.Basic"
NAMES = {
    "b": "|- B = ( Base ` G )",
    "p": "|- .+ = ( +g ` G )",
    "t": "|- .x. = ( .g ` G )",
    "i": "|- I = ( invg ` G )",
    "m": "|- .- = ( -g ` G )",
}
CZ = "( Cntz ` G )"
Z0 = "( 0g ` G )"


def thm(label, lean, module, text, hyps, ante, concl, steps):
    """Packs one closed theorem ` ( ante -> concl ) ` ."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def add(a, b):
    """Returns the sum of two expressions."""
    return f"( {a} .+ {b} )"


def mul(n, a):
    """Returns a group multiple of an expression."""
    return f"( {n} .x. {a} )"


def inv(a):
    """Returns the inverse of an expression."""
    return f"( I ` {a} )"


def com(a, b):
    """Returns the statement that two expressions commute."""
    return f"{add(a, b)} = {add(b, a)}"


XY = com("X", "Y")

# Commute.mul_right and Commute.mul_left.
MA = (f"( G e. Mnd /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) /\\ "
      f"( {com('X', 'Y')} /\\ {com('X', 'Z')} ) )")

mndcomaddr = thm(
    "mndcomaddr", "Commute.mul__right", CDEFS,
    "If an element of a monoid commutes with two elements, it commutes with "
    "their sum.  Compare ~ cntzsubm .",
    "bp", MA, com("X", "( Y .+ Z )"),
    [
        ("g", "simp1", "", f"|- ( {MA} -> G e. Mnd )"),
        ("x", "simp21", "", f"|- ( {MA} -> X e. B )"),
        ("y", "simp22", "", f"|- ( {MA} -> Y e. B )"),
        ("z", "simp23", "", f"|- ( {MA} -> Z e. B )"),
        ("h1", "simp3l", "", f"|- ( {MA} -> {com('X', 'Y')} )"),
        ("h2", "simp3r", "", f"|- ( {MA} -> {com('X', 'Z')} )"),
        ("a", "mnd12g", "b p g x y z h1"),
        ("o", "oveq2d", "h2", f"|- ( {MA} -> ( Y .+ ( X .+ Z ) ) = "
         "( Y .+ ( Z .+ X ) ) )"),
        ("s0", "mndass", "b p", "|- ( ( G e. Mnd /\\ ( Y e. B /\\ Z e. B /\\ "
         "X e. B ) ) -> ( ( Y .+ Z ) .+ X ) = ( Y .+ ( Z .+ X ) ) )"),
        ("s", "syl13anc", "g y z x s0"),
        ("e", "eqtrd", "a o"),
        ("qed", "eqtr4d", "e s"),
    ],
)

ML = (f"( G e. Mnd /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) /\\ "
      f"( {com('X', 'Z')} /\\ {com('Y', 'Z')} ) )")

mndcomaddl = thm(
    "mndcomaddl", "Commute.mul__left", CDEFS,
    "If two elements of a monoid commute with a third, so does their sum.  "
    "Compare ~ mndcomaddr .",
    "bp", ML, com("( X .+ Y )", "Z"),
    [
        ("g", "simp1", "", f"|- ( {ML} -> G e. Mnd )"),
        ("x", "simp21", "", f"|- ( {ML} -> X e. B )"),
        ("y", "simp22", "", f"|- ( {ML} -> Y e. B )"),
        ("z", "simp23", "", f"|- ( {ML} -> Z e. B )"),
        ("h1", "simp3l", "", f"|- ( {ML} -> {com('X', 'Z')} )"),
        ("h2", "simp3r", "", f"|- ( {ML} -> {com('Y', 'Z')} )"),
        ("c1", "eqcomd", "h1"),
        ("c2", "eqcomd", "h2"),
        ("b3", "3jca", "z x y", f"|- ( {ML} -> ( Z e. B /\\ X e. B /\\ "
         "Y e. B ) )"),
        ("hh", "jca", "c1 c2", f"|- ( {ML} -> ( {com('Z', 'X')} /\\ "
         f"{com('Z', 'Y')} ) )"),
        ("ap", "3jca", "g b3 hh", f"|- ( {ML} -> ( G e. Mnd /\\ ( Z e. B /\\ "
         f"X e. B /\\ Y e. B ) /\\ ( {com('Z', 'X')} /\\ {com('Z', 'Y')} ) ) )"),
        ("r0", "mndcomaddr", "b p", f"|- ( ( G e. Mnd /\\ ( Z e. B /\\ "
         f"X e. B /\\ Y e. B ) /\\ ( {com('Z', 'X')} /\\ {com('Z', 'Y')} ) ) "
         f"-> {com('Z', '( X .+ Y )')} )"),
        ("r", "syl", "ap r0"),
        ("qed", "eqcomd", "r"),
    ],
)

# Commute.inv_right_iff and relatives, through the centralizer of { X }.
C3 = "( G e. Grp /\\ X e. B /\\ Y e. B )"
S = f"( {CZ} ` {{ X }} )"
IY, IX = inv("Y"), inv("X")
YXc = f"{add('Y', 'X')} = {add('X', 'Y')}"
IYXc = f"{add(IY, 'X')} = {add('X', IY)}"
C3S = f"( {C3} /\\ {IY} e. {S} )"

grpcominvrb = thm(
    "grpcominvrb", "Commute.inv__right__iff", CBASIC,
    "An element of a group commutes with the inverse of a second element "
    "exactly when it commutes with the second element.  One direction is "
    "~ grpcominv1 .",
    "bpi", C3, f"( {com('X', IY)} <-> {XY} )",
    [
        ("g", "simp1", "", f"|- ( {C3} -> G e. Grp )"),
        ("x", "simp2", "", f"|- ( {C3} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {C3} -> Y e. B )"),
        ("ze", "eqid", "", f"|- {CZ} = {CZ}"),
        ("sx", "snssd", "x", f"|- ( {C3} -> {{ X }} C_ B )"),
        ("sg0", "cntzsubg", "b ze", f"|- ( ( G e. Grp /\\ {{ X }} C_ B ) -> "
         f"{S} e. ( SubGrp ` G ) )"),
        ("sg", "syl2anc", "g sx sg0"),
        ("iy0", "grpinvcl", "b i", f"|- ( ( G e. Grp /\\ Y e. B ) -> "
         f"{IY} e. B )"),
        ("iy", "syl2anc", "g y iy0"),
        ("ey0", "elcntzsn", "b p ze", f"|- ( X e. B -> ( Y e. {S} <-> "
         f"( Y e. B /\\ {YXc} ) ) )"),
        ("ey", "syl", "x ey0"),
        ("yb0", "ibar", "", f"|- ( Y e. B -> ( {YXc} <-> ( Y e. B /\\ "
         f"{YXc} ) ) )"),
        ("yb", "syl", "y yb0"),
        ("ys", "bitr4d", "ey yb"),
        ("ei0", "elcntzsn", "b p ze", f"|- ( X e. B -> ( {IY} e. {S} <-> "
         f"( {IY} e. B /\\ {IYXc} ) ) )"),
        ("ei", "syl", "x ei0"),
        ("ib0", "ibar", "", f"|- ( {IY} e. B -> ( {IYXc} <-> ( {IY} e. B "
         f"/\\ {IYXc} ) ) )"),
        ("ib", "syl", "iy ib0"),
        ("is", "bitr4d", "ei ib"),
        ("v0", "subginvcl", "i", f"|- ( ( {S} e. ( SubGrp ` G ) /\\ "
         f"Y e. {S} ) -> {IY} e. {S} )"),
        ("v1", "sylan", "sg v0"),
        ("v2", "ex", "v1"),
        ("w0", "subginvcl", "i", f"|- ( ( {S} e. ( SubGrp ` G ) /\\ "
         f"{IY} e. {S} ) -> ( I ` {IY} ) e. {S} )"),
        ("w1", "sylan", "sg w0"),
        ("ii0", "grpinvinv", "b i", f"|- ( ( G e. Grp /\\ Y e. B ) -> "
         f"( I ` {IY} ) = Y )"),
        ("ii", "syl2anc", "g y ii0"),
        ("ii2", "adantr", "ii", f"|- ( {C3S} -> ( I ` {IY} ) = Y )"),
        ("w2", "eqeltrrd", "ii2 w1"),
        ("w3", "ex", "w2"),
        ("vw", "impbid", "w3 v2"),
        ("k", "3bitr3d", "vw is ys"),
        ("c1", "eqcom", "", f"|- ( {com('X', IY)} <-> {IYXc} )"),
        ("c2", "eqcom", "", f"|- ( {XY} <-> {YXc} )"),
        ("qed", "3bitr4g", "k c1 c2"),
    ],
)

grpcominvlb = thm(
    "grpcominvlb", "Commute.inv__left__iff", CBASIC,
    "The inverse of an element of a group commutes with a second element "
    "exactly when the element does.  One direction is ~ grpcominv2 .",
    "bpi", C3, f"( {com(IX, 'Y')} <-> {XY} )",
    [
        ("r0", "grpcominvrb", "b p i", "|- ( ( G e. Grp /\\ Y e. B /\\ "
         f"X e. B ) -> ( {com('Y', IX)} <-> {com('Y', 'X')} ) )"),
        ("r", "3com23", "r0"),
        ("c1", "eqcom", "", f"|- ( {com(IX, 'Y')} <-> {com('Y', IX)} )"),
        ("c2", "eqcom", "", f"|- ( {XY} <-> {com('Y', 'X')} )"),
        ("qed", "3bitr4g", "r c1 c2"),
    ],
)

grpcominvinvb = thm(
    "grpcominvinvb", "Commute.inv__inv__iff", CBASIC,
    "The inverses of two elements of a group commute exactly when the "
    "elements do.",
    "bpi", C3, f"( {com(IX, IY)} <-> {XY} )",
    [
        ("g", "simp1", "", f"|- ( {C3} -> G e. Grp )"),
        ("x", "simp2", "", f"|- ( {C3} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {C3} -> Y e. B )"),
        ("iy0", "grpinvcl", "b i", f"|- ( ( G e. Grp /\\ Y e. B ) -> "
         f"{IY} e. B )"),
        ("iy", "syl2anc", "g y iy0"),
        ("l0", "grpcominvlb", "b p i", "|- ( ( G e. Grp /\\ X e. B /\\ "
         f"{IY} e. B ) -> ( {com(IX, IY)} <-> {com('X', IY)} ) )"),
        ("l", "syl3anc", "g x iy l0"),
        ("r", "grpcominvrb", "b p i", f"|- ( {C3} -> ( {com('X', IY)} <-> "
         f"{XY} ) )"),
        ("qed", "bitrd", "l r"),
    ],
)

C2 = "( G e. Grp /\\ X e. B )"

grpaddinvcom = thm(
    "grpaddinvcom", "Commute.inv__right__self", CBASIC,
    "An element of a group commutes with its inverse.",
    "bpi", C2, com("X", IX),
    [
        ("ze", "eqid", "", f"|- {Z0} = {Z0}"),
        ("r", "grprinv", "b p ze i", f"|- ( {C2} -> {add('X', IX)} = {Z0} )"),
        ("l", "grplinv", "b p ze i", f"|- ( {C2} -> {add(IX, 'X')} = {Z0} )"),
        ("qed", "eqtr4d", "r l"),
    ],
)

# Commute.zpow_right and relatives, through the centralizer of { X }.
GZ = f"( G e. Grp /\\ ( N e. ZZ /\\ X e. B /\\ Y e. B ) /\\ {XY} )"
NX, NY = mul("N", "X"), mul("N", "Y")

grpmulgcomr = thm(
    "grpmulgcomr", "Commute.zpow__right", CBASIC,
    "If two elements of a group commute, the first commutes with every "
    "integer multiple of the second.  Compare ~ mndmulgcomr .",
    "btp", GZ, com("X", NY),
    [
        ("g", "simp1", "", f"|- ( {GZ} -> G e. Grp )"),
        ("n", "simp21", "", f"|- ( {GZ} -> N e. ZZ )"),
        ("x", "simp22", "", f"|- ( {GZ} -> X e. B )"),
        ("y", "simp23", "", f"|- ( {GZ} -> Y e. B )"),
        ("h", "simp3", "", f"|- ( {GZ} -> {XY} )"),
        ("ze", "eqid", "", f"|- {CZ} = {CZ}"),
        ("sx", "snssd", "x", f"|- ( {GZ} -> {{ X }} C_ B )"),
        ("sg0", "cntzsubg", "b ze", f"|- ( ( G e. Grp /\\ {{ X }} C_ B ) -> "
         f"{S} e. ( SubGrp ` G ) )"),
        ("sg", "syl2anc", "g sx sg0"),
        ("e0", "elcntzsn", "b p ze", f"|- ( X e. B -> ( Y e. {S} <-> "
         f"( Y e. B /\\ {YXc} ) ) )"),
        ("e", "syl", "x e0"),
        ("hc", "eqcomd", "h"),
        ("ys", "mpbir2and", "y hc e"),
        ("m0", "subgmulgcl", "t", f"|- ( ( {S} e. ( SubGrp ` G ) /\\ "
         f"N e. ZZ /\\ Y e. {S} ) -> {NY} e. {S} )"),
        ("m", "syl3anc", "sg n ys m0"),
        ("f0", "elcntzsn", "b p ze", f"|- ( X e. B -> ( {NY} e. {S} <-> "
         f"( {NY} e. B /\\ {com(NY, 'X')} ) ) )"),
        ("f", "syl", "x f0"),
        ("fm", "mpbid", "m f"),
        ("fr", "simprd", "fm"),
        ("qed", "eqcomd", "fr"),
    ],
)

GZ2 = f"( G e. Grp /\\ ( N e. ZZ /\\ Y e. B /\\ X e. B ) /\\ {com('Y', 'X')} )"

grpmulgcoml = thm(
    "grpmulgcoml", "Commute.zpow__left", CBASIC,
    "If two elements of a group commute, every integer multiple of the "
    "first commutes with the second.  Compare ~ mndmulgcoml .",
    "btp", GZ, com(NX, "Y"),
    [
        ("g", "simp1", "", f"|- ( {GZ} -> G e. Grp )"),
        ("n", "simp21", "", f"|- ( {GZ} -> N e. ZZ )"),
        ("x", "simp22", "", f"|- ( {GZ} -> X e. B )"),
        ("y", "simp23", "", f"|- ( {GZ} -> Y e. B )"),
        ("h", "simp3", "", f"|- ( {GZ} -> {XY} )"),
        ("hc", "eqcomd", "h"),
        ("ci", "grpmulgcomr", "b t p", f"|- ( {GZ2} -> {com('Y', NX)} )"),
        ("c", "syl131anc", "g n y x hc ci"),
        ("qed", "eqcomd", "c"),
    ],
)

GE = (f"( ( G e. Grp /\\ ( M e. ZZ /\\ N e. ZZ ) /\\ ( X e. B /\\ "
      f"Y e. B ) ) /\\ {XY} )")
MX = mul("M", "X")

grpmulgcom2 = thm(
    "grpmulgcom2", "Commute.zpow__zpow", CBASIC,
    "If two elements of a group commute, so do any integer multiples of "
    "them.  Compare ~ mndmulgcom2 and ~ mulgcom .",
    "btp", GE, com(MX, NY),
    [
        ("g", "simpl1", "", f"|- ( {GE} -> G e. Grp )"),
        ("m", "simpl2l", "", f"|- ( {GE} -> M e. ZZ )"),
        ("n", "simpl2r", "", f"|- ( {GE} -> N e. ZZ )"),
        ("x", "simpl3l", "", f"|- ( {GE} -> X e. B )"),
        ("y", "simpl3r", "", f"|- ( {GE} -> Y e. B )"),
        ("h", "simpr", "", f"|- ( {GE} -> {XY} )"),
        ("li", "grpmulgcoml", "b t p", f"|- ( ( G e. Grp /\\ ( M e. ZZ /\\ "
         f"X e. B /\\ Y e. B ) /\\ {XY} ) -> {com(MX, 'Y')} )"),
        ("l", "syl131anc", "g m x y h li"),
        ("ci", "mulgcl", "b t", f"|- ( ( G e. Grp /\\ M e. ZZ /\\ X e. B ) "
         f"-> {MX} e. B )"),
        ("c", "syl3anc", "g m x ci"),
        ("ri", "grpmulgcomr", "b t p", f"|- ( ( G e. Grp /\\ ( N e. ZZ /\\ "
         f"{MX} e. B /\\ Y e. B ) /\\ {com(MX, 'Y')} ) -> {com(MX, NY)} )"),
        ("qed", "syl131anc", "g n c y l ri"),
    ],
)

# Cancellation laws for commuting elements.
PD = f"( G e. Grp /\\ ( X e. B /\\ Y e. B ) /\\ {XY} )"
PDS = [
    ("g", "simp1", "", f"|- ( {PD} -> G e. Grp )"),
    ("x", "simp2l", "", f"|- ( {PD} -> X e. B )"),
    ("y", "simp2r", "", f"|- ( {PD} -> Y e. B )"),
    ("h", "simp3", "", f"|- ( {PD} -> {XY} )"),
    ("ix0", "grpinvcl", "b i", f"|- ( ( G e. Grp /\\ X e. B ) -> "
     f"{IX} e. B )"),
    ("ix", "syl2anc", "g x ix0"),
    ("ze", "eqid", "", f"|- {Z0} = {Z0}"),
]

grpcomcan1 = thm(
    "grpcomcan1", "Commute.mul__inv__cancel", CDEFS,
    "Cancellation law for commuting elements of a group.  Compare "
    "~ grppncan .",
    "bpi", PD, f"{add(add('X', 'Y'), IX)} = Y",
    PDS + [
        ("o1", "oveq1d", "h", f"|- ( {PD} -> {add(add('X', 'Y'), IX)} = "
         f"{add(add('Y', 'X'), IX)} )"),
        ("a0", "grpass", "b p", f"|- ( ( G e. Grp /\\ ( Y e. B /\\ X e. B /\\ "
         f"{IX} e. B ) ) -> {add(add('Y', 'X'), IX)} = "
         f"{add('Y', add('X', IX))} )"),
        ("a", "syl13anc", "g y x ix a0"),
        ("r0", "grprinv", "b p ze i", f"|- ( ( G e. Grp /\\ X e. B ) -> "
         f"{add('X', IX)} = {Z0} )"),
        ("r", "syl2anc", "g x r0"),
        ("o2", "oveq2d", "r", f"|- ( {PD} -> {add('Y', add('X', IX))} = "
         f"{add('Y', Z0)} )"),
        ("d0", "grprid", "b p ze", f"|- ( ( G e. Grp /\\ Y e. B ) -> "
         f"{add('Y', Z0)} = Y )"),
        ("d", "syl2anc", "g y d0"),
        ("k", "3eqtrd", "o1 a o2"),
        ("qed", "eqtrd", "k d"),
    ],
)

grpcomcan2 = thm(
    "grpcomcan2", "Commute.mul__inv__cancel__assoc", CDEFS,
    "Cancellation law for commuting elements of a group.  Compare "
    "~ grpcomcan1 .",
    "bpi", PD, f"{add('X', add('Y', IX))} = Y",
    PDS + [
        ("a0", "grpass", "b p", f"|- ( ( G e. Grp /\\ ( X e. B /\\ Y e. B /\\ "
         f"{IX} e. B ) ) -> {add(add('X', 'Y'), IX)} = "
         f"{add('X', add('Y', IX))} )"),
        ("a", "syl13anc", "g x y ix a0"),
        ("c", "grpcomcan1", "b p i", f"|- ( {PD} -> "
         f"{add(add('X', 'Y'), IX)} = Y )"),
        ("qed", "eqtr3d", "a c"),
    ],
)

grpcomcan3 = thm(
    "grpcomcan3", "Commute.inv__mul__cancel", CBASIC,
    "Cancellation law for commuting elements of a group.  Compare "
    "~ grpcomcan1 .",
    "bpi", PD, f"{add(add(IX, 'Y'), 'X')} = Y",
    PDS + [
        ("a0", "grpass", "b p", f"|- ( ( G e. Grp /\\ ( {IX} e. B /\\ "
         f"Y e. B /\\ X e. B ) ) -> {add(add(IX, 'Y'), 'X')} = "
         f"{add(IX, add('Y', 'X'))} )"),
        ("a", "syl13anc", "g ix y x a0"),
        ("hc", "eqcomd", "h"),
        ("o", "oveq2d", "hc", f"|- ( {PD} -> {add(IX, add('Y', 'X'))} = "
         f"{add(IX, add('X', 'Y'))} )"),
        ("b0", "grpass", "b p", f"|- ( ( G e. Grp /\\ ( {IX} e. B /\\ "
         f"X e. B /\\ Y e. B ) ) -> {add(add(IX, 'X'), 'Y')} = "
         f"{add(IX, add('X', 'Y'))} )"),
        ("bb", "syl13anc", "g ix x y b0"),
        ("l0", "grplinv", "b p ze i", f"|- ( ( G e. Grp /\\ X e. B ) -> "
         f"{add(IX, 'X')} = {Z0} )"),
        ("l", "syl2anc", "g x l0"),
        ("o2", "oveq1d", "l", f"|- ( {PD} -> {add(add(IX, 'X'), 'Y')} = "
         f"{add(Z0, 'Y')} )"),
        ("d0", "grplid", "b p ze", f"|- ( ( G e. Grp /\\ Y e. B ) -> "
         f"{add(Z0, 'Y')} = Y )"),
        ("d", "syl2anc", "g y d0"),
        ("k1", "eqtrd", "a o"),
        ("k2", "eqtr4d", "k1 bb"),
        ("k3", "eqtrd", "k2 o2"),
        ("qed", "eqtrd", "k3 d"),
    ],
)

grpcomcan4 = thm(
    "grpcomcan4", "Commute.inv__mul__cancel__assoc", CBASIC,
    "Cancellation law for commuting elements of a group.  Compare "
    "~ grpcomcan3 .",
    "bpi", PD, f"{add(IX, add('Y', 'X'))} = Y",
    PDS + [
        ("a0", "grpass", "b p", f"|- ( ( G e. Grp /\\ ( {IX} e. B /\\ "
         f"Y e. B /\\ X e. B ) ) -> {add(add(IX, 'Y'), 'X')} = "
         f"{add(IX, add('Y', 'X'))} )"),
        ("a", "syl13anc", "g ix y x a0"),
        ("c", "grpcomcan3", "b p i", f"|- ( {PD} -> "
         f"{add(add(IX, 'Y'), 'X')} = Y )"),
        ("qed", "eqtr3d", "a c"),
    ],
)

grpcominvadd = thm(
    "grpcominvadd", "Commute.mul__inv", CDEFS,
    "The inverse of a sum of two commuting elements of a group is the sum "
    "of the inverses in the same order.  Compare ~ grpinvadd .",
    "bpi", PD, f"{inv(add('X', 'Y'))} = {add(IX, IY)}",
    PDS + [
        ("f", "fveq2d", "h", f"|- ( {PD} -> {inv(add('X', 'Y'))} = "
         f"{inv(add('Y', 'X'))} )"),
        ("a0", "grpinvadd", "b p i", f"|- ( ( G e. Grp /\\ Y e. B /\\ "
         f"X e. B ) -> {inv(add('Y', 'X'))} = {add(IX, IY)} )"),
        ("a", "syl3anc", "g y x a0"),
        ("qed", "eqtrd", "f a"),
    ],
)

# Commute.mul_zpow by cases on the sign of the integer.
NXY = mul("N", add("X", "Y"))
M_ = "-u N"
MMX, MMY = mul(M_, "X"), mul(M_, "Y")
K1 = f"( {GZ} /\\ N e. NN0 )"
K2 = f"( {GZ} /\\ {M_} e. NN0 )"
MD = f"( G e. Mnd /\\ ( N e. NN0 /\\ X e. B /\\ Y e. B ) /\\ {XY} )"
MD2 = f"( G e. Mnd /\\ ( {M_} e. NN0 /\\ X e. B /\\ Y e. B ) /\\ {XY} )"
NN = "-u -u N"


def ad(name, src, ctx, stmt):
    """Weakens a step to a larger context with ` adantr ` ."""
    return (name, "adantr", src, f"|- ( {ctx} -> {stmt} )")


grpmulgdi = thm(
    "grpmulgdi", "Commute.mul__zpow", CDEFS,
    "An integer multiple of a sum of two commuting elements of a group is "
    "the sum of the multiples.  Compare ~ mndmulgdi and ~ mulgdi .",
    "btpi", GZ, f"{NXY} = {add(NX, NY)}",
    [
        ("g", "simp1", "", f"|- ( {GZ} -> G e. Grp )"),
        ("n", "simp21", "", f"|- ( {GZ} -> N e. ZZ )"),
        ("x", "simp22", "", f"|- ( {GZ} -> X e. B )"),
        ("y", "simp23", "", f"|- ( {GZ} -> Y e. B )"),
        ("h", "simp3", "", f"|- ( {GZ} -> {XY} )"),
        ("gm0", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
        ("gm", "syl", "g gm0"),
        ("ez", "elznn0", "", "|- ( N e. ZZ <-> ( N e. RR /\\ ( N e. NN0 \\/ "
         f"{M_} e. NN0 ) ) )"),
        ("nz", "sylib", "n ez"),
        ("dj", "simprd", "nz"),
        ad("a1", "gm", K1, "G e. Mnd"),
        ("a2", "simpr", "", f"|- ( {K1} -> N e. NN0 )"),
        ad("a3", "x", K1, "X e. B"),
        ad("a4", "y", K1, "Y e. B"),
        ad("a5", "h", K1, XY),
        ("a0", "mndmulgdi", "b t p", f"|- ( {MD} -> {NXY} = "
         f"{add(NX, NY)} )"),
        ("c1", "syl131anc", "a1 a2 a3 a4 a5 a0"),
        ad("b1", "gm", K2, "G e. Mnd"),
        ad("bg", "g", K2, "G e. Grp"),
        ("b2", "simpr", "", f"|- ( {K2} -> {M_} e. NN0 )"),
        ad("b3", "x", K2, "X e. B"),
        ad("b4", "y", K2, "Y e. B"),
        ad("b5", "h", K2, XY),
        ad("bn", "n", K2, "N e. ZZ"),
        ("d0", "mndmulgdi", "b t p", f"|- ( {MD2} -> {mul(M_, add('X', 'Y'))} "
         f"= {add(MMX, MMY)} )"),
        ("d", "syl131anc", "b1 b2 b3 b4 b5 d0"),
        ("mz", "nn0zd", "b2"),
        ("xy0", "grpcl", "b p", "|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> "
         f"{add('X', 'Y')} e. B )"),
        ("xy", "syl3anc", "bg b3 b4 xy0"),
        ("f0", "mulgneg", "b t i", f"|- ( ( G e. Grp /\\ {M_} e. ZZ /\\ "
         f"{add('X', 'Y')} e. B ) -> {mul(NN, add('X', 'Y'))} = "
         f"{inv(mul(M_, add('X', 'Y')))} )"),
        ("f", "syl3anc", "bg mz xy f0"),
        ("nc", "zcnd", "bn"),
        ("nn", "negnegd", "nc"),
        ("f1", "oveq1d", "nn", f"|- ( {K2} -> {mul(NN, add('X', 'Y'))} = "
         f"{NXY} )"),
        ("f2", "fveq2d", "d", f"|- ( {K2} -> {inv(mul(M_, add('X', 'Y')))} = "
         f"{inv(add(MMX, MMY))} )"),
        ("cx0", "mulgcl", "b t", f"|- ( ( G e. Grp /\\ {M_} e. ZZ /\\ X e. B "
         f") -> {MMX} e. B )"),
        ("cx", "syl3anc", "bg mz b3 cx0"),
        ("cy0", "mulgcl", "b t", f"|- ( ( G e. Grp /\\ {M_} e. ZZ /\\ Y e. B "
         f") -> {MMY} e. B )"),
        ("cy", "syl3anc", "bg mz b4 cy0"),
        ("ga0", "grpinvadd", "b p i", f"|- ( ( G e. Grp /\\ {MMX} e. B /\\ "
         f"{MMY} e. B ) -> {inv(add(MMX, MMY))} = "
         f"{add(inv(MMY), inv(MMX))} )"),
        ("ga", "syl3anc", "bg cx cy ga0"),
        ("hx0", "mulgneg", "b t i", f"|- ( ( G e. Grp /\\ {M_} e. ZZ /\\ "
         f"X e. B ) -> {mul(NN, 'X')} = {inv(MMX)} )"),
        ("hx", "syl3anc", "bg mz b3 hx0"),
        ("hy0", "mulgneg", "b t i", f"|- ( ( G e. Grp /\\ {M_} e. ZZ /\\ "
         f"Y e. B ) -> {mul(NN, 'Y')} = {inv(MMY)} )"),
        ("hy", "syl3anc", "bg mz b4 hy0"),
        ("nx", "oveq1d", "nn", f"|- ( {K2} -> {mul(NN, 'X')} = {NX} )"),
        ("ny", "oveq1d", "nn", f"|- ( {K2} -> {mul(NN, 'Y')} = {NY} )"),
        ("ix", "eqtr3d", "hx nx"),
        ("iy", "eqtr3d", "hy ny"),
        ("o", "oveq12d", "iy ix", f"|- ( {K2} -> {add(inv(MMY), inv(MMX))} = "
         f"{add(NY, NX)} )"),
        ("j1", "jca", "bn bn", f"|- ( {K2} -> ( N e. ZZ /\\ N e. ZZ ) )"),
        ("j2", "jca", "b3 b4", f"|- ( {K2} -> ( X e. B /\\ Y e. B ) )"),
        ("j3", "3jca", "bg j1 j2", f"|- ( {K2} -> ( G e. Grp /\\ ( N e. ZZ "
         "/\\ N e. ZZ ) /\\ ( X e. B /\\ Y e. B ) ) )"),
        ("j4", "jca", "j3 b5", f"|- ( {K2} -> ( ( G e. Grp /\\ ( N e. ZZ "
         f"/\\ N e. ZZ ) /\\ ( X e. B /\\ Y e. B ) ) /\\ {XY} ) )"),
        ("cm0", "grpmulgcom2", "b t p", f"|- ( ( ( G e. Grp /\\ ( N e. ZZ "
         f"/\\ N e. ZZ ) /\\ ( X e. B /\\ Y e. B ) ) /\\ {XY} ) -> "
         f"{com(NX, NY)} )"),
        ("cm", "syl", "j4 cm0"),
        ("k1", "eqtr3d", "f1 f"),
        ("k2", "3eqtrd", "k1 f2 ga"),
        ("k3", "eqtrd", "k2 o"),
        ("c2", "eqtr4d", "k3 cm"),
        ("qed", "mpjaodan", "c1 c2 dj"),
    ],
)

grpmulgsubdi = thm(
    "grpmulgsubdi", "Commute.div__zpow", CDEFS,
    "An integer multiple of a difference of two commuting elements of a "
    "group is the difference of the multiples.  Compare ~ mulgsubdi .",
    "btpim", GZ, f"{mul('N', '( X .- Y )')} = ( {NX} .- {NY} )",
    [
        ("g", "simp1", "", f"|- ( {GZ} -> G e. Grp )"),
        ("n", "simp21", "", f"|- ( {GZ} -> N e. ZZ )"),
        ("x", "simp22", "", f"|- ( {GZ} -> X e. B )"),
        ("y", "simp23", "", f"|- ( {GZ} -> Y e. B )"),
        ("h", "simp3", "", f"|- ( {GZ} -> {XY} )"),
        ("s0", "grpsubval", "b p i m", "|- ( ( X e. B /\\ Y e. B ) -> "
         f"( X .- Y ) = {add('X', IY)} )"),
        ("s", "syl2anc", "x y s0"),
        ("so", "oveq2d", "s", f"|- ( {GZ} -> {mul('N', '( X .- Y )')} = "
         f"{mul('N', add('X', IY))} )"),
        ("iy0", "grpinvcl", "b i", f"|- ( ( G e. Grp /\\ Y e. B ) -> "
         f"{IY} e. B )"),
        ("iy", "syl2anc", "g y iy0"),
        ("cb0", "grpcominvrb", "b p i", f"|- ( {C3} -> ( {com('X', IY)} <-> "
         f"{XY} ) )"),
        ("cb", "syl3anc", "g x y cb0"),
        ("cm", "mpbird", "h cb"),
        ("d0", "grpmulgdi", "b t p i", f"|- ( ( G e. Grp /\\ ( N e. ZZ /\\ "
         f"X e. B /\\ {IY} e. B ) /\\ {com('X', IY)} ) -> "
         f"{mul('N', add('X', IY))} = {add(NX, mul('N', IY))} )"),
        ("d", "syl131anc", "g n x iy cm d0"),
        ("v0", "mulginvcom", "b t i", f"|- ( ( G e. Grp /\\ N e. ZZ /\\ "
         f"Y e. B ) -> {mul('N', IY)} = {inv(NY)} )"),
        ("v", "syl3anc", "g n y v0"),
        ("ov", "oveq2d", "v", f"|- ( {GZ} -> {add(NX, mul('N', IY))} = "
         f"{add(NX, inv(NY))} )"),
        ("cx0", "mulgcl", "b t", f"|- ( ( G e. Grp /\\ N e. ZZ /\\ X e. B ) "
         f"-> {NX} e. B )"),
        ("cx", "syl3anc", "g n x cx0"),
        ("cy0", "mulgcl", "b t", f"|- ( ( G e. Grp /\\ N e. ZZ /\\ Y e. B ) "
         f"-> {NY} e. B )"),
        ("cy", "syl3anc", "g n y cy0"),
        ("w0", "grpsubval", "b p i m", f"|- ( ( {NX} e. B /\\ {NY} e. B ) -> "
         f"( {NX} .- {NY} ) = {add(NX, inv(NY))} )"),
        ("w", "syl2anc", "cx cy w0"),
        ("k", "3eqtrd", "so d ov"),
        ("qed", "eqtr4d", "k w"),
    ],
)

GI = "( G e. Grp /\\ ( M e. ZZ /\\ N e. ZZ ) /\\ X e. B )"
MIX = mul("M", IX)

grpmulginvaddcom = thm(
    "grpmulginvaddcom", "pow__inv__comm", CBASIC,
    "Multiples of an element of a group and of its inverse commute.  "
    "Mathlib states this for natural numbers.  Compare ~ mulgcom .",
    "btpi", GI, com(MIX, NX),
    [
        ("g", "simp1", "", f"|- ( {GI} -> G e. Grp )"),
        ("mn", "simp2", "", f"|- ( {GI} -> ( M e. ZZ /\\ N e. ZZ ) )"),
        ("x", "simp3", "", f"|- ( {GI} -> X e. B )"),
        ("ix0", "grpinvcl", "b i", f"|- ( ( G e. Grp /\\ X e. B ) -> "
         f"{IX} e. B )"),
        ("ix", "syl2anc", "g x ix0"),
        ("c0", "grpaddinvcom", "b p i", f"|- ( {C2} -> {com('X', IX)} )"),
        ("c1", "syl2anc", "g x c0"),
        ("c", "eqcomd", "c1"),
        ("j1", "jca", "ix x", f"|- ( {GI} -> ( {IX} e. B /\\ X e. B ) )"),
        ("j2", "3jca", "g mn j1", f"|- ( {GI} -> ( G e. Grp /\\ ( M e. ZZ "
         f"/\\ N e. ZZ ) /\\ ( {IX} e. B /\\ X e. B ) ) )"),
        ("r0", "grpmulgcom2", "b t p", f"|- ( ( ( G e. Grp /\\ ( M e. ZZ /\\ "
         f"N e. ZZ ) /\\ ( {IX} e. B /\\ X e. B ) ) /\\ {com(IX, 'X')} ) -> "
         f"{com(MIX, NX)} )"),
        ("qed", "syl2anc", "j2 c r0"),
    ],
)

ALL = [
    mndcomaddr, mndcomaddl, grpcominvrb, grpcominvlb, grpcominvinvb,
    grpaddinvcom, grpmulgcomr, grpmulgcoml, grpmulgcom2, grpcomcan1,
    grpcomcan2, grpcomcan3, grpcomcan4, grpcominvadd, grpmulgdi, grpmulgsubdi,
    grpmulginvaddcom,
]
