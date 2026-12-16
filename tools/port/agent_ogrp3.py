"""Third round of ordered monoid and group facts: left monotone forms."""
AUTHOR = "opus"
MMON = "Mathlib.Algebra.Order.Monoid.Unbundled.Basic"
MGRP = "Mathlib.Algebra.Order.Group.Unbundled.Basic"

MB = "|- B = ( Base ` M )"
ML = "|- .<_ = ( le ` M )"
MP = "|- .+ = ( +g ` M )"
MZ = "|- .0. = ( 0g ` M )"
MO = "|- ( ph -> ( oppG ` M ) e. oMnd )"
MX = "|- ( ph -> X e. B )"
MY = "|- ( ph -> Y e. B )"
MW = "|- ( ph -> Z e. B )"
OM = "( oppG ` M )"

GB = "|- B = ( Base ` G )"
GL = "|- .<_ = ( le ` G )"
GS = "|- .< = ( lt ` G )"
GP = "|- .+ = ( +g ` G )"
GM = "|- .- = ( -g ` G )"
GI = "|- I = ( invg ` G )"
GZ = "|- .0. = ( 0g ` G )"
NAMES = {"b": GB, "l": GL, "s": GS, "p": GP, "m": GM, "i": GI, "z": GZ}
PL = "( +g ` G )"
IV = "( invg ` G )"
OG = "( G e. oGrp /\\ ( oppG ` G ) e. oGrp )"
AO2 = f"( {OG} /\\ X e. B /\\ Y e. B )"
AO3 = f"( {OG} /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"


def mthm(label, lean, text, hyps, concl, steps):
    """Packs one deduction form left ordered monoid theorem."""
    base = [("b", MB), ("l", ML), ("p", MP), ("z", MZ), ("o", MO)]
    return dict(
        label=label, lean=lean, module=MMON, text=text,
        hyps=base + hyps, concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def mstart():
    """Returns steps giving the monoid, its identity and the opposite poset."""
    return [
        ("omm", "omndmnd", "", f"|- ( {OM} e. oMnd -> {OM} e. Mnd )"),
        ("om", "syl", "o omm"),
        ("oe", "eqid", "", f"|- {OM} = {OM}"),
        ("mb", "oppgmndb", "oe", f"|- ( M e. Mnd <-> {OM} e. Mnd )"),
        ("mn", "sylibr", "om mb"),
        ("zi", "mndidcl", "b z", "|- ( M e. Mnd -> .0. e. B )"),
        ("zb", "syl", "mn zi"),
        ("ob", "oppgbas", "oe b", f"|- B = ( Base ` {OM} )"),
        ("ol", "oppgle", "oe l", f"|- .<_ = ( le ` {OM} )"),
        ("omt", "omndtos", "", f"|- ( {OM} e. oMnd -> {OM} e. Toset )"),
        ("mt", "syl", "o omt"),
        ("tpi", "tospos", "", f"|- ( {OM} e. Toset -> {OM} e. Poset )"),
        ("po", "syl", "mt tpi"),
    ]


def mcl(name, a, b, fa, fb):
    """Returns closure steps of a monoid sum."""
    return [
        (name + "i", "mndcl", "b p", f"|- ( ( M e. Mnd /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} .+ {b} ) e. B )"),
        (name, "syl3anc", f"mn {fa} {fb} {name}i"),
    ]


def mtr(name, a, b, c, fa, fb, fc):
    """Returns a transitivity step in the opposite poset."""
    return [
        (name + "i", "postr", "ob ol", f"|- ( ( {OM} e. Poset /\\ ( {a} e. B "
         f"/\\ {b} e. B /\\ {c} e. B ) ) -> ( ( {a} .<_ {b} /\\ {b} .<_ {c} ) "
         f"-> {a} .<_ {c} ) )"),
        (name, "syl13anc", f"po {fa} {fb} {fc} {name}i"),
    ]


omndleaddr = mthm(
    "omndleaddr", "le__add__of__nonneg__right",
    "In a left ordered monoid, adding a nonnegative element on the right "
    "does not decrease an element.  Compare ~ omndleadd .",
    [("x", MX), ("y", MY), ("h", "|- ( ph -> .0. .<_ Y )")],
    "X .<_ ( X .+ Y )",
    mstart() + [
        ("ai", "omndaddr", "b l p", f"|- ( ( {OM} e. oMnd /\\ ( .0. e. B /\\ "
         "Y e. B /\\ X e. B ) /\\ .0. .<_ Y ) -> ( X .+ .0. ) .<_ "
         "( X .+ Y ) )"),
        ("a", "syl131anc", "o zb y x h ai"),
        ("ri", "mndrid", "b p z",
         "|- ( ( M e. Mnd /\\ X e. B ) -> ( X .+ .0. ) = X )"),
        ("r", "syl2anc", "mn x ri"),
        ("qed", "eqbrtrrd", "r a"),
    ],
)

omndaddler = mthm(
    "omndaddler", "add__le__of__nonpos__right",
    "In a left ordered monoid, adding a nonpositive element on the right "
    "does not increase an element.  Compare ~ omndaddle .",
    [("x", MX), ("y", MY), ("h", "|- ( ph -> Y .<_ .0. )")],
    "( X .+ Y ) .<_ X",
    mstart() + [
        ("ai", "omndaddr", "b l p", f"|- ( ( {OM} e. oMnd /\\ ( Y e. B /\\ "
         ".0. e. B /\\ X e. B ) /\\ Y .<_ .0. ) -> ( X .+ Y ) .<_ "
         "( X .+ .0. ) )"),
        ("a", "syl131anc", "o y zb x h ai"),
        ("ri", "mndrid", "b p z",
         "|- ( ( M e. Mnd /\\ X e. B ) -> ( X .+ .0. ) = X )"),
        ("r", "syl2anc", "mn x ri"),
        ("qed", "breqtrd", "a r"),
    ],
)

omndleadd2r = mthm(
    "omndleadd2r", "le__mul__of__le__of__one__le",
    "In a left ordered monoid, an element below ` Z ` is also below "
    "` Z ` plus a nonnegative element on the right.  Compare "
    "~ omndleadd2 .",
    [("x", MX), ("y", MY), ("w", MW), ("h", "|- ( ph -> .0. .<_ X )"),
     ("k", "|- ( ph -> Y .<_ Z )")],
    "Y .<_ ( Z .+ X )",
    mstart() + mcl("zx", "Z", "X", "w", "x") + [
        ("a", "omndleaddr", "b l p z o w x h",
         "|- ( ph -> Z .<_ ( Z .+ X ) )"),
    ] + mtr("tr", "Y", "Z", "( Z .+ X )", "y", "w", "zx") + [
        ("qed", "mp2and", "k a tr"),
    ],
)

omndaddle2r = mthm(
    "omndaddle2r", "mul__le__of__le__of__le__one",
    "In a left ordered monoid, adding a nonpositive element on the right "
    "of an element below ` Z ` stays below ` Z ` .  Compare "
    "~ omndaddle2 .",
    [("x", MX), ("y", MY), ("w", MW), ("h", "|- ( ph -> X .<_ .0. )"),
     ("k", "|- ( ph -> Y .<_ Z )")],
    "( Y .+ X ) .<_ Z",
    mstart() + mcl("yx", "Y", "X", "y", "x") + [
        ("a", "omndaddler", "b l p z o y x h",
         "|- ( ph -> ( Y .+ X ) .<_ Y )"),
    ] + mtr("tr", "( Y .+ X )", "Y", "Z", "yx", "y", "w") + [
        ("qed", "mp2and", "a k tr"),
    ],
)


def gthm(label, lean, module, text, hyps, ante, concl, steps):
    """Packs one closed ordered group theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def dthm(label, lean, module, text, hyps, extra, concl, steps):
    """Packs one deduction form ordered group theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps] + extra,
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def grp():
    """Returns steps giving G e. Grp from the step g."""
    return [
        ("ogg", "ogrpgrp", "", "|- ( G e. oGrp -> G e. Grp )"),
        ("gr", "syl", "g ogg"),
    ]


def tos():
    """Returns steps giving the poset of G from the step g."""
    return [
        ("io", "isogrp", "",
         "|- ( G e. oGrp <-> ( G e. Grp /\\ G e. oMnd ) )"),
        ("om", "simprbi", "io"),
        ("mo", "syl", "g om"),
        ("ot", "omndtos", "", "|- ( G e. oMnd -> G e. Toset )"),
        ("t", "syl", "mo ot"),
        ("tpi", "tospos", "", "|- ( G e. Toset -> G e. Poset )"),
        ("po", "syl", "t tpi"),
    ]


def starto2():
    """Returns the steps splitting the two-sided antecedent with X , Y."""
    return [
        ("g", "simp1l", "", f"|- ( {AO2} -> G e. oGrp )"),
        ("o", "simp1r", "", f"|- ( {AO2} -> ( oppG ` G ) e. oGrp )"),
        ("x", "simp2", "", f"|- ( {AO2} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {AO2} -> Y e. B )"),
    ] + grp()


def starto3():
    """Returns the steps splitting the two-sided antecedent with X , Y , Z."""
    return [
        ("g", "simpll", "", f"|- ( {AO3} -> G e. oGrp )"),
        ("o", "simplr", "", f"|- ( {AO3} -> ( oppG ` G ) e. oGrp )"),
        ("x", "simpr1", "", f"|- ( {AO3} -> X e. B )"),
        ("y", "simpr2", "", f"|- ( {AO3} -> Y e. B )"),
        ("z", "simpr3", "", f"|- ( {AO3} -> Z e. B )"),
    ] + grp()


def inv(name, a, fa, i="I", ih="i"):
    """Returns closure steps of an inverse."""
    return [
        (name + "i", "grpinvcl", f"b {ih}",
         f"|- ( ( G e. Grp /\\ {a} e. B ) -> ( {i} ` {a} ) e. B )"),
        (name, "syl2anc", f"gr {fa} {name}i"),
    ]


def pcl(name, a, b, fa, fb, plus=".+"):
    """Returns closure steps of a group sum."""
    return [
        (name + "i", "grpcl", "b p", f"|- ( ( G e. Grp /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} {plus} {b} ) e. B )"),
        (name, "syl3anc", f"gr {fa} {fb} {name}i"),
    ]


def leftbi(rel, a, b, c, fa, fb, fc, ante, plus=".+", ph="p"):
    """Returns the step ai of ( a rel b <-> ( c + a ) rel ( c + b ) )."""
    stmt = (f"|- ( {ante} -> ( {a} {rel} {b} <-> ( {c} {plus} {a} ) {rel} "
            f"( {c} {plus} {b} ) ) )")
    if rel == ".<_":
        return [("a", "ogrpaddlerbid", f"b l {ph} o {fa} {fb} {fc}", stmt)]
    return [("a", "ogrpaddltrbid", f"b s {ph} g o {fa} {fb} {fc}", stmt)]


def leinvadd(label, lean, text, rel, hyps):
    """Builds ( Y rel ( ( I ` X ) + Z ) <-> ( X + Y ) rel Z )."""
    ixz = "( ( I ` X ) .+ Z )"
    return gthm(
        label, lean, MGRP, text, hyps, AO3,
        f"( Y {rel} {ixz} <-> ( X .+ Y ) {rel} Z )",
        starto3() + inv("ix", "X", "x") + pcl("ixz", "( I ` X )", "Z",
                                              "ix", "z") +
        leftbi(rel, "Y", ixz, "X", "y", "ixz", "x", AO3) + [
            ("ei", "grpasscan1", "b p i", f"|- ( ( G e. Grp /\\ X e. B /\\ "
             f"Z e. B ) -> ( X .+ {ixz} ) = Z )"),
            ("e", "syl3anc", "gr x z ei"),
            ("c", "breq2d", "e", f"|- ( {AO3} -> ( ( X .+ Y ) {rel} "
             f"( X .+ {ixz} ) <-> ( X .+ Y ) {rel} Z ) )"),
            ("qed", "bitrd", "a c"),
        ],
    )


def invaddle(label, lean, text, rel, hyps):
    """Builds ( ( ( I ` Y ) + X ) rel Z <-> X rel ( Y + Z ) )."""
    iyx = "( ( I ` Y ) .+ X )"
    return gthm(
        label, lean, MGRP, text, hyps, AO3,
        f"( {iyx} {rel} Z <-> X {rel} ( Y .+ Z ) )",
        starto3() + inv("iy", "Y", "y") + pcl("iyx", "( I ` Y )", "X",
                                              "iy", "x") +
        leftbi(rel, iyx, "Z", "Y", "iyx", "z", "y", AO3) + [
            ("ei", "grpasscan1", "b p i", f"|- ( ( G e. Grp /\\ Y e. B /\\ "
             f"X e. B ) -> ( Y .+ {iyx} ) = X )"),
            ("e", "syl3anc", "gr y x ei"),
            ("c", "breq1d", "e", f"|- ( {AO3} -> ( ( Y .+ {iyx} ) {rel} "
             f"( Y .+ Z ) <-> X {rel} ( Y .+ Z ) ) )"),
            ("qed", "bitrd", "a c"),
        ],
    )


ogrpleaddinv = leinvadd(
    "ogrpleaddinv", "le__inv__mul__iff__mul__le",
    "In a left and right ordered group, ` Y ` is below the inverse of "
    "` X ` plus ` Z ` iff ` X ` plus ` Y ` is below ` Z ` .",
    ".<_", "blpi",
)

ogrpltaddinv = leinvadd(
    "ogrpltaddinv", "lt__inv__mul__iff__mul__lt",
    "In a left and right ordered group, ` Y ` is strictly below the "
    "inverse of ` X ` plus ` Z ` iff ` X ` plus ` Y ` is strictly below "
    "` Z ` .",
    ".<", "bspi",
)

ogrpinvaddle = invaddle(
    "ogrpinvaddle", "inv__mul__le__iff__le__mul",
    "In a left and right ordered group, the inverse of ` Y ` plus ` X ` "
    "is below ` Z ` iff ` X ` is below ` Y ` plus ` Z ` .",
    ".<_", "blpi",
)

ogrpinvaddlt = invaddle(
    "ogrpinvaddlt", "inv__mul__lt__iff__lt__mul",
    "In a left and right ordered group, the inverse of ` Y ` plus ` X ` "
    "is strictly below ` Z ` iff ` X ` is strictly below ` Y ` plus "
    "` Z ` .",
    ".<", "bspi",
)


def invadd2(label, lean, text, rel, hyps):
    """Builds ( ( I ` X ) rel Y <-> 0 rel ( X + Y ) )."""
    ix = "( I ` X )"
    return gthm(
        label, lean, MGRP, text, hyps, AO2,
        f"( {ix} {rel} Y <-> .0. {rel} ( X .+ Y ) )",
        starto2() + inv("ix", "X", "x") +
        leftbi(rel, ix, "Y", "X", "ix", "y", "x", AO2) + [
            ("ei", "grprinv", "b p z i",
             f"|- ( ( G e. Grp /\\ X e. B ) -> ( X .+ {ix} ) = .0. )"),
            ("e", "syl2anc", "gr x ei"),
            ("c", "breq1d", "e", f"|- ( {AO2} -> ( ( X .+ {ix} ) {rel} "
             f"( X .+ Y ) <-> .0. {rel} ( X .+ Y ) ) )"),
            ("qed", "bitrd", "a c"),
        ],
    )


def addinv2(label, lean, text, rel, hyps):
    """Builds ( X rel ( I ` Y ) <-> ( Y + X ) rel 0 )."""
    iy = "( I ` Y )"
    return gthm(
        label, lean, MGRP, text, hyps, AO2,
        f"( X {rel} {iy} <-> ( Y .+ X ) {rel} .0. )",
        starto2() + inv("iy", "Y", "y") +
        leftbi(rel, "X", iy, "Y", "x", "iy", "y", AO2) + [
            ("ei", "grprinv", "b p z i",
             f"|- ( ( G e. Grp /\\ Y e. B ) -> ( Y .+ {iy} ) = .0. )"),
            ("e", "syl2anc", "gr y ei"),
            ("c", "breq2d", "e", f"|- ( {AO2} -> ( ( Y .+ X ) {rel} "
             f"( Y .+ {iy} ) <-> ( Y .+ X ) {rel} .0. ) )"),
            ("qed", "bitrd", "a c"),
        ],
    )


ogrpinvleadd2 = invadd2(
    "ogrpinvleadd2", "neg__le__iff__add__nonneg'",
    "In a left and right ordered group, the inverse of ` X ` is below "
    "` Y ` iff the sum of ` X ` and ` Y ` is nonnegative.  Compare "
    "~ ogrpinvleadd .",
    ".<_", "blpiz",
)

ogrpinvltadd2 = invadd2(
    "ogrpinvltadd2", "inv__lt__iff__one__lt__mul'",
    "In a left and right ordered group, the inverse of ` X ` is strictly "
    "below ` Y ` iff the sum of ` X ` and ` Y ` is positive.  Compare "
    "~ ogrpinvltadd .",
    ".<", "bspiz",
)

ogrpleinvadd2 = addinv2(
    "ogrpleinvadd2", "le__inv__iff__mul__le__one__left",
    "In a left and right ordered group, ` X ` is below the inverse of "
    "` Y ` iff the sum of ` Y ` and ` X ` is nonpositive.  Compare "
    "~ ogrpleinvadd .",
    ".<_", "blpiz",
)

ogrpltinvadd2 = addinv2(
    "ogrpltinvadd2", "lt__inv__iff__mul__lt__one'",
    "In a left and right ordered group, ` X ` is strictly below the "
    "inverse of ` Y ` iff the sum of ` Y ` and ` X ` is negative.  "
    "Compare ~ ogrpltinvadd .",
    ".<", "bspiz",
)


def subself(label, lean, text, rel, hyps, below):
    """Builds ( ( X - Y ) rel X <-> 0 rel Y ) or ( X rel ( X - Y ) <-> ... )."""
    iy = f"( {IV} ` Y )"
    xiy, x0 = f"( X {PL} {iy} )", f"( X {PL} .0. )"
    if below:
        concl = f"( ( X .- Y ) {rel} X <-> .0. {rel} Y )"
        sign = "ogrpinv0le" if rel == ".<_" else "ogrpinv0lt"
        ab = (iy, ".0.", "iy", "zb")
        cst = (f"|- ( {AO2} -> ( {xiy} {rel} {x0} <-> ( X .- Y ) {rel} "
               f"X ) )", "e1r e2")
        nst = f"( .0. {rel} Y <-> {iy} {rel} .0. )"
        tail = [("s", "bitrd", "n a"), ("s2", "bitrd", "s c"),
                ("qed", "bicomd", "s2")]
    else:
        concl = f"( X {rel} ( X .- Y ) <-> Y {rel} .0. )"
        sign = "ogrpinvge0" if rel == ".<_" else "ogrpinvgt0"
        ab = (".0.", iy, "zb", "iy")
        cst = (f"|- ( {AO2} -> ( {x0} {rel} {xiy} <-> X {rel} "
               f"( X .- Y ) ) )", "e2 e1r")
        nst = f"( .0. {rel} {iy} <-> Y {rel} .0. )"
        tail = [("s", "bitrd", "a c"), ("qed", "bitr3d", "s n")]
    return gthm(
        label, lean, MGRP, text, hyps, AO2, concl,
        starto2() + [
            ("ii", "eqid", "", f"|- {IV} = {IV}"),
            ("pp", "eqid", "", f"|- {PL} = {PL}"),
            ("zi", "grpidcl", "b z", "|- ( G e. Grp -> .0. e. B )"),
            ("zb", "syl", "gr zi"),
        ] + inv("iy", "Y", "y", IV, "ii") +
        leftbi(rel, ab[0], ab[1], "X", ab[2], ab[3], "x", AO2, PL, "pp") + [
            ("e1i", "grpsubval", "b pp ii m", f"|- ( ( X e. B /\\ Y e. B ) "
             f"-> ( X .- Y ) = {xiy} )"),
            ("e1", "syl2anc", "x y e1i"),
            ("e1r", "eqcomd", "e1"),
            ("e2i", "grprid", "b pp z",
             f"|- ( ( G e. Grp /\\ X e. B ) -> {x0} = X )"),
            ("e2", "syl2anc", "gr x e2i"),
            ("c", "breq12d", cst[1], cst[0]),
            ("ni", sign, f"b {hyps[1]} ii z",
             f"|- ( ( G e. oGrp /\\ Y e. B ) -> {nst} )"),
            ("n", "syl2anc", "g y ni"),
        ] + tail,
    )


ogrpsubleself = subself(
    "ogrpsubleself", "div__le__self__iff",
    "In a left and right ordered group, an element minus ` Y ` is below "
    "the element iff ` Y ` is nonnegative.",
    ".<_", "blzm", True,
)

ogrpsubltself = subself(
    "ogrpsubltself", "div__lt__self__iff",
    "In a left and right ordered group, an element minus ` Y ` is "
    "strictly below the element iff ` Y ` is positive.",
    ".<", "bszm", True,
)

ogrplesubself = subself(
    "ogrplesubself", "le__div__self__iff",
    "In a left and right ordered group, an element is below itself minus "
    "` Y ` iff ` Y ` is nonpositive.",
    ".<_", "blzm", False,
)


def invself(label, lean, text, rel, hyps, pos):
    """Builds ( I ` X ) rel X from 0 rel X , or X rel ( I ` X ) from X rel 0."""
    ix = "( I ` X )"
    extra = [("g", "|- ( ph -> G e. oGrp )"), ("x", "|- ( ph -> X e. B )")]
    if pos:
        extra.append(("h", f"|- ( ph -> .0. {rel} X )"))
        sign = "ogrpinv0le" if rel == ".<_" else "ogrpinv0lt"
        sst = f"( .0. {rel} X <-> {ix} {rel} .0. )"
        concl, conv = f"{ix} {rel} X", "mpbid"
        tr = (ix, ".0.", "X", "ix", "zb", "x", "a h")
    else:
        extra.append(("h", f"|- ( ph -> X {rel} .0. )"))
        sign = "ogrpinvge0" if rel == ".<_" else "ogrpinvgt0"
        sst = f"( .0. {rel} {ix} <-> X {rel} .0. )"
        concl, conv = f"X {rel} {ix}", "mpbird"
        tr = ("X", ".0.", ix, "x", "zb", "ix", "h a")
    trl = "postr" if rel == ".<_" else "plttr"
    return dthm(
        label, lean, MGRP, text, hyps, extra, concl,
        grp() + tos() + [
            ("zi", "grpidcl", "b z", "|- ( G e. Grp -> .0. e. B )"),
            ("zb", "syl", "gr zi"),
        ] + inv("ix", "X", "x") + [
            ("ni", sign, f"b {hyps[1]} i z",
             f"|- ( ( G e. oGrp /\\ X e. B ) -> {sst} )"),
            ("n", "syl2anc", "g x ni"),
            ("a", conv, "h n"),
            ("tri", trl, f"b {hyps[1]}", f"|- ( ( G e. Poset /\\ ( {tr[0]} "
             f"e. B /\\ {tr[1]} e. B /\\ {tr[2]} e. B ) ) -> ( ( {tr[0]} "
             f"{rel} {tr[1]} /\\ {tr[1]} {rel} {tr[2]} ) -> {tr[0]} {rel} "
             f"{tr[2]} ) )"),
            ("tr", "syl13anc", f"po {tr[3]} {tr[4]} {tr[5]} tri"),
            ("qed", "mp2and", f"{tr[6]} tr"),
        ],
    )


ogrpinvleself = invself(
    "ogrpinvleself", "Right.inv__le__self",
    "In a right ordered group, the inverse of a nonnegative element is "
    "below the element.",
    ".<_", "bliz", True,
)

ogrpleinvself = invself(
    "ogrpleinvself", "Right.self__le__inv",
    "In a right ordered group, a nonpositive element is below its "
    "inverse.",
    ".<_", "bliz", False,
)

ogrpinvltself = invself(
    "ogrpinvltself", "Right.inv__lt__self",
    "In a right ordered group, the inverse of a positive element is "
    "strictly below the element.",
    ".<", "bsiz", True,
)

ogrpltinvself = invself(
    "ogrpltinvself", "Right.self__lt__inv",
    "In a right ordered group, a negative element is strictly below its "
    "inverse.",
    ".<", "bsiz", False,
)

CG = [("g", "|- ( ph -> G e. oGrp )"), ("a", "|- ( ph -> G e. Abel )"),
      ("x", "|- ( ph -> X e. B )"), ("y", "|- ( ph -> Y e. B )"),
      ("z", "|- ( ph -> Z e. B )")]
CW = ("w", "|- ( ph -> W e. B )")

ogrpltsubcom = dthm(
    "ogrpltsubcom", "lt__div__comm", MGRP,
    "In a commutative ordered group, ` X ` is strictly below ` Y ` minus "
    "` Z ` iff ` Z ` is strictly below ` Y ` minus ` X ` .  Compare "
    "~ ogrplesubcom .",
    "bspm", CG, "( X .< ( Y .- Z ) <-> Z .< ( Y .- X ) )",
    [
        ("c1i", "ogrpltsub", "b s p m", "|- ( ( G e. oGrp /\\ ( X e. B /\\ "
         "Z e. B /\\ Y e. B ) ) -> ( X .< ( Y .- Z ) <-> ( X .+ Z ) .< "
         "Y ) )"),
        ("c1", "syl13anc", "g x z y c1i"),
        ("c2i", "ogrpltsub", "b s p m", "|- ( ( G e. oGrp /\\ ( Z e. B /\\ "
         "X e. B /\\ Y e. B ) ) -> ( Z .< ( Y .- X ) <-> ( Z .+ X ) .< "
         "Y ) )"),
        ("c2", "syl13anc", "g z x y c2i"),
        ("cmi", "ablcom", "b p", "|- ( ( G e. Abel /\\ X e. B /\\ Z e. B ) "
         "-> ( X .+ Z ) = ( Z .+ X ) )"),
        ("cm", "syl3anc", "a x z cmi"),
        ("c", "breq1d", "cm", "|- ( ph -> ( ( X .+ Z ) .< Y <-> "
         "( Z .+ X ) .< Y ) )"),
        ("e", "bitrd", "c1 c"),
        ("qed", "bitr4d", "e c2"),
    ],
)

ogrpsubltcom = dthm(
    "ogrpsubltcom", "div__lt__comm", MGRP,
    "In a commutative ordered group, ` X ` minus ` Y ` is strictly below "
    "` Z ` iff ` X ` minus ` Z ` is strictly below ` Y ` .  Compare "
    "~ ogrpsublecom .",
    "bspm", CG, "( ( X .- Y ) .< Z <-> ( X .- Z ) .< Y )",
    [
        ("c1i", "ogrpsubltadd", "b s p m", "|- ( ( G e. oGrp /\\ ( X e. B "
         "/\\ Z e. B /\\ Y e. B ) ) -> ( ( X .- Y ) .< Z <-> X .< "
         "( Z .+ Y ) ) )"),
        ("c1", "syl13anc", "g x z y c1i"),
        ("c2i", "ogrpsubltadd", "b s p m", "|- ( ( G e. oGrp /\\ ( X e. B "
         "/\\ Y e. B /\\ Z e. B ) ) -> ( ( X .- Z ) .< Y <-> X .< "
         "( Y .+ Z ) ) )"),
        ("c2", "syl13anc", "g x y z c2i"),
        ("cmi", "ablcom", "b p", "|- ( ( G e. Abel /\\ Z e. B /\\ Y e. B ) "
         "-> ( Z .+ Y ) = ( Y .+ Z ) )"),
        ("cm", "syl3anc", "a z y cmi"),
        ("c", "breq2d", "cm", "|- ( ph -> ( X .< ( Z .+ Y ) <-> "
         "X .< ( Y .+ Z ) ) )"),
        ("e", "bitrd", "c1 c"),
        ("qed", "bitr4d", "e c2"),
    ],
)

ogrpsubltsub = dthm(
    "ogrpsubltsub", "div__lt__div__iff", MGRP,
    "In a commutative ordered group, compare two differences strictly by "
    "cross addition.  Compare ~ ogrpsublesub .",
    "bspm", CG + [CW],
    "( ( X .- Y ) .< ( Z .- W ) <-> ( X .+ W ) .< ( Z .+ Y ) )",
    grp() + [
        ("xyi", "grpsubcl", "b m", "|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) "
         "-> ( X .- Y ) e. B )"),
        ("xy", "syl3anc", "gr x y xyi"),
        ("xwi", "grpcl", "b p", "|- ( ( G e. Grp /\\ X e. B /\\ W e. B ) "
         "-> ( X .+ W ) e. B )"),
        ("xw", "syl3anc", "gr x w xwi"),
        ("c1i", "ogrpltsub", "b s p m", "|- ( ( G e. oGrp /\\ ( ( X .- Y ) "
         "e. B /\\ W e. B /\\ Z e. B ) ) -> ( ( X .- Y ) .< ( Z .- W ) <-> "
         "( ( X .- Y ) .+ W ) .< Z ) )"),
        ("c1", "syl13anc", "g xy w z c1i"),
        ("ei", "abladdsub", "b p m", "|- ( ( G e. Abel /\\ ( X e. B /\\ "
         "W e. B /\\ Y e. B ) ) -> ( ( X .+ W ) .- Y ) = ( ( X .- Y ) .+ "
         "W ) )"),
        ("e", "syl13anc", "a x w y ei"),
        ("c", "breq1d", "e", "|- ( ph -> ( ( ( X .+ W ) .- Y ) .< Z <-> "
         "( ( X .- Y ) .+ W ) .< Z ) )"),
        ("c2i", "ogrpsubltadd", "b s p m", "|- ( ( G e. oGrp /\\ ( ( X .+ W "
         ") e. B /\\ Z e. B /\\ Y e. B ) ) -> ( ( ( X .+ W ) .- Y ) .< Z "
         "<-> ( X .+ W ) .< ( Z .+ Y ) ) )"),
        ("c2", "syl13anc", "g xw z y c2i"),
        ("s", "bitr4d", "c1 c"),
        ("qed", "bitrd", "s c2"),
    ],
)

ogrplt2sub = dthm(
    "ogrplt2sub", "div__lt__div", MGRP,
    "In a commutative ordered group, subtraction is strictly monotone in "
    "the minuend and strictly antitone in the subtrahend.  Compare "
    "~ ogrple2sub .",
    "bspm", CG + [CW, ("h", "|- ( ph -> X .< Y )"),
                  ("k", "|- ( ph -> Z .< W )")],
    "( X .- W ) .< ( Y .- Z )",
    grp() + tos() + [
        ("s1i", "ogrpsublt", "b s m", "|- ( ( G e. oGrp /\\ ( X e. B /\\ "
         "Y e. B /\\ W e. B ) /\\ X .< Y ) -> ( X .- W ) .< ( Y .- W ) )"),
        ("s1", "syl131anc", "g x y w h s1i"),
        ("s2", "ogrpsubltsub", "b s p m g a y w y z",
         "|- ( ph -> ( ( Y .- W ) .< ( Y .- Z ) <-> ( Y .+ Z ) .< "
         "( Y .+ W ) ) )"),
        ("adi", "ogrpaddltbi", "b s p", "|- ( ( G e. oGrp /\\ ( Z e. B /\\ "
         "W e. B /\\ Y e. B ) ) -> ( Z .< W <-> ( Z .+ Y ) .< ( W .+ Y ) "
         ") )"),
        ("ad", "syl13anc", "g z w y adi"),
        ("zy", "mpbid", "k ad"),
        ("cm1i", "ablcom", "b p", "|- ( ( G e. Abel /\\ Z e. B /\\ Y e. B ) "
         "-> ( Z .+ Y ) = ( Y .+ Z ) )"),
        ("cm1", "syl3anc", "a z y cm1i"),
        ("cm2i", "ablcom", "b p", "|- ( ( G e. Abel /\\ W e. B /\\ Y e. B ) "
         "-> ( W .+ Y ) = ( Y .+ W ) )"),
        ("cm2", "syl3anc", "a w y cm2i"),
        ("yz", "3brtr3d", "zy cm1 cm2"),
        ("s3", "mpbird", "yz s2"),
        ("xwi", "grpsubcl", "b m", "|- ( ( G e. Grp /\\ X e. B /\\ W e. B ) "
         "-> ( X .- W ) e. B )"),
        ("xw", "syl3anc", "gr x w xwi"),
        ("ywi", "grpsubcl", "b m", "|- ( ( G e. Grp /\\ Y e. B /\\ W e. B ) "
         "-> ( Y .- W ) e. B )"),
        ("yw", "syl3anc", "gr y w ywi"),
        ("yzi", "grpsubcl", "b m", "|- ( ( G e. Grp /\\ Y e. B /\\ Z e. B ) "
         "-> ( Y .- Z ) e. B )"),
        ("yzs", "syl3anc", "gr y z yzi"),
        ("tri", "plttr", "b s", "|- ( ( G e. Poset /\\ ( ( X .- W ) e. B "
         "/\\ ( Y .- W ) e. B /\\ ( Y .- Z ) e. B ) ) -> ( ( ( X .- W ) .< "
         "( Y .- W ) /\\ ( Y .- W ) .< ( Y .- Z ) ) -> ( X .- W ) .< "
         "( Y .- Z ) ) )"),
        ("tr", "syl13anc", "po xw yw yzs tri"),
        ("qed", "mp2and", "s1 s3 tr"),
    ],
)

ALL = [
    omndleaddr, omndaddler, omndleadd2r, omndaddle2r,
    ogrpleaddinv, ogrpltaddinv, ogrpinvaddle, ogrpinvaddlt,
    ogrpinvleadd2, ogrpinvltadd2, ogrpleinvadd2, ogrpltinvadd2,
    ogrpsubleself, ogrpsubltself, ogrplesubself,
    ogrpinvleself, ogrpleinvself, ogrpinvltself, ogrpltinvself,
    ogrpltsubcom, ogrpsubltcom, ogrpsubltsub, ogrplt2sub,
]
