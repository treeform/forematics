"""Second round of ordered group facts: strict, two-sided and abelian."""
AUTHOR = "opus"
MMON = "Mathlib.Algebra.Order.Monoid.Unbundled.Basic"
MGRP = "Mathlib.Algebra.Order.Group.Unbundled.Basic"

GB = "|- B = ( Base ` G )"
GL = "|- .<_ = ( le ` G )"
GS = "|- .< = ( lt ` G )"
GP = "|- .+ = ( +g ` G )"
GM = "|- .- = ( -g ` G )"
GI = "|- I = ( invg ` G )"
GZ = "|- .0. = ( 0g ` G )"
NAMES = {"b": GB, "l": GL, "s": GS, "p": GP, "m": GM, "i": GI, "z": GZ}
LT = "( lt ` G )"
PL = "( +g ` G )"
IV = "( invg ` G )"
OPL = "( +g ` ( oppG ` G ) )"
OG = "( G e. oGrp /\\ ( oppG ` G ) e. oGrp )"

A2 = "( G e. oGrp /\\ X e. B /\\ Y e. B )"
AO2 = f"( {OG} /\\ X e. B /\\ Y e. B )"
AO3 = f"( {OG} /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"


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


def grp(ante):
    """Returns steps giving G e. Grp from the step g."""
    return [
        ("ogg", "ogrpgrp", "", "|- ( G e. oGrp -> G e. Grp )"),
        ("gr", "syl", "g ogg"),
    ]


def tos():
    """Returns steps giving the toset and the poset of G from the step g."""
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


def start2():
    """Returns the steps splitting ( G e. oGrp /\\ X e. B /\\ Y e. B )."""
    return [
        ("g", "simp1", "", f"|- ( {A2} -> G e. oGrp )"),
        ("x", "simp2", "", f"|- ( {A2} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {A2} -> Y e. B )"),
    ] + grp(A2)


def starto2():
    """Returns the steps splitting the two-sided antecedent with X , Y."""
    return [
        ("h", "simp1", "", f"|- ( {AO2} -> {OG} )"),
        ("g", "simp1l", "", f"|- ( {AO2} -> G e. oGrp )"),
        ("x", "simp2", "", f"|- ( {AO2} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {AO2} -> Y e. B )"),
    ] + grp(AO2)


def starto3():
    """Returns the steps splitting the two-sided antecedent with X , Y , Z."""
    return [
        ("h", "simpl", "", f"|- ( {AO3} -> {OG} )"),
        ("g", "simpll", "", f"|- ( {AO3} -> G e. oGrp )"),
        ("o", "simplr", "", f"|- ( {AO3} -> ( oppG ` G ) e. oGrp )"),
        ("x", "simpr1", "", f"|- ( {AO3} -> X e. B )"),
        ("y", "simpr2", "", f"|- ( {AO3} -> Y e. B )"),
        ("z", "simpr3", "", f"|- ( {AO3} -> Z e. B )"),
    ] + grp(AO3)


def inv(name, a, fa, i="I", ih="i"):
    """Returns closure steps of an inverse."""
    return [
        (name + "i", "grpinvcl", f"b {ih}",
         f"|- ( ( G e. Grp /\\ {a} e. B ) -> ( {i} ` {a} ) e. B )"),
        (name, "syl2anc", f"gr {fa} {name}i"),
    ]


def tlt(name, a, b, fa, fb):
    """Returns steps of ( a <_ b <-> -. b < a ) in the toset of G."""
    return [
        (name + "i", "tltnle", "b l se", f"|- ( ( G e. Toset /\\ {b} e. B "
         f"/\\ {a} e. B ) -> ( {b} {LT} {a} <-> -. {a} .<_ {b} ) )"),
        (name + "n", "syl3anc", f"t {fb} {fa} {name}i"),
        (name, "con2bid", f"{name}n"),
    ]


def addid(label, lean, text, rel, hyps, base):
    """Builds ( X rel ( Y + X ) <-> 0 rel Y )."""
    return gthm(
        label, lean, MMON, text, hyps, A2,
        f"( X {rel} ( Y .+ X ) <-> .0. {rel} Y )",
        start2() + [
            ("zi", "grpidcl", "b z", "|- ( G e. Grp -> .0. e. B )"),
            ("zb", "syl", "gr zi"),
            ("ai", base, f"b {hyps[1]} p", f"|- ( ( G e. oGrp /\\ ( .0. e. B "
             f"/\\ Y e. B /\\ X e. B ) ) -> ( .0. {rel} Y <-> ( .0. .+ X ) "
             f"{rel} ( Y .+ X ) ) )"),
            ("a", "syl13anc", "g zb y x ai"),
            ("li", "grplid", "b p z",
             "|- ( ( G e. Grp /\\ X e. B ) -> ( .0. .+ X ) = X )"),
            ("l", "syl2anc", "gr x li"),
            ("c", "breq1d", "l", f"|- ( {A2} -> ( ( .0. .+ X ) {rel} "
             f"( Y .+ X ) <-> X {rel} ( Y .+ X ) ) )"),
            ("e", "bitrd", "a c"),
            ("qed", "bicomd", "e"),
        ],
    )


def addidr(label, lean, text, rel, hyps, base):
    """Builds ( ( X + Y ) rel Y <-> X rel 0 )."""
    return gthm(
        label, lean, MMON, text, hyps, A2,
        f"( ( X .+ Y ) {rel} Y <-> X {rel} .0. )",
        start2() + [
            ("zi", "grpidcl", "b z", "|- ( G e. Grp -> .0. e. B )"),
            ("zb", "syl", "gr zi"),
            ("ai", base, f"b {hyps[1]} p", f"|- ( ( G e. oGrp /\\ ( X e. B "
             f"/\\ .0. e. B /\\ Y e. B ) ) -> ( X {rel} .0. <-> ( X .+ Y ) "
             f"{rel} ( .0. .+ Y ) ) )"),
            ("a", "syl13anc", "g x zb y ai"),
            ("li", "grplid", "b p z",
             "|- ( ( G e. Grp /\\ Y e. B ) -> ( .0. .+ Y ) = Y )"),
            ("l", "syl2anc", "gr y li"),
            ("c", "breq2d", "l", f"|- ( {A2} -> ( ( X .+ Y ) {rel} "
             f"( .0. .+ Y ) <-> ( X .+ Y ) {rel} Y ) )"),
            ("e", "bitrd", "a c"),
            ("qed", "bicomd", "e"),
        ],
    )


ogrpleaddge0 = addid(
    "ogrpleaddge0", "le__add__iff__nonneg__left",
    "In a right ordered group, an element is below its sum with another "
    "element on the left iff that element is nonnegative.  Compare "
    "~ omndleadd .",
    ".<_", "blpz", "ogrpaddlebi",
)

ogrpltaddgt0 = addid(
    "ogrpltaddgt0", "lt__add__iff__pos__left",
    "In a right ordered group, an element is strictly below its sum with "
    "another element on the left iff that element is positive.",
    ".<", "bspz", "ogrpaddltbi",
)

ogrpaddlele0 = addidr(
    "ogrpaddlele0", "add__le__iff__nonpos__left",
    "In a right ordered group, the sum of two elements is below the right "
    "summand iff the left summand is nonpositive.  Compare ~ omndaddle .",
    ".<_", "blpz", "ogrpaddlebi",
)

ogrpaddltlt0 = addidr(
    "ogrpaddltlt0", "add__lt__iff__neg__right",
    "In a right ordered group, the sum of two elements is strictly below "
    "the right summand iff the left summand is negative.",
    ".<", "bspz", "ogrpaddltbi",
)


def addlt2(label, lean, text, neg):
    """Builds Y < X + Z from 0 < X , Y < Z (or X + Y < Z from X < 0 , Y < Z)."""
    extra = [
        ("g", "|- ( ph -> G e. oGrp )"),
        ("x", "|- ( ph -> X e. B )"),
        ("y", "|- ( ph -> Y e. B )"),
        ("w", "|- ( ph -> Z e. B )"),
    ]
    head = [
        ("ogg", "ogrpgrp", "", "|- ( G e. oGrp -> G e. Grp )"),
        ("gr", "syl", "g ogg"),
        ("zi", "grpidcl", "b z", "|- ( G e. Grp -> .0. e. B )"),
        ("zb", "syl", "gr zi"),
    ] + tos()
    if not neg:
        xz, zz = "( X .+ Z )", "( .0. .+ Z )"
        extra += [("h", "|- ( ph -> .0. .< X )"),
                  ("k", "|- ( ph -> Y .< Z )")]
        concl = f"Y .< {xz}"
        body = [
            ("xzi", "grpcl", "b p", f"|- ( ( G e. Grp /\\ X e. B /\\ "
             f"Z e. B ) -> {xz} e. B )"),
            ("xz", "syl3anc", "gr x w xzi"),
            ("li", "grplid", "b p z",
             f"|- ( ( G e. Grp /\\ Z e. B ) -> {zz} = Z )"),
            ("l", "syl2anc", "gr w li"),
            ("ai", "ogrpaddlt", "b s p", f"|- ( ( G e. oGrp /\\ ( .0. e. B "
             f"/\\ X e. B /\\ Z e. B ) /\\ .0. .< X ) -> {zz} .< {xz} )"),
            ("a", "syl131anc", "g zb x w h ai"),
            ("c", "eqbrtrrd", "l a"),
            ("tri", "plttr", "b s", f"|- ( ( G e. Poset /\\ ( Y e. B /\\ "
             f"Z e. B /\\ {xz} e. B ) ) -> ( ( Y .< Z /\\ Z .< {xz} ) -> "
             f"Y .< {xz} ) )"),
            ("tr", "syl13anc", "po y w xz tri"),
            ("qed", "mp2and", "k c tr"),
        ]
    else:
        xy, zy = "( X .+ Y )", "( .0. .+ Y )"
        extra += [("h", "|- ( ph -> X .< .0. )"),
                  ("k", "|- ( ph -> Y .< Z )")]
        concl = f"{xy} .< Z"
        body = [
            ("xyi", "grpcl", "b p", f"|- ( ( G e. Grp /\\ X e. B /\\ "
             f"Y e. B ) -> {xy} e. B )"),
            ("xy", "syl3anc", "gr x y xyi"),
            ("li", "grplid", "b p z",
             f"|- ( ( G e. Grp /\\ Y e. B ) -> {zy} = Y )"),
            ("l", "syl2anc", "gr y li"),
            ("ai", "ogrpaddlt", "b s p", f"|- ( ( G e. oGrp /\\ ( X e. B "
             f"/\\ .0. e. B /\\ Y e. B ) /\\ X .< .0. ) -> {xy} .< {zy} )"),
            ("a", "syl131anc", "g x zb y h ai"),
            ("c", "breqtrd", "a l"),
            ("tri", "plttr", "b s", f"|- ( ( G e. Poset /\\ ( {xy} e. B "
             f"/\\ Y e. B /\\ Z e. B ) ) -> ( ( {xy} .< Y /\\ Y .< Z ) -> "
             f"{xy} .< Z ) )"),
            ("tr", "syl13anc", "po xy y w tri"),
            ("qed", "mp2and", "c k tr"),
        ]
    return dthm(label, lean, MMON, text, "bspz", extra, concl, head + body)


ogrpltadd2 = addlt2(
    "ogrpltadd2", "lt__mul__of__one__lt__of__lt",
    "In a right ordered group, an element strictly below ` Z ` is "
    "strictly below ` Z ` plus a positive element on the left.  Strict "
    "version of ~ omndleadd2 .",
    False,
)

ogrpaddlt2 = addlt2(
    "ogrpaddlt2", "mul__lt__of__lt__one__of__lt",
    "In a right ordered group, adding a negative element on the left of an "
    "element strictly below ` Z ` stays strictly below ` Z ` .  Strict "
    "version of ~ omndaddle2 .",
    True,
)


def invadd(label, lean, text, rel, hyps, base):
    """Builds ( ( I ` X ) rel Y <-> 0 rel ( Y + X ) )."""
    ix = "( I ` X )"
    return gthm(
        label, lean, MGRP, text, hyps, A2,
        f"( {ix} {rel} Y <-> .0. {rel} ( Y .+ X ) )",
        start2() + inv("ix", "X", "x") + [
            ("ai", base, f"b {hyps[1]} p", f"|- ( ( G e. oGrp /\\ ( {ix} "
             f"e. B /\\ Y e. B /\\ X e. B ) ) -> ( {ix} {rel} Y <-> "
             f"( {ix} .+ X ) {rel} ( Y .+ X ) ) )"),
            ("a", "syl13anc", "g ix y x ai"),
            ("li", "grplinv", "b p z i",
             f"|- ( ( G e. Grp /\\ X e. B ) -> ( {ix} .+ X ) = .0. )"),
            ("l", "syl2anc", "gr x li"),
            ("c", "breq1d", "l", f"|- ( {A2} -> ( ( {ix} .+ X ) {rel} "
             f"( Y .+ X ) <-> .0. {rel} ( Y .+ X ) ) )"),
            ("qed", "bitrd", "a c"),
        ],
    )


def addinv(label, lean, text, rel, hyps, base):
    """Builds ( X rel ( I ` Y ) <-> ( X + Y ) rel 0 )."""
    iy = "( I ` Y )"
    return gthm(
        label, lean, MGRP, text, hyps, A2,
        f"( X {rel} {iy} <-> ( X .+ Y ) {rel} .0. )",
        start2() + inv("iy", "Y", "y") + [
            ("ai", base, f"b {hyps[1]} p", f"|- ( ( G e. oGrp /\\ ( X e. B "
             f"/\\ {iy} e. B /\\ Y e. B ) ) -> ( X {rel} {iy} <-> "
             f"( X .+ Y ) {rel} ( {iy} .+ Y ) ) )"),
            ("a", "syl13anc", "g x iy y ai"),
            ("li", "grplinv", "b p z i",
             f"|- ( ( G e. Grp /\\ Y e. B ) -> ( {iy} .+ Y ) = .0. )"),
            ("l", "syl2anc", "gr y li"),
            ("c", "breq2d", "l", f"|- ( {A2} -> ( ( X .+ Y ) {rel} "
             f"( {iy} .+ Y ) <-> ( X .+ Y ) {rel} .0. ) )"),
            ("qed", "bitrd", "a c"),
        ],
    )


ogrpinvleadd = invadd(
    "ogrpinvleadd", "neg__le__iff__add__nonneg",
    "In a right ordered group, the inverse of ` X ` is below ` Y ` iff "
    "the sum of ` Y ` and ` X ` is nonnegative.",
    ".<_", "blpiz", "ogrpaddlebi",
)

ogrpinvltadd = invadd(
    "ogrpinvltadd", "inv__lt__iff__one__lt__mul",
    "In a right ordered group, the inverse of ` X ` is strictly below "
    "` Y ` iff the sum of ` Y ` and ` X ` is positive.",
    ".<", "bspiz", "ogrpaddltbi",
)

ogrpleinvadd = addinv(
    "ogrpleinvadd", "le__inv__iff__mul__le__one__right",
    "In a right ordered group, ` X ` is below the inverse of ` Y ` iff "
    "the sum of ` X ` and ` Y ` is nonpositive.",
    ".<_", "blpiz", "ogrpaddlebi",
)

ogrpltinvadd = addinv(
    "ogrpltinvadd", "lt__inv__iff__mul__lt__one",
    "In a right ordered group, ` X ` is strictly below the inverse of "
    "` Y ` iff the sum of ` X ` and ` Y ` is negative.",
    ".<", "bspiz", "ogrpaddltbi",
)

ogrpaddlerbid = dthm(
    "ogrpaddlerbid", "mul__le__mul__iff__left", MMON,
    "In a left ordered group, adding an element on the left preserves and "
    "reflects the ordering.  Compare ~ ogrpaddltrbid and ~ ogrpaddlebi .",
    "blp",
    [("o", "|- ( ph -> ( oppG ` G ) e. oGrp )"),
     ("x", "|- ( ph -> X e. B )"), ("y", "|- ( ph -> Y e. B )"),
     ("z", "|- ( ph -> Z e. B )")],
    "( X .<_ Y <-> ( Z .+ X ) .<_ ( Z .+ Y ) )",
    [
        ("oe", "eqid", "", "|- ( oppG ` G ) = ( oppG ` G )"),
        ("ob", "oppgbas", "oe b", "|- B = ( Base ` ( oppG ` G ) )"),
        ("ol", "oppgle", "oe l", "|- .<_ = ( le ` ( oppG ` G ) )"),
        ("pp", "eqid", "", f"|- {OPL} = {OPL}"),
        ("ai", "ogrpaddlebi", "ob ol pp", f"|- ( ( ( oppG ` G ) e. oGrp /\\ "
         f"( X e. B /\\ Y e. B /\\ Z e. B ) ) -> ( X .<_ Y <-> ( X {OPL} Z ) "
         f".<_ ( Y {OPL} Z ) ) )"),
        ("a", "syl13anc", "o x y z ai"),
        ("e1", "oppgplus", "p oe pp", f"|- ( X {OPL} Z ) = ( Z .+ X )"),
        ("e2", "oppgplus", "p oe pp", f"|- ( Y {OPL} Z ) = ( Z .+ Y )"),
        ("c", "breq12i", "e1 e2", f"|- ( ( X {OPL} Z ) .<_ ( Y {OPL} Z ) "
         f"<-> ( Z .+ X ) .<_ ( Z .+ Y ) )"),
        ("qed", "bitrdi", "a c"),
    ],
)

ogrpinvle = gthm(
    "ogrpinvle", "inv__le__inv__iff", MGRP,
    "In a left and right ordered group, the inverse reverses the "
    "ordering.  Compare ~ ogrpinvlt .",
    "bli", AO2, "( X .<_ Y <-> ( I ` Y ) .<_ ( I ` X ) )",
    starto2() + tos() + inv("ix", "X", "x") + inv("iy", "Y", "y") + [
        ("se", "eqid", "", f"|- {LT} = {LT}"),
        ("li", "ogrpinvlt", "b se i", f"|- ( ( {OG} /\\ Y e. B /\\ X e. B ) "
         f"-> ( Y {LT} X <-> ( I ` X ) {LT} ( I ` Y ) ) )"),
        ("lt", "syl3anc", "h y x li"),
        ("n", "notbid", "lt"),
    ] + tlt("c1", "X", "Y", "x", "y") +
    tlt("c2", "( I ` Y )", "( I ` X )", "iy", "ix") + [
        ("e", "bitrd", "c1 n"),
        ("qed", "bitr4d", "e c2"),
    ],
)

ogrpinvltcom = gthm(
    "ogrpinvltcom", "inv__lt", MGRP,
    "In a left and right ordered group, the inverse of ` X ` is strictly "
    "below ` Y ` iff the inverse of ` Y ` is strictly below ` X ` .",
    "bsi", AO2, "( ( I ` X ) .< Y <-> ( I ` Y ) .< X )",
    starto2() + inv("ix", "X", "x") + [
        ("li", "ogrpinvlt", "b s i", f"|- ( ( {OG} /\\ ( I ` X ) e. B /\\ "
         f"Y e. B ) -> ( ( I ` X ) .< Y <-> ( I ` Y ) .< "
         f"( I ` ( I ` X ) ) ) )"),
        ("a", "syl3anc", "h ix y li"),
        ("iii", "grpinvinv", "b i",
         "|- ( ( G e. Grp /\\ X e. B ) -> ( I ` ( I ` X ) ) = X )"),
        ("ii", "syl2anc", "gr x iii"),
        ("c", "breq2d", "ii", f"|- ( {AO2} -> ( ( I ` Y ) .< "
         f"( I ` ( I ` X ) ) <-> ( I ` Y ) .< X ) )"),
        ("qed", "bitrd", "a c"),
    ],
)

ogrpltinvcom = gthm(
    "ogrpltinvcom", "lt__inv", MGRP,
    "In a left and right ordered group, ` X ` is strictly below the "
    "inverse of ` Y ` iff ` Y ` is strictly below the inverse of ` X ` .",
    "bsi", AO2, "( X .< ( I ` Y ) <-> Y .< ( I ` X ) )",
    starto2() + inv("iy", "Y", "y") + [
        ("li", "ogrpinvlt", "b s i", f"|- ( ( {OG} /\\ X e. B /\\ "
         f"( I ` Y ) e. B ) -> ( X .< ( I ` Y ) <-> ( I ` ( I ` Y ) ) .< "
         f"( I ` X ) ) )"),
        ("a", "syl3anc", "h x iy li"),
        ("iii", "grpinvinv", "b i",
         "|- ( ( G e. Grp /\\ Y e. B ) -> ( I ` ( I ` Y ) ) = Y )"),
        ("ii", "syl2anc", "gr y iii"),
        ("c", "breq1d", "ii", f"|- ( {AO2} -> ( ( I ` ( I ` Y ) ) .< "
         f"( I ` X ) <-> Y .< ( I ` X ) ) )"),
        ("qed", "bitrd", "a c"),
    ],
)


def subleft(label, lean, text, rel, hyps, invbi, addbi, addh):
    """Builds ( ( X - Y ) rel ( X - Z ) <-> Z rel Y )."""
    iy, iz = f"( {IV} ` Y )", f"( {IV} ` Z )"
    return gthm(
        label, lean, MGRP, text, hyps, AO3,
        f"( ( X .- Y ) {rel} ( X .- Z ) <-> Z {rel} Y )",
        starto3() + [
            ("ii", "eqid", "", f"|- {IV} = {IV}"),
            ("pp", "eqid", "", f"|- {PL} = {PL}"),
        ] + inv("iy", "Y", "y", IV, "ii") + inv("iz", "Z", "z", IV, "ii") + [
            ("s1i", invbi, f"b {hyps[1]} ii", f"|- ( ( {OG} /\\ Z e. B /\\ "
             f"Y e. B ) -> ( Z {rel} Y <-> {iy} {rel} {iz} ) )"),
            ("s1", "syl3anc", "h z y s1i"),
            ("s2", addbi, addh, f"|- ( {AO3} -> ( {iy} {rel} {iz} <-> "
             f"( X {PL} {iy} ) {rel} ( X {PL} {iz} ) ) )"),
            ("e1i", "grpsubval", "b pp ii m", f"|- ( ( X e. B /\\ Y e. B ) "
             f"-> ( X .- Y ) = ( X {PL} {iy} ) )"),
            ("e1", "syl2anc", "x y e1i"),
            ("e2i", "grpsubval", "b pp ii m", f"|- ( ( X e. B /\\ Z e. B ) "
             f"-> ( X .- Z ) = ( X {PL} {iz} ) )"),
            ("e2", "syl2anc", "x z e2i"),
            ("c", "breq12d", "e1 e2", f"|- ( {AO3} -> ( ( X .- Y ) {rel} "
             f"( X .- Z ) <-> ( X {PL} {iy} ) {rel} ( X {PL} {iz} ) ) )"),
            ("s", "bitrd", "s1 s2"),
            ("qed", "bitr4d", "c s"),
        ],
    )


ogrpsubbi2 = subleft(
    "ogrpsubbi2", "div__le__div__iff__left",
    "In a left and right ordered group, subtracting from a fixed element "
    "reverses the ordering.  Compare ~ ogrpsubbi .",
    ".<_", "blm", "ogrpinvle", "ogrpaddlerbid", "b l pp o iy iz x",
)

ogrpsubltbi2 = subleft(
    "ogrpsubltbi2", "div__lt__div__iff__left",
    "In a left and right ordered group, subtracting from a fixed element "
    "reverses the strict ordering.  Compare ~ ogrpsubltbi .",
    ".<", "bsm", "ogrpinvlt", "ogrpaddltrbid", "b s pp g o iy iz x",
)

CG = [("g", "|- ( ph -> G e. oGrp )"), ("a", "|- ( ph -> G e. Abel )"),
      ("x", "|- ( ph -> X e. B )"), ("y", "|- ( ph -> Y e. B )"),
      ("z", "|- ( ph -> Z e. B )")]
CW = ("w", "|- ( ph -> W e. B )")

ogrplesubcom = dthm(
    "ogrplesubcom", "le__div__comm", MGRP,
    "In a commutative ordered group, ` X ` is below ` Y ` minus ` Z ` iff "
    "` Z ` is below ` Y ` minus ` X ` .",
    "blpm", CG, "( X .<_ ( Y .- Z ) <-> Z .<_ ( Y .- X ) )",
    [
        ("c1i", "ogrplesub", "b l p m", "|- ( ( G e. oGrp /\\ ( X e. B /\\ "
         "Z e. B /\\ Y e. B ) ) -> ( X .<_ ( Y .- Z ) <-> ( X .+ Z ) .<_ "
         "Y ) )"),
        ("c1", "syl13anc", "g x z y c1i"),
        ("c2i", "ogrplesub", "b l p m", "|- ( ( G e. oGrp /\\ ( Z e. B /\\ "
         "X e. B /\\ Y e. B ) ) -> ( Z .<_ ( Y .- X ) <-> ( Z .+ X ) .<_ "
         "Y ) )"),
        ("c2", "syl13anc", "g z x y c2i"),
        ("cmi", "ablcom", "b p", "|- ( ( G e. Abel /\\ X e. B /\\ Z e. B ) "
         "-> ( X .+ Z ) = ( Z .+ X ) )"),
        ("cm", "syl3anc", "a x z cmi"),
        ("c", "breq1d", "cm", "|- ( ph -> ( ( X .+ Z ) .<_ Y <-> "
         "( Z .+ X ) .<_ Y ) )"),
        ("e", "bitrd", "c1 c"),
        ("qed", "bitr4d", "e c2"),
    ],
)

ogrpsublecom = dthm(
    "ogrpsublecom", "div__le__comm", MGRP,
    "In a commutative ordered group, ` X ` minus ` Y ` is below ` Z ` iff "
    "` X ` minus ` Z ` is below ` Y ` .",
    "blpm", CG, "( ( X .- Y ) .<_ Z <-> ( X .- Z ) .<_ Y )",
    [
        ("c1i", "ogrpsubleadd", "b l p m", "|- ( ( G e. oGrp /\\ ( X e. B "
         "/\\ Z e. B /\\ Y e. B ) ) -> ( ( X .- Y ) .<_ Z <-> X .<_ "
         "( Z .+ Y ) ) )"),
        ("c1", "syl13anc", "g x z y c1i"),
        ("c2i", "ogrpsubleadd", "b l p m", "|- ( ( G e. oGrp /\\ ( X e. B "
         "/\\ Y e. B /\\ Z e. B ) ) -> ( ( X .- Z ) .<_ Y <-> X .<_ "
         "( Y .+ Z ) ) )"),
        ("c2", "syl13anc", "g x y z c2i"),
        ("cmi", "ablcom", "b p", "|- ( ( G e. Abel /\\ Z e. B /\\ Y e. B ) "
         "-> ( Z .+ Y ) = ( Y .+ Z ) )"),
        ("cm", "syl3anc", "a z y cmi"),
        ("c", "breq2d", "cm", "|- ( ph -> ( X .<_ ( Z .+ Y ) <-> "
         "X .<_ ( Y .+ Z ) ) )"),
        ("e", "bitrd", "c1 c"),
        ("qed", "bitr4d", "e c2"),
    ],
)

ogrpsublesub = dthm(
    "ogrpsublesub", "div__le__div__iff", MGRP,
    "In a commutative ordered group, compare two differences by cross "
    "addition.",
    "blpm", CG + [CW],
    "( ( X .- Y ) .<_ ( Z .- W ) <-> ( X .+ W ) .<_ ( Z .+ Y ) )",
    grp("") + [
        ("xyi", "grpsubcl", "b m", "|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) "
         "-> ( X .- Y ) e. B )"),
        ("xy", "syl3anc", "gr x y xyi"),
        ("xwi", "grpcl", "b p", "|- ( ( G e. Grp /\\ X e. B /\\ W e. B ) "
         "-> ( X .+ W ) e. B )"),
        ("xw", "syl3anc", "gr x w xwi"),
        ("c1i", "ogrplesub", "b l p m", "|- ( ( G e. oGrp /\\ ( ( X .- Y ) "
         "e. B /\\ W e. B /\\ Z e. B ) ) -> ( ( X .- Y ) .<_ ( Z .- W ) <-> "
         "( ( X .- Y ) .+ W ) .<_ Z ) )"),
        ("c1", "syl13anc", "g xy w z c1i"),
        ("ei", "abladdsub", "b p m", "|- ( ( G e. Abel /\\ ( X e. B /\\ "
         "W e. B /\\ Y e. B ) ) -> ( ( X .+ W ) .- Y ) = ( ( X .- Y ) .+ "
         "W ) )"),
        ("e", "syl13anc", "a x w y ei"),
        ("c", "breq1d", "e", "|- ( ph -> ( ( ( X .+ W ) .- Y ) .<_ Z <-> "
         "( ( X .- Y ) .+ W ) .<_ Z ) )"),
        ("c2i", "ogrpsubleadd", "b l p m", "|- ( ( G e. oGrp /\\ ( ( X .+ W "
         ") e. B /\\ Z e. B /\\ Y e. B ) ) -> ( ( ( X .+ W ) .- Y ) .<_ Z "
         "<-> ( X .+ W ) .<_ ( Z .+ Y ) ) )"),
        ("c2", "syl13anc", "g xw z y c2i"),
        ("s", "bitr4d", "c1 c"),
        ("qed", "bitrd", "s c2"),
    ],
)

ogrple2sub = dthm(
    "ogrple2sub", "div__le__div", MGRP,
    "In a commutative ordered group, subtraction is monotone in the "
    "minuend and antitone in the subtrahend.",
    "blpm", CG + [CW, ("h", "|- ( ph -> X .<_ Y )"),
                  ("k", "|- ( ph -> Z .<_ W )")],
    "( X .- W ) .<_ ( Y .- Z )",
    grp("") + tos() + [
        ("s1i", "ogrpsub", "b l m", "|- ( ( G e. oGrp /\\ ( X e. B /\\ "
         "Y e. B /\\ W e. B ) /\\ X .<_ Y ) -> ( X .- W ) .<_ ( Y .- W ) )"),
        ("s1", "syl131anc", "g x y w h s1i"),
        ("s2", "ogrpsublesub", "b l p m g a y w y z",
         "|- ( ph -> ( ( Y .- W ) .<_ ( Y .- Z ) <-> ( Y .+ Z ) .<_ "
         "( Y .+ W ) ) )"),
        ("adi", "ogrpaddlebi", "b l p", "|- ( ( G e. oGrp /\\ ( Z e. B /\\ "
         "W e. B /\\ Y e. B ) ) -> ( Z .<_ W <-> ( Z .+ Y ) .<_ ( W .+ Y ) "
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
        ("tri", "postr", "b l", "|- ( ( G e. Poset /\\ ( ( X .- W ) e. B "
         "/\\ ( Y .- W ) e. B /\\ ( Y .- Z ) e. B ) ) -> ( ( ( X .- W ) .<_ "
         "( Y .- W ) /\\ ( Y .- W ) .<_ ( Y .- Z ) ) -> ( X .- W ) .<_ "
         "( Y .- Z ) ) )"),
        ("tr", "syl13anc", "po xw yw yzs tri"),
        ("qed", "mp2and", "s1 s3 tr"),
    ],
)

ALL = [
    ogrpleaddge0, ogrpltaddgt0, ogrpaddlele0, ogrpaddltlt0, ogrpltadd2,
    ogrpaddlt2, ogrpinvleadd, ogrpinvltadd, ogrpleinvadd, ogrpltinvadd,
    ogrpaddlerbid, ogrpinvle, ogrpinvltcom, ogrpltinvcom, ogrpsubbi2,
    ogrpsubltbi2, ogrplesubcom, ogrpsublecom, ogrpsublesub, ogrple2sub,
]
