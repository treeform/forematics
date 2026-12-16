"""Monotonicity and sign facts for ordered monoids and groups."""
AUTHOR = "opus"
MMON = "Mathlib.Algebra.Order.Monoid.Unbundled.Basic"
MGRP = "Mathlib.Algebra.Order.Group.Unbundled.Basic"

# Monoid hypotheses, in the order of omndadd and omndmul2.
MB = "|- B = ( Base ` M )"
ML = "|- .<_ = ( le ` M )"
MP = "|- .+ = ( +g ` M )"
MZ = "|- .0. = ( 0g ` M )"
MM = "|- ( ph -> M e. oMnd )"
MX = "|- ( ph -> X e. B )"
MY = "|- ( ph -> Y e. B )"
MW = "|- ( ph -> Z e. B )"

# Group hypotheses.
GB = "|- B = ( Base ` G )"
GL = "|- .<_ = ( le ` G )"
GS = "|- .< = ( lt ` G )"
GP = "|- .+ = ( +g ` G )"
GM = "|- .- = ( -g ` G )"
GI = "|- I = ( invg ` G )"
GZ = "|- .0. = ( 0g ` G )"
LT = "( lt ` G )"
PL = "( +g ` G )"

A3 = "( G e. oGrp /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"
A2 = "( G e. oGrp /\\ X e. B /\\ Y e. B )"
A1 = "( G e. oGrp /\\ X e. B )"


def mstart():
    """Returns steps giving the monoid, its identity and its poset."""
    return [
        ("omm", "omndmnd", "", "|- ( M e. oMnd -> M e. Mnd )"),
        ("mn", "syl", "m omm"),
        ("zi", "mndidcl", "b z", "|- ( M e. Mnd -> .0. e. B )"),
        ("zb", "syl", "mn zi"),
        ("omt", "omndtos", "", "|- ( M e. oMnd -> M e. Toset )"),
        ("mt", "syl", "m omt"),
        ("tpi", "tospos", "", "|- ( M e. Toset -> M e. Poset )"),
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
    """Returns a transitivity step in deduction form."""
    return [
        (name + "i", "postr", "b l", f"|- ( ( M e. Poset /\\ ( {a} e. B /\\ "
         f"{b} e. B /\\ {c} e. B ) ) -> ( ( {a} .<_ {b} /\\ {b} .<_ {c} ) "
         f"-> {a} .<_ {c} ) )"),
        (name, "syl13anc", f"po {fa} {fb} {fc} {name}i"),
    ]


def mthm(label, lean, text, hyps, concl, steps):
    """Packs one deduction form ordered monoid theorem."""
    base = [("b", MB), ("l", ML), ("p", MP), ("z", MZ), ("m", MM)]
    return dict(
        label=label, lean=lean, module=MMON, text=text,
        hyps=base + hyps, concl=f"|- ( ph -> {concl} )", steps=steps,
    )


omndleadd = mthm(
    "omndleadd", "le__add__of__nonneg__left",
    "In a right ordered monoid, adding a nonnegative element on the left "
    "does not decrease an element.",
    [("x", MX), ("y", MY), ("h", "|- ( ph -> .0. .<_ Y )")],
    "X .<_ ( Y .+ X )",
    mstart() + [
        ("ai", "omndadd", "b l p", "|- ( ( M e. oMnd /\\ ( .0. e. B /\\ "
         "Y e. B /\\ X e. B ) /\\ .0. .<_ Y ) -> ( .0. .+ X ) .<_ "
         "( Y .+ X ) )"),
        ("a", "syl131anc", "m zb y x h ai"),
        ("li", "mndlid", "b p z",
         "|- ( ( M e. Mnd /\\ X e. B ) -> ( .0. .+ X ) = X )"),
        ("l1", "syl2anc", "mn x li"),
        ("qed", "eqbrtrrd", "l1 a"),
    ],
)

omndaddle = mthm(
    "omndaddle", "add__le__of__nonpos__left",
    "In a right ordered monoid, adding a nonpositive element on the left "
    "does not increase an element.",
    [("x", MX), ("y", MY), ("h", "|- ( ph -> Y .<_ .0. )")],
    "( Y .+ X ) .<_ X",
    mstart() + [
        ("ai", "omndadd", "b l p", "|- ( ( M e. oMnd /\\ ( Y e. B /\\ "
         ".0. e. B /\\ X e. B ) /\\ Y .<_ .0. ) -> ( Y .+ X ) .<_ "
         "( .0. .+ X ) )"),
        ("a", "syl131anc", "m y zb x h ai"),
        ("li", "mndlid", "b p z",
         "|- ( ( M e. Mnd /\\ X e. B ) -> ( .0. .+ X ) = X )"),
        ("l1", "syl2anc", "mn x li"),
        ("qed", "breqtrd", "a l1"),
    ],
)

omndleadd2 = mthm(
    "omndleadd2", "le__mul__of__one__le__of__le",
    "In a right ordered monoid, an element below ` Z ` is also below "
    "` Z ` plus a nonnegative element on the left.",
    [("x", MX), ("y", MY), ("w", MW), ("h", "|- ( ph -> .0. .<_ X )"),
     ("k", "|- ( ph -> Y .<_ Z )")],
    "Y .<_ ( X .+ Z )",
    mstart() + mcl("xz", "X", "Z", "x", "w") + [
        ("a", "omndleadd", "b l p z m w x h",
         "|- ( ph -> Z .<_ ( X .+ Z ) )"),
    ] + mtr("tr", "Y", "Z", "( X .+ Z )", "y", "w", "xz") + [
        ("qed", "mp2and", "k a tr"),
    ],
)

omndaddle2 = mthm(
    "omndaddle2", "mul__le__of__le__one__of__le",
    "In a right ordered monoid, adding a nonpositive element on the left "
    "of an element below ` Z ` stays below ` Z ` .",
    [("x", MX), ("y", MY), ("w", MW), ("h", "|- ( ph -> X .<_ .0. )"),
     ("k", "|- ( ph -> Y .<_ Z )")],
    "( X .+ Y ) .<_ Z",
    mstart() + mcl("xy", "X", "Y", "x", "y") + [
        ("a", "omndaddle", "b l p z m y x h",
         "|- ( ph -> ( X .+ Y ) .<_ Y )"),
    ] + mtr("tr", "( X .+ Y )", "Y", "Z", "xy", "y", "w") + [
        ("qed", "mp2and", "a k tr"),
    ],
)

omndaddge0 = mthm(
    "omndaddge0", "Right.add__nonneg",
    "In a right ordered monoid, the sum of two nonnegative elements is "
    "nonnegative.",
    [("x", MX), ("y", MY), ("h", "|- ( ph -> .0. .<_ X )"),
     ("k", "|- ( ph -> .0. .<_ Y )")],
    ".0. .<_ ( X .+ Y )",
    mstart() + [
        ("qed", "omndleadd2", "b l p z m x zb y h k"),
    ],
)

omndaddle0 = mthm(
    "omndaddle0", "Right.mul__le__one",
    "In a right ordered monoid, the sum of two nonpositive elements is "
    "nonpositive.",
    [("x", MX), ("y", MY), ("h", "|- ( ph -> X .<_ .0. )"),
     ("k", "|- ( ph -> Y .<_ .0. )")],
    "( X .+ Y ) .<_ .0.",
    mstart() + [
        ("qed", "omndaddle2", "b l p z m x y zb h k"),
    ],
)


def gthm(label, lean, module, text, hyps, ante, concl, steps):
    """Packs one closed ordered group theorem."""
    names = {"b": GB, "l": GL, "s": GS, "p": GP, "m": GM, "i": GI,
             "z": GZ}
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, names[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def gstart(ante):
    """Returns the steps splitting the antecedent of a group theorem."""
    if ante == A3:
        out = [
            ("g", "simpl", "", f"|- ( {ante} -> G e. oGrp )"),
            ("x", "simpr1", "", f"|- ( {ante} -> X e. B )"),
            ("y", "simpr2", "", f"|- ( {ante} -> Y e. B )"),
            ("z", "simpr3", "", f"|- ( {ante} -> Z e. B )"),
        ]
    elif ante == A2:
        out = [
            ("g", "simp1", "", f"|- ( {ante} -> G e. oGrp )"),
            ("x", "simp2", "", f"|- ( {ante} -> X e. B )"),
            ("y", "simp3", "", f"|- ( {ante} -> Y e. B )"),
        ]
    else:
        out = [
            ("g", "simpl", "", f"|- ( {ante} -> G e. oGrp )"),
            ("x", "simpr", "", f"|- ( {ante} -> X e. B )"),
        ]
    return out + [
        ("ogg", "ogrpgrp", "", "|- ( G e. oGrp -> G e. Grp )"),
        ("gr", "syl", "g ogg"),
    ]


def scl(name, a, b, fa, fb):
    """Returns closure steps of a group difference."""
    return [
        (name + "i", "grpsubcl", "b m", f"|- ( ( G e. Grp /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} .- {b} ) e. B )"),
        (name, "syl3anc", f"gr {fa} {fb} {name}i"),
    ]


def pcl(name, a, b, fa, fb, plus=".+"):
    """Returns closure steps of a group sum."""
    return [
        (name + "i", "grpcl", "b p", f"|- ( ( G e. Grp /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} {plus} {b} ) e. B )"),
        (name, "syl3anc", f"gr {fa} {fb} {name}i"),
    ]


def npcan(name, a, b, fa, fb):
    """Returns steps of ( ( a - b ) + b ) = a with the plus spelled out."""
    return [
        (name + "i", "grpnpcan", "b pp m", f"|- ( ( G e. Grp /\\ {a} e. B "
         f"/\\ {b} e. B ) -> ( ( {a} .- {b} ) {PL} {b} ) = {a} )"),
        (name, "syl3anc", f"gr {fa} {fb} {name}i"),
    ]


def npcanp(name, a, b, fa, fb):
    """Returns steps of ( ( a - b ) + b ) = a with a plus variable."""
    return [
        (name + "i", "grpnpcan", "b p m", f"|- ( ( G e. Grp /\\ {a} e. B "
         f"/\\ {b} e. B ) -> ( ( {a} .- {b} ) .+ {b} ) = {a} )"),
        (name, "syl3anc", f"gr {fa} {fb} {name}i"),
    ]


def tlt(name, a, b, fa, fb):
    """Returns steps of ( a <_ b <-> -. b < a ) in the toset of G."""
    return [
        (name + "i", "tltnle", "b l se", f"|- ( ( G e. Toset /\\ {b} e. B "
         f"/\\ {a} e. B ) -> ( {b} {LT} {a} <-> -. {a} .<_ {b} ) )"),
        (name + "n", "syl3anc", f"t {fb} {fa} {name}i"),
        (name, "con2bid", f"{name}n"),
    ]


ogrpaddlebi = gthm(
    "ogrpaddlebi", "mul__le__mul__iff__right", MMON,
    "In a right ordered group, adding an element on the right preserves "
    "and reflects the ordering.  Compare ~ ogrpaddltbi .",
    "blp", A3, "( X .<_ Y <-> ( X .+ Z ) .<_ ( Y .+ Z ) )",
    gstart(A3) + pcl("xz", "X", "Z", "x", "z") +
    pcl("yz", "Y", "Z", "y", "z") + [
        ("io", "isogrp", "",
         "|- ( G e. oGrp <-> ( G e. Grp /\\ G e. oMnd ) )"),
        ("om", "simprbi", "io"),
        ("ot", "omndtos", "", "|- ( G e. oMnd -> G e. Toset )"),
        ("t1", "syl", "g om"),
        ("t", "syl", "t1 ot"),
        ("se", "eqid", "", f"|- {LT} = {LT}"),
        ("li", "ogrpaddltbi", "b se p", f"|- ( ( G e. oGrp /\\ ( Y e. B "
         f"/\\ X e. B /\\ Z e. B ) ) -> ( Y {LT} X <-> ( Y .+ Z ) {LT} "
         f"( X .+ Z ) ) )"),
        ("lt", "syl13anc", "g y x z li"),
        ("n", "notbid", "lt"),
    ] + tlt("c1", "X", "Y", "x", "y") +
    tlt("c2", "( X .+ Z )", "( Y .+ Z )", "xz", "yz") + [
        ("e", "bitrd", "c1 n"),
        ("qed", "bitr4d", "e c2"),
    ],
)


def subbi(label, lean, text, rel, hyps, base):
    """Builds the subtraction version of an addition equivalence."""
    xs, ys = "( X .- Z )", "( Y .- Z )"
    return gthm(
        label, lean, MGRP, text, hyps, A3,
        f"( X {rel} Y <-> {xs} {rel} {ys} )",
        gstart(A3) + scl("xs", "X", "Z", "x", "z") +
        scl("ys", "Y", "Z", "y", "z") + [
            ("pp", "eqid", "", f"|- {PL} = {PL}"),
            ("ai", base, f"b {hyps[1]} pp", f"|- ( ( G e. oGrp /\\ ( {xs} "
             f"e. B /\\ {ys} e. B /\\ Z e. B ) ) -> ( {xs} {rel} {ys} <-> "
             f"( {xs} {PL} Z ) {rel} ( {ys} {PL} Z ) ) )"),
            ("a", "syl13anc", "g xs ys z ai"),
        ] + npcan("n1", "X", "Z", "x", "z") +
        npcan("n2", "Y", "Z", "y", "z") + [
            ("c", "breq12d", "n1 n2", f"|- ( {A3} -> ( ( {xs} {PL} Z ) "
             f"{rel} ( {ys} {PL} Z ) <-> X {rel} Y ) )"),
            ("e", "bitrd", "a c"),
            ("qed", "bicomd", "e"),
        ],
    )


ogrpsubbi = subbi(
    "ogrpsubbi", "div__le__div__iff__right",
    "In a right ordered group, subtracting an element preserves and "
    "reflects the ordering.  Biconditional version of ~ ogrpsub .",
    ".<_", "blm", "ogrpaddlebi",
)

ogrpsubltbi = subbi(
    "ogrpsubltbi", "div__lt__div__iff__right",
    "In a right ordered group, subtracting an element preserves and "
    "reflects the strict ordering.  Biconditional version of ~ ogrpsublt .",
    ".<", "bsm", "ogrpaddltbi",
)


def signsub(label, lean, text, rel, hyps, base, zero_left):
    """Builds a comparison of a difference with zero."""
    yy = "( Y .- Y )"
    if zero_left:
        concl = f"( .0. {rel} ( X .- Y ) <-> Y {rel} X )"
        inst = (f"( Y {rel} X <-> {yy} {rel} ( X .- Y ) )",
                "( Y e. B /\\ X e. B /\\ Y e. B )", "g y x y")
        bq = ("breq1d", f"|- ( {A2} -> ( {yy} {rel} ( X .- Y ) <-> "
              f".0. {rel} ( X .- Y ) ) )")
    else:
        concl = f"( ( X .- Y ) {rel} .0. <-> X {rel} Y )"
        inst = (f"( X {rel} Y <-> ( X .- Y ) {rel} {yy} )",
                "( X e. B /\\ Y e. B /\\ Y e. B )", "g x y y")
        bq = ("breq2d", f"|- ( {A2} -> ( ( X .- Y ) {rel} {yy} <-> "
              f"( X .- Y ) {rel} .0. ) )")
    return gthm(
        label, lean, MGRP, text, hyps, A2, concl,
        gstart(A2) + [
            ("si", base, f"b {hyps[1]} m",
             f"|- ( ( G e. oGrp /\\ {inst[1]} ) -> {inst[0]} )"),
            ("s", "syl13anc", f"{inst[2]} si"),
            ("ii", "grpsubid", "b z m",
             f"|- ( ( G e. Grp /\\ Y e. B ) -> {yy} = .0. )"),
            ("i", "syl2anc", "gr y ii"),
            ("bq", bq[0], "i", bq[1]),
            ("e", "bitrd", "s bq"),
            ("qed", "bicomd", "e"),
        ],
    )


ogrpsubge0 = signsub(
    "ogrpsubge0", "sub__nonneg",
    "In a right ordered group, a difference is nonnegative iff the "
    "subtrahend is below the minuend.",
    ".<_", "blzm", "ogrpsubbi", True,
)

ogrpsuble0 = signsub(
    "ogrpsuble0", "sub__nonpos",
    "In a right ordered group, a difference is nonpositive iff the "
    "minuend is below the subtrahend.",
    ".<_", "blzm", "ogrpsubbi", False,
)

ogrpsubgt0 = signsub(
    "ogrpsubgt0", "sub__pos",
    "In a right ordered group, a difference is positive iff the "
    "subtrahend is strictly below the minuend.",
    ".<", "bszm", "ogrpsubltbi", True,
)

ogrpsublt0 = signsub(
    "ogrpsublt0", "sub__neg",
    "In a right ordered group, a difference is negative iff the "
    "minuend is strictly below the subtrahend.",
    ".<", "bszm", "ogrpsubltbi", False,
)


def lesub(label, lean, text, rel, hyps, base):
    """Builds ( X rel ( Z - Y ) <-> ( X + Y ) rel Z )."""
    zy = "( Z .- Y )"
    return gthm(
        label, lean, MGRP, text, hyps, A3,
        f"( X {rel} {zy} <-> ( X .+ Y ) {rel} Z )",
        gstart(A3) + scl("zy", "Z", "Y", "z", "y") + [
            ("ai", base, f"b {hyps[1]} p", f"|- ( ( G e. oGrp /\\ ( X e. B "
             f"/\\ {zy} e. B /\\ Y e. B ) ) -> ( X {rel} {zy} <-> "
             f"( X .+ Y ) {rel} ( {zy} .+ Y ) ) )"),
            ("a", "syl13anc", "g x zy y ai"),
        ] + npcanp("n", "Z", "Y", "z", "y") + [
            ("c", "breq2d", "n", f"|- ( {A3} -> ( ( X .+ Y ) {rel} "
             f"( {zy} .+ Y ) <-> ( X .+ Y ) {rel} Z ) )"),
            ("qed", "bitrd", "a c"),
        ],
    )


def sublea(label, lean, text, rel, hyps, base):
    """Builds ( ( X - Z ) rel Y <-> X rel ( Y + Z ) )."""
    xz = "( X .- Z )"
    return gthm(
        label, lean, MGRP, text, hyps, A3,
        f"( {xz} {rel} Y <-> X {rel} ( Y .+ Z ) )",
        gstart(A3) + scl("xz", "X", "Z", "x", "z") + [
            ("ai", base, f"b {hyps[1]} p", f"|- ( ( G e. oGrp /\\ ( {xz} "
             f"e. B /\\ Y e. B /\\ Z e. B ) ) -> ( {xz} {rel} Y <-> "
             f"( {xz} .+ Z ) {rel} ( Y .+ Z ) ) )"),
            ("a", "syl13anc", "g xz y z ai"),
        ] + npcanp("n", "X", "Z", "x", "z") + [
            ("c", "breq1d", "n", f"|- ( {A3} -> ( ( {xz} .+ Z ) {rel} "
             f"( Y .+ Z ) <-> X {rel} ( Y .+ Z ) ) )"),
            ("qed", "bitrd", "a c"),
        ],
    )


ogrplesub = lesub(
    "ogrplesub", "le__div__iff__mul__le",
    "In a right ordered group, an element is below a difference iff its "
    "sum with the subtrahend is below the minuend.",
    ".<_", "blpm", "ogrpaddlebi",
)

ogrpltsub = lesub(
    "ogrpltsub", "lt__div__iff__mul__lt",
    "In a right ordered group, an element is strictly below a difference "
    "iff its sum with the subtrahend is strictly below the minuend.",
    ".<", "bspm", "ogrpaddltbi",
)

ogrpsubleadd = sublea(
    "ogrpsubleadd", "div__le__iff__le__mul",
    "In a right ordered group, a difference is below an element iff the "
    "minuend is below the sum of that element and the subtrahend.",
    ".<_", "blpm", "ogrpaddlebi",
)

ogrpsubltadd = sublea(
    "ogrpsubltadd", "div__lt__iff__lt__mul",
    "In a right ordered group, a difference is strictly below an element "
    "iff the minuend is strictly below the sum of that element and the "
    "subtrahend.",
    ".<", "bspm", "ogrpaddltbi",
)


def invsign(label, lean, text, rel, hyps, base):
    """Builds ( 0 rel ( I ` X ) <-> X rel 0 )."""
    ix = "( I ` X )"
    return gthm(
        label, lean, MGRP, text, hyps, A1,
        f"( .0. {rel} {ix} <-> X {rel} .0. )",
        gstart(A1) + [
            ("ici", "grpinvcl", "b i",
             f"|- ( ( G e. Grp /\\ X e. B ) -> {ix} e. B )"),
            ("ic", "syl2anc", "gr x ici"),
            ("ai", base, f"b {hyps[1]} i z", f"|- ( ( G e. oGrp /\\ {ix} "
             f"e. B ) -> ( .0. {rel} {ix} <-> ( I ` {ix} ) {rel} .0. ) )"),
            ("a", "syl2anc", "g ic ai"),
            ("iii", "grpinvinv", "b i",
             f"|- ( ( G e. Grp /\\ X e. B ) -> ( I ` {ix} ) = X )"),
            ("ii", "syl2anc", "gr x iii"),
            ("c", "breq1d", "ii", f"|- ( {A1} -> ( ( I ` {ix} ) {rel} .0. "
             f"<-> X {rel} .0. ) )"),
            ("qed", "bitrd", "a c"),
        ],
    )


ogrpinvge0 = invsign(
    "ogrpinvge0", "Right.one__le__inv__iff",
    "In a right ordered group, the inverse of an element is nonnegative "
    "iff the element is nonpositive.  Compare ~ ogrpinv0le .",
    ".<_", "bliz", "ogrpinv0le",
)

ogrpinvgt0 = invsign(
    "ogrpinvgt0", "Right.neg__pos__iff",
    "In a right ordered group, the inverse of an element is positive iff "
    "the element is negative.  Compare ~ ogrpinv0lt .",
    ".<", "bsiz", "ogrpinv0lt",
)

ALL = [
    omndleadd, omndaddle, omndleadd2, omndaddle2, omndaddge0, omndaddle0,
    ogrpaddlebi, ogrpsubbi, ogrpsubltbi, ogrpsubge0, ogrpsuble0,
    ogrpsubgt0, ogrpsublt0, ogrplesub, ogrpltsub, ogrpsubleadd,
    ogrpsubltadd, ogrpinvge0, ogrpinvgt0,
]
