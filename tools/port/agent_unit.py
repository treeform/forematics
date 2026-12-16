"""Identities for ring units, the ring inverse and ring division, from Mathlib."""
AUTHOR = "opus"
UDEFS = "Mathlib.Algebra.Group.Units.Defs"
UBASIC = "Mathlib.Algebra.Group.Units.Basic"
RUNITS = "Mathlib.Algebra.Ring.Units"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "t": "|- .x. = ( .r ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "u": "|- U = ( Unit ` R )",
    "i": "|- I = ( invr ` R )",
    "d": "|- ./ = ( /r ` R )",
    "n": "|- N = ( invg ` R )",
    "m": "|- .- = ( -g ` R )",
    "r": "|- ( ph -> R e. Ring )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "z": "|- ( ph -> Z e. B )",
    "xu": "|- ( ph -> X e. U )",
    "yu": "|- ( ph -> Y e. U )",
    "zu": "|- ( ph -> Z e. U )",
}

# Internal stand-ins for symbols that do not occur in a statement.
T = "( .r ` R )"
J = "( invr ` R )"
ONE = "( 1r ` R )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem in deduction form."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


def inb(v, h, u="u"):
    """Derives ` v e. B ` from ` v e. U `."""
    return [
        (f"{v}b0", "unitcl", f"b {u}", f"|- ( {v} e. U -> {v} e. B )"),
        (f"{v}b", "syl", f"{h} {v}b0"),
    ]


def invb(v, h, inv="I", u="u", i="i"):
    """Derives that the inverse of the unit ` v ` is in the base set."""
    return [
        (f"{v}i0", "ringinvcl", f"{u} {i} b",
         f"|- ( ( R e. Ring /\\ {v} e. U ) -> ( {inv} ` {v} ) e. B )"),
        (f"{v}i", "syl2anc", f"r {h} {v}i0"),
    ]


def inv_unit(v, h, inv="I", u="u", i="i"):
    """Derives that the inverse of the unit ` v ` is a unit."""
    return [
        (f"{v}iu0", "unitinvcl", f"{u} {i}",
         f"|- ( ( R e. Ring /\\ {v} e. U ) -> ( {inv} ` {v} ) e. U )"),
        (f"{v}iu", "syl2anc", f"r {h} {v}iu0"),
    ]


def linv(v, h, mul=".x.", one=".1."):
    """Left inverse law for the unit ` v `."""
    return [
        (f"{v}l0", "unitlinv", "u i t o",
         f"|- ( ( R e. Ring /\\ {v} e. U ) -> "
         f"( ( I ` {v} ) {mul} {v} ) = {one} )"),
        (f"{v}l", "syl2anc", f"r {h} {v}l0"),
    ]


def rinv(v, h, mul=".x.", one=".1."):
    """Right inverse law for the unit ` v `."""
    return [
        (f"{v}r0", "unitrinv", "u i t o",
         f"|- ( ( R e. Ring /\\ {v} e. U ) -> "
         f"( {v} {mul} ( I ` {v} ) ) = {one} )"),
        (f"{v}r", "syl2anc", f"r {h} {v}r0"),
    ]


def dvrval(name, a, ha, v, hv, mul=".x.", inv="I", t="t", i="i"):
    """Unfolds ` ( a ./ v ) ` for a unit ` v `."""
    return name, [
        (name + "0", "dvrval", f"b {t} u {i} d",
         f"|- ( ( {a} e. B /\\ {v} e. U ) -> "
         f"( {a} ./ {v} ) = ( {a} {mul} ( {inv} ` {v} ) ) )"),
        (name, "syl2anc", f"{ha} {hv} {name}0"),
    ]


unitasscan1 = thm(
    "unitasscan1", "Units.mul__inv__cancel__left", UDEFS,
    "Cancel a unit against its inverse on the left of a product.  "
    "Compare ~ grpasscan1 .",
    "b t u i r xu y", "( X .x. ( ( I ` X ) .x. Y ) ) = Y",
    eqid("o", ONE) + inb("X", "xu") + invb("X", "xu")
    + rinv("X", "xu", one=ONE) + [
        ("a", "ringassd", "b t r Xb Xi y"),
        ("c", "oveq1d", "Xr",
         f"|- ( ph -> ( ( X .x. ( I ` X ) ) .x. Y ) = ( {ONE} .x. Y ) )"),
        ("l", "ringlidmd", "b t o r y"),
        ("e", "eqtrd", "c l"),
        ("qed", "eqtr3d", "a e"),
    ],
)

unitasscan2 = thm(
    "unitasscan2", "Units.inv__mul__cancel__right", UBASIC,
    "Cancel the inverse of a unit against the unit on the right of a "
    "product.  Compare ~ grpasscan2 and ~ dvrcan1 .",
    "b t u i r xu y", "( ( Y .x. ( I ` X ) ) .x. X ) = Y",
    eqid("o", ONE) + inb("X", "xu") + invb("X", "xu")
    + linv("X", "xu", one=ONE) + [
        ("a", "ringassd", "b t r y Xi Xb"),
        ("c", "oveq2d", "Xl",
         f"|- ( ph -> ( Y .x. ( ( I ` X ) .x. X ) ) = ( Y .x. {ONE} ) )"),
        ("l", "ringridmd", "b t o r y"),
        ("qed", "3eqtrd", "a c l"),
    ],
)

unitasscan3 = thm(
    "unitasscan3", "Units.inv__mul__cancel__left", UDEFS,
    "Cancel the inverse of a unit against the unit on the left of a "
    "product.",
    "b t u i r xu y", "( ( I ` X ) .x. ( X .x. Y ) ) = Y",
    eqid("o", ONE) + inb("X", "xu") + invb("X", "xu")
    + linv("X", "xu", one=ONE) + [
        ("a", "ringassd", "b t r Xi Xb y"),
        ("c", "oveq1d", "Xl",
         f"|- ( ph -> ( ( ( I ` X ) .x. X ) .x. Y ) = ( {ONE} .x. Y ) )"),
        ("l", "ringlidmd", "b t o r y"),
        ("e", "eqtrd", "c l"),
        ("qed", "eqtr3d", "a e"),
    ],
)

unitasscan4 = thm(
    "unitasscan4", "Units.mul__inv__cancel__right", UBASIC,
    "Cancel a unit against its inverse on the right of a product.  "
    "Compare ~ dvrcan3 .",
    "b t u i r xu y", "( ( Y .x. X ) .x. ( I ` X ) ) = Y",
    eqid("o", ONE) + inb("X", "xu") + invb("X", "xu")
    + rinv("X", "xu", one=ONE) + [
        ("a", "ringassd", "b t r y Xb Xi"),
        ("c", "oveq2d", "Xr",
         f"|- ( ph -> ( Y .x. ( X .x. ( I ` X ) ) ) = ( Y .x. {ONE} ) )"),
        ("l", "ringridmd", "b t o r y"),
        ("qed", "3eqtrd", "a c l"),
    ],
)

ICS = "( ( invr ` R ) ` X )"

unitlcan = thm(
    "unitlcan", "Units.mul__right__inj", UBASIC,
    "Left cancellation of a unit in a ring.  Compare ~ domnlcanb .",
    "b t u r xu y z", "( ( X .x. Y ) = ( X .x. Z ) <-> Y = Z )",
    eqid("i", J) + [
        ("f", "oveq2", "",
         f"|- ( ( X .x. Y ) = ( X .x. Z ) -> ( {ICS} .x. ( X .x. Y ) ) "
         f"= ( {ICS} .x. ( X .x. Z ) ) )"),
        ("fa", "a1i", "f",
         f"|- ( ph -> ( ( X .x. Y ) = ( X .x. Z ) -> "
         f"( {ICS} .x. ( X .x. Y ) ) = ( {ICS} .x. ( X .x. Z ) ) ) )"),
        ("cy", "unitasscan3", "b t u i r xu y"),
        ("cz", "unitasscan3", "b t u i r xu z"),
        ("e", "eqeq12d", "cy cz"),
        ("fw", "sylibd", "fa e"),
        ("g", "oveq2", "", "|- ( Y = Z -> ( X .x. Y ) = ( X .x. Z ) )"),
        ("ga", "a1i", "g",
         "|- ( ph -> ( Y = Z -> ( X .x. Y ) = ( X .x. Z ) ) )"),
        ("qed", "impbid", "fw ga"),
    ],
)

unitrcan = thm(
    "unitrcan", "Units.mul__left__inj", UBASIC,
    "Right cancellation of a unit in a ring.  Compare ~ domnrcanb .",
    "b t u r xu y z", "( ( Y .x. X ) = ( Z .x. X ) <-> Y = Z )",
    eqid("i", J) + [
        ("f", "oveq1", "",
         f"|- ( ( Y .x. X ) = ( Z .x. X ) -> ( ( Y .x. X ) .x. {ICS} ) "
         f"= ( ( Z .x. X ) .x. {ICS} ) )"),
        ("fa", "a1i", "f",
         f"|- ( ph -> ( ( Y .x. X ) = ( Z .x. X ) -> "
         f"( ( Y .x. X ) .x. {ICS} ) = ( ( Z .x. X ) .x. {ICS} ) ) )"),
        ("cy", "unitasscan4", "b t u i r xu y"),
        ("cz", "unitasscan4", "b t u i r xu z"),
        ("e", "eqeq12d", "cy cz"),
        ("fw", "sylibd", "fa e"),
        ("g", "oveq1", "", "|- ( Y = Z -> ( Y .x. X ) = ( Z .x. X ) )"),
        ("ga", "a1i", "g",
         "|- ( ph -> ( Y = Z -> ( Y .x. X ) = ( Z .x. X ) ) )"),
        ("qed", "impbid", "fw ga"),
    ],
)

unitinvmuleq = thm(
    "unitinvmuleq", "Units.inv__mul__eq__iff__eq__mul", UDEFS,
    "Move the inverse of a unit across an equation, on the left.",
    "b t u i r xu y z",
    "( ( ( I ` X ) .x. Y ) = Z <-> Y = ( X .x. Z ) )",
    invb("X", "xu") + [
        ("iy", "ringcld", "b t r Xi y"),
        ("lc", "unitlcan", "b t u r xu iy z"),
        ("c", "unitasscan1", "b t u i r xu y"),
        ("e", "eqeq1d", "c",
         "|- ( ph -> ( ( X .x. ( ( I ` X ) .x. Y ) ) = ( X .x. Z ) "
         "<-> Y = ( X .x. Z ) ) )"),
        ("qed", "bitr3d", "lc e"),
    ],
)

unitmulinveq = thm(
    "unitmulinveq", "Units.mul__inv__eq__iff__eq__mul", UBASIC,
    "Move the inverse of a unit across an equation, on the right.",
    "b t u i r xu y z",
    "( ( Y .x. ( I ` X ) ) = Z <-> Y = ( Z .x. X ) )",
    invb("X", "xu") + [
        ("yi", "ringcld", "b t r y Xi"),
        ("rc", "unitrcan", "b t u r xu yi z"),
        ("c", "unitasscan2", "b t u i r xu y"),
        ("e", "eqeq1d", "c",
         "|- ( ph -> ( ( ( Y .x. ( I ` X ) ) .x. X ) = ( Z .x. X ) "
         "<-> Y = ( Z .x. X ) ) )"),
        ("qed", "bitr3d", "rc e"),
    ],
)

uniteqinvmul = thm(
    "uniteqinvmul", "Units.eq__inv__mul__iff__mul__eq", UBASIC,
    "An element equals the inverse of a unit times another element iff "
    "the unit times the first element is the second.",
    "b t u i r xu y z",
    "( Y = ( ( I ` X ) .x. Z ) <-> ( X .x. Y ) = Z )",
    invb("X", "xu") + [
        ("iz", "ringcld", "b t r Xi z"),
        ("lc", "unitlcan", "b t u r xu y iz"),
        ("c", "unitasscan1", "b t u i r xu z"),
        ("e", "eqeq2d", "c",
         "|- ( ph -> ( ( X .x. Y ) = ( X .x. ( ( I ` X ) .x. Z ) ) "
         "<-> ( X .x. Y ) = Z ) )"),
        ("qed", "bitr3d", "lc e"),
    ],
)

uniteqmulinv = thm(
    "uniteqmulinv", "Units.eq__mul__inv__iff__mul__eq", UBASIC,
    "An element equals another element times the inverse of a unit iff "
    "the first element times the unit is the second.",
    "b t u i r xu y z",
    "( Y = ( Z .x. ( I ` X ) ) <-> ( Y .x. X ) = Z )",
    invb("X", "xu") + [
        ("zi", "ringcld", "b t r z Xi"),
        ("rc", "unitrcan", "b t u r xu y zi"),
        ("c", "unitasscan2", "b t u i r xu z"),
        ("e", "eqeq2d", "c",
         "|- ( ph -> ( ( Y .x. X ) = ( ( Z .x. ( I ` X ) ) .x. X ) "
         "<-> ( Y .x. X ) = Z ) )"),
        ("qed", "bitr3d", "rc e"),
    ],
)

unitinvmuleq1 = thm(
    "unitinvmuleq1", "Units.inv__mul__eq__one", UBASIC,
    "The inverse of a unit times an element is the ring unity iff the "
    "element is the unit.  Compare ~ dvreq1 .",
    "b t o u i r xu y",
    "( ( ( I ` X ) .x. Y ) = .1. <-> X = Y )",
    inb("X", "xu") + [
        ("one", "ringidcld", "b o r"),
        ("a", "unitinvmuleq", "b t u i r xu y one"),
        ("c", "ringridmd", "b t o r Xb"),
        ("e", "eqeq2d", "c",
         "|- ( ph -> ( Y = ( X .x. .1. ) <-> Y = X ) )"),
        ("f", "bitrd", "a e"),
        ("g", "eqcom", "", "|- ( Y = X <-> X = Y )"),
        ("qed", "bitrdi", "f g"),
    ],
)

unitlinveq = thm(
    "unitlinveq", "Units.mul__eq__one__iff__eq__inv", UBASIC,
    "An element is a left inverse of a unit iff it is the inverse of the "
    "unit.",
    "b t o u i r xu y",
    "( ( Y .x. X ) = .1. <-> Y = ( I ` X ) )",
    invb("X", "xu") + [
        ("one", "ringidcld", "b o r"),
        ("a", "uniteqmulinv", "b t u i r xu y one"),
        ("c", "ringlidmd", "b t o r Xi"),
        ("e", "eqeq2d", "c",
         "|- ( ph -> ( Y = ( .1. .x. ( I ` X ) ) <-> Y = ( I ` X ) ) )"),
        ("qed", "bitr3d", "a e"),
    ],
)

unitrinveq = thm(
    "unitrinveq", "Units.mul__eq__one__iff__inv__eq", UBASIC,
    "An element is a right inverse of a unit iff it is the inverse of the "
    "unit.",
    "b t o u i r xu y",
    "( ( X .x. Y ) = .1. <-> ( I ` X ) = Y )",
    invb("X", "xu") + [
        ("one", "ringidcld", "b o r"),
        ("a", "uniteqinvmul", "b t u i r xu y one"),
        ("c", "ringridmd", "b t o r Xi"),
        ("e", "eqeq2d", "c",
         "|- ( ph -> ( Y = ( ( I ` X ) .x. .1. ) <-> Y = ( I ` X ) ) )"),
        ("f", "bitr3d", "a e"),
        ("g", "eqcom", "", "|- ( Y = ( I ` X ) <-> ( I ` X ) = Y )"),
        ("qed", "bitrdi", "f g"),
    ],
)

unitinv11 = thm(
    "unitinv11", "Units.val__inv__inj", UBASIC,
    "The ring inverse is one-to-one on the units.  Compare ~ unitinvinv .",
    "u i r xu yu", "( ( I ` X ) = ( I ` Y ) <-> X = Y )",
    [
        ("f", "fveq2", "",
         "|- ( ( I ` X ) = ( I ` Y ) -> "
         "( I ` ( I ` X ) ) = ( I ` ( I ` Y ) ) )"),
        ("fa", "a1i", "f",
         "|- ( ph -> ( ( I ` X ) = ( I ` Y ) -> "
         "( I ` ( I ` X ) ) = ( I ` ( I ` Y ) ) ) )"),
        ("cx0", "unitinvinv", "u i",
         "|- ( ( R e. Ring /\\ X e. U ) -> ( I ` ( I ` X ) ) = X )"),
        ("cx", "syl2anc", "r xu cx0"),
        ("cy0", "unitinvinv", "u i",
         "|- ( ( R e. Ring /\\ Y e. U ) -> ( I ` ( I ` Y ) ) = Y )"),
        ("cy", "syl2anc", "r yu cy0"),
        ("e", "eqeq12d", "cx cy"),
        ("fw", "sylibd", "fa e"),
        ("g", "fveq2", "", "|- ( X = Y -> ( I ` X ) = ( I ` Y ) )"),
        ("ga", "a1i", "g",
         "|- ( ph -> ( X = Y -> ( I ` X ) = ( I ` Y ) ) )"),
        ("qed", "impbid", "fw ga"),
    ],
)

JZ = "( ( invr ` R ) ` Z )"
nx, dvx = dvrval("dvx", "X", "x", "Z", "zu", mul=T, inv="( invr ` R )")
ny, dvy = dvrval("dvy", "Y", "y", "Z", "zu", mul=T, inv="( invr ` R )")

dvr11 = thm(
    "dvr11", "divp__left__inj", UBASIC,
    "Division by a unit is one-to-one.  ( ~ div11 analog.)",
    "b u d r x y zu", "( ( X ./ Z ) = ( Y ./ Z ) <-> X = Y )",
    eqid("t", T) + eqid("i", J) + dvx + dvy + [
        ("zi0", "unitinvcl", "u i",
         f"|- ( ( R e. Ring /\\ Z e. U ) -> {JZ} e. U )"),
        ("zi", "syl2anc", "r zu zi0"),
        ("e", "eqeq12d", f"{nx} {ny}"),
        ("c", "unitrcan", "b t u r zi x y"),
        ("qed", "bitrd", "e c"),
    ],
)

JY = "( ( invr ` R ) ` Y )"
nxy, dvxy = dvrval("dvxy", "X", "x", "Y", "yu", inv="( invr ` R )")

dvreqmul = thm(
    "dvreqmul", "divp__eq__iff__mul__eq", UBASIC,
    "A quotient by a unit equals an element iff the element times the unit "
    "is the dividend.  Compare ~ dvrcan1 .",
    "b t u d r x yu z", "( ( X ./ Y ) = Z <-> ( Z .x. Y ) = X )",
    eqid("i", J) + dvxy + [
        ("e", "eqeq1d", nxy,
         f"|- ( ph -> ( ( X ./ Y ) = Z <-> ( X .x. {JY} ) = Z ) )"),
        ("c", "unitmulinveq", "b t u i r yu x z"),
        ("f", "bitrd", "e c"),
        ("g", "eqcom", "", "|- ( X = ( Z .x. Y ) <-> ( Z .x. Y ) = X )"),
        ("qed", "bitrdi", "f g"),
    ],
)

dvrinv = thm(
    "dvrinv", "divp__inv", UDEFS,
    "Dividing by the inverse of a unit is multiplying by the unit.",
    "b t u i d r x yu", "( X ./ ( I ` Y ) ) = ( X .x. Y )",
    inv_unit("Y", "yu") + [
        ("dv0", "dvrval", "b t u i d",
         "|- ( ( X e. B /\\ ( I ` Y ) e. U ) -> "
         "( X ./ ( I ` Y ) ) = ( X .x. ( I ` ( I ` Y ) ) ) )"),
        ("dv", "syl2anc", "x Yiu dv0"),
        ("ii0", "unitinvinv", "u i",
         "|- ( ( R e. Ring /\\ Y e. U ) -> ( I ` ( I ` Y ) ) = Y )"),
        ("ii", "syl2anc", "r yu ii0"),
        ("o", "oveq2d", "ii",
         "|- ( ph -> ( X .x. ( I ` ( I ` Y ) ) ) = ( X .x. Y ) )"),
        ("qed", "eqtrd", "dv o"),
    ],
)

V = "( ( X ./ Y ) ./ Z )"

dvrdiv = thm(
    "dvrdiv", "divp__divp__eq__divp__mul", UDEFS,
    "Dividing twice by units is dividing once by their product, in reverse "
    "order.  ( ~ divdiv1 analog.)",
    "b t u d r x yu zu", "( ( X ./ Y ) ./ Z ) = ( X ./ ( Z .x. Y ) )",
    inb("Y", "yu") + inb("Z", "zu") + [
        ("zy0", "unitmulcl", "u t",
         "|- ( ( R e. Ring /\\ Z e. U /\\ Y e. U ) -> ( Z .x. Y ) e. U )"),
        ("zy", "syl3anc", "r zu yu zy0"),
        ("xy0", "dvrcl", "b u d",
         "|- ( ( R e. Ring /\\ X e. B /\\ Y e. U ) -> ( X ./ Y ) e. B )"),
        ("xy", "syl3anc", "r x yu xy0"),
        ("v0", "dvrcl", "b u d",
         f"|- ( ( R e. Ring /\\ ( X ./ Y ) e. B /\\ Z e. U ) -> {V} e. B )"),
        ("v", "syl3anc", "r xy zu v0"),
        ("a", "ringassd", "b t r v Zb Yb"),
        ("c10", "dvrcan1", "b u d t",
         f"|- ( ( R e. Ring /\\ ( X ./ Y ) e. B /\\ Z e. U ) -> "
         f"( {V} .x. Z ) = ( X ./ Y ) )"),
        ("c1", "syl3anc", "r xy zu c10"),
        ("c2", "oveq1d", "c1",
         f"|- ( ph -> ( ( {V} .x. Z ) .x. Y ) = ( ( X ./ Y ) .x. Y ) )"),
        ("c30", "dvrcan1", "b u d t",
         "|- ( ( R e. Ring /\\ X e. B /\\ Y e. U ) -> "
         "( ( X ./ Y ) .x. Y ) = X )"),
        ("c3", "syl3anc", "r x yu c30"),
        ("e", "eqtrd", "c2 c3"),
        ("g", "eqtr3d", "a e"),
        ("f", "dvreqmul", "b t u d r x zy v"),
        ("h", "mpbird", "g f"),
        ("qed", "eqcomd", "h"),
    ],
)

ndx, dvnx = dvrval("dvn", "( N ` X )", "nx", "Y", "yu", mul=T,
                   inv="( invr ` R )")
ndx2, dvx2 = dvrval("dvx", "X", "x", "Y", "yu", mul=T, inv="( invr ` R )")

dvrneg = thm(
    "dvrneg", "Units.neg__divp", RUNITS,
    "Negation commutes with division by a unit.",
    "b u d n r x yu", "( N ` ( X ./ Y ) ) = ( ( N ` X ) ./ Y )",
    eqid("t", T) + eqid("i", J) + [
        ("g", "ringgrpd", "r"),
        ("nx", "grpinvcld", "b n g x"),
    ] + dvnx + dvx2 + invb("Y", "yu", inv="( invr ` R )") + [
        ("mn", "ringmneg1", "b t n r x Yi"),
        ("f", "fveq2d", ndx2,
         f"|- ( ph -> ( N ` ( X ./ Y ) ) = ( N ` ( X {T} {JY} ) ) )"),
        ("e", "eqtrd", f"{ndx} mn"),
        ("qed", "eqtr4d", "f e"),
    ],
)

sxz, dsx = dvrval("dvx", "X", "x", "Z", "zu", mul=T, inv="( invr ` R )")
syz, dsy = dvrval("dvy", "Y", "y", "Z", "zu", mul=T, inv="( invr ` R )")
smz, dsm = dvrval("dvs", "( X .- Y )", "xy", "Z", "zu", mul=T,
                  inv="( invr ` R )")

dvrsubdir = thm(
    "dvrsubdir", "Units.divp__sub__divp__same", RUNITS,
    "Distributive law for division of a difference by a unit.  Compare "
    "~ dvrdir .",
    "b u d m r x y zu",
    "( ( X .- Y ) ./ Z ) = ( ( X ./ Z ) .- ( Y ./ Z ) )",
    eqid("t", T) + eqid("i", J) + [
        ("g", "ringgrpd", "r"),
        ("xy", "grpsubcld", "b m g x y"),
    ] + dsm + dsx + dsy + invb("Z", "zu", inv="( invr ` R )") + [
        ("s", "ringsubdir", "b t m r x y Zi"),
        ("o", "oveq12d", f"{sxz} {syz}",
         f"|- ( ph -> ( ( X ./ Z ) .- ( Y ./ Z ) ) = "
         f"( ( X {T} {JZ} ) .- ( Y {T} {JZ} ) ) )"),
        ("e", "eqtrd", f"{smz} s"),
        ("qed", "eqtr4d", "e o"),
    ],
)

ALL = [
    unitasscan1, unitasscan2, unitasscan3, unitasscan4, unitlcan, unitrcan,
    unitinvmuleq, unitmulinveq, uniteqinvmul, uniteqmulinv, unitinvmuleq1,
    unitlinveq, unitrinveq, unitinv11, dvr11, dvreqmul, dvrinv, dvrdiv,
    dvrneg, dvrsubdir,
]
