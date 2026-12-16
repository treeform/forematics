"""Division mixed with addition, subtraction and negation, from Mathlib."""
AUTHOR = "opus"
FIELD = "Mathlib.Algebra.Field.Basic"
RBASIC = "Mathlib.Algebra.Ring.Basic"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "0": "|- .0. = ( 0g ` R )",
    "t": "|- .x. = ( .r ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "u": "|- U = ( Unit ` R )",
    "p": "|- .+ = ( +g ` R )",
    "m": "|- .- = ( -g ` R )",
    "n": "|- N = ( invg ` R )",
    "i": "|- I = ( invr ` R )",
    "d": "|- ./ = ( /r ` R )",
    "r": "|- ( ph -> R e. Ring )",
    "dr": "|- ( ph -> R e. DivRing )",
    "f": "|- ( ph -> R e. Field )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "z": "|- ( ph -> Z e. B )",
    "x0": "|- ( ph -> X =/= .0. )",
    "y0": "|- ( ph -> Y =/= .0. )",
    "z0": "|- ( ph -> Z =/= .0. )",
    "xu": "|- ( ph -> X e. U )",
    "yu": "|- ( ph -> Y e. U )",
}

# Internal stand-ins for symbols that do not occur in a statement.
UN = "( Unit ` R )"
T = "( .r ` R )"
J = "( invr ` R )"
NG = "( invg ` R )"
DV = "( /r ` R )"
ONE = "( 1r ` R )"


def lean(name):
    """Writes a Lean name in set.mm comment markup."""
    return name.replace("_", "__").replace("₀", "<HTML>&#8320;</HTML>")


def thm(label, name, module, text, hyps, concl, steps):
    """Packs one theorem in deduction form."""
    return dict(
        label=label, lean=lean(name), module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


def inb(v, h, u="U"):
    """Derives ` v e. B ` from ` v e. U ` as step ` vb `."""
    return [
        (f"{v}b0", "unitcl", "b u", f"|- ( {v} e. {u} -> {v} e. B )"),
        (f"{v}b", "syl", f"{h} {v}b0"),
    ]


def dvid(v, hu, u="U", dv="./", one=".1."):
    """Proves ` ( v ./ v ) = .1. ` as step ` vid `."""
    return [
        (f"{v}id0", "dvrid", "u d o",
         f"|- ( ( R e. Ring /\\ {v} e. {u} ) -> ( {v} {dv} {v} ) = {one} )"),
        (f"{v}id", "syl2anc", f"r {hu} {v}id0"),
    ]


def invb(v, hu, inv="I", u="U"):
    """Proves ` ( I ` v ) e. B ` as step ` vi `."""
    return [
        (f"{v}i0", "ringinvcl", "u i b",
         f"|- ( ( R e. Ring /\\ {v} e. {u} ) -> ( {inv} ` {v} ) e. B )"),
        (f"{v}i", "syl2anc", f"r {hu} {v}i0"),
    ]


def inv1dv(v, hu, inv=J, dv="./", one=".1.", u="U"):
    """Proves ` ( I ` v ) = ( .1. ./ v ) ` as step ` vq `."""
    return [
        (f"{v}q0", "ringinvdv", "b u d o i",
         f"|- ( ( R e. Ring /\\ {v} e. {u} ) -> "
         f"( {inv} ` {v} ) = ( {one} {dv} {v} ) )"),
        (f"{v}q", "syl2anc", f"r {hu} {v}q0"),
    ]


def drunit(v, hb, hn, rd="dr"):
    """Derives that the nonzero element ` v ` of a division ring is a unit."""
    return [
        (f"{v}u0", "drngunit", "b u 0",
         f"|- ( R e. DivRing -> ( {v} e. {UN} <-> "
         f"( {v} e. B /\\ {v} =/= .0. ) ) )"),
        (f"{v}u1", "syl", f"{rd} {v}u0"),
        (f"{v}u2", "jca", f"{hb} {hn}"),
        (f"{v}u", "mpbird", f"{v}u2 {v}u1"),
    ]


def fbase():
    """Supplies the unit group, a division ring, a ring and a commutative
    ring from a field."""
    return eqid("u", UN) + [
        ("dr", "flddrngd", "f"), ("r", "drngringd", "dr"),
        ("cr", "fldcrngd", "f"),
    ]


# Rings with a unit divisor.

dvraddidl = thm(
    "dvraddidl", "same_add_div", FIELD,
    "A unit plus an element, divided by the unit, is the ring unity plus "
    "the quotient.  Mathlib states it for a nonzero element of a division "
    "semiring.  Compare ~ dvrdir .",
    "b u p o d r x yu", "( ( Y .+ X ) ./ Y ) = ( .1. .+ ( X ./ Y ) )",
    inb("Y", "yu") + [
        ("a0", "dvrdir", "b u p d",
         "|- ( ( R e. Ring /\\ ( Y e. B /\\ X e. B /\\ Y e. U ) ) -> "
         "( ( Y .+ X ) ./ Y ) = ( ( Y ./ Y ) .+ ( X ./ Y ) ) )"),
        ("a", "syl13anc", "r Yb x yu a0"),
    ] + dvid("Y", "yu") + [
        ("e", "oveq1d", "Yid",
         "|- ( ph -> ( ( Y ./ Y ) .+ ( X ./ Y ) ) = "
         "( .1. .+ ( X ./ Y ) ) )"),
        ("qed", "eqtrd", "a e"),
    ],
)

dvraddidr = thm(
    "dvraddidr", "div_add_same", FIELD,
    "An element plus a unit, divided by the unit, is the quotient plus the "
    "ring unity.  Mathlib states it for a nonzero element of a division "
    "semiring.  Compare ~ dvrdir .",
    "b u p o d r x yu", "( ( X .+ Y ) ./ Y ) = ( ( X ./ Y ) .+ .1. )",
    inb("Y", "yu") + [
        ("a0", "dvrdir", "b u p d",
         "|- ( ( R e. Ring /\\ ( X e. B /\\ Y e. B /\\ Y e. U ) ) -> "
         "( ( X .+ Y ) ./ Y ) = ( ( X ./ Y ) .+ ( Y ./ Y ) ) )"),
        ("a", "syl13anc", "r x Yb yu a0"),
    ] + dvid("Y", "yu") + [
        ("e", "oveq2d", "Yid",
         "|- ( ph -> ( ( X ./ Y ) .+ ( Y ./ Y ) ) = "
         "( ( X ./ Y ) .+ .1. ) )"),
        ("qed", "eqtrd", "a e"),
    ],
)

dvrsubidl = thm(
    "dvrsubidl", "same_sub_div", FIELD,
    "A unit minus an element, divided by the unit, is the ring unity minus "
    "the quotient.  Mathlib states it for a nonzero element of a division "
    "ring.  Compare ~ dvrsubdir .",
    "b u m o d r x yu", "( ( Y .- X ) ./ Y ) = ( .1. .- ( X ./ Y ) )",
    inb("Y", "yu") + [
        ("a", "dvrsubdir", "b u d m r Yb x yu"),
    ] + dvid("Y", "yu") + [
        ("e", "oveq1d", "Yid",
         "|- ( ph -> ( ( Y ./ Y ) .- ( X ./ Y ) ) = "
         "( .1. .- ( X ./ Y ) ) )"),
        ("qed", "eqtrd", "a e"),
    ],
)

dvrsubidr = thm(
    "dvrsubidr", "div_sub_same", FIELD,
    "An element minus a unit, divided by the unit, is the quotient minus "
    "the ring unity.  Mathlib states it for a nonzero element of a division "
    "ring.  Compare ~ dvrsubdir .",
    "b u m o d r x yu", "( ( X .- Y ) ./ Y ) = ( ( X ./ Y ) .- .1. )",
    inb("Y", "yu") + [
        ("a", "dvrsubdir", "b u d m r x Yb yu"),
    ] + dvid("Y", "yu") + [
        ("e", "oveq2d", "Yid",
         "|- ( ph -> ( ( X ./ Y ) .- ( Y ./ Y ) ) = "
         "( ( X ./ Y ) .- .1. ) )"),
        ("qed", "eqtrd", "a e"),
    ],
)

unitinvadd = thm(
    "unitinvadd", "inv_add_inv'", FIELD,
    "The sum of the inverses of two units of a ring, written without "
    "commutativity.  Mathlib states it for nonzero elements of a division "
    "semiring.  Compare ~ unitinvsub .",
    "b p t u i r xu yu",
    "( ( I ` X ) .+ ( I ` Y ) ) = "
    "( ( ( I ` X ) .x. ( X .+ Y ) ) .x. ( I ` Y ) )",
    eqid("o", ONE) + inb("X", "xu") + inb("Y", "yu")
    + invb("X", "xu") + invb("Y", "yu") + [
        ("one", "ringidcld", "b o r"),
        ("xy", "ringcld", "b t r Xi Yb"),
        ("a1", "ringdid", "b p t r Xi Xb Yb"),
        ("l0", "unitlinv", "u i t o",
         f"|- ( ( R e. Ring /\\ X e. U ) -> "
         f"( ( I ` X ) .x. X ) = {ONE} )"),
        ("l", "syl2anc", "r xu l0"),
        ("a2", "oveq1d", "l",
         f"|- ( ph -> ( ( ( I ` X ) .x. X ) .+ ( ( I ` X ) .x. Y ) ) = "
         f"( {ONE} .+ ( ( I ` X ) .x. Y ) ) )"),
        ("a3", "eqtrd", "a1 a2"),
        ("a4", "oveq1d", "a3",
         "|- ( ph -> ( ( ( I ` X ) .x. ( X .+ Y ) ) .x. ( I ` Y ) ) = "
         f"( ( {ONE} .+ ( ( I ` X ) .x. Y ) ) .x. ( I ` Y ) ) )"),
        ("a5", "ringdird", "b p t r one xy Yi"),
        ("c1", "ringlidmd", "b t o r Yi"),
        ("c2", "unitasscan4", "b t u i r yu Xi"),
        ("a6", "oveq12d", "c1 c2",
         f"|- ( ph -> ( ( {ONE} .x. ( I ` Y ) ) .+ "
         "( ( ( I ` X ) .x. Y ) .x. ( I ` Y ) ) ) = "
         "( ( I ` Y ) .+ ( I ` X ) ) )"),
        ("a7", "3eqtrd", "a4 a5 a6"),
        ("c0", "ringcom", "b p",
         "|- ( ( R e. Ring /\\ ( I ` Y ) e. B /\\ ( I ` X ) e. B ) -> "
         "( ( I ` Y ) .+ ( I ` X ) ) = ( ( I ` X ) .+ ( I ` Y ) ) )"),
        ("c", "syl3anc", "r Yi Xi c0"),
        ("g", "eqtrd", "a7 c"),
        ("qed", "eqcomd", "g"),
    ],
)

unitinvsub = thm(
    "unitinvsub", "inv_sub_inv'", FIELD,
    "The difference of the inverses of two units of a ring, written without "
    "commutativity.  Mathlib states it for nonzero elements of a division "
    "ring.  Compare ~ unitinvadd .",
    "b m t u i r xu yu",
    "( ( I ` X ) .- ( I ` Y ) ) = "
    "( ( ( I ` X ) .x. ( Y .- X ) ) .x. ( I ` Y ) )",
    eqid("o", ONE) + inb("X", "xu") + inb("Y", "yu")
    + invb("X", "xu") + invb("Y", "yu") + [
        ("one", "ringidcld", "b o r"),
        ("xy", "ringcld", "b t r Xi Yb"),
        ("a1", "ringsubdi", "b t m r Xi Yb Xb"),
        ("l0", "unitlinv", "u i t o",
         f"|- ( ( R e. Ring /\\ X e. U ) -> "
         f"( ( I ` X ) .x. X ) = {ONE} )"),
        ("l", "syl2anc", "r xu l0"),
        ("a2", "oveq2d", "l",
         f"|- ( ph -> ( ( ( I ` X ) .x. Y ) .- ( ( I ` X ) .x. X ) ) = "
         f"( ( ( I ` X ) .x. Y ) .- {ONE} ) )"),
        ("a3", "eqtrd", "a1 a2"),
        ("a4", "oveq1d", "a3",
         "|- ( ph -> ( ( ( I ` X ) .x. ( Y .- X ) ) .x. ( I ` Y ) ) = "
         f"( ( ( ( I ` X ) .x. Y ) .- {ONE} ) .x. ( I ` Y ) ) )"),
        ("a5", "ringsubdir", "b t m r xy one Yi"),
        ("c1", "ringlidmd", "b t o r Yi"),
        ("c2", "unitasscan4", "b t u i r yu Xi"),
        ("a6", "oveq12d", "c2 c1",
         "|- ( ph -> ( ( ( ( I ` X ) .x. Y ) .x. ( I ` Y ) ) .- "
         f"( {ONE} .x. ( I ` Y ) ) ) = "
         "( ( I ` X ) .- ( I ` Y ) ) )"),
        ("g", "3eqtrd", "a4 a5 a6"),
        ("qed", "eqcomd", "g"),
    ],
)


def onedv(label, name, text, op, ref, refhyps, swap):
    """Writes ` unitinvadd ` or ` unitinvsub ` with ` ( .1. ./ v ) `."""
    inner = "( X .+ Y )" if op == ".+" else "( Y .- X )"
    li = f"( ( {J} ` X ) {op} ( {J} ` Y ) )"
    ri = f"( ( ( {J} ` X ) .x. {inner} ) .x. ( {J} ` Y ) )"
    ld = f"( ( .1. ./ X ) {op} ( .1. ./ Y ) )"
    rd = f"( ( ( .1. ./ X ) .x. {inner} ) .x. ( .1. ./ Y ) )"
    return thm(
        label, name, FIELD, text, f"b {swap} t o u d r xu yu",
        f"{rd} = {ld}",
        eqid("i", J) + inv1dv("X", "xu") + inv1dv("Y", "yu") + [
            ("a", ref, refhyps),
            ("e1", "oveq12d", "Xq Yq", f"|- ( ph -> {li} = {ld} )"),
            ("e0", "oveq1d", "Xq",
             f"|- ( ph -> ( ( {J} ` X ) .x. {inner} ) = "
             f"( ( .1. ./ X ) .x. {inner} ) )"),
            ("e2", "oveq12d", "e0 Yq", f"|- ( ph -> {ri} = {rd} )"),
            ("qed", "3eqtr3rd", "a e1 e2"),
        ],
    )


dvr1dvadd = onedv(
    "dvr1dvadd", "one_div_mul_add_mul_one_div_eq_one_div_add_one_div",
    "The sum of the reciprocals of two units of a ring, written without "
    "commutativity.  Mathlib states it for nonzero elements of a division "
    "semiring.  Compare ~ unitinvadd .",
    ".+", "unitinvadd", "b p t u i r xu yu", "p",
)

dvr1dvsub = onedv(
    "dvr1dvsub", "one_div_mul_sub_mul_one_div_eq_one_div_add_one_div",
    "The difference of the reciprocals of two units of a ring, written "
    "without commutativity.  Mathlib states it for nonzero elements of a "
    "division ring.  Compare ~ unitinvsub .",
    ".-", "unitinvsub", "b m t u i r xu yu", "m",
)

unitinvneg = thm(
    "unitinvneg", "inv_neg", RBASIC,
    "The inverse of the negative of a unit of a ring is the negative of its "
    "inverse.  Compare ~ unitnegcl .",
    "b u i n r xu", "( I ` ( N ` X ) ) = ( N ` ( I ` X ) )",
    eqid("t", T) + eqid("o", ONE) + inb("X", "xu") + invb("X", "xu") + [
        ("g", "ringgrpd", "r"),
        ("ni", "grpinvcld", "b n g Xi"),
        ("nu0", "unitnegcl", "u n",
         "|- ( ( R e. Ring /\\ X e. U ) -> ( N ` X ) e. U )"),
        ("nu", "syl2anc", "r xu nu0"),
        ("a", "unitrinveq", "b t o u i r nu ni"),
        ("c", "ringm2neg", "b t n r Xb Xi"),
        ("e0", "unitrinv", "u i t o",
         f"|- ( ( R e. Ring /\\ X e. U ) -> ( X {T} ( I ` X ) ) = {ONE} )"),
        ("e", "syl2anc", "r xu e0"),
        ("h", "eqtrd", "c e"),
        ("qed", "mpbid", "h a"),
    ],
)

unitinvneg1 = thm(
    "unitinvneg1", "inv_neg_one", RBASIC,
    "The inverse of the negative of the ring unity is the negative of the "
    "ring unity.  Compare ~ 1rinv .",
    "b o i n r", "( I ` ( N ` .1. ) ) = ( N ` .1. )",
    eqid("u", UN) + [
        ("a0", "1unit", "u o", f"|- ( R e. Ring -> .1. e. {UN} )"),
        ("a1", "syl", "r a0"),
        ("a", "unitinvneg", "b u i n r a1"),
        ("c0", "1rinv", "i o", "|- ( R e. Ring -> ( I ` .1. ) = .1. )"),
        ("c1", "syl", "r c0"),
        ("c", "fveq2d", "c1",
         "|- ( ph -> ( N ` ( I ` .1. ) ) = ( N ` .1. ) )"),
        ("qed", "eqtrd", "a c"),
    ],
)

dvrneg2 = thm(
    "dvrneg2", "div_neg", RBASIC,
    "Dividing by the negative of a unit of a ring gives the negative of the "
    "quotient.  Compare ~ dvrneg .",
    "b u d n r x yu", "( X ./ ( N ` Y ) ) = ( N ` ( X ./ Y ) )",
    eqid("t", T) + eqid("i", J) + invb("Y", "yu", inv=J) + [
        ("nu0", "unitnegcl", "u n",
         "|- ( ( R e. Ring /\\ Y e. U ) -> ( N ` Y ) e. U )"),
        ("nu", "syl2anc", "r yu nu0"),
        ("a0", "dvrval", "b t u i d",
         f"|- ( ( X e. B /\\ ( N ` Y ) e. U ) -> ( X ./ ( N ` Y ) ) = "
         f"( X {T} ( {J} ` ( N ` Y ) ) ) )"),
        ("a", "syl2anc", "x nu a0"),
        ("c1", "unitinvneg", "b u i n r yu"),
        ("c", "oveq2d", "c1",
         f"|- ( ph -> ( X {T} ( {J} ` ( N ` Y ) ) ) = "
         f"( X {T} ( N ` ( {J} ` Y ) ) ) )"),
        ("e", "ringmneg2", "b t n r x Yi"),
        ("v0", "dvrval", "b t u i d",
         f"|- ( ( X e. B /\\ Y e. U ) -> ( X ./ Y ) = "
         f"( X {T} ( {J} ` Y ) ) )"),
        ("v1", "syl2anc", "x yu v0"),
        ("v", "fveq2d", "v1",
         f"|- ( ph -> ( N ` ( X ./ Y ) ) = "
         f"( N ` ( X {T} ( {J} ` Y ) ) ) )"),
        ("g", "3eqtrd", "a c e"),
        ("qed", "eqtr4d", "g v"),
    ],
)

dvrnegcom = thm(
    "dvrnegcom", "div_neg_eq_neg_div'", RBASIC,
    "Move a negation from the divisor, a unit of a ring, to the dividend.  "
    "Compare ~ ringmnegcom .",
    "b u d n r x yu", "( X ./ ( N ` Y ) ) = ( ( N ` X ) ./ Y )",
    [
        ("a", "dvrneg2", "b u d n r x yu"),
        ("c", "dvrneg", "b u d n r x yu"),
        ("qed", "eqtrd", "a c"),
    ],
)

dvr2neg = thm(
    "dvr2neg", "neg_div_neg_eq", RBASIC,
    "The negative of an element divided by the negative of a unit of a "
    "ring is the quotient.  Compare ~ ringm2neg .",
    "b u d n r x yu", "( ( N ` X ) ./ ( N ` Y ) ) = ( X ./ Y )",
    [
        ("g", "ringgrpd", "r"),
        ("nx", "grpinvcld", "b n g x"),
        ("a", "dvrnegcom", "b u d n r nx yu"),
        ("c0", "grpinvinv", "b n",
         "|- ( ( R e. Grp /\\ X e. B ) -> ( N ` ( N ` X ) ) = X )"),
        ("c1", "syl2anc", "g x c0"),
        ("c", "oveq1d", "c1",
         "|- ( ph -> ( ( N ` ( N ` X ) ) ./ Y ) = ( X ./ Y ) )"),
        ("qed", "eqtrd", "a c"),
    ],
)

dvrnegid = thm(
    "dvrnegid", "neg_div_self", FIELD,
    "The negative of a unit of a ring divided by the unit is the negative "
    "of the ring unity.  Mathlib states it for a nonzero element of a "
    "division ring.  Compare ~ dvrid .",
    "b u o d n r xu", "( ( N ` X ) ./ X ) = ( N ` .1. )",
    inb("X", "xu") + [
        ("a", "dvrneg", "b u d n r Xb xu"),
    ] + dvid("X", "xu") + [
        ("c", "fveq2d", "Xid",
         "|- ( ph -> ( N ` ( X ./ X ) ) = ( N ` .1. ) )"),
        ("qed", "eqtr3d", "a c"),
    ],
)

dvridneg = thm(
    "dvridneg", "div_neg_self", FIELD,
    "A unit of a ring divided by its negative is the negative of the ring "
    "unity.  Mathlib states it for a nonzero element of a division ring.  "
    "Compare ~ dvrnegid .",
    "b u o d n r xu", "( X ./ ( N ` X ) ) = ( N ` .1. )",
    inb("X", "xu") + [
        ("a", "dvrneg2", "b u d n r Xb xu"),
    ] + dvid("X", "xu") + [
        ("c", "fveq2d", "Xid",
         "|- ( ph -> ( N ` ( X ./ X ) ) = ( N ` .1. ) )"),
        ("qed", "eqtrd", "a c"),
    ],
)

# Division rings.

drnginveqid = thm(
    "drnginveqid", "inv_eq_self₀", FIELD,
    "A nonzero element of a division ring is its own inverse iff it is the "
    "ring unity or its negative.  Mathlib also allows zero, which is its "
    "own inverse there because the inverse of zero is zero.  Compare "
    "~ domnmsqeq1 .",
    "b 0 o i n dr x x0",
    "( ( I ` X ) = X <-> ( X = .1. \\/ X = ( N ` .1. ) ) )",
    eqid("u", UN) + eqid("t", T) + [("r", "drngringd", "dr")]
    + drunit("X", "x", "x0") + [
        ("a", "unitrinveq", "b t o u i r Xu x"),
        ("dm0", "drngdomn", "", "|- ( R e. DivRing -> R e. Domn )"),
        ("dm", "syl", "dr dm0"),
        ("c", "domnmsqeq1", "b 0 t o n dm x"),
        ("qed", "bitr3d", "a c"),
    ],
)

# Fields.


def fldrecip(ref, refhyps, op, num0, steps):
    """Start of ` fld1dvadd `: the quotient form of
    ` ( ( .1. ./ X ) op ( .1. ./ Y ) ) ` with numerator ` num0 `."""
    return fbase() + drunit("X", "x", "x0") + drunit("Y", "y", "y0") + [
        ("one", "ringidcld", "b o r"),
        ("a", ref, refhyps),
        ("l1", "ringlidmd", "b t o r y"),
        ("l2", "ringridmd", "b t o r x"),
        ("l", "oveq12d", "l1 l2",
         f"|- ( ph -> {num0} = ( Y {op} X ) )"),
    ] + steps


fld1dvadd = thm(
    "fld1dvadd", "one_div_add_one_div", FIELD,
    "The sum of the reciprocals of two nonzero elements of a field.  "
    "Compare ~ flddvadd .",
    "b 0 t p o d f x x0 y y0",
    "( ( .1. ./ X ) .+ ( .1. ./ Y ) ) = ( ( X .+ Y ) ./ ( X .x. Y ) )",
    fldrecip(
        "flddvadd", "b 0 t p d f one x x0 one y y0", ".+",
        "( ( .1. .x. Y ) .+ ( X .x. .1. ) )", [
            ("c0", "ringcom", "b p",
             "|- ( ( R e. Ring /\\ Y e. B /\\ X e. B ) -> "
             "( Y .+ X ) = ( X .+ Y ) )"),
            ("c", "syl3anc", "r y x c0"),
            ("e", "eqtrd", "l c"),
            ("h", "oveq1d", "e",
             "|- ( ph -> ( ( ( .1. .x. Y ) .+ ( X .x. .1. ) ) ./ "
             "( X .x. Y ) ) = ( ( X .+ Y ) ./ ( X .x. Y ) ) )"),
            ("qed", "eqtrd", "a h"),
        ],
    ),
)

fldinvadd = thm(
    "fldinvadd", "inv_add_inv", FIELD,
    "The sum of the inverses of two nonzero elements of a field.  Compare "
    "~ fld1dvadd and ~ unitinvadd .",
    "b 0 t p i d f x x0 y y0",
    "( ( I ` X ) .+ ( I ` Y ) ) = ( ( X .+ Y ) ./ ( X .x. Y ) )",
    fbase() + eqid("o", ONE) + drunit("X", "x", "x0")
    + drunit("Y", "y", "y0")
    + inv1dv("X", "Xu", inv="I", one=ONE, u=UN)
    + inv1dv("Y", "Yu", inv="I", one=ONE, u=UN) + [
        ("e", "oveq12d", "Xq Yq",
         f"|- ( ph -> ( ( I ` X ) .+ ( I ` Y ) ) = "
         f"( ( {ONE} ./ X ) .+ ( {ONE} ./ Y ) ) )"),
        ("a", "fld1dvadd", "b 0 t p o d f x x0 y y0"),
        ("qed", "eqtrd", "e a"),
    ],
)

fldinvsub = thm(
    "fldinvsub", "inv_sub_inv", FIELD,
    "The difference of the inverses of two nonzero elements of a field.  "
    "Compare ~ flddvsub and ~ unitinvsub .",
    "b 0 t m i d f x x0 y y0",
    "( ( I ` X ) .- ( I ` Y ) ) = ( ( Y .- X ) ./ ( X .x. Y ) )",
    fbase() + eqid("o", ONE) + drunit("X", "x", "x0")
    + drunit("Y", "y", "y0")
    + inv1dv("X", "Xu", inv="I", one=ONE, u=UN)
    + inv1dv("Y", "Yu", inv="I", one=ONE, u=UN) + [
        ("one", "ringidcld", "b o r"),
        ("e", "oveq12d", "Xq Yq",
         f"|- ( ph -> ( ( I ` X ) .- ( I ` Y ) ) = "
         f"( ( {ONE} ./ X ) .- ( {ONE} ./ Y ) ) )"),
        ("a", "flddvsub", "b 0 t m d f one x x0 one y y0"),
        ("l1", "ringlidmd", "b t o r y"),
        ("l2", "ringridmd", "b t o r x"),
        ("l", "oveq12d", "l1 l2",
         f"|- ( ph -> ( ( {ONE} .x. Y ) .- ( X .x. {ONE} ) ) = "
         "( Y .- X ) )"),
        ("h", "oveq1d", "l",
         f"|- ( ph -> ( ( ( {ONE} .x. Y ) .- ( X .x. {ONE} ) ) ./ "
         "( X .x. Y ) ) = ( ( Y .- X ) ./ ( X .x. Y ) ) )"),
        ("qed", "3eqtrd", "e a h"),
    ],
)

fldrsub = thm(
    "fldrsub", "div_sub'", FIELD,
    "Subtract an element from a quotient by a nonzero element of a field "
    "by bringing it over the common denominator.  Compare ~ dvrrsub .",
    "b 0 t m d f x y z z0",
    "( ( X ./ Z ) .- Y ) = ( ( X .- ( Z .x. Y ) ) ./ Z )",
    fbase() + drunit("Z", "z", "z0") + [
        ("a", "dvrrsub", "b t u m d r x y Zu"),
        ("c1", "crngcomd", "b t cr y z"),
        ("c2", "oveq2d", "c1",
         "|- ( ph -> ( X .- ( Y .x. Z ) ) = ( X .- ( Z .x. Y ) ) )"),
        ("c", "oveq1d", "c2",
         "|- ( ph -> ( ( X .- ( Y .x. Z ) ) ./ Z ) = "
         "( ( X .- ( Z .x. Y ) ) ./ Z ) )"),
        ("qed", "eqtrd", "a c"),
    ],
)

ALL = [
    dvraddidl, dvraddidr, dvrsubidl, dvrsubidr, unitinvadd, unitinvsub,
    dvr1dvadd, dvr1dvsub, unitinvneg, unitinvneg1, dvrneg2, dvrnegcom,
    dvr2neg, dvrnegid, dvridneg, drnginveqid, fld1dvadd, fldinvadd,
    fldinvsub, fldrsub,
]
