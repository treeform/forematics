"""Quotient and inverse identities for ring units and fields, from Mathlib.

Third pass over division rings and fields.  The identities that hold in any
division monoid are stated for units of a ring, the ones that need a
commutative division monoid are stated for fields with nonzero elements.
"""
AUTHOR = "opus"
GBASIC = "Mathlib.Algebra.Group.Basic"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "0": "|- .0. = ( 0g ` R )",
    "t": "|- .x. = ( .r ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "u": "|- U = ( Unit ` R )",
    "i": "|- I = ( invr ` R )",
    "d": "|- ./ = ( /r ` R )",
    "r": "|- ( ph -> R e. Ring )",
    "f": "|- ( ph -> R e. Field )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "z": "|- ( ph -> Z e. B )",
    "w": "|- ( ph -> W e. B )",
    "x0": "|- ( ph -> X =/= .0. )",
    "y0": "|- ( ph -> Y =/= .0. )",
    "z0": "|- ( ph -> Z =/= .0. )",
    "w0": "|- ( ph -> W =/= .0. )",
    "xu": "|- ( ph -> X e. U )",
    "yu": "|- ( ph -> Y e. U )",
    "zu": "|- ( ph -> Z e. U )",
}

# Internal stand-ins for symbols that do not occur in a statement.
UN = "( Unit ` R )"
T = "( .r ` R )"
J = "( invr ` R )"
D = "( /r ` R )"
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


def inb(v, u="U"):
    """Proves ` v e. B ` as step ` vb ` from the unit hypothesis ` vu `."""
    w = v.lower()
    return [
        (f"{w}b0", "unitcl", "b u", f"|- ( {v} e. {u} -> {v} e. B )"),
        (f"{w}b", "syl", f"{w}u {w}b0"),
    ]


def unit(v):
    """Derives that the nonzero element ` v ` of a field is a unit."""
    w = v.lower()
    return [
        (f"{v}u0", "drngunit", "b u 0",
         f"|- ( R e. DivRing -> ( {v} e. {UN} <-> "
         f"( {v} e. B /\\ {v} =/= .0. ) ) )"),
        (f"{v}u1", "syl", f"dr {v}u0"),
        (f"{v}u2", "jca", f"{w} {w}0"),
        (f"{v}u", "mpbird", f"{v}u2 {v}u1"),
    ]


def fld(label, name, text, hyps, concl, units, steps):
    """A field theorem: converts the nonzero elements ` units ` to units."""
    pre = eqid("u", UN) + [
        ("dr", "flddrngd", "f"), ("rr", "drngringd", "dr"),
        ("cr", "fldcrngd", "f"),
    ]
    for v in units:
        pre = pre + unit(v)
    return thm(label, name, GBASIC, text, hyps, concl, pre + steps)


dvrinvdv = thm(
    "dvrinvdv", "inv_div", GBASIC,
    "The inverse of a quotient of units of a ring is the swapped quotient.  "
    "Mathlib states this for division monoids, where the elements may be "
    "zero.  Compare ~ grpinvsub .",
    "b u i d r xu yu", "( I ` ( X ./ Y ) ) = ( Y ./ X )",
    eqid("t", T) + eqid("o", ONE) + inb("X") + inb("Y") + [
        ("q0", "unitdvcl", "u d",
         "|- ( ( R e. Ring /\\ X e. U /\\ Y e. U ) -> ( X ./ Y ) e. U )"),
        ("q", "syl3anc", "r xu yu q0"),
        ("qb0", "dvrcl", "b u d",
         "|- ( ( R e. Ring /\\ X e. B /\\ Y e. U ) -> ( X ./ Y ) e. B )"),
        ("qb", "syl3anc", "r xb yu qb0"),
        ("p0", "dvrcl", "b u d",
         "|- ( ( R e. Ring /\\ Y e. B /\\ X e. U ) -> ( Y ./ X ) e. B )"),
        ("p", "syl3anc", "r yb xu p0"),
        ("a0", "dvrass", "b u d t",
         f"|- ( ( R e. Ring /\\ ( ( X ./ Y ) e. B /\\ Y e. B /\\ "
         f"X e. U ) ) -> ( ( ( X ./ Y ) {T} Y ) ./ X ) = "
         f"( ( X ./ Y ) {T} ( Y ./ X ) ) )"),
        ("a", "syl13anc", "r qb yb xu a0"),
        ("c0", "dvrcan1", "b u d t",
         f"|- ( ( R e. Ring /\\ X e. B /\\ Y e. U ) -> "
         f"( ( X ./ Y ) {T} Y ) = X )"),
        ("c", "syl3anc", "r xb yu c0"),
        ("c2", "oveq1d", "c",
         f"|- ( ph -> ( ( ( X ./ Y ) {T} Y ) ./ X ) = ( X ./ X ) )"),
        ("e0", "dvrid", "u d o",
         f"|- ( ( R e. Ring /\\ X e. U ) -> ( X ./ X ) = {ONE} )"),
        ("e", "syl2anc", "r xu e0"),
        ("m", "eqtr3d", "a c2"),
        ("m2", "eqtrd", "m e"),
        ("g", "unitrinveq", "b t o u i r q p"),
        ("qed", "mpbid", "m2 g"),
    ],
)

dvr1dvdv = thm(
    "dvr1dvdv", "one_div_div", GBASIC,
    "The ring unity divided by a quotient of units of a ring is the swapped "
    "quotient.  Mathlib states this for division monoids.  Compare "
    "~ recdiv .",
    "b o u d r xu yu", "( .1. ./ ( X ./ Y ) ) = ( Y ./ X )",
    eqid("i", J) + [
        ("q0", "unitdvcl", "u d",
         "|- ( ( R e. Ring /\\ X e. U /\\ Y e. U ) -> ( X ./ Y ) e. U )"),
        ("q", "syl3anc", "r xu yu q0"),
        ("v0", "ringinvdv", "b u d o i",
         f"|- ( ( R e. Ring /\\ ( X ./ Y ) e. U ) -> "
         f"( {J} ` ( X ./ Y ) ) = ( .1. ./ ( X ./ Y ) ) )"),
        ("v", "syl2anc", "r q v0"),
        ("w", "dvrinvdv", "b u i d r xu yu"),
        ("qed", "eqtr3d", "v w"),
    ],
)

dvr1dv1dv = thm(
    "dvr1dv1dv", "one_div_one_div", GBASIC,
    "The ring unity divided by the reciprocal of a unit of a ring is that "
    "unit.  Mathlib states this for division monoids.  Compare ~ recrec .",
    "b o u d r xu", "( .1. ./ ( .1. ./ X ) ) = X",
    inb("X") + [
        ("one0", "1unit", "u o", "|- ( R e. Ring -> .1. e. U )"),
        ("oneu", "syl", "r one0"),
        ("a", "dvr1dvdv", "b o u d r oneu xu"),
        ("c0", "dvr1", "b d o",
         "|- ( ( R e. Ring /\\ X e. B ) -> ( X ./ .1. ) = X )"),
        ("c", "syl2anc", "r xb c0"),
        ("qed", "eqtrd", "a c"),
    ],
)

dvrdvdv = thm(
    "dvrdvdv", "div_div_eq_mul_div", GBASIC,
    "Dividing by a quotient of units of a ring is multiplying by its "
    "divisor and dividing by its dividend.  Mathlib states this for "
    "division monoids.  Compare ~ divdiv2 .",
    "b t u d r x yu zu", "( X ./ ( Y ./ Z ) ) = ( ( X .x. Z ) ./ Y )",
    eqid("i", J) + inb("Z") + [
        ("q0", "unitdvcl", "u d",
         "|- ( ( R e. Ring /\\ Y e. U /\\ Z e. U ) -> ( Y ./ Z ) e. U )"),
        ("q", "syl3anc", "r yu zu q0"),
        ("a0", "dvrval", "b t u i d",
         f"|- ( ( X e. B /\\ ( Y ./ Z ) e. U ) -> ( X ./ ( Y ./ Z ) ) = "
         f"( X .x. ( {J} ` ( Y ./ Z ) ) ) )"),
        ("a", "syl2anc", "x q a0"),
        ("w", "dvrinvdv", "b u i d r yu zu"),
        ("w2", "oveq2d", "w",
         f"|- ( ph -> ( X .x. ( {J} ` ( Y ./ Z ) ) ) = "
         f"( X .x. ( Z ./ Y ) ) )"),
        ("c0", "dvrass", "b u d t",
         "|- ( ( R e. Ring /\\ ( X e. B /\\ Z e. B /\\ Y e. U ) ) -> "
         "( ( X .x. Z ) ./ Y ) = ( X .x. ( Z ./ Y ) ) )"),
        ("c", "syl13anc", "r x zb yu c0"),
        ("m", "eqtrd", "a w2"),
        ("qed", "eqtr4d", "m c"),
    ],
)

dvrinvdvl = thm(
    "dvrinvdvl", "inv_div_left", GBASIC,
    "The inverse of a unit of a ring divided by another unit is the inverse "
    "of the product in the other order.  Mathlib states this for division "
    "monoids.  Compare ~ grpinvsubl .",
    "b t u i d r xu yu", "( ( I ` X ) ./ Y ) = ( I ` ( Y .x. X ) )",
    eqid("o", ONE) + inb("X") + inb("Y") + [
        ("ix0", "ringinvcl", "u i b",
         "|- ( ( R e. Ring /\\ X e. U ) -> ( I ` X ) e. B )"),
        ("ix", "syl2anc", "r xu ix0"),
        ("iy0", "ringinvcl", "u i b",
         "|- ( ( R e. Ring /\\ Y e. U ) -> ( I ` Y ) e. B )"),
        ("iy", "syl2anc", "r yu iy0"),
        ("yx0", "unitmulcl", "u t",
         "|- ( ( R e. Ring /\\ Y e. U /\\ X e. U ) -> ( Y .x. X ) e. U )"),
        ("yx", "syl3anc", "r yu xu yx0"),
        ("a0", "dvrval", "b t u i d",
         "|- ( ( ( I ` X ) e. B /\\ Y e. U ) -> ( ( I ` X ) ./ Y ) = "
         "( ( I ` X ) .x. ( I ` Y ) ) )"),
        ("a", "syl2anc", "ix yu a0"),
        ("p", "ringcld", "b t r ix iy"),
        ("s1", "ringassd", "b t r yb xb p"),
        ("s2", "unitasscan1", "b t u i r xu iy"),
        ("s3", "oveq2d", "s2",
         "|- ( ph -> ( Y .x. ( X .x. ( ( I ` X ) .x. ( I ` Y ) ) ) ) = "
         "( Y .x. ( I ` Y ) ) )"),
        ("s40", "unitrinv", "u i t o",
         f"|- ( ( R e. Ring /\\ Y e. U ) -> "
         f"( Y .x. ( I ` Y ) ) = {ONE} )"),
        ("s4", "syl2anc", "r yu s40"),
        ("s", "3eqtrd", "s1 s3 s4"),
        ("g", "unitrinveq", "b t o u i r yx p"),
        ("h", "mpbid", "s g"),
        ("qed", "eqtr4d", "a h"),
    ],
)

dvr1dvmul = thm(
    "dvr1dvmul", "one_div_mul_one_div_rev", GBASIC,
    "The product of the reciprocals of two units of a ring is the "
    "reciprocal of their product in the other order.  Mathlib states this "
    "for division monoids.  Compare ~ dvrdiv .",
    "b t o u d r xu yu",
    "( ( .1. ./ X ) .x. ( .1. ./ Y ) ) = ( .1. ./ ( Y .x. X ) )",
    [
        ("oneb", "ringidcld", "b o r"),
        ("p0", "dvrcl", "b u d",
         "|- ( ( R e. Ring /\\ .1. e. B /\\ X e. U ) -> "
         "( .1. ./ X ) e. B )"),
        ("p", "syl3anc", "r oneb xu p0"),
        ("a0", "dvrass", "b u d t",
         "|- ( ( R e. Ring /\\ ( ( .1. ./ X ) e. B /\\ .1. e. B /\\ "
         "Y e. U ) ) -> ( ( ( .1. ./ X ) .x. .1. ) ./ Y ) = "
         "( ( .1. ./ X ) .x. ( .1. ./ Y ) ) )"),
        ("a", "syl13anc", "r p oneb yu a0"),
        ("b1", "ringridmd", "b t o r p"),
        ("b2", "oveq1d", "b1",
         "|- ( ph -> ( ( ( .1. ./ X ) .x. .1. ) ./ Y ) = "
         "( ( .1. ./ X ) ./ Y ) )"),
        ("c", "dvrdiv", "b t u d r oneb xu yu"),
        ("m", "eqtr3d", "a b2"),
        ("qed", "eqtrd", "m c"),
    ],
)

fldinvmul = fld(
    "fldinvmul", "mul_inv",
    "In a field, the inverse of a product of nonzero elements is the product "
    "of the inverses.  Mathlib states this for commutative division "
    "monoids, where the elements may be zero.  Compare ~ dvrinvdvl .",
    "b 0 t i f x x0 y y0",
    "( I ` ( X .x. Y ) ) = ( ( I ` X ) .x. ( I ` Y ) )",
    ["X", "Y"], eqid("d", D) + [
        ("c1", "crngcomd", "b t cr x y"),
        ("c2", "fveq2d", "c1",
         "|- ( ph -> ( I ` ( X .x. Y ) ) = ( I ` ( Y .x. X ) ) )"),
        ("a", "dvrinvdvl", "b t u i d rr Xu Yu"),
        ("ix0", "ringinvcl", "u i b",
         f"|- ( ( R e. Ring /\\ X e. {UN} ) -> ( I ` X ) e. B )"),
        ("ix", "syl2anc", "rr Xu ix0"),
        ("v0", "dvrval", "b t u i d",
         f"|- ( ( ( I ` X ) e. B /\\ Y e. {UN} ) -> ( ( I ` X ) {D} Y ) = "
         f"( ( I ` X ) .x. ( I ` Y ) ) )"),
        ("v", "syl2anc", "ix Yu v0"),
        ("m", "eqtr4d", "c2 a"),
        ("qed", "eqtrd", "m v"),
    ],
)

flddvinvmul = fld(
    "flddvinvmul", "div_eq_inv_mul",
    "In a field, a quotient by a nonzero element is the inverse of the "
    "divisor times the dividend.  Compare ~ dvrval .",
    "b 0 t i d f x y y0", "( X ./ Y ) = ( ( I ` Y ) .x. X )",
    ["Y"], [
        ("a0", "dvrval", "b t u i d",
         f"|- ( ( X e. B /\\ Y e. {UN} ) -> ( X ./ Y ) = "
         f"( X .x. ( I ` Y ) ) )"),
        ("a", "syl2anc", "x Yu a0"),
        ("iy0", "ringinvcl", "u i b",
         f"|- ( ( R e. Ring /\\ Y e. {UN} ) -> ( I ` Y ) e. B )"),
        ("iy", "syl2anc", "rr Yu iy0"),
        ("c", "crngcomd", "b t cr x iy"),
        ("qed", "eqtrd", "a c"),
    ],
)

fldinvdvinv = fld(
    "fldinvdvinv", "inv_div_inv",
    "In a field, the quotient of the inverses of two nonzero elements is "
    "their swapped quotient.  Compare ~ ablsub2inv .",
    "b 0 i d f x x0 y y0", "( ( I ` X ) ./ ( I ` Y ) ) = ( Y ./ X )",
    ["X", "Y"], eqid("t", T) + [
        ("ix0", "ringinvcl", "u i b",
         f"|- ( ( R e. Ring /\\ X e. {UN} ) -> ( I ` X ) e. B )"),
        ("ix", "syl2anc", "rr Xu ix0"),
        ("a", "dvrinv", "b t u i d rr ix Yu"),
        ("c", "crngcomd", "b t cr ix y"),
        ("v0", "dvrval", "b t u i d",
         f"|- ( ( Y e. B /\\ X e. {UN} ) -> ( Y ./ X ) = "
         f"( Y {T} ( I ` X ) ) )"),
        ("v", "syl2anc", "y Xu v0"),
        ("m", "eqtrd", "a c"),
        ("qed", "eqtr4d", "m v"),
    ],
)

fld1dvmul = fld(
    "fld1dvmul", "one_div_mul_one_div",
    "In a field, the product of the reciprocals of two nonzero elements is "
    "the reciprocal of their product.  Compare ~ dvr1dvmul .",
    "b 0 t o d f x x0 y y0",
    "( ( .1. ./ X ) .x. ( .1. ./ Y ) ) = ( .1. ./ ( X .x. Y ) )",
    ["X", "Y"], [
        ("a", "dvr1dvmul", "b t o u d rr Xu Yu"),
        ("c", "crngcomd", "b t cr y x"),
        ("c2", "oveq2d", "c",
         "|- ( ph -> ( .1. ./ ( Y .x. X ) ) = ( .1. ./ ( X .x. Y ) ) )"),
        ("qed", "eqtrd", "a c2"),
    ],
)

flddvdv32 = fld(
    "flddvdv32", "div_right_comm",
    "In a field, two successive divisions by nonzero elements commute.  "
    "Compare ~ divdiv32 .",
    "b 0 d f x y y0 z z0", "( ( X ./ Y ) ./ Z ) = ( ( X ./ Z ) ./ Y )",
    [], eqid("t", T) + [
        ("a", "flddvdv1", "b 0 t d f x y y0 z z0"),
        ("c", "crngcomd", "b t cr y z"),
        ("c2", "oveq2d", "c",
         f"|- ( ph -> ( X ./ ( Y {T} Z ) ) = ( X ./ ( Z {T} Y ) ) )"),
        ("g", "flddvdv1", "b 0 t d f x z z0 y y0"),
        ("m", "eqtrd", "a c2"),
        ("qed", "eqtr4d", "m g"),
    ],
)

flddv13 = fld(
    "flddv13", "div_mul_comm",
    "In a field, a quotient by a nonzero element times a third element "
    "equals the quotient of the third element times the first.  Compare "
    "~ div13 .",
    "b 0 t d f x y y0 z",
    "( ( X ./ Y ) .x. Z ) = ( ( Z ./ Y ) .x. X )",
    [], [
        ("a", "flddvmul", "b 0 t d f x y y0 z"),
        ("g", "flddvmul", "b 0 t d f z y y0 x"),
        ("c", "crngcomd", "b t cr x z"),
        ("c2", "oveq1d", "c",
         "|- ( ph -> ( ( X .x. Z ) ./ Y ) = ( ( Z .x. X ) ./ Y ) )"),
        ("m", "eqtrd", "a c2"),
        ("qed", "eqtr4d", "m g"),
    ],
)

flddvdvdv = fld(
    "flddvdvdv", "div_div_div_eq",
    "In a field, a quotient of two quotients by nonzero elements, written "
    "as one quotient.  Compare ~ divdivdiv .",
    "b 0 t d f x y y0 z z0 w w0",
    "( ( X ./ Y ) ./ ( Z ./ W ) ) = ( ( X .x. W ) ./ ( Y .x. Z ) )",
    ["Y", "Z", "W"], [
        ("xy0", "dvrcl", "b u d",
         f"|- ( ( R e. Ring /\\ X e. B /\\ Y e. {UN} ) -> "
         f"( X ./ Y ) e. B )"),
        ("xy", "syl3anc", "rr x Yu xy0"),
        ("a", "dvrdvdv", "b t u d rr xy Zu Wu"),
        ("m", "flddvmul", "b 0 t d f x y y0 w"),
        ("m2", "oveq1d", "m",
         "|- ( ph -> ( ( ( X ./ Y ) .x. W ) ./ Z ) = "
         "( ( ( X .x. W ) ./ Y ) ./ Z ) )"),
        ("xw", "ringcld", "b t rr x w"),
        ("g", "flddvdv1", "b 0 t d f xw y y0 z z0"),
        ("qed", "3eqtrd", "a m2 g"),
    ],
)

flddvdv4 = fld(
    "flddvdv4", "div_div_div_comm",
    "In a field, swap the inner terms of a quotient of two quotients by "
    "nonzero elements.  Compare ~ ablsub4 .",
    "b 0 d f x y y0 z z0 w w0",
    "( ( X ./ Y ) ./ ( Z ./ W ) ) = ( ( X ./ Z ) ./ ( Y ./ W ) )",
    [], eqid("t", T) + [
        ("a", "flddvdvdv", "b 0 t d f x y y0 z z0 w w0"),
        ("g", "flddvdvdv", "b 0 t d f x z z0 y y0 w w0"),
        ("c", "crngcomd", "b t cr y z"),
        ("c2", "oveq2d", "c",
         f"|- ( ph -> ( ( X {T} W ) ./ ( Y {T} Z ) ) = "
         f"( ( X {T} W ) ./ ( Z {T} Y ) ) )"),
        ("m", "eqtrd", "a c2"),
        ("qed", "eqtr4d", "m g"),
    ],
)

ALL = [
    dvrinvdv, dvr1dvdv, dvr1dv1dv, dvrdvdv, dvrinvdvl, dvr1dvmul,
    fldinvmul, flddvinvmul, fldinvdvinv, fld1dvmul, flddvdv32, flddv13,
    flddvdvdv, flddvdv4,
]
