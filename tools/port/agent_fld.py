"""Division ring, field and commutative ring unit identities, from Mathlib."""
AUTHOR = "opus"
GDEFS = "Mathlib.Algebra.GroupWithZero.Defs"
GBASIC = "Mathlib.Algebra.GroupWithZero.Basic"
GUNITS = "Mathlib.Algebra.GroupWithZero.Units.Basic"
GRP = "Mathlib.Algebra.Group.Basic"
UBASIC = "Mathlib.Algebra.Group.Units.Basic"
RUNITS = "Mathlib.Algebra.Ring.Units"
FIELD = "Mathlib.Algebra.Field.Basic"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "0": "|- .0. = ( 0g ` R )",
    "t": "|- .x. = ( .r ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "u": "|- U = ( Unit ` R )",
    "p": "|- .+ = ( +g ` R )",
    "m": "|- .- = ( -g ` R )",
    "i": "|- I = ( invr ` R )",
    "d": "|- ./ = ( /r ` R )",
    "r": "|- ( ph -> R e. DivRing )",
    "c": "|- ( ph -> R e. CRing )",
    "f": "|- ( ph -> R e. Field )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "z": "|- ( ph -> Z e. B )",
    "w": "|- ( ph -> W e. B )",
    "x0": "|- ( ph -> X =/= .0. )",
    "y0": "|- ( ph -> Y =/= .0. )",
    "z0": "|- ( ph -> Z =/= .0. )",
    "w0": "|- ( ph -> W =/= .0. )",
    "yu": "|- ( ph -> Y e. U )",
    "wu": "|- ( ph -> W e. U )",
}

# Internal stand-ins for symbols that do not occur in a statement.
UN = "( Unit ` R )"
T = "( .r ` R )"
J = "( invr ` R )"
DV = "( /r ` R )"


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


def base():
    """Supplies ` U ` as the unit group and that ` R ` is a ring."""
    return eqid("u", UN) + [("rr", "drngringd", "r")]


def fbase():
    """Supplies the unit group, and that the field ` R ` is a division ring,
    a ring and a commutative ring."""
    return eqid("u", UN) + [
        ("r", "flddrngd", "f"), ("rr", "drngringd", "r"),
        ("cr", "fldcrngd", "f"),
    ]


def cbase():
    """Supplies that the commutative ring ` R ` is a ring."""
    return [("rr", "crngringd", "c")]


def unit(v, hb, hn):
    """Derives that the nonzero element ` v ` is a unit."""
    return [
        (f"{v}u0", "drngunit", "b u 0",
         f"|- ( R e. DivRing -> ( {v} e. {UN} <-> "
         f"( {v} e. B /\\ {v} =/= .0. ) ) )"),
        (f"{v}u1", "syl", f"r {v}u0"),
        (f"{v}u2", "jca", f"{hb} {hn}"),
        (f"{v}u", "mpbird", f"{v}u2 {v}u1"),
    ]


def inb(v, h, u="U"):
    """Derives ` v e. B ` from ` v e. U `."""
    return [
        (f"{v}b0", "unitcl", "b u", f"|- ( {v} e. {u} -> {v} e. B )"),
        (f"{v}b", "syl", f"{h} {v}b0"),
    ]


def mdmr(n, a, ha, b, hbu, hbb, c, hcu, hcb, u="U", mul=".x.", dv="./"):
    """Proves ` ( ( a .x. c ) ./ ( b .x. c ) ) = ( a ./ b ) ` as step ` n `
    for units ` b ` and ` c ` of a ring."""
    q = f"( {a} {dv} {b} )"
    bc = f"( {b} {mul} {c} )"
    ac = f"( {a} {mul} {c} )"
    return [
        (n + "bc0", "unitmulcl", "u t",
         f"|- ( ( R e. Ring /\\ {b} e. {u} /\\ {c} e. {u} ) -> {bc} e. {u} )"),
        (n + "bc", "syl3anc", f"rr {hbu} {hcu} {n}bc0"),
        (n + "ac", "ringcld", f"b t rr {ha} {hcb}"),
        (n + "q0", "dvrcl", "b u d",
         f"|- ( ( R e. Ring /\\ {a} e. B /\\ {b} e. {u} ) -> {q} e. B )"),
        (n + "q", "syl3anc", f"rr {ha} {hbu} {n}q0"),
        (n + "e", "dvreqmul", f"b t u d rr {n}ac {n}bc {n}q"),
        (n + "as", "ringassd", f"b t rr {n}q {hbb} {hcb}"),
        (n + "k0", "dvrcan1", "b u d t",
         f"|- ( ( R e. Ring /\\ {a} e. B /\\ {b} e. {u} ) -> "
         f"( {q} {mul} {b} ) = {a} )"),
        (n + "k", "syl3anc", f"rr {ha} {hbu} {n}k0"),
        (n + "k2", "oveq1d", f"{n}k",
         f"|- ( ph -> ( ( {q} {mul} {b} ) {mul} {c} ) = {ac} )"),
        (n + "g", "eqtr3d", f"{n}as {n}k2"),
        (n, "mpbird", f"{n}g {n}e"),
    ]


def via(label, name, module, text, hyps, concl, units, ref, refhyps):
    """A division ring form of a unit lemma: convert, then apply ` ref `."""
    steps = base()
    for v, hb, hn in units:
        steps = steps + unit(v, hb, hn)
    return thm(label, name, module, text, hyps, concl,
               steps + [("qed", ref, refhyps)])


# Division rings.

drngmulinveq1 = thm(
    "drngmulinveq1", "mul_inv_eq_one₀", GUNITS,
    "An element times the inverse of a nonzero element of a division ring "
    "is the ring unity iff the two elements are equal.  Compare "
    "~ drngdveq1 .",
    "b 0 t o i r x y y0", "( ( X .x. ( I ` Y ) ) = .1. <-> X = Y )",
    base() + eqid("d", DV) + unit("Y", "y", "y0") + [
        ("v0", "dvrval", "b t u i d",
         f"|- ( ( X e. B /\\ Y e. {UN} ) -> "
         f"( X {DV} Y ) = ( X .x. ( I ` Y ) ) )"),
        ("v", "syl2anc", "x Yu v0"),
        ("e", "eqeq1d", "v",
         f"|- ( ph -> ( ( X {DV} Y ) = .1. <-> "
         "( X .x. ( I ` Y ) ) = .1. ) )"),
        ("c", "drngdveq1", "b 0 o d r x y y0"),
        ("qed", "bitr3d", "e c"),
    ],
)

drnginvmuleq1 = via(
    "drnginvmuleq1", "inv_mul_eq_one₀", GUNITS,
    "The inverse of a nonzero element of a division ring times an element "
    "is the ring unity iff the two elements are equal.  Compare "
    "~ unitinvmuleq1 .",
    "b 0 t o i r x x0 y", "( ( ( I ` X ) .x. Y ) = .1. <-> X = Y )",
    [("X", "x", "x0")], "unitinvmuleq1", "b t o u i rr Xu y",
)

drnglinveq = via(
    "drnglinveq", "mul_eq_one_iff_eq_inv₀", GUNITS,
    "A product with a nonzero element of a division ring on the right is "
    "the ring unity iff the left factor is the inverse of that element.  "
    "Compare ~ unitlinveq .",
    "b 0 t o i r x x0 y", "( ( Y .x. X ) = .1. <-> Y = ( I ` X ) )",
    [("X", "x", "x0")], "unitlinveq", "b t o u i rr Xu y",
)

drngrinveq = via(
    "drngrinveq", "mul_eq_one_iff_inv_eq₀", GUNITS,
    "A product with a nonzero element of a division ring on the left is "
    "the ring unity iff the right factor is the inverse of that element.  "
    "Compare ~ unitrinveq .",
    "b 0 t o i r x x0 y", "( ( X .x. Y ) = .1. <-> ( I ` X ) = Y )",
    [("X", "x", "x0")], "unitrinveq", "b t o u i rr Xu y",
)

drngeqmulinv = via(
    "drngeqmulinv", "eq_mul_inv_iff_mul_eq₀", GUNITS,
    "An element equals another element times the inverse of a nonzero "
    "element of a division ring iff the first element times the nonzero "
    "element is the second.  Compare ~ uniteqmulinv .",
    "b 0 t i r x x0 y z",
    "( Y = ( Z .x. ( I ` X ) ) <-> ( Y .x. X ) = Z )",
    [("X", "x", "x0")], "uniteqmulinv", "b t u i rr Xu y z",
)

drngeqinvmul = via(
    "drngeqinvmul", "eq_inv_mul_iff_mul_eq₀", GUNITS,
    "An element equals the inverse of a nonzero element of a division ring "
    "times another element iff the nonzero element times the first element "
    "is the second.  Compare ~ uniteqinvmul .",
    "b 0 t i r x x0 y z",
    "( Y = ( ( I ` X ) .x. Z ) <-> ( X .x. Y ) = Z )",
    [("X", "x", "x0")], "uniteqinvmul", "b t u i rr Xu y z",
)

drngdv11 = via(
    "drngdv11", "div_left_inj₀", GUNITS,
    "Division by a nonzero element of a division ring is one-to-one.  "
    "Compare ~ dvr11 .",
    "b 0 d r x y z z0", "( ( X ./ Z ) = ( Y ./ Z ) <-> X = Y )",
    [("Z", "z", "z0")], "dvr11", "b u d rr x y Zu",
)

drngdvcan5 = thm(
    "drngdvcan5", "mul_div_mul_right", GUNITS,
    "Cancel a common nonzero right factor of the dividend and the divisor "
    "in a division ring.  In Mathlib the divisor may be zero as well, "
    "since there the inverse of zero is zero.  Compare ~ dvrcan5 .",
    "b 0 t d r x y y0 z z0",
    "( ( X .x. Z ) ./ ( Y .x. Z ) ) = ( X ./ Y )",
    base() + unit("Y", "y", "y0") + unit("Z", "z", "z0")
    + mdmr("qed", "X", "x", "Y", "Yu", "y", "Z", "Zu", "z", u=UN),
)

drngmul1dv = thm(
    "drngmul1dv", "mul_one_div_cancel", GUNITS,
    "A nonzero element of a division ring times the ring unity divided by "
    "it is the ring unity.  Compare ~ ringinvdv .",
    "b 0 t o d r x x0", "( X .x. ( .1. ./ X ) ) = .1.",
    base() + eqid("i", J) + unit("X", "x", "x0") + [
        ("a0", "ringinvdv", "b u d o i",
         f"|- ( ( R e. Ring /\\ X e. {UN} ) -> "
         f"( {J} ` X ) = ( .1. ./ X ) )"),
        ("a", "syl2anc", "rr Xu a0"),
        ("c", "drnginvrrd", "b 0 t o i r x x0"),
        ("e", "oveq2d", "a",
         f"|- ( ph -> ( X .x. ( {J} ` X ) ) = ( X .x. ( .1. ./ X ) ) )"),
        ("qed", "eqtr3d", "e c"),
    ],
)

drng1dvmul = thm(
    "drng1dvmul", "one_div_mul_cancel", GUNITS,
    "The ring unity divided by a nonzero element of a division ring, times "
    "that element, is the ring unity.  Compare ~ drngdvcan1 .",
    "b 0 t o d r x x0", "( ( .1. ./ X ) .x. X ) = .1.",
    [("rr", "drngringd", "r"), ("e", "ringidcld", "b o rr"),
     ("qed", "drngdvcan1", "b 0 t d r e x x0")],
)

drngmulmuldv = thm(
    "drngmulmuldv", "mul_mul_div", GUNITS,
    "Multiplying by a nonzero element of a division ring and then by the "
    "ring unity divided by it gives back the original element.  Compare "
    "~ drngasscan4 .",
    "b 0 t o d r x y y0", "X = ( ( X .x. Y ) .x. ( .1. ./ Y ) )",
    base() + eqid("i", J) + unit("Y", "y", "y0") + [
        ("a0", "ringinvdv", "b u d o i",
         f"|- ( ( R e. Ring /\\ Y e. {UN} ) -> "
         f"( {J} ` Y ) = ( .1. ./ Y ) )"),
        ("a", "syl2anc", "rr Yu a0"),
        ("c", "drngasscan4", "b 0 t i r y y0 x"),
        ("e", "oveq2d", "a",
         f"|- ( ph -> ( ( X .x. Y ) .x. ( {J} ` Y ) ) = "
         "( ( X .x. Y ) .x. ( .1. ./ Y ) ) )"),
        ("qed", "eqtr3d", "c e"),
    ],
)

drng0dv = thm(
    "drng0dv", "zero_div", GBASIC,
    "Zero divided by a nonzero element of a division ring is zero.  In "
    "Mathlib the divisor may be zero as well, since there the inverse of "
    "zero is zero.",
    "b 0 d r x x0", "( .0. ./ X ) = .0.",
    base() + eqid("t", T) + eqid("i", J) + unit("X", "x", "x0") + [
        ("z0", "ring0cl", "b 0", "|- ( R e. Ring -> .0. e. B )"),
        ("z", "syl", "rr z0"),
        ("v0", "dvrval", "b t u i d",
         f"|- ( ( .0. e. B /\\ X e. {UN} ) -> "
         f"( .0. ./ X ) = ( .0. {T} ( {J} ` X ) ) )"),
        ("v", "syl2anc", "z Xu v0"),
        ("xi", "drnginvrcld", "b 0 i r x x0"),
        ("l", "ringlzd", "b t 0 rr xi"),
        ("qed", "eqtrd", "v l"),
    ],
)

# Commutative rings and their units.

crngdvmul = thm(
    "crngdvmul", "divp_mul_eq_mul_divp", UBASIC,
    "In a commutative ring, a quotient by a unit times an element is the "
    "product divided by the unit.  Compare ~ dvrass .",
    "b t u d c x yu z", "( ( X ./ Y ) .x. Z ) = ( ( X .x. Z ) ./ Y )",
    cbase() + [
        ("q0", "dvrcl", "b u d",
         "|- ( ( R e. Ring /\\ X e. B /\\ Y e. U ) -> ( X ./ Y ) e. B )"),
        ("q", "syl3anc", "rr x yu q0"),
        ("a", "crngcomd", "b t c q z"),
        ("e0", "dvrass", "b u d t",
         "|- ( ( R e. Ring /\\ ( Z e. B /\\ X e. B /\\ Y e. U ) ) -> "
         "( ( Z .x. X ) ./ Y ) = ( Z .x. ( X ./ Y ) ) )"),
        ("e", "syl13anc", "rr z x yu e0"),
        ("g", "crngcomd", "b t c z x"),
        ("h", "oveq1d", "g",
         "|- ( ph -> ( ( Z .x. X ) ./ Y ) = ( ( X .x. Z ) ./ Y ) )"),
        ("k", "eqtr4d", "a e"),
        ("qed", "eqtrd", "k h"),
    ],
)

crngdveqdv = thm(
    "crngdveqdv", "divp_eq_divp_iff", UBASIC,
    "Two quotients by units of a commutative ring are equal iff the cross "
    "products are equal.",
    "b t u d c x yu z wu",
    "( ( X ./ Y ) = ( Z ./ W ) <-> ( X .x. W ) = ( Z .x. Y ) )",
    cbase() + inb("Y", "yu") + [
        ("q0", "dvrcl", "b u d",
         "|- ( ( R e. Ring /\\ Z e. B /\\ W e. U ) -> ( Z ./ W ) e. B )"),
        ("q", "syl3anc", "rr z wu q0"),
        ("a", "dvreqmul", "b t u d rr x yu q"),
        ("c1", "crngdvmul", "b t u d c z wu Yb"),
        ("e", "eqeq1d", "c1",
         "|- ( ph -> ( ( ( Z ./ W ) .x. Y ) = X <-> "
         "( ( Z .x. Y ) ./ W ) = X ) )"),
        ("zy", "ringcld", "b t rr z Yb"),
        ("g", "dvreqmul", "b t u d rr zy wu x"),
        ("qed", "3bitrd", "a e g"),
    ],
)

crngmulinveq = thm(
    "crngmulinveq", "Units.mul_inv_eq_mul_inv_iff", UBASIC,
    "Two elements of a commutative ring times inverses of units are equal "
    "iff the cross products are equal.  Compare ~ crngdveqdv .",
    "b t u i c x yu z wu",
    "( ( X .x. ( I ` Y ) ) = ( Z .x. ( I ` W ) ) <-> "
    "( X .x. W ) = ( Z .x. Y ) )",
    eqid("d", DV) + [
        ("v0", "dvrval", "b t u i d",
         f"|- ( ( X e. B /\\ Y e. U ) -> "
         f"( X {DV} Y ) = ( X .x. ( I ` Y ) ) )"),
        ("v", "syl2anc", "x yu v0"),
        ("s0", "dvrval", "b t u i d",
         f"|- ( ( Z e. B /\\ W e. U ) -> "
         f"( Z {DV} W ) = ( Z .x. ( I ` W ) ) )"),
        ("s", "syl2anc", "z wu s0"),
        ("e", "eqeq12d", "v s"),
        ("c1", "crngdveqdv", "b t u d c x yu z wu"),
        ("qed", "bitr3d", "e c1"),
    ],
)


def crngdvop(label, name, text, op, hyp, ref, refsteps):
    """Adds or subtracts two quotients by units of a commutative ring."""
    yw = "( Y .x. W )"
    num = f"( ( X .x. W ) {op} ( Y .x. Z ) )"
    split = (f"( ( ( X .x. W ) ./ {yw} ) {op} "
             f"( ( Y .x. Z ) ./ {yw} ) )")
    return thm(
        label, name, RUNITS, text, f"b t u {hyp} d c x yu z wu",
        f"( ( X ./ Y ) {op} ( Z ./ W ) ) = ( {num} ./ {yw} )",
        cbase() + inb("Y", "yu") + inb("W", "wu") + [
            ("yw0", "unitmulcl", "u t",
             f"|- ( ( R e. Ring /\\ Y e. U /\\ W e. U ) -> {yw} e. U )"),
            ("yw", "syl3anc", "rr yu wu yw0"),
            ("xw", "ringcld", "b t rr x Wb"),
            ("yz", "ringcld", "b t rr Yb z"),
        ] + refsteps(num, split, yw)
        + mdmr("m1", "X", "x", "Y", "yu", "Yb", "W", "wu", "Wb") + [
            ("c1", "crngcomd", "b t c Yb z"),
            ("c2", "crngcomd", "b t c Yb Wb"),
            ("c3", "oveq12d", "c1 c2",
             "|- ( ph -> ( ( Y .x. Z ) ./ ( Y .x. W ) ) = "
             "( ( Z .x. Y ) ./ ( W .x. Y ) ) )"),
        ] + mdmr("m2", "Z", "z", "W", "wu", "Wb", "Y", "yu", "Yb") + [
            ("c4", "eqtrd", "c3 m2"),
            ("e", "oveq12d", "m1 c4",
             f"|- ( ph -> {split} = ( ( X ./ Y ) {op} ( Z ./ W ) ) )"),
            ("g", "eqtrd", "a e"),
            ("qed", "eqcomd", "g"),
        ],
    )


crngdvadd = crngdvop(
    "crngdvadd", "Units.divp_add_divp",
    "Add two quotients by units of a commutative ring over the product of "
    "the units.  Compare ~ rdivmuldivd .",
    ".+", "p", "dvrdir",
    lambda num, split, yw: [
        ("a0", "dvrdir", "b u p d",
         "|- ( ( R e. Ring /\\ ( ( X .x. W ) e. B /\\ ( Y .x. Z ) e. B /\\ "
         f"{yw} e. U ) ) -> ( {num} ./ {yw} ) = {split} )"),
        ("a", "syl13anc", "rr xw yz yw a0"),
    ],
)

crngdvsub = crngdvop(
    "crngdvsub", "Units.divp_sub_divp",
    "Subtract two quotients by units of a commutative ring over the "
    "product of the units.  Compare ~ crngdvadd .",
    ".-", "m", "dvrsubdir",
    lambda num, split, yw: [
        ("a", "dvrsubdir", "b u d m rr xw yz yw"),
    ],
)

# Fields.


def fld(label, name, module, text, hyps, concl, units, steps):
    """A field theorem: converts the nonzero elements ` units ` to units."""
    pre = fbase()
    for v in units:
        pre = pre + unit(v, v.lower(), v.lower() + "0")
    return thm(label, name, module, text, hyps, concl, pre + steps)


fldmuldvcanl = fld(
    "fldmuldvcanl", "mul_div_cancel_left₀", GDEFS,
    "In a field, a product divided by its nonzero left factor is the right "
    "factor.  Compare ~ drngdvcan3 .",
    "b 0 t d f x x0 y", "( ( X .x. Y ) ./ X ) = Y", [], [
        ("a", "crngcomd", "b t cr x y"),
        ("e", "oveq1d", "a",
         "|- ( ph -> ( ( X .x. Y ) ./ X ) = ( ( Y .x. X ) ./ X ) )"),
        ("g", "drngdvcan3", "b 0 t d r y x x0"),
        ("qed", "eqtrd", "e g"),
    ],
)

flddvcan2 = fld(
    "flddvcan2", "mul_div_cancel₀", GUNITS,
    "In a field, a nonzero element times a quotient by it is the dividend.  "
    "Compare ~ drngdvcan1 .",
    "b 0 t d f x x0 y", "( X .x. ( Y ./ X ) ) = Y", ["X"], [
        ("q0", "dvrcl", "b u d",
         f"|- ( ( R e. Ring /\\ Y e. B /\\ X e. {UN} ) -> "
         "( Y ./ X ) e. B )"),
        ("q", "syl3anc", "rr y Xu q0"),
        ("a", "crngcomd", "b t cr x q"),
        ("g", "drngdvcan1", "b 0 t d r y x x0"),
        ("qed", "eqtrd", "a g"),
    ],
)

flddvcan5l = fld(
    "flddvcan5l", "mul_div_mul_left", GUNITS,
    "Cancel a common nonzero left factor of the dividend and the divisor in "
    "a field.  In Mathlib the divisor may be zero as well, since there the "
    "inverse of zero is zero.  Compare ~ drngdvcan5 .",
    "b 0 t d f x y y0 z z0", "( ( Z .x. X ) ./ ( Z .x. Y ) ) = ( X ./ Y )",
    [], [
        ("a1", "crngcomd", "b t cr z x"),
        ("a2", "crngcomd", "b t cr z y"),
        ("a", "oveq12d", "a1 a2",
         "|- ( ph -> ( ( Z .x. X ) ./ ( Z .x. Y ) ) = "
         "( ( X .x. Z ) ./ ( Y .x. Z ) ) )"),
        ("g", "drngdvcan5", "b 0 t d r x y y0 z z0"),
        ("qed", "eqtrd", "a g"),
    ],
)

flddveqdv = fld(
    "flddveqdv", "div_eq_div_iff", GUNITS,
    "Two quotients by nonzero elements of a field are equal iff the cross "
    "products are equal.  Compare ~ crngdveqdv .",
    "b 0 t d f x y y0 z w w0",
    "( ( X ./ Y ) = ( Z ./ W ) <-> ( X .x. W ) = ( Z .x. Y ) )",
    ["Y", "W"], [("qed", "crngdveqdv", "b t u d cr x Yu z Wu")],
)

fldmulinveq = fld(
    "fldmulinveq", "mul_inv_eq_mul_inv_iff", GUNITS,
    "Two elements of a field times inverses of nonzero elements are equal "
    "iff the cross products are equal.  Compare ~ crngmulinveq .",
    "b 0 t i f x y y0 z w w0",
    "( ( X .x. ( I ` Y ) ) = ( Z .x. ( I ` W ) ) <-> "
    "( X .x. W ) = ( Z .x. Y ) )",
    ["Y", "W"], [("qed", "crngmulinveq", "b t u i cr x Yu z Wu")],
)

flddvdvcan = fld(
    "flddvdvcan", "div_div_cancel₀", GUNITS,
    "Dividing a nonzero element of a field by a quotient of it gives the "
    "divisor of that quotient.  In Mathlib the inner divisor may be zero as "
    "well, since there the inverse of zero is zero.",
    "b 0 d f x x0 y y0", "( X ./ ( X ./ Y ) ) = Y", ["X", "Y"],
    eqid("t", T) + [
        ("q0", "unitdvcl", "u d",
         f"|- ( ( R e. Ring /\\ X e. {UN} /\\ Y e. {UN} ) -> "
         f"( X ./ Y ) e. {UN} )"),
        ("q", "syl3anc", "rr Xu Yu q0"),
        ("e", "dvreqmul", "b t u d rr x q y"),
        ("g", "flddvcan2", "b 0 t d f y y0 x"),
        ("qed", "mpbird", "g e"),
    ],
)

flddvmcan = fld(
    "flddvmcan", "div_mul_cancel_left₀", GUNITS,
    "Dividing a nonzero element of a field by a product starting with it "
    "gives the inverse of the other factor.  Compare ~ drngdvmcan .",
    "b 0 t i d f x x0 y y0", "( X ./ ( X .x. Y ) ) = ( I ` Y )", [], [
        ("a", "crngcomd", "b t cr x y"),
        ("e", "oveq2d", "a",
         "|- ( ph -> ( X ./ ( X .x. Y ) ) = ( X ./ ( Y .x. X ) ) )"),
        ("g", "drngdvmcan", "b 0 t i d r y y0 x x0"),
        ("qed", "eqtrd", "e g"),
    ],
)

flddvdvcanl = fld(
    "flddvdvcanl", "div_div_cancel_left₀", GUNITS,
    "Dividing a quotient by its nonzero dividend in a field gives the "
    "inverse of the divisor.",
    "b 0 i d f x x0 y y0", "( ( X ./ Y ) ./ X ) = ( I ` Y )", ["X", "Y"],
    eqid("t", T) + [
        ("a", "dvrdiv", "b t u d rr x Yu Xu"),
        ("g", "flddvmcan", "b 0 t i d f x x0 y y0"),
        ("qed", "eqtrd", "a g"),
    ],
)

flddvmul = fld(
    "flddvmul", "div_mul_eq_mul_div", GRP,
    "In a field, a quotient by a nonzero element times an element is the "
    "product divided by the nonzero element.  Compare ~ crngdvmul .",
    "b 0 t d f x y y0 z", "( ( X ./ Y ) .x. Z ) = ( ( X .x. Z ) ./ Y )",
    ["Y"], [("qed", "crngdvmul", "b t u d cr x Yu z")],
)

flddv32 = fld(
    "flddv32", "mul_comm_div", GRP,
    "In a field, move a right factor of a quotient by a nonzero element "
    "into the dividend.  Compare ~ flddvmul .",
    "b 0 t d f x y y0 z", "( ( X ./ Y ) .x. Z ) = ( X .x. ( Z ./ Y ) )",
    ["Y"], [
        ("a", "flddvmul", "b 0 t d f x y y0 z"),
        ("e0", "dvrass", "b u d t",
         f"|- ( ( R e. Ring /\\ ( X e. B /\\ Z e. B /\\ Y e. {UN} ) ) -> "
         "( ( X .x. Z ) ./ Y ) = ( X .x. ( Z ./ Y ) ) )"),
        ("e", "syl13anc", "rr x z Yu e0"),
        ("qed", "eqtrd", "a e"),
    ],
)

flddvdv1 = fld(
    "flddvdv1", "div_div", GRP,
    "In a field, dividing twice by nonzero elements is dividing by their "
    "product.  Compare ~ dvrdiv .",
    "b 0 t d f x y y0 z z0", "( ( X ./ Y ) ./ Z ) = ( X ./ ( Y .x. Z ) )",
    ["Y", "Z"], [
        ("a", "dvrdiv", "b t u d rr x Yu Zu"),
        ("c", "crngcomd", "b t cr z y"),
        ("e", "oveq2d", "c",
         "|- ( ph -> ( X ./ ( Z .x. Y ) ) = ( X ./ ( Y .x. Z ) ) )"),
        ("qed", "eqtrd", "a e"),
    ],
)

fldmuldvdv = fld(
    "fldmuldvdv", "div_mul_div_comm", GRP,
    "Multiply two quotients by nonzero elements of a field.  Compare "
    "~ rdivmuldivd .",
    "b 0 t d f x y y0 z w w0",
    "( ( X ./ Y ) .x. ( Z ./ W ) ) = ( ( X .x. Z ) ./ ( Y .x. W ) )",
    ["Y", "W"], eqid("p", "( +g ` R )") + [
        ("qed", "rdivmuldivd", "b u p d t cr x Yu z Wu"),
    ],
)

flddvadd = fld(
    "flddvadd", "div_add_div", FIELD,
    "Add two quotients by nonzero elements of a field over the product of "
    "the divisors.  Compare ~ crngdvadd .",
    "b 0 t p d f x y y0 z w w0",
    "( ( X ./ Y ) .+ ( Z ./ W ) ) = "
    "( ( ( X .x. W ) .+ ( Y .x. Z ) ) ./ ( Y .x. W ) )",
    ["Y", "W"], [("qed", "crngdvadd", "b t u p d cr x Yu z Wu")],
)

flddvsub = fld(
    "flddvsub", "div_sub_div", FIELD,
    "Subtract two quotients by nonzero elements of a field over the product "
    "of the divisors.  Compare ~ crngdvsub .",
    "b 0 t m d f x y y0 z w w0",
    "( ( X ./ Y ) .- ( Z ./ W ) ) = "
    "( ( ( X .x. W ) .- ( Y .x. Z ) ) ./ ( Y .x. W ) )",
    ["Y", "W"], [("qed", "crngdvsub", "b t u m d cr x Yu z Wu")],
)

ALL = [
    drngmulinveq1, drnginvmuleq1, drnglinveq, drngrinveq, drngeqmulinv,
    drngeqinvmul, drngdv11, drngdvcan5, drngmul1dv, drng1dvmul,
    drngmulmuldv, drng0dv, crngdvmul, crngdveqdv, crngmulinveq, crngdvadd,
    crngdvsub, fldmuldvcanl, flddvcan2, flddvcan5l, flddveqdv, fldmulinveq,
    flddvdvcan, flddvmcan, flddvdvcanl, flddvmul, flddv32, flddvdv1,
    fldmuldvdv, flddvadd, flddvsub,
]
