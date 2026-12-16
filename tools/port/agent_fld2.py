"""More field and commutative ring unit identities, from Mathlib."""
AUTHOR = "opus"
GUNITS = "Mathlib.Algebra.GroupWithZero.Units.Basic"
UBASIC = "Mathlib.Algebra.Group.Units.Basic"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "0": "|- .0. = ( 0g ` R )",
    "t": "|- .x. = ( .r ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "u": "|- U = ( Unit ` R )",
    "i": "|- I = ( invr ` R )",
    "d": "|- ./ = ( /r ` R )",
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


def fld(label, name, module, text, hyps, concl, units, steps):
    """A field theorem: converts the nonzero elements ` units ` to units."""
    pre = eqid("u", UN) + [
        ("r", "flddrngd", "f"), ("rr", "drngringd", "r"),
        ("cr", "fldcrngd", "f"),
    ]
    for v in units:
        pre = pre + unit(v, v.lower(), v.lower() + "0")
    return thm(label, name, module, text, hyps, concl, pre + steps)


def dvcl(n, a, ha, b, hbu):
    """Proves ` ( a ./ b ) e. B ` as step ` n ` for a unit ` b `."""
    return [
        (n + "0", "dvrcl", "b u d",
         f"|- ( ( R e. Ring /\\ {a} e. B /\\ {b} e. {UN} ) -> "
         f"( {a} ./ {b} ) e. B )"),
        (n, "syl3anc", f"rr {ha} {hbu} {n}0"),
    ]


crnginvmuleq = thm(
    "crnginvmuleq", "Units.inv_mul_eq_inv_mul_iff", UBASIC,
    "Two products of inverses of units of a commutative ring with elements "
    "are equal iff the cross products are equal.  Compare "
    "~ crngmulinveq .",
    "b t u i c x yu z wu",
    "( ( ( I ` Y ) .x. X ) = ( ( I ` W ) .x. Z ) <-> "
    "( X .x. W ) = ( Z .x. Y ) )",
    [
        ("rr", "crngringd", "c"),
        ("iy0", "ringinvcl", "u i b",
         "|- ( ( R e. Ring /\\ Y e. U ) -> ( I ` Y ) e. B )"),
        ("iy", "syl2anc", "rr yu iy0"),
        ("iw0", "ringinvcl", "u i b",
         "|- ( ( R e. Ring /\\ W e. U ) -> ( I ` W ) e. B )"),
        ("iw", "syl2anc", "rr wu iw0"),
        ("a1", "crngcomd", "b t c iy x"),
        ("a2", "crngcomd", "b t c iw z"),
        ("e", "eqeq12d", "a1 a2"),
        ("g", "crngmulinveq", "b t u i c x yu z wu"),
        ("qed", "bitrd", "e g"),
    ],
)

fldinvmuleq = fld(
    "fldinvmuleq", "inv_mul_eq_inv_mul_iff", GUNITS,
    "Two products of inverses of nonzero elements of a field with elements "
    "are equal iff the cross products are equal.  Compare "
    "~ fldmulinveq .",
    "b 0 t i f x y y0 z w w0",
    "( ( ( I ` Y ) .x. X ) = ( ( I ` W ) .x. Z ) <-> "
    "( X .x. W ) = ( Z .x. Y ) )",
    ["Y", "W"], [("qed", "crnginvmuleq", "b t u i cr x Yu z Wu")],
)

flddvdvcanl2 = fld(
    "flddvdvcanl2", "div_div_div_cancel_left₀", GUNITS,
    "Cancel a common nonzero dividend of two quotients in a field.  In "
    "Mathlib the two divisors may be zero, since there the inverse of zero "
    "is zero.  Compare ~ drngdvdvcan .",
    "b 0 d f x x0 y y0 z z0", "( ( Z ./ X ) ./ ( Z ./ Y ) ) = ( Y ./ X )",
    ["X", "Y", "Z"], eqid("t", T) + [
        ("q0", "unitdvcl", "u d",
         f"|- ( ( R e. Ring /\\ Z e. {UN} /\\ Y e. {UN} ) -> "
         f"( Z ./ Y ) e. {UN} )"),
        ("q", "syl3anc", "rr Zu Yu q0"),
    ] + dvcl("yx", "Y", "y", "X", "Xu") + dvcl("zx", "Z", "z", "X", "Xu")
    + dvcl("zy", "Z", "z", "Y", "Yu") + [
        ("e", "dvreqmul", "b t u d rr zx q yx"),
        ("c1", "crngcomd", "b t cr yx zy"),
        ("g", "drngdvmuldv", "b 0 t d r z y y0 x x0"),
        ("h", "eqtrd", "c1 g"),
        ("qed", "mpbird", "h e"),
    ],
)

flddmdcan = fld(
    "flddmdcan", "div_mul_div_cancel₀'", GUNITS,
    "In a field, a quotient by a nonzero element times a quotient of that "
    "element is the outer quotient.  Compare ~ drngdvmuldv .",
    "b 0 t d f x x0 y y0 z", "( ( X ./ Y ) .x. ( Z ./ X ) ) = ( Z ./ Y )",
    ["X", "Y"], dvcl("xy", "X", "x", "Y", "Yu")
    + dvcl("zx", "Z", "z", "X", "Xu") + [
        ("c1", "crngcomd", "b t cr xy zx"),
        ("g", "drngdvmuldv", "b 0 t d r z x x0 y y0"),
        ("qed", "eqtrd", "c1 g"),
    ],
)

flddveqdv23 = fld(
    "flddveqdv23", "div_eq_div_iff_div_eq_div'", GUNITS,
    "Swap the divisor of the first quotient and the dividend of the second "
    "in an equation of quotients by nonzero elements of a field.  In "
    "Mathlib the last divisor may be zero, since there the inverse of zero "
    "is zero.  Compare ~ ablsubeqsub23 .",
    "b 0 d f x y y0 z z0 w w0",
    "( ( X ./ Y ) = ( Z ./ W ) <-> ( X ./ Z ) = ( Y ./ W ) )",
    [], eqid("t", T) + [
        ("a", "flddveqdv", "b 0 t d f x y y0 z w w0"),
        ("g", "flddveqdv", "b 0 t d f x z z0 y w w0"),
        ("c1", "crngcomd", "b t cr z y"),
        ("e", "eqeq2d", "c1",
         f"|- ( ph -> ( ( X {T} W ) = ( Z {T} Y ) <-> "
         f"( X {T} W ) = ( Y {T} Z ) ) )"),
        ("h", "bitrd", "a e"),
        ("qed", "bitr4d", "h g"),
    ],
)

fld1dvmcan = fld(
    "fld1dvmcan", "div_helper", GUNITS,
    "In a field, the ring unity divided by a product of nonzero elements, "
    "times the left factor, is the ring unity divided by the right factor.  "
    "In Mathlib the right factor may be zero, since there the inverse of "
    "zero is zero.  Compare ~ flddvmcan .",
    "b 0 t o d f x x0 y y0",
    "( ( .1. ./ ( X .x. Y ) ) .x. X ) = ( .1. ./ Y )",
    ["Y"], eqid("i", J) + [
        ("one", "ringidcld", "b o rr"),
        ("xy", "ringcld", "b t rr x y"),
        ("n0a", "drngmulne0", "b 0 t r x y"),
        ("n0b", "jca", "x0 y0"),
        ("n0", "mpbird", "n0b n0a"),
        ("a", "flddvmul", "b 0 t d f one xy n0 x"),
        ("l", "ringlidmd", "b t o rr x"),
        ("l2", "oveq1d", "l",
         "|- ( ph -> ( ( .1. .x. X ) ./ ( X .x. Y ) ) = "
         "( X ./ ( X .x. Y ) ) )"),
        ("m", "flddvmcan", "b 0 t i d f x x0 y y0"),
        ("v0", "ringinvdv", "b u d o i",
         f"|- ( ( R e. Ring /\\ Y e. {UN} ) -> "
         f"( {J} ` Y ) = ( .1. ./ Y ) )"),
        ("v", "syl2anc", "rr Yu v0"),
        ("s", "3eqtrd", "a l2 m"),
        ("qed", "eqtrd", "s v"),
    ],
)

ALL = [
    crnginvmuleq, fldinvmuleq, flddvdvcanl2, flddmdcan, flddveqdv23,
    fld1dvmcan,
]
