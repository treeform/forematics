"""Division ring identities and ring unit lemmas, from Mathlib."""
AUTHOR = "opus"
GDEFS = "Mathlib.Algebra.GroupWithZero.Defs"
GBASIC = "Mathlib.Algebra.GroupWithZero.Basic"
GUNITS = "Mathlib.Algebra.GroupWithZero.Units.Basic"
DIVINV = "Mathlib.Algebra.Group.DivInvMonoid"
RUNITS = "Mathlib.Algebra.Ring.Units"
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
    "rr": "|- ( ph -> R e. Ring )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "z": "|- ( ph -> Z e. B )",
    "x0": "|- ( ph -> X =/= .0. )",
    "y0": "|- ( ph -> Y =/= .0. )",
    "z0": "|- ( ph -> Z =/= .0. )",
    "zu": "|- ( ph -> Z e. U )",
}

# Internal stand-ins for symbols that do not occur in a statement.
UN = "( Unit ` R )"
T = "( .r ` R )"
J = "( invr ` R )"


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


def base():
    """Supplies ` U ` as the unit group and that ` R ` is a ring."""
    return eqid("u", UN) + [("rr", "drngringd", "r")]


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


def cancel(label, lean, module, text, concl, ref):
    """A division ring form of one of the unit cancellation laws."""
    return thm(
        label, lean, module, text, "b 0 t i r x x0 y", concl,
        base() + unit("X", "x", "x0") + [
            ("qed", ref, "b t u i rr Xu y"),
        ],
    )


drngasscan1 = cancel(
    "drngasscan1", "mul__inv__cancel__left<HTML>&#8320;</HTML>", GDEFS,
    "Cancel a nonzero element against its inverse on the left of a product "
    "in a division ring.  Compare ~ unitasscan1 .",
    "( X .x. ( ( I ` X ) .x. Y ) ) = Y", "unitasscan1",
)

drngasscan2 = cancel(
    "drngasscan2", "inv__mul__cancel__right<HTML>&#8320;</HTML>", GBASIC,
    "Cancel the inverse of a nonzero element against the element on the "
    "right of a product in a division ring.  Compare ~ unitasscan2 .",
    "( ( Y .x. ( I ` X ) ) .x. X ) = Y", "unitasscan2",
)

drngasscan3 = cancel(
    "drngasscan3", "inv__mul__cancel__left<HTML>&#8320;</HTML>", GBASIC,
    "Cancel the inverse of a nonzero element against the element on the "
    "left of a product in a division ring.  Compare ~ unitasscan3 .",
    "( ( I ` X ) .x. ( X .x. Y ) ) = Y", "unitasscan3",
)

drngasscan4 = cancel(
    "drngasscan4", "mul__inv__cancel__right<HTML>&#8320;</HTML>", GDEFS,
    "Cancel a nonzero element against its inverse on the right of a "
    "product in a division ring.  Compare ~ unitasscan4 .",
    "( ( Y .x. X ) .x. ( I ` X ) ) = Y", "unitasscan4",
)

drnginvinv = thm(
    "drnginvinv", "inv__inv", DIVINV,
    "The inverse of the inverse of a nonzero element of a division ring is "
    "the element.  Compare ~ unitinvinv .",
    "b 0 i r x x0", "( I ` ( I ` X ) ) = X",
    base() + unit("X", "x", "x0") + [
        ("a", "unitinvinv", "u i",
         f"|- ( ( R e. Ring /\\ X e. {UN} ) -> ( I ` ( I ` X ) ) = X )"),
        ("qed", "syl2anc", "rr Xu a"),
    ],
)

drngdvid = thm(
    "drngdvid", "div__self", GUNITS,
    "A nonzero element of a division ring divided by itself is the ring "
    "unity.  Compare ~ dvrid .",
    "b 0 o d r x x0", "( X ./ X ) = .1.",
    base() + unit("X", "x", "x0") + [
        ("a", "dvrid", "u d o",
         f"|- ( ( R e. Ring /\\ X e. {UN} ) -> ( X ./ X ) = .1. )"),
        ("qed", "syl2anc", "rr Xu a"),
    ],
)

drngdveq1 = thm(
    "drngdveq1", "div__eq__one__iff__eq", GUNITS,
    "A quotient by a nonzero element of a division ring is the ring unity "
    "iff the dividend equals the divisor.  Compare ~ dvreq1 .",
    "b 0 o d r x y y0", "( ( X ./ Y ) = .1. <-> X = Y )",
    base() + unit("Y", "y", "y0") + [
        ("a", "dvreq1", "b u d o",
         f"|- ( ( R e. Ring /\\ X e. B /\\ Y e. {UN} ) -> "
         "( ( X ./ Y ) = .1. <-> X = Y ) )"),
        ("qed", "syl3anc", "rr x Yu a"),
    ],
)

drngdvcan3 = thm(
    "drngdvcan3", "mul__div__cancel__right<HTML>&#8320;</HTML>", GDEFS,
    "Multiplying by a nonzero element of a division ring and then dividing "
    "by it gives back the original element.  Compare ~ dvrcan3 .",
    "b 0 t d r x y y0", "( ( X .x. Y ) ./ Y ) = X",
    base() + unit("Y", "y", "y0") + [
        ("a", "dvrcan3", "b u d t",
         f"|- ( ( R e. Ring /\\ X e. B /\\ Y e. {UN} ) -> "
         "( ( X .x. Y ) ./ Y ) = X )"),
        ("qed", "syl3anc", "rr x Yu a"),
    ],
)

drngdvcan1 = thm(
    "drngdvcan1", "div__mul__cancel<HTML>&#8320;</HTML>", GUNITS,
    "Dividing by a nonzero element of a division ring and then multiplying "
    "by it gives back the original element.  Compare ~ dvrcan1 .",
    "b 0 t d r x y y0", "( ( X ./ Y ) .x. Y ) = X",
    base() + unit("Y", "y", "y0") + [
        ("a", "dvrcan1", "b u d t",
         f"|- ( ( R e. Ring /\\ X e. B /\\ Y e. {UN} ) -> "
         "( ( X ./ Y ) .x. Y ) = X )"),
        ("qed", "syl3anc", "rr x Yu a"),
    ],
)

drngdveq = thm(
    "drngdveq", "div__eq__iff", GUNITS,
    "A quotient by a nonzero element of a division ring equals an element "
    "iff the dividend is that element times the divisor.  Compare "
    "~ dvreqmul .",
    "b 0 t d r x y y0 z", "( ( X ./ Y ) = Z <-> X = ( Z .x. Y ) )",
    base() + unit("Y", "y", "y0") + [
        ("a", "dvreqmul", "b t u d rr x Yu z"),
        ("c", "eqcom", "", "|- ( ( Z .x. Y ) = X <-> X = ( Z .x. Y ) )"),
        ("qed", "bitrdi", "a c"),
    ],
)

drnginvmuleq = thm(
    "drnginvmuleq", "inv__mul__eq__iff__eq__mul<HTML>&#8320;</HTML>", GUNITS,
    "Move the inverse of a nonzero element of a division ring across an "
    "equation, on the left.  Compare ~ unitinvmuleq .",
    "b 0 t i r x x0 y z", "( ( ( I ` X ) .x. Y ) = Z <-> Y = ( X .x. Z ) )",
    base() + unit("X", "x", "x0") + [
        ("qed", "unitinvmuleq", "b t u i rr Xu y z"),
    ],
)

drngmulinveq = thm(
    "drngmulinveq", "mul__inv__eq__iff__eq__mul<HTML>&#8320;</HTML>", GUNITS,
    "Move the inverse of a nonzero element of a division ring across an "
    "equation, on the right.  Compare ~ unitmulinveq .",
    "b 0 t i r x x0 y z", "( ( Y .x. ( I ` X ) ) = Z <-> Y = ( Z .x. X ) )",
    base() + unit("X", "x", "x0") + [
        ("qed", "unitmulinveq", "b t u i rr Xu y z"),
    ],
)

drngdvn0 = thm(
    "drngdvn0", "div__ne__zero", GUNITS,
    "The quotient of two nonzero elements of a division ring is nonzero.",
    "b 0 d r x x0 y y0", "( X ./ Y ) =/= .0.",
    base() + unit("X", "x", "x0") + unit("Y", "y", "y0") + [
        ("a0", "unitdvcl", "u d",
         f"|- ( ( R e. Ring /\\ X e. {UN} /\\ Y e. {UN} ) -> "
         f"( X ./ Y ) e. {UN} )"),
        ("a", "syl3anc", "rr Xu Yu a0"),
        ("c0", "drngunit", "b u 0",
         f"|- ( R e. DivRing -> ( ( X ./ Y ) e. {UN} <-> "
         "( ( X ./ Y ) e. B /\\ ( X ./ Y ) =/= .0. ) ) )"),
        ("c", "syl", "r c0"),
        ("e", "mpbid", "a c"),
        ("qed", "simprd", "e"),
    ],
)

JY = f"( {J} ` Y )"

drngdveq0 = thm(
    "drngdveq0", "div__eq__zero__iff", GUNITS,
    "A quotient by a nonzero element of a division ring is zero iff the "
    "dividend is zero.  In Mathlib the divisor may be zero as well, since "
    "there the inverse of zero is zero.",
    "b 0 d r x y y0", "( ( X ./ Y ) = .0. <-> X = .0. )",
    base() + eqid("t", T) + eqid("i", J) + unit("Y", "y", "y0") + [
        ("v0", "dvrval", "b t u i d",
         f"|- ( ( X e. B /\\ Y e. {UN} ) -> "
         f"( X ./ Y ) = ( X {T} {JY} ) )"),
        ("v", "syl2anc", "x Yu v0"),
        ("e", "eqeq1d", "v",
         f"|- ( ph -> ( ( X ./ Y ) = .0. <-> ( X {T} {JY} ) = .0. ) )"),
        ("yi", "drnginvrcld", "b 0 i r y y0"),
        ("yn0", "drnginvrn0", "b 0 i",
         f"|- ( ( R e. DivRing /\\ Y e. B /\\ Y =/= .0. ) -> {JY} =/= .0. )"),
        ("yn", "syl3anc", "r y y0 yn0"),
        ("c", "drngmuleq0", "b 0 t r x yi yn"),
        ("qed", "bitrd", "e c"),
    ],
)

drngdvmcan = thm(
    "drngdvmcan", "div__mul__cancel__right<HTML>&#8320;</HTML>", GUNITS,
    "Dividing a nonzero element of a division ring by a product ending in "
    "it gives the inverse of the other factor.",
    "b 0 t i d r x x0 y y0", "( Y ./ ( X .x. Y ) ) = ( I ` X )",
    base() + unit("X", "x", "x0") + unit("Y", "y", "y0") + [
        ("m0", "unitmulcl", "u t",
         f"|- ( ( R e. Ring /\\ X e. {UN} /\\ Y e. {UN} ) -> "
         f"( X .x. Y ) e. {UN} )"),
        ("m", "syl3anc", "rr Xu Yu m0"),
        ("xi", "drnginvrcld", "b 0 i r x x0"),
        ("e", "dvreqmul", "b t u d rr y m xi"),
        ("c", "unitasscan3", "b t u i rr Xu y"),
        ("qed", "mpbird", "c e"),
    ],
)

drngdvdvcan = thm(
    "drngdvdvcan", "div__div__div__cancel__right<HTML>&#8320;</HTML>", GUNITS,
    "Dividing two quotients by the same nonzero element of a division "
    "ring cancels the common divisor.",
    "b 0 d r x y y0 z z0", "( ( X ./ Z ) ./ ( Y ./ Z ) ) = ( X ./ Y )",
    base() + eqid("t", T) + unit("Y", "y", "y0") + unit("Z", "z", "z0") + [
        ("q0", "unitdvcl", "u d",
         f"|- ( ( R e. Ring /\\ Y e. {UN} /\\ Z e. {UN} ) -> "
         f"( Y ./ Z ) e. {UN} )"),
        ("q", "syl3anc", "rr Yu Zu q0"),
        ("a", "dvrdiv", "b t u d rr x Zu q"),
        ("c0", "dvrcan1", "b u d t",
         f"|- ( ( R e. Ring /\\ Y e. B /\\ Z e. {UN} ) -> "
         f"( ( Y ./ Z ) {T} Z ) = Y )"),
        ("c", "syl3anc", "rr y Zu c0"),
        ("e", "oveq2d", "c",
         f"|- ( ph -> ( X ./ ( ( Y ./ Z ) {T} Z ) ) = ( X ./ Y ) )"),
        ("qed", "eqtrd", "a e"),
    ],
)

drngdvmuldv = thm(
    "drngdvmuldv", "div__mul__div__cancel<HTML>&#8320;</HTML>", GUNITS,
    "Multiplying a quotient by a nonzero element of a division ring by a "
    "quotient of that element cancels it.",
    "b 0 t d r x y y0 z z0",
    "( ( X ./ Y ) .x. ( Y ./ Z ) ) = ( X ./ Z )",
    base() + unit("Y", "y", "y0") + unit("Z", "z", "z0") + [
        ("q0", "dvrcl", "b u d",
         f"|- ( ( R e. Ring /\\ X e. B /\\ Y e. {UN} ) -> "
         "( X ./ Y ) e. B )"),
        ("q", "syl3anc", "rr x Yu q0"),
        ("a0", "dvrass", "b u d t",
         f"|- ( ( R e. Ring /\\ ( ( X ./ Y ) e. B /\\ Y e. B /\\ "
         f"Z e. {UN} ) ) -> ( ( ( X ./ Y ) .x. Y ) ./ Z ) = "
         "( ( X ./ Y ) .x. ( Y ./ Z ) ) )"),
        ("a", "syl13anc", "rr q y Zu a0"),
        ("c0", "dvrcan1", "b u d t",
         f"|- ( ( R e. Ring /\\ X e. B /\\ Y e. {UN} ) -> "
         "( ( X ./ Y ) .x. Y ) = X )"),
        ("c", "syl3anc", "rr x Yu c0"),
        ("e", "oveq1d", "c",
         "|- ( ph -> ( ( ( X ./ Y ) .x. Y ) ./ Z ) = ( X ./ Z ) )"),
        ("qed", "eqtr3d", "a e"),
    ],
)


def zb():
    """Derives ` Z e. B ` from ` Z e. U `."""
    return [
        ("Zb0", "unitcl", "b u", "|- ( Z e. U -> Z e. B )"),
        ("Zb", "syl", "zu Zb0"),
    ]


dvrladd = thm(
    "dvrladd", "Units.add__divp", RUNITS,
    "Add an element to a quotient by a unit by bringing it over the common "
    "denominator.  Compare ~ dvrdir .",
    "b t u p d rr x y zu",
    "( X .+ ( Y ./ Z ) ) = ( ( ( X .x. Z ) .+ Y ) ./ Z )",
    zb() + [
        ("xz", "ringcld", "b t rr x Zb"),
        ("a0", "dvrdir", "b u p d",
         "|- ( ( R e. Ring /\\ ( ( X .x. Z ) e. B /\\ Y e. B /\\ Z e. U ) ) "
         "-> ( ( ( X .x. Z ) .+ Y ) ./ Z ) = "
         "( ( ( X .x. Z ) ./ Z ) .+ ( Y ./ Z ) ) )"),
        ("a", "syl13anc", "rr xz y zu a0"),
        ("c0", "dvrcan3", "b u d t",
         "|- ( ( R e. Ring /\\ X e. B /\\ Z e. U ) -> "
         "( ( X .x. Z ) ./ Z ) = X )"),
        ("c", "syl3anc", "rr x zu c0"),
        ("e", "oveq1d", "c",
         "|- ( ph -> ( ( ( X .x. Z ) ./ Z ) .+ ( Y ./ Z ) ) = "
         "( X .+ ( Y ./ Z ) ) )"),
        ("f", "eqtrd", "a e"),
        ("qed", "eqcomd", "f"),
    ],
)

dvrradd = thm(
    "dvrradd", "Units.divp__add", RUNITS,
    "Add an element to a quotient by a unit by bringing it over the common "
    "denominator.  Compare ~ dvrdir .",
    "b t u p d rr x y zu",
    "( ( X ./ Z ) .+ Y ) = ( ( X .+ ( Y .x. Z ) ) ./ Z )",
    zb() + [
        ("yz", "ringcld", "b t rr y Zb"),
        ("a0", "dvrdir", "b u p d",
         "|- ( ( R e. Ring /\\ ( X e. B /\\ ( Y .x. Z ) e. B /\\ Z e. U ) ) "
         "-> ( ( X .+ ( Y .x. Z ) ) ./ Z ) = "
         "( ( X ./ Z ) .+ ( ( Y .x. Z ) ./ Z ) ) )"),
        ("a", "syl13anc", "rr x yz zu a0"),
        ("c0", "dvrcan3", "b u d t",
         "|- ( ( R e. Ring /\\ Y e. B /\\ Z e. U ) -> "
         "( ( Y .x. Z ) ./ Z ) = Y )"),
        ("c", "syl3anc", "rr y zu c0"),
        ("e", "oveq2d", "c",
         "|- ( ph -> ( ( X ./ Z ) .+ ( ( Y .x. Z ) ./ Z ) ) = "
         "( ( X ./ Z ) .+ Y ) )"),
        ("f", "eqtrd", "a e"),
        ("qed", "eqcomd", "f"),
    ],
)

dvrlsub = thm(
    "dvrlsub", "Units.sub__divp", RUNITS,
    "Subtract a quotient by a unit from an element by bringing it over the "
    "common denominator.  Compare ~ dvrsubdir .",
    "b t u m d rr x y zu",
    "( X .- ( Y ./ Z ) ) = ( ( ( X .x. Z ) .- Y ) ./ Z )",
    zb() + [
        ("xz", "ringcld", "b t rr x Zb"),
        ("a", "dvrsubdir", "b u d m rr xz y zu"),
        ("c0", "dvrcan3", "b u d t",
         "|- ( ( R e. Ring /\\ X e. B /\\ Z e. U ) -> "
         "( ( X .x. Z ) ./ Z ) = X )"),
        ("c", "syl3anc", "rr x zu c0"),
        ("e", "oveq1d", "c",
         "|- ( ph -> ( ( ( X .x. Z ) ./ Z ) .- ( Y ./ Z ) ) = "
         "( X .- ( Y ./ Z ) ) )"),
        ("f", "eqtrd", "a e"),
        ("qed", "eqcomd", "f"),
    ],
)

dvrrsub = thm(
    "dvrrsub", "Units.divp__sub", RUNITS,
    "Subtract an element from a quotient by a unit by bringing it over the "
    "common denominator.  Compare ~ dvrsubdir .",
    "b t u m d rr x y zu",
    "( ( X ./ Z ) .- Y ) = ( ( X .- ( Y .x. Z ) ) ./ Z )",
    zb() + [
        ("yz", "ringcld", "b t rr y Zb"),
        ("a", "dvrsubdir", "b u d m rr x yz zu"),
        ("c0", "dvrcan3", "b u d t",
         "|- ( ( R e. Ring /\\ Y e. B /\\ Z e. U ) -> "
         "( ( Y .x. Z ) ./ Z ) = Y )"),
        ("c", "syl3anc", "rr y zu c0"),
        ("e", "oveq2d", "c",
         "|- ( ph -> ( ( X ./ Z ) .- ( ( Y .x. Z ) ./ Z ) ) = "
         "( ( X ./ Z ) .- Y ) )"),
        ("f", "eqtrd", "a e"),
        ("qed", "eqcomd", "f"),
    ],
)

ALL = [
    drngasscan1, drngasscan2, drngasscan3, drngasscan4, drnginvinv,
    drngdvid, drngdveq1, drngdvcan3, drngdvcan1, drngdveq, drnginvmuleq,
    drngmulinveq, drngdvn0, drngdveq0, drngdvmcan, drngdvdvcan,
    drngdvmuldv, dvrladd, dvrradd, dvrlsub, dvrrsub,
]
