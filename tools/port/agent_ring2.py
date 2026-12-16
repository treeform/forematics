"""Commuting elements of a ring, from Mathlib's ` Commute ` lemmas."""
AUTHOR = "opus"
RCOMM = "Mathlib.Algebra.Ring.Commute"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "t": "|- .x. = ( .r ` R )",
    "p": "|- .+ = ( +g ` R )",
    "m": "|- .- = ( -g ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "n": "|- N = ( invg ` R )",
    "r": "|- ( ph -> R e. Ring )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "z": "|- ( ph -> Z e. B )",
    "xy": "|- ( ph -> ( X .x. Y ) = ( Y .x. X ) )",
    "xz": "|- ( ph -> ( X .x. Z ) = ( Z .x. X ) )",
    "yz": "|- ( ph -> ( Y .x. Z ) = ( Z .x. Y ) )",
}


def thm(label, lean, text, hyps, concl, steps):
    """Packs one theorem in deduction form."""
    return dict(
        label=label, lean=lean, module=RCOMM, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def dist(label, lean, text, op, hop, side, di, dir_, order):
    """A sum or difference commutes with an element that commutes with both
    of its terms; ` side ` says on which side the sum is."""
    if side == "r":
        hyps = f"b {hop} t r x y z xy xz"
        s = f"( Y {op} Z )"
        concl = f"( X .x. {s} ) = ( {s} .x. X )"
        steps = [
            ("a", di, f"{order} r x y z"),
            ("d", dir_, f"{order} r y z x"),
            ("e", "oveq12d", "xy xz",
             f"|- ( ph -> ( ( X .x. Y ) {op} ( X .x. Z ) ) = "
             f"( ( Y .x. X ) {op} ( Z .x. X ) ) )"),
        ]
    else:
        hyps = f"b {hop} t r x y z xz yz"
        s = f"( X {op} Y )"
        concl = f"( {s} .x. Z ) = ( Z .x. {s} )"
        steps = [
            ("a", dir_, f"{order} r x y z"),
            ("d", di, f"{order} r z x y"),
            ("e", "oveq12d", "xz yz",
             f"|- ( ph -> ( ( X .x. Z ) {op} ( Y .x. Z ) ) = "
             f"( ( Z .x. X ) {op} ( Z .x. Y ) ) )"),
        ]
    return thm(label, lean, text, hyps, concl, steps + [
        ("g", "eqtrd", "a e"),
        ("qed", "eqtr4d", "g d"),
    ])


ringcomaddr = dist(
    "ringcomaddr", "Commute.add__right",
    "An element of a ring that commutes with two elements commutes with "
    "their sum.",
    ".+", "p", "r", "ringdid", "ringdird", "b p t",
)

ringcomaddl = dist(
    "ringcomaddl", "Commute.add__left",
    "A sum of two elements of a ring that commute with an element commutes "
    "with that element.  Compare ~ ringcomaddr .",
    ".+", "p", "l", "ringdid", "ringdird", "b p t",
)

ringcomsubr = dist(
    "ringcomsubr", "Commute.sub__right",
    "An element of a ring that commutes with two elements commutes with "
    "their difference.  Compare ~ ringcomaddr .",
    ".-", "m", "r", "ringsubdi", "ringsubdir", "b t m",
)

ringcomsubl = dist(
    "ringcomsubl", "Commute.sub__left",
    "A difference of two elements of a ring that commute with an element "
    "commutes with that element.  Compare ~ ringcomaddl .",
    ".-", "m", "l", "ringsubdi", "ringsubdir", "b t m",
)

ringcomnegr = thm(
    "ringcomnegr", "Commute.neg__right",
    "An element of a ring that commutes with another element commutes with "
    "its negative.",
    "b t n r x y xy", "( X .x. ( N ` Y ) ) = ( ( N ` Y ) .x. X )",
    [
        ("a", "ringmneg2", "b t n r x y"),
        ("d", "ringmneg1", "b t n r y x"),
        ("e", "fveq2d", "xy",
         "|- ( ph -> ( N ` ( X .x. Y ) ) = ( N ` ( Y .x. X ) ) )"),
        ("g", "eqtrd", "a e"),
        ("qed", "eqtr4d", "g d"),
    ],
)

ringcomnegl = thm(
    "ringcomnegl", "Commute.neg__left",
    "The negative of an element of a ring that commutes with another "
    "element commutes with that element.  Compare ~ ringcomnegr .",
    "b t n r x y xy", "( ( N ` X ) .x. Y ) = ( Y .x. ( N ` X ) )",
    [
        ("a", "ringmneg1", "b t n r x y"),
        ("d", "ringmneg2", "b t n r y x"),
        ("e", "fveq2d", "xy",
         "|- ( ph -> ( N ` ( X .x. Y ) ) = ( N ` ( Y .x. X ) ) )"),
        ("g", "eqtrd", "a e"),
        ("qed", "eqtr4d", "g d"),
    ],
)


def negb(label, lean, text, concl, a, d):
    """Commuting with a negative is commuting with the element."""
    return thm(label, lean, text, "b t n r x y", concl, [
        ("a", a, "b t n r x y"),
        ("d", d, "b t n r y x"),
        ("e", "eqeq12d", "a d"),
        ("g", "ringgrpd", "r"),
        ("cx", "ringcld", "b t r x y"),
        ("cy", "ringcld", "b t r y x"),
        ("v", "grpinv11", "b n g cx cy"),
        ("qed", "bitrd", "e v"),
    ])


ringcomnegrb = negb(
    "ringcomnegrb", "Commute.neg__right__iff",
    "An element of a ring commutes with the negative of another element "
    "iff it commutes with that element.  Compare ~ ringcomnegr .",
    "( ( X .x. ( N ` Y ) ) = ( ( N ` Y ) .x. X ) <-> "
    "( X .x. Y ) = ( Y .x. X ) )",
    "ringmneg2", "ringmneg1",
)

ringcomneglb = negb(
    "ringcomneglb", "Commute.neg__left__iff",
    "The negative of an element of a ring commutes with another element "
    "iff the element commutes with it.  Compare ~ ringcomnegl .",
    "( ( ( N ` X ) .x. Y ) = ( Y .x. ( N ` X ) ) <-> "
    "( X .x. Y ) = ( Y .x. X ) )",
    "ringmneg1", "ringmneg2",
)

ringcomneg1r = thm(
    "ringcomneg1r", "Commute.neg__one__right",
    "Every element of a ring commutes with the negative of the ring unity.",
    "b t o n r x", "( X .x. ( N ` .1. ) ) = ( ( N ` .1. ) .x. X )",
    [
        ("a", "ringnegr", "b t o n r x"),
        ("d", "ringnegl", "b t o n r x"),
        ("qed", "eqtr4d", "a d"),
    ],
)

ringcomneg1l = thm(
    "ringcomneg1l", "Commute.neg__one__left",
    "The negative of the ring unity commutes with every element of a ring.  "
    "Compare ~ ringcomneg1r .",
    "b t o n r x", "( ( N ` .1. ) .x. X ) = ( X .x. ( N ` .1. ) )",
    [
        ("a", "ringnegl", "b t o n r x"),
        ("d", "ringnegr", "b t o n r x"),
        ("qed", "eqtr4d", "a d"),
    ],
)

ALL = [
    ringcomaddr, ringcomaddl, ringcomsubr, ringcomsubl, ringcomnegr,
    ringcomnegl, ringcomnegrb, ringcomneglb, ringcomneg1r, ringcomneg1l,
]
