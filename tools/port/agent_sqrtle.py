"""Square roots of nonnegative reals compared with reals and squares, in
deduction form."""
AUTHOR = "opus"
MSQ = "Mathlib.Analysis.Real.Sqrt"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def thm(label, lean, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=MSQ, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


AB0 = [("a", h("A")), ("a0", "|- ( ph -> 0 <_ A )"), ("b", h("B")),
       ("b0", "|- ( ph -> 0 <_ B )")]


def left(label, lean, text, rel, cmp):
    """Compares ` sqrt A ` with ` B ` through ` A ` and ` B ^ 2 ` ."""
    return thm(
        label, lean, text, AB0,
        f"|- ( ph -> ( ( sqrt ` A ) {rel} B <-> A {rel} ( B ^ 2 ) ) )",
        [
            ("b2", "resqcld", "b"),
            ("b20", "sqge0d", "b"),
            ("s", cmp, "a a0 b2 b20"),
            ("e", "sqrtsqd", "b b0"),
            ("e2", "breq2d", "e",
             f"|- ( ph -> ( ( sqrt ` A ) {rel} ( sqrt ` ( B ^ 2 ) ) <-> "
             f"( sqrt ` A ) {rel} B ) )"),
            ("r", "bitr2d", "s e2"),
        ],
    )


sqrtlesq2d = left(
    "sqrtlesq2d", "Real.sqrt__le__left",
    "The square root of a nonnegative real is at most a nonnegative real "
    "iff the first is at most the square of the second.  Compare "
    "~ sqrtsq2d .",
    "<_", "sqrtled",
)

sqrtltsq2d = left(
    "sqrtltsq2d", "Real.sqrt__lt",
    "The square root of a nonnegative real is less than a nonnegative real "
    "iff the first is less than the square of the second.  Compare "
    "~ sqrtsq2d .",
    "<", "sqrtltd",
)


def right(label, lean, text, rel, cmp):
    """Compares ` A ` with ` sqrt B ` through ` A ^ 2 ` and ` B ` ."""
    return thm(
        label, lean, text, AB0,
        f"|- ( ph -> ( A {rel} ( sqrt ` B ) <-> ( A ^ 2 ) {rel} B ) )",
        [
            ("a2", "resqcld", "a"),
            ("a20", "sqge0d", "a"),
            ("s", cmp, "a2 a20 b b0"),
            ("e", "sqrtsqd", "a a0"),
            ("e2", "breq1d", "e",
             f"|- ( ph -> ( ( sqrt ` ( A ^ 2 ) ) {rel} ( sqrt ` B ) <-> "
             f"A {rel} ( sqrt ` B ) ) )"),
            ("r", "bitr2d", "s e2"),
        ],
    )


lesqrtd = right(
    "lesqrtd", "Real.le__sqrt",
    "A nonnegative real is at most the square root of a nonnegative real "
    "iff its square is at most that real.  Compare ~ sqrtsq2d .",
    "<_", "sqrtled",
)

ltsqrtd = right(
    "ltsqrtd", "Real.lt__sqrt",
    "A nonnegative real is less than the square root of a nonnegative real "
    "iff its square is less than that real.  Compare ~ sqrtsq2d .",
    "<", "sqrtltd",
)

abslesqrtd = thm(
    "abslesqrtd", "Real.abs__le__sqrt",
    "If the square of a real is at most another real, its absolute value is "
    "at most the square root of the other.  Compare ~ absred .",
    [("a", h("A")), ("b", h("B")), ("ab", "|- ( ph -> ( A ^ 2 ) <_ B )")],
    "|- ( ph -> ( abs ` A ) <_ ( sqrt ` B ) )",
    [
        ("a2", "resqcld", "a"),
        ("a20", "sqge0d", "a"),
        ("zr", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("b0", "letrd", "zr a2 b a20 ab"),
        ("s", "sqrtled", "a2 a20 b b0"),
        ("s2", "mpbid", "ab s"),
        ("e", "absred", "a"),
        ("r", "eqbrtrd", "e s2"),
    ],
)


def sqside(label, lean, text, rel, cmp, absrel):
    """Bounds a real by plus and minus a square root, from its square."""
    return thm(
        label, lean, text,
        [("a", h("A")), ("b", h("B")), ("b0", "|- ( ph -> 0 <_ B )")],
        f"|- ( ph -> ( ( A ^ 2 ) {rel} B <-> ( -u ( sqrt ` B ) {rel} A /\\ "
        f"A {rel} ( sqrt ` B ) ) ) )",
        [
            ("a2", "resqcld", "a"),
            ("a20", "sqge0d", "a"),
            ("s", cmp, "a2 a20 b b0"),
            ("e", "absred", "a"),
            ("e2", "breq1d", "e",
             f"|- ( ph -> ( ( abs ` A ) {rel} ( sqrt ` B ) <-> "
             f"( sqrt ` ( A ^ 2 ) ) {rel} ( sqrt ` B ) ) )"),
            ("p", "bitr4d", "s e2"),
            ("sb", "resqrtcld", "b b0"),
            ("q", absrel, "a sb"),
            ("r", "bitrd", "p q"),
        ],
    )


sqlesqrtd = sqside(
    "sqlesqrtd", "Real.sq__le",
    "The square of a real is at most a nonnegative real iff the real lies "
    "between the negative and the positive square root.  Compare ~ absled .",
    "<_", "sqrtled", "absled",
)

sqltsqrtd = sqside(
    "sqltsqrtd", "Real.sq__lt",
    "The square of a real is less than a nonnegative real iff the real lies "
    "strictly between the negative and the positive square root.  Compare "
    "~ absltd .",
    "<", "sqrtltd", "absltd",
)

sqrtle1d = thm(
    "sqrtle1d", "Real.sqrt__le__one",
    "The square root of a nonnegative real is at most 1 iff the real is.  "
    "Compare ~ sqrt1 .",
    [("a", h("A")), ("a0", "|- ( ph -> 0 <_ A )")],
    "|- ( ph -> ( ( sqrt ` A ) <_ 1 <-> A <_ 1 ) )",
    [
        ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
        ("z", "0le1", "", "|- 0 <_ 1"),
        ("o0", "a1i", "z", "|- ( ph -> 0 <_ 1 )"),
        ("s", "sqrtlesq2d", "a a0 o o0"),
        ("q", "sq1", "", "|- ( 1 ^ 2 ) = 1"),
        ("q2", "a1i", "q", "|- ( ph -> ( 1 ^ 2 ) = 1 )"),
        ("q3", "breq2d", "q2",
         "|- ( ph -> ( A <_ ( 1 ^ 2 ) <-> A <_ 1 ) )"),
        ("r", "bitrd", "s q3"),
    ],
)

ALL = [
    sqrtlesq2d, sqrtltsq2d, lesqrtd, ltsqrtd, abslesqrtd, sqlesqrtd,
    sqltsqrtd, sqrtle1d,
]
