"""Powers of nonnegative reals compared with each other, with 1 and with the
base, in deduction form."""
AUTHOR = "opus"
MGWZ = "Mathlib.Algebra.Order.GroupWithZero.Basic"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def thm(label, lean, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=MGWZ, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


ANN = [("a", h("A")), ("n", h("N", "NN")), ("a0", "|- ( ph -> 0 <_ A )")]

leexp1bd = thm(
    "leexp1bd", "pow__le__pow__iff__left<HTML>&#8320;</HTML>",
    "Raising nonnegative reals to the same positive integer power preserves "
    "and reflects ordering.  Compare ~ ltexp1d and ~ le2sqd .",
    [("a", h("A")), ("b", h("B")), ("n", h("N", "NN")),
     ("a0", "|- ( ph -> 0 <_ A )"), ("b0", "|- ( ph -> 0 <_ B )")],
    "|- ( ph -> ( A <_ B <-> ( A ^ N ) <_ ( B ^ N ) ) )",
    [
        ("n0", "nnnn0d", "n"),
        ("ar", "adantr", "a", "|- ( ( ph /\\ A <_ B ) -> A e. RR )"),
        ("br", "adantr", "b", "|- ( ( ph /\\ A <_ B ) -> B e. RR )"),
        ("nr", "adantr", "n0", "|- ( ( ph /\\ A <_ B ) -> N e. NN0 )"),
        ("a0r", "adantr", "a0", "|- ( ( ph /\\ A <_ B ) -> 0 <_ A )"),
        ("abr", "simpr", "", "|- ( ( ph /\\ A <_ B ) -> A <_ B )"),
        ("up", "leexp1ad", "ar br nr a0r abr"),
        ("up2", "ex", "up"),
        ("bs", "adantr", "b", "|- ( ( ph /\\ B < A ) -> B e. RR )"),
        ("as", "adantr", "a", "|- ( ( ph /\\ B < A ) -> A e. RR )"),
        ("ba", "jca", "bs as"),
        ("b0s", "adantr", "b0", "|- ( ( ph /\\ B < A ) -> 0 <_ B )"),
        ("lts", "simpr", "", "|- ( ( ph /\\ B < A ) -> B < A )"),
        ("bl", "jca", "b0s lts"),
        ("ns", "adantr", "n", "|- ( ( ph /\\ B < A ) -> N e. NN )"),
        ("mo", "expmordi", "", "|- ( ( ( B e. RR /\\ A e. RR ) /\\ "
         "( 0 <_ B /\\ B < A ) /\\ N e. NN ) -> ( B ^ N ) < ( A ^ N ) )"),
        ("dn", "syl3anc", "ba bl ns mo"),
        ("dn2", "ex", "dn"),
        ("dn3", "con3d", "dn2"),
        ("an", "reexpcld", "a n0"),
        ("bn", "reexpcld", "b n0"),
        ("l1", "lenltd", "a b"),
        ("l2", "lenltd", "an bn"),
        ("dn4", "3imtr4d", "dn3 l2 l1"),
        ("r", "impbid", "up2 dn4"),
    ],
)


def one(label, lean, text, concl, first, second):
    """Returns a comparison of a power with 1 from ~ leexp1bd ."""
    return thm(
        label, lean, text, ANN, concl,
        [
            ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
            ("z", "0le1", "", "|- 0 <_ 1"),
            ("o0", "a1i", "z", "|- ( ph -> 0 <_ 1 )"),
            ("le", "leexp1bd", first),
            ("nz", "nnzd", "n"),
            ("e", "1exp", "", "|- ( N e. ZZ -> ( 1 ^ N ) = 1 )"),
            ("e2", "syl", "nz e"),
        ] + second,
    )


exple1bd = one(
    "exple1bd", "pow__le__one__iff__of__nonneg",
    "A positive integer power of a nonnegative real is at most 1 exactly "
    "when the base is.  Compare ~ exple1 .",
    "|- ( ph -> ( A <_ 1 <-> ( A ^ N ) <_ 1 ) )",
    "a o n a0 o0",
    [("b", "breq2d", "e2",
      "|- ( ph -> ( ( A ^ N ) <_ ( 1 ^ N ) <-> ( A ^ N ) <_ 1 ) )"),
     ("r", "bitrd", "le b")],
)

expge1bd = one(
    "expge1bd", "one__le__pow__iff__of__nonneg",
    "A positive integer power of a nonnegative real is at least 1 exactly "
    "when the base is.  Compare ~ expge1 .",
    "|- ( ph -> ( 1 <_ A <-> 1 <_ ( A ^ N ) ) )",
    "o a n o0 a0",
    [("b", "breq1d", "e2",
      "|- ( ph -> ( ( 1 ^ N ) <_ ( A ^ N ) <-> 1 <_ ( A ^ N ) ) )"),
     ("r", "bitrd", "le b")],
)


def neg(label, lean, text, concl, src, l1, l2):
    """Returns the strict comparison with 1 as the negation of `src`."""
    return thm(
        label, lean, text, ANN, concl,
        [
            ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
            ("s", src, "a n a0"),
            ("ns", "notbid", "s"),
            ("n0", "nnnn0d", "n"),
            ("an", "reexpcld", "a n0"),
            ("p", "ltnled", l1),
            ("q", "ltnled", l2),
            ("r", "3bitr4d", "ns p q"),
        ],
    )


explt1bd = neg(
    "explt1bd", "pow__lt__one__iff__of__nonneg",
    "A positive integer power of a nonnegative real is less than 1 exactly "
    "when the base is.  Compare ~ explt1d .",
    "|- ( ph -> ( A < 1 <-> ( A ^ N ) < 1 ) )",
    "expge1bd", "a o", "an o",
)

expgt1bd = neg(
    "expgt1bd", "one__lt__pow__iff__of__nonneg",
    "A positive integer power of a nonnegative real is greater than 1 "
    "exactly when the base is.  Compare ~ expgt1 .",
    "|- ( ph -> ( 1 < A <-> 1 < ( A ^ N ) ) )",
    "exple1bd", "o a", "o an",
)

expleidd = thm(
    "expleidd", "pow__le__of__le__one",
    "A positive integer power of a real between 0 and 1 is at most the "
    "real itself.  Compare ~ leexp2rd .",
    ANN + [("a1", "|- ( ph -> A <_ 1 )")],
    "|- ( ph -> ( A ^ N ) <_ A )",
    [
        ("o", "1nn0", "", "|- 1 e. NN0"),
        ("o2", "a1i", "o", "|- ( ph -> 1 e. NN0 )"),
        ("u", "elnnuz", "", "|- ( N e. NN <-> N e. ( ZZ>= ` 1 ) )"),
        ("nu", "sylib", "n u"),
        ("le", "leexp2rd", "a o2 nu a0 a1"),
        ("ac", "recnd", "a"),
        ("e", "exp1d", "ac"),
        ("r", "breqtrd", "le e"),
    ],
)

expgeidd = thm(
    "expgeidd", "le__self__pow<HTML>&#8320;</HTML>",
    "A real that is at least 1 is at most each of its positive integer "
    "powers.  Compare ~ leexp2ad .",
    [("a", h("A")), ("n", h("N", "NN")), ("a1", "|- ( ph -> 1 <_ A )")],
    "|- ( ph -> A <_ ( A ^ N ) )",
    [
        ("u", "elnnuz", "", "|- ( N e. NN <-> N e. ( ZZ>= ` 1 ) )"),
        ("nu", "sylib", "n u"),
        ("le", "leexp2ad", "a a1 nu", "|- ( ph -> ( A ^ 1 ) <_ ( A ^ N ) )"),
        ("ac", "recnd", "a"),
        ("e", "exp1d", "ac"),
        ("r", "eqbrtrrd", "e le"),
    ],
)

expgtidd = thm(
    "expgtidd", "lt__self__pow<HTML>&#8320;</HTML>",
    "A real greater than 1 is less than each of its integer powers with "
    "exponent greater than 1.  Compare ~ ltexp2d .",
    [("a", h("A")), ("n", h("N", "ZZ")), ("a1", "|- ( ph -> 1 < A )"),
     ("n1", "|- ( ph -> 1 < N )")],
    "|- ( ph -> A < ( A ^ N ) )",
    [
        ("o", "1zzd", "", "|- ( ph -> 1 e. ZZ )"),
        ("b", "ltexp2d", "a o n a1"),
        ("lt", "mpbid", "n1 b"),
        ("ac", "recnd", "a"),
        ("e", "exp1d", "ac"),
        ("r", "eqbrtrrd", "e lt"),
    ],
)

expltidd = thm(
    "expltidd", "pow__lt__self__of__lt__one<HTML>&#8320;</HTML>",
    "An integer power of a real between 0 and 1 with exponent greater than "
    "1 is less than the real itself.  Compare ~ ltexp2rd .",
    [("a", h("A", "RR+")), ("n", h("N", "ZZ")), ("a1", "|- ( ph -> A < 1 )"),
     ("n1", "|- ( ph -> 1 < N )")],
    "|- ( ph -> ( A ^ N ) < A )",
    [
        ("o", "1zzd", "", "|- ( ph -> 1 e. ZZ )"),
        ("b", "ltexp2rd", "a n o a1"),
        ("lt", "mpbid", "n1 b"),
        ("ar", "rpred", "a"),
        ("ac", "recnd", "ar"),
        ("e", "exp1d", "ac"),
        ("r", "breqtrd", "lt e"),
    ],
)

leexp2rbd = thm(
    "leexp2rbd", "pow__le__pow__iff__right__of__lt__one<HTML>&#8320;</HTML>",
    "Integer powers of a real between 0 and 1 reverse ordering of "
    "exponents.  Compare ~ ltexp2rd and ~ leexp2d .",
    [("a", h("A", "RR+")), ("m", h("M", "ZZ")), ("n", h("N", "ZZ")),
     ("a1", "|- ( ph -> A < 1 )")],
    "|- ( ph -> ( M <_ N <-> ( A ^ N ) <_ ( A ^ M ) ) )",
    [
        ("s", "ltexp2rd", "a m n a1",
         "|- ( ph -> ( N < M <-> ( A ^ M ) < ( A ^ N ) ) )"),
        ("ns", "notbid", "s"),
        ("mr", "zred", "m"),
        ("nr", "zred", "n"),
        ("am", "rpexpcld", "a m"),
        ("an", "rpexpcld", "a n"),
        ("amr", "rpred", "am"),
        ("anr", "rpred", "an"),
        ("p", "lenltd", "mr nr"),
        ("q", "lenltd", "anr amr"),
        ("r", "3bitr4d", "ns p q"),
    ],
)

ALL = [
    leexp1bd, exple1bd, expge1bd, explt1bd, expgt1bd, expleidd, expgeidd,
    expgtidd, expltidd, leexp2rbd,
]
