"""Squares and absolute values of reals: elementary inequalities."""
AUTHOR = "opus"
MRABS = "Mathlib.Algebra.Order.Ring.Abs"
MRB = "Mathlib.Algebra.Order.Ring.Basic"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


A = [("a", h("A"))]
AB = [("a", h("A")), ("b", h("B"))]


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


absmsqd = thm(
    "absmsqd", "abs__mul__self", MRABS,
    "The absolute value of the square of a real, written as a product, is "
    "the square itself.  Compare ~ msqge0d .",
    A,
    "|- ( ph -> ( abs ` ( A x. A ) ) = ( A x. A ) )",
    [
        ("aa", "remulcld", "a a"),
        ("g", "msqge0d", "a"),
        ("r", "absidd", "aa g"),
    ],
)

absmulabsd = thm(
    "absmulabsd", "abs__mul__abs__self", MRABS,
    "The product of the absolute value of a real with itself is the square "
    "of the real.  Compare ~ absresq .",
    A,
    "|- ( ph -> ( ( abs ` A ) x. ( abs ` A ) ) = ( A x. A ) )",
    [
        ("ac", "recnd", "a"),
        ("m", "absmuld", "ac ac"),
        ("r", "absmsqd", "a"),
        ("s", "eqtr3d", "m r"),
    ],
)

abssqidd = thm(
    "abssqidd", "abs__sq", MRABS,
    "The absolute value of the square of a real is the square itself.  "
    "Compare ~ abssq and ~ absresq .",
    A,
    "|- ( ph -> ( abs ` ( A ^ 2 ) ) = ( A ^ 2 ) )",
    [
        ("aa", "resqcld", "a"),
        ("g", "sqge0d", "a"),
        ("r", "absidd", "aa g"),
    ],
)


def abssq(label, lean, rel, base, text):
    """Returns the bound on an absolute value from a bound on squares."""
    return thm(
        label, lean, MRABS, text,
        AB + [("h", f"|- ( ph -> ( A ^ 2 ) {rel} ( B ^ 2 ) )"),
              ("p", "|- ( ph -> 0 <_ B )")],
        f"|- ( ph -> ( abs ` A ) {rel} B )",
        [
            ("s1", base, "a b"),
            ("s2", "mpbid", "h s1"),
            ("s3", "absidd", "b p"),
            ("s4", "breqtrd", "s2 s3"),
        ],
    )


abslesqd = abssq(
    "abslesqd", "abs__le__of__sq__le__sq", "<_", "sqabsled",
    "If the square of a real is at most the square of a nonnegative real, "
    "its absolute value is at most that real.  Compare ~ lenegsq .",
)
absltsqd = abssq(
    "absltsqd", "abs__lt__of__sq__lt__sq", "<", "sqabsltd",
    "If the square of a real is less than the square of a nonnegative real, "
    "its absolute value is less than that real.",
)

absltsq2d = thm(
    "absltsq2d", "abs__lt__of__sq__lt__sq'", MRABS,
    "If the square of a real is less than the square of a nonnegative real "
    "` B `, the real lies strictly between ` -u B ` and ` B ` .",
    AB + [("h", "|- ( ph -> ( A ^ 2 ) < ( B ^ 2 ) )"),
          ("p", "|- ( ph -> 0 <_ B )")],
    "|- ( ph -> ( -u B < A /\\ A < B ) )",
    [
        ("s1", "absltsqd", "a b h p"),
        ("s2", "absltd", "a b"),
        ("s3", "mpbid", "s1 s2"),
    ],
)


def sqneg(label, lean, rel, absrel, sqrel, trans, text):
    """Returns the comparison of squares from a two sided bound."""
    return thm(
        label, lean, MRABS, text,
        AB + [("h1", f"|- ( ph -> -u B {rel} A )"),
              ("h2", f"|- ( ph -> A {rel} B )")],
        f"|- ( ph -> ( A ^ 2 ) {rel} ( B ^ 2 ) )",
        [
            ("s1", absrel, "a b"),
            ("s2", "mpbir2and", "h1 h2 s1"),
            ("s3", "leabsd", "b"),
            ("ac", "recnd", "a"),
            ("bc", "recnd", "b"),
            ("aa", "abscld", "ac"),
            ("ba", "abscld", "bc"),
            ("s4", trans, "aa b ba s2 s3"),
            ("s5", sqrel, "a b"),
            ("s6", "mpbird", "s4 s5"),
        ],
    )


sqlenegd = sqneg(
    "sqlenegd", "sq__le__sq'", "<_", "absled", "sqabsled", "letrd",
    "A real between ` -u B ` and ` B ` has square at most the square of "
    "` B ` .  Unlike ~ lenegsq , no sign condition on ` B ` is assumed.",
)
sqltnegd = sqneg(
    "sqltnegd", "sq__lt__sq'", "<", "absltd", "sqabsltd", "ltletrd",
    "A real strictly between ` -u B ` and ` B ` has square less than the "
    "square of ` B ` .",
)

addsqle2d = thm(
    "addsqle2d", "add__sq__le", MRB,
    "The square of a sum of two reals is at most twice the sum of their "
    "squares.  Compare ~ sqaddge2muld .",
    AB,
    "|- ( ph -> ( ( A + B ) ^ 2 ) <_ "
    "( 2 x. ( ( A ^ 2 ) + ( B ^ 2 ) ) ) )",
    [
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("a2", "resqcld", "a"),
        ("b2", "resqcld", "b"),
        ("a2c", "recnd", "a2"),
        ("b2c", "recnd", "b2"),
        ("ab", "remulcld", "a b"),
        ("ti", "2re", "", "|- 2 e. RR"),
        ("t", "a1i", "ti", "|- ( ph -> 2 e. RR )"),
        ("tab", "remulcld", "t ab"),
        ("tabc", "recnd", "tab"),
        ("s", "readdcld", "a2 b2"),
        ("sc", "recnd", "s"),
        ("e1", "binom2d", "ac bc"),
        ("e2", "add32d", "a2c tabc b2c"),
        ("e4", "eqtrd", "e1 e2"),
        ("l1", "sqaddge2muld", "a b"),
        ("l2", "leadd2d", "tab s s"),
        ("l3", "mpbid", "l1 l2"),
        ("e3", "2timesd", "sc"),
        ("f", "3brtr4d", "l3 e4 e3"),
    ],
)

exp4lesqd = thm(
    "exp4lesqd", "pow__four__le__pow__two__of__pow__two__le", MRB,
    "If the square of a real is at most ` B ` , its fourth power is at "
    "most the square of ` B ` .",
    AB + [("h", "|- ( ph -> ( A ^ 2 ) <_ B )")],
    "|- ( ph -> ( A ^ 4 ) <_ ( B ^ 2 ) )",
    [
        ("ac", "recnd", "a"),
        ("a2", "resqcld", "a"),
        ("g", "sqge0d", "a"),
        ("z", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("bp", "letrd", "z a2 b g h"),
        ("s1", "le2sqd", "a2 b g bp"),
        ("s2", "mpbid", "h s1"),
        ("ni", "2nn0", "", "|- 2 e. NN0"),
        ("n", "a1i", "ni", "|- ( ph -> 2 e. NN0 )"),
        ("e1", "expmuld", "ac n n"),
        ("e2", "2t2e4", "", "|- ( 2 x. 2 ) = 4"),
        ("e3", "oveq2i", "e2", "|- ( A ^ ( 2 x. 2 ) ) = ( A ^ 4 )"),
        ("e4", "a1i", "e3", "|- ( ph -> ( A ^ ( 2 x. 2 ) ) = ( A ^ 4 ) )"),
        ("e5", "eqtr3d", "e4 e1"),
        ("f", "eqbrtrd", "e5 s2"),
    ],
)

absmsqsubd = thm(
    "absmsqsubd", "abs__sub__sq", MRABS,
    "The product of the absolute value of a difference of reals with itself, "
    "expanded.  Compare ~ binom2sub .",
    AB,
    "|- ( ph -> ( ( abs ` ( A - B ) ) x. ( abs ` ( A - B ) ) ) = "
    "( ( ( A x. A ) + ( B x. B ) ) - ( 2 x. ( A x. B ) ) ) )",
    [
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("d", "resubcld", "a b"),
        ("dc", "recnd", "d"),
        ("e1", "absmulabsd", "d"),
        ("e2", "sqvald", "dc"),
        ("bi", "binom2sub", "", "|- ( ( A e. CC /\\ B e. CC ) -> "
         "( ( A - B ) ^ 2 ) = ( ( ( A ^ 2 ) - ( 2 x. ( A x. B ) ) ) + "
         "( B ^ 2 ) ) )"),
        ("e3", "syl2anc", "ac bc bi"),
        ("a2c", "sqcld", "ac"),
        ("b2c", "sqcld", "bc"),
        ("abc", "mulcld", "ac bc"),
        ("tc", "2cnd", "", "|- ( ph -> 2 e. CC )"),
        ("tabc", "mulcld", "tc abc"),
        ("e4", "addsubd", "a2c b2c tabc"),
        ("e5", "sqvald", "ac"),
        ("e6", "sqvald", "bc"),
        ("e7", "oveq12d", "e5 e6",
         "|- ( ph -> ( ( A ^ 2 ) + ( B ^ 2 ) ) = "
         "( ( A x. A ) + ( B x. B ) ) )"),
        ("e8", "oveq1d", "e7",
         "|- ( ph -> ( ( ( A ^ 2 ) + ( B ^ 2 ) ) - ( 2 x. ( A x. B ) ) ) = "
         "( ( ( A x. A ) + ( B x. B ) ) - ( 2 x. ( A x. B ) ) ) )"),
        ("f1", "eqtr4d", "e1 e2"),
        ("f2", "eqtrd", "f1 e3"),
        ("f3", "eqtr4d", "f2 e4"),
        ("f4", "eqtrd", "f3 e8"),
    ],
)

absexpeq1d = thm(
    "absexpeq1d", "abs__pow__eq__one", MRABS,
    "A positive power of a complex number has absolute value one exactly "
    "when the number has absolute value one.  Compare ~ absexpd .",
    [("a", h("A", "CC")), ("n", h("N", "NN"))],
    "|- ( ph -> ( ( abs ` ( A ^ N ) ) = 1 <-> ( abs ` A ) = 1 ) )",
    [
        ("n0", "nnnn0d", "n"),
        ("e1", "absexpd", "a n0"),
        ("aa", "abscld", "a"),
        ("a0", "absge0d", "a"),
        ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
        ("o0i", "0le1", "", "|- 0 <_ 1"),
        ("o0", "a1i", "o0i", "|- ( ph -> 0 <_ 1 )"),
        ("l1", "leexp1bd", "aa o n a0 o0"),
        ("l2", "leexp1bd", "o aa n o0 a0"),
        ("l3", "anbi12d", "l1 l2"),
        ("t1", "letri3d", "aa o"),
        ("pn", "reexpcld", "aa n0"),
        ("on", "reexpcld", "o n0", "|- ( ph -> ( 1 ^ N ) e. RR )"),
        ("t2", "letri3d", "pn on"),
        ("b1", "bitrd", "t1 l3"),
        ("b2", "bitr4d", "b1 t2"),
        ("nz", "nnzd", "n"),
        ("q", "1exp", "", "|- ( N e. ZZ -> ( 1 ^ N ) = 1 )"),
        ("e2", "syl", "nz q"),
        ("b3", "eqeq2d", "e2",
         "|- ( ph -> ( ( ( abs ` A ) ^ N ) = ( 1 ^ N ) <-> "
         "( ( abs ` A ) ^ N ) = 1 ) )"),
        ("e3", "eqeq1d", "e1",
         "|- ( ph -> ( ( abs ` ( A ^ N ) ) = 1 <-> "
         "( ( abs ` A ) ^ N ) = 1 ) )"),
        ("f1", "bitr4d", "e3 b3"),
        ("f2", "bitr4d", "f1 b2"),
    ],
)

ALL = [
    absmsqd, absmulabsd, abssqidd, abslesqd, absltsqd, absltsq2d, sqlenegd,
    sqltnegd, addsqle2d, exp4lesqd, absmsqsubd, absexpeq1d,
]
