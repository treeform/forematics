"""Powers of negated reals and complex numbers, with even and odd exponents,
in deduction form."""
AUTHOR = "opus"
MCOM = "Mathlib.Algebra.Ring.Commute"
MPAR = "Mathlib.Algebra.Ring.Parity"
MABS = "Mathlib.Algebra.Order.Ring.Abs"
MORB = "Mathlib.Algebra.Order.Ring.Basic"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


EVEN = ("e", "|- ( ph -> 2 || N )")

negexpm1d = thm(
    "negexpm1d", "neg__pow", MCOM,
    "A power of a negative is the same power of ` -u 1 ` times the power.  "
    "Compare ~ oexpneg and ~ sqneg .",
    [("a", h("A", "CC")), ("n", h("N", "NN0"))],
    "|- ( ph -> ( -u A ^ N ) = ( ( -u 1 ^ N ) x. ( A ^ N ) ) )",
    [
        ("m", "mulm1d", "a"),
        ("m2", "oveq1d", "m",
         "|- ( ph -> ( ( -u 1 x. A ) ^ N ) = ( -u A ^ N ) )"),
        ("c", "neg1cn", "", "|- -u 1 e. CC"),
        ("c2", "a1i", "c", "|- ( ph -> -u 1 e. CC )"),
        ("d", "mulexpd", "c2 a n"),
        ("r", "eqtr3d", "m2 d"),
    ],
)

eexpnegd = thm(
    "eexpnegd", "Even.neg__pow", MPAR,
    "An even power of a negative is the power itself.  Compare ~ oexpneg "
    "and ~ sqneg .",
    [("a", h("A", "CC")), ("n", h("N", "NN0")), EVEN],
    "|- ( ph -> ( -u A ^ N ) = ( A ^ N ) )",
    [
        ("p", "negexpm1d", "a n"),
        ("m", "m1expe", "", "|- ( 2 || N -> ( -u 1 ^ N ) = 1 )"),
        ("m2", "syl", "e m"),
        ("m3", "oveq1d", "m2",
         "|- ( ph -> ( ( -u 1 ^ N ) x. ( A ^ N ) ) = ( 1 x. ( A ^ N ) ) )"),
        ("an", "expcld", "a n"),
        ("o", "mullidd", "an"),
        ("r", "3eqtrd", "p m3 o"),
    ],
)

absexpevend = thm(
    "absexpevend", "Even.pow__abs", MABS,
    "An even power of the absolute value of a real is the power of the real "
    "itself.  Compare ~ absexp and ~ absresq .",
    [("a", h("A")), ("n", h("N", "NN0")), EVEN],
    "|- ( ph -> ( ( abs ` A ) ^ N ) = ( A ^ N ) )",
    [
        ("p", "simpr", "",
         "|- ( ( ph /\\ ( abs ` A ) = A ) -> ( abs ` A ) = A )"),
        ("p2", "oveq1d", "p",
         "|- ( ( ph /\\ ( abs ` A ) = A ) -> ( ( abs ` A ) ^ N ) = "
         "( A ^ N ) )"),
        ("q", "simpr", "",
         "|- ( ( ph /\\ ( abs ` A ) = -u A ) -> ( abs ` A ) = -u A )"),
        ("q2", "oveq1d", "q",
         "|- ( ( ph /\\ ( abs ` A ) = -u A ) -> ( ( abs ` A ) ^ N ) = "
         "( -u A ^ N ) )"),
        ("ac", "recnd", "a"),
        ("ng", "eexpnegd", "ac n e"),
        ("ng2", "adantr", "ng",
         "|- ( ( ph /\\ ( abs ` A ) = -u A ) -> ( -u A ^ N ) = ( A ^ N ) )"),
        ("q3", "eqtrd", "q2 ng2"),
        ("o", "absor", "",
         "|- ( A e. RR -> ( ( abs ` A ) = A \\/ ( abs ` A ) = -u A ) )"),
        ("o2", "syl", "a o"),
        ("r", "mpjaodan", "p2 q3 o2"),
    ],
)

absm1expd = thm(
    "absm1expd", "abs__neg__one__pow", MABS,
    "The absolute value of a power of ` -u 1 ` is 1.  Compare ~ m1expcl2 .",
    [("n", h("N", "NN0"))],
    "|- ( ph -> ( abs ` ( -u 1 ^ N ) ) = 1 )",
    [
        ("c", "neg1cn", "", "|- -u 1 e. CC"),
        ("c2", "a1i", "c", "|- ( ph -> -u 1 e. CC )"),
        ("x", "absexpd", "c2 n"),
        ("o", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("g", "absnegd", "o"),
        ("a1", "abs1", "", "|- ( abs ` 1 ) = 1"),
        ("a2", "a1i", "a1", "|- ( ph -> ( abs ` 1 ) = 1 )"),
        ("g2", "eqtrd", "g a2"),
        ("g3", "oveq1d", "g2",
         "|- ( ph -> ( ( abs ` -u 1 ) ^ N ) = ( 1 ^ N ) )"),
        ("nz", "nn0zd", "n"),
        ("e1", "1exp", "", "|- ( N e. ZZ -> ( 1 ^ N ) = 1 )"),
        ("e2", "syl", "nz e1"),
        ("r", "3eqtrd", "x g3 e2"),
    ],
)

expevengt0d = thm(
    "expevengt0d", "Even.pow__pos", MORB,
    "An even power of a nonzero real is positive.  Compare ~ sqgt0 and "
    "~ expgt0 .",
    [("a", h("A")), ("a0", "|- ( ph -> A =/= 0 )"), ("n", h("N", "NN0")),
     EVEN],
    "|- ( ph -> 0 < ( A ^ N ) )",
    [
        ("ac", "recnd", "a"),
        ("b", "abscld", "ac"),
        ("nz", "nn0zd", "n"),
        ("g", "absgt0", "",
         "|- ( A e. CC -> ( A =/= 0 <-> 0 < ( abs ` A ) ) )"),
        ("g2", "syl", "ac g"),
        ("g3", "mpbid", "a0 g2"),
        ("x", "expgt0", "", "|- ( ( ( abs ` A ) e. RR /\\ N e. ZZ /\\ "
         "0 < ( abs ` A ) ) -> 0 < ( ( abs ` A ) ^ N ) )"),
        ("p", "syl3anc", "b nz g3 x"),
        ("q", "absexpevend", "a n e"),
        ("r", "breqtrd", "p q"),
    ],
)

leexpevennegd = thm(
    "leexpevennegd", "Even.pow__le__pow__of__nonpos", MORB,
    "Even powers reverse the ordering of nonpositive reals.  Compare "
    "~ leexp1ad .",
    [("a", h("A")), ("b", h("B")), ("n", h("N", "NN0")), EVEN,
     ("b0", "|- ( ph -> B <_ 0 )"), ("ab", "|- ( ph -> A <_ B )")],
    "|- ( ph -> ( B ^ N ) <_ ( A ^ N ) )",
    [
        ("na", "renegcld", "a"),
        ("nb", "renegcld", "b"),
        ("g", "le0neg1d", "b"),
        ("g2", "mpbid", "b0 g"),
        ("l", "lenegd", "a b"),
        ("l2", "mpbid", "ab l"),
        ("x", "leexp1ad", "nb na n g2 l2"),
        ("bc", "recnd", "b"),
        ("ac", "recnd", "a"),
        ("eb", "eexpnegd", "bc n e"),
        ("ea", "eexpnegd", "ac n e"),
        ("x2", "breqtrd", "x ea"),
        ("r", "eqbrtrrd", "eb x2"),
    ],
)

explt0bd = thm(
    "explt0bd", "Odd.pow__neg__iff", MORB,
    "A real raised to an odd power is negative iff it is negative.  "
    "Compare ~ expgt0b .",
    [("a", h("A")), ("n", h("N", "NN")), ("o", "|- ( ph -> -. 2 || N )")],
    "|- ( ph -> ( A < 0 <-> ( A ^ N ) < 0 ) )",
    [
        ("g", "lt0neg1d", "a"),
        ("na", "renegcld", "a"),
        ("p", "expgt0b", "na n o"),
        ("ac", "recnd", "a"),
        ("x", "oexpneg", "", "|- ( ( A e. CC /\\ N e. NN /\\ -. 2 || N ) -> "
         "( -u A ^ N ) = -u ( A ^ N ) )"),
        ("x2", "syl3anc", "ac n o x"),
        ("x3", "breq2d", "x2",
         "|- ( ph -> ( 0 < ( -u A ^ N ) <-> 0 < -u ( A ^ N ) ) )"),
        ("nn", "nnnn0d", "n"),
        ("an", "reexpcld", "a nn"),
        ("y", "lt0neg1d", "an"),
        ("q", "bitr4d", "x3 y"),
        ("r", "3bitrd", "g p q"),
    ],
)

ALL = [
    negexpm1d, eexpnegd, absexpevend, absm1expd, expevengt0d, leexpevennegd,
    explt0bd,
]
