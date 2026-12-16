"""Signs of real products and quotients (Mathlib Algebra.Order.Field.Basic)."""
AUTHOR = "opus"
MFLD = "Mathlib.Algebra.Order.Field.Basic"
MRING = "Mathlib.Algebra.Order.Ring.Unbundled.Basic"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def neg(var):
    """Returns the deduction form hypothesis that a variable is negative."""
    return f"|- ( ph -> {var} < 0 )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


ABN = [("a", h("A")), ("b", h("B")), ("n", neg("B"))]

divgt1negd = thm(
    "divgt1negd", "one__lt__div__of__neg", MFLD,
    "A quotient by a negative number is greater than one exactly when the "
    "dividend is less than the divisor.  Compare ~ divgt1b and "
    "~ divge1negd .",
    ABN,
    "|- ( ph -> ( 1 < ( A / B ) <-> A < B ) )",
    [
        ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
        ("s1", "ltmuldivnegd", "o a b n"),
        ("bc", "recnd", "b"),
        ("e1", "mullidd", "bc"),
        ("s2", "breq2d", "e1",
         "|- ( ph -> ( A < ( 1 x. B ) <-> A < B ) )"),
        ("s3", "bitrd", "s1 s2"),
    ],
)

divlt1negd = thm(
    "divlt1negd", "div__lt__one__of__neg", MFLD,
    "A quotient by a negative number is less than one exactly when the "
    "divisor is less than the dividend.  Compare ~ divlt1lt and "
    "~ divle1negd .",
    ABN,
    "|- ( ph -> ( ( A / B ) < 1 <-> B < A ) )",
    [
        ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
        ("s1", "ltdivmul2negd", "a o b n"),
        ("bc", "recnd", "b"),
        ("e1", "mullidd", "bc"),
        ("s2", "breq1d", "e1",
         "|- ( ph -> ( ( 1 x. B ) < A <-> B < A ) )"),
        ("s3", "bitrd", "s1 s2"),
    ],
)

lemul1negd = thm(
    "lemul1negd", "mul__le__mul__right__of__neg", MRING,
    "Multiplication by a negative number reverses non-strict inequalities.  "
    "Compare ~ lemul1d and ~ ltmulneg .",
    [("a", h("A")), ("b", h("B")), ("c", h("C")), ("n", neg("C"))],
    "|- ( ph -> ( ( A x. C ) <_ ( B x. C ) <-> B <_ A ) )",
    [
        ("cm", "renegcld", "c"),
        ("cg", "lt0neg1d", "c"),
        ("cp", "mpbid", "n cg"),
        ("cr", "elrpd", "cm cp"),
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("cc", "recnd", "c"),
        ("s1", "lemul1d", "b a cr"),
        ("e1", "mulneg2d", "bc cc"),
        ("e2", "mulneg2d", "ac cc"),
        ("s2", "breq12d", "e1 e2",
         "|- ( ph -> ( ( B x. -u C ) <_ ( A x. -u C ) <-> "
         "-u ( B x. C ) <_ -u ( A x. C ) ) )"),
        ("s3", "bitrd", "s1 s2"),
        ("acr", "remulcld", "a c"),
        ("bcr", "remulcld", "b c"),
        ("s4", "lenegd", "acr bcr"),
        ("s5", "bitr4d", "s4 s3"),
    ],
)

AB = [("a", h("A")), ("b", h("B"))]
POS = "( ( 0 < A /\\ 0 < B ) \\/ ( A < 0 /\\ B < 0 ) )"
POSR = "( ( A < 0 /\\ B < 0 ) \\/ ( 0 < A /\\ 0 < B ) )"
NEGM = "( ( A < 0 /\\ 0 < -u B ) \\/ ( 0 < A /\\ -u B < 0 ) )"

mul2gt0bid = thm(
    "mul2gt0bid", "mul__pos__iff", MRING,
    "A product of two reals is positive exactly when both factors are "
    "positive or both are negative.  Compare ~ mul2lt0bi .",
    AB,
    f"|- ( ph -> ( 0 < ( A x. B ) <-> {POS} ) )",
    [
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("bm", "renegcld", "b"),
        ("ab", "remulcld", "a b"),
        ("t1", "lt0neg2d", "ab"),
        ("e1", "mulneg2d", "ac bc"),
        ("t2", "breq1d", "e1",
         "|- ( ph -> ( ( A x. -u B ) < 0 <-> -u ( A x. B ) < 0 ) )"),
        ("t3", "mul2lt0bi", "a bm"),
        ("t4", "bitr3d", "t2 t3"),
        ("t5", "bitrd", "t1 t4"),
        ("u1", "lt0neg1d", "b"),
        ("u2", "anbi2d", "u1",
         "|- ( ph -> ( ( A < 0 /\\ B < 0 ) <-> ( A < 0 /\\ 0 < -u B ) ) )"),
        ("u3", "lt0neg2d", "b"),
        ("u4", "anbi2d", "u3",
         "|- ( ph -> ( ( 0 < A /\\ 0 < B ) <-> ( 0 < A /\\ -u B < 0 ) ) )"),
        ("u5", "orbi12d", "u2 u4", f"|- ( ph -> ( {POSR} <-> {NEGM} ) )"),
        ("t6", "bitr4d", "t5 u5"),
        ("oc", "orcom", "", f"|- ( {POSR} <-> {POS} )"),
        ("t7", "bitrdi", "t6 oc"),
    ],
)

ABZ = [("a", h("A")), ("b", h("B")), ("z", "|- ( ph -> B =/= 0 )")]


def square():
    """Returns steps making ` ( B x. B ) ` a positive real and rewriting
    ` ( ( A x. B ) / ( B x. B ) ) ` to ` ( A / B ) `."""
    return [
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("ab", "remulcld", "a b"),
        ("qr", "remulcld", "b b"),
        ("qg", "msqgt0d", "b z"),
        ("qp", "elrpd", "qr qg"),
        ("qc", "recnd", "qr"),
        ("qz", "gt0ne0d", "qg"),
        ("e1", "divcan5rd", "ac bc bc z z"),
        ("zr", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("e2", "div0d", "qc qz"),
    ]


def divsign(label, lean, text, rel, left, mid, base, order):
    """Returns the sign of a quotient from the sign of the product.

    ` left ` is "0" when zero is on the left, base gives the sign of
    ` ( A x. B ) `, ` mid ` is its disjunction and ` order ` is the
    disjunction in Mathlib's order.
    """
    if left == "0":
        lhs = f"0 {rel} ( A / B )"
        prod = f"0 {rel} ( A x. B )"
        cmp = "gt0divd" if rel == "<" else "ge0divd"
        steps = [
            ("g", cmp, "ab qp"),
            ("g2", "breq2d", "e1",
             f"|- ( ph -> ( 0 {rel} ( ( A x. B ) / ( B x. B ) ) <-> "
             f"{lhs} ) )"),
        ]
    else:
        lhs = f"( A / B ) {rel} 0"
        prod = f"( A x. B ) {rel} 0"
        cmp = "ltdiv1d" if rel == "<" else "lediv1d"
        steps = [
            ("g", cmp, "ab zr qp"),
            ("g2", "breq12d", "e1 e2",
             f"|- ( ph -> ( ( ( A x. B ) / ( B x. B ) ) {rel} "
             f"( 0 / ( B x. B ) ) <-> {lhs} ) )"),
        ]
    if base in ("mul2lt0bi", "mul2gt0bid"):
        sign = [("m", base, "a b")]
    else:
        sign = [
            ("m0", base, "", f"|- ( ( A e. RR /\\ B e. RR ) -> "
             f"( {prod} <-> {mid} ) )"),
            ("m", "syl2anc", "a b m0"),
        ]
    tail = [
        ("g3", "bitrd", "g g2"),
        ("g4", "bitr3d", "g3 m"),
    ]
    if order != mid:
        tail.append(("oc", "orcom", "", f"|- ( {mid} <-> {order} )"))
        tail.append(("g5", "bitrdi", "g4 oc"))
    return thm(
        label, lean, MFLD, text, ABZ,
        f"|- ( ph -> ( {lhs} <-> {order} ) )",
        square() + steps + sign + tail,
    )


div2gt0bid = divsign(
    "div2gt0bid", "div__pos__iff",
    "A quotient of two reals is positive exactly when both are positive or "
    "both are negative.  Compare ~ mul2gt0bid .",
    "<", "0", POS, "mul2gt0bid", POS,
)
div2lt0bid = divsign(
    "div2lt0bid", "div__neg__iff",
    "A quotient of two reals is negative exactly when they have opposite "
    "signs.  Compare ~ mul2lt0bi .",
    "<", "q", "( ( A < 0 /\\ 0 < B ) \\/ ( 0 < A /\\ B < 0 ) )",
    "mul2lt0bi", "( ( 0 < A /\\ B < 0 ) \\/ ( A < 0 /\\ 0 < B ) )",
)
div2ge0bid = divsign(
    "div2ge0bid", "div__nonneg__iff",
    "A quotient of two reals is nonnegative exactly when both are "
    "nonnegative or both are nonpositive.  Compare ~ mulge0b .",
    "<_", "0", "( ( A <_ 0 /\\ B <_ 0 ) \\/ ( 0 <_ A /\\ 0 <_ B ) )",
    "mulge0b", "( ( 0 <_ A /\\ 0 <_ B ) \\/ ( A <_ 0 /\\ B <_ 0 ) )",
)
div2le0bid = divsign(
    "div2le0bid", "div__nonpos__iff",
    "A quotient of two reals is nonpositive exactly when one is "
    "nonnegative and the other nonpositive.  Compare ~ mulle0b .",
    "<_", "q", "( ( A <_ 0 /\\ 0 <_ B ) \\/ ( 0 <_ A /\\ B <_ 0 ) )",
    "mulle0b", "( ( 0 <_ A /\\ B <_ 0 ) \\/ ( A <_ 0 /\\ 0 <_ B ) )",
)

ALL = [
    divgt1negd, divlt1negd, lemul1negd, mul2gt0bid, div2gt0bid,
    div2lt0bid, div2ge0bid, div2le0bid,
]
