"""Real division by a negative number (Mathlib Algebra.Order.Field.Basic)."""
AUTHOR = "opus"
MFLD = "Mathlib.Algebra.Order.Field.Basic"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def neg(var):
    """Returns the deduction form hypothesis that a variable is negative."""
    return f"|- ( ph -> {var} < 0 )"


def negsetup(v, hv, hn):
    """Returns steps showing ` -u v ` is a positive real and v is nonzero."""
    p = v.lower()
    return [
        (p + "m", "renegcld", hv),
        (p + "g", "lt0neg1d", hv),
        (p + "p", "mpbid", f"{hn} {p}g"),
        (p + "r", "elrpd", f"{p}m {p}p"),
        (p + "c", "recnd", hv),
        (p + "z", "lt0ne0d", hn),
    ]


def thm(label, lean, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=MFLD, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


ABCN = [("a", h("A")), ("b", h("B")), ("c", h("C")), ("n", neg("C"))]


def divside(rel, lean, label, pos, text):
    """Returns the theorem comparing two quotients by a negative number."""
    negrel = "lenegd" if rel == "<_" else "ltnegd"
    return thm(
        label, lean, text, ABCN,
        f"|- ( ph -> ( ( A / C ) {rel} ( B / C ) <-> B {rel} A ) )",
        negsetup("C", "c", "n") + [
            ("am", "renegcld", "a"),
            ("bm", "renegcld", "b"),
            ("ac", "recnd", "a"),
            ("bc", "recnd", "b"),
            ("s1", negrel, "b a"),
            ("s2", pos, "am bm cr"),
            ("e1", "div2negd", "ac cc cz"),
            ("e2", "div2negd", "bc cc cz"),
            ("s3", "breq12d", "e1 e2",
             f"|- ( ph -> ( ( -u A / -u C ) {rel} ( -u B / -u C ) <-> "
             f"( A / C ) {rel} ( B / C ) ) )"),
            ("s4", "3bitrd", "s1 s2 s3"),
            ("s5", "bicomd", "s4"),
        ],
    )


lediv1negd = divside(
    "<_", "div__le__div__right__of__neg", "lediv1negd", "lediv1d",
    "Division by a negative number reverses non-strict inequalities.  "
    "Compare ~ lediv1d .",
)
ltdiv1negd = divside(
    "<", "div__lt__div__right__of__neg", "ltdiv1negd", "ltdiv1d",
    "Division by a negative number reverses strict inequalities.  "
    "Compare ~ ltdiv1d .",
)


def divmul(rel, lean, label, pos, text):
    """Returns the theorem bounding a quotient by a negative number above."""
    negrel = "lenegd" if rel == "<_" else "ltnegd"
    return thm(
        label, lean, text, ABCN,
        f"|- ( ph -> ( ( A / C ) {rel} B <-> ( B x. C ) {rel} A ) )",
        negsetup("C", "c", "n") + [
            ("am", "renegcld", "a"),
            ("ac", "recnd", "a"),
            ("bc", "recnd", "b"),
            ("e1", "div2negd", "ac cc cz"),
            ("e2", "breq1d", "e1",
             f"|- ( ph -> ( ( -u A / -u C ) {rel} B <-> "
             f"( A / C ) {rel} B ) )"),
            ("e3", pos, "am b cr"),
            ("e4", "mulneg2d", "bc cc"),
            ("e5", "breq2d", "e4",
             f"|- ( ph -> ( -u A {rel} ( B x. -u C ) <-> "
             f"-u A {rel} -u ( B x. C ) ) )"),
            ("bcr", "remulcld", "b c"),
            ("e6", negrel, "bcr a"),
            ("e7", "bitrd", "e3 e5"),
            ("e8", "bicomd", "e6"),
            ("e9", "3bitr3d", "e7 e2 e8"),
        ],
    )


ledivmul2negd = divmul(
    "<_", "div__le__iff__of__neg", "ledivmul2negd", "ledivmul2d",
    "Upper bound for a quotient by a negative number.  Compare "
    "~ ledivmul2d .",
)
ltdivmul2negd = divmul(
    "<", "div__lt__iff__of__neg", "ltdivmul2negd", "ltdivmul2d",
    "Strict upper bound for a quotient by a negative number.  Compare "
    "~ ltdivmul2d .",
)


def muldiv(rel, lean, label, pos, text):
    """Returns the theorem bounding a quotient by a negative number below."""
    negrel = "lenegd" if rel == "<_" else "ltnegd"
    return thm(
        label, lean, text, ABCN,
        f"|- ( ph -> ( A {rel} ( B / C ) <-> B {rel} ( A x. C ) ) )",
        negsetup("C", "c", "n") + [
            ("bm", "renegcld", "b"),
            ("ac", "recnd", "a"),
            ("bc", "recnd", "b"),
            ("f1", pos, "a bm cr"),
            ("f2", "div2negd", "bc cc cz"),
            ("f3", "breq2d", "f2",
             f"|- ( ph -> ( A {rel} ( -u B / -u C ) <-> "
             f"A {rel} ( B / C ) ) )"),
            ("f4", "mulneg2d", "ac cc"),
            ("f5", "breq1d", "f4",
             f"|- ( ph -> ( ( A x. -u C ) {rel} -u B <-> "
             f"-u ( A x. C ) {rel} -u B ) )"),
            ("acr", "remulcld", "a c"),
            ("f6", negrel, "b acr"),
            ("f7", "bitr3d", "f1 f5"),
            ("f8", "bicomd", "f6"),
            ("f9", "3bitr3d", "f7 f3 f8"),
        ],
    )


lemuldivnegd = muldiv(
    "<_", "le__div__iff__of__neg", "lemuldivnegd", "lemuldivd",
    "Lower bound for a quotient by a negative number.  Compare "
    "~ lemuldivd .",
)
ltmuldivnegd = muldiv(
    "<", "lt__div__iff__of__neg", "ltmuldivnegd", "ltmuldivd",
    "Strict lower bound for a quotient by a negative number.  Compare "
    "~ ltmuldivd .",
)

ABN = [("a", h("A")), ("b", h("B")), ("n", neg("B"))]


def onediv(rel, lean, label, base, text):
    """Returns the theorem ` 1 <_ ( A / B ) <-> A <_ B ` for negative B."""
    return thm(
        label, lean, text, ABN,
        f"|- ( ph -> ( 1 {rel} ( A / B ) <-> A {rel} B ) )",
        [
            ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
            ("s1", base, "o a b n"),
            ("bc", "recnd", "b"),
            ("e1", "mullidd", "bc"),
            ("s2", "breq2d", "e1",
             f"|- ( ph -> ( A {rel} ( 1 x. B ) <-> A {rel} B ) )"),
            ("s3", "bitrd", "s1 s2"),
        ],
    )


divge1negd = onediv(
    "<_", "one__le__div__of__neg", "divge1negd", "lemuldivnegd",
    "A quotient by a negative number is at least one exactly when the "
    "dividend is at most the divisor.  Compare ~ divge1b .",
)


def divone(rel, lean, label, base, text):
    """Returns the theorem ` ( A / B ) <_ 1 <-> B <_ A ` for negative B."""
    return thm(
        label, lean, text, ABN,
        f"|- ( ph -> ( ( A / B ) {rel} 1 <-> B {rel} A ) )",
        [
            ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
            ("s1", base, "a o b n"),
            ("bc", "recnd", "b"),
            ("e1", "mullidd", "bc"),
            ("s2", "breq1d", "e1",
             f"|- ( ph -> ( ( 1 x. B ) {rel} A <-> B {rel} A ) )"),
            ("s3", "bitrd", "s1 s2"),
        ],
    )


divle1negd = divone(
    "<_", "div__le__one__of__neg", "divle1negd", "ledivmul2negd",
    "A quotient by a negative number is at most one exactly when the "
    "divisor is at most the dividend.  Compare ~ divle1le .",
)

ABNN = [("a", h("A")), ("b", h("B")), ("m", neg("A")), ("n", neg("B"))]


def recneg(rel, lean, label, pos, text):
    """Returns the theorem that taking reciprocals of negatives is antitone."""
    negrel = "lenegd" if rel == "<_" else "ltnegd"
    return thm(
        label, lean, text, ABNN,
        f"|- ( ph -> ( A {rel} B <-> ( 1 / B ) {rel} ( 1 / A ) ) )",
        negsetup("A", "a", "m") + negsetup("B", "b", "n") + [
            ("o", "1cnd", "", "|- ( ph -> 1 e. CC )"),
            ("g1", negrel, "a b"),
            ("g2", pos, "br ar"),
            ("g3", "divneg2d", "o ac az"),
            ("g4", "divneg2d", "o bc bz"),
            ("g5", "breq12d", "g3 g4",
             f"|- ( ph -> ( -u ( 1 / A ) {rel} -u ( 1 / B ) <-> "
             f"( 1 / -u A ) {rel} ( 1 / -u B ) ) )"),
            ("ri", "rereccld", "a az"),
            ("si", "rereccld", "b bz"),
            ("g6", negrel, "si ri"),
            ("h1", "bitrd", "g1 g2"),
            ("h2", "bitrd", "g6 g5"),
            ("h3", "bitr4d", "h1 h2"),
        ],
    )


lerecnegd = recneg(
    "<_", "one__div__le__one__div__of__neg", "lerecnegd", "lerecd",
    "Taking reciprocals reverses non-strict inequalities between negative "
    "numbers.  Compare ~ lerecd .",
)
ltrecnegd = recneg(
    "<", "one__div__lt__one__div__of__neg", "ltrecnegd", "ltrecd",
    "Taking reciprocals reverses strict inequalities between negative "
    "numbers.  Compare ~ ltrecd .",
)

divgt0negd = thm(
    "divgt0negd", "div__pos__of__neg__of__neg",
    "The quotient of two negative numbers is positive.  Compare "
    "~ divgt0d .",
    ABNN,
    "|- ( ph -> 0 < ( A / B ) )",
    [
        ("z", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("s1", "ltdiv1negd", "z a b n"),
        ("s2", "mpbird", "m s1"),
        ("bc", "recnd", "b"),
        ("bz", "lt0ne0d", "n"),
        ("e1", "div0d", "bc bz"),
        ("s3", "eqbrtrrd", "e1 s2"),
    ],
)

divlt0negd = thm(
    "divlt0negd", "div__neg__of__pos__of__neg",
    "The quotient of a positive number by a negative number is negative.  "
    "Compare ~ divgt0d .",
    [("a", h("A")), ("b", h("B")), ("p", "|- ( ph -> 0 < A )"),
     ("n", neg("B"))],
    "|- ( ph -> ( A / B ) < 0 )",
    [
        ("z", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("s1", "ltdiv1negd", "a z b n"),
        ("s2", "mpbird", "p s1"),
        ("bc", "recnd", "b"),
        ("bz", "lt0ne0d", "n"),
        ("e1", "div0d", "bc bz"),
        ("s3", "breqtrd", "s2 e1"),
    ],
)

recltneg1d = thm(
    "recltneg1d", "one__div__lt__neg__one",
    "The reciprocal of a number strictly between ` -u 1 ` and zero is less "
    "than ` -u 1 ` .",
    [("a", h("A")), ("m", neg("A")),
     ("g", "|- ( ph -> -u 1 < A )")],
    "|- ( ph -> ( 1 / A ) < -u 1 )",
    [
        ("o", "neg1rr", "", "|- -u 1 e. RR"),
        ("od", "a1i", "o", "|- ( ph -> -u 1 e. RR )"),
        ("l", "neg1lt0", "", "|- -u 1 < 0"),
        ("ld", "a1i", "l", "|- ( ph -> -u 1 < 0 )"),
        ("s1", "ltrecnegd", "od a ld m"),
        ("s2", "mpbid", "g s1"),
        ("c1", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("n1", "ax-1ne0", "", "|- 1 =/= 0"),
        ("n1d", "a1i", "n1", "|- ( ph -> 1 =/= 0 )"),
        ("e1", "divneg2d", "c1 c1 n1d"),
        ("e2", "1div1e1", "", "|- ( 1 / 1 ) = 1"),
        ("e3", "negeqi", "e2"),
        ("e4", "a1i", "e3", "|- ( ph -> -u ( 1 / 1 ) = -u 1 )"),
        ("e5", "eqtr3d", "e1 e4"),
        ("s3", "breqtrd", "s2 e5"),
    ],
)

ALL = [
    lediv1negd, ltdiv1negd, ledivmul2negd, ltdivmul2negd, lemuldivnegd,
    ltmuldivnegd, divge1negd, divle1negd,
    lerecnegd, ltrecnegd, divgt0negd, divlt0negd, recltneg1d,
]
