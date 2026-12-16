"""Reciprocals of negative reals and products of nonpositive reals
(Mathlib Algebra.Order.Field.Basic, Algebra.Order.Ring.Unbundled.Basic)."""
AUTHOR = "opus"
MFLD = "Mathlib.Algebra.Order.Field.Basic"
MRING = "Mathlib.Algebra.Order.Ring.Unbundled.Basic"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


ABNN = [
    ("a", h("A")), ("b", h("B")),
    ("na", "|- ( ph -> A < 0 )"), ("nb", "|- ( ph -> B < 0 )"),
]


def recneg(label, lean, text, rel, left, lab):
    """Returns a reciprocal swap for two negative reals.

    With ` left ` the reciprocal is on the left of ` rel `; ` lab ` is the
    existing lemma moving a negative divisor across ` rel `.
    """
    if left:
        concl = (f"( ( 1 / A ) {rel} B <-> ( 1 / B ) {rel} A )")
        s1, s2 = "o b a na", "o a b nb"
        e = f"|- ( ph -> ( ( B x. A ) {rel} 1 <-> ( A x. B ) {rel} 1 ) )"
        r = "breq1d"
    else:
        concl = (f"( A {rel} ( 1 / B ) <-> B {rel} ( 1 / A ) )")
        s1, s2 = "a o b nb", "b o a na"
        e = f"|- ( ph -> ( 1 {rel} ( A x. B ) <-> 1 {rel} ( B x. A ) ) )"
        r = "breq2d"
    return thm(
        label, lean, MFLD, text, ABNN, f"|- ( ph -> {concl} )",
        [
            ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
            ("s1", lab, s1),
            ("s2", lab, s2),
            ("ac", "recnd", "a"),
            ("bc", "recnd", "b"),
            ("e1", "mulcomd", "bc ac" if left else "ac bc"),
            ("e2", r, "e1", e),
            ("s3", "bitrd", "s1 e2"),
            ("s4", "bitr4d", "s3 s2"),
        ],
    )


lerec1negd = recneg(
    "lerec1negd", "one__div__le__of__neg",
    "For negative reals, ` ( 1 / A ) <_ B ` iff ` ( 1 / B ) <_ A ` .  "
    "Compare ~ lerecnegd and ~ ltdiv23neg .", "<_", True, "ledivmul2negd",
)
lerec2negd = recneg(
    "lerec2negd", "le__one__div__of__neg",
    "For negative reals, ` A <_ ( 1 / B ) ` iff ` B <_ ( 1 / A ) ` .  "
    "Compare ~ lerec2 and ~ lerec1negd .", "<_", False, "lemuldivnegd",
)
ltrec2negd = recneg(
    "ltrec2negd", "lt__one__div__of__neg",
    "For negative reals, ` A < ( 1 / B ) ` iff ` B < ( 1 / A ) ` .  "
    "Compare ~ lerec2negd and ~ ltdiv23neg .", "<", False, "ltmuldivnegd",
)

lemul12negd = thm(
    "lemul12negd", "mul__le__mul__of__nonpos__of__nonpos", MRING,
    "Multiplying two inequalities between nonpositive factors reverses "
    "them.  Compare ~ lemul12ad .",
    [
        ("a", h("A")), ("b", h("B")), ("c", h("C")), ("d", h("D")),
        ("h1", "|- ( ph -> C <_ A )"), ("h2", "|- ( ph -> D <_ B )"),
        ("h3", "|- ( ph -> C <_ 0 )"), ("h4", "|- ( ph -> B <_ 0 )"),
    ],
    "|- ( ph -> ( A x. B ) <_ ( C x. D ) )",
    [
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("cc", "recnd", "c"),
        ("dc", "recnd", "d"),
        ("bm", "renegcld", "b"),
        ("b0i", "le0neg1d", "b"),
        ("b0", "mpbid", "h4 b0i"),
        ("u1", "lemul1ad", "c a bm b0 h1"),
        ("u2", "mulneg2d", "cc bc"),
        ("u3", "mulneg2d", "ac bc"),
        ("u4", "breq12d", "u2 u3",
         "|- ( ph -> ( ( C x. -u B ) <_ ( A x. -u B ) <-> "
         "-u ( C x. B ) <_ -u ( A x. B ) ) )"),
        ("u5", "mpbid", "u1 u4"),
        ("ab", "remulcld", "a b"),
        ("cb", "remulcld", "c b"),
        ("u6", "lenegd", "ab cb"),
        ("u7", "mpbird", "u5 u6"),
        ("cm", "renegcld", "c"),
        ("c0i", "le0neg1d", "c"),
        ("c0", "mpbid", "h3 c0i"),
        ("v1", "lemul2ad", "d b cm c0 h2"),
        ("v2", "mulneg1d", "cc dc"),
        ("v3", "mulneg1d", "cc bc"),
        ("v4", "breq12d", "v2 v3",
         "|- ( ph -> ( ( -u C x. D ) <_ ( -u C x. B ) <-> "
         "-u ( C x. D ) <_ -u ( C x. B ) ) )"),
        ("v5", "mpbid", "v1 v4"),
        ("cd", "remulcld", "c d"),
        ("v6", "lenegd", "cb cd"),
        ("v7", "mpbird", "v5 v6"),
        ("s", "letrd", "ab cb cd u7 v7"),
    ],
)

ALL = [lerec1negd, lerec2negd, ltrec2negd, lemul12negd]
