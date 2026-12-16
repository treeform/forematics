"""Integer powers of a real greater than 1 compared with 1, and cancelling
a power in an inequality, in deduction form."""
AUTHOR = "opus"
MGWZ = "Mathlib.Algebra.Order.GroupWithZero.Basic"
Z = "<HTML>&#8320;</HTML>"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def thm(label, lean, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=MGWZ, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


ANZ = [("a", h("A")), ("n", h("N", "ZZ")), ("a1", "|- ( ph -> 1 < A )")]


def zone(label, lean, text, rel, cmp, order, left):
    """Compares ` ( A ^ N ) ` with 1 through ` ( A ^ 0 ) ` ."""
    pa = "( A ^ 0 )"
    pn = "( A ^ N )"
    if left:
        concl = f"|- ( ph -> ( 1 {rel} {pn} <-> 0 {rel} N ) )"
        brq = ("e2", "breq1d", "e",
               f"|- ( ph -> ( {pa} {rel} {pn} <-> 1 {rel} {pn} ) )")
    else:
        concl = f"|- ( ph -> ( {pn} {rel} 1 <-> N {rel} 0 ) )"
        brq = ("e2", "breq2d", "e",
               f"|- ( ph -> ( {pn} {rel} {pa} <-> {pn} {rel} 1 ) )")
    return thm(
        label, lean, text, ANZ, concl,
        [
            ("zi", "0z", ""),
            ("z", "a1i", "zi", "|- ( ph -> 0 e. ZZ )"),
            ("t", cmp, order),
            ("ca", "recnd", "a"),
            ("e", "exp0d", "ca"),
            brq,
            ("r", "bitr2d", "t e2"),
        ],
    )


expgt1zbd = zone(
    "expgt1zbd", f"one__lt__zpow__iff__right{Z}",
    "An integer power of a real greater than 1 is greater than 1 iff the "
    "exponent is positive.  Compare ~ ltexp2d and ~ expgt1 .",
    "<", "ltexp2d", "a z n a1", True,
)

explt1zbd = zone(
    "explt1zbd", f"zpow__lt__one__iff__right{Z}",
    "An integer power of a real greater than 1 is less than 1 iff the "
    "exponent is negative.  Compare ~ ltexp2d .",
    "<", "ltexp2d", "a n z a1", False,
)

expge1zbd = zone(
    "expge1zbd", f"one__le__zpow__iff__right{Z}",
    "An integer power of a real greater than 1 is at least 1 iff the "
    "exponent is nonnegative.  Compare ~ leexp2d .",
    "<_", "leexp2d", "a z n a1", True,
)

exple1zbd = zone(
    "exple1zbd", f"zpow__le__one__iff__right{Z}",
    "An integer power of a real greater than 1 is at most 1 iff the "
    "exponent is nonpositive.  Compare ~ leexp2d .",
    "<_", "leexp2d", "a n z a1", False,
)

NL = "( ( ph /\\ B < A ) -> "
leexpcan1d = thm(
    "leexpcan1d", f"le__of__pow__le__pow__left{Z}",
    "A positive integer power of a real at most the same power of a "
    "nonnegative real implies the first real is at most the second.  "
    "Compare ~ leexp1bd .",
    [("a", h("A")), ("b", h("B")), ("n", h("N", "NN")),
     ("b0", "|- ( ph -> 0 <_ B )"),
     ("le", "|- ( ph -> ( A ^ N ) <_ ( B ^ N ) )")],
    "|- ( ph -> A <_ B )",
    [
        ("as", "adantr", "a", f"|- {NL}A e. RR )"),
        ("bs", "adantr", "b", f"|- {NL}B e. RR )"),
        ("ba", "jca", "bs as"),
        ("b0s", "adantr", "b0", f"|- {NL}0 <_ B )"),
        ("lts", "simpr", "", f"|- {NL}B < A )"),
        ("bl", "jca", "b0s lts"),
        ("ns", "adantr", "n", f"|- {NL}N e. NN )"),
        ("mo", "expmordi", "", "|- ( ( ( B e. RR /\\ A e. RR ) /\\ "
         "( 0 <_ B /\\ B < A ) /\\ N e. NN ) -> ( B ^ N ) < ( A ^ N ) )"),
        ("dn", "syl3anc", "ba bl ns mo"),
        ("dn2", "ex", "dn"),
        ("dn3", "con3d", "dn2"),
        ("n0", "nnnn0d", "n"),
        ("an", "reexpcld", "a n0"),
        ("bn", "reexpcld", "b n0"),
        ("l1", "lenltd", "a b"),
        ("l2", "lenltd", "an bn"),
        ("dn4", "3imtr4d", "dn3 l2 l1"),
        ("r", "mpd", "le dn4"),
    ],
)

sqle1bd = thm(
    "sqle1bd", f"sq__le__one__iff{Z}",
    "The square of a nonnegative real is at most 1 iff the real is.  "
    "Special case of ~ exple1bd .",
    [("a", h("A")), ("a0", "|- ( ph -> 0 <_ A )")],
    "|- ( ph -> ( ( A ^ 2 ) <_ 1 <-> A <_ 1 ) )",
    [
        ("ti", "2nn", ""),
        ("t", "a1i", "ti", "|- ( ph -> 2 e. NN )"),
        ("e", "exple1bd", "a t a0"),
        ("r", "bicomd", "e"),
    ],
)

ALL = [expgt1zbd, explt1zbd, expge1zbd, exple1zbd, leexpcan1d, sqle1bd]
