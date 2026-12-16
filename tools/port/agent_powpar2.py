"""Signs of odd and even powers of reals, in deduction form."""
AUTHOR = "opus"
MORB = "Mathlib.Algebra.Order.Ring.Basic"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def thm(label, lean, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=MORB, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


ODD = [("a", h("A")), ("n", h("N", "NN")), ("o", "|- ( ph -> -. 2 || N )")]
EVEN = ("e", "|- ( ph -> 2 || N )")
PRE = [
    ("z", "0red", "", "|- ( ph -> 0 e. RR )"),
    ("n0", "nnnn0d", "n"),
    ("an", "reexpcld", "a n0"),
]

expge0bd = thm(
    "expge0bd", "Odd.pow__nonneg__iff",
    "A real raised to an odd power is nonnegative iff it is nonnegative.  "
    "Compare ~ explt0bd .",
    ODD,
    "|- ( ph -> ( 0 <_ A <-> 0 <_ ( A ^ N ) ) )",
    [
        *PRE,
        ("t", "explt0bd", "a n o"),
        ("t2", "notbid", "t"),
        ("l1", "lenltd", "z a"),
        ("l2", "lenltd", "z an"),
        ("r", "3bitr4d", "t2 l1 l2"),
    ],
)

exple0bd = thm(
    "exple0bd", "Odd.pow__nonpos__iff",
    "A real raised to an odd power is nonpositive iff it is nonpositive.  "
    "Compare ~ expgt0b .",
    ODD,
    "|- ( ph -> ( A <_ 0 <-> ( A ^ N ) <_ 0 ) )",
    [
        *PRE,
        ("t", "expgt0b", "a n o"),
        ("t2", "notbid", "t"),
        ("l1", "lenltd", "a z"),
        ("l2", "lenltd", "an z"),
        ("r", "3bitr4d", "t2 l1 l2"),
    ],
)

P = "( ( ph /\\ 0 < ( A ^ N ) ) -> "
Q = "( ( ph /\\ A =/= 0 ) -> "
expevengt0bd = thm(
    "expevengt0bd", "Even.pow__pos__iff",
    "A positive even power of a real is positive iff the real is nonzero.  "
    "Compare ~ expevengt0d .",
    [("a", h("A")), ("n", h("N", "NN")), EVEN],
    "|- ( ph -> ( 0 < ( A ^ N ) <-> A =/= 0 ) )",
    [
        ("f1", "simpr", "", f"|- {P}0 < ( A ^ N ) )"),
        ("f2", "gt0ne0d", "f1"),
        ("ac", "recnd", "a"),
        ("x", "expne0", "", "|- ( ( A e. CC /\\ N e. NN ) -> "
         "( ( A ^ N ) =/= 0 <-> A =/= 0 ) )"),
        ("x2", "syl2anc", "ac n x"),
        ("x3", "adantr", "x2",
         f"|- {P}( ( A ^ N ) =/= 0 <-> A =/= 0 ) )"),
        ("f3", "mpbid", "f2 x3"),
        ("fw", "ex", "f3"),
        ("ga", "adantr", "a", f"|- {Q}A e. RR )"),
        ("g0", "simpr", "", f"|- {Q}A =/= 0 )"),
        ("n0", "nnnn0d", "n"),
        ("gn", "adantr", "n0", f"|- {Q}N e. NN0 )"),
        ("ge", "adantr", "e", f"|- {Q}2 || N )"),
        ("g1", "expevengt0d", "ga g0 gn ge"),
        ("bw", "ex", "g1"),
        ("r", "impbid", "fw bw"),
    ],
)

ltexpevennegd = thm(
    "ltexpevennegd", "Even.pow__lt__pow__of__nonpos",
    "Positive even powers strictly reverse the ordering of nonpositive "
    "reals.  Compare ~ leexpevennegd .",
    [("a", h("A")), ("b", h("B")), ("n", h("N", "NN")), EVEN,
     ("b0", "|- ( ph -> B <_ 0 )"), ("ab", "|- ( ph -> A < B )")],
    "|- ( ph -> ( B ^ N ) < ( A ^ N ) )",
    [
        ("na", "renegcld", "a"),
        ("nb", "renegcld", "b"),
        ("g", "le0neg1d", "b"),
        ("g2", "mpbid", "b0 g"),
        ("l", "ltnegd", "a b"),
        ("l2", "mpbid", "ab l"),
        ("x1", "jca", "nb na"),
        ("x2", "jca", "g2 l2"),
        ("x", "expmordi", "", "|- ( ( ( -u B e. RR /\\ -u A e. RR ) /\\ "
         "( 0 <_ -u B /\\ -u B < -u A ) /\\ N e. NN ) -> "
         "( -u B ^ N ) < ( -u A ^ N ) )"),
        ("x3", "syl3anc", "x1 x2 n x"),
        ("n0", "nnnn0d", "n"),
        ("bc", "recnd", "b"),
        ("ac", "recnd", "a"),
        ("eb", "eexpnegd", "bc n0 e"),
        ("ea", "eexpnegd", "ac n0 e"),
        ("r", "3brtr3d", "x3 eb ea"),
    ],
)

ALL = [expge0bd, exple0bd, expevengt0bd, ltexpevennegd]
