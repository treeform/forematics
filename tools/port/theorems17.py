"""Seventeenth batch: totally ordered sets, from Mathlib linear orders."""
from theorems import HB, HL
from theorems11 import HS
from theorems15 import OBASIC

LIN = "Mathlib.Order.Defs.LinearOrder"
T3 = "( K e. Toset /\\ X e. B /\\ Y e. B )"
S3 = "( K e. Toset /\\ Y e. B /\\ X e. B )"
P3 = "( K e. Poset /\\ X e. B /\\ Y e. B )"
LEXY, LEYX, LT, GT = "X .<_ Y", "Y .<_ X", "X .< Y", "Y .< X"
HYPS = [("b", HB), ("l", HL), ("s", HS)]
KSTART = [
    ("k", "simp1", "", f"|- ( {T3} -> K e. Toset )"),
    ("x", "simp2", "", f"|- ( {T3} -> X e. B )"),
    ("y", "simp3", "", f"|- ( {T3} -> Y e. B )"),
    ("tp", "tospos", "", "|- ( K e. Toset -> K e. Poset )"),
    ("kp", "syl", "k tp"),
]


def thm(label, lean, text, concl, steps, module=LIN, **more):
    """Packs a closed theorem about a totally ordered set."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=HYPS,
        concl=f"|- ( {T3} -> {concl} )", steps=steps, **more
    )


tosnlt = thm(
    "tosnlt", "not__lt",
    "In a totally ordered set, an element is not strictly less than "
    "another iff the other is less than or equal to it.",
    f"( -. {LT} <-> {LEYX} )",
    [
        ("tl", "tltnle", "b l s", f"|- ( {T3} -> ( {LT} <-> -. {LEYX} ) )"),
        ("c", "con2bid", "tl"),
        ("qed", "bicomd", "c"),
    ],
)

tosnle = thm(
    "tosnle", "not__le",
    "In a totally ordered set, an element is not less than or equal to "
    "another iff the other is strictly less than it.",
    f"( -. {LEXY} <-> {GT} )",
    [
        ("ti", "tltnle", "b l s", f"|- ( {S3} -> ( {GT} <-> -. {LEXY} ) )"),
        ("t", "3com23", "ti"),
        ("qed", "bicomd", "t"),
    ],
)

tosltorge = thm(
    "tosltorge", "lt__or__ge",
    "In a totally ordered set, an element is strictly less than "
    "another or the other is less than or equal to it.",
    f"( {LT} \\/ {LEYX} )",
    [
        ("n", "tosnlt", "b l s", f"|- ( {T3} -> ( -. {LT} <-> {LEYX} ) )"),
        ("i", "biimpd", "n"),
        ("qed", "orrd", "i"),
    ],
)

tosleorgt = thm(
    "tosleorgt", "le__or__gt",
    "In a totally ordered set, an element is less than or equal to "
    "another or the other is strictly less than it.",
    f"( {LEXY} \\/ {GT} )",
    [
        ("n", "tosnle", "b l s", f"|- ( {T3} -> ( -. {LEXY} <-> {GT} ) )"),
        ("i", "biimpd", "n"),
        ("qed", "orrd", "i"),
    ],
)

tostri = thm(
    "tostri", "lt__trichotomy",
    "Trichotomy law of a totally ordered set: of two elements, the "
    "first is strictly less, they are equal, or the second is strictly "
    "less.",
    f"( {LT} \\/ X = Y \\/ {GT} )",
    KSTART + [
        ("o", "tosleorgt", "b l s", f"|- ( {T3} -> ( {LEXY} \\/ {GT} ) )"),
        ("pi", "pleval2", "b l s",
         f"|- ( {P3} -> ( {LEXY} <-> ( {LT} \\/ X = Y ) ) )"),
        ("p", "syl3anc", "kp x y pi"),
        ("ob", "orbi1d", "p", f"|- ( {T3} -> ( ( {LEXY} \\/ {GT} ) <-> "
         f"( ( {LT} \\/ X = Y ) \\/ {GT} ) ) )"),
        ("m", "mpbid", "o ob"),
        ("d3", "df-3or", "", f"|- ( ( {LT} \\/ X = Y \\/ {GT} ) <-> "
         f"( ( {LT} \\/ X = Y ) \\/ {GT} ) )"),
        ("qed", "sylibr", "m d3"),
    ],
)

TN = f"( {T3} /\\ X =/= Y )"
tosltorgtne = thm(
    "tosltorgtne", "lt__or__lt__iff__ne",
    "Two elements of a totally ordered set are different iff one of "
    "them is strictly less than the other.",
    f"( ( {LT} \\/ {GT} ) <-> X =/= Y )",
    [
        ("n1", "pltne", "s", f"|- ( {T3} -> ( {LT} -> X =/= Y ) )"),
        ("n2i", "pltne", "s", f"|- ( {S3} -> ( {GT} -> Y =/= X ) )"),
        ("n2", "3com23", "n2i"),
        ("nc", "necom", "", "|- ( Y =/= X <-> X =/= Y )"),
        ("n3", "imbitrdi", "n2 nc"),
        ("f", "jaod", "n1 n3"),
        ("pv", "pltval", "l s",
         f"|- ( {T3} -> ( {LT} <-> ( {LEXY} /\\ X =/= Y ) ) )"),
        ("rb", "rbaibd", "pv"),
        ("ob", "orbi1d", "rb", f"|- ( {TN} -> ( ( {LT} \\/ {GT} ) <-> "
         f"( {LEXY} \\/ {GT} ) ) )"),
        ("o", "tosleorgt", "b l s", f"|- ( {T3} -> ( {LEXY} \\/ {GT} ) )"),
        ("oa", "adantr", "o", f"|- ( {TN} -> ( {LEXY} \\/ {GT} ) )"),
        ("r1", "mpbird", "oa ob"),
        ("r", "ex", "r1"),
        ("qed", "impbid", "f r"),
    ],
    module=OBASIC,
)

tosneltorgt = thm(
    "tosneltorgt", "lt__or__gt__of__ne",
    "Of two different elements of a totally ordered set, one is "
    "strictly less than the other.",
    f"( X =/= Y -> ( {LT} \\/ {GT} ) )",
    [
        ("b1", "tosltorgtne", "b l s",
         f"|- ( {T3} -> ( ( {LT} \\/ {GT} ) <-> X =/= Y ) )"),
        ("qed", "biimprd", "b1"),
    ],
)

tosnlele = dict(
    label="tosnlele", lean="le__of__not__ge", module=LIN,
    text="In a totally ordered set, if an element is not less than or "
    "equal to another, the other is less than or equal to it.",
    hyps=[("b", HB), ("l", HL)],
    concl=f"|- ( {T3} -> ( -. {LEXY} -> {LEYX} ) )",
    steps=[
        ("t", "tleile", "b l", f"|- ( {T3} -> ( {LEXY} \\/ {LEYX} ) )"),
        ("qed", "ord", "t"),
    ],
)

tosnlteqorgt = thm(
    "tosnlteqorgt", "not__lt__iff__eq__or__lt",
    "In a totally ordered set, an element is not strictly less than "
    "another iff they are equal or the other is strictly less than it.",
    f"( -. {LT} <-> ( X = Y \\/ {GT} ) )",
    KSTART + [
        ("n", "tosnlt", "b l s", f"|- ( {T3} -> ( -. {LT} <-> {LEYX} ) )"),
        ("pi", "pleval2", "b l s", "|- ( ( K e. Poset /\\ Y e. B /\\ "
         f"X e. B ) -> ( {LEYX} <-> ( {GT} \\/ Y = X ) ) )"),
        ("p", "syl3anc", "kp y x pi"),
        ("b1", "bitrd", "n p"),
        ("oc", "orcom", "",
         f"|- ( ( {GT} \\/ Y = X ) <-> ( Y = X \\/ {GT} ) )"),
        ("ec", "eqcom", "", "|- ( Y = X <-> X = Y )"),
        ("ob", "orbi1i", "ec",
         f"|- ( ( Y = X \\/ {GT} ) <-> ( X = Y \\/ {GT} ) )"),
        ("bi", "bitri", "oc ob"),
        ("qed", "bitrdi", "b1 bi"),
    ],
    module=OBASIC,
)

BODY = "( z .< X -> z .< Y )"
AL = f"A. z e. B {BODY}"
TA = f"( {T3} /\\ {AL} )"
TZ = f"( {T3} /\\ z e. B )"
tosltall = thm(
    "tosltall", "forall__lt__iff__le",
    "An element of a totally ordered set is less than or equal to "
    "another iff everything strictly below the first is strictly below "
    "the second.",
    f"( {AL} <-> {LEXY} )",
    KSTART + [
        ("q1", "breq1", "", "|- ( z = Y -> ( z .< X <-> Y .< X ) )"),
        ("q2", "breq1", "", "|- ( z = Y -> ( z .< Y <-> Y .< Y ) )"),
        ("q3", "imbi12d", "q1 q2"),
        ("q4", "rspcv", "q3", f"|- ( Y e. B -> ( {AL} -> "
         "( Y .< X -> Y .< Y ) ) )"),
        ("q5", "syl", "y q4"),
        ("q6", "imp", "q5"),
        ("iri", "pltirr", "s",
         "|- ( ( K e. Toset /\\ Y e. B ) -> -. Y .< Y )"),
        ("ir", "3adant2", "iri", f"|- ( {T3} -> -. Y .< Y )"),
        ("ira", "adantr", "ir", f"|- ( {TA} -> -. Y .< Y )"),
        ("ng", "mtod", "ira q6"),
        ("nli", "tosnlt", "b l s", f"|- ( {S3} -> ( -. {GT} <-> {LEXY} ) )"),
        ("nl", "3com23", "nli"),
        ("nla", "adantr", "nl", f"|- ( {TA} -> ( -. {GT} <-> {LEXY} ) )"),
        ("f1", "mpbid", "ng nla"),
        ("f", "ex", "f1"),
        ("zk", "simpl1", "", f"|- ( {TZ} -> K e. Toset )"),
        ("zkp", "syl", "zk tp"),
        ("zx", "simpl2", "", f"|- ( {TZ} -> X e. B )"),
        ("zy", "simpl3", "", f"|- ( {TZ} -> Y e. B )"),
        ("zb", "simpr", "", f"|- ( {TZ} -> z e. B )"),
        ("ti", "pltletr", "b l s", "|- ( ( K e. Poset /\\ ( z e. B /\\ "
         "X e. B /\\ Y e. B ) ) -> ( ( z .< X /\\ X .<_ Y ) -> z .< Y ) )"),
        ("t", "syl13anc", "zkp zb zx zy ti"),
        ("t1", "expd", "t"),
        ("t2", "com23", "t1"),
        ("r", "ralrimdva", "t2"),
        ("qed", "impbid", "f r"),
    ],
    module=OBASIC,
    dvlines=[f"$d z {v} $." for v in ("B", "K", "X", "Y", ".<_", ".<")],
)

ALL = [
    tosnlt, tosnle, tosltorge, tosleorgt, tostri, tosltorgtne,
    tosneltorgt, tosnlele, tosnlteqorgt, tosltall,
]
