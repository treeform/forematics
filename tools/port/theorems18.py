"""Eighteenth batch: more laws of totally ordered sets from Mathlib."""
from theorems import HB, HL
from theorems11 import HS
from theorems15 import OBASIC
from theorems17 import T3, S3, HYPS, KSTART

Q3 = "( K e. Toset /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"


def split(label, lean, text, given, left, mid, right, orlem, orhyp,
          trlem, trhyp):
    """Builds a case split on a third element of a totally ordered set."""
    qh = f"( {Q3} /\\ {given} )"
    return dict(
        label=label, lean=lean, module=OBASIC, text=text, hyps=HYPS,
        concl=f"|- ( {Q3} -> ( {given} -> ( {left} \\/ {right} ) ) )",
        steps=[
            ("k", "simpll", "", f"|- ( {qh} -> K e. Toset )"),
            ("x", "simplr1", "", f"|- ( {qh} -> X e. B )"),
            ("y", "simplr2", "", f"|- ( {qh} -> Y e. B )"),
            ("z", "simplr3", "", f"|- ( {qh} -> Z e. B )"),
            ("h", "simpr", "", f"|- ( {qh} -> {given} )"),
            ("tp", "tospos", "", "|- ( K e. Toset -> K e. Poset )"),
            ("kp", "syl", "k tp"),
            ("oi", orlem, orhyp, "|- ( ( K e. Toset /\\ X e. B /\\ Z e. B ) "
             f"-> ( {left} \\/ {mid} ) )"),
            ("o", "syl3anc", "k x z oi"),
            ("ti", trlem, trhyp, "|- ( ( K e. Poset /\\ ( Z e. B /\\ X e. B "
             f"/\\ Y e. B ) ) -> ( ( {mid} /\\ {given} ) -> {right} ) )"),
            ("t", "syl13anc", "kp z x y ti"),
            ("t1", "mpan2d", "h t"),
            ("t2", "orim2d", "t1",
             f"|- ( {qh} -> ( ( {left} \\/ {mid} ) -> "
             f"( {left} \\/ {right} ) ) )"),
            ("m", "mpd", "o t2"),
            ("qed", "ex", "m"),
        ],
    )


tosgtorle = split(
    "tosgtorle", "LE.le.gt__or__le",
    "If an element of a totally ordered set is less than or equal to "
    "another, any third element is strictly above the first or less "
    "than or equal to the second.",
    "X .<_ Y", "X .< Z", "Z .<_ X", "Z .<_ Y",
    "tosltorge", "b l s", "postr", "b l")
tosgeorlt = split(
    "tosgeorlt", "LE.le.ge__or__lt",
    "If an element of a totally ordered set is less than or equal to "
    "another, any third element is greater than or equal to the first "
    "or strictly below the second.",
    "X .<_ Y", "X .<_ Z", "Z .< X", "Z .< Y",
    "tosleorgt", "b l s", "pltletr", "b l s")
tosgeorle = split(
    "tosgeorle", "LE.le.ge__or__le",
    "If an element of a totally ordered set is less than or equal to "
    "another, any third element is greater than or equal to the first "
    "or less than or equal to the second.",
    "X .<_ Y", "X .<_ Z", "Z .<_ X", "Z .<_ Y",
    "tleile", "b l", "postr", "b l")
tosgtorlt = split(
    "tosgtorlt", "LT.lt.gt__or__lt",
    "If an element of a totally ordered set is strictly less than "
    "another, any third element is strictly above the first or "
    "strictly below the second.",
    "X .< Y", "X .< Z", "Z .<_ X", "Z .< Y",
    "tosltorge", "b l s", "plelttr", "b l s")

BODY = "( X .< z -> Y .< z )"
AL = f"A. z e. B {BODY}"
TA = f"( {T3} /\\ {AL} )"
TZ = f"( {T3} /\\ z e. B )"
DVZ = [f"$d z {v} $." for v in ("B", "K", "X", "Y", ".<_", ".<")]
tosgtall = dict(
    label="tosgtall", lean="forall__gt__iff__le", module=OBASIC,
    text="An element of a totally ordered set is less than or equal to "
    "another iff everything strictly above the second is strictly "
    "above the first.",
    dvlines=DVZ, hyps=HYPS,
    concl=f"|- ( {T3} -> ( {AL} <-> Y .<_ X ) )",
    steps=KSTART + [
        ("q1", "breq2", "", "|- ( z = Y -> ( X .< z <-> X .< Y ) )"),
        ("q2", "breq2", "", "|- ( z = Y -> ( Y .< z <-> Y .< Y ) )"),
        ("q3", "imbi12d", "q1 q2"),
        ("q4", "rspcv", "q3", f"|- ( Y e. B -> ( {AL} -> "
         "( X .< Y -> Y .< Y ) ) )"),
        ("q5", "syl", "y q4"),
        ("q6", "imp", "q5"),
        ("iri", "pltirr", "s",
         "|- ( ( K e. Toset /\\ Y e. B ) -> -. Y .< Y )"),
        ("ir", "3adant2", "iri", f"|- ( {T3} -> -. Y .< Y )"),
        ("ira", "adantr", "ir", f"|- ( {TA} -> -. Y .< Y )"),
        ("ng", "mtod", "ira q6"),
        ("nl", "tosnlt", "b l s",
         f"|- ( {T3} -> ( -. X .< Y <-> Y .<_ X ) )"),
        ("nla", "adantr", "nl",
         f"|- ( {TA} -> ( -. X .< Y <-> Y .<_ X ) )"),
        ("f1", "mpbid", "ng nla"),
        ("f", "ex", "f1"),
        ("zk", "simpl1", "", f"|- ( {TZ} -> K e. Toset )"),
        ("zkp", "syl", "zk tp"),
        ("zx", "simpl2", "", f"|- ( {TZ} -> X e. B )"),
        ("zy", "simpl3", "", f"|- ( {TZ} -> Y e. B )"),
        ("zb", "simpr", "", f"|- ( {TZ} -> z e. B )"),
        ("ti", "plelttr", "b l s", "|- ( ( K e. Poset /\\ ( Y e. B /\\ "
         "X e. B /\\ z e. B ) ) -> ( ( Y .<_ X /\\ X .< z ) -> Y .< z ) )"),
        ("t", "syl13anc", "zkp zy zx zb ti"),
        ("t1", "expd", "t"),
        ("r", "ralrimdva", "t1"),
        ("qed", "impbid", "f r"),
    ],
)

EX = "E. z e. B ( X .<_ z /\\ Y .<_ z )"


def witness(n, w, other, given, first):
    """Returns the steps giving one witness of a common upper bound."""
    tg = f"( {T3} /\\ {given} )"
    refl = f"{w} .<_ {w}"
    pair = f"( X .<_ {w} /\\ Y .<_ {w} )"
    order = f"{n}h {n}r" if first else f"{n}r {n}h"
    return [
        (n + "1", "breq2", "", f"|- ( z = {w} -> ( X .<_ z <-> X .<_ {w} ) )"),
        (n + "2", "breq2", "", f"|- ( z = {w} -> ( Y .<_ z <-> Y .<_ {w} ) )"),
        (n + "3", "anbi12d", f"{n}1 {n}2"),
        (n + "4", "rspcev", n + "3",
         f"|- ( ( {w} e. B /\\ {pair} ) -> {EX} )"),
        (n + "w", "simpl3" if w == "Y" else "simpl2", "",
         f"|- ( {tg} -> {w} e. B )"),
        (n + "h", "simpr", "", f"|- ( {tg} -> {given} )"),
        (n + "ri", "posref", "b l",
         f"|- ( ( K e. Poset /\\ {w} e. B ) -> {refl} )"),
        (n + "rs", "syl2anc", f"kp {'y' if w == 'Y' else 'x'} {n}ri"),
        (n + "r", "adantr", n + "rs", f"|- ( {tg} -> {refl} )"),
        (n + "j", "jca", order),
        (n + "e", "syl2anc", f"{n}w {n}j {n}4"),
        (n, "ex", n + "e"),
    ]


tosexub = dict(
    label="tosexub", lean="exists__ge__of__linear", module=OBASIC,
    text="Two elements of a totally ordered set have a common upper "
    "bound.",
    dvlines=[f"$d z {v} $." for v in ("B", "K", "X", "Y", ".<_")],
    hyps=[("b", HB), ("l", HL)],
    concl=f"|- ( {T3} -> {EX} )",
    steps=KSTART
    + witness("a", "Y", "X", "X .<_ Y", True)
    + witness("c", "X", "Y", "Y .<_ X", False)
    + [
        ("j", "jaod", "a c"),
        ("t", "tleile", "b l", f"|- ( {T3} -> ( X .<_ Y \\/ Y .<_ X ) )"),
        ("qed", "mpd", "t j"),
    ],
)

L1, L2 = "( z .< X -> z .< Y )", "( z .< Y -> z .< X )"
IFF = "A. z e. B ( z .< X <-> z .< Y )"
toseqltall = dict(
    label="toseqltall", lean="eq__of__forall__lt__iff", module=OBASIC,
    text="Two elements of a totally ordered set are equal if the same "
    "elements are strictly less than each of them.",
    dvlines=DVZ, hyps=HYPS,
    concl=f"|- ( {T3} -> ( {IFF} -> X = Y ) )",
    steps=KSTART + [
        ("a", "tosltall", "b l s",
         f"|- ( {T3} -> ( A. z e. B {L1} <-> X .<_ Y ) )"),
        ("ci", "tosltall", "b l s",
         f"|- ( {S3} -> ( A. z e. B {L2} <-> Y .<_ X ) )"),
        ("c", "3com23", "ci"),
        ("ab", "anbi12d", "a c"),
        ("rb", "ralbiim", "", f"|- ( {IFF} <-> ( A. z e. B {L1} /\\ "
         f"A. z e. B {L2} ) )"),
        ("b1", "bitrid", "rb ab"),
        ("asi", "posasymb", "b l", "|- ( ( K e. Poset /\\ X e. B /\\ "
         "Y e. B ) -> ( ( X .<_ Y /\\ Y .<_ X ) <-> X = Y ) )"),
        ("as", "syl3anc", "kp x y asi"),
        ("b2", "bitrd", "b1 as"),
        ("qed", "biimpd", "b2"),
    ],
)

ALL = [
    tosgtorle, tosgeorlt, tosgeorle, tosgtorlt, tosgtall, tosexub,
    toseqltall,
]
