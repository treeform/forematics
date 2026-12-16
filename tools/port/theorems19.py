"""Nineteenth batch: characterizations in totally ordered sets."""
from theorems import HB, HL
from theorems15 import OBASIC
from theorems17 import T3, S3, HYPS, KSTART

DVZ = [f"$d z {v} $." for v in ("B", "K", "X", "Y", ".<_", ".<")]
TZ = f"( {T3} /\\ z e. B )"
ZSTART = [
    ("zk", "simpl1", "", f"|- ( {TZ} -> K e. Toset )"),
    ("zkp", "syl", "zk tp"),
    ("zx", "simpl2", "", f"|- ( {TZ} -> X e. B )"),
    ("zy", "simpl3", "", f"|- ( {TZ} -> Y e. B )"),
    ("zb", "simpr", "", f"|- ( {TZ} -> z e. B )"),
    ("pni", "pltne", "s",
     "|- ( ( K e. Toset /\\ z e. B /\\ Y e. B ) -> ( z .< Y -> z =/= Y ) )"),
    ("pn", "syl3anc", "zk zb zy pni"),
]


def neall(label, lean, text, strict):
    """Builds an ordering from every lower element being different."""
    r = ".<" if strict else ".<_"
    body = f"( z {r} X -> z =/= Y )"
    al = f"A. z e. B {body}"
    ta = f"( {T3} /\\ {al} )"
    concl = "X .<_ Y" if strict else "X .< Y"
    steps = KSTART + [
        ("q1", "breq1", "", f"|- ( z = Y -> ( z {r} X <-> Y {r} X ) )"),
        ("q2", "neeq1", "", "|- ( z = Y -> ( z =/= Y <-> Y =/= Y ) )"),
        ("q3", "imbi12d", "q1 q2"),
        ("q4", "rspcv", "q3",
         f"|- ( Y e. B -> ( {al} -> ( Y {r} X -> Y =/= Y ) ) )"),
        ("q5", "syl", "y q4"),
        ("q6", "imp", "q5"),
        ("ne", "neirr", "", "|- -. Y =/= Y"),
        ("ng", "mtoi", "ne q6"),
    ]
    if strict:
        steps += [
            ("nli", "tosnlt", "b l s",
             f"|- ( {S3} -> ( -. Y .< X <-> X .<_ Y ) )"),
            ("nl", "3com23", "nli"),
            ("nla", "adantr", "nl",
             f"|- ( {ta} -> ( -. Y .< X <-> X .<_ Y ) )"),
            ("f1", "mpbid", "ng nla"),
        ]
        trans = ("ti", "pltletr", "b l s", "|- ( ( K e. Poset /\\ ( z e. B "
                 "/\\ X e. B /\\ Y e. B ) ) -> ( ( z .< X /\\ X .<_ Y ) -> "
                 "z .< Y ) )")
    else:
        steps += [
            ("nl", "tltnle", "b l s",
             f"|- ( {T3} -> ( X .< Y <-> -. Y .<_ X ) )"),
            ("nla", "adantr", "nl",
             f"|- ( {ta} -> ( X .< Y <-> -. Y .<_ X ) )"),
            ("f1", "mpbird", "ng nla"),
        ]
        trans = ("ti", "plelttr", "b l s", "|- ( ( K e. Poset /\\ ( z e. B "
                 "/\\ X e. B /\\ Y e. B ) ) -> ( ( z .<_ X /\\ X .< Y ) -> "
                 "z .< Y ) )")
    steps += [("f", "ex", "f1")] + ZSTART + [
        trans,
        ("t", "syl13anc", "zkp zb zx zy ti"),
        ("t0", "syld", "t pn"),
        ("t1", "expd", "t0"),
        ("t2", "com23", "t1"),
        ("r", "ralrimdva", "t2"),
        ("qed", "impbid", "f r"),
    ]
    return dict(
        label=label, lean=lean, module=OBASIC, text=text,
        dvlines=DVZ, hyps=HYPS,
        concl=f"|- ( {T3} -> ( {al} <-> {concl} ) )",
        steps=steps,
    )


tosltneall = neall(
    "tosltneall", "forall__lt__imp__ne__iff__le",
    "An element of a totally ordered set is less than or equal to "
    "another iff everything strictly below the first is different from "
    "the second.",
    True)
tosleneall = neall(
    "tosleneall", "forall__le__imp__ne__iff__lt",
    "An element of a totally ordered set is strictly less than another "
    "iff everything less than or equal to the first is different from "
    "the second.",
    False)

EX = "E. z e. B ( z .<_ X /\\ z .<_ Y )"


def witness(n, w, given, first):
    """Returns the steps giving one witness of a common lower bound."""
    tg = f"( {T3} /\\ {given} )"
    refl = f"{w} .<_ {w}"
    pair = f"( {w} .<_ X /\\ {w} .<_ Y )"
    order = f"{n}r {n}h" if first else f"{n}h {n}r"
    return [
        (n + "1", "breq1", "", f"|- ( z = {w} -> ( z .<_ X <-> {w} .<_ X ) )"),
        (n + "2", "breq1", "", f"|- ( z = {w} -> ( z .<_ Y <-> {w} .<_ Y ) )"),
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


tosexlb = dict(
    label="tosexlb", lean="exists__le__of__linear", module=OBASIC,
    text="Two elements of a totally ordered set have a common lower "
    "bound.",
    dvlines=[f"$d z {v} $." for v in ("B", "K", "X", "Y", ".<_")],
    hyps=[("b", HB), ("l", HL)],
    concl=f"|- ( {T3} -> {EX} )",
    steps=KSTART
    + witness("a", "X", "X .<_ Y", True)
    + witness("c", "Y", "Y .<_ X", False)
    + [
        ("j", "jaod", "a c"),
        ("t", "tleile", "b l", f"|- ( {T3} -> ( X .<_ Y \\/ Y .<_ X ) )"),
        ("qed", "mpd", "t j"),
    ],
)

L1, L2 = "( X .< z -> Y .< z )", "( Y .< z -> X .< z )"
IFF = "A. z e. B ( X .< z <-> Y .< z )"
toseqgtall = dict(
    label="toseqgtall", lean="eq__of__forall__gt__iff", module=OBASIC,
    text="Two elements of a totally ordered set are equal if each of "
    "them is strictly less than the same elements.",
    dvlines=DVZ, hyps=HYPS,
    concl=f"|- ( {T3} -> ( {IFF} -> X = Y ) )",
    steps=KSTART + [
        ("a", "tosgtall", "b l s",
         f"|- ( {T3} -> ( A. z e. B {L1} <-> Y .<_ X ) )"),
        ("ci", "tosgtall", "b l s",
         f"|- ( {S3} -> ( A. z e. B {L2} <-> X .<_ Y ) )"),
        ("c", "3com23", "ci"),
        ("ab", "anbi12d", "a c"),
        ("rb", "ralbiim", "", f"|- ( {IFF} <-> ( A. z e. B {L1} /\\ "
         f"A. z e. B {L2} ) )"),
        ("b1", "bitrid", "rb ab"),
        ("asi", "posasymb", "b l", "|- ( ( K e. Poset /\\ Y e. B /\\ "
         "X e. B ) -> ( ( Y .<_ X /\\ X .<_ Y ) <-> Y = X ) )"),
        ("as", "syl3anc", "kp y x asi"),
        ("b2", "bitrd", "b1 as"),
        ("ec", "eqcom", "", "|- ( Y = X <-> X = Y )"),
        ("b3", "bitrdi", "b2 ec"),
        ("qed", "biimpd", "b3"),
    ],
)

ALL = [tosltneall, tosleneall, tosexlb, toseqgtall]
