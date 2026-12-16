"""Fifteenth batch: basic laws of partially ordered sets from Mathlib."""
from theorems import HB, HL
from theorems11 import HS

OBASIC = "Mathlib.Order.Basic"
PDEFS = "Mathlib.Order.Defs.PartialOrder"
P = "( K e. Poset /\\ X e. B /\\ Y e. B )"
PZ = f"( {P} /\\ z e. B )"
PSTART = [
    ("k", "simp1", "", f"|- ( {P} -> K e. Poset )"),
    ("x", "simp2", "", f"|- ( {P} -> X e. B )"),
    ("y", "simp3", "", f"|- ( {P} -> Y e. B )"),
    ("rxi", "posref", "b l", "|- ( ( K e. Poset /\\ X e. B ) -> X .<_ X )"),
    ("rx", "syl2anc", "k x rxi"),
    ("ryi", "posref", "b l", "|- ( ( K e. Poset /\\ Y e. B ) -> Y .<_ Y )"),
    ("ry", "syl2anc", "k y ryi"),
]
ZSTART = [
    ("zk", "simpl1", "", f"|- ( {PZ} -> K e. Poset )"),
    ("zx", "simpl2", "", f"|- ( {PZ} -> X e. B )"),
    ("zy", "simpl3", "", f"|- ( {PZ} -> Y e. B )"),
    ("zb", "simpr", "", f"|- ( {PZ} -> z e. B )"),
]


def dvz():
    """Returns the distinct variable lines for the bound variable."""
    return [f"$d z {v} $." for v in ("B", "K", "X", "Y", ".<_")]


LOW = "( z .<_ X -> z .<_ Y )"
posleall = dict(
    label="posleall", lean="forall__le__iff__le", module=OBASIC,
    text="An element of a poset is less than or equal to another iff "
    "everything below the first is below the second.",
    dvlines=dvz(),
    hyps=[("b", HB), ("l", HL)],
    concl=f"|- ( {P} -> ( A. z e. B {LOW} <-> X .<_ Y ) )",
    steps=PSTART + ZSTART + [
        ("q1", "breq1", "", "|- ( z = X -> ( z .<_ X <-> X .<_ X ) )"),
        ("q2", "breq1", "", "|- ( z = X -> ( z .<_ Y <-> X .<_ Y ) )"),
        ("q3", "imbi12d", "q1 q2"),
        ("q4", "rspcv", "q3", f"|- ( X e. B -> ( A. z e. B {LOW} -> "
         "( X .<_ X -> X .<_ Y ) ) )"),
        ("q5", "syl", "x q4"),
        ("f", "mpid", "rx q5"),
        ("ti", "postr", "b l", "|- ( ( K e. Poset /\\ ( z e. B /\\ X e. B "
         "/\\ Y e. B ) ) -> ( ( z .<_ X /\\ X .<_ Y ) -> z .<_ Y ) )"),
        ("t", "syl13anc", "zk zb zx zy ti"),
        ("t1", "expd", "t"),
        ("t2", "com23", "t1"),
        ("r", "ralrimdva", "t2"),
        ("qed", "impbid", "f r"),
    ],
)

UP = "( X .<_ z -> Y .<_ z )"
posgeall = dict(
    label="posgeall", lean="forall__ge__iff__le", module=OBASIC,
    text="An element of a poset is less than or equal to another iff "
    "everything above the second is above the first.",
    dvlines=dvz(),
    hyps=[("b", HB), ("l", HL)],
    concl=f"|- ( {P} -> ( A. z e. B {UP} <-> Y .<_ X ) )",
    steps=PSTART + ZSTART + [
        ("q1", "breq2", "", "|- ( z = X -> ( X .<_ z <-> X .<_ X ) )"),
        ("q2", "breq2", "", "|- ( z = X -> ( Y .<_ z <-> Y .<_ X ) )"),
        ("q3", "imbi12d", "q1 q2"),
        ("q4", "rspcv", "q3", f"|- ( X e. B -> ( A. z e. B {UP} -> "
         "( X .<_ X -> Y .<_ X ) ) )"),
        ("q5", "syl", "x q4"),
        ("f", "mpid", "rx q5"),
        ("ti", "postr", "b l", "|- ( ( K e. Poset /\\ ( Y e. B /\\ X e. B "
         "/\\ z e. B ) ) -> ( ( Y .<_ X /\\ X .<_ z ) -> Y .<_ z ) )"),
        ("t", "syl13anc", "zk zy zx zb ti"),
        ("t1", "expd", "t"),
        ("r", "ralrimdva", "t1"),
        ("qed", "impbid", "f r"),
    ],
)


def eqall(label, lean, text, below):
    """Builds equality from agreement of all lower or upper elements."""
    def rel(a):
        return f"z .<_ {a}" if below else f"{a} .<_ z"

    def at(w, a):
        return f"{w} .<_ {a}" if below else f"{a} .<_ {w}"

    br = "breq1" if below else "breq2"
    body = f"( {rel('X')} <-> {rel('Y')} )"
    al = f"A. z e. B {body}"
    pa = f"( {P} /\\ {al} )"
    steps = list(PSTART)
    for w, n, fact in (("X", "a", "x"), ("Y", "c", "y")):
        steps += [
            (n + "1", br, "",
             f"|- ( z = {w} -> ( {rel('X')} <-> {at(w, 'X')} ) )"),
            (n + "2", br, "",
             f"|- ( z = {w} -> ( {rel('Y')} <-> {at(w, 'Y')} ) )"),
            (n + "3", "bibi12d", f"{n}1 {n}2"),
            (n + "4", "rspcv", n + "3", f"|- ( {w} e. B -> ( {al} -> "
             f"( {at(w, 'X')} <-> {at(w, 'Y')} ) ) )"),
            (n + "5", "syl", f"{fact} {n}4"),
            (n + "6", "imp", n + "5"),
        ]
    steps += [
        ("rxa", "adantr", "rx", f"|- ( {pa} -> X .<_ X )"),
        ("rya", "adantr", "ry", f"|- ( {pa} -> Y .<_ Y )"),
    ]
    if below:
        steps += [("xy", "mpbid", "rxa a6"), ("yx", "mpbird", "rya c6")]
    else:
        steps += [("yx", "mpbid", "rxa a6"), ("xy", "mpbird", "rya c6")]
    steps += [
        ("as", "posasymb", "b l",
         f"|- ( {P} -> ( ( X .<_ Y /\\ Y .<_ X ) <-> X = Y ) )"),
        ("asa", "adantr", "as",
         f"|- ( {pa} -> ( ( X .<_ Y /\\ Y .<_ X ) <-> X = Y ) )"),
        ("e", "mpbi2and", "xy yx asa"),
        ("qed", "ex", "e"),
    ]
    return dict(
        label=label, lean=lean, module=PDEFS, text=text,
        dvlines=dvz(),
        hyps=[("b", HB), ("l", HL)],
        concl=f"|- ( {P} -> ( {al} -> X = Y ) )",
        steps=steps,
    )


posleeqall = eqall(
    "posleeqall", "eq__of__forall__le__iff",
    "Two elements of a poset are equal if the same elements are less "
    "than or equal to each of them.",
    True)
posgeeqall = eqall(
    "posgeeqall", "eq__of__forall__ge__iff",
    "Two elements of a poset are equal if each of them is less than or "
    "equal to the same elements.",
    False)

posltlened = dict(
    label="posltlened", lean="lt__of__le__of__ne", module=PDEFS,
    text="An element of a poset that is less than or equal to a "
    "different element is strictly less than it (deduction form).",
    hyps=[
        ("l", HL), ("s", HS),
        ("1", "|- ( ph -> K e. Poset )"),
        ("2", "|- ( ph -> X e. B )"),
        ("3", "|- ( ph -> Y e. B )"),
        ("4", "|- ( ph -> X .<_ Y )"),
        ("5", "|- ( ph -> X =/= Y )"),
    ],
    concl="|- ( ph -> X .< Y )",
    steps=[
        ("pi", "pltval", "l s", f"|- ( {P} -> ( X .< Y <-> ( X .<_ Y /\\ "
         "X =/= Y ) ) )"),
        ("p", "syl3anc", "1 2 3 pi"),
        ("qed", "mpbir2and", "4 5 p"),
    ],
)

A2 = "( K e. Poset /\\ X e. B )"
poseqle = dict(
    label="poseqle", lean="le__of__eq", module=PDEFS,
    text="An element of a poset is less than or equal to anything equal "
    "to it.",
    hyps=[("b", HB), ("l", HL)],
    concl=f"|- ( {A2} -> ( X = Y -> X .<_ Y ) )",
    steps=[
        ("r", "posref", "b l", f"|- ( {A2} -> X .<_ X )"),
        ("q1", "breq2", "", "|- ( X = Y -> ( X .<_ X <-> X .<_ Y ) )"),
        ("q2", "biimpcd", "q1"),
        ("qed", "syl", "r q2"),
    ],
)

PL = f"( {P} /\\ X .<_ Y )"
poseqnlt = dict(
    label="poseqnlt", lean="eq__iff__le__not__lt", module=OBASIC,
    text="Two elements of a poset are equal iff the first is less than "
    "or equal to the second without being strictly less than it.",
    hyps=[("b", HB), ("l", HL), ("s", HS)],
    concl=f"|- ( {P} -> ( X = Y <-> ( X .<_ Y /\\ -. X .< Y ) ) )",
    steps=[
        ("pv", "pleval2", "b l s",
         f"|- ( {P} -> ( X .<_ Y <-> ( X .< Y \\/ X = Y ) ) )"),
        ("r1", "biimpa", "pv"),
        ("r2", "ord", "r1"),
        ("r", "expimpd", "r2"),
        ("li", "poseqle", "b l", f"|- ( {A2} -> ( X = Y -> X .<_ Y ) )"),
        ("le", "3adant3", "li", f"|- ( {P} -> ( X = Y -> X .<_ Y ) )"),
        ("n1", "pltne", "s", f"|- ( {P} -> ( X .< Y -> X =/= Y ) )"),
        ("n2", "necon2bd", "n1"),
        ("f", "jcad", "le n2"),
        ("qed", "impbid", "f r"),
    ],
)

ALL = [
    posleall, posgeall, posleeqall, posgeeqall, posltlened, poseqle,
    poseqnlt,
]
