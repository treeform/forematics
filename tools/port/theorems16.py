"""Sixteenth batch: order and strict order in posets, from Mathlib."""
from theorems import HB, HL
from theorems11 import HS
from theorems15 import P, A2, OBASIC, PDEFS

LEXY, LEYX, LT = "X .<_ Y", "Y .<_ X", "X .< Y"
PL = f"( {P} /\\ {LEXY} )"
V3 = ("pv3", "pltval3", "b l s",
      f"|- ( {P} -> ( {LT} <-> ( {LEXY} /\\ -. {LEYX} ) ) )")
PV = ("pv", "pltval", "l s",
      f"|- ( {P} -> ( {LT} <-> ( {LEXY} /\\ X =/= Y ) ) )")
AS = ("as", "posasymb", "b l",
      f"|- ( {P} -> ( ( {LEXY} /\\ {LEYX} ) <-> X = Y ) )")


def closed(label, lean, module, text, concl, steps, hyps="bls"):
    """Packs a closed poset theorem."""
    names = {"b": ("b", HB), "l": ("l", HL), "s": ("s", HS)}
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[names[c] for c in hyps],
        concl=f"|- ( {P} -> {concl} )",
        steps=steps,
    )


posnltnleor = closed(
    "posnltnleor", "not__lt__iff__not__le__or__ge", OBASIC,
    "An element of a poset is not strictly less than another iff it is "
    "not less than or equal to it or the other is less than or equal "
    "to the first.",
    f"( -. {LT} <-> ( -. {LEXY} \\/ {LEYX} ) )",
    [
        V3,
        ("n", "notbid", "pv3"),
        ("i1", "iman", "", f"|- ( ( {LEXY} -> {LEYX} ) <-> "
         f"-. ( {LEXY} /\\ -. {LEYX} ) )"),
        ("i2", "imor", "",
         f"|- ( ( {LEXY} -> {LEYX} ) <-> ( -. {LEXY} \\/ {LEYX} ) )"),
        ("i3", "bitr3i", "i1 i2"),
        ("qed", "bitrdi", "n i3"),
    ],
)

posnltleim = closed(
    "posnltleim", "not__lt__iff__le__imp__ge", OBASIC,
    "An element of a poset is not strictly less than another iff the "
    "first being less than or equal to the second implies the "
    "converse.",
    f"( -. {LT} <-> ( {LEXY} -> {LEYX} ) )",
    [
        V3,
        ("n", "notbid", "pv3"),
        ("i1", "iman", "", f"|- ( ( {LEXY} -> {LEYX} ) <-> "
         f"-. ( {LEXY} /\\ -. {LEYX} ) )"),
        ("qed", "bitr4di", "n i1"),
    ],
)

posnenle = dict(
    label="posnenle", lean="ne__of__not__le", module=OBASIC,
    text="An element of a poset that is not less than or equal to "
    "something is different from it.",
    hyps=[("b", HB), ("l", HL)],
    concl=f"|- ( {A2} -> ( -. {LEXY} -> X =/= Y ) )",
    steps=[
        ("e", "poseqle", "b l", f"|- ( {A2} -> ( X = Y -> {LEXY} ) )"),
        ("qed", "necon3bd", "e"),
    ],
)

posleltne = closed(
    "posleltne", "lt__iff__ne", OBASIC,
    "An element of a poset that is less than or equal to another is "
    "strictly less than it iff the two are different.",
    f"( {LEXY} -> ( {LT} <-> X =/= Y ) )",
    [PV, ("b1", "baibd", "pv"), ("qed", "ex", "b1")],
    hyps="ls",
)

poslenlteq = closed(
    "poslenlteq", "not__lt__iff__eq", OBASIC,
    "An element of a poset that is less than or equal to another is "
    "not strictly less than it iff the two are equal.",
    f"( {LEXY} -> ( -. {LT} <-> X = Y ) )",
    [
        PV,
        ("b1", "baibd", "pv"),
        ("b2", "necon2bbid", "b1"),
        ("b3", "bicomd", "b2"),
        ("qed", "ex", "b3"),
    ],
    hyps="ls",
)

posleeqge = closed(
    "posleeqge", "ge__iff__eq", OBASIC,
    "An element of a poset that is less than or equal to another is "
    "greater than or equal to it iff the two are equal.",
    f"( {LEXY} -> ( {LEYX} <-> X = Y ) )",
    [
        AS,
        ("c", "bicomd", "as"),
        ("b1", "baibd", "c"),
        ("b2", "bicomd", "b1"),
        ("qed", "ex", "b2"),
    ],
    hyps="bl",
)

posleeqorlt = closed(
    "posleeqorlt", "le__iff__eq__or__lt", OBASIC,
    "An element of a poset is less than or equal to another iff it is "
    "equal to it or strictly less than it.  Version of ~ pleval2 with "
    "the alternatives swapped.",
    f"( {LEXY} <-> ( X = Y \\/ {LT} ) )",
    [
        ("pv2", "pleval2", "b l s",
         f"|- ( {P} -> ( {LEXY} <-> ( {LT} \\/ X = Y ) ) )"),
        ("oc", "orcom", "",
         f"|- ( ( {LT} \\/ X = Y ) <-> ( X = Y \\/ {LT} ) )"),
        ("qed", "bitrdi", "pv2 oc"),
    ],
)

posneleltb = closed(
    "posneleltb", "Ne.le__iff__lt", OBASIC,
    "For two different elements of a poset, less than or equal is the "
    "same as strictly less.",
    f"( X =/= Y -> ( {LEXY} <-> {LT} ) )",
    [
        PV,
        ("b1", "rbaibd", "pv"),
        ("b2", "bicomd", "b1"),
        ("qed", "ex", "b2"),
    ],
    hyps="ls",
)

posnenleor = closed(
    "posnenleor", "Ne.not__le__or__not__ge", OBASIC,
    "For two different elements of a poset, one of the two orderings "
    "between them fails.",
    f"( X =/= Y -> ( -. {LEXY} \\/ -. {LEYX} ) )",
    [
        AS,
        ("c", "bicomd", "as"),
        ("n", "necon3abid", "c"),
        ("ia", "ianor", "", f"|- ( -. ( {LEXY} /\\ {LEYX} ) <-> "
         f"( -. {LEXY} \\/ -. {LEYX} ) )"),
        ("b1", "bitrdi", "n ia"),
        ("qed", "biimpd", "b1"),
    ],
    hyps="bl",
)

H = f"( X =/= Y <-> {LT} )"
PH = f"( {P} /\\ {H} )"
posneltle = closed(
    "posneltle", "ne__iff__lt__iff__le", OBASIC,
    "In a poset, being different is equivalent to being strictly less "
    "exactly when the first element is less than or equal to the "
    "second.",
    f"( {H} <-> {LEXY} )",
    [
        ("ei", "poseqle", "b l", f"|- ( {A2} -> ( X = Y -> {LEXY} ) )"),
        ("e3", "3adant3", "ei", f"|- ( {P} -> ( X = Y -> {LEXY} ) )"),
        ("c1", "adantr", "e3", f"|- ( {PH} -> ( X = Y -> {LEXY} ) )"),
        ("h", "simpr", "", f"|- ( {PH} -> {H} )"),
        ("h1", "biimpd", "h"),
        ("pl", "pltle", "l s", f"|- ( {P} -> ( {LT} -> {LEXY} ) )"),
        ("pla", "adantr", "pl", f"|- ( {PH} -> ( {LT} -> {LEXY} ) )"),
        ("c2", "syld", "h1 pla"),
        ("f1", "pm2.61dne", "c1 c2"),
        ("f", "ex", "f1"),
        PV,
        ("b1", "baibd", "pv"),
        ("b2", "bicomd", "b1"),
        ("r", "ex", "b2"),
        ("qed", "impbid", "f r"),
    ],
)

DH = [
    ("1", "|- ( ph -> K e. Poset )"),
    ("2", "|- ( ph -> X e. B )"),
    ("3", "|- ( ph -> Y e. B )"),
    ("4", f"|- ( ph -> {LEXY} )"),
]

poseqlenltd = dict(
    label="poseqlenltd", lean="eq__of__le__of__not__lt", module=OBASIC,
    text="An element of a poset that is less than or equal to another "
    "without being strictly less is equal to it (deduction form).",
    hyps=[("b", HB), ("l", HL), ("s", HS)] + DH
    + [("5", f"|- ( ph -> -. {LT} )")],
    concl="|- ( ph -> X = Y )",
    steps=[
        ("ei", "poseqnlt", "b l s",
         f"|- ( {P} -> ( X = Y <-> ( {LEXY} /\\ -. {LT} ) ) )"),
        ("e", "syl3anc", "1 2 3 ei"),
        ("qed", "mpbir2and", "4 5 e"),
    ],
)

posltlenled = dict(
    label="posltlenled", lean="lt__of__le__not__ge", module=PDEFS,
    text="An element of a poset that is less than or equal to another "
    "while the converse fails is strictly less than it (deduction "
    "form).",
    hyps=[("b", HB), ("l", HL), ("s", HS)] + DH
    + [("5", f"|- ( ph -> -. {LEYX} )")],
    concl=f"|- ( ph -> {LT} )",
    steps=[
        ("ei", "pltval3", "b l s",
         f"|- ( {P} -> ( {LT} <-> ( {LEXY} /\\ -. {LEYX} ) ) )"),
        ("e", "syl3anc", "1 2 3 ei"),
        ("qed", "mpbir2and", "4 5 e"),
    ],
)


def three(label, lean, text, strict):
    """Builds an ordering transported along two orderings."""
    r = ".<" if strict else ".<_"
    first = "plelttr" if strict else "postr"
    second = "pltletr" if strict else "postr"
    hyp1 = "b l s" if strict else "b l"
    hyps = [("b", HB), ("l", HL)] + ([("s", HS)] if strict else [])
    return dict(
        label=label, lean=lean, module=OBASIC, text=text,
        hyps=hyps + [
            ("1", "|- ( ph -> K e. Poset )"),
            ("2", "|- ( ph -> X e. B )"),
            ("3", "|- ( ph -> Y e. B )"),
            ("4", "|- ( ph -> Z e. B )"),
            ("5", "|- ( ph -> W e. B )"),
            ("6", "|- ( ph -> Z .<_ X )"),
            ("7", "|- ( ph -> Y .<_ W )"),
        ],
        concl=f"|- ( ph -> ( X {r} Y -> Z {r} W ) )",
        steps=[
            ("t1i", first, hyp1, "|- ( ( K e. Poset /\\ ( Z e. B /\\ X e. B "
             f"/\\ Y e. B ) ) -> ( ( Z .<_ X /\\ X {r} Y ) -> Z {r} Y ) )"),
            ("t1s", "syl13anc", "1 4 2 3 t1i"),
            ("t1", "mpand", "6 t1s"),
            ("t2i", second, hyp1, "|- ( ( K e. Poset /\\ ( Z e. B /\\ Y e. B "
             f"/\\ W e. B ) ) -> ( ( Z {r} Y /\\ Y .<_ W ) -> Z {r} W ) )"),
            ("t2s", "syl13anc", "1 4 3 5 t2i"),
            ("t2", "mpan2d", "7 t2s"),
            ("qed", "syld", "t1 t2"),
        ],
    )


posle3trd = three(
    "posle3trd", "le__imp__le__of__le__of__le",
    "An ordering between two elements of a poset carries over to a "
    "lesser first element and a greater second element (deduction "
    "form).",
    False)
poslt3trd = three(
    "poslt3trd", "lt__imp__lt__of__le__of__le",
    "A strict ordering between two elements of a poset carries over to "
    "a lesser first element and a greater second element (deduction "
    "form).",
    True)

ALL = [
    posnltnleor, posnltleim, posnenle, posleltne, poslenlteq, posleeqge,
    posleeqorlt, posneleltb, posnenleor, posneltle, poseqlenltd,
    posltlenled, posle3trd, poslt3trd,
]
