"""Tenth batch: more bound laws and bound characterizations."""
from theorems import HB, HL
from theorems6 import H0, H1, LE, A, BASIC
from theorems7 import HU, HG, Q, CDEFS

DH = [
    ("1", "|- ( ph -> K e. CLat )"),
    ("2", "|- ( ph -> X e. B )"),
    ("3", "|- ( ph -> Y e. B )"),
    ("4", "|- ( ph -> X .<_ Y )"),
]


def inst(name, iff, bname, a, rel, bound, facts):
    """Returns the steps instantiating clatle0 or clat1le."""
    return [
        (name + "i", iff, f"b l {bname}", f"|- ( ( K e. CLat /\\ {a} e. B ) "
         f"-> ( {rel} <-> {a} = {bound} ) )"),
        (name, "syl2anc", f"{facts} {name}i"),
    ]


clateq1led = dict(
    label="clateq1led", lean="eq__top__mono", module=BASIC,
    text="An element of a complete lattice that is greater than or "
    "equal to the greatest element is the greatest element (deduction "
    "form).",
    hyps=[("b", HB), ("l", HL), ("t", H1)] + DH
    + [("5", "|- ( ph -> X = .1. )")],
    concl="|- ( ph -> Y = .1. )",
    steps=[("r", "eqbrtrrd", "5 4")]
    + inst("c", "clat1le", "t", "Y", ".1. .<_ Y", ".1.", "1 3")
    + [("qed", "mpbid", "r c")],
)

clateq0led = dict(
    label="clateq0led", lean="eq__bot__mono", module=BASIC,
    text="An element of a complete lattice that is less than or equal "
    "to the least element is the least element (deduction form).",
    hyps=[("b", HB), ("l", HL), ("z", H0)] + DH
    + [("5", "|- ( ph -> Y = .0. )")],
    concl="|- ( ph -> X = .0. )",
    steps=[("r", "breqtrd", "4 5")]
    + inst("c", "clatle0", "z", "X", "X .<_ .0.", ".0.", "1 2")
    + [("qed", "mpbid", "r c")],
)

clatne1led = dict(
    label="clatne1led", lean="ne__top__of__le__ne__top", module=BASIC,
    text="An element of a complete lattice that is less than or equal "
    "to an element other than the greatest element is not the greatest "
    "element (deduction form).",
    hyps=[("b", HB), ("l", HL), ("t", H1)] + DH
    + [("5", "|- ( ph -> Y =/= .1. )")],
    concl="|- ( ph -> X =/= .1. )",
    steps=[
        ("b1", "breq1", "",
         "|- ( X = .1. -> ( X .<_ Y <-> .1. .<_ Y ) )"),
        ("b2", "biimpcd", "b1"),
        ("b3", "syl", "4 b2"),
    ]
    + inst("c", "clat1le", "t", "Y", ".1. .<_ Y", ".1.", "1 3")
    + [
        ("b4", "sylibd", "b3 c"),
        ("n", "necon3d", "b4"),
        ("qed", "mpd", "5 n"),
    ],
)

clatne0led = dict(
    label="clatne0led", lean="ne__bot__of__le__ne__bot", module=BASIC,
    text="An element of a complete lattice that is greater than or "
    "equal to an element other than the least element is not the least "
    "element (deduction form).",
    hyps=[("b", HB), ("l", HL), ("z", H0)] + DH
    + [("5", "|- ( ph -> X =/= .0. )")],
    concl="|- ( ph -> Y =/= .0. )",
    steps=[
        ("b1", "breq2", "",
         "|- ( Y = .0. -> ( X .<_ Y <-> X .<_ .0. ) )"),
        ("b2", "biimpcd", "b1"),
        ("b3", "syl", "4 b2"),
    ]
    + inst("c", "clatle0", "z", "X", "X .<_ .0.", ".0.", "1 2")
    + [
        ("b4", "sylibd", "b3 c"),
        ("n", "necon3d", "b4"),
        ("qed", "mpd", "5 n"),
    ],
)

F = f"( {A} /\\ .0. = .1. )"
clat01eq0 = dict(
    label="clat01eq0", lean="eq__bot__of__bot__eq__top", module=BASIC,
    text="If the least and greatest elements of a complete lattice are "
    "equal, every element is the least element.",
    hyps=[("b", HB), ("z", H0), ("t", H1)],
    concl=f"|- ( {A} -> ( .0. = .1. -> X = .0. ) )",
    steps=[
        ("e", "eqid", "", f"|- {LE} = {LE}"),
        ("le", "clatle1", "b e t", f"|- ( {A} -> X {LE} .1. )"),
        ("lef", "adantr", "le", f"|- ( {F} -> X {LE} .1. )"),
        ("eq", "simpr", "", f"|- ( {F} -> .0. = .1. )"),
        ("r", "breqtrrd", "lef eq"),
        ("c", "clatle0", "b e z",
         f"|- ( {A} -> ( X {LE} .0. <-> X = .0. ) )"),
        ("cf", "adantr", "c", f"|- ( {F} -> ( X {LE} .0. <-> X = .0. ) )"),
        ("m", "mpbid", "r cf"),
        ("qed", "ex", "m"),
    ],
)

clat01eq1 = dict(
    label="clat01eq1", lean="eq__top__of__bot__eq__top", module=BASIC,
    text="If the least and greatest elements of a complete lattice are "
    "equal, every element is the greatest element.",
    hyps=[("b", HB), ("z", H0), ("t", H1)],
    concl=f"|- ( {A} -> ( .0. = .1. -> X = .1. ) )",
    steps=[
        ("e", "eqid", "", f"|- {LE} = {LE}"),
        ("le", "clat0le", "b e z", f"|- ( {A} -> .0. {LE} X )"),
        ("lef", "adantr", "le", f"|- ( {F} -> .0. {LE} X )"),
        ("eq", "simpr", "", f"|- ( {F} -> .0. = .1. )"),
        ("r", "eqbrtrrd", "eq lef"),
        ("c", "clat1le", "b e t",
         f"|- ( {A} -> ( .1. {LE} X <-> X = .1. ) )"),
        ("cf", "adantr", "c", f"|- ( {F} -> ( .1. {LE} X <-> X = .1. ) )"),
        ("m", "mpbid", "r cf"),
        ("qed", "ex", "m"),
    ],
)

RZ = f"( {Q} /\\ z e. B )"
US, GS = "( U ` S )", "( G ` S )"
UPPER = "A. y e. S y .<_ z"
LOWER = "A. y e. S z .<_ y"


def dvs(fn):
    """Returns the distinct variable lines for the two bound variables."""
    out = ["$d y z $."]
    for var in ("y", "z"):
        for other in ("B", "K", "S", fn, "X", ".<_"):
            out.append(f"$d {var} {other} $.")
    return out


RSTART = [
    ("k", "simpl1", "", f"|- ( {RZ} -> K e. CLat )"),
    ("s", "simpl2", "", f"|- ( {RZ} -> S C_ B )"),
    ("x", "simpl3", "", f"|- ( {RZ} -> X e. B )"),
    ("zb", "simpr", "", f"|- ( {RZ} -> z e. B )"),
    ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
    ("kl", "syl", "k cl"),
]

clatlelub = dict(
    label="clatlelub", lean="le__sSup__iff", module=CDEFS,
    text="An element of a complete lattice is less than or equal to "
    "the least upper bound of a subset iff it is less than or equal to "
    "every upper bound of the subset.",
    dvlines=dvs("U"),
    hyps=[("b", HB), ("l", HL), ("u", HU)],
    concl=f"|- ( {Q} -> ( X .<_ {US} <-> A. z e. B ( {UPPER} -> "
    "X .<_ z ) ) )",
    steps=RSTART + [
        ("uci", "clatlubcl", "b u",
         f"|- ( ( K e. CLat /\\ S C_ B ) -> {US} e. B )"),
        ("uc", "syl2anc", "k s uci"),
        ("lui", "lubl", "b l u", "|- ( ( K e. CLat /\\ S C_ B /\\ z e. B ) "
         f"-> ( {UPPER} -> {US} .<_ z ) )"),
        ("lu", "syl3anc", "k s zb lui"),
        ("tri", "lattr", "b l", f"|- ( ( K e. Lat /\\ ( X e. B /\\ "
         f"{US} e. B /\\ z e. B ) ) -> ( ( X .<_ {US} /\\ {US} .<_ z ) -> "
         "X .<_ z ) )"),
        ("tr", "syl13anc", "kl x uc zb tri"),
        ("ex", "expd", "tr"),
        ("f1", "syl5d", "lu ex"),
        ("f", "ralrimdva", "f1"),
        ("u1", "lubub", "b l u",
         f"|- ( ( K e. CLat /\\ S C_ B /\\ y e. S ) -> y .<_ {US} )"),
        ("u2", "3expa", "u1"),
        ("u3", "ralrimiva", "u2"),
        ("ub", "3adant3", "u3", f"|- ( {Q} -> A. y e. S y .<_ {US} )"),
        ("q1", "breq2", "", f"|- ( z = {US} -> ( y .<_ z <-> y .<_ {US} ) )"),
        ("q2", "ralbidv", "q1", f"|- ( z = {US} -> ( {UPPER} <-> "
         f"A. y e. S y .<_ {US} ) )"),
        ("q3", "breq2", "", f"|- ( z = {US} -> ( X .<_ z <-> X .<_ {US} ) )"),
        ("q4", "imbi12d", "q2 q3"),
        ("q5", "rspcv", "q4", f"|- ( {US} e. B -> ( A. z e. B ( {UPPER} -> "
         f"X .<_ z ) -> ( A. y e. S y .<_ {US} -> X .<_ {US} ) ) )"),
        ("ucq", "3adant3", "uci", f"|- ( {Q} -> {US} e. B )"),
        ("q6", "syl", "ucq q5"),
        ("r", "mpid", "ub q6"),
        ("qed", "impbid", "f r"),
    ],
)

clatglbleb = dict(
    label="clatglbleb", lean="sInf__le__iff", module=CDEFS,
    text="The greatest lower bound of a subset of a complete lattice is "
    "less than or equal to an element iff every lower bound of the "
    "subset is.",
    dvlines=dvs("G"),
    hyps=[("b", HB), ("l", HL), ("g", HG)],
    concl=f"|- ( {Q} -> ( {GS} .<_ X <-> A. z e. B ( {LOWER} -> "
    "z .<_ X ) ) )",
    steps=RSTART + [
        ("gci", "clatglbcl", "b g",
         f"|- ( ( K e. CLat /\\ S C_ B ) -> {GS} e. B )"),
        ("gc", "syl2anc", "k s gci"),
        ("lgi", "clatleglb", "b l g", "|- ( ( K e. CLat /\\ z e. B /\\ "
         f"S C_ B ) -> ( z .<_ {GS} <-> {LOWER} ) )"),
        ("lg", "syl3anc", "k zb s lgi"),
        ("lu", "biimprd", "lg"),
        ("tri", "lattr", "b l", f"|- ( ( K e. Lat /\\ ( z e. B /\\ "
         f"{GS} e. B /\\ X e. B ) ) -> ( ( z .<_ {GS} /\\ {GS} .<_ X ) -> "
         "z .<_ X ) )"),
        ("tr", "syl13anc", "kl zb gc x tri"),
        ("ex", "expd", "tr"),
        ("co", "com23", "ex"),
        ("f1", "syl5d", "lu co"),
        ("f", "ralrimdva", "f1"),
        ("u1", "clatglble", "b l g",
         f"|- ( ( K e. CLat /\\ S C_ B /\\ y e. S ) -> {GS} .<_ y )"),
        ("u2", "3expa", "u1"),
        ("u3", "ralrimiva", "u2"),
        ("ub", "3adant3", "u3", f"|- ( {Q} -> A. y e. S {GS} .<_ y )"),
        ("q1", "breq1", "", f"|- ( z = {GS} -> ( z .<_ y <-> {GS} .<_ y ) )"),
        ("q2", "ralbidv", "q1", f"|- ( z = {GS} -> ( {LOWER} <-> "
         f"A. y e. S {GS} .<_ y ) )"),
        ("q3", "breq1", "", f"|- ( z = {GS} -> ( z .<_ X <-> {GS} .<_ X ) )"),
        ("q4", "imbi12d", "q2 q3"),
        ("q5", "rspcv", "q4", f"|- ( {GS} e. B -> ( A. z e. B ( {LOWER} -> "
         f"z .<_ X ) -> ( A. y e. S {GS} .<_ y -> {GS} .<_ X ) ) )"),
        ("gcq", "3adant3", "gci", f"|- ( {Q} -> {GS} e. B )"),
        ("q6", "syl", "gcq q5"),
        ("r", "mpid", "ub q6"),
        ("qed", "impbid", "f r"),
    ],
)

ALL = [
    clateq1led, clateq0led, clatne1led, clatne0led, clat01eq0,
    clat01eq1, clatlelub, clatglbleb,
]
