"""Open order theory rows: distributive, complete lattices, posets."""
from theorems import HB, HL, HJ, HM, D
from theorems11 import HS
from theorems15 import P, PDEFS, OBASIC
from theorems6 import H0, H1, A, P3, BASIC

AUTHOR = "opus"
LDEFS = "Mathlib.Order.Defs.Lattice"
NAMES = {"b": HB, "l": HL, "s": HS, "z": H0, "t": H1, "j": HJ, "m": HM}


def thm(label, lean, module, text, hyps, ante, concl, steps):
    """Packs one closed order theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


DSTART = [
    ("d", "simpl", "", f"|- ( {D} -> K e. DLat )"),
    ("dl", "dlatl", "", "|- ( K e. DLat -> K e. Lat )"),
    ("k", "syl", "d dl"),
    ("x", "simpr1", "", f"|- ( {D} -> X e. B )"),
    ("y", "simpr2", "", f"|- ( {D} -> Y e. B )"),
    ("z", "simpr3", "", f"|- ( {D} -> Z e. B )"),
]


def dle(label, lean, text, o, i, lemma, cl, hcl):
    """Builds the inequality form of a distributive law."""
    yz = f"( Y {i} Z )"
    lhs = f"( X {o} {yz} )"
    rhs = f"( ( X {o} Y ) {i} ( X {o} Z ) )"
    lc, lh = ("latjcl", "b j") if o == ".\\/" else ("latmcl", "b m")
    return thm(
        label, lean, LDEFS, text, "bljm", D,
        f"{rhs} .<_ {lhs}" if o == ".\\/" else f"{lhs} .<_ {rhs}",
        DSTART + [
            ("c1i", cl, hcl, "|- ( ( K e. Lat /\\ Y e. B /\\ Z e. B ) -> "
             f"{yz} e. B )"),
            ("c1", "syl3anc", "k y z c1i"),
            ("c2i", lc, lh, f"|- ( ( K e. Lat /\\ X e. B /\\ {yz} e. B ) "
             f"-> {lhs} e. B )"),
            ("c2", "syl3anc", "k x c1 c2i"),
            ("ri", "latref", "b l",
             f"|- ( ( K e. Lat /\\ {lhs} e. B ) -> {lhs} .<_ {lhs} )"),
            ("r", "syl2anc", "k c2 ri"),
            ("ei", lemma, "b j m", f"|- ( {D} -> {lhs} = {rhs} )"),
            ("qed", "eqbrtrrd" if o == ".\\/" else "breqtrd", "ei r"
             if o == ".\\/" else "r ei"),
        ],
    )


dlatjmle = dle(
    "dlatjmle", "le__sup__inf",
    "In a distributive lattice, the meet of two joins with a common "
    "element is less than or equal to the join of that element with "
    "the meet of the others.  Inequality form of ~ dlatjmdi .",
    ".\\/", "./\\", "dlatjmdi", "latmcl", "b m",
)
dlatmjle = dle(
    "dlatmjle", "inf__sup__le",
    "In a distributive lattice, the meet of an element with a join is "
    "less than or equal to the join of the two meets.  Inequality form "
    "of ~ dlatmjdi , converse of ~ latledi .",
    "./\\", ".\\/", "dlatmjdi", "latjcl", "b j",
)

ASTART = [
    ("k", "simpl", "", f"|- ( {A} -> K e. CLat )"),
    ("x", "simpr", "", f"|- ( {A} -> X e. B )"),
    ("cp", "clatpos", "", "|- ( K e. CLat -> K e. Poset )"),
    ("kp", "syl", "k cp"),
]
ZCL = [
    ("zci", "clat0cl", "b z", "|- ( K e. CLat -> .0. e. B )"),
    ("zc", "syl", "k zci"),
]
TCL = [
    ("tci", "clat1cl", "b t", "|- ( K e. CLat -> .1. e. B )"),
    ("tc", "syl", "k tci"),
]


def pv(a, b, fa, fb):
    """Returns the steps unfolding a strict order with pltval."""
    return [
        ("pvi", "pltval", "l s", f"|- ( ( K e. CLat /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} .< {b} <-> ( {a} .<_ {b} /\\ "
         f"{a} =/= {b} ) ) )"),
        ("pv", "syl3anc", f"k {fa} {fb} pvi"),
    ]


clat0lt = thm(
    "clat0lt", "bot__lt__iff__ne__bot", BASIC,
    "The least element of a complete lattice is strictly less than an "
    "element iff the element is not the least element.",
    "blsz", A, "( .0. .< X <-> X =/= .0. )",
    ASTART + ZCL + pv(".0.", "X", "zc", "x") + [
        ("le", "clat0le", "b l z", f"|- ( {A} -> .0. .<_ X )"),
        ("ib", "ibar", "", "|- ( .0. .<_ X -> ( .0. =/= X <-> "
         "( .0. .<_ X /\\ .0. =/= X ) ) )"),
        ("ibs", "syl", "le ib"),
        ("e", "bitr4d", "pv ibs"),
        ("nc", "necom", "", "|- ( .0. =/= X <-> X =/= .0. )"),
        ("qed", "bitrdi", "e nc"),
    ],
)

clatlt1 = thm(
    "clatlt1", "lt__top__iff__ne__top", BASIC,
    "An element of a complete lattice is strictly less than the "
    "greatest element iff it is not the greatest element.",
    "blst", A, "( X .< .1. <-> X =/= .1. )",
    ASTART + TCL + pv("X", ".1.", "x", "tc") + [
        ("le", "clatle1", "b l t", f"|- ( {A} -> X .<_ .1. )"),
        ("ib", "ibar", "", "|- ( X .<_ .1. -> ( X =/= .1. <-> "
         "( X .<_ .1. /\\ X =/= .1. ) ) )"),
        ("ibs", "syl", "le ib"),
        ("qed", "bitr4d", "pv ibs"),
    ],
)

clatnlt0 = thm(
    "clatnlt0", "not__lt__bot", BASIC,
    "No element of a complete lattice is strictly less than the least "
    "element.",
    "blsz", A, "-. X .< .0.",
    ASTART + ZCL + pv("X", ".0.", "x", "zc") + [
        ("c", "clatle0", "b l z",
         f"|- ( {A} -> ( X .<_ .0. <-> X = .0. ) )"),
        ("a", "anbi1d", "c", f"|- ( {A} -> ( ( X .<_ .0. /\\ X =/= .0. ) "
         "<-> ( X = .0. /\\ X =/= .0. ) ) )"),
        ("e", "bitrd", "pv a"),
        ("n", "nonconne", "", "|- -. ( X = .0. /\\ X =/= .0. )"),
        ("qed", "mtbiri", "n e"),
    ],
)

clatn1lt = thm(
    "clatn1lt", "not__top__lt", BASIC,
    "The greatest element of a complete lattice is not strictly less "
    "than any element.",
    "blst", A, "-. .1. .< X",
    ASTART + TCL + pv(".1.", "X", "tc", "x") + [
        ("c0", "clat1le", "b l t",
         f"|- ( {A} -> ( .1. .<_ X <-> X = .1. ) )"),
        ("ec", "eqcom", "", "|- ( X = .1. <-> .1. = X )"),
        ("c", "bitrdi", "c0 ec"),
        ("a", "anbi1d", "c", f"|- ( {A} -> ( ( .1. .<_ X /\\ .1. =/= X ) "
         "<-> ( .1. = X /\\ .1. =/= X ) ) )"),
        ("e", "bitrd", "pv a"),
        ("n", "nonconne", "", "|- -. ( .1. = X /\\ .1. =/= X )"),
        ("qed", "mtbiri", "n e"),
    ],
)


def pe(a, b, fa, fb):
    """Returns the steps splitting an order into strict order or equality."""
    return [
        ("pei", "pleval2", "b l s", f"|- ( ( K e. Poset /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} .<_ {b} <-> ( {a} .< {b} \\/ "
         f"{a} = {b} ) ) )"),
        ("pe", "syl3anc", f"kp {fa} {fb} pei"),
    ]


clateq0orlt = thm(
    "clateq0orlt", "eq__bot__or__bot__lt", BASIC,
    "An element of a complete lattice is either the least element or "
    "strictly greater than it.",
    "blsz", A, "( X = .0. \\/ .0. .< X )",
    ASTART + ZCL + pe(".0.", "X", "zc", "x") + [
        ("le", "clat0le", "b l z", f"|- ( {A} -> .0. .<_ X )"),
        ("o", "mpbid", "le pe"),
        ("oc", "orcomd", "o"),
        ("ec", "eqcom", "", "|- ( .0. = X <-> X = .0. )"),
        ("eo", "orbi1i", "ec",
         "|- ( ( .0. = X \\/ .0. .< X ) <-> ( X = .0. \\/ .0. .< X ) )"),
        ("qed", "sylib", "oc eo"),
    ],
)

clateq1orlt = thm(
    "clateq1orlt", "eq__top__or__lt__top", BASIC,
    "An element of a complete lattice is either the greatest element or "
    "strictly less than it.",
    "blst", A, "( X = .1. \\/ X .< .1. )",
    ASTART + TCL + pe("X", ".1.", "x", "tc") + [
        ("le", "clatle1", "b l t", f"|- ( {A} -> X .<_ .1. )"),
        ("o", "mpbid", "le pe"),
        ("qed", "orcomd", "o"),
    ],
)

P3START = [
    ("k", "simp1", "", f"|- ( {P3} -> K e. CLat )"),
    ("x", "simp2", "", f"|- ( {P3} -> X e. B )"),
    ("y", "simp3", "", f"|- ( {P3} -> Y e. B )"),
    ("cp", "clatpos", "", "|- ( K e. CLat -> K e. Poset )"),
    ("kp", "syl", "k cp"),
]

clat0ltlt = thm(
    "clat0ltlt", "bot__lt__of__lt", BASIC,
    "An element of a complete lattice that is strictly greater than "
    "some element is strictly greater than the least element.",
    "blsz", P3, "( X .< Y -> .0. .< Y )",
    P3START + ZCL + [
        ("lei", "clat0le", "b l z",
         "|- ( ( K e. CLat /\\ X e. B ) -> .0. .<_ X )"),
        ("le", "syl2anc", "k x lei"),
        ("tri", "plelttr", "b l s", "|- ( ( K e. Poset /\\ ( .0. e. B /\\ "
         "X e. B /\\ Y e. B ) ) -> ( ( .0. .<_ X /\\ X .< Y ) -> "
         ".0. .< Y ) )"),
        ("tr", "syl13anc", "kp zc x y tri"),
        ("qed", "mpand", "le tr"),
    ],
)

clatltlt1 = thm(
    "clatltlt1", "lt__top__of__lt", BASIC,
    "An element of a complete lattice that is strictly less than some "
    "element is strictly less than the greatest element.",
    "blst", P3, "( X .< Y -> X .< .1. )",
    P3START + TCL + [
        ("lei", "clatle1", "b l t",
         "|- ( ( K e. CLat /\\ Y e. B ) -> Y .<_ .1. )"),
        ("le", "syl2anc", "k y lei"),
        ("tri", "pltletr", "b l s", "|- ( ( K e. Poset /\\ ( X e. B /\\ "
         "Y e. B /\\ .1. e. B ) ) -> ( ( X .< Y /\\ Y .<_ .1. ) -> "
         "X .< .1. ) )"),
        ("tr", "syl13anc", "kp x y tc tri"),
        ("qed", "mpan2d", "le tr"),
    ],
)

clatltne0 = thm(
    "clatltne0", "ne__bot__of__gt", BASIC,
    "An element of a complete lattice that is strictly greater than "
    "some element is not the least element.",
    "blsz", P3, "( X .< Y -> Y =/= .0. )",
    [
        ("k", "simp1", "", f"|- ( {P3} -> K e. CLat )"),
        ("y", "simp3", "", f"|- ( {P3} -> Y e. B )"),
        ("a", "clat0ltlt", "b l s z", f"|- ( {P3} -> ( X .< Y -> "
         ".0. .< Y ) )"),
        ("ci", "clat0lt", "b l s z", "|- ( ( K e. CLat /\\ Y e. B ) -> "
         "( .0. .< Y <-> Y =/= .0. ) )"),
        ("c", "syl2anc", "k y ci"),
        ("qed", "sylibd", "a c"),
    ],
)

clatltne1 = thm(
    "clatltne1", "ne__top__of__lt", BASIC,
    "An element of a complete lattice that is strictly less than some "
    "element is not the greatest element.",
    "blst", P3, "( X .< Y -> X =/= .1. )",
    [
        ("k", "simp1", "", f"|- ( {P3} -> K e. CLat )"),
        ("x", "simp2", "", f"|- ( {P3} -> X e. B )"),
        ("a", "clatltlt1", "b l s t", f"|- ( {P3} -> ( X .< Y -> "
         "X .< .1. ) )"),
        ("ci", "clatlt1", "b l s t", "|- ( ( K e. CLat /\\ X e. B ) -> "
         "( X .< .1. <-> X =/= .1. ) )"),
        ("c", "syl2anc", "k x ci"),
        ("qed", "sylibd", "a c"),
    ],
)

clatnlt1b = thm(
    "clatnlt1b", "not__lt__top__iff", BASIC,
    "An element of a complete lattice is not strictly less than the "
    "greatest element iff it is the greatest element.",
    "blst", A, "( -. X .< .1. <-> X = .1. )",
    [
        ("a", "clatlt1", "b l s t", f"|- ( {A} -> ( X .< .1. <-> "
         "X =/= .1. ) )"),
        ("n", "notbid", "a"),
        ("e", "nne", "", "|- ( -. X =/= .1. <-> X = .1. )"),
        ("qed", "bitrdi", "n e"),
    ],
)

clatn0ltb = thm(
    "clatn0ltb", "not__bot__lt__iff", BASIC,
    "The least element of a complete lattice is not strictly less than "
    "an element iff the element is the least element.",
    "blsz", A, "( -. .0. .< X <-> X = .0. )",
    [
        ("a", "clat0lt", "b l s z", f"|- ( {A} -> ( .0. .< X <-> "
         "X =/= .0. ) )"),
        ("n", "notbid", "a"),
        ("e", "nne", "", "|- ( -. X =/= .0. <-> X = .0. )"),
        ("qed", "bitrdi", "n e"),
    ],
)

clatlt1nle = thm(
    "clatlt1nle", "lt__top__iff__not__top__le", BASIC,
    "An element of a complete lattice is strictly less than the "
    "greatest element iff the greatest element is not less than or "
    "equal to it.",
    "blst", A, "( X .< .1. <-> -. .1. .<_ X )",
    [
        ("a", "clatlt1", "b l s t", f"|- ( {A} -> ( X .< .1. <-> "
         "X =/= .1. ) )"),
        ("c", "clat1le", "b l t",
         f"|- ( {A} -> ( .1. .<_ X <-> X = .1. ) )"),
        ("n", "notbid", "c"),
        ("d", "df-ne", "", "|- ( X =/= .1. <-> -. X = .1. )"),
        ("e", "bitrdi", "a d"),
        ("qed", "bitr4d", "e n"),
    ],
)

clat0ltnle = thm(
    "clat0ltnle", "bot__lt__iff__not__le__bot", BASIC,
    "The least element of a complete lattice is strictly less than an "
    "element iff the element is not less than or equal to the least "
    "element.",
    "blsz", A, "( .0. .< X <-> -. X .<_ .0. )",
    [
        ("a", "clat0lt", "b l s z", f"|- ( {A} -> ( .0. .< X <-> "
         "X =/= .0. ) )"),
        ("c", "clatle0", "b l z",
         f"|- ( {A} -> ( X .<_ .0. <-> X = .0. ) )"),
        ("n", "notbid", "c"),
        ("d", "df-ne", "", "|- ( X =/= .0. <-> -. X = .0. )"),
        ("e", "bitrdi", "a d"),
        ("qed", "bitr4d", "e n"),
    ],
)

posltgeltd = dict(
    label="posltgeltd", lean="ge__imp__gt__of__lt", module=OBASIC,
    text="An element of a poset that is less than or equal to the lesser "
    "side of a strict ordering is strictly less than the greater side "
    "(deduction form).",
    hyps=[
        ("b", HB), ("l", HL), ("s", HS),
        ("1", "|- ( ph -> K e. Poset )"),
        ("2", "|- ( ph -> X e. B )"),
        ("3", "|- ( ph -> Y e. B )"),
        ("4", "|- ( ph -> Z e. B )"),
        ("5", "|- ( ph -> X .< Y )"),
    ],
    concl="|- ( ph -> ( Z .<_ X -> Z .< Y ) )",
    steps=[
        ("ti", "plelttr", "b l s", "|- ( ( K e. Poset /\\ ( Z e. B /\\ "
         "X e. B /\\ Y e. B ) ) -> ( ( Z .<_ X /\\ X .< Y ) -> "
         "Z .< Y ) )"),
        ("t", "syl13anc", "1 4 2 3 ti"),
        ("qed", "mpan2d", "5 t"),
    ],
)

LA, LB = "X .<_ Y", "Y .<_ X"
NA, NB = f"( {LA} /\\ -. {LB} )", f"( {LB} /\\ -. {LA} )"
PSWAP = "( K e. Poset /\\ Y e. B /\\ X e. B )"
V = [
    ("v1", "pltval3", "b l s",
     f"|- ( {P} -> ( X .< Y <-> {NA} ) )"),
    ("v2i", "pltval3", "b l s",
     f"|- ( {PSWAP} -> ( Y .< X <-> {NB} ) )"),
    ("v2", "3com23", "v2i"),
]


def pthm(label, lean, text, concl, steps):
    """Packs one closed poset theorem about strict order."""
    return thm(label, lean, PDEFS, text, "bls", P, concl, V + steps)


IA, IB = f"( {LA} -> {LB} )", f"( {LB} -> {LA} )"
posltbile = pthm(
    "posltbile", "lt__iff__gt__iff__le__iff__ge",
    "Two elements of a poset are strictly ordered both ways or neither "
    "way iff they are ordered both ways or neither way.",
    f"( ( X .< Y <-> Y .< X ) <-> ( {LA} <-> {LB} ) )",
    [
        ("w", "bibi12d", "v1 v2"),
        ("s1", "annim", "", f"|- ( {NA} <-> -. {IA} )"),
        ("s2", "annim", "", f"|- ( {NB} <-> -. {IB} )"),
        ("s3", "bibi12i", "s1 s2"),
        ("s4", "notbi", "", f"|- ( ( {IA} <-> {IB} ) <-> "
         f"( -. {IA} <-> -. {IB} ) )"),
        ("s5", "dfbi3", "", f"|- ( ( {IA} <-> {IB} ) <-> ( ( {IA} /\\ {IB} "
         f") \\/ ( -. {IA} /\\ -. {IB} ) ) )"),
        ("s6", "pm5.13", "", f"|- ( {IA} \\/ {IB} )"),
        ("s7", "oran", "", f"|- ( ( {IA} \\/ {IB} ) <-> "
         f"-. ( -. {IA} /\\ -. {IB} ) )"),
        ("s8", "mpbi", "s6 s7"),
        ("s9", "biorfi", "s8", f"|- ( ( {IA} /\\ {IB} ) <-> ( ( -. {IA} "
         f"/\\ -. {IB} ) \\/ ( {IA} /\\ {IB} ) ) )"),
        ("s10", "orcom", "", f"|- ( ( ( -. {IA} /\\ -. {IB} ) \\/ ( {IA} "
         f"/\\ {IB} ) ) <-> ( ( {IA} /\\ {IB} ) \\/ ( -. {IA} /\\ "
         f"-. {IB} ) ) )"),
        ("s11", "dfbi2", "",
         f"|- ( ( {LA} <-> {LB} ) <-> ( {IA} /\\ {IB} ) )"),
        ("t1", "bitr4i", "s3 s4"),
        ("t2", "bitri", "t1 s5"),
        ("t3", "bitri", "s9 s10"),
        ("t4", "bitr4i", "t2 t3"),
        ("t5", "bitr4i", "t4 s11"),
        ("qed", "bitrdi", "w t5"),
    ],
)


def absorb(n, a, b, na):
    """Returns steps showing ( ( a /\\ -. b ) <-> a ) <-> ( a -> -. b )."""
    return [
        (n + "1", "bicom", "", f"|- ( ( {na} <-> {a} ) <-> "
         f"( {a} <-> {na} ) )"),
        (n + "2", "pm4.71", "", f"|- ( ( {a} -> -. {b} ) <-> "
         f"( {a} <-> {na} ) )"),
        (n, "bitr4i", f"{n}1 {n}2"),
    ]


posltbile2 = pthm(
    "posltbile2", "lt__iff__le__iff__gt__iff__ge",
    "In a poset, the strict order agrees with the order from one element "
    "to another iff it agrees with the order in the other direction.",
    f"( ( X .< Y <-> {LA} ) <-> ( Y .< X <-> {LB} ) )",
    [
        ("x1", "bibi1d", "v1",
         f"|- ( {P} -> ( ( X .< Y <-> {LA} ) <-> ( {NA} <-> {LA} ) ) )"),
        ("x2", "bibi1d", "v2",
         f"|- ( {P} -> ( ( Y .< X <-> {LB} ) <-> ( {NB} <-> {LB} ) ) )"),
    ] + absorb("ea", LA, LB, NA) + absorb("eb", LB, LA, NB) + [
        ("cb", "con2b", "",
         f"|- ( ( {LA} -> -. {LB} ) <-> ( {LB} -> -. {LA} ) )"),
        ("tt", "3bitr4i", "cb ea eb"),
        ("y", "bitrdi", "x1 tt"),
        ("qed", "bitr4d", "y x2"),
    ],
)


def neither(n, a, b, na):
    """Returns steps showing ( ( a /\\ -. b ) <-> b ) <-> -. ( b \\/ a )."""
    return [
        (n + "1", "nbbn", "", f"|- ( ( -. {b} <-> {na} ) <-> "
         f"-. ( {b} <-> {na} ) )"),
        (n + "2", "pm4.71r", "", f"|- ( ( -. {b} -> {a} ) <-> "
         f"( -. {b} <-> {na} ) )"),
        (n + "3", "df-or", "",
         f"|- ( ( {b} \\/ {a} ) <-> ( -. {b} -> {a} ) )"),
        (n + "4", "3bitri", f"{n}3 {n}2 {n}1"),
        (n + "5", "con2bii", f"{n}4"),
        (n + "6", "bicom", "",
         f"|- ( ( {na} <-> {b} ) <-> ( {b} <-> {na} ) )"),
        (n, "bitri", f"{n}6 {n}5"),
    ]


posltbile3 = pthm(
    "posltbile3", "lt__iff__ge__iff__gt__iff__le",
    "In a poset, the strict order from one element to another agrees "
    "with the reverse order iff the same holds with the elements "
    "swapped.",
    f"( ( X .< Y <-> {LB} ) <-> ( Y .< X <-> {LA} ) )",
    [
        ("x1", "bibi1d", "v1",
         f"|- ( {P} -> ( ( X .< Y <-> {LB} ) <-> ( {NA} <-> {LB} ) ) )"),
        ("x2", "bibi1d", "v2",
         f"|- ( {P} -> ( ( Y .< X <-> {LA} ) <-> ( {NB} <-> {LA} ) ) )"),
    ] + neither("ea", LA, LB, NA) + neither("eb", LB, LA, NB) + [
        ("oc", "orcom", "",
         f"|- ( ( {LB} \\/ {LA} ) <-> ( {LA} \\/ {LB} ) )"),
        ("no", "notbii", "oc"),
        ("tt", "3bitr4i", "no ea eb"),
        ("y", "bitrdi", "x1 tt"),
        ("qed", "bitr4d", "y x2"),
    ],
)

ALL = [
    dlatjmle, dlatmjle, clat0lt, clatlt1, clatnlt0, clatn1lt,
    clateq0orlt, clateq1orlt, clat0ltlt, clatltlt1, clatltne0, clatltne1,
    clatnlt1b, clatn0ltb, clatlt1nle, clat0ltnle, posltgeltd, posltbile,
    posltbile2, posltbile3,
]
