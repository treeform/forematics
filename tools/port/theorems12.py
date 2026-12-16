"""Twelfth batch: bounds of the empty set, the base set and pairs."""
from theorems import HB, HL, HJ, HM
from theorems6 import H0, H1, LE
from theorems7 import HU, HG

BOUNDS = "Mathlib.Order.Bounds.Basic"
CBASIC = "Mathlib.Order.CompleteLattice.Basic"
KC = "K e. CLat"
P3 = "( K e. CLat /\\ X e. B /\\ Y e. B )"
UE, GE = "( U ` (/) )", "( G ` (/) )"

EMPTY = [
    ("e", "eqid", "", f"|- {LE} = {LE}"),
    ("id", "id", "", f"|- ( {KC} -> {KC} )"),
    ("kl", "clatl", "", f"|- ( {KC} -> K e. Lat )"),
    ("ss", "0ss", "", "|- (/) C_ B"),
    ("ssd", "a1i", "ss", f"|- ( {KC} -> (/) C_ B )"),
]

clatlub0 = dict(
    label="clatlub0", lean="sSup__empty", module=BOUNDS,
    text="The least upper bound of the empty set in a complete lattice "
    "is the least element.",
    dv="B K U .0.",
    hyps=[("b", HB), ("u", HU), ("z", H0)],
    concl=f"|- ( {KC} -> {UE} = .0. )",
    steps=EMPTY + [
        ("zc", "clat0cl", "b z", f"|- ( {KC} -> .0. e. B )"),
        ("uci", "clatlubcl", "b u",
         f"|- ( ( {KC} /\\ (/) C_ B ) -> {UE} e. B )"),
        ("uc", "mpan2", "ss uci"),
        ("li", "lubl", "b e u", f"|- ( ( {KC} /\\ (/) C_ B /\\ .0. e. B ) "
         f"-> ( A. y e. (/) y {LE} .0. -> {UE} {LE} .0. ) )"),
        ("l1", "syl3anc", "id ssd zc li"),
        ("r0", "ral0", "", f"|- A. y e. (/) y {LE} .0."),
        ("r0d", "a1i", "r0", f"|- ( {KC} -> A. y e. (/) y {LE} .0. )"),
        ("d1", "mpd", "r0d l1"),
        ("d2i", "clat0le", "b e z",
         f"|- ( ( {KC} /\\ {UE} e. B ) -> .0. {LE} {UE} )"),
        ("d2", "mpdan", "uc d2i"),
        ("qed", "latasymd", "b e kl uc zc d1 d2"),
    ],
)

clatglb1 = dict(
    label="clatglb1", lean="sInf__empty", module=BOUNDS,
    text="The greatest lower bound of the empty set in a complete "
    "lattice is the greatest element.",
    dv="B K G .1.",
    hyps=[("b", HB), ("g", HG), ("t", H1)],
    concl=f"|- ( {KC} -> {GE} = .1. )",
    steps=EMPTY + [
        ("oc", "clat1cl", "b t", f"|- ( {KC} -> .1. e. B )"),
        ("gci", "clatglbcl", "b g",
         f"|- ( ( {KC} /\\ (/) C_ B ) -> {GE} e. B )"),
        ("gc", "mpan2", "ss gci"),
        ("li", "clatleglb", "b e g", f"|- ( ( {KC} /\\ .1. e. B /\\ "
         f"(/) C_ B ) -> ( .1. {LE} {GE} <-> A. y e. (/) .1. {LE} y ) )"),
        ("l1", "syl3anc", "id oc ssd li"),
        ("r0", "ral0", "", f"|- A. y e. (/) .1. {LE} y"),
        ("r0d", "a1i", "r0", f"|- ( {KC} -> A. y e. (/) .1. {LE} y )"),
        ("d1", "mpbird", "r0d l1"),
        ("d2i", "clatle1", "b e t",
         f"|- ( ( {KC} /\\ {GE} e. B ) -> {GE} {LE} .1. )"),
        ("d2", "mpdan", "gc d2i"),
        ("qed", "latasymd", "b e kl gc oc d2 d1"),
    ],
)

clatlub1 = dict(
    label="clatlub1", lean="sSup__univ", module=BOUNDS,
    text="The least upper bound of the base set of a complete lattice "
    "is the greatest element.",
    hyps=[("b", HB), ("u", HU), ("t", H1)],
    concl=f"|- ( {KC} -> ( U ` B ) = .1. )",
    steps=[
        ("v", "p1val", "b u t", f"|- ( {KC} -> .1. = ( U ` B ) )"),
        ("qed", "eqcomd", "v"),
    ],
)

clatglb0 = dict(
    label="clatglb0", lean="sInf__univ", module=BOUNDS,
    text="The greatest lower bound of the base set of a complete "
    "lattice is the least element.",
    hyps=[("b", HB), ("g", HG), ("z", H0)],
    concl=f"|- ( {KC} -> ( G ` B ) = .0. )",
    steps=[
        ("v", "p0val", "b g z", f"|- ( {KC} -> .0. = ( G ` B ) )"),
        ("qed", "eqcomd", "v"),
    ],
)


def pair(label, lean, text, fn, hfn, name, op, hop, ins, sn, lat):
    """Builds the bound of an unordered pair."""
    un = "( { X } u. { Y } )"
    fy = f"( {fn} ` {{ Y }} )"
    steps = [
        ("k", "simp1", "", f"|- ( {P3} -> K e. CLat )"),
        ("x", "simp2", "", f"|- ( {P3} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {P3} -> Y e. B )"),
        ("sny", "snssd", "y"),
        ("insi", ins, f"b {name} {hop[0]}" if fn == "G"
         else f"b {hop[0]} {name}",
         "|- ( ( K e. CLat /\\ X e. B /\\ { Y } C_ B ) -> "
         f"( {fn} ` {un} ) = ( X {op} {fy} ) )"),
        ("ins", "syl3anc", "k x sny insi"),
    ]
    if lat:
        steps += [
            ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
            ("kl", "syl", "k cl"),
            ("lsi", sn, f"b {name}",
             f"|- ( ( K e. Lat /\\ Y e. B ) -> {fy} = Y )"),
            ("ls", "syl2anc", "kl y lsi"),
        ]
    else:
        steps += [
            ("lsi", sn, f"b {name}",
             f"|- ( ( K e. CLat /\\ Y e. B ) -> {fy} = Y )"),
            ("ls", "syl2anc", "k y lsi"),
        ]
    steps += [
        ("o", "oveq2d", "ls",
         f"|- ( {P3} -> ( X {op} {fy} ) = ( X {op} Y ) )"),
        ("e1", "eqtrd", "ins o"),
        ("pr", "df-pr", "", f"|- {{ X , Y }} = {un}"),
        ("fv", "fveq2i", "pr",
         f"|- ( {fn} ` {{ X , Y }} ) = ( {fn} ` {un} )"),
        ("qed", "eqtrid", "fv e1"),
    ]
    return dict(
        label=label, lean=lean, module=BOUNDS, text=text,
        hyps=[("b", HB), (name, hfn), hop],
        concl=f"|- ( {P3} -> ( {fn} ` {{ X , Y }} ) = ( X {op} Y ) )",
        steps=steps,
    )


clatlubpr = pair(
    "clatlubpr", "sSup__pair",
    "The least upper bound of a pair of elements of a complete lattice "
    "is their join.",
    "U", HU, "u", ".\\/", ("j", HJ), "clatlubins", "lubsn", True)
clatglbpr = pair(
    "clatglbpr", "sInf__pair",
    "The greatest lower bound of a pair of elements of a complete "
    "lattice is their meet.",
    "G", HG, "g", "./\\", ("m", HM), "clatglbins", "clatglbsn", False)

N3 = "( K e. CLat /\\ T C_ B /\\ S C_ ( { .0. } u. T ) )"
ZT = "( { .0. } u. T )"
JO = "( join ` K )"
UT = "( U ` T )"
clatlubss0 = dict(
    label="clatlubss0", lean="sSup__le__sSup__of__subset__insert__bot",
    module=CBASIC,
    text="The least upper bound of a subset of a complete lattice does "
    "not exceed that of another subset if every member of the first is "
    "the least element or a member of the second.",
    hyps=[("b", HB), ("l", HL), ("u", HU), ("z", H0)],
    concl=f"|- ( {N3} -> ( U ` S ) .<_ {UT} )",
    steps=[
        ("ej", "eqid", "", f"|- {JO} = {JO}"),
        ("k", "simp1", "", f"|- ( {N3} -> K e. CLat )"),
        ("t", "simp2", "", f"|- ( {N3} -> T C_ B )"),
        ("ss", "simp3", "", f"|- ( {N3} -> S C_ {ZT} )"),
        ("zi", "clat0cl", "b z", "|- ( K e. CLat -> .0. e. B )"),
        ("zc", "syl", "k zi"),
        ("snz", "snssd", "zc"),
        ("un", "unssd", "snz t"),
        ("ai", "lubss", "b l u", f"|- ( ( K e. CLat /\\ {ZT} C_ B /\\ "
         f"S C_ {ZT} ) -> ( U ` S ) .<_ ( U ` {ZT} ) )"),
        ("a", "syl3anc", "k un ss ai"),
        ("insi", "clatlubins", "b ej u", "|- ( ( K e. CLat /\\ .0. e. B "
         f"/\\ T C_ B ) -> ( U ` {ZT} ) = ( .0. {JO} {UT} ) )"),
        ("ins", "syl3anc", "k zc t insi"),
        ("tci", "clatlubcl", "b u",
         f"|- ( ( K e. CLat /\\ T C_ B ) -> {UT} e. B )"),
        ("tc", "syl2anc", "k t tci"),
        ("j0i", "clatj02", "b ej z", f"|- ( ( K e. CLat /\\ {UT} e. B ) -> "
         f"( .0. {JO} {UT} ) = {UT} )"),
        ("j0", "syl2anc", "k tc j0i"),
        ("e1", "eqtrd", "ins j0"),
        ("qed", "breqtrd", "a e1"),
    ],
)

ALL = [
    clatlub0, clatglb1, clatlub1, clatglb0, clatlubpr, clatglbpr,
    clatlubss0,
]
