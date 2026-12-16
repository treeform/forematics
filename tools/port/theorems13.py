"""Thirteenth batch: bounds of subsets with a bound removed."""
from theorems import HB, HL, HM
from theorems6 import H0, H1, LE
from theorems7 import HU, HG
from theorems8 import Z2, cl, CBASIC

MEET = "( meet ` K )"
N3 = "( K e. CLat /\\ T C_ B /\\ S C_ ( { .1. } u. T ) )"
OT = "( { .1. } u. T )"
GT = "( G ` T )"
clatglbss1 = dict(
    label="clatglbss1", lean="sInf__le__sInf__of__subset__insert__top",
    module=CBASIC,
    text="The greatest lower bound of a subset of a complete lattice "
    "is at least that of another subset if every member of the first "
    "is the greatest element or a member of the second.",
    hyps=[("b", HB), ("l", HL), ("g", HG), ("t", H1)],
    concl=f"|- ( {N3} -> {GT} .<_ ( G ` S ) )",
    steps=[
        ("em", "eqid", "", f"|- {MEET} = {MEET}"),
        ("k", "simp1", "", f"|- ( {N3} -> K e. CLat )"),
        ("ts", "simp2", "", f"|- ( {N3} -> T C_ B )"),
        ("ss", "simp3", "", f"|- ( {N3} -> S C_ {OT} )"),
        ("oi", "clat1cl", "b t", "|- ( K e. CLat -> .1. e. B )"),
        ("oc", "syl", "k oi"),
        ("sno", "snssd", "oc"),
        ("un", "unssd", "sno ts"),
        ("ai", "clatglbss", "b l g", f"|- ( ( K e. CLat /\\ {OT} C_ B /\\ "
         f"S C_ {OT} ) -> ( G ` {OT} ) .<_ ( G ` S ) )"),
        ("a", "syl3anc", "k un ss ai"),
        ("insi", "clatglbins", "b g em", "|- ( ( K e. CLat /\\ .1. e. B "
         f"/\\ T C_ B ) -> ( G ` {OT} ) = ( .1. {MEET} {GT} ) )"),
        ("ins", "syl3anc", "k oc ts insi"),
    ]
    + cl("tc", "clatglbcl", "b g", "G", "T", "k ts")
    + [
        ("m1i", "clatm12", "b em t", f"|- ( ( K e. CLat /\\ {GT} e. B ) -> "
         f"( .1. {MEET} {GT} ) = {GT} )"),
        ("m1", "syl2anc", "k tc m1i"),
        ("e1", "eqtrd", "ins m1"),
        ("qed", "eqbrtrrd", "e1 a"),
    ],
)


def removed(label, lean, text, fn, hfn, name, bound, hb, bname, clref,
            mono, ext, lub):
    """Builds the bound of a subset with a bound element removed."""
    d = f"( S \\ {{ {bound} }} )"
    ud = f"( {{ {bound} }} u. {d} )"
    us = f"( {{ {bound} }} u. S )"
    fd, fs = f"( {fn} ` {d} )", f"( {fn} ` S )"
    steps = [
        ("e", "eqid", "", f"|- {LE} = {LE}"),
        ("k", "simpl", "", f"|- ( {Z2} -> K e. CLat )"),
        ("s", "simpr", "", f"|- ( {Z2} -> S C_ B )"),
        ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
        ("kl", "syl", "k cl"),
        ("ds", "difss", "", f"|- {d} C_ S"),
        ("dsd", "a1i", "ds", f"|- ( {Z2} -> {d} C_ S )"),
        ("db", "sstrid", "ds s"),
        ("fc", clref, f"b {name}", f"|- ( {Z2} -> {fs} e. B )"),
    ]
    steps += cl("dc", clref, f"b {name}", fn, d, "k db")
    steps += [
        ("u1", "ssun2", "", f"|- S C_ {us}"),
        ("u2", "undif2", "", f"|- {ud} = {us}"),
        ("u3", "sseqtrri", "u1 u2"),
        ("u3d", "a1i", "u3", f"|- ( {Z2} -> S C_ {ud} )"),
    ]
    if lub:
        steps += [
            ("d1i", mono, f"b e {name}", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
             f"{d} C_ S ) -> {fd} {LE} {fs} )"),
            ("d1", "syl3anc", "k s dsd d1i"),
            ("d2i", ext, f"b e {name} {bname}", f"|- ( ( K e. CLat /\\ "
             f"{d} C_ B /\\ S C_ {ud} ) -> {fs} {LE} {fd} )"),
            ("d2", "syl3anc", "k db u3d d2i"),
        ]
    else:
        steps += [
            ("d2i", mono, f"b e {name}", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
             f"{d} C_ S ) -> {fs} {LE} {fd} )"),
            ("d2", "syl3anc", "k s dsd d2i"),
            ("d1i", ext, f"b e {name} {bname}", f"|- ( ( K e. CLat /\\ "
             f"{d} C_ B /\\ S C_ {ud} ) -> {fd} {LE} {fs} )"),
            ("d1", "syl3anc", "k db u3d d1i"),
        ]
    steps.append(("qed", "latasymd", "b e kl dc fc d1 d2"))
    return dict(
        label=label, lean=lean, module=CBASIC, text=text,
        hyps=[("b", HB), (name, hfn), (bname, hb)],
        concl=f"|- ( {Z2} -> {fd} = {fs} )",
        steps=steps,
    )


clatlubdif0 = removed(
    "clatlubdif0", "sSup__sdiff__singleton__bot",
    "Removing the least element from a subset of a complete lattice "
    "does not change its least upper bound.",
    "U", HU, "u", ".0.", H0, "z", "clatlubcl", "lubss", "clatlubss0",
    True)
clatglbdif1 = removed(
    "clatglbdif1", "sInf__sdiff__singleton__top",
    "Removing the greatest element from a subset of a complete lattice "
    "does not change its greatest lower bound.",
    "G", HG, "g", ".1.", H1, "t", "clatglbcl", "clatglbss", "clatglbss1",
    False)


def empty_or(label, lean, text, fn, hfn, name, bound, hb, bname, alleq):
    """Builds the set form of a bound of a subset equal to 0 or 1."""
    fs = f"( {fn} ` S )"
    sn = f"{{ {bound} }}"
    return dict(
        label=label, lean=lean, module=CBASIC, text=text,
        dv=f"B K S {fn} {bound}",
        hyps=[("b", HB), (name, hfn), (bname, hb)],
        concl=f"|- ( {Z2} -> ( {fs} = {bound} <-> "
        f"( S = (/) \\/ S = {sn} ) ) )",
        steps=[
            ("e1", alleq, f"b {name} {bname}", f"|- ( {Z2} -> ( {fs} = "
             f"{bound} <-> A. y e. S y = {bound} ) )"),
            ("s1", "dfss3", "", f"|- ( S C_ {sn} <-> A. y e. S y e. {sn} )"),
            ("s2", "velsn", "", f"|- ( y e. {sn} <-> y = {bound} )"),
            ("s3", "ralbii", "s2", f"|- ( A. y e. S y e. {sn} <-> "
             f"A. y e. S y = {bound} )"),
            ("s4", "bitri", "s1 s3"),
            ("s5", "sssn", "",
             f"|- ( S C_ {sn} <-> ( S = (/) \\/ S = {sn} ) )"),
            ("s6", "bitr3i", "s4 s5"),
            ("qed", "bitrdi", "e1 s6"),
        ],
    )


clatlubeq0b = empty_or(
    "clatlubeq0b", "sSup__eq__bot'",
    "The least upper bound of a subset of a complete lattice is the "
    "least element iff the subset is empty or has the least element as "
    "its only member.",
    "U", HU, "u", ".0.", H0, "z", "clatlubeq0")
clatglbeq1b = empty_or(
    "clatglbeq1b", "sInf__eq__top'",
    "The greatest lower bound of a subset of a complete lattice is the "
    "greatest element iff the subset is empty or has the greatest "
    "element as its only member.",
    "G", HG, "g", ".1.", H1, "t", "clatglbeq1")

ALL = [clatglbss1, clatlubdif0, clatglbdif1, clatlubeq0b, clatglbeq1b]
