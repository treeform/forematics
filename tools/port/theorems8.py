"""Eighth batch: more suprema and infima of complete lattices."""
from theorems import HB, HL, HJ, HM
from theorems2 import use13
from theorems6 import H0, H1, LE
from theorems7 import HU, HG

CBASIC = "Mathlib.Order.CompleteLattice.Basic"
V3 = "( K e. CLat /\\ S C_ B /\\ T C_ B )"
IN = "( S i^i T )"
VSTART = [
    ("k", "simp1", "", f"|- ( {V3} -> K e. CLat )"),
    ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
    ("kl", "syl", "k cl"),
    ("s", "simp2", "", f"|- ( {V3} -> S C_ B )"),
    ("t", "simp3", "", f"|- ( {V3} -> T C_ B )"),
    ("i1", "inss1", "", f"|- {IN} C_ S"),
    ("i2", "inss2", "", f"|- {IN} C_ T"),
    ("i1d", "a1i", "i1", f"|- ( {V3} -> {IN} C_ S )"),
    ("i2d", "a1i", "i2", f"|- ( {V3} -> {IN} C_ T )"),
    ("ss", "sstrid", "i1 s"),
]


def cl(name, ref, hyp, fn, sub, facts):
    """Returns the closure steps of a bound of a subset."""
    return [
        (name + "i", ref, hyp,
         f"|- ( ( K e. CLat /\\ {sub} C_ B ) -> ( {fn} ` {sub} ) e. B )"),
        (name, "syl2anc", f"{facts} {name}i"),
    ]


UI, US, UT = f"( U ` {IN} )", "( U ` S )", "( U ` T )"
clatlubinle = dict(
    label="clatlubinle", lean="sSup__inter__le", module=CBASIC,
    text="The least upper bound of the intersection of two subsets of a "
    "complete lattice is less than or equal to the meet of their least "
    "upper bounds.",
    hyps=[("b", HB), ("l", HL), ("u", HU), ("m", HM)],
    concl=f"|- ( {V3} -> {UI} .<_ ( {US} ./\\ {UT} ) )",
    steps=VSTART
    + cl("uc", "clatlubcl", "b u", "U", "S", "k s")
    + cl("tc", "clatlubcl", "b u", "U", "T", "k t")
    + cl("ic", "clatlubcl", "b u", "U", IN, "k ss")
    + [
        ("ai", "lubss", "b l u", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"{IN} C_ S ) -> {UI} .<_ {US} )"),
        ("a", "syl3anc", "k s i1d ai"),
        ("ci", "lubss", "b l u", f"|- ( ( K e. CLat /\\ T C_ B /\\ "
         f"{IN} C_ T ) -> {UI} .<_ {UT} )"),
        ("c", "syl3anc", "k t i2d ci"),
    ]
    + use13("q", "latlem12", "b l m", "kl ic uc tc", UI, US, UT,
            f"( ( {UI} .<_ {US} /\\ {UI} .<_ {UT} ) <-> "
            f"{UI} .<_ ( {US} ./\\ {UT} ) )")
    + [("qed", "mpbi2and", "a c q")],
)

GI, GS, GT = f"( G ` {IN} )", "( G ` S )", "( G ` T )"
clatglbinle = dict(
    label="clatglbinle", lean="le__sInf__inter", module=CBASIC,
    text="The join of the greatest lower bounds of two subsets of a "
    "complete lattice is less than or equal to the greatest lower "
    "bound of their intersection.",
    hyps=[("b", HB), ("l", HL), ("g", HG), ("j", HJ)],
    concl=f"|- ( {V3} -> ( {GS} .\\/ {GT} ) .<_ {GI} )",
    steps=VSTART
    + cl("uc", "clatglbcl", "b g", "G", "S", "k s")
    + cl("tc", "clatglbcl", "b g", "G", "T", "k t")
    + cl("ic", "clatglbcl", "b g", "G", IN, "k ss")
    + [
        ("ai", "clatglbss", "b l g", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"{IN} C_ S ) -> {GS} .<_ {GI} )"),
        ("a", "syl3anc", "k s i1d ai"),
        ("ci", "clatglbss", "b l g", f"|- ( ( K e. CLat /\\ T C_ B /\\ "
         f"{IN} C_ T ) -> {GT} .<_ {GI} )"),
        ("c", "syl3anc", "k t i2d ci"),
    ]
    + use13("q", "latjle12", "b l j", "kl uc tc ic", GS, GT, GI,
            f"( ( {GS} .<_ {GI} /\\ {GT} .<_ {GI} ) <-> "
            f"( {GS} .\\/ {GT} ) .<_ {GI} )")
    + [("qed", "mpbi2and", "a c q")],
)

Z2 = "( K e. CLat /\\ S C_ B )"
ZY = f"( {Z2} /\\ y e. S )"


def alleq(label, lean, text, fn, hfn, name, clref, bound, hb, bname, zero):
    """Builds the law for a bound of a subset that equals 0 or 1."""
    fs = f"( {fn} ` S )"

    def rel(a):
        return f"{a} {LE} {bound}" if zero else f"{bound} {LE} {a}"

    iff = "clatle0" if zero else "clat1le"
    steps = [
        ("e", "eqid", "", f"|- {LE} = {LE}"),
        ("k", "simpl", "", f"|- ( {Z2} -> K e. CLat )"),
        ("s", "simpr", "", f"|- ( {Z2} -> S C_ B )"),
        ("fc", clref, f"b {name}", f"|- ( {Z2} -> {fs} e. B )"),
        ("zi", "clat0cl" if zero else "clat1cl", f"b {bname}",
         f"|- ( K e. CLat -> {bound} e. B )"),
        ("z", "syl", "k zi"),
        ("e1i", iff, f"b e {bname}", f"|- ( ( K e. CLat /\\ {fs} e. B ) -> "
         f"( {rel(fs)} <-> {fs} = {bound} ) )"),
        ("e1", "syl2anc", "k fc e1i"),
    ]
    if zero:
        steps += [
            ("e2i", "clatluble", f"b e {name}", f"|- ( ( K e. CLat /\\ "
             f"S C_ B /\\ {bound} e. B ) -> ( {rel(fs)} <-> "
             f"A. y e. S {rel('y')} ) )"),
            ("e2", "syl3anc", "k s z e2i"),
        ]
    else:
        steps += [
            ("e2i", "clatleglb", f"b e {name}", f"|- ( ( K e. CLat /\\ "
             f"{bound} e. B /\\ S C_ B ) -> ( {rel(fs)} <-> "
             f"A. y e. S {rel('y')} ) )"),
            ("e2", "syl3anc", "k z s e2i"),
        ]
    steps += [
        ("ky", "simpll", "", f"|- ( {ZY} -> K e. CLat )"),
        ("se", "ssel2", "", "|- ( ( S C_ B /\\ y e. S ) -> y e. B )"),
        ("yb", "adantll", "se", f"|- ( {ZY} -> y e. B )"),
        ("e3i", iff, f"b e {bname}", "|- ( ( K e. CLat /\\ y e. B ) -> "
         f"( {rel('y')} <-> y = {bound} ) )"),
        ("e3", "syl2anc", "ky yb e3i"),
        ("e4", "ralbidva", "e3"),
        ("e5", "bitrd", "e2 e4"),
        ("qed", "bitr3d", "e1 e5"),
    ]
    return dict(
        label=label, lean=lean, module=CBASIC, text=text,
        dv=f"B K S {fn} {bound}",
        hyps=[("b", HB), (name, hfn), (bname, hb)],
        concl=f"|- ( {Z2} -> ( {fs} = {bound} <-> A. y e. S y = {bound} ) )",
        steps=steps,
    )


clatlubeq0 = alleq(
    "clatlubeq0", "sSup__eq__bot",
    "The least upper bound of a subset of a complete lattice is the "
    "least element iff every member of the subset is the least "
    "element.",
    "U", HU, "u", "clatlubcl", ".0.", H0, "0", True)
clatglbeq1 = alleq(
    "clatglbeq1", "sInf__eq__top",
    "The greatest lower bound of a subset of a complete lattice is the "
    "greatest element iff every member of the subset is the greatest "
    "element.",
    "G", HG, "g", "clatglbcl", ".1.", H1, "1", False)

N = "( K e. CLat /\\ ( S C_ B /\\ T C_ B ) /\\ ( X e. S /\\ X e. T ) )"
clatglblelubin = dict(
    label="clatglblelubin", lean="sInf__le__sSup__of__nonempty__inter",
    module=CBASIC,
    text="The greatest lower bound of a subset of a complete lattice is "
    "less than or equal to the least upper bound of any subset that "
    "has a member in common with it.  The common member is ` X ` .",
    hyps=[("b", HB), ("l", HL), ("g", HG), ("u", HU)],
    concl=f"|- ( {N} -> {GS} .<_ {UT} )",
    steps=[
        ("k", "simp1", "", f"|- ( {N} -> K e. CLat )"),
        ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
        ("kl", "syl", "k cl"),
        ("s", "simp2l", "", f"|- ( {N} -> S C_ B )"),
        ("t", "simp2r", "", f"|- ( {N} -> T C_ B )"),
        ("xs", "simp3l", "", f"|- ( {N} -> X e. S )"),
        ("xt", "simp3r", "", f"|- ( {N} -> X e. T )"),
        ("xb", "sseldd", "s xs"),
    ]
    + cl("gc", "clatglbcl", "b g", "G", "S", "k s")
    + cl("uc", "clatlubcl", "b u", "U", "T", "k t")
    + [
        ("ai", "clatglble", "b l g",
         f"|- ( ( K e. CLat /\\ S C_ B /\\ X e. S ) -> {GS} .<_ X )"),
        ("a", "syl3anc", "k s xs ai"),
        ("ci", "lubub", "b l u",
         f"|- ( ( K e. CLat /\\ T C_ B /\\ X e. T ) -> X .<_ {UT} )"),
        ("c", "syl3anc", "k t xt ci"),
        ("qed", "lattrd", "b l kl gc xb uc a c"),
    ],
)

I3 = "( K e. CLat /\\ X e. B /\\ S C_ B )"
clatlubins = dict(
    label="clatlubins", lean="sSup__insert", module=CBASIC,
    text="The least upper bound of a subset of a complete lattice with "
    "one more element inserted is the join of that element with the "
    "least upper bound of the subset.",
    hyps=[("b", HB), ("j", HJ), ("u", HU)],
    concl=f"|- ( {I3} -> ( U ` ( {{ X }} u. S ) ) = ( X .\\/ {US} ) )",
    steps=[
        ("k", "simp1", "", f"|- ( {I3} -> K e. CLat )"),
        ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
        ("kl", "syl", "k cl"),
        ("x", "simp2", "", f"|- ( {I3} -> X e. B )"),
        ("s", "simp3", "", f"|- ( {I3} -> S C_ B )"),
        ("sn", "snssd", "x"),
        ("uni", "lubun", "b j u", "|- ( ( K e. CLat /\\ { X } C_ B /\\ "
         "S C_ B ) -> ( U ` ( { X } u. S ) ) = "
         f"( ( U ` {{ X }} ) .\\/ {US} ) )"),
        ("un", "syl3anc", "k sn s uni"),
        ("lsi", "lubsn", "b u",
         "|- ( ( K e. Lat /\\ X e. B ) -> ( U ` { X } ) = X )"),
        ("ls", "syl2anc", "kl x lsi"),
        ("o", "oveq1d", "ls", f"|- ( {I3} -> ( ( U ` {{ X }} ) .\\/ {US} ) "
         f"= ( X .\\/ {US} ) )"),
        ("qed", "eqtrd", "un o"),
    ],
)

ALL = [
    clatlubinle, clatglbinle, clatlubeq0, clatglbeq1, clatglblelubin,
    clatlubins,
]
