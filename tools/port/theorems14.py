"""Fourteenth batch: bounds of the sets of lower and upper bounds."""
from theorems import HB, HL
from theorems7 import HU, HG
from theorems8 import Z2, CBASIC

US, GS = "( U ` S )", "( G ` S )"
ZZ = "( {z2} /\\ z e. {c} )"


def dvs():
    """Returns distinct variable lines for the three bound variables."""
    out = ["$d x y $.", "$d x z $.", "$d y z $."]
    for var in ("x", "y", "z"):
        for other in ("B", "K", "S", "G", "U", ".<_"):
            out.append(f"$d {var} {other} $.")
    return out


def bounds(label, lean, text, lower):
    """Builds the bound of the set of lower or upper bounds."""
    def rel(a):
        return f"{a} .<_ y" if lower else f"y .<_ {a}"

    c = f"{{ x e. B | A. y e. S {rel('x')} }}"
    own = GS if lower else US
    out = f"( U ` {c} )" if lower else f"( G ` {c} )"
    zz = f"( {Z2} /\\ z e. {c} )"
    steps = [
        ("k", "simpl", "", f"|- ( {Z2} -> K e. CLat )"),
        ("s", "simpr", "", f"|- ( {Z2} -> S C_ B )"),
        ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
        ("kl", "syl", "k cl"),
        ("cs", "ssrab2", "", f"|- {c} C_ B"),
        ("csd", "a1i", "cs", f"|- ( {Z2} -> {c} C_ B )"),
        ("oc", "clatglbcl" if lower else "clatlubcl",
         "b g" if lower else "b u", f"|- ( {Z2} -> {own} e. B )"),
        ("oui", "clatlubcl" if lower else "clatglbcl",
         "b u" if lower else "b g",
         f"|- ( ( K e. CLat /\\ {c} C_ B ) -> {out} e. B )"),
        ("ouc", "syl2anc", "k csd oui"),
        ("m1", "clatglble" if lower else "lubub",
         "b l g" if lower else "b l u",
         f"|- ( ( K e. CLat /\\ S C_ B /\\ y e. S ) -> {rel(own)} )"),
        ("m2", "3expa", "m1"),
        ("m3", "ralrimiva", "m2"),
        ("w1", "breq1" if lower else "breq2", "",
         f"|- ( x = {own} -> ( {rel('x')} <-> {rel(own)} ) )"),
        ("w2", "ralbidv", "w1", f"|- ( x = {own} -> ( A. y e. S {rel('x')} "
         f"<-> A. y e. S {rel(own)} ) )"),
        ("w3", "elrab", "w2", f"|- ( {own} e. {c} <-> ( {own} e. B /\\ "
         f"A. y e. S {rel(own)} ) )"),
        ("mem", "sylanbrc", "oc m3 w3"),
        ("v1", "breq1" if lower else "breq2", "",
         f"|- ( x = z -> ( {rel('x')} <-> {rel('z')} ) )"),
        ("v2", "ralbidv", "v1", f"|- ( x = z -> ( A. y e. S {rel('x')} <-> "
         f"A. y e. S {rel('z')} ) )"),
        ("el", "elrab", "v2", f"|- ( z e. {c} <-> ( z e. B /\\ "
         f"A. y e. S {rel('z')} ) )"),
        ("zl", "simpr", "", f"|- ( {zz} -> z e. {c} )"),
        ("zp", "sylib", "zl el"),
        ("zb", "simpld", "zp"),
        ("za", "simprd", "zp"),
        ("zk", "simpll", "", f"|- ( {zz} -> K e. CLat )"),
        ("zs", "simplr", "", f"|- ( {zz} -> S C_ B )"),
    ]
    if lower:
        steps += [
            ("bi", "lubub", "b l u", f"|- ( ( K e. CLat /\\ {c} C_ B /\\ "
             f"{own} e. {c} ) -> {own} .<_ {out} )"),
            ("d2", "syl3anc", "k csd mem bi"),
            ("lgi", "clatleglb", "b l g", "|- ( ( K e. CLat /\\ z e. B /\\ "
             f"S C_ B ) -> ( z .<_ {own} <-> A. y e. S z .<_ y ) )"),
            ("lg", "syl3anc", "zk zb zs lgi"),
            ("zle", "mpbird", "za lg"),
            ("all", "ralrimiva", "zle"),
            ("li", "lubl", "b l u", f"|- ( ( K e. CLat /\\ {c} C_ B /\\ "
             f"{own} e. B ) -> ( A. z e. {c} z .<_ {own} -> "
             f"{out} .<_ {own} ) )"),
            ("l1", "syl3anc", "k csd oc li"),
            ("d1", "mpd", "all l1"),
        ]
    else:
        steps += [
            ("bi", "clatglble", "b l g", f"|- ( ( K e. CLat /\\ {c} C_ B /\\ "
             f"{own} e. {c} ) -> {out} .<_ {own} )"),
            ("d1", "syl3anc", "k csd mem bi"),
            ("lgi", "lubl", "b l u", "|- ( ( K e. CLat /\\ S C_ B /\\ "
             f"z e. B ) -> ( A. y e. S y .<_ z -> {own} .<_ z ) )"),
            ("lg", "syl3anc", "zk zs zb lgi"),
            ("zle", "mpd", "za lg"),
            ("all", "ralrimiva", "zle"),
            ("li", "clatleglb", "b l g", f"|- ( ( K e. CLat /\\ {own} e. B "
             f"/\\ {c} C_ B ) -> ( {own} .<_ {out} <-> "
             f"A. z e. {c} {own} .<_ z ) )"),
            ("l1", "syl3anc", "k oc csd li"),
            ("d2", "mpbird", "all l1"),
        ]
    steps.append(("qed", "latasymd", "b l kl ouc oc d1 d2"))
    return dict(
        label=label, lean=lean, module=CBASIC, text=text,
        dvlines=dvs(),
        hyps=[("b", HB), ("l", HL), ("u", HU), ("g", HG)],
        concl=f"|- ( {Z2} -> {out} = {own} )",
        steps=steps,
    )


clatlublb = bounds(
    "clatlublb", "sSup__lowerBounds__eq__sInf",
    "The least upper bound of the set of lower bounds of a subset of a "
    "complete lattice is the greatest lower bound of the subset.",
    True)
clatglbub = bounds(
    "clatglbub", "sInf__upperBounds__eq__sSup",
    "The greatest lower bound of the set of upper bounds of a subset "
    "of a complete lattice is the least upper bound of the subset.",
    False)

ALL = [clatlublb, clatglbub]
