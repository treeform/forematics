"""Seventh batch: suprema and infima of complete lattices, from Mathlib."""
from theorems import HB, HL

CDEFS = "Mathlib.Order.CompleteLattice.Defs"
CBASIC = "Mathlib.Order.CompleteLattice.Basic"
HU = "|- U = ( lub ` K )"
HG = "|- G = ( glb ` K )"
Q = "( K e. CLat /\\ S C_ B /\\ X e. B )"
R = f"( {Q} /\\ y e. S )"
US = "( U ` S )"
GS = "( G ` S )"

clatluble = dict(
    label="clatluble", lean="sSup__le__iff", module=CDEFS,
    text="The least upper bound of a subset of a complete lattice is "
    "less than or equal to an element iff every member of the subset "
    "is.  Biconditional version of ~ lubl and dual of ~ clatleglb .",
    dv="B K S U X .<_",
    hyps=[("b", HB), ("l", HL), ("u", HU)],
    concl=f"|- ( {Q} -> ( {US} .<_ X <-> A. y e. S y .<_ X ) )",
    steps=[
        ("1", "lubub", "b l u",
         f"|- ( ( K e. CLat /\\ S C_ B /\\ y e. S ) -> y .<_ {US} )"),
        ("2", "3expa", "1"),
        ("3", "3adantl3", "2", f"|- ( {R} -> y .<_ {US} )"),
        ("4", "simpl1", "", f"|- ( {R} -> K e. CLat )"),
        ("5", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
        ("6", "syl", "4 5"),
        ("7", "ssel", "", "|- ( S C_ B -> ( y e. S -> y e. B ) )"),
        ("8", "3ad2ant2", "7", f"|- ( {Q} -> ( y e. S -> y e. B ) )"),
        ("9", "imp", "8"),
        ("10", "clatlubcl", "b u",
         f"|- ( ( K e. CLat /\\ S C_ B ) -> {US} e. B )"),
        ("11", "3adant3", "10", f"|- ( {Q} -> {US} e. B )"),
        ("12", "adantr", "11", f"|- ( {R} -> {US} e. B )"),
        ("13", "simpl3", "", f"|- ( {R} -> X e. B )"),
        ("14", "lattr", "b l", f"|- ( ( K e. Lat /\\ ( y e. B /\\ {US} e. B "
         f"/\\ X e. B ) ) -> ( ( y .<_ {US} /\\ {US} .<_ X ) -> "
         "y .<_ X ) )"),
        ("15", "syl13anc", "6 9 12 13 14"),
        ("16", "mpand", "3 15"),
        ("17", "ralrimdva", "16"),
        ("18", "lubl", "b l u",
         f"|- ( {Q} -> ( A. y e. S y .<_ X -> {US} .<_ X ) )"),
        ("qed", "impbid", "17 18"),
    ],
)

W = "( K e. CLat /\\ S C_ B /\\ X e. S )"
clatglblelub = dict(
    label="clatglblelub", lean="sInf__le__sSup", module=CBASIC,
    text="The greatest lower bound of a nonempty subset of a complete "
    "lattice is less than or equal to its least upper bound.  The "
    "subset is nonempty because it has the member ` X ` .",
    hyps=[("b", HB), ("l", HL), ("g", HG), ("u", HU)],
    concl=f"|- ( {W} -> {GS} .<_ {US} )",
    steps=[
        ("k", "simp1", "", f"|- ( {W} -> K e. CLat )"),
        ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
        ("kl", "syl", "k cl"),
        ("s", "simp2", "", f"|- ( {W} -> S C_ B )"),
        ("xs", "simp3", "", f"|- ( {W} -> X e. S )"),
        ("xb", "sseldd", "s xs"),
        ("gi", "clatglbcl", "b g",
         f"|- ( ( K e. CLat /\\ S C_ B ) -> {GS} e. B )"),
        ("gc", "syl2anc", "k s gi"),
        ("ui", "clatlubcl", "b u",
         f"|- ( ( K e. CLat /\\ S C_ B ) -> {US} e. B )"),
        ("uc", "syl2anc", "k s ui"),
        ("a", "clatglble", "b l g", f"|- ( {W} -> {GS} .<_ X )"),
        ("c", "lubub", "b l u", f"|- ( {W} -> X .<_ {US} )"),
        ("qed", "lattrd", "b l kl gc xb uc a c"),
    ],
)


def via(label, lean, text, fn, hfn, name, cl, bound, lub):
    """Builds a bound reached through a member of the subset."""
    fs = f"( {fn} ` S )"
    rel = f"Y .<_ {fs}" if lub else f"{fs} .<_ Y"
    steps = [
        ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
        ("kl", "syl", "1 cl"),
        ("yb", "sseldd", "2 4"),
        ("fi", cl, f"b {name}",
         f"|- ( ( K e. CLat /\\ S C_ B ) -> {fs} e. B )"),
        ("fc", "syl2anc", "1 2 fi"),
        ("ai", bound, f"b l {name}",
         f"|- ( ( K e. CLat /\\ S C_ B /\\ Y e. S ) -> {rel} )"),
        ("a", "syl3anc", "1 2 4 ai"),
    ]
    if lub:
        steps.append(("qed", "lattrd", "b l kl 3 yb fc 5 a"))
    else:
        steps.append(("qed", "lattrd", "b l kl fc yb 3 a 5"))
    return dict(
        label=label, lean=lean, module=CDEFS, text=text,
        hyps=[
            ("b", HB), ("l", HL), (name, hfn),
            ("1", "|- ( ph -> K e. CLat )"),
            ("2", "|- ( ph -> S C_ B )"),
            ("3", "|- ( ph -> X e. B )"),
            ("4", "|- ( ph -> Y e. S )"),
            ("5", "|- ( ph -> X .<_ Y )" if lub else "|- ( ph -> Y .<_ X )"),
        ],
        concl=f"|- ( ph -> X .<_ {fs} )" if lub
        else f"|- ( ph -> {fs} .<_ X )",
        steps=steps,
    )


clatlelubd = via(
    "clatlelubd", "le__sSup__of__le",
    "An element less than or equal to a member of a subset of a "
    "complete lattice is less than or equal to the least upper bound "
    "of the subset (deduction form).",
    "U", HU, "u", "clatlubcl", "lubub", True)
clatglbled = via(
    "clatglbled", "sInf__le__of__le",
    "The greatest lower bound of a subset of a complete lattice is "
    "less than or equal to any element that some member of the subset "
    "is less than or equal to (deduction form).",
    "G", HG, "g", "clatglbcl", "clatglble", False)

ALL = [clatluble, clatglblelub, clatlelubd, clatglbled]
