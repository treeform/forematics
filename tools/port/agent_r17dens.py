"""Induction over a dense set, from Mathlib's Topology.Closure."""
AUTHOR = "opus"
CLOS = "Mathlib.Topology.Closure"
HX = ("1", "|- X = U. J")
P = "{ x e. X | ph }"
CL = "( Clsd ` J )"
KS = "( ( cls ` J ) ` S )"
T = f"( ( S C_ X /\\ {KS} = X ) /\\ ( A. x e. S ph /\\ {P} e. {CL} ) )"
densrabind = dict(
    label="densrabind", lean="Dense.induction", module=CLOS,
    text="A property that holds on a dense set and defines a closed set "
    "holds everywhere.  Compare ~ clsss2 .",
    hyps=[HX],
    concl=f"|- ( {T} -> A. x e. X ph )",
    dvlines=["$d x J $.", "$d x S $.", "$d x X $."],
    steps=[
        ("sx", "simpll", "", f"|- ( {T} -> S C_ X )"),
        ("d", "simplr", "", f"|- ( {T} -> {KS} = X )"),
        ("a", "simprl", "", f"|- ( {T} -> A. x e. S ph )"),
        ("c", "simprr", "", f"|- ( {T} -> {P} e. {CL} )"),
        ("s0", "jca", "sx a"),
        ("s1", "ssrab", "", f"|- ( S C_ {P} <-> ( S C_ X /\\ "
         "A. x e. S ph ) )"),
        ("s", "sylibr", "s0 s1"),
        ("k0", "clsss2", "1", f"|- ( ( {P} e. {CL} /\\ S C_ {P} ) -> "
         f"{KS} C_ {P} )"),
        ("k", "syl2anc", "c s k0"),
        ("x0", "eqsstrrd", "d k"),
        ("x1", "ssrab", "", f"|- ( X C_ {P} <-> ( X C_ X /\\ "
         "A. x e. X ph ) )"),
        ("x2", "sylib", "x0 x1"),
        ("qed", "simprd", "x2"),
    ],
)

ALL = [densrabind]
