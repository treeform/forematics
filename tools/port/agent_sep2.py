"""Finite sets in Hausdorff spaces have disjoint open neighborhoods, from
Mathlib.Topology.Separation.Hausdorff."""
AUTHOR = "opus"
HAUS = "Mathlib.Topology.Separation.Hausdorff"
HX = ("1", "|- X = U. J")
DV = ["$d x y J $.", "$d x y S $.", "$d x y T $.", "$d x y X $.",
      "$d x y A $.", "$d x y $."]

FS = "( S C_ X /\\ S e. Fin )"
FT = "( T C_ X /\\ T e. Fin )"
CS = "( S C_ X /\\ ( J |`t S ) e. Comp )"
CT = "( T C_ X /\\ ( J |`t T ) e. Comp )"
DJ = "( S i^i T ) = (/)"
H = f"( ( J e. Haus /\\ {FS} /\\ {FT} ) /\\ {DJ} )"
G = "E. x e. J E. y e. J ( S C_ x /\\ T C_ y /\\ ( x i^i y ) = (/) )"
hausfisep = dict(
    label="hausfisep", lean="SeparatedNhds.of__finite", module=HAUS,
    text="In a Hausdorff space, two disjoint finite sets have disjoint open "
    "neighborhoods.  Compare ~ hauscmpsep and ~ hausnei .",
    hyps=[HX], dvlines=DV,
    concl=f"|- ( {H} -> {G} )",
    steps=[
        ("h", "simpl1", "", f"|- ( {H} -> J e. Haus )"),
        ("t0", "haustop", "", "|- ( J e. Haus -> J e. Top )"),
        ("t", "syl", "h t0"),
        ("s", "simpl2", "", f"|- ( {H} -> {FS} )"),
        ("ss", "simpld", "s"),
        ("sf", "simprd", "s"),
        ("sc0", "cmprestfi", "",
         "|- ( ( J e. Top /\\ S e. Fin ) -> ( J |`t S ) e. Comp )"),
        ("sc", "syl2anc", "t sf sc0"),
        ("sj", "jca", "ss sc", f"|- ( {H} -> {CS} )"),
        ("u", "simpl3", "", f"|- ( {H} -> {FT} )"),
        ("us", "simpld", "u"),
        ("uf", "simprd", "u"),
        ("uc0", "cmprestfi", "",
         "|- ( ( J e. Top /\\ T e. Fin ) -> ( J |`t T ) e. Comp )"),
        ("uc", "syl2anc", "t uf uc0"),
        ("uj", "jca", "us uc", f"|- ( {H} -> {CT} )"),
        ("a", "3jca", "h sj uj", f"|- ( {H} -> ( J e. Haus /\\ {CS} /\\ "
         f"{CT} ) )"),
        ("d", "simpr", "", f"|- ( {H} -> {DJ} )"),
        ("b", "jca", "a d"),
        ("c", "hauscmpsep", "1",
         f"|- ( ( ( J e. Haus /\\ {CS} /\\ {CT} ) /\\ {DJ} ) -> {G} )"),
        ("qed", "syl", "b c"),
    ],
)

H2 = f"( J e. Haus /\\ {FS} /\\ A e. ( X \\ S ) )"
G2 = "E. x e. J E. y e. J ( S C_ x /\\ A e. y /\\ ( x i^i y ) = (/) )"
hausfisepsn = dict(
    label="hausfisepsn", lean="SeparatedNhds.of__singleton__finset",
    module=HAUS,
    text="In a Hausdorff space, a finite set and a point outside it have "
    "disjoint open neighborhoods.  Mathlib names the point first.  Compare "
    "~ hauscmpsepsn .",
    hyps=[HX], dvlines=DV,
    concl=f"|- ( {H2} -> {G2} )",
    steps=[
        ("h", "simp1", "", f"|- ( {H2} -> J e. Haus )"),
        ("t0", "haustop", "", "|- ( J e. Haus -> J e. Top )"),
        ("t", "syl", "h t0"),
        ("s", "simp2", "", f"|- ( {H2} -> {FS} )"),
        ("ss", "simpld", "s"),
        ("sf", "simprd", "s"),
        ("sc0", "cmprestfi", "",
         "|- ( ( J e. Top /\\ S e. Fin ) -> ( J |`t S ) e. Comp )"),
        ("sc", "syl2anc", "t sf sc0"),
        ("sj", "jca", "ss sc", f"|- ( {H2} -> {CS} )"),
        ("p", "simp3", "", f"|- ( {H2} -> A e. ( X \\ S ) )"),
        ("c", "hauscmpsepsn", "1",
         f"|- ( ( J e. Haus /\\ {CS} /\\ A e. ( X \\ S ) ) -> {G2} )"),
        ("qed", "syl3anc", "h sj p c"),
    ],
)

ALL = [hausfisep, hausfisepsn]
