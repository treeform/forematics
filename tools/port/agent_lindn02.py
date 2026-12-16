"""Zero is not in the image of a linearly independent family."""
AUTHOR = "opus"
LDEFS = "Mathlib.LinearAlgebra.LinearIndependent.Defs"
NZ = "( W e. LMod /\\ L e. NzRing )"
G = "( F |` S )"
PF = f"( {NZ} /\\ {G} LIndF W )"
PX = f"( {PF} /\\ x e. dom {G} )"
BW = "( Base ` W )"

lindfima0 = dict(
    label="lindfima0", lean="LinearIndepOn.zero__notMem__image",
    module=LDEFS,
    text="If the restriction of a family to a set is linearly independent "
    "in a module over a nonzero ring, zero is not in the image of the set.  "
    "Compare ~ lindfn0 .",
    hyps=[("z", "|- .0. = ( 0g ` W )"), ("l", "|- L = ( Scalar ` W )")],
    concl=f"|- ( {PF} -> -. .0. e. ( F \" S ) )",
    dvlines=[f"$d x {v} $." for v in ("F", "L", "S", "W", ".0.")],
    steps=[
        ("nz", "simpl", "", f"|- ( {PF} -> {NZ} )"),
        ("w", "simpll", "", f"|- ( {PF} -> W e. LMod )"),
        ("li", "simpr", "", f"|- ( {PF} -> {G} LIndF W )"),
        ("eb", "eqid", "", f"|- {BW} = {BW}"),
        ("ff", "lindff", "eb",
         f"|- ( ( {G} LIndF W /\\ W e. LMod ) -> "
         f"{G} : dom {G} --> {BW} )"),
        ("ff2", "syl2anc", "li w ff"),
        ("fn", "ffn", "",
         f"|- ( {G} : dom {G} --> {BW} -> {G} Fn dom {G} )"),
        ("fn2", "syl", "ff2 fn"),
        ("nzx", "adantr", "nz", f"|- ( {PX} -> {NZ} )"),
        ("lix", "adantr", "li", f"|- ( {PX} -> {G} LIndF W )"),
        ("xd", "simpr", "", f"|- ( {PX} -> x e. dom {G} )"),
        ("n0", "lindfn0", "z l",
         f"|- ( ( {NZ} /\\ {G} LIndF W /\\ x e. dom {G} ) -> "
         f"( {G} ` x ) =/= .0. )"),
        ("n1", "syl3anc", "nzx lix xd n0"),
        ("nq", "neneqd", "n1"),
        ("nr", "nrexdv", "nq",
         f"|- ( {PF} -> -. E. x e. dom {G} ( {G} ` x ) = .0. )"),
        ("fr", "fvelrnb", "",
         f"|- ( {G} Fn dom {G} -> ( .0. e. ran {G} <-> "
         f"E. x e. dom {G} ( {G} ` x ) = .0. ) )"),
        ("fr2", "syl", "fn2 fr"),
        ("n2", "mtbird", "nr fr2"),
        ("im", "df-ima", "", f"|- ( F \" S ) = ran {G}"),
        ("el", "eleq2i", "im",
         f"|- ( .0. e. ( F \" S ) <-> .0. e. ran {G} )"),
        ("qed", "sylnibr", "n2 el"),
    ],
)

ALL = [lindfima0]
