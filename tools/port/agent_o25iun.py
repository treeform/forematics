"""Monotonicity of bounded indexed unions and intersections (Mathlib
Set.biUnion_mono and Set.biInter_mono), round 25.

Both the index set and the indexed classes vary, combining ~ iunss1 with
~ ss2iun and ~ iinss1 with ~ ss2iin ."""
AUTHOR = "opus"
BND = "Mathlib.Data.Set.Lattice.Bounded"


def mono(label, lean, text, sub, op, ref1, ref2, big, small):
    """Index set inclusion ` sub ` plus pointwise inclusion over ` B ` ."""
    h = f"( {sub} /\\ A. x e. B C C_ D )"
    return dict(
        label=label, lean=lean, module=BND, text=text, hyps=[],
        concl=f"|- ( {h} -> {op} x e. {big} C C_ {op} x e. {small} D )",
        dvlines=["$d x A $.", "$d x B $."],
        steps=[
            ("s", "simpl", "", f"|- ( {h} -> {sub} )"),
            ("u0", ref1, "",
             f"|- ( {sub} -> {op} x e. {big} C C_ {op} x e. {small} C )"),
            ("u", "syl", "s u0"),
            ("t", "simpr", "", f"|- ( {h} -> A. x e. B C C_ D )"),
            ("v0", ref2, "",
             f"|- ( A. x e. B C C_ D -> {op} x e. B C C_ {op} x e. B D )"),
            ("v", "syl", "t v0"),
            ("qed", "sstrd", "u v"),
        ],
    )


iunss12 = mono(
    "iunss12", "Set.biUnion__mono",
    "Indexed union is monotone in the index set and in the indexed class.  "
    "Compare ~ iunss1 and ~ ss2iun .",
    "A C_ B", "U_", "iunss1", "ss2iun", "A", "B",
)

iinss12 = mono(
    "iinss12", "Set.biInter__mono",
    "Indexed intersection is antitone in the index set and monotone in the "
    "indexed class.  Compare ~ iinss1 and ~ ss2iin .",
    "B C_ A", "|^|_", "iinss1", "ss2iin", "A", "B",
)

ALL = [iunss12, iinss12]
