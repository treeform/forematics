"""Successor and minimum facts for ordinals, from Mathlib.Order."""
AUTHOR = "opus"
SUCC = "Mathlib.Order.SuccPred.Basic"
LIN = "Mathlib.Order.Defs.LinearOrder"
PH = "( A e. On /\\ B e. On )"

onsseqsucss = dict(
    label="onsseqsucss", lean="Order.le__iff__eq__or__succ__le", module=SUCC,
    text="An ordinal is less than or equal to another iff it is equal to it "
    "or its successor is less than or equal to it.  Compare ~ onsseleq and "
    "~ ordelsuc .",
    hyps=[],
    concl=f"|- ( {PH} -> ( A C_ B <-> ( A = B \\/ suc A C_ B ) ) )",
    steps=[
        ("a", "onsseleq", "", f"|- ( {PH} -> ( A C_ B <-> "
         "( A e. B \\/ A = B ) ) )"),
        ("b1", "simpl", "", f"|- ( {PH} -> A e. On )"),
        ("b2", "simpr", "", f"|- ( {PH} -> B e. On )"),
        ("b3", "eloni", "", "|- ( B e. On -> Ord B )"),
        ("b4", "syl", "b2 b3"),
        ("b5", "ordelsuc", "", "|- ( ( A e. On /\\ Ord B ) -> "
         "( A e. B <-> suc A C_ B ) )"),
        ("b6", "syl2anc", "b1 b4 b5"),
        ("c", "orbi1d", "b6", f"|- ( {PH} -> ( ( A e. B \\/ A = B ) <-> "
         "( suc A C_ B \\/ A = B ) ) )"),
        ("d", "bitrd", "a c"),
        ("e", "orcom", "", "|- ( ( suc A C_ B \\/ A = B ) <-> "
         "( A = B \\/ suc A C_ B ) )"),
        ("qed", "bitrdi", "d e"),
    ],
)

AB = "( A = B /\\ B C_ suc A )"
SB = "( suc A C_ B /\\ B C_ suc A )"
onsssucbtwn = dict(
    label="onsssucbtwn", lean="Order.le__and__le__succ__iff", module=SUCC,
    text="An ordinal lies between an ordinal and its successor iff it is "
    "one of the two.  Compare ~ onnbtwn and ~ onsseqsucss .",
    hyps=[],
    concl=f"|- ( {PH} -> ( ( A C_ B /\\ B C_ suc A ) <-> "
    "( B = A \\/ B = suc A ) ) )",
    steps=[
        ("s1", "onsseqsucss", "", f"|- ( {PH} -> ( A C_ B <-> "
         "( A = B \\/ suc A C_ B ) ) )"),
        ("s2", "anbi1d", "s1", f"|- ( {PH} -> ( ( A C_ B /\\ B C_ suc A ) "
         "<-> ( ( A = B \\/ suc A C_ B ) /\\ B C_ suc A ) ) )"),
        ("s3", "andir", "", "|- ( ( ( A = B \\/ suc A C_ B ) /\\ "
         f"B C_ suc A ) <-> ( {AB} \\/ {SB} ) )"),
        ("s4a", "eqimss2", "", "|- ( A = B -> B C_ A )"),
        ("s4b", "sssucid", "", "|- A C_ suc A"),
        ("s4c", "sstrdi", "s4a s4b"),
        ("s4", "pm4.71i", "s4c"),
        ("s5", "eqss", "", f"|- ( suc A = B <-> {SB} )"),
        ("s6", "orbi12i", "s4 s5"),
        ("s7a", "eqcom", "", "|- ( A = B <-> B = A )"),
        ("s7b", "eqcom", "", "|- ( suc A = B <-> B = suc A )"),
        ("s7", "orbi12i", "s7a s7b"),
        ("s8", "bitr3i", "s6 s7"),
        ("s9", "bitri", "s3 s8"),
        ("qed", "bitrdi", "s2 s9"),
    ],
)

OO = "( Ord A /\\ Ord B )"
IN = "( A i^i B )"
OR = "( A C_ C \\/ B C_ C )"
ordinss = dict(
    label="ordinss", lean="min__le__iff", module=LIN,
    text="The intersection (minimum) of two ordinals is less than or equal "
    "to a class iff one of them is.  Compare ~ ordssun and ~ ordelinel .",
    hyps=[],
    concl=f"|- ( {OO} -> ( {IN} C_ C <-> {OR} ) )",
    steps=[
        ("c1", "ordtri2or2", "", f"|- ( {OO} -> ( A C_ B \\/ B C_ A ) )"),
        ("d0", "dfss2", "", f"|- ( A C_ B <-> {IN} = A )"),
        ("d1", "biimpi", "d0"),
        ("d2", "sseq1d", "d1", f"|- ( A C_ B -> ( {IN} C_ C <-> "
         "A C_ C ) )"),
        ("d3", "orc", "", f"|- ( A C_ C -> {OR} )"),
        ("d2b", "biimpd", "d2"),
        ("d4", "syl6", "d2b d3"),
        ("e0", "sseqin2", "", f"|- ( B C_ A <-> {IN} = B )"),
        ("e1", "biimpi", "e0"),
        ("e2", "sseq1d", "e1", f"|- ( B C_ A -> ( {IN} C_ C <-> "
         "B C_ C ) )"),
        ("e3", "olc", "", f"|- ( B C_ C -> {OR} )"),
        ("e2b", "biimpd", "e2"),
        ("e4", "syl6", "e2b e3"),
        ("c2", "jaoi", "d4 e4"),
        ("c3", "syl", "c1 c2"),
        ("c4", "inss", "", f"|- ( {OR} -> {IN} C_ C )"),
        ("c5", "a1i", "c4", f"|- ( {OO} -> ( {OR} -> {IN} C_ C ) )"),
        ("qed", "impbid", "c3 c5"),
    ],
)

ALL = [onsseqsucss, onsssucbtwn, ordinss]
