"""Membership facts for ultrafilters on a set, from Mathlib."""
AUTHOR = "opus"
UDEFS = "Mathlib.Order.Filter.Ultrafilter.Defs"
FX = "F e. ( Fil ` X )"
UX = "F e. ( UFil ` X )"


def fss(a, b):
    """Returns the filss instance moving a member a up to a superset b."""
    return (f"|- ( ( {FX} /\\ ( {a} e. F /\\ {b} C_ X /\\ {a} C_ {b} ) ) "
            f"-> {b} e. F )")


ufilb2 = dict(
    label="ufilb2", lean="compl__notMem__iff", module=UDEFS,
    text="A subset belongs to an ultrafilter if and only if its complement "
    "does not.  Compare ~ ufilb .",
    hyps=[],
    concl=f"|- ( ( {UX} /\\ S C_ X ) -> ( -. ( X \\ S ) e. F <-> S e. F ) )",
    steps=[
        ("b", "ufilb", "", f"|- ( ( {UX} /\\ S C_ X ) -> "
         "( -. S e. F <-> ( X \\ S ) e. F ) )"),
        ("qed", "con1bid", "b"),
    ],
)

H = f"( {UX} /\\ A C_ X /\\ B C_ X )"
P = f"( {H} /\\ ( A \\ B ) e. F )"
Q = f"( {H} /\\ ( A e. F /\\ -. B e. F ) )"
ufildif = dict(
    label="ufildif", lean="sdiff__mem__iff", module=UDEFS,
    text="The difference of two subsets belongs to an ultrafilter if and "
    "only if the first set belongs to it and the second does not.",
    hyps=[],
    concl=f"|- ( {H} -> ( ( A \\ B ) e. F <-> "
    "( A e. F /\\ -. B e. F ) ) )",
    steps=[
        # Forward direction.
        ("pu", "simpl1", "", f"|- ( {P} -> {UX} )"),
        ("uf", "ufilfil", "", f"|- ( {UX} -> {FX} )"),
        ("pf", "syl", "pu uf"),
        ("pd", "simpr", "", f"|- ( {P} -> ( A \\ B ) e. F )"),
        ("pa", "simpl2", "", f"|- ( {P} -> A C_ X )"),
        ("pb", "simpl3", "", f"|- ( {P} -> B C_ X )"),
        ("d1", "difss", "", "|- ( A \\ B ) C_ A"),
        ("d1a", "a1i", "d1", f"|- ( {P} -> ( A \\ B ) C_ A )"),
        ("fs1", "filss", "", fss("( A \\ B )", "A")),
        ("ea", "syl13anc", "pf pd pa d1a fs1"),
        ("d2", "difss", "", "|- ( X \\ B ) C_ X"),
        ("d2a", "a1i", "d2", f"|- ( {P} -> ( X \\ B ) C_ X )"),
        ("d3", "ssdif", "", "|- ( A C_ X -> ( A \\ B ) C_ ( X \\ B ) )"),
        ("d3a", "syl", "pa d3"),
        ("fs2", "filss", "", fss("( A \\ B )", "( X \\ B )")),
        ("ec", "syl13anc", "pf pd d2a d3a fs2"),
        ("ub", "ufilb", "", f"|- ( ( {UX} /\\ B C_ X ) -> "
         "( -. B e. F <-> ( X \\ B ) e. F ) )"),
        ("pub", "syl2anc", "pu pb ub"),
        ("eb", "mpbird", "ec pub"),
        ("fw", "jca", "ea eb"),
        # Backward direction.
        ("qu", "simpl1", "", f"|- ( {Q} -> {UX} )"),
        ("qf", "syl", "qu uf"),
        ("qa", "simprl", "", f"|- ( {Q} -> A e. F )"),
        ("qn", "simprr", "", f"|- ( {Q} -> -. B e. F )"),
        ("qb", "simpl3", "", f"|- ( {Q} -> B C_ X )"),
        ("qax", "simpl2", "", f"|- ( {Q} -> A C_ X )"),
        ("qub", "syl2anc", "qu qb ub"),
        ("qc", "mpbid", "qn qub"),
        ("fin", "filin", "", f"|- ( ( {FX} /\\ A e. F /\\ ( X \\ B ) e. F )"
         " -> ( A i^i ( X \\ B ) ) e. F )"),
        ("qi", "syl3anc", "qf qa qc fin"),
        ("d4", "difss", "", "|- ( A \\ B ) C_ A"),
        ("qdx", "sstrid", "d4 qax"),
        ("e1", "indif2", "",
         "|- ( A i^i ( X \\ B ) ) = ( ( A i^i X ) \\ B )"),
        ("e2", "inss1", "", "|- ( A i^i X ) C_ A"),
        ("e3a", "ssdif", "",
         "|- ( ( A i^i X ) C_ A -> ( ( A i^i X ) \\ B ) C_ ( A \\ B ) )"),
        ("e3", "ax-mp", "e2 e3a"),
        ("e4", "eqsstri", "e1 e3"),
        ("e4a", "a1i", "e4",
         f"|- ( {Q} -> ( A i^i ( X \\ B ) ) C_ ( A \\ B ) )"),
        ("fs3", "filss", "", fss("( A i^i ( X \\ B ) )", "( A \\ B )")),
        ("bw", "syl13anc", "qf qi qdx e4a fs3"),
        ("qed", "impbida", "fw bw"),
    ],
)

H2 = f"( {UX} /\\ G e. ( UFil ` X ) )"
ufilsseq = dict(
    label="ufilsseq", lean="coe__le__coe", module=UDEFS,
    text="One ultrafilter is included in another if and only if they are "
    "equal.  Compare ~ ufilmax .",
    hyps=[],
    concl=f"|- ( {H2} -> ( F C_ G <-> F = G ) )",
    steps=[
        ("u", "simpll", "", f"|- ( ( {H2} /\\ F C_ G ) -> {UX} )"),
        ("g", "simplr", "", f"|- ( ( {H2} /\\ F C_ G ) -> "
         "G e. ( UFil ` X ) )"),
        ("gu", "ufilfil", "", "|- ( G e. ( UFil ` X ) -> G e. ( Fil ` X ) )"),
        ("gf", "syl", "g gu", f"|- ( ( {H2} /\\ F C_ G ) -> "
         "G e. ( Fil ` X ) )"),
        ("s", "simpr", "", f"|- ( ( {H2} /\\ F C_ G ) -> F C_ G )"),
        ("m", "ufilmax", "", f"|- ( ( {UX} /\\ G e. ( Fil ` X ) /\\ "
         "F C_ G ) -> F = G )"),
        ("fw", "syl3anc", "u gf s m"),
        ("e", "eqimss", "", "|- ( F = G -> F C_ G )"),
        ("bw", "adantl", "e", f"|- ( ( {H2} /\\ F = G ) -> F C_ G )"),
        ("qed", "impbida", "fw bw"),
    ],
)

ALL = [ufilb2, ufildif, ufilsseq]
