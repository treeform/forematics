"""Membership facts for filters on a set, from Mathlib."""
AUTHOR = "opus"
DEFS = "Mathlib.Order.Filter.Defs"
BASIC = "Mathlib.Order.Filter.Basic"
FX = "F e. ( Fil ` X )"


def fss(a, b):
    """Returns the filss instance moving a member a up to a superset b."""
    return (f"|- ( ( {FX} /\\ ( {a} e. F /\\ {b} C_ X /\\ {a} C_ {b} ) ) "
            f"-> {b} e. F )")


H1 = f"( {FX} /\\ A C_ X /\\ B C_ X )"
P1 = f"( {H1} /\\ ( A i^i B ) e. F )"
Q1 = f"( {H1} /\\ ( A e. F /\\ B e. F ) )"
filinb = dict(
    label="filinb", lean="inter__mem__iff", module=BASIC,
    text="The intersection of two subsets of the base set belongs to a filter "
    "if and only if both sets do.  Compare ~ filin .",
    hyps=[],
    concl=f"|- ( {H1} -> ( ( A i^i B ) e. F <-> ( A e. F /\\ B e. F ) ) )",
    steps=[
        ("f1", "simpl1", "", f"|- ( {P1} -> {FX} )"),
        ("ab", "simpr", "", f"|- ( {P1} -> ( A i^i B ) e. F )"),
        ("ax", "simpl2", "", f"|- ( {P1} -> A C_ X )"),
        ("bx", "simpl3", "", f"|- ( {P1} -> B C_ X )"),
        ("s1", "inss1", "", "|- ( A i^i B ) C_ A"),
        ("s1a", "a1i", "s1", f"|- ( {P1} -> ( A i^i B ) C_ A )"),
        ("s2", "inss2", "", "|- ( A i^i B ) C_ B"),
        ("s2a", "a1i", "s2", f"|- ( {P1} -> ( A i^i B ) C_ B )"),
        ("fs1", "filss", "", fss("( A i^i B )", "A")),
        ("ea", "syl13anc", "f1 ab ax s1a fs1"),
        ("fs2", "filss", "", fss("( A i^i B )", "B")),
        ("eb", "syl13anc", "f1 ab bx s2a fs2"),
        ("fw", "jca", "ea eb"),
        ("fin", "filin", "", f"|- ( ( {FX} /\\ A e. F /\\ B e. F ) -> "
         "( A i^i B ) e. F )"),
        ("fin2", "3expb", "fin"),
        ("bw", "3ad2antl1", "fin2", f"|- ( {Q1} -> ( A i^i B ) e. F )"),
        ("qed", "impbida", "fw bw"),
    ],
)

H2 = f"( {FX} /\\ A e. F /\\ ( X \\ B ) e. F )"
fildif = dict(
    label="fildif", lean="sdiff__mem", module=BASIC,
    text="If a set and the complement of another set belong to a filter, "
    "then so does their difference.",
    hyps=[],
    concl=f"|- ( {H2} -> ( A \\ B ) e. F )",
    steps=[
        ("f1", "simp1", "", f"|- ( {H2} -> {FX} )"),
        ("fi", "filin", "", f"|- ( {H2} -> ( A i^i ( X \\ B ) ) e. F )"),
        ("fl", "filelss", "", f"|- ( ( {FX} /\\ A e. F ) -> A C_ X )"),
        ("ax", "3adant3", "fl", f"|- ( {H2} -> A C_ X )"),
        ("d1", "difss", "", "|- ( A \\ B ) C_ A"),
        ("dx", "sstrid", "d1 ax"),
        ("e1", "indif2", "",
         "|- ( A i^i ( X \\ B ) ) = ( ( A i^i X ) \\ B )"),
        ("e2", "inss1", "", "|- ( A i^i X ) C_ A"),
        ("e3a", "ssdif", "",
         "|- ( ( A i^i X ) C_ A -> ( ( A i^i X ) \\ B ) C_ ( A \\ B ) )"),
        ("e3", "ax-mp", "e2 e3a"),
        ("e4", "eqsstri", "e1 e3"),
        ("e4a", "a1i", "e4",
         f"|- ( {H2} -> ( A i^i ( X \\ B ) ) C_ ( A \\ B ) )"),
        ("fs", "filss", "", fss("( A i^i ( X \\ B ) )", "( A \\ B )")),
        ("qed", "syl13anc", "f1 fi dx e4a fs"),
    ],
)

C3 = "( ( X \\ A ) u. B )"
H3 = f"( {FX} /\\ ( B C_ X /\\ A e. F /\\ {C3} e. F ) )"
filmp = dict(
    label="filmp", lean="mp__mem", module=DEFS,
    text="Modus ponens for filters: if ` A ` belongs to a filter, and so "
    "does the set of points where membership in ` A ` implies membership in "
    "` B ` , then ` B ` belongs to the filter.",
    hyps=[],
    concl=f"|- ( {H3} -> B e. F )",
    steps=[
        ("f1", "simpl", "", f"|- ( {H3} -> {FX} )"),
        ("bx", "simpr1", "", f"|- ( {H3} -> B C_ X )"),
        ("af", "simpr2", "", f"|- ( {H3} -> A e. F )"),
        ("cf", "simpr3", "", f"|- ( {H3} -> {C3} e. F )"),
        ("fin", "filin", "", f"|- ( ( {FX} /\\ A e. F /\\ {C3} e. F ) -> "
         f"( A i^i {C3} ) e. F )"),
        ("ie", "syl3anc", "f1 af cf fin"),
        ("e1", "indi", "", f"|- ( A i^i {C3} ) = "
         "( ( A i^i ( X \\ A ) ) u. ( A i^i B ) )"),
        ("e2", "disjdif", "", "|- ( A i^i ( X \\ A ) ) = (/)"),
        ("e3", "uneq1i", "e2", "|- ( ( A i^i ( X \\ A ) ) u. ( A i^i B ) ) "
         "= ( (/) u. ( A i^i B ) )"),
        ("e4", "0un", "", "|- ( (/) u. ( A i^i B ) ) = ( A i^i B )"),
        ("e5", "eqtri", "e1 e3"),
        ("e6", "eqtri", "e5 e4"),
        ("e7", "inss2", "", "|- ( A i^i B ) C_ B"),
        ("e8", "eqsstri", "e6 e7"),
        ("e8a", "a1i", "e8", f"|- ( {H3} -> ( A i^i {C3} ) C_ B )"),
        ("fs", "filss", "", fss(f"( A i^i {C3} )", "B")),
        ("qed", "syl13anc", "f1 ie bx e8a fs"),
    ],
)

GX = "G e. ( Fil ` X )"
H4 = f"( ( {FX} /\\ {GX} ) /\\ ( A e. F /\\ B e. G ) )"
filunin = dict(
    label="filunin", lean="union__mem__sup", module=BASIC,
    text="The union of a member of one filter and a member of another "
    "belongs to the intersection of the filters, which is their supremum "
    "in Mathlib's order.  Compare ~ infil .",
    hyps=[],
    concl=f"|- ( {H4} -> ( A u. B ) e. ( F i^i G ) )",
    steps=[
        ("f", "simpll", "", f"|- ( {H4} -> {FX} )"),
        ("g", "simplr", "", f"|- ( {H4} -> {GX} )"),
        ("a", "simprl", "", f"|- ( {H4} -> A e. F )"),
        ("b", "simprr", "", f"|- ( {H4} -> B e. G )"),
        ("fl1", "filelss", "", f"|- ( ( {FX} /\\ A e. F ) -> A C_ X )"),
        ("ax", "syl2anc", "f a fl1"),
        ("fl2", "filelss", "", f"|- ( ( {GX} /\\ B e. G ) -> B C_ X )"),
        ("bx", "syl2anc", "g b fl2"),
        ("ux", "unssd", "ax bx"),
        ("s1", "ssun1", "", "|- A C_ ( A u. B )"),
        ("s1a", "a1i", "s1", f"|- ( {H4} -> A C_ ( A u. B ) )"),
        ("s2", "ssun2", "", "|- B C_ ( A u. B )"),
        ("s2a", "a1i", "s2", f"|- ( {H4} -> B C_ ( A u. B ) )"),
        ("fs1", "filss", "", fss("A", "( A u. B )")),
        ("e1", "syl13anc", "f a ux s1a fs1"),
        ("fs2", "filss", "", f"|- ( ( {GX} /\\ ( B e. G /\\ ( A u. B ) "
         "C_ X /\\ B C_ ( A u. B ) ) ) -> ( A u. B ) e. G )"),
        ("e2", "syl13anc", "g b ux s2a fs2"),
        ("qed", "elind", "e1 e2"),
    ],
)

ALL = [filinb, fildif, filmp, filunin]
