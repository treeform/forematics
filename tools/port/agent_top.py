"""Basic facts about interior and closure in a topology, from Mathlib."""
AUTHOR = "opus"
CLOS = "Mathlib.Topology.Closure"
TBAS = "Mathlib.Topology.Basic"
HX = ("1", "|- X = U. J")
H2 = "( J e. Top /\\ S C_ X )"
H3 = "( J e. Top /\\ A C_ X /\\ B C_ X )"


def i(x):
    """Returns the interior of a set."""
    return f"( ( int ` J ) ` {x} )"


def k(x):
    """Returns the closure of a set."""
    return f"( ( cls ` J ) ` {x} )"


def thm(label, lean, text, ant, concl, steps, module=CLOS, dv=None):
    """Packs one closed form theorem with the hypothesis X = U. J."""
    d = dict(
        label=label, lean=lean, module=module, text=text, hyps=[HX],
        concl=f"|- ( {ant} -> {concl} )", steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


def ntrssst(name, ph, s, t, fs, ft, fj="j"):
    """Returns steps for ( ph -> int t C_ int s ) from ntrss."""
    return [
        (name + "i", "ntrss", "1", f"|- ( ( J e. Top /\\ {s} C_ X /\\ "
         f"{t} C_ {s} ) -> {i(t)} C_ {i(s)} )"),
        (name, "syl3anc", f"{fj} {fs} {ft} {name}i"),
    ]


def clsssst(name, s, t, fs, ft, fj="j"):
    """Returns steps for ( ph -> cls t C_ cls s ) from clsss."""
    return [
        (name + "i", "clsss", "1", f"|- ( ( J e. Top /\\ {s} C_ X /\\ "
         f"{t} C_ {s} ) -> {k(t)} C_ {k(s)} )"),
        (name, "syl3anc", f"{fj} {fs} {ft} {name}i"),
    ]


def two(name, ref, s, concl, fj="j", fs="sx"):
    """Returns steps applying a lemma with antecedent ( J e. Top /\\ s C_ X )."""
    return [
        (name + "i", ref, "1",
         f"|- ( ( J e. Top /\\ {s} C_ X ) -> {concl} )"),
        (name, "syl2anc", f"{fj} {fs} {name}i"),
    ]


J3 = [
    ("j", "simp1", "", f"|- ( {H3} -> J e. Top )"),
    ("ax", "simp2", "", f"|- ( {H3} -> A C_ X )"),
    ("bx", "simp3", "", f"|- ( {H3} -> B C_ X )"),
]

ntrun = thm(
    "ntrun", "subset__interior__union",
    "The union of two interiors is included in the interior of the union.  "
    "Compare ~ ntrin .",
    H3, f"( {i('A')} u. {i('B')} ) C_ {i('( A u. B )')}",
    J3 + [
        ("ux", "unssd", "ax bx"),
        ("s1", "ssun1", "", "|- A C_ ( A u. B )"),
        ("s1a", "a1i", "s1", f"|- ( {H3} -> A C_ ( A u. B ) )"),
        ("s2", "ssun2", "", "|- B C_ ( A u. B )"),
        ("s2a", "a1i", "s2", f"|- ( {H3} -> B C_ ( A u. B ) )"),
    ] + ntrssst("n1", H3, "( A u. B )", "A", "ux", "s1a")
    + ntrssst("n2", H3, "( A u. B )", "B", "ux", "s2a")
    + [("qed", "unssd", "n1 n2")],
)

clsin = thm(
    "clsin", "closure__inter__subset__inter__closure",
    "The closure of an intersection is included in the intersection of the "
    "closures.  Compare ~ ntrin .",
    H3, f"{k('( A i^i B )')} C_ ( {k('A')} i^i {k('B')} )",
    J3 + [
        ("s1", "inss1", "", "|- ( A i^i B ) C_ A"),
        ("s1a", "a1i", "s1", f"|- ( {H3} -> ( A i^i B ) C_ A )"),
        ("s2", "inss2", "", "|- ( A i^i B ) C_ B"),
        ("s2a", "a1i", "s2", f"|- ( {H3} -> ( A i^i B ) C_ B )"),
    ] + clsssst("c1", "A", "( A i^i B )", "ax", "s1a")
    + clsssst("c2", "B", "( A i^i B )", "bx", "s2a")
    + [("qed", "ssind", "c1 c2")],
)

ntrsscls = thm(
    "ntrsscls", "interior__subset__closure",
    "The interior of a set is included in its closure.",
    H2, f"{i('S')} C_ {k('S')}",
    [
        ("a", "ntrss2", "1", f"|- ( {H2} -> {i('S')} C_ S )"),
        ("b", "sscls", "1", f"|- ( {H2} -> S C_ {k('S')} )"),
        ("qed", "sstrd", "a b"),
    ],
)

opnssntr = thm(
    "opnssntr", "subset__interior__iff__isOpen",
    "A subset is open iff it is included in its interior.  Compare "
    "~ isopn3 .",
    H2, f"( S e. J <-> S C_ {i('S')} )",
    [
        ("a", "ntrss2", "1", f"|- ( {H2} -> {i('S')} C_ S )"),
        ("b", "biantrurd", "a", f"|- ( {H2} -> ( S C_ {i('S')} <-> "
         f"( {i('S')} C_ S /\\ S C_ {i('S')} ) ) )"),
        ("c", "eqss", "", f"|- ( {i('S')} = S <-> ( {i('S')} C_ S /\\ "
         f"S C_ {i('S')} ) )"),
        ("d", "bitr4di", "b c"),
        ("e", "isopn3", "1", f"|- ( {H2} -> ( S e. J <-> {i('S')} = S ) )"),
        ("qed", "bitr4d", "e d"),
    ],
)

P5 = "( J e. Top /\\ S C_ X /\\ O e. J )"
opnssntrb = thm(
    "opnssntrb", "IsOpen.subset__interior__iff",
    "An open set is included in the interior of a set iff it is included "
    "in the set.  Compare ~ ssntr .",
    P5, f"( O C_ {i('S')} <-> O C_ S )",
    [
        ("j", "simp1", "", f"|- ( {P5} -> J e. Top )"),
        ("sx", "simp2", "", f"|- ( {P5} -> S C_ X )"),
        ("o", "simp3", "", f"|- ( {P5} -> O e. J )"),
        ("a1", "simpr", "", f"|- ( ( {P5} /\\ O C_ {i('S')} ) -> "
         f"O C_ {i('S')} )"),
        ("a2i", "ntrss2", "1", f"|- ( {H2} -> {i('S')} C_ S )"),
        ("a2", "syl2anc", "j sx a2i"),
        ("a3", "adantr", "a2", f"|- ( ( {P5} /\\ O C_ {i('S')} ) -> "
         f"{i('S')} C_ S )"),
        ("a4", "sstrd", "a1 a3"),
        ("a", "ex", "a4"),
        ("b1", "simpl1", "", f"|- ( ( {P5} /\\ O C_ S ) -> J e. Top )"),
        ("b2", "simpl2", "", f"|- ( ( {P5} /\\ O C_ S ) -> S C_ X )"),
        ("b3", "simpl3", "", f"|- ( ( {P5} /\\ O C_ S ) -> O e. J )"),
        ("b4", "simpr", "", f"|- ( ( {P5} /\\ O C_ S ) -> O C_ S )"),
        ("b5", "ssntr", "1", f"|- ( ( {H2} /\\ ( O e. J /\\ O C_ S ) ) "
         f"-> O C_ {i('S')} )"),
        ("b6", "syl22anc", "b1 b2 b3 b4 b5"),
        ("b", "ex", "b6"),
        ("qed", "impbid", "a b"),
    ],
)

C6 = "( C e. ( Clsd ` J ) /\\ S C_ X )"
clsss2b = thm(
    "clsss2b", "IsClosed.closure__subset__iff",
    "The closure of a set is included in a closed set iff the set is.  "
    "Compare ~ clsss2 .",
    C6, f"( {k('S')} C_ C <-> S C_ C )",
    [
        ("c", "simpl", "", f"|- ( {C6} -> C e. ( Clsd ` J ) )"),
        ("j0", "cldrcl", "", "|- ( C e. ( Clsd ` J ) -> J e. Top )"),
        ("j", "syl", "c j0"),
        ("sx", "simpr", "", f"|- ( {C6} -> S C_ X )"),
        ("s1i", "sscls", "1", f"|- ( {H2} -> S C_ {k('S')} )"),
        ("s1", "syl2anc", "j sx s1i"),
        ("a1", "adantr", "s1", f"|- ( ( {C6} /\\ {k('S')} C_ C ) -> "
         f"S C_ {k('S')} )"),
        ("a2", "simpr", "", f"|- ( ( {C6} /\\ {k('S')} C_ C ) -> "
         f"{k('S')} C_ C )"),
        ("a3", "sstrd", "a1 a2"),
        ("a", "ex", "a3"),
        ("b1", "simpll", "", f"|- ( ( {C6} /\\ S C_ C ) -> "
         f"C e. ( Clsd ` J ) )"),
        ("b2", "simpr", "", f"|- ( ( {C6} /\\ S C_ C ) -> S C_ C )"),
        ("b3", "clsss2", "1", f"|- ( ( C e. ( Clsd ` J ) /\\ S C_ C ) -> "
         f"{k('S')} C_ C )"),
        ("b4", "syl2anc", "b1 b2 b3"),
        ("b", "ex", "b4"),
        ("qed", "impbid", "a b"),
    ],
)

DVO = ["$d o J $.", "$d o S $.", "$d o T $.", "$d o X $."]
EX7 = "E. o e. J ( T C_ o /\\ o C_ S )"
ntrssex = thm(
    "ntrssex", "subset__interior__iff",
    "A set is included in the interior of another iff it is included in an "
    "open set which is included in the other.  Compare ~ neissex .",
    H2, f"( T C_ {i('S')} <-> {EX7} )",
    [
        ("a1", "ntropn", "1", f"|- ( {H2} -> {i('S')} e. J )"),
        ("a2", "adantr", "a1", f"|- ( ( {H2} /\\ T C_ {i('S')} ) -> "
         f"{i('S')} e. J )"),
        ("a3", "simpr", "", f"|- ( ( {H2} /\\ T C_ {i('S')} ) -> "
         f"T C_ {i('S')} )"),
        ("a4", "ntrss2", "1", f"|- ( {H2} -> {i('S')} C_ S )"),
        ("a5", "adantr", "a4", f"|- ( ( {H2} /\\ T C_ {i('S')} ) -> "
         f"{i('S')} C_ S )"),
        ("a6", "jca", "a3 a5"),
        ("e1", "sseq2", "", f"|- ( o = {i('S')} -> ( T C_ o <-> "
         f"T C_ {i('S')} ) )"),
        ("e2", "sseq1", "", f"|- ( o = {i('S')} -> ( o C_ S <-> "
         f"{i('S')} C_ S ) )"),
        ("e3", "anbi12d", "e1 e2"),
        ("a7", "rspcev", "e3", f"|- ( ( {i('S')} e. J /\\ ( T C_ {i('S')} "
         f"/\\ {i('S')} C_ S ) ) -> {EX7} )"),
        ("a8", "syl2anc", "a2 a6 a7"),
        ("a", "ex", "a8"),
        ("b1", "simpll", "", f"|- ( ( ( {H2} /\\ o e. J ) /\\ "
         f"( T C_ o /\\ o C_ S ) ) -> {H2} )"),
        ("b2", "simplr", "", f"|- ( ( ( {H2} /\\ o e. J ) /\\ "
         f"( T C_ o /\\ o C_ S ) ) -> o e. J )"),
        ("b3", "simprr", "", f"|- ( ( ( {H2} /\\ o e. J ) /\\ "
         f"( T C_ o /\\ o C_ S ) ) -> o C_ S )"),
        ("b4", "ssntr", "1", f"|- ( ( {H2} /\\ ( o e. J /\\ o C_ S ) ) "
         f"-> o C_ {i('S')} )"),
        ("b5", "syl12anc", "b1 b2 b3 b4"),
        ("b6", "simprl", "", f"|- ( ( ( {H2} /\\ o e. J ) /\\ "
         f"( T C_ o /\\ o C_ S ) ) -> T C_ o )"),
        ("b7", "sstrd", "b6 b5"),
        ("b8", "ex", "b7"),
        ("b", "rexlimdva", "b8"),
        ("qed", "impbid", "a b"),
    ],
    dv=DVO,
)

DVP = ["$d o J $.", "$d o P $.", "$d o S $.", "$d o X $."]
EX8 = "E. o e. J ( o C_ S /\\ P e. o )"
ntrel = thm(
    "ntrel", "mem__interior",
    "Membership in an interior: a point is in the interior of a set iff it "
    "is in an open set included in the set.",
    H2, f"( P e. {i('S')} <-> {EX8} )",
    [
        ("a1", "ntropn", "1", f"|- ( {H2} -> {i('S')} e. J )"),
        ("a2", "adantr", "a1", f"|- ( ( {H2} /\\ P e. {i('S')} ) -> "
         f"{i('S')} e. J )"),
        ("a3", "simpr", "", f"|- ( ( {H2} /\\ P e. {i('S')} ) -> "
         f"P e. {i('S')} )"),
        ("a4", "ntrss2", "1", f"|- ( {H2} -> {i('S')} C_ S )"),
        ("a5", "adantr", "a4", f"|- ( ( {H2} /\\ P e. {i('S')} ) -> "
         f"{i('S')} C_ S )"),
        ("a6", "jca", "a5 a3"),
        ("e1", "sseq1", "", f"|- ( o = {i('S')} -> ( o C_ S <-> "
         f"{i('S')} C_ S ) )"),
        ("e2", "eleq2", "", f"|- ( o = {i('S')} -> ( P e. o <-> "
         f"P e. {i('S')} ) )"),
        ("e3", "anbi12d", "e1 e2"),
        ("a7", "rspcev", "e3", f"|- ( ( {i('S')} e. J /\\ ( {i('S')} C_ S "
         f"/\\ P e. {i('S')} ) ) -> {EX8} )"),
        ("a8", "syl2anc", "a2 a6 a7"),
        ("a", "ex", "a8"),
        ("b1", "simpll", "", f"|- ( ( ( {H2} /\\ o e. J ) /\\ "
         f"( o C_ S /\\ P e. o ) ) -> {H2} )"),
        ("b2", "simplr", "", f"|- ( ( ( {H2} /\\ o e. J ) /\\ "
         f"( o C_ S /\\ P e. o ) ) -> o e. J )"),
        ("b3", "simprl", "", f"|- ( ( ( {H2} /\\ o e. J ) /\\ "
         f"( o C_ S /\\ P e. o ) ) -> o C_ S )"),
        ("b4", "ssntr", "1", f"|- ( ( {H2} /\\ ( o e. J /\\ o C_ S ) ) "
         f"-> o C_ {i('S')} )"),
        ("b5", "syl12anc", "b1 b2 b3 b4"),
        ("b6", "simprr", "", f"|- ( ( ( {H2} /\\ o e. J ) /\\ "
         f"( o C_ S /\\ P e. o ) ) -> P e. o )"),
        ("b7", "sseldd", "b5 b6"),
        ("b8", "ex", "b7"),
        ("b", "rexlimdva", "b8"),
        ("qed", "impbid", "a b"),
    ],
    dv=DVP,
)

ntreqtop = thm(
    "ntreqtop", "interior__eq__univ",
    "The interior of a subset is the whole space iff the subset is.  "
    "Compare ~ ntrtop .",
    H2, f"( {i('S')} = X <-> S = X )",
    [
        ("a1", "simplr", "", f"|- ( ( {H2} /\\ {i('S')} = X ) -> S C_ X )"),
        ("a2", "simpr", "", f"|- ( ( {H2} /\\ {i('S')} = X ) -> "
         f"{i('S')} = X )"),
        ("a3", "ntrss2", "1", f"|- ( {H2} -> {i('S')} C_ S )"),
        ("a4", "adantr", "a3", f"|- ( ( {H2} /\\ {i('S')} = X ) -> "
         f"{i('S')} C_ S )"),
        ("a5", "eqsstrrd", "a2 a4"),
        ("a6", "eqssd", "a1 a5"),
        ("a", "ex", "a6"),
        ("b1", "simpr", "", f"|- ( ( {H2} /\\ S = X ) -> S = X )"),
        ("b2", "fveq2d", "b1", f"|- ( ( {H2} /\\ S = X ) -> "
         f"{i('S')} = {i('X')} )"),
        ("b3", "simpll", "", f"|- ( ( {H2} /\\ S = X ) -> J e. Top )"),
        ("b4", "ntrtop", "1"),
        ("b5", "syl", "b3 b4"),
        ("b6", "eqtrd", "b2 b5"),
        ("b", "ex", "b6"),
        ("qed", "impbid", "a b"),
    ],
)

clseq0 = thm(
    "clseq0", "closure__empty__iff",
    "The closure of a subset is empty iff the subset is.  Compare ~ cls0 .",
    H2, f"( {k('S')} = (/) <-> S = (/) )",
    [
        ("a1", "sscls", "1", f"|- ( {H2} -> S C_ {k('S')} )"),
        ("a2", "adantr", "a1", f"|- ( ( {H2} /\\ {k('S')} = (/) ) -> "
         f"S C_ {k('S')} )"),
        ("a3", "simpr", "", f"|- ( ( {H2} /\\ {k('S')} = (/) ) -> "
         f"{k('S')} = (/) )"),
        ("a4", "sseqtrd", "a2 a3"),
        ("a5", "ss0", "", "|- ( S C_ (/) -> S = (/) )"),
        ("a6", "syl", "a4 a5"),
        ("a", "ex", "a6"),
        ("b1", "simpr", "", f"|- ( ( {H2} /\\ S = (/) ) -> S = (/) )"),
        ("b2", "fveq2d", "b1", f"|- ( ( {H2} /\\ S = (/) ) -> "
         f"{k('S')} = {k('(/)')} )"),
        ("b3", "simpll", "", f"|- ( ( {H2} /\\ S = (/) ) -> J e. Top )"),
        ("b4", "cls0", "", f"|- ( J e. Top -> {k('(/)')} = (/) )"),
        ("b5", "syl", "b3 b4"),
        ("b6", "eqtrd", "b2 b5"),
        ("b", "ex", "b6"),
        ("qed", "impbid", "a b"),
    ],
)

clsne0 = thm(
    "clsne0", "closure__nonempty__iff",
    "The closure of a subset is nonempty iff the subset is.  Compare "
    "~ clseq0 .",
    H2, f"( {k('S')} =/= (/) <-> S =/= (/) )",
    [
        ("a", "clseq0", "1", f"|- ( {H2} -> ( {k('S')} = (/) <-> "
         f"S = (/) ) )"),
        ("qed", "necon3bid", "a"),
    ],
)

H12 = "( J e. Top /\\ C C_ ~P X )"
ntrint = thm(
    "ntrint", "interior__sInter__subset",
    "The interior of the intersection of a class of subsets is included in "
    "the intersection of their interiors.  Compare ~ ntrin .",
    H12, f"{i('|^| C')} C_ |^|_ c e. C {i('c')}",
    [
        ("j", "simpll", "", f"|- ( ( {H12} /\\ c e. C ) -> J e. Top )"),
        ("p1", "simpr", "", f"|- ( {H12} -> C C_ ~P X )"),
        ("p2", "sselda", "p1", f"|- ( ( {H12} /\\ c e. C ) -> c e. ~P X )"),
        ("p3", "elpwi", "", "|- ( c e. ~P X -> c C_ X )"),
        ("cx", "syl", "p2 p3"),
        ("q1", "simpr", "", f"|- ( ( {H12} /\\ c e. C ) -> c e. C )"),
        ("q2", "intss1", "", "|- ( c e. C -> |^| C C_ c )"),
        ("q3", "syl", "q1 q2"),
    ] + ntrssst("n", H12, "c", "|^| C", "cx", "q3") + [
        ("r", "ralrimiva", "n"),
        ("s", "ssiin", "", f"|- ( {i('|^| C')} C_ |^|_ c e. C {i('c')} "
         f"<-> A. c e. C {i('|^| C')} C_ {i('c')} )"),
        ("qed", "sylibr", "r s"),
    ],
    dv=["$d c C $.", "$d c J $.", "$d c X $."],
)

H13 = "( J e. Top /\\ S e. J )"
opnssntrcls = thm(
    "opnssntrcls", "IsOpen.subset__interior__closure",
    "An open set is included in the interior of its closure.",
    H13, f"S C_ {i(k('S'))}",
    [
        ("j", "simpl", "", f"|- ( {H13} -> J e. Top )"),
        ("o", "simpr", "", f"|- ( {H13} -> S e. J )"),
        ("sx", "eltopss", "1", f"|- ( {H13} -> S C_ X )"),
    ] + two("kx", "clsss3", "S", f"{k('S')} C_ X")
    + two("sk", "sscls", "S", f"S C_ {k('S')}") + [
        ("i", "ssntr", "1", f"|- ( ( ( J e. Top /\\ {k('S')} C_ X ) /\\ "
         f"( S e. J /\\ S C_ {k('S')} ) ) -> S C_ {i(k('S'))} )"),
        ("qed", "syl22anc", "j kx o sk i"),
    ],
)

C14 = "C e. ( Clsd ` J )"
cldclsntrss = thm(
    "cldclsntrss", "IsClosed.closure__interior__subset",
    "The closure of the interior of a closed set is included in the set.",
    C14, f"{k(i('C'))} C_ C",
    [
        ("j", "cldrcl", "", f"|- ( {C14} -> J e. Top )"),
        ("cx", "cldss", "1", f"|- ( {C14} -> C C_ X )"),
    ] + two("a", "ntrss2", "C", f"{i('C')} C_ C", fs="cx") + [
        ("b", "clsss2", "1", f"|- ( ( {C14} /\\ {i('C')} C_ C ) -> "
         f"{k(i('C'))} C_ C )"),
        ("qed", "mpdan", "a b"),
    ],
)

A15 = i("S")
B15 = k(A15)
clsntridm = thm(
    "clsntridm", "closure__interior__idem",
    "The closure of the interior operation is idempotent.  Compare "
    "~ clsidm and ~ ntridm .",
    H2, f"{k(i(B15))} = {B15}",
    [
        ("j", "simpl", "", f"|- ( {H2} -> J e. Top )"),
        ("a", "ntropn", "1", f"|- ( {H2} -> {A15} e. J )"),
        ("ax", "ntrss3", "1", f"|- ( {H2} -> {A15} C_ X )"),
    ] + two("bc", "clscld", A15, f"{B15} e. ( Clsd ` J )", fs="ax") + [
        ("lei", "cldclsntrss", "1", f"|- ( {B15} e. ( Clsd ` J ) -> "
         f"{k(i(B15))} C_ {B15} )"),
        ("le", "syl", "bc lei"),
    ] + two("bx", "clsss3", A15, f"{B15} C_ X", fs="ax")
    + two("ibx", "ntrss3", B15, f"{i(B15)} C_ X", fs="bx") + [
        ("g1i", "opnssntrcls", "1", f"|- ( ( J e. Top /\\ {A15} e. J ) -> "
         f"{A15} C_ {i(B15)} )"),
        ("g1", "syl2anc", "j a g1i"),
    ] + clsssst("ge", i(B15), A15, "ibx", "g1") + [
        ("qed", "eqssd", "le ge"),
    ],
)

B16 = k("S")
ntrclsidm = thm(
    "ntrclsidm", "interior__closure__idem",
    "The interior of the closure operation is idempotent.  Compare "
    "~ clsntridm .",
    H2, f"{i(k(i(B16)))} = {i(B16)}",
    [
        ("j", "simpl", "", f"|- ( {H2} -> J e. Top )"),
        ("bc", "clscld", "1", f"|- ( {H2} -> {B16} e. ( Clsd ` J ) )"),
        ("bx", "clsss3", "1", f"|- ( {H2} -> {B16} C_ X )"),
        ("c1i", "cldclsntrss", "1", f"|- ( {B16} e. ( Clsd ` J ) -> "
         f"{k(i(B16))} C_ {B16} )"),
        ("c1", "syl", "bc c1i"),
    ] + ntrssst("le", H2, B16, k(i(B16)), "bx", "c1") + two(
        "o", "ntropn", B16, f"{i(B16)} e. J", fs="bx") + [
        ("g1i", "opnssntrcls", "1", f"|- ( ( J e. Top /\\ {i(B16)} e. J ) "
         f"-> {i(B16)} C_ {i(k(i(B16)))} )"),
        ("ge", "syl2anc", "j o g1i"),
        ("qed", "eqssd", "le ge"),
    ],
)

clsdifss = thm(
    "clsdifss", "sdiff__subset__closure__iff",
    "A set minus a subset is included in the closure of the subset iff the "
    "whole set is.",
    H2, f"( ( A \\ S ) C_ {k('S')} <-> A C_ {k('S')} )",
    [
        ("a", "sscls", "1", f"|- ( {H2} -> S C_ {k('S')} )"),
        ("b", "ssequn1", "", f"|- ( S C_ {k('S')} <-> ( S u. {k('S')} ) "
         f"= {k('S')} )"),
        ("c", "sylib", "a b"),
        ("d", "sseq2d", "c", f"|- ( {H2} -> ( A C_ ( S u. {k('S')} ) <-> "
         f"A C_ {k('S')} ) )"),
        ("e", "ssundif", "", f"|- ( A C_ ( S u. {k('S')} ) <-> "
         f"( A \\ S ) C_ {k('S')} )"),
        ("qed", "bitr3id", "e d"),
    ],
)

D18 = "( A e. ( Clsd ` J ) /\\ B e. J )"
clddifopn = thm(
    "clddifopn", "IsClosed.sdiff",
    "A closed set minus an open set is closed.  Compare ~ difopn .",
    D18, "( A \\ B ) e. ( Clsd ` J )",
    [
        ("c", "simpl", "", f"|- ( {D18} -> A e. ( Clsd ` J ) )"),
        ("o", "simpr", "", f"|- ( {D18} -> B e. J )"),
        ("j0", "cldrcl", "", "|- ( A e. ( Clsd ` J ) -> J e. Top )"),
        ("j", "syl", "c j0"),
        ("ax0", "cldss", "1", "|- ( A e. ( Clsd ` J ) -> A C_ X )"),
        ("ax", "syl", "c ax0"),
        ("a1", "dfss2", "", "|- ( A C_ X <-> ( A i^i X ) = A )"),
        ("a2", "sylib", "ax a1"),
        ("a3", "difeq1d", "a2", f"|- ( {D18} -> ( ( A i^i X ) \\ B ) = "
         "( A \\ B ) )"),
        ("a4", "indif2", "", "|- ( A i^i ( X \\ B ) ) = "
         "( ( A i^i X ) \\ B )"),
        ("a5", "eqtrid", "a4 a3"),
        ("b1", "opncld", "1", "|- ( ( J e. Top /\\ B e. J ) -> "
         "( X \\ B ) e. ( Clsd ` J ) )"),
        ("b2", "syl2anc", "j o b1"),
        ("b3", "incld", "", "|- ( ( A e. ( Clsd ` J ) /\\ ( X \\ B ) e. "
         "( Clsd ` J ) ) -> ( A i^i ( X \\ B ) ) e. ( Clsd ` J ) )"),
        ("b4", "syl2anc", "c b2 b3"),
        ("qed", "eqeltrrd", "a5 b4"),
    ],
    module=TBAS,
)

E19 = "( C e. ( Clsd ` J ) /\\ P e. X )"
cldelsncls = thm(
    "cldelsncls", "IsClosed.mem__iff__closure__subset",
    "A point is in a closed set iff the closure of its singleton is "
    "included in the set.",
    E19, f"( P e. C <-> {k('{ P }')} C_ C )",
    [
        ("c", "simpl", "", f"|- ( {E19} -> C e. ( Clsd ` J ) )"),
        ("p", "simpr", "", f"|- ( {E19} -> P e. X )"),
        ("a", "snssg", "", "|- ( P e. X -> ( P e. C <-> { P } C_ C ) )"),
        ("a1", "syl", "p a"),
        ("s", "snssi", "", "|- ( P e. X -> { P } C_ X )"),
        ("s1", "syl", "p s"),
        ("b", "clsss2b", "1", f"|- ( ( C e. ( Clsd ` J ) /\\ {{ P }} C_ X ) "
         f"-> ( {k('{ P }')} C_ C <-> {{ P }} C_ C ) )"),
        ("b1", "syl2anc", "c s1 b"),
        ("qed", "bitr4d", "a1 b1"),
    ],
)

U20 = "( A u. B )"
D20 = "( X \\ A )"
ntrundif = thm(
    "ntrundif", "interior__union__inter__interior__compl__left__subset",
    "The interior of a union, intersected with the interior of the "
    "complement of the first set, is included in the interior of the "
    "second set.",
    H3, f"( {i(U20)} i^i {i(D20)} ) C_ {i('B')}",
    J3 + [
        ("ux", "unssd", "ax bx"),
        ("dx", "difss", "", f"|- {D20} C_ X"),
        ("dxa", "a1i", "dx", f"|- ( {H3} -> {D20} C_ X )"),
        ("e", "ntrin", "1", f"|- ( ( J e. Top /\\ {U20} C_ X /\\ {D20} C_ X )"
         f" -> {i(f'( {U20} i^i {D20} )')} = ( {i(U20)} i^i {i(D20)} ) )"),
        ("e1", "syl3anc", "j ux dxa e"),
        ("s1", "indif2", "", f"|- ( {U20} i^i {D20} ) = "
         f"( ( {U20} i^i X ) \\ A )"),
        ("s2", "inss1", "", f"|- ( {U20} i^i X ) C_ {U20}"),
        ("s3", "ssdif", "", f"|- ( ( {U20} i^i X ) C_ {U20} -> "
         f"( ( {U20} i^i X ) \\ A ) C_ ( {U20} \\ A ) )"),
        ("s4", "ax-mp", "s2 s3"),
        ("s5", "ssid", "", f"|- {U20} C_ {U20}"),
        ("s6", "ssundif", "", f"|- ( {U20} C_ {U20} <-> "
         f"( {U20} \\ A ) C_ B )"),
        ("s7", "mpbi", "s5 s6"),
        ("s8", "sstri", "s4 s7"),
        ("s9", "eqsstri", "s1 s8"),
        ("s10", "a1i", "s9", f"|- ( {H3} -> ( {U20} i^i {D20} ) C_ B )"),
    ] + ntrssst("n", H3, "B", f"( {U20} i^i {D20} )", "bx", "s10")
    + [("qed", "eqsstrrd", "e1 n")],
)

ALL = [
    ntrun, clsin, ntrsscls, opnssntr, opnssntrb, clsss2b, ntrssex, ntrel,
    ntreqtop, clseq0, clsne0, ntrint, opnssntrcls, cldclsntrss, clsntridm,
    ntrclsidm, clsdifss, clddifopn, cldelsncls, ntrundif,
]
