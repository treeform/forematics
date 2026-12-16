"""Neighborhoods of sets, from Mathlib's NhdsSet."""
AUTHOR = "opus"
NS = "Mathlib.Topology.NhdsSet"
HX = ("1", "|- X = U. J")


def i(x):
    """Returns the interior of a set."""
    return f"( ( int ` J ) ` {x} )"


def nei(x):
    """Returns the neighborhoods of a set."""
    return f"( ( nei ` J ) ` {x} )"


def thm(label, lean, text, concl, steps, hyps=None, dv=None):
    """Packs one theorem."""
    d = dict(
        label=label, lean=lean, module=NS, text=text,
        hyps=[HX] if hyps is None else hyps, concl=f"|- {concl}",
        steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


G1 = "( J e. Top /\\ S C_ X /\\ N C_ X )"
neipsb = thm(
    "neipsb", "mem__nhdsSet__iff__forall",
    "A subset of the space is a neighborhood of a set iff it is a "
    "neighborhood of each of its points.  Unlike ~ neips , the set may be "
    "empty.",
    f"( {G1} -> ( N e. {nei('S')} <-> A. x e. S N e. {nei('{ x }')} ) )",
    [
        ("a", "neiint", "1", f"|- ( {G1} -> ( N e. {nei('S')} <-> "
         f"S C_ {i('N')} ) )"),
        ("b", "neipssntr", "1", f"|- ( {G1} -> ( S C_ {i('N')} <-> "
         f"A. x e. S N e. {nei('{ x }')} ) )"),
        ("qed", "bitrd", "a b"),
    ],
    dv=["$d x J $.", "$d x N $.", "$d x S $.", "$d x X $."],
)

H2 = "( J e. Top /\\ S C_ X )"
neintr = thm(
    "neintr", "mem__nhdsSet__interior",
    "A set is a neighborhood of its interior.",
    f"( {H2} -> S e. {nei(i('S'))} )",
    [
        ("j", "simpl", "", f"|- ( {H2} -> J e. Top )"),
        ("sx", "simpr", "", f"|- ( {H2} -> S C_ X )"),
        ("ix", "ntrss3", "1", f"|- ( {H2} -> {i('S')} C_ X )"),
        ("a", "neiint", "1", f"|- ( ( J e. Top /\\ {i('S')} C_ X /\\ "
         f"S C_ X ) -> ( S e. {nei(i('S'))} <-> {i('S')} C_ {i('S')} ) )"),
        ("b", "syl3anc", "j ix sx a"),
        ("c", "ssid", "", f"|- {i('S')} C_ {i('S')}"),
        ("qed", "mpbiri", "c b"),
    ],
)

RAB = "{ x e. ~P X | S C_ x }"
H3 = "( J e. Top /\\ S e. J )"
DV3 = ["$d x y J $.", "$d x y S $.", "$d x y X $."]
opnneieq = thm(
    "opnneieq", "IsOpen.nhdsSet__eq",
    "The neighborhoods of an open set are exactly the subsets of the space "
    "that include it.  Compare ~ opnssneib .",
    f"( {H3} -> {nei('S')} = {RAB} )",
    [
        ("o1", "opnssneib", "1", "|- ( ( J e. Top /\\ S e. J /\\ y C_ X ) "
         f"-> ( S C_ y <-> y e. {nei('S')} ) )"),
        ("o2", "3expa", "o1"),
        ("o3", "ex", "o2"),
        ("o4", "pm5.32d", "o3"),
        ("n1", "neii1", "1", f"|- ( ( J e. Top /\\ y e. {nei('S')} ) -> "
         "y C_ X )"),
        ("n2", "ex", "n1"),
        ("n3", "adantr", "n2", f"|- ( {H3} -> ( y e. {nei('S')} -> "
         "y C_ X ) )"),
        ("n4", "pm4.71rd", "n3"),
        ("n5", "bitr4d", "n4 o4"),
        ("r1", "sseq2", "", "|- ( x = y -> ( S C_ x <-> S C_ y ) )"),
        ("r2", "elrab", "r1", f"|- ( y e. {RAB} <-> ( y e. ~P X /\\ "
         "S C_ y ) )"),
        ("r3", "velpw", "", "|- ( y e. ~P X <-> y C_ X )"),
        ("r4", "anbi1i", "r3", "|- ( ( y e. ~P X /\\ S C_ y ) <-> "
         "( y C_ X /\\ S C_ y ) )"),
        ("r5", "bitri", "r2 r4"),
        ("q", "bitr4di", "n5 r5"),
        ("qed", "eqrdv", "q"),
    ],
    dv=DV3,
)

opnneieqb = thm(
    "opnneieqb", "nhdsSet__eq__principal__iff",
    "A set is open iff its neighborhoods are exactly the subsets of the "
    "space that include it.  Compare ~ opnneieq .",
    f"( {H2} -> ( {nei('S')} = {RAB} <-> S e. J ) )",
    [
        ("j", "simpl", "", f"|- ( {H2} -> J e. Top )"),
        ("sx", "simpr", "", f"|- ( {H2} -> S C_ X )"),
        ("xj", "topopn", "1", "|- ( J e. Top -> X e. J )"),
        ("xj2", "syl", "j xj"),
        ("pw", "elpw2g", "", "|- ( X e. J -> ( S e. ~P X <-> S C_ X ) )"),
        ("pw2", "syl", "xj2 pw"),
        ("pw3", "mpbird", "sx pw2"),
        ("ss", "ssid", "", "|- S C_ S"),
        ("e1", "sseq2", "", "|- ( x = S -> ( S C_ x <-> S C_ S ) )"),
        ("e2", "elrab", "e1", f"|- ( S e. {RAB} <-> ( S e. ~P X /\\ "
         "S C_ S ) )"),
        ("e3", "jctir", "pw3 ss"),
        ("e4", "sylibr", "e3 e2"),
        ("f1", "eleq2", "", f"|- ( {nei('S')} = {RAB} -> ( S e. "
         f"{nei('S')} <-> S e. {RAB} ) )"),
        ("f2", "biimprd", "f1"),
        ("f3", "com12", "f2"),
        ("f4", "syl", "e4 f3"),
        ("g1", "opnneiid", "", f"|- ( J e. Top -> ( S e. {nei('S')} <-> "
         "S e. J ) )"),
        ("g2", "syl", "j g1"),
        ("g3", "sylibd", "f4 g2"),
        ("h1", "opnneieq", "1", f"|- ( {H3} -> {nei('S')} = {RAB} )"),
        ("h2", "ex", "h1"),
        ("h3", "syl", "j h2"),
        ("qed", "impbid", "g3 h3"),
    ],
    dv=["$d x J $.", "$d x S $.", "$d x X $."],
)

H4 = "( J e. Top /\\ N C_ X )"
nei0ss = thm(
    "nei0ss", "mem__nhdsSet__empty",
    "Every subset of the space is a neighborhood of the empty set.  "
    "Compare ~ 0nei .",
    f"( {H4} -> N e. {nei('(/)')} )",
    [
        ("j", "simpl", "", f"|- ( {H4} -> J e. Top )"),
        ("nx", "simpr", "", f"|- ( {H4} -> N C_ X )"),
        ("z0", "0nei", "", f"|- ( J e. Top -> (/) e. {nei('(/)')} )"),
        ("z", "syl", "j z0"),
        ("o0", "0ss", "", "|- (/) C_ N"),
        ("o", "a1i", "o0", f"|- ( {H4} -> (/) C_ N )"),
        ("a", "ssnei2", "1", f"|- ( ( ( J e. Top /\\ (/) e. {nei('(/)')} "
         f") /\\ ( (/) C_ N /\\ N C_ X ) ) -> N e. {nei('(/)')} )"),
        ("qed", "syl22anc", "j z o nx a"),
    ],
)

nei0 = thm(
    "nei0", "nhdsSet__empty",
    "The neighborhoods of the empty set are all subsets of the space.  "
    "Compare ~ nei0ss .",
    f"( J e. Top -> {nei('(/)')} = ~P X )",
    [
        ("a1", "neii1", "1", f"|- ( ( J e. Top /\\ y e. {nei('(/)')} ) -> "
         "y C_ X )"),
        ("a2", "ex", "a1"),
        ("b1", "nei0ss", "1", f"|- ( ( J e. Top /\\ y C_ X ) -> "
         f"y e. {nei('(/)')} )"),
        ("b2", "ex", "b1"),
        ("c", "impbid", "a2 b2"),
        ("d", "velpw", "", "|- ( y e. ~P X <-> y C_ X )"),
        ("e", "bitr4di", "c d"),
        ("qed", "eqrdv", "e"),
    ],
    dv=["$d y J $.", "$d y X $."],
)

neitop = thm(
    "neitop", "nhdsSet__univ",
    "The only neighborhood of the whole space is the space itself.  "
    "Compare ~ tpnei .",
    f"( J e. Top -> {nei('X')} = {{ X }} )",
    [
        ("a1", "neii1", "1", f"|- ( ( J e. Top /\\ y e. {nei('X')} ) -> "
         "y C_ X )"),
        ("a2", "ssnei", "", f"|- ( ( J e. Top /\\ y e. {nei('X')} ) -> "
         "X C_ y )"),
        ("a3", "eqssd", "a1 a2"),
        ("a4", "ex", "a3"),
        ("b1", "tpnei", "1", f"|- ( J e. Top -> ( X C_ X <-> X e. "
         f"{nei('X')} ) )"),
        ("b2", "ssid", "", "|- X C_ X"),
        ("b3", "mpbii", "b2 b1"),
        ("b4", "eleq1", "", f"|- ( y = X -> ( y e. {nei('X')} <-> X e. "
         f"{nei('X')} ) )"),
        ("b5", "biimprcd", "b4"),
        ("b6", "syl", "b3 b5"),
        ("c", "impbid", "a4 b6"),
        ("d", "velsn", "", "|- ( y e. { X } <-> y = X )"),
        ("e", "bitr4di", "c d"),
        ("qed", "eqrdv", "e"),
    ],
    dv=["$d y J $.", "$d y X $."],
)

G7 = f"( J e. Top /\\ M e. {nei('A')} /\\ N e. {nei('B')} )"
neiun = thm(
    "neiun", "union__mem__nhdsSet",
    "The union of a neighborhood of one set and a neighborhood of another "
    "set is a neighborhood of the union of the two sets.",
    f"( {G7} -> ( M u. N ) e. {nei('( A u. B )')} )",
    [
        ("j", "simp1", "", f"|- ( {G7} -> J e. Top )"),
        ("m", "simp2", "", f"|- ( {G7} -> M e. {nei('A')} )"),
        ("n", "simp3", "", f"|- ( {G7} -> N e. {nei('B')} )"),
        ("mx0", "neii1", "1", f"|- ( ( J e. Top /\\ M e. {nei('A')} ) -> "
         "M C_ X )"),
        ("mx", "syl2anc", "j m mx0"),
        ("nx0", "neii1", "1", f"|- ( ( J e. Top /\\ N e. {nei('B')} ) -> "
         "N C_ X )"),
        ("nx", "syl2anc", "j n nx0"),
        ("ax0", "neiss2", "1", f"|- ( ( J e. Top /\\ M e. {nei('A')} ) -> "
         "A C_ X )"),
        ("ax", "syl2anc", "j m ax0"),
        ("bx0", "neiss2", "1", f"|- ( ( J e. Top /\\ N e. {nei('B')} ) -> "
         "B C_ X )"),
        ("bx", "syl2anc", "j n bx0"),
        ("am0", "neiint", "1", "|- ( ( J e. Top /\\ A C_ X /\\ M C_ X ) -> "
         f"( M e. {nei('A')} <-> A C_ {i('M')} ) )"),
        ("am1", "syl3anc", "j ax mx am0"),
        ("am", "mpbid", "m am1"),
        ("bn0", "neiint", "1", "|- ( ( J e. Top /\\ B C_ X /\\ N C_ X ) -> "
         f"( N e. {nei('B')} <-> B C_ {i('N')} ) )"),
        ("bn1", "syl3anc", "j bx nx bn0"),
        ("bn", "mpbid", "n bn1"),
        ("u0", "unss12", "", f"|- ( ( A C_ {i('M')} /\\ B C_ {i('N')} ) -> "
         f"( A u. B ) C_ ( {i('M')} u. {i('N')} ) )"),
        ("u1", "syl2anc", "am bn u0"),
        ("u2", "ntrun", "1", "|- ( ( J e. Top /\\ M C_ X /\\ N C_ X ) -> "
         f"( {i('M')} u. {i('N')} ) C_ {i('( M u. N )')} )"),
        ("u3", "syl3anc", "j mx nx u2"),
        ("u", "sstrd", "u1 u3"),
        ("abx", "unssd", "ax bx"),
        ("mnx", "unssd", "mx nx"),
        ("f0", "neiint", "1", "|- ( ( J e. Top /\\ ( A u. B ) C_ X /\\ "
         f"( M u. N ) C_ X ) -> ( ( M u. N ) e. {nei('( A u. B )')} <-> "
         f"( A u. B ) C_ {i('( M u. N )')} ) )"),
        ("f", "syl3anc", "j abx mnx f0"),
        ("qed", "mpbird", "u f"),
    ],
)

NAB = nei("( A u. B )")
neiuneq = thm(
    "neiuneq", "nhdsSet__union",
    "The neighborhoods of a union of two sets are the common neighborhoods "
    "of the two sets.  Compare ~ neiun .",
    f"( J e. Top -> {NAB} = ( {nei('A')} i^i {nei('B')} ) )",
    [
        ("a0", "ssun1", "", "|- A C_ ( A u. B )"),
        ("a1", "neiss", "", f"|- ( ( J e. Top /\\ y e. {NAB} /\\ "
         f"A C_ ( A u. B ) ) -> y e. {nei('A')} )"),
        ("a2", "mp3an3", "a0 a1"),
        ("b0", "ssun2", "", "|- B C_ ( A u. B )"),
        ("b1", "neiss", "", f"|- ( ( J e. Top /\\ y e. {NAB} /\\ "
         f"B C_ ( A u. B ) ) -> y e. {nei('B')} )"),
        ("b2", "mp3an3", "b0 b1"),
        ("c1", "jca", "a2 b2"),
        ("c", "ex", "c1"),
        ("d1", "neiun", "1", f"|- ( ( J e. Top /\\ y e. {nei('A')} /\\ "
         f"y e. {nei('B')} ) -> ( y u. y ) e. {NAB} )"),
        ("d2", "unidm", "", "|- ( y u. y ) = y"),
        ("d3", "eleq1i", "d2", f"|- ( ( y u. y ) e. {NAB} <-> y e. {NAB} )"),
        ("d4", "sylib", "d1 d3"),
        ("d5", "3expb", "d4"),
        ("d", "ex", "d5"),
        ("e", "impbid", "c d"),
        ("f", "elin", "", f"|- ( y e. ( {nei('A')} i^i {nei('B')} ) <-> "
         f"( y e. {nei('A')} /\\ y e. {nei('B')} ) )"),
        ("g", "bitr4di", "e f"),
        ("qed", "eqrdv", "g"),
    ],
    dv=["$d y A $.", "$d y B $.", "$d y J $.", "$d y X $."],
)

ALL = [
    neipsb, neintr, opnneieq, opnneieqb, nei0ss, nei0, neitop, neiun,
    neiuneq,
]
