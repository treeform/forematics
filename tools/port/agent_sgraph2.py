"""Simple graphs: incidence sets, positive degree and nontriviality."""
AUTHOR = "opus"
BASIC = "Mathlib.Combinatorics.SimpleGraph.Basic"
FIN = "Mathlib.Combinatorics.SimpleGraph.Finite"
HV = ("v", "|- V = ( Vtx ` G )")
HE = ("e", "|- E = ( Edg ` G )")
VG = "( Vtx ` G )"
VI = ("vi", "eqid", "", f"|- {VG} = {VG}")


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


def deg(x):
    """Returns the degree of a vertex."""
    return f"( ( VtxDeg ` G ) ` {x} )"


def inc(x):
    """Returns the set of edges containing a vertex."""
    return f"{{ e e. E | {x} e. e }}"


PAB = "{ A , B }"
IAB = f"( {inc('A')} i^i {inc('B')} )"
SAB = f"{{ {PAB} }}"
HV1 = f"( # ` V )"

usgredgvdgt0r = dict(
    label="usgredgvdgt0r", lean="SimpleGraph.Adj.degree__pos__right",
    module=FIN,
    text="The second endpoint of an edge of a simple graph has positive "
    "degree.  Compare ~ usgredgvdgt0 .",
    hyps=[HE],
    concl=f"|- ( ( G e. USGraph /\\ {{ W , U }} e. E ) -> 0 < {deg('U')} )",
    steps=[
        ("a1", "prcom", "", "|- { W , U } = { U , W }"),
        ("a2", "eleq1i", "a1", "|- ( { W , U } e. E <-> { U , W } e. E )"),
        ("a3", "anbi2i", "a2",
         "|- ( ( G e. USGraph /\\ { W , U } e. E ) <-> "
         "( G e. USGraph /\\ { U , W } e. E ) )"),
        ("a4", "usgredgvdgt0", "e",
         f"|- ( ( G e. USGraph /\\ {{ U , W }} e. E ) -> 0 < {deg('U')} )"),
        ("qed", "sylbi", "a3 a4"),
    ],
)

incsetpr = dict(
    label="incsetpr", lean="SimpleGraph.mk'__mem__incidenceSet__iff",
    module=BASIC,
    text="A pair belongs to the set of edges containing a vertex if and only "
    "if it is an edge and the vertex is one of its two elements.",
    dvlines=dvs(("e",), ("A", "B", "C", "E")),
    hyps=[],
    concl=f"|- ( A e. V -> ( {{ B , C }} e. {inc('A')} <-> "
    "( { B , C } e. E /\\ ( A = B \\/ A = C ) ) ) )",
    steps=[
        ("h1", "eleq2", "",
         "|- ( e = { B , C } -> ( A e. e <-> A e. { B , C } ) )"),
        ("s1", "elrab", "h1",
         f"|- ( {{ B , C }} e. {inc('A')} <-> "
         "( { B , C } e. E /\\ A e. { B , C } ) )"),
        ("s2", "elprg", "",
         "|- ( A e. V -> ( A e. { B , C } <-> ( A = B \\/ A = C ) ) )"),
        ("s3", "anbi2d", "s2",
         "|- ( A e. V -> ( ( { B , C } e. E /\\ A e. { B , C } ) <-> "
         "( { B , C } e. E /\\ ( A = B \\/ A = C ) ) ) )"),
        ("qed", "bitrid", "s1 s3"),
    ],
)


def incpr(label, lean, side):
    """Builds membership of an edge in the incidence set of an endpoint."""
    x = "U" if side == 1 else "W"
    return dict(
        label=label, lean=lean, module=BASIC,
        text="A pair belongs to the set of edges containing its "
        f"{'first' if side == 1 else 'second'} element if and only if it "
        "is an edge.",
        dvlines=dvs(("e",), ("U", "W", "E")),
        hyps=[],
        concl=f"|- ( {x} e. V -> ( {{ U , W }} e. {inc(x)} <-> "
        "{ U , W } e. E ) )",
        steps=[
            ("h1", "eleq2", "",
             f"|- ( e = {{ U , W }} -> ( {x} e. e <-> {x} e. {{ U , W }} ) )"),
            ("s1", "elrab", "h1",
             f"|- ( {{ U , W }} e. {inc(x)} <-> "
             f"( {{ U , W }} e. E /\\ {x} e. {{ U , W }} ) )"),
            ("s2", "prid1g" if side == 1 else "prid2g", "",
             f"|- ( {x} e. V -> {x} e. {{ U , W }} )"),
            ("s3", "biantrud", "s2",
             f"|- ( {x} e. V -> ( {{ U , W }} e. E <-> "
             f"( {{ U , W }} e. E /\\ {x} e. {{ U , W }} ) ) )"),
            ("qed", "bitr4id", "s1 s3"),
        ],
    )


incsetpr1 = incpr("incsetpr1", "SimpleGraph.mem__incidenceSet", 1)
incsetpr2 = incpr(
    "incsetpr2", "SimpleGraph.mk'__mem__incidenceSet__right__iff", 2)

incsetnb = dict(
    label="incsetnb", lean="SimpleGraph.mem__incidence__iff__neighbor",
    module=BASIC,
    text="In a simple graph, the pair of two vertices belongs to the set of "
    "edges containing the first one if and only if the second one is a "
    "neighbor of the first one.",
    dvlines=dvs(("e",), ("U", "W", "E")),
    hyps=[HE],
    concl=f"|- ( ( G e. USGraph /\\ U e. V ) -> ( {{ U , W }} e. {inc('U')} "
    "<-> W e. ( G NeighbVtx U ) ) )",
    steps=[
        ("a1", "incsetpr1", "",
         f"|- ( U e. V -> ( {{ U , W }} e. {inc('U')} <-> "
         "{ U , W } e. E ) )"),
        ("a2", "nbusgreledg", "e",
         "|- ( G e. USGraph -> ( W e. ( G NeighbVtx U ) <-> "
         "{ W , U } e. E ) )"),
        ("a3", "prcom", "", "|- { W , U } = { U , W }"),
        ("a4", "eleq1i", "a3", "|- ( { W , U } e. E <-> { U , W } e. E )"),
        ("a5", "bitrdi", "a2 a4"),
        ("a6", "adantl", "a1",
         f"|- ( ( G e. USGraph /\\ U e. V ) -> ( {{ U , W }} e. {inc('U')} "
         "<-> { U , W } e. E ) )"),
        ("a7", "adantr", "a5",
         "|- ( ( G e. USGraph /\\ U e. V ) -> ( W e. ( G NeighbVtx U ) "
         "<-> { U , W } e. E ) )"),
        ("qed", "bitr4d", "a6 a7"),
    ],
)

Q = f"( ( G e. USGraph /\\ A =/= B ) /\\ x e. {IAB} )"
usgrincsetin = dict(
    label="usgrincsetin",
    lean="SimpleGraph.incidenceSet__inter__incidenceSet__subset", module=BASIC,
    text="In a simple graph, the only possible edge containing two different "
    "vertices is their pair.",
    dvlines=dvs(("x",), ("A", "B", "E", "G")) + dvs(("e",), ("A", "B", "E"))
    + ["$d e x $."],
    hyps=[HE],
    concl=f"|- ( ( G e. USGraph /\\ A =/= B ) -> {IAB} C_ {SAB} )",
    steps=[
        VI,
        ("s1", "simpr", "", f"|- ( {Q} -> x e. {IAB} )"),
        ("s2", "elin1d", "s1", f"|- ( {Q} -> x e. {inc('A')} )"),
        ("s3", "elin2d", "s1", f"|- ( {Q} -> x e. {inc('B')} )"),
        ("h1", "eleq2", "", "|- ( e = x -> ( A e. e <-> A e. x ) )"),
        ("r1", "elrab", "h1",
         f"|- ( x e. {inc('A')} <-> ( x e. E /\\ A e. x ) )"),
        ("s4", "sylib", "s2 r1"),
        ("s5", "simpld", "s4"),
        ("s6", "simprd", "s4"),
        ("h2", "eleq2", "", "|- ( e = x -> ( B e. e <-> B e. x ) )"),
        ("r2", "elrab", "h2",
         f"|- ( x e. {inc('B')} <-> ( x e. E /\\ B e. x ) )"),
        ("s7", "sylib", "s3 r2"),
        ("s8", "simprd", "s7"),
        ("s9", "prssd", "s6 s8"),
        ("s10", "simpll", "", f"|- ( {Q} -> G e. USGraph )"),
        ("g1", "usgrupgr", "", "|- ( G e. USGraph -> G e. UPGraph )"),
        ("s11", "syl", "s10 g1"),
        ("x1", "elex", "", "|- ( A e. x -> A e. _V )"),
        ("s12", "syl", "s6 x1"),
        ("x2", "elex", "", "|- ( B e. x -> B e. _V )"),
        ("s13", "syl", "s8 x2"),
        ("s14", "simplr", "", f"|- ( {Q} -> A =/= B )"),
        ("s15", "upgredgpr", "vi e",
         f"|- ( ( ( G e. UPGraph /\\ x e. E /\\ {PAB} C_ x ) /\\ "
         f"( A e. _V /\\ B e. _V /\\ A =/= B ) ) -> {PAB} = x )"),
        ("s16", "syl33anc", "s11 s5 s9 s12 s13 s14 s15"),
        ("s17", "eqcomd", "s16"),
        ("s18", "velsn", "", f"|- ( x e. {SAB} <-> x = {PAB} )"),
        ("s19", "sylibr", "s17 s18"),
        ("s20", "ex", "s19"),
        ("qed", "ssrdv", "s20"),
    ],
)

P = f"( G e. USGraph /\\ {PAB} e. E )"
usgrincsetinedg = dict(
    label="usgrincsetinedg",
    lean="SimpleGraph.incidenceSet__inter__incidenceSet__of__adj",
    module=BASIC,
    text="In a simple graph, the only edge containing both endpoints of an "
    "edge is that edge.",
    dvlines=dvs(("e",), ("A", "B", "E")),
    hyps=[HE],
    concl=f"|- ( {P} -> {IAB} = {SAB} )",
    steps=[
        VI,
        ("b1", "usgredgne", "e", f"|- ( {P} -> A =/= B )"),
        ("b2", "simpl", "", f"|- ( {P} -> G e. USGraph )"),
        ("b3", "usgrincsetin", "e",
         f"|- ( ( G e. USGraph /\\ A =/= B ) -> {IAB} C_ {SAB} )"),
        ("b4", "syl2anc", "b2 b1 b3"),
        ("b5", "usgrpredgv", "e vi",
         f"|- ( {P} -> ( A e. {VG} /\\ B e. {VG} ) )"),
        ("b6", "simpld", "b5"),
        ("b7", "simprd", "b5"),
        ("b8", "incsetpr1", "",
         f"|- ( A e. {VG} -> ( {PAB} e. {inc('A')} <-> {PAB} e. E ) )"),
        ("b9", "syl", "b6 b8"),
        ("b10", "simpr", "", f"|- ( {P} -> {PAB} e. E )"),
        ("b11", "mpbird", "b10 b9"),
        ("b12", "incsetpr2", "",
         f"|- ( B e. {VG} -> ( {PAB} e. {inc('B')} <-> {PAB} e. E ) )"),
        ("b13", "syl", "b7 b12"),
        ("b14", "mpbird", "b10 b13"),
        ("b15", "elind", "b11 b14"),
        ("b16", "snssd", "b15"),
        ("qed", "eqssd", "b4 b16"),
    ],
)

R = (f"( ( G e. USGraph /\\ A =/= B ) /\\ "
     f"( C e. {inc('A')} /\\ C e. {inc('B')} ) )")
usgrincsetadj = dict(
    label="usgrincsetadj", lean="SimpleGraph.adj__of__mem__incidenceSet",
    module=BASIC,
    text="In a simple graph, two different vertices lying on a common edge "
    "are adjacent.",
    dvlines=dvs(("e",), ("A", "B", "C", "E")),
    hyps=[HE],
    concl=f"|- ( {R} -> {PAB} e. E )",
    steps=[
        ("c1", "simpl", "", f"|- ( {R} -> ( G e. USGraph /\\ A =/= B ) )"),
        ("c2", "usgrincsetin", "e",
         f"|- ( ( G e. USGraph /\\ A =/= B ) -> {IAB} C_ {SAB} )"),
        ("c3", "syl", "c1 c2"),
        ("c4", "simpr", "",
         f"|- ( {R} -> ( C e. {inc('A')} /\\ C e. {inc('B')} ) )"),
        ("c5", "elin", "",
         f"|- ( C e. {IAB} <-> ( C e. {inc('A')} /\\ C e. {inc('B')} ) )"),
        ("c6", "sylibr", "c4 c5"),
        ("c7", "sseldd", "c3 c6"),
        ("x1", "elsni", "", f"|- ( C e. {SAB} -> C = {PAB} )"),
        ("c8", "syl", "c7 x1"),
        ("c9", "simpld", "c4"),
        ("x2", "ssrab2", "", f"|- {inc('A')} C_ E"),
        ("c10", "sselid", "x2 c9"),
        ("qed", "eqeltrrd", "c8 c10"),
    ],
)

P3 = f"( G e. USGraph /\\ A =/= B /\\ -. {PAB} e. E )"
usgrincsetin0 = dict(
    label="usgrincsetin0",
    lean="SimpleGraph.incidenceSet__inter__incidenceSet__of__not__adj",
    module=BASIC,
    text="In a simple graph, no edge contains two different nonadjacent "
    "vertices.",
    dvlines=dvs(("e",), ("A", "B", "E")),
    hyps=[HE],
    concl=f"|- ( {P3} -> {IAB} = (/) )",
    steps=[
        ("d1", "simp1", "", f"|- ( {P3} -> G e. USGraph )"),
        ("d2", "simp2", "", f"|- ( {P3} -> A =/= B )"),
        ("d3", "usgrincsetin", "e",
         f"|- ( ( G e. USGraph /\\ A =/= B ) -> {IAB} C_ {SAB} )"),
        ("d4", "syl2anc", "d1 d2 d3"),
        ("d5", "ssrab2", "", f"|- {inc('A')} C_ E"),
        ("d6", "ssinss1", "",
         f"|- ( {inc('A')} C_ E -> {IAB} C_ E )"),
        ("d7", "ax-mp", "d5 d6"),
        ("d8", "a1i", "d7", f"|- ( {P3} -> {IAB} C_ E )"),
        ("d9", "ssind", "d8 d4"),
        ("d10", "disjsn", "",
         f"|- ( ( E i^i {SAB} ) = (/) <-> -. {PAB} e. E )"),
        ("d11", "simp3", "", f"|- ( {P3} -> -. {PAB} e. E )"),
        ("d12", "sylibr", "d11 d10"),
        ("d13", "sseqtrd", "d9 d12"),
        ("x1", "ss0", "", f"|- ( {IAB} C_ (/) -> {IAB} = (/) )"),
        ("qed", "syl", "d13 x1"),
    ],
)

EX2 = "E. a e. V E. b e. V a =/= b"
usgredgvtxgt1 = dict(
    label="usgredgvtxgt1", lean="SimpleGraph.Adj.nontrivial", module=BASIC,
    text="A simple graph with an edge has at least two vertices.",
    dvlines=dvs(("a", "b"), ("A", "B", "V")),
    hyps=[HV, HE],
    concl=f"|- ( {P} -> 1 < {HV1} )",
    steps=[
        ("n1", "fvex", "", f"|- {VG} e. _V"),
        ("n2", "eqeltri", "v n1", "|- V e. _V"),
        ("n3", "hashgt12elb", "",
         f"|- ( V e. _V -> ( 1 < {HV1} <-> {EX2} ) )"),
        ("n4", "ax-mp", "n2 n3"),
        ("n5", "usgrpredgv", "e v", f"|- ( {P} -> ( A e. V /\\ B e. V ) )"),
        ("n6", "simpld", "n5"),
        ("n7", "simprd", "n5"),
        ("n8", "usgredgne", "e", f"|- ( {P} -> A =/= B )"),
        ("h1", "neeq1", "", "|- ( a = A -> ( a =/= b <-> A =/= b ) )"),
        ("h2", "neeq2", "", "|- ( b = B -> ( A =/= b <-> A =/= B ) )"),
        ("n9", "rspc2ev", "h1 h2",
         f"|- ( ( A e. V /\\ B e. V /\\ A =/= B ) -> {EX2} )"),
        ("n10", "syl3anc", "n6 n7 n8 n9"),
        ("qed", "sylibr", "n10 n4"),
    ],
)

EXU = "E. v e. V { U , v } e. E"
PD = f"( G e. USGraph /\\ U e. V /\\ {deg('U')} =/= 0 )"
usgrvdn0vtxgt1 = dict(
    label="usgrvdn0vtxgt1", lean="SimpleGraph.nontrivial__of__degree__ne__zero",
    module=FIN,
    text="A simple graph with a vertex of nonzero degree has at least two "
    "vertices.",
    dvlines=dvs(("v",), ("E", "G", "U", "V")),
    hyps=[HV, HE],
    concl=f"|- ( {PD} -> 1 < {HV1} )",
    steps=[
        ("m1", "simp1", "", f"|- ( {PD} -> G e. USGraph )"),
        ("m2", "simp2", "", f"|- ( {PD} -> U e. V )"),
        ("m3", "usgrvd0nedgb", "v e",
         f"|- ( ( G e. USGraph /\\ U e. V ) -> "
         f"( {deg('U')} = 0 <-> -. {EXU} ) )"),
        ("m4", "syl2anc", "m1 m2 m3"),
        ("m5", "bicomd", "m4"),
        ("m6", "con1bid", "m5"),
        ("m7", "simp3", "", f"|- ( {PD} -> {deg('U')} =/= 0 )"),
        ("m8", "neneqd", "m7"),
        ("m9", "mpbid", "m8 m6"),
        ("m10", "usgredgvtxgt1", "v e",
         f"|- ( ( G e. USGraph /\\ {{ U , v }} e. E ) -> 1 < {HV1} )"),
        ("m11", "ex", "m10"),
        ("m12", "rexlimdvw", "m11",
         f"|- ( G e. USGraph -> ( {EXU} -> 1 < {HV1} ) )"),
        ("qed", "sylc", "m1 m9 m12"),
    ],
)

ALL = [
    usgredgvdgt0r, incsetpr, incsetpr1, incsetpr2, incsetnb, usgrincsetin,
    usgrincsetinedg, usgrincsetadj, usgrincsetin0, usgredgvtxgt1,
    usgrvdn0vtxgt1,
]
