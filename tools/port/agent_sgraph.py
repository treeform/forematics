"""Simple graphs: adjacency, neighbors, common neighbors and degrees."""
AUTHOR = "opus"
BASIC = "Mathlib.Combinatorics.SimpleGraph.Basic"
FIN = "Mathlib.Combinatorics.SimpleGraph.Finite"
DSUM = "Mathlib.Combinatorics.SimpleGraph.DegreeSum"
HV = ("v", "|- V = ( Vtx ` G )")
HE = ("e", "|- E = ( Edg ` G )")
HD = ("d", "|- D = ( VtxDeg ` G )")
VG = "( Vtx ` G )"
VI = ("vi", "eqid", "", f"|- {VG} = {VG}")


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


def nb(x):
    """Returns the neighborhood of a vertex."""
    return f"( G NeighbVtx {x} )"


def deg(x):
    """Returns the degree of a vertex."""
    return f"( ( VtxDeg ` G ) ` {x} )"


def hs(x):
    """Returns the size of a class."""
    return f"( # ` {x} )"


CN = f"( {nb('U')} i^i {nb('W')} )"
PR = "{ A , B }"
EX = "E. e e. E ( A e. e /\\ B e. e )"
P1 = f"( G e. USGraph /\\ {PR} e. E )"
Q1 = "( ( G e. USGraph /\\ A =/= B ) /\\ e e. E )"
R1 = f"( {Q1} /\\ ( A e. e /\\ B e. e ) )"
usgrpredgb = dict(
    label="usgrpredgb", lean="SimpleGraph.adj__iff__exists__edge", module=BASIC,
    text="Two vertices are adjacent in a simple graph if and only if they are "
    "different and some edge contains both.",
    dvlines=dvs(("e",), ("A", "B", "E", "G")),
    hyps=[HE],
    concl=f"|- ( G e. USGraph -> ( {PR} e. E <-> ( A =/= B /\\ {EX} ) ) )",
    steps=[
        VI,
        ("f1", "usgredgne", "e", f"|- ( {P1} -> A =/= B )"),
        ("f2", "usgrpredgv", "e vi",
         f"|- ( {P1} -> ( A e. {VG} /\\ B e. {VG} ) )"),
        ("f3", "simpld", "f2"),
        ("f4", "simprd", "f2"),
        ("f5", "prid1g", "", f"|- ( A e. {VG} -> A e. {PR} )"),
        ("f6", "syl", "f3 f5"),
        ("f7", "prid2g", "", f"|- ( B e. {VG} -> B e. {PR} )"),
        ("f8", "syl", "f4 f7"),
        ("f9", "jca", "f6 f8"),
        ("f10", "simpr", "", f"|- ( {P1} -> {PR} e. E )"),
        ("h1", "eleq2", "", f"|- ( e = {PR} -> ( A e. e <-> A e. {PR} ) )"),
        ("h2", "eleq2", "", f"|- ( e = {PR} -> ( B e. e <-> B e. {PR} ) )"),
        ("h3", "anbi12d", "h1 h2"),
        ("f11", "rspcev", "h3",
         f"|- ( ( {PR} e. E /\\ ( A e. {PR} /\\ B e. {PR} ) ) -> {EX} )"),
        ("f12", "syl2anc", "f10 f9 f11"),
        ("f13", "jca", "f1 f12"),
        ("f14", "ex", "f13"),
        ("b1", "simplll", "", f"|- ( {R1} -> G e. USGraph )"),
        ("b2", "usgrupgr", "", "|- ( G e. USGraph -> G e. UPGraph )"),
        ("b3", "syl", "b1 b2"),
        ("b4", "simplr", "", f"|- ( {R1} -> e e. E )"),
        ("b5", "simprl", "", f"|- ( {R1} -> A e. e )"),
        ("b6", "simprr", "", f"|- ( {R1} -> B e. e )"),
        ("b7", "prssd", "b5 b6"),
        ("b8", "simpllr", "", f"|- ( {R1} -> A =/= B )"),
        ("b9", "upgredgpr", "vi e",
         f"|- ( ( ( G e. UPGraph /\\ e e. E /\\ {PR} C_ e ) /\\ "
         f"( A e. e /\\ B e. e /\\ A =/= B ) ) -> {PR} = e )"),
        ("b10", "syl33anc", "b3 b4 b7 b5 b6 b8 b9"),
        ("b11", "eqeltrd", "b10 b4"),
        ("b12", "ex", "b11"),
        ("b13", "rexlimdva", "b12"),
        ("b14", "expimpd", "b13"),
        ("qed", "impbid", "f14 b14"),
    ],
)

RN = "{ n e. V | { N , n } e. E }"
EXN = "E. v e. V { N , v } e. E"
nbusgrn0 = dict(
    label="nbusgrn0", lean="SimpleGraph.nonempty__neighborSet", module=BASIC,
    text="A vertex of a simple graph has a neighbor if and only if it is "
    "adjacent to some vertex.",
    dvlines=dvs(("n", "v"), ("E", "G", "N", "V")),
    hyps=[HV, HE],
    concl=f"|- ( G e. USGraph -> ( {nb('N')} =/= (/) <-> {EXN} ) )",
    steps=[
        ("s1", "nbusgr", "v e", f"|- ( G e. USGraph -> {nb('N')} = {RN} )"),
        ("s2", "neeq1d", "s1",
         f"|- ( G e. USGraph -> ( {nb('N')} =/= (/) <-> {RN} =/= (/) ) )"),
        ("s3", "rabn0", "",
         f"|- ( {RN} =/= (/) <-> E. n e. V {{ N , n }} e. E )"),
        ("c1", "preq2", "", "|- ( n = v -> { N , n } = { N , v } )"),
        ("c2", "eleq1d", "c1",
         "|- ( n = v -> ( { N , n } e. E <-> { N , v } e. E ) )"),
        ("s4", "cbvrexvw", "c2",
         f"|- ( E. n e. V {{ N , n }} e. E <-> {EXN} )"),
        ("s5", "bitri", "s3 s4"),
        ("qed", "bitrdi", "s2 s5"),
    ],
)

nbgrnevtx = dict(
    label="nbgrnevtx", lean="SimpleGraph.neighborSet__ne__univ", module=BASIC,
    text="The neighborhood of a vertex is never the whole vertex set, since "
    "it does not contain the vertex itself.",
    hyps=[],
    concl=f"|- ( N e. {VG} -> {nb('N')} =/= {VG} )",
    steps=[
        ("a1", "nbgrnself2", "", f"|- N e/ {nb('N')}"),
        ("a2", "neli", "a1"),
        ("a3", "nelneq2", "",
         f"|- ( ( N e. {VG} /\\ -. N e. {nb('N')} ) -> -. {VG} = {nb('N')} )"),
        ("a4", "mpan2", "a2 a3"),
        ("a5", "nesym", "",
         f"|- ( {nb('N')} =/= {VG} <-> -. {VG} = {nb('N')} )"),
        ("qed", "sylibr", "a4 a5"),
    ],
)

PU = "( G e. USGraph /\\ U e. V )"
EXU = "E. v e. V { U , v } e. E"
NBU = ("nbn0", "nbusgrn0", "v e",
       f"|- ( G e. USGraph -> ( {nb('U')} =/= (/) <-> {EXU} ) )")
usgrvd0nedgb = dict(
    label="usgrvd0nedgb", lean="SimpleGraph.degree__eq__zero", module=FIN,
    text="A vertex of a simple graph has degree zero if and only if it is "
    "isolated, that is, adjacent to no vertex.  Compare ~ usgrvd0nedg .",
    dvlines=dvs(("v",), ("E", "G", "U", "V")),
    hyps=[HV, HE],
    concl=f"|- ( {PU} -> ( {deg('U')} = 0 <-> -. {EXU} ) )",
    steps=[
        ("d1", "hashnbusgrvd", "v",
         f"|- ( {PU} -> {hs(nb('U'))} = {deg('U')} )"),
        ("d2", "eqeq1d", "d1",
         f"|- ( {PU} -> ( {hs(nb('U'))} = 0 <-> {deg('U')} = 0 ) )"),
        ("d3", "ovex", "", f"|- {nb('U')} e. _V"),
        ("d4", "hasheq0", "",
         f"|- ( {nb('U')} e. _V -> ( {hs(nb('U'))} = 0 <-> "
         f"{nb('U')} = (/) ) )"),
        ("d5", "ax-mp", "d3 d4"),
        NBU,
        ("d7", "necon1bbid", "nbn0"),
        ("d8", "adantr", "d7",
         f"|- ( {PU} -> ( -. {EXU} <-> {nb('U')} = (/) ) )"),
        ("x1", "bitr4id", "d5 d8"),
        ("qed", "bitr3d", "d2 x1"),
    ],
)

usgrvdgt0 = dict(
    label="usgrvdgt0", lean="SimpleGraph.degree__pos__iff__exists__adj",
    module=FIN,
    text="A vertex of a simple graph has positive degree if and only if it is "
    "adjacent to some vertex.",
    dvlines=dvs(("v",), ("E", "G", "U", "V")),
    hyps=[HV, HE],
    concl=f"|- ( {PU} -> ( 0 < {deg('U')} <-> {EXU} ) )",
    steps=[
        ("d1", "hashnbusgrvd", "v",
         f"|- ( {PU} -> {hs(nb('U'))} = {deg('U')} )"),
        ("d2", "breq2d", "d1",
         f"|- ( {PU} -> ( 0 < {hs(nb('U'))} <-> 0 < {deg('U')} ) )"),
        ("d3", "ovex", "", f"|- {nb('U')} e. _V"),
        ("d4", "hashneq0", "",
         f"|- ( {nb('U')} e. _V -> ( 0 < {hs(nb('U'))} <-> "
         f"{nb('U')} =/= (/) ) )"),
        ("d5", "ax-mp", "d3 d4"),
        NBU,
        ("d7", "adantr", "nbn0",
         f"|- ( {PU} -> ( {nb('U')} =/= (/) <-> {EXU} ) )"),
        ("x1", "bitrid", "d5 d7"),
        ("qed", "bitr3d", "d2 x1"),
    ],
)

PW = "( G e. USGraph /\\ { U , W } e. E )"
EXG = f"E. v e. {VG} {{ U , v }} e. E"
usgredgvdgt0 = dict(
    label="usgredgvdgt0", lean="SimpleGraph.Adj.degree__pos__left", module=FIN,
    text="An endpoint of an edge of a simple graph has positive degree.",
    dvlines=dvs(("v",), ("E", "G", "U", "W")),
    hyps=[HE],
    concl=f"|- ( {PW} -> 0 < {deg('U')} )",
    steps=[
        VI,
        ("g1", "usgrpredgv", "e vi",
         f"|- ( {PW} -> ( U e. {VG} /\\ W e. {VG} ) )"),
        ("g2", "simpld", "g1"),
        ("g3", "simprd", "g1"),
        ("g4", "simpr", "", f"|- ( {PW} -> {{ U , W }} e. E )"),
        ("c1", "preq2", "", "|- ( v = W -> { U , v } = { U , W } )"),
        ("c2", "eleq1d", "c1",
         "|- ( v = W -> ( { U , v } e. E <-> { U , W } e. E ) )"),
        ("g5", "rspcev", "c2",
         f"|- ( ( W e. {VG} /\\ {{ U , W }} e. E ) -> {EXG} )"),
        ("g6", "syl2anc", "g3 g4 g5"),
        ("g7", "simpl", "", f"|- ( {PW} -> G e. USGraph )"),
        ("g8", "usgrvdgt0", "vi e",
         f"|- ( ( G e. USGraph /\\ U e. {VG} ) -> "
         f"( 0 < {deg('U')} <-> {EXG} ) )"),
        ("g9", "syl2anc", "g7 g2 g8"),
        ("qed", "mpbird", "g6 g9"),
    ],
)

RU = "{ n e. V | { U , n } e. E }"
EU = "E! v e. V { U , v } e. E"
usgrvd1eu = dict(
    label="usgrvd1eu",
    lean="SimpleGraph.degree__eq__one__iff__existsUnique__adj", module=FIN,
    text="A vertex of a simple graph has degree one if and only if it is "
    "adjacent to exactly one vertex.",
    dvlines=dvs(("n", "v"), ("E", "G", "U", "V")),
    hyps=[HV, HE],
    concl=f"|- ( {PU} -> ( {deg('U')} = 1 <-> {EU} ) )",
    steps=[
        ("d1", "hashnbusgrvd", "v",
         f"|- ( {PU} -> {hs(nb('U'))} = {deg('U')} )"),
        ("d2", "eqeq1d", "d1",
         f"|- ( {PU} -> ( {hs(nb('U'))} = 1 <-> {deg('U')} = 1 ) )"),
        ("d3", "ovex", "", f"|- {nb('U')} e. _V"),
        ("d4", "euhash1", "",
         f"|- ( {nb('U')} e. _V -> ( {hs(nb('U'))} = 1 <-> "
         f"E! v v e. {nb('U')} ) )"),
        ("d5", "ax-mp", "d3 d4"),
        ("e1", "nbusgr", "v e", f"|- ( G e. USGraph -> {nb('U')} = {RU} )"),
        ("e2", "eleq2d", "e1",
         f"|- ( G e. USGraph -> ( v e. {nb('U')} <-> v e. {RU} ) )"),
        ("c1", "preq2", "", "|- ( n = v -> { U , n } = { U , v } )"),
        ("c2", "eleq1d", "c1",
         "|- ( n = v -> ( { U , n } e. E <-> { U , v } e. E ) )"),
        ("e3", "elrab", "c2",
         f"|- ( v e. {RU} <-> ( v e. V /\\ {{ U , v }} e. E ) )"),
        ("e4", "bitrdi", "e2 e3"),
        ("e5", "eubidv", "e4",
         f"|- ( G e. USGraph -> ( E! v v e. {nb('U')} <-> "
         f"E! v ( v e. V /\\ {{ U , v }} e. E ) ) )"),
        ("e6", "df-reu", "",
         f"|- ( {EU} <-> E! v ( v e. V /\\ {{ U , v }} e. E ) )"),
        ("e7", "bitr4di", "e5 e6"),
        ("e8", "adantr", "e7",
         f"|- ( {PU} -> ( E! v v e. {nb('U')} <-> {EU} ) )"),
        ("x1", "bitrid", "d5 e8"),
        ("qed", "bitr3d", "d2 x1"),
    ],
)

PF = "( G e. FinUSGraph /\\ U e. V )"
HVN = hs("V")
VM1 = f"( {HVN} - 1 )"
FINV = [
    ("y1", "simpl", "", f"|- ( {PF} -> G e. FinUSGraph )"),
    ("y2", "fusgrusgr", "", "|- ( G e. FinUSGraph -> G e. USGraph )"),
    ("y3", "syl", "y1 y2"),
    ("y4", "simpr", "", f"|- ( {PF} -> U e. V )"),
    ("y5", "hashnbusgrvd", "v",
     f"|- ( ( G e. USGraph /\\ U e. V ) -> {hs(nb('U'))} = {deg('U')} )"),
    ("y6", "syl2anc", "y3 y4 y5"),
    ("y7", "nbfusgrlevtxm1", "v", f"|- ( {PF} -> {hs(nb('U'))} <_ {VM1} )"),
    ("y8", "hashnbusgrnn0", "v", f"|- ( {PF} -> {hs(nb('U'))} e. NN0 )"),
    ("y9", "nn0red", "y8"),
    ("y10", "fusgrvtxfi", "v", "|- ( G e. FinUSGraph -> V e. Fin )"),
    ("y11", "syl", "y1 y10"),
    ("y12", "hashcl", "", f"|- ( V e. Fin -> {HVN} e. NN0 )"),
    ("y13", "syl", "y11 y12"),
    ("y14", "nn0red", "y13"),
    ("y15", "peano2rem", "", f"|- ( {HVN} e. RR -> {VM1} e. RR )"),
    ("y16", "syl", "y14 y15"),
]
fusgrvdltvtx = dict(
    label="fusgrvdltvtx", lean="SimpleGraph.degree__lt__card__verts",
    module=FIN,
    text="The degree of a vertex of a finite simple graph is less than the "
    "number of vertices.",
    hyps=[HV],
    concl=f"|- ( {PF} -> {deg('U')} < {HVN} )",
    steps=FINV + [
        ("z1", "ltm1d", "y14"),
        ("z2", "lelttrd", "y9 y16 y14 y7 z1"),
        ("qed", "eqbrtrrd", "y6 z2"),
    ],
)

fusgrvdltm1 = dict(
    label="fusgrvdltm1", lean="SimpleGraph.degree__lt__card__sub__one",
    module=FIN,
    text="A vertex of a finite simple graph has degree less than the number "
    "of vertices minus one if and only if it is not universal.  Compare "
    "~ usgruvtxvdb .",
    hyps=[HV],
    concl=f"|- ( {PF} -> ( {deg('U')} < {VM1} <-> "
    "-. U e. ( UnivVtx ` G ) ) )",
    steps=FINV + [
        ("z1", "eqbrtrrd", "y6 y7"),
        ("z2", "eqeltrrd", "y6 y8"),
        ("z3", "nn0red", "z2"),
        ("z4", "leltned", "z3 y16 z1"),
        ("z5", "usgruvtxvdb", "v",
         f"|- ( {PF} -> ( U e. ( UnivVtx ` G ) <-> {deg('U')} = {VM1} ) )"),
        ("z6", "necon3bbid", "z5"),
        ("z7", "necom", "",
         f"|- ( {deg('U')} =/= {VM1} <-> {VM1} =/= {deg('U')} )"),
        ("z8", "bitrdi", "z6 z7"),
        ("qed", "bitr4d", "z4 z8"),
    ],
)

RE = "{ e e. E | U e. e }"
usgrvdleedg = dict(
    label="usgrvdleedg", lean="SimpleGraph.degree__le__card__edgeFinset",
    module=FIN,
    text="The degree of a vertex of a simple graph is at most the number of "
    "edges.",
    dvlines=dvs(("e",), ("E", "G", "U", "V")),
    hyps=[HV, HE],
    concl=f"|- ( {PU} -> {deg('U')} <_ {hs('E')} )",
    steps=[
        ("k1", "eqid", "", "|- ( VtxDeg ` G ) = ( VtxDeg ` G )"),
        ("k2", "vtxdusgrfvedg", "v e k1",
         f"|- ( {PU} -> {deg('U')} = {hs(RE)} )"),
        ("k3", "fvexi", "e"),
        ("k4", "ssrab2", "", f"|- {RE} C_ E"),
        ("k5", "hashss", "",
         f"|- ( ( E e. _V /\\ {RE} C_ E ) -> {hs(RE)} <_ {hs('E')} )"),
        ("k6", "mp2an", "k3 k4 k5"),
        ("k7", "a1i", "k6", f"|- ( {PU} -> {hs(RE)} <_ {hs('E')} )"),
        ("qed", "eqbrtrd", "k2 k7"),
    ],
)


def cnle(label, lean, side):
    """Builds the bound of the common neighbors by one degree."""
    x = "U" if side == 1 else "W"
    p = f"( G e. USGraph /\\ {x} e. V )"
    return dict(
        label=label, lean=lean, module=FIN,
        text="The number of common neighbors of two vertices of a simple "
        f"graph is at most the degree of the {'first' if side == 1 else 'second'}"
        " vertex.",
        hyps=[HV],
        concl=f"|- ( {p} -> {hs(CN)} <_ {deg(x)} )",
        steps=[
            ("m1", "ovex", "", f"|- {nb(x)} e. _V"),
            ("m2", "inss1" if side == 1 else "inss2", "",
             f"|- {CN} C_ {nb(x)}"),
            ("m3", "hashss", "",
             f"|- ( ( {nb(x)} e. _V /\\ {CN} C_ {nb(x)} ) -> "
             f"{hs(CN)} <_ {hs(nb(x))} )"),
            ("m4", "mp2an", "m1 m2 m3"),
            ("m5", "a1i", "m4", f"|- ( {p} -> {hs(CN)} <_ {hs(nb(x))} )"),
            ("m6", "hashnbusgrvd", "v",
             f"|- ( {p} -> {hs(nb(x))} = {deg(x)} )"),
            ("qed", "breqtrd", "m5 m6"),
        ],
    )


hashnbusgrinle1 = cnle(
    "hashnbusgrinle1", "SimpleGraph.card__commonNeighbors__le__degree__left", 1)
hashnbusgrinle2 = cnle(
    "hashnbusgrinle2", "SimpleGraph.card__commonNeighbors__le__degree__right",
    2)

hashnbfusgrinlt = dict(
    label="hashnbfusgrinlt",
    lean="SimpleGraph.card__commonNeighbors__lt__card__verts", module=FIN,
    text="The number of common neighbors of two vertices of a finite simple "
    "graph is less than the number of vertices.",
    hyps=[HV],
    concl=f"|- ( {PF} -> {hs(CN)} < {HVN} )",
    steps=[
        ("n1", "simpl", "", f"|- ( {PF} -> G e. FinUSGraph )"),
        ("n2", "fusgrusgr", "", "|- ( G e. FinUSGraph -> G e. USGraph )"),
        ("n3", "syl", "n1 n2"),
        ("n4", "simpr", "", f"|- ( {PF} -> U e. V )"),
        ("n5", "hashnbusgrinle1", "v",
         f"|- ( ( G e. USGraph /\\ U e. V ) -> {hs(CN)} <_ {deg('U')} )"),
        ("n6", "syl2anc", "n3 n4 n5"),
        ("n7", "fusgrvdltvtx", "v", f"|- ( {PF} -> {deg('U')} < {HVN} )"),
        ("n8", "ovex", "", f"|- {nb('U')} e. _V"),
        ("n9", "inex1", "n8", f"|- {CN} e. _V"),
        ("n10", "hashxrcl", "",
         f"|- ( {CN} e. _V -> {hs(CN)} e. RR* )"),
        ("n11", "ax-mp", "n9 n10"),
        ("n12", "a1i", "n11", f"|- ( {PF} -> {hs(CN)} e. RR* )"),
        ("n13", "vtxdgelxnn0", "v",
         f"|- ( U e. V -> {deg('U')} e. NN0* )"),
        ("n14", "syl", "n4 n13"),
        ("n15a", "xnn0xr", "", f"|- ( {deg('U')} e. NN0* -> {deg('U')} e. RR* )"),
        ("n15", "syl", "n14 n15a"),
        ("n16", "fusgrvtxfi", "v", "|- ( G e. FinUSGraph -> V e. Fin )"),
        ("n17", "syl", "n1 n16"),
        ("n18", "hashxrcl", "", f"|- ( V e. Fin -> {HVN} e. RR* )"),
        ("n19", "syl", "n17 n18"),
        ("qed", "xrlelttrd", "n12 n15 n19 n6 n7"),
    ],
)

PA = "( G e. FinUSGraph /\\ { U , W } e. E )"
hashnbfusgrinltvd = dict(
    label="hashnbfusgrinltvd",
    lean="SimpleGraph.Adj.card__commonNeighbors__lt__degree", module=FIN,
    text="The number of common neighbors of two adjacent vertices of a finite "
    "simple graph is less than the degree of each of them.",
    hyps=[HE],
    concl=f"|- ( {PA} -> {hs(CN)} < {deg('U')} )",
    steps=[
        VI,
        ("p1", "simpl", "", f"|- ( {PA} -> G e. FinUSGraph )"),
        ("p2a", "fusgrusgr", "", "|- ( G e. FinUSGraph -> G e. USGraph )"),
        ("p2", "syl", "p1 p2a"),
        ("p3", "simpr", "", f"|- ( {PA} -> {{ U , W }} e. E )"),
        ("p4", "usgrpredgv", "e vi",
         f"|- ( ( G e. USGraph /\\ {{ U , W }} e. E ) -> "
         f"( U e. {VG} /\\ W e. {VG} ) )"),
        ("p5", "syl2anc", "p2 p3 p4"),
        ("p6", "simpld", "p5"),
        ("p7", "nbfiusgrfi", "",
         f"|- ( ( G e. FinUSGraph /\\ U e. {VG} ) -> {nb('U')} e. Fin )"),
        ("p8", "syl2anc", "p1 p6 p7"),
        ("p9", "inss1", "", f"|- {CN} C_ {nb('U')}"),
        ("p10", "nbusgreledg", "e",
         f"|- ( G e. USGraph -> ( W e. {nb('U')} <-> {{ W , U }} e. E ) )"),
        ("p11", "syl", "p2 p10"),
        ("p12a", "prcom", "", "|- { U , W } = { W , U }"),
        ("p12", "eleq1i", "p12a",
         "|- ( { U , W } e. E <-> { W , U } e. E )"),
        ("p13", "sylib", "p3 p12"),
        ("p14", "mpbird", "p13 p11"),
        ("p15a", "nbgrinnself2", "", f"|- W e/ {CN}"),
        ("p15", "neli", "p15a"),
        ("p16", "ssnelpss", "",
         f"|- ( {CN} C_ {nb('U')} -> ( ( W e. {nb('U')} /\\ -. W e. {CN} ) "
         f"-> {CN} C. {nb('U')} ) )"),
        ("p17", "ax-mp", "p9 p16"),
        ("p18", "a1i", "p15", f"|- ( {PA} -> -. W e. {CN} )"),
        ("p19", "syl2anc", "p14 p18 p17"),
        ("p20", "hashpss", "",
         f"|- ( ( {nb('U')} e. Fin /\\ {CN} C. {nb('U')} ) -> "
         f"{hs(CN)} < {hs(nb('U'))} )"),
        ("p21", "syl2anc", "p8 p19 p20"),
        ("p22", "hashnbusgrvd", "vi",
         f"|- ( ( G e. USGraph /\\ U e. {VG} ) -> "
         f"{hs(nb('U'))} = {deg('U')} )"),
        ("p23", "syl2anc", "p2 p6 p22"),
        ("qed", "breqtrd", "p21 p23"),
    ],
)


def cnnself(label, lean, side):
    """Builds the fact that a vertex is not its own common neighbor."""
    x = "U" if side == 1 else "W"
    return dict(
        label=label, lean=lean, module=BASIC,
        text=f"The {'first' if side == 1 else 'second'} of two vertices is not "
        "a common neighbor of them.",
        hyps=[],
        concl=f"|- {x} e/ {CN}",
        steps=[
            ("q1", "nbgrnself2", "", f"|- {x} e/ {nb(x)}"),
            ("q2", "neli", "q1"),
            ("q3", "elinel1" if side == 1 else "elinel2", "",
             f"|- ( {x} e. {CN} -> {x} e. {nb(x)} )"),
            ("q4", "mto", "q2 q3"),
            ("qed", "nelir", "q4"),
        ],
    )


nbgrinnself1 = cnnself(
    "nbgrinnself1", "SimpleGraph.notMem__commonNeighbors__left", 1)
nbgrinnself2 = cnnself(
    "nbgrinnself2", "SimpleGraph.notMem__commonNeighbors__right", 2)

NKL = "( ( G NeighbVtx K ) i^i ( G NeighbVtx L ) )"
nbusgrinel = dict(
    label="nbusgrinel", lean="SimpleGraph.mem__commonNeighbors", module=BASIC,
    text="A vertex is a common neighbor of two vertices of a simple graph, "
    "that is, it lies in both neighborhoods (Mathlib defines "
    "SimpleGraph.commonNeighbors as their intersection), if and only if it "
    "is adjacent to both.",
    hyps=[HE],
    concl=f"|- ( G e. USGraph -> ( N e. {NKL} <-> "
    "( { K , N } e. E /\\ { L , N } e. E ) ) )",
    steps=[
        ("r1", "elin", "",
         f"|- ( N e. {NKL} <-> ( N e. {nb('K')} /\\ N e. {nb('L')} ) )"),
        ("r2", "nbusgreledg", "e",
         f"|- ( G e. USGraph -> ( N e. {nb('K')} <-> {{ N , K }} e. E ) )"),
        ("r3", "prcom", "", "|- { N , K } = { K , N }"),
        ("r4", "eleq1i", "r3", "|- ( { N , K } e. E <-> { K , N } e. E )"),
        ("r5", "bitrdi", "r2 r4"),
        ("r6", "nbusgreledg", "e",
         f"|- ( G e. USGraph -> ( N e. {nb('L')} <-> {{ N , L }} e. E ) )"),
        ("r7", "prcom", "", "|- { N , L } = { L , N }"),
        ("r8", "eleq1i", "r7", "|- ( { N , L } e. E <-> { L , N } e. E )"),
        ("r9", "bitrdi", "r6 r8"),
        ("r10", "anbi12d", "r5 r9"),
        ("qed", "bitrid", "r1 r10"),
    ],
)

P3 = "( G e. ComplGraph /\\ U e. V /\\ W e. V )"
DUW = "( V \\ { U , W } )"
DIN = "( ( V \\ { U } ) i^i ( V \\ { W } ) )"
nbcplgrin = dict(
    label="nbcplgrin", lean="SimpleGraph.commonNeighbors__top__eq",
    module=BASIC,
    text="The common neighbors of two vertices of a complete graph are the "
    "other vertices.",
    hyps=[HV],
    concl=f"|- ( {P3} -> {CN} = {DUW} )",
    steps=[
        ("t1", "3simpa", "", f"|- ( {P3} -> ( G e. ComplGraph /\\ U e. V ) )"),
        ("t2", "nbcplgr", "v",
         f"|- ( ( G e. ComplGraph /\\ U e. V ) -> {nb('U')} = ( V \\ {{ U }} ) )"),
        ("t3", "syl", "t1 t2"),
        ("t4", "3simpb", "", f"|- ( {P3} -> ( G e. ComplGraph /\\ W e. V ) )"),
        ("t5", "nbcplgr", "v",
         f"|- ( ( G e. ComplGraph /\\ W e. V ) -> {nb('W')} = ( V \\ {{ W }} ) )"),
        ("t6", "syl", "t4 t5"),
        ("t7", "ineq12d", "t3 t6"),
        ("t8", "df-pr", "", "|- { U , W } = ( { U } u. { W } )"),
        ("t9", "difeq2i", "t8",
         f"|- {DUW} = ( V \\ ( {{ U }} u. {{ W }} ) )"),
        ("t10", "difundi", "",
         f"|- ( V \\ ( {{ U }} u. {{ W }} ) ) = {DIN}"),
        ("t11", "eqtri", "t9 t10"),
        ("qed", "eqtr4di", "t7 t11"),
    ],
)

P4 = "( G e. ComplGraph /\\ V e. Fin /\\ ( U e. V /\\ W e. V /\\ U =/= W ) )"
hashnbcplgrin = dict(
    label="hashnbcplgrin", lean="SimpleGraph.card__commonNeighbors__top",
    module=FIN,
    text="Two different vertices of a finite complete graph have two fewer "
    "common neighbors than there are vertices.",
    hyps=[HV],
    concl=f"|- ( {P4} -> {hs(CN)} = ( {HVN} - 2 ) )",
    steps=[
        ("u1", "simp1", "", f"|- ( {P4} -> G e. ComplGraph )"),
        ("u2", "simp31", "", f"|- ( {P4} -> U e. V )"),
        ("u3", "simp32", "", f"|- ( {P4} -> W e. V )"),
        ("u4a", "nbcplgrin", "v", f"|- ( {P3} -> {CN} = {DUW} )"),
        ("u4", "syl3anc", "u1 u2 u3 u4a"),
        ("u5", "fveq2d", "u4", f"|- ( {P4} -> {hs(CN)} = {hs(DUW)} )"),
        ("u6", "simp2", "", f"|- ( {P4} -> V e. Fin )"),
        ("u7", "simp3", "", f"|- ( {P4} -> ( U e. V /\\ W e. V /\\ U =/= W ) )"),
        ("u8a", "hashdifpr", "",
         f"|- ( ( V e. Fin /\\ ( U e. V /\\ W e. V /\\ U =/= W ) ) -> "
         f"{hs(DUW)} = ( {HVN} - 2 ) )"),
        ("u8", "syl2anc", "u6 u7 u8a"),
        ("qed", "eqtrd", "u5 u8"),
    ],
)

EAB = "E. a e. V E. b e. V { a , b } e. E"
QC = "( G e. USGraph /\\ c e. E )"
ABC = "( a =/= b /\\ c = { a , b } )"
usgredgn0 = dict(
    label="usgredgn0", lean="SimpleGraph.ne__bot__iff__exists__adj",
    module=BASIC,
    text="A simple graph has an edge if and only if two of its vertices are "
    "adjacent.",
    dvlines=dvs(("a", "b", "c"), ("E", "G", "V")),
    hyps=[HV, HE],
    concl=f"|- ( G e. USGraph -> ( E =/= (/) <-> {EAB} ) )",
    steps=[
        ("w1", "simpr", "", f"|- ( {QC} -> c e. E )"),
        ("w2", "eleq1", "",
         "|- ( c = { a , b } -> ( c e. E <-> { a , b } e. E ) )"),
        ("w3", "biimpcd", "w2"),
        ("w4", "syl", "w1 w3"),
        ("w5", "adantld", "w4",
         f"|- ( {QC} -> ( {ABC} -> {{ a , b }} e. E ) )"),
        ("w6", "reximdv", "w5",
         f"|- ( {QC} -> ( E. b e. V {ABC} -> E. b e. V {{ a , b }} e. E ) )"),
        ("w7", "reximdv", "w6",
         f"|- ( {QC} -> ( E. a e. V E. b e. V {ABC} -> {EAB} ) )"),
        ("w8", "usgredg", "v e", f"|- ( {QC} -> E. a e. V E. b e. V {ABC} )"),
        ("w9", "mpd", "w8 w7"),
        ("w10", "ex", "w9"),
        ("w11", "exlimdv", "w10",
         f"|- ( G e. USGraph -> ( E. c c e. E -> {EAB} ) )"),
        ("w12", "n0", "", "|- ( E =/= (/) <-> E. c c e. E )"),
        ("w13", "biimtrid", "w12 w11"),
        ("x1", "ne0i", "", "|- ( { a , b } e. E -> E =/= (/) )"),
        ("x2", "a1i", "x1",
         "|- ( ( a e. V /\\ b e. V ) -> ( { a , b } e. E -> E =/= (/) ) )"),
        ("x3", "rexlimivv", "x2"),
        ("x4", "a1i", "x3",
         f"|- ( G e. USGraph -> ( {EAB} -> E =/= (/) ) )"),
        ("qed", "impbid", "w13 x4"),
    ],
)

ODD = "-. 2 || ( D ` v )"
ODU = "-. 2 || ( D ` U )"
S = f"{{ v e. V | {ODD} }}"
T = f"{{ v e. V | ( v =/= U /\\ {ODD} ) }}"
PO = f"( G e. FinUSGraph /\\ U e. V /\\ {ODU} )"
HS = hs(S)
SM1 = f"( {HS} - 1 )"
fusgrvtxdgodd = dict(
    label="fusgrvtxdgodd",
    lean="SimpleGraph.odd__card__odd__degree__vertices__ne", module=DSUM,
    text="If a vertex of a finite simple graph has odd degree, then the "
    "number of other vertices of odd degree is odd.",
    dvlines=dvs(("v",), ("D", "G", "U", "V")),
    hyps=[HV, HD],
    concl=f"|- ( {PO} -> -. 2 || {hs(T)} )",
    steps=[
        ("z1", "difrab", "",
         f"|- ( {S} \\ {{ v e. V | v = U }} ) = "
         f"{{ v e. V | ( {ODD} /\\ -. v = U ) }}"),
        ("z2a", "df-ne", "", "|- ( v =/= U <-> -. v = U )"),
        ("z2b", "ancom", "",
         f"|- ( ( {ODD} /\\ -. v = U ) <-> ( -. v = U /\\ {ODD} ) )"),
        ("z2c", "anbi1i", "z2a",
         f"|- ( ( v =/= U /\\ {ODD} ) <-> ( -. v = U /\\ {ODD} ) )"),
        ("z2d", "bitr4i", "z2b z2c"),
        ("z2", "rabbii", "z2d",
         f"|- {{ v e. V | ( {ODD} /\\ -. v = U ) }} = {T}"),
        ("z3", "eqtri", "z1 z2"),
        ("z4", "rabsn", "",
         "|- ( U e. V -> { v e. V | v = U } = { U } )"),
        ("z5", "simp2", "", f"|- ( {PO} -> U e. V )"),
        ("z6", "syl", "z5 z4"),
        ("z7", "difeq2d", "z6",
         f"|- ( {PO} -> ( {S} \\ {{ v e. V | v = U }} ) = "
         f"( {S} \\ {{ U }} ) )"),
        ("z8", "eqtr3id", "z3 z7"),
        ("z9", "fveq2d", "z8",
         f"|- ( {PO} -> {hs(T)} = {hs(f'( {S} \\ {{ U }} )')} )"),
        ("z10", "simp1", "", f"|- ( {PO} -> G e. FinUSGraph )"),
        ("z10a", "fusgrvtxfi", "v", "|- ( G e. FinUSGraph -> V e. Fin )"),
        ("z10b", "syl", "z10 z10a"),
        ("z10c", "rabfi", "", f"|- ( V e. Fin -> {S} e. Fin )"),
        ("z10d", "syl", "z10b z10c"),
        ("c1", "fveq2", "", "|- ( v = U -> ( D ` v ) = ( D ` U ) )"),
        ("c2", "breq2d", "c1",
         "|- ( v = U -> ( 2 || ( D ` v ) <-> 2 || ( D ` U ) ) )"),
        ("c3", "notbid", "c2"),
        ("z11", "elrab", "c3", f"|- ( U e. {S} <-> ( U e. V /\\ {ODU} ) )"),
        ("z12", "simp3", "", f"|- ( {PO} -> {ODU} )"),
        ("z13", "jca", "z5 z12"),
        ("z14", "sylibr", "z13 z11"),
        ("z15a", "hashdifsn", "",
         f"|- ( ( {S} e. Fin /\\ U e. {S} ) -> "
         f"{hs(f'( {S} \\ {{ U }} )')} = {SM1} )"),
        ("z15", "syl2anc", "z10d z14 z15a"),
        ("z16", "eqtrd", "z9 z15"),
        ("ie", "eqid", "", "|- ( iEdg ` G ) = ( iEdg ` G )"),
        ("z17a", "fusgrvtxdgonume", "v ie d",
         f"|- ( G e. FinUSGraph -> 2 || {HS} )"),
        ("z17", "syl", "z10 z17a"),
        ("z18a", "hashcl", "", f"|- ( {S} e. Fin -> {HS} e. NN0 )"),
        ("z18b", "syl", "z10d z18a"),
        ("z18c", "nn0z", "", f"|- ( {HS} e. NN0 -> {HS} e. ZZ )"),
        ("z18", "syl", "z18b z18c"),
        ("z19a", "peano2zm", "", f"|- ( {HS} e. ZZ -> {SM1} e. ZZ )"),
        ("z19", "syl", "z18 z19a"),
        ("z20a", "oddp1even", "",
         f"|- ( {SM1} e. ZZ -> ( -. 2 || {SM1} <-> "
         f"2 || ( {SM1} + 1 ) ) )"),
        ("z20", "syl", "z19 z20a"),
        ("z21a", "zcnd", "z18"),
        ("z21b", "npcan1", "", f"|- ( {HS} e. CC -> ( {SM1} + 1 ) = {HS} )"),
        ("z21", "syl", "z21a z21b"),
        ("z22", "breq2d", "z21",
         f"|- ( {PO} -> ( 2 || ( {SM1} + 1 ) <-> 2 || {HS} ) )"),
        ("z23", "bitrd", "z20 z22"),
        ("z24", "mpbird", "z17 z23"),
        ("z25", "breq2d", "z16",
         f"|- ( {PO} -> ( 2 || {hs(T)} <-> 2 || {SM1} ) )"),
        ("qed", "mtbird", "z24 z25"),
    ],
)

fusgrvtxdgoddex = dict(
    label="fusgrvtxdgoddex",
    lean="SimpleGraph.exists__ne__odd__degree__of__exists__odd__degree",
    module=DSUM,
    text="If a vertex of a finite simple graph has odd degree, then some "
    "other vertex has odd degree.",
    dvlines=dvs(("v",), ("D", "G", "U", "V")),
    hyps=[HV, HD],
    concl=f"|- ( {PO} -> E. v e. V ( v =/= U /\\ {ODD} ) )",
    steps=[
        ("a1", "fusgrvtxdgodd", "v d", f"|- ( {PO} -> -. 2 || {hs(T)} )"),
        ("a2a", "fveq2", "", f"|- ( {T} = (/) -> {hs(T)} = ( # ` (/) ) )"),
        ("a2b", "hash0", "", "|- ( # ` (/) ) = 0"),
        ("a2c", "eqtrdi", "a2a a2b"),
        ("a2d", "breq2d", "a2c",
         f"|- ( {T} = (/) -> ( 2 || {hs(T)} <-> 2 || 0 ) )"),
        ("a2e", "z0even", "", "|- 2 || 0"),
        ("a2", "mpbiri", "a2e a2d"),
        ("a3", "necon3bi", "a2"),
        ("a4", "syl", "a1 a3"),
        ("a5", "rabn0", "",
         f"|- ( {T} =/= (/) <-> E. v e. V ( v =/= U /\\ {ODD} ) )"),
        ("qed", "sylib", "a4 a5"),
    ],
)

ALL = [
    usgrpredgb, usgredgn0, nbusgrn0, nbgrnevtx, nbusgrinel, nbgrinnself1,
    nbgrinnself2, nbcplgrin, hashnbcplgrin, usgrvd0nedgb, usgrvdgt0,
    usgredgvdgt0, usgrvd1eu, fusgrvdltvtx, fusgrvdltm1, usgrvdleedg,
    hashnbusgrinle1, hashnbusgrinle2, hashnbfusgrinlt, hashnbfusgrinltvd,
    fusgrvtxdgodd, fusgrvtxdgoddex,
]
