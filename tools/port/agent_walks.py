"""Simple graphs: reachability, walks, trails, paths and subgraphs."""
AUTHOR = "opus"
BASIC = "Mathlib.Combinatorics.SimpleGraph.Basic"
CONN = "Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected"
PATHS = "Mathlib.Combinatorics.SimpleGraph.Paths"
SUB = "Mathlib.Combinatorics.SimpleGraph.Subgraph"
HV = ("v", "|- V = ( Vtx ` G )")
HE = ("e", "|- E = ( Edg ` G )")
VG = "( Vtx ` G )"
EG = "( Edg ` G )"
IG = "( iEdg ` G )"
VI = ("vi", "eqid", "", f"|- {VG} = {VG}")
EI = ("ei", "eqid", "", f"|- {EG} = {EG}")
II = ("ii", "eqid", "", f"|- {IG} = {IG}")


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


def won(a, b, g="G"):
    """Returns the WalksOn operation between two vertices."""
    return f"( {a} ( WalksOn ` {g} ) {b} )"


def reach(a, b, g="G"):
    """Returns the statement that there is a walk from one vertex to another."""
    return f"E. f E. p f {won(a, b, g)} p"


def pth2wlk(pre, a, b):
    """Returns steps turning an existence of paths into one of walks."""
    return [
        (f"{pre}1", "pthontrlon", "",
         f"|- ( f ( {a} ( PathsOn ` G ) {b} ) p -> "
         f"f ( {a} ( TrailsOn ` G ) {b} ) p )"),
        (f"{pre}2", "trlsonwlkon", "",
         f"|- ( f ( {a} ( TrailsOn ` G ) {b} ) p -> f {won(a, b)} p )"),
        (f"{pre}3", "syl", f"{pre}1 {pre}2"),
        (f"{pre}4", "2eximi", f"{pre}3",
         f"|- ( E. f E. p f ( {a} ( PathsOn ` G ) {b} ) p -> {reach(a, b)} )"),
    ]


wlkonv0 = dict(
    label="0wlkonv", lean="SimpleGraph.Reachable.refl", module=CONN,
    text="Every vertex can be reached from itself by a walk.  Walk version "
    "of ~ 0pthonv .",
    dvlines=dvs(("f", "p"), ("G", "N")) + ["$d f p $."],
    hyps=[HV],
    concl=f"|- ( N e. V -> {reach('N', 'N')} )",
    steps=[
        ("a1", "0pthonv", "v",
         "|- ( N e. V -> E. f E. p f ( N ( PathsOn ` G ) N ) p )"),
    ] + pth2wlk("b", "N", "N") + [
        ("qed", "syl", "a1 b4"),
    ],
)

H = f"F {won('A', 'B')} P"
RF = "( reverse ` F )"
RP = "( reverse ` P )"
W = "F ( Walks ` G ) P"
NF = "( # ` F )"
NP = "( # ` P )"
revwlkon = dict(
    label="revwlkon", lean=None, module=CONN,
    text="The reverse of a walk from ` A ` to ` B ` is a walk from ` B ` to "
    "` A ` .  This is the endpoint form of ~ revwlk , the typing of the "
    "construction SimpleGraph.Walk.reverse in Mathlib.",
    hyps=[],
    concl=f"|- ( {H} -> {RF} {won('B', 'A')} {RP} )",
    steps=[
        VI, II,
        ("s1", "wlkonprop", "vi",
         f"|- ( {H} -> ( ( G e. _V /\\ A e. {VG} /\\ B e. {VG} ) /\\ "
         f"( F e. _V /\\ P e. _V ) /\\ ( {W} /\\ ( P ` 0 ) = A /\\ "
         f"( P ` {NF} ) = B ) ) )"),
        ("s2", "simp3d", "s1"),
        ("s3", "simp1d", "s2"),
        ("s4", "simp2d", "s2"),
        ("s5", "simp3d", "s2"),
        ("r1", "revwlk", "", f"|- ( {W} -> {RF} ( Walks ` G ) {RP} )"),
        ("s6", "syl", "s3 r1"),
        ("r2", "wlkonwlk", "",
         f"|- ( {RF} ( Walks ` G ) {RP} -> {RF} ( ( {RP} ` 0 ) "
         f"( WalksOn ` G ) ( {RP} ` ( # ` {RF} ) ) ) {RP} )"),
        ("s7", "syl", "s6 r2"),
        ("w1", "wlkpwrd", "vi", f"|- ( {W} -> P e. Word {VG} )"),
        ("s8", "syl", "s3 w1"),
        ("w2", "wlklenvp1", "", f"|- ( {W} -> {NP} = ( {NF} + 1 ) )"),
        ("s9", "syl", "s3 w2"),
        ("w3", "wlkcl", "", f"|- ( {W} -> {NF} e. NN0 )"),
        ("s10", "syl", "s3 w3"),
        ("s11", "nn0p1nn", "", f"|- ( {NF} e. NN0 -> ( {NF} + 1 ) e. NN )"),
        ("s12", "syl", "s10 s11"),
        ("s13", "eqeltrd", "s9 s12"),
        ("s14", "lbfzo0", "", f"|- ( 0 e. ( 0 ..^ {NP} ) <-> {NP} e. NN )"),
        ("s15", "sylibr", "s13 s14"),
        ("s16", "revfv", "",
         f"|- ( ( P e. Word {VG} /\\ 0 e. ( 0 ..^ {NP} ) ) -> "
         f"( {RP} ` 0 ) = ( P ` ( ( {NP} - 1 ) - 0 ) ) )"),
        ("s17", "syl2anc", "s8 s15 s16"),
        ("s18", "oveq1d", "s9",
         f"|- ( {H} -> ( {NP} - 1 ) = ( ( {NF} + 1 ) - 1 ) )"),
        ("s19", "nn0cnd", "s10"),
        ("c1", "pncan1", "",
         f"|- ( {NF} e. CC -> ( ( {NF} + 1 ) - 1 ) = {NF} )"),
        ("s20", "syl", "s19 c1"),
        ("s21", "eqtrd", "s18 s20"),
        ("s22", "oveq1d", "s21",
         f"|- ( {H} -> ( ( {NP} - 1 ) - 0 ) = ( {NF} - 0 ) )"),
        ("c2", "subid1", "", f"|- ( {NF} e. CC -> ( {NF} - 0 ) = {NF} )"),
        ("s23", "syl", "s19 c2"),
        ("s24", "eqtrd", "s22 s23"),
        ("s25", "fveq2d", "s24",
         f"|- ( {H} -> ( P ` ( ( {NP} - 1 ) - 0 ) ) = ( P ` {NF} ) )"),
        ("s26", "eqtrd", "s17 s25"),
        ("s27", "eqtrd", "s26 s5"),
        ("w4", "wlkf", "ii", f"|- ( {W} -> F e. Word dom {IG} )"),
        ("s28", "syl", "s3 w4"),
        ("s29", "revlen", "",
         f"|- ( F e. Word dom {IG} -> ( # ` {RF} ) = {NF} )"),
        ("s30", "syl", "s28 s29"),
        ("s31", "fveq2d", "s30",
         f"|- ( {H} -> ( {RP} ` ( # ` {RF} ) ) = ( {RP} ` {NF} ) )"),
        ("s32", "fzonn0p1", "",
         f"|- ( {NF} e. NN0 -> {NF} e. ( 0 ..^ ( {NF} + 1 ) ) )"),
        ("s33", "syl", "s10 s32"),
        ("s9b", "oveq2d", "s9",
         f"|- ( {H} -> ( 0 ..^ {NP} ) = ( 0 ..^ ( {NF} + 1 ) ) )"),
        ("s34", "eleqtrrd", "s33 s9b",
         f"|- ( {H} -> {NF} e. ( 0 ..^ {NP} ) )"),
        ("s35", "revfv", "",
         f"|- ( ( P e. Word {VG} /\\ {NF} e. ( 0 ..^ {NP} ) ) -> "
         f"( {RP} ` {NF} ) = ( P ` ( ( {NP} - 1 ) - {NF} ) ) )"),
        ("s36", "syl2anc", "s8 s34 s35"),
        ("s37", "oveq1d", "s21",
         f"|- ( {H} -> ( ( {NP} - 1 ) - {NF} ) = ( {NF} - {NF} ) )"),
        ("s38", "subidd", "s19", f"|- ( {H} -> ( {NF} - {NF} ) = 0 )"),
        ("s39", "eqtrd", "s37 s38"),
        ("s40", "fveq2d", "s39",
         f"|- ( {H} -> ( P ` ( ( {NP} - 1 ) - {NF} ) ) = ( P ` 0 ) )"),
        ("s41", "eqtrd", "s36 s40"),
        ("s42", "eqtrd", "s41 s4"),
        ("s43", "eqtrd", "s31 s42"),
        ("s44", "oveq12d", "s27 s43",
         f"|- ( {H} -> ( ( {RP} ` 0 ) ( WalksOn ` G ) "
         f"( {RP} ` ( # ` {RF} ) ) ) = {won('B', 'A')} )"),
        ("s45", "breqd", "s44",
         f"|- ( {H} -> ( {RF} ( ( {RP} ` 0 ) ( WalksOn ` G ) "
         f"( {RP} ` ( # ` {RF} ) ) ) {RP} <-> "
         f"{RF} {won('B', 'A')} {RP} ) )"),
        ("qed", "mpbid", "s7 s45"),
    ],
)

wlkonexsym = dict(
    label="wlkonexsym", lean="SimpleGraph.Reachable.symm", module=CONN,
    text="If there is a walk from ` A ` to ` B ` , then there is a walk from "
    "` B ` to ` A ` .  See ~ revwlkon .",
    dvlines=dvs(("f", "p", "g", "q"), ("A", "B", "G"))
    + ["$d f p g q $."],
    hyps=[],
    concl=f"|- ( {reach('A', 'B')} -> {reach('B', 'A')} )",
    steps=[
        ("b1", "revwlkon", "",
         f"|- ( f {won('A', 'B')} p -> ( reverse ` f ) {won('B', 'A')} "
         "( reverse ` p ) )"),
        ("b2", "fvex", "", "|- ( reverse ` f ) e. _V"),
        ("b3", "fvex", "", "|- ( reverse ` p ) e. _V"),
        ("b4", "breq12", "",
         f"|- ( ( g = ( reverse ` f ) /\\ q = ( reverse ` p ) ) -> "
         f"( g {won('B', 'A')} q <-> ( reverse ` f ) {won('B', 'A')} "
         "( reverse ` p ) ) )"),
        ("b5", "spc2ev", "b2 b3 b4",
         f"|- ( ( reverse ` f ) {won('B', 'A')} ( reverse ` p ) -> "
         f"E. g E. q g {won('B', 'A')} q )"),
        ("b6", "syl", "b1 b5"),
        ("b7", "exlimivv", "b6",
         f"|- ( {reach('A', 'B')} -> E. g E. q g {won('B', 'A')} q )"),
        ("b8", "breq12", "",
         f"|- ( ( g = f /\\ q = p ) -> ( g {won('B', 'A')} q <-> "
         f"f {won('B', 'A')} p ) )"),
        ("b9", "cbvex2vw", "b8",
         f"|- ( E. g E. q g {won('B', 'A')} q <-> {reach('B', 'A')} )"),
        ("qed", "sylib", "b7 b9"),
    ],
)

wlkonexcom = dict(
    label="wlkonexcom", lean="SimpleGraph.reachable__comm", module=CONN,
    text="There is a walk from ` A ` to ` B ` if and only if there is a walk "
    "from ` B ` to ` A ` .",
    dvlines=dvs(("f", "p"), ("A", "B", "G")) + ["$d f p $."],
    hyps=[],
    concl=f"|- ( {reach('A', 'B')} <-> {reach('B', 'A')} )",
    steps=[
        ("a1", "wlkonexsym", "",
         f"|- ( {reach('A', 'B')} -> {reach('B', 'A')} )"),
        ("a2", "wlkonexsym", "",
         f"|- ( {reach('B', 'A')} -> {reach('A', 'B')} )"),
        ("qed", "impbii", "a1 a2"),
    ],
)

PCON = "A. k e. V A. n e. V E. f E. p f ( k ( PathsOn ` G ) n ) p"
WCON = f"A. k e. V A. n e. V {reach('k', 'n')}"
conngrwlkon = dict(
    label="conngrwlkon", lean="SimpleGraph.Connected.preconnected",
    module=CONN,
    text="In a connected graph, any two vertices are joined by a walk.",
    dvlines=dvs(("f", "p", "k", "n"), ("G", "V")) + ["$d f p k n $."],
    hyps=[HV],
    concl=f"|- ( G e. ConnGraph -> {WCON} )",
    steps=[
        ("c1", "isconngr", "v",
         f"|- ( G e. ConnGraph -> ( G e. ConnGraph <-> {PCON} ) )"),
        ("c2", "ibi", "c1"),
    ] + pth2wlk("d", "k", "n") + [
        ("c3", "2ralimi", "d4", f"|- ( {PCON} -> {WCON} )"),
        ("qed", "syl", "c2 c3"),
    ],
)

U = "( UnivVtx ` G )"
C3 = f"( G e. UHGraph /\\ N e. {U} /\\ X e. V )"
D = f"( {C3} /\\ X =/= N )"
EX = f"E. e e. {EG} {{ N , X }} C_ e"
uvtxwlkon = dict(
    label="uvtxwlkon", lean="SimpleGraph.Reachable.of__isUniversal",
    module=CONN,
    text="Every vertex of a hypergraph can be reached by a walk from a "
    "universal vertex.",
    dvlines=dvs(("f", "p"), ("G", "N", "X", "V")) + ["$d f p $."]
    + dvs(("e",), ("G", "N", "X", "V", "f", "p")),
    hyps=[HV],
    concl=f"|- ( {C3} -> {reach('N', 'X')} )",
    steps=[
        EI,
        ("u0", "oveq2", "",
         f"|- ( X = N -> {won('N', 'X')} = {won('N', 'N')} )"),
        ("u1", "breqd", "u0",
         f"|- ( X = N -> ( f {won('N', 'X')} p <-> f {won('N', 'N')} p ) )"),
        ("u2", "2exbidv", "u1",
         f"|- ( X = N -> ( {reach('N', 'X')} <-> {reach('N', 'N')} ) )"),
        ("d1", "simpl1", "", f"|- ( {D} -> G e. UHGraph )"),
        ("d2", "simpl2", "", f"|- ( {D} -> N e. {U} )"),
        ("d3", "simpl3", "", f"|- ( {D} -> X e. V )"),
        ("d4", "simpr", "", f"|- ( {D} -> X =/= N )"),
        ("d5", "uvtxisvtx", "v", f"|- ( N e. {U} -> N e. V )"),
        ("d6", "syl", "d2 d5"),
        ("d7", "eldifsn", "",
         "|- ( X e. ( V \\ { N } ) <-> ( X e. V /\\ X =/= N ) )"),
        ("d8", "sylanbrc", "d3 d4 d7"),
        ("d9", "uvtxnbgr", "v",
         f"|- ( N e. {U} -> ( G NeighbVtx N ) = ( V \\ {{ N }} ) )"),
        ("d10", "syl", "d2 d9"),
        ("d11", "eleqtrrd", "d8 d10"),
        ("d12", "nbgrel", "v ei",
         f"|- ( X e. ( G NeighbVtx N ) <-> ( ( X e. V /\\ N e. V ) /\\ "
         f"X =/= N /\\ {EX} ) )"),
        ("d13", "sylib", "d11 d12"),
        ("d14", "simp3d", "d13"),
        ("d15", "1pthon2v", "v ei",
         f"|- ( ( G e. UHGraph /\\ ( N e. V /\\ X e. V ) /\\ {EX} ) -> "
         "E. f E. p f ( N ( PathsOn ` G ) X ) p )"),
        ("d16", "jca", "d6 d3"),
        ("d17", "syl3anc", "d1 d16 d14 d15"),
    ] + pth2wlk("g", "N", "X") + [
        ("d18", "syl", "d17 g4"),
        ("e1", "simp2", "", f"|- ( {C3} -> N e. {U} )"),
        ("e2", "syl", "e1 d5"),
        ("e3", "0wlkonv", "v", f"|- ( N e. V -> {reach('N', 'N')} )"),
        ("e4", "syl", "e2 e3"),
        ("qed", "pm2.61ne", "u2 d18 e4"),
    ],
)

C2 = "( G e. USGraph /\\ { A , B } e. E )"
usgredgwlkon = dict(
    label="usgredgwlkon", lean="SimpleGraph.Adj.reachable", module=CONN,
    text="The endpoints of an edge of a simple graph are joined by a walk.",
    dvlines=dvs(("f", "p"), ("A", "B", "G")) + ["$d f p $."]
    + dvs(("e",), ("A", "B", "E", "G", "f", "p")),
    hyps=[HE],
    concl=f"|- ( {C2} -> {reach('A', 'B')} )",
    steps=[
        VI,
        ("g1", "usgrpredgv", "e vi",
         f"|- ( {C2} -> ( A e. {VG} /\\ B e. {VG} ) )"),
        ("g2", "simpl", "", f"|- ( {C2} -> G e. USGraph )"),
        ("g3", "usgruhgr", "", "|- ( G e. USGraph -> G e. UHGraph )"),
        ("g4", "syl", "g2 g3"),
        ("g5", "simpr", "", f"|- ( {C2} -> {{ A , B }} e. E )"),
        ("g6", "ssid", "", "|- { A , B } C_ { A , B }"),
        ("g7", "sseq2", "",
         "|- ( e = { A , B } -> ( { A , B } C_ e <-> "
         "{ A , B } C_ { A , B } ) )"),
        ("g8", "rspcev", "g7",
         "|- ( ( { A , B } e. E /\\ { A , B } C_ { A , B } ) -> "
         "E. e e. E { A , B } C_ e )"),
        ("g9", "sylancl", "g5 g6 g8"),
        ("g10", "1pthon2v", "vi e",
         f"|- ( ( G e. UHGraph /\\ ( A e. {VG} /\\ B e. {VG} ) /\\ "
         "E. e e. E { A , B } C_ e ) -> "
         "E. f E. p f ( A ( PathsOn ` G ) B ) p )"),
        ("g11", "syl3anc", "g4 g1 g9 g10"),
    ] + pth2wlk("h", "A", "B") + [
        ("qed", "syl", "g11 h4"),
    ],
)

HS = f"F {won('A', 'B', 'S')} P"
CS = f"( S SubGraph G /\\ {HS} )"
VS = "( Vtx ` S )"
subgrwlkon = dict(
    label="subgrwlkon", lean=None, module=CONN,
    text="A walk from ` A ` to ` B ` in a subgraph is also a walk from ` A ` "
    "to ` B ` in the graph.  Endpoint form of ~ subgrwlk , the typing of "
    "the construction SimpleGraph.Walk.mapLe in Mathlib.",
    hyps=[],
    concl=f"|- ( S SubGraph G -> ( {HS} -> {H} ) )",
    steps=[
        ("vs", "eqid", "", f"|- {VS} = {VS}"),
        ("h1", "simpr", "", f"|- ( {CS} -> {HS} )"),
        ("h2", "wlkonprop", "vs",
         f"|- ( {HS} -> ( ( S e. _V /\\ A e. {VS} /\\ B e. {VS} ) /\\ "
         f"( F e. _V /\\ P e. _V ) /\\ ( F ( Walks ` S ) P /\\ "
         f"( P ` 0 ) = A /\\ ( P ` {NF} ) = B ) ) )"),
        ("h3", "syl", "h1 h2"),
        ("h4", "simp3d", "h3"),
        ("h5", "simp1d", "h4"),
        ("h6", "simpl", "", f"|- ( {CS} -> S SubGraph G )"),
        ("h7", "subgrwlk", "",
         "|- ( S SubGraph G -> ( F ( Walks ` S ) P -> F ( Walks ` G ) P ) )"),
        ("h8", "sylc", "h6 h5 h7"),
        ("h9", "wlkonwlk", "",
         f"|- ( {W} -> F ( ( P ` 0 ) ( WalksOn ` G ) ( P ` {NF} ) ) P )"),
        ("h10", "syl", "h8 h9"),
        ("h11", "simp2d", "h4"),
        ("h12", "simp3d", "h4"),
        ("h13", "oveq12d", "h11 h12",
         f"|- ( {CS} -> ( ( P ` 0 ) ( WalksOn ` G ) ( P ` {NF} ) ) = "
         f"{won('A', 'B')} )"),
        ("h14", "breqd", "h13",
         f"|- ( {CS} -> ( F ( ( P ` 0 ) ( WalksOn ` G ) ( P ` {NF} ) ) P "
         f"<-> {H} ) )"),
        ("h15", "mpbid", "h10 h14"),
        ("qed", "ex", "h15"),
    ],
)

subgrwlkonex = dict(
    label="subgrwlkonex", lean="SimpleGraph.Reachable.mono", module=CONN,
    text="If a vertex can be reached from another one by a walk in a "
    "subgraph, it can also be reached in the graph.",
    dvlines=dvs(("f", "p"), ("A", "B", "G", "S")) + ["$d f p $."],
    hyps=[],
    concl=f"|- ( S SubGraph G -> ( {reach('A', 'B', 'S')} -> "
    f"{reach('A', 'B')} ) )",
    steps=[
        ("a1", "subgrwlkon", "",
         f"|- ( S SubGraph G -> ( f {won('A', 'B', 'S')} p -> "
         f"f {won('A', 'B')} p ) )"),
        ("qed", "2eximdv", "a1",
         f"|- ( S SubGraph G -> ( {reach('A', 'B', 'S')} -> "
         f"{reach('A', 'B')} ) )"),
    ],
)

CP = "( V e. Fin /\\ F ( SPaths ` G ) P )"
FZ = f"( 0 ... {NF} )"
spthhashvtx = dict(
    label="spthhashvtx", lean="SimpleGraph.Walk.IsPath.length__lt",
    module=PATHS,
    text="The length of a simple path in a graph with finitely many vertices "
    "is less than the number of vertices.  Compare ~ pthhashvtx .",
    hyps=[HV],
    concl=f"|- ( {CP} -> {NF} < ( # ` V ) )",
    steps=[
        ("p1", "simpr", "", f"|- ( {CP} -> F ( SPaths ` G ) P )"),
        ("p2", "isspth", "",
         "|- ( F ( SPaths ` G ) P <-> ( F ( Trails ` G ) P /\\ "
         "Fun `' P ) )"),
        ("p3", "sylib", "p1 p2"),
        ("p4", "simpld", "p3"),
        ("p5", "trliswlk", "", f"|- ( F ( Trails ` G ) P -> {W} )"),
        ("p6", "syl", "p4 p5"),
        ("p7", "wlkp", "v", f"|- ( {W} -> P : {FZ} --> V )"),
        ("p8", "syl", "p6 p7"),
        ("p9", "simprd", "p3"),
        ("p10", "df-f1", "",
         f"|- ( P : {FZ} -1-1-> V <-> ( P : {FZ} --> V /\\ Fun `' P ) )"),
        ("p11", "sylanbrc", "p8 p9 p10"),
        ("p12", "simpl", "", f"|- ( {CP} -> V e. Fin )"),
        ("p13", "f1domg", "",
         f"|- ( V e. Fin -> ( P : {FZ} -1-1-> V -> {FZ} ~<_ V ) )"),
        ("p14", "sylc", "p12 p11 p13"),
        ("p15", "fzfi", "", f"|- {FZ} e. Fin"),
        ("p16", "hashdom", "",
         f"|- ( ( {FZ} e. Fin /\\ V e. Fin ) -> ( ( # ` {FZ} ) <_ "
         f"( # ` V ) <-> {FZ} ~<_ V ) )"),
        ("p17", "sylancr", "p15 p12 p16"),
        ("p18", "mpbird", "p14 p17"),
        ("p19", "wlkcl", "", f"|- ( {W} -> {NF} e. NN0 )"),
        ("p20", "syl", "p6 p19"),
        ("p21", "hashfz0", "",
         f"|- ( {NF} e. NN0 -> ( # ` {FZ} ) = ( {NF} + 1 ) )"),
        ("p22", "syl", "p20 p21"),
        ("p23", "eqbrtrrd", "p22 p18"),
        ("p24", "nn0zd", "p20"),
        ("p25", "hashcl", "", "|- ( V e. Fin -> ( # ` V ) e. NN0 )"),
        ("p26", "syl", "p12 p25"),
        ("p27", "nn0zd", "p26"),
        ("p28", "zltp1le", "",
         f"|- ( ( {NF} e. ZZ /\\ ( # ` V ) e. ZZ ) -> ( {NF} < ( # ` V ) "
         f"<-> ( {NF} + 1 ) <_ ( # ` V ) ) )"),
        ("p29", "syl2anc", "p24 p27 p28"),
        ("qed", "mpbird", "p23 p29"),
    ],
)

T = "F ( Trails ` G ) P"
FZO = f"( 0 ..^ {NF} )"
trlhashle = dict(
    label="trlhashle", lean="SimpleGraph.Walk.IsTrail.length__le__encard__edgeSet",
    module=PATHS,
    text="The length of a trail is at most the number of edges of the "
    "graph, counted by their indices.",
    hyps=[("i", "|- I = ( iEdg ` G )")],
    concl=f"|- ( {T} -> {NF} <_ ( # ` dom I ) )",
    steps=[
        ("t1", "trlf1", "i", f"|- ( {T} -> F : {FZO} -1-1-> dom I )"),
        ("t2", "fvexi", "i", "|- I e. _V"),
        ("t3", "dmex", "t2", "|- dom I e. _V"),
        ("t4", "f1domg", "",
         f"|- ( dom I e. _V -> ( F : {FZO} -1-1-> dom I -> "
         f"{FZO} ~<_ dom I ) )"),
        ("t5", "ax-mp", "t3 t4"),
        ("t6", "syl", "t1 t5"),
        ("t7", "fzofi", "", f"|- {FZO} e. Fin"),
        ("t8", "hashdom", "",
         f"|- ( ( {FZO} e. Fin /\\ dom I e. _V ) -> ( ( # ` {FZO} ) <_ "
         f"( # ` dom I ) <-> {FZO} ~<_ dom I ) )"),
        ("t9", "mp2an", "t7 t3 t8"),
        ("t10", "sylibr", "t6 t9"),
        ("t11", "trliswlk", "", f"|- ( {T} -> {W} )"),
        ("t12", "wlkcl", "", f"|- ( {W} -> {NF} e. NN0 )"),
        ("t13", "syl", "t11 t12"),
        ("t14", "hashfzo0", "", f"|- ( {NF} e. NN0 -> ( # ` {FZO} ) = {NF} )"),
        ("t15", "syl", "t13 t14"),
        ("qed", "eqbrtrrd", "t15 t10"),
    ],
)

CT = f"( G e. USGraph /\\ {T} )"
usgrtrlhashedg = dict(
    label="usgrtrlhashedg",
    lean="SimpleGraph.Walk.IsTrail.length__le__card__edgeFinset", module=PATHS,
    text="The length of a trail in a simple graph is at most the number of "
    "edges.  Compare ~ trlhashle .",
    hyps=[HE],
    concl=f"|- ( {CT} -> {NF} <_ ( # ` E ) )",
    steps=[
        II,
        ("a1", "trlhashle", "ii", f"|- ( {T} -> {NF} <_ ( # ` dom {IG} ) )"),
        ("a2", "adantl", "a1", f"|- ( {CT} -> {NF} <_ ( # ` dom {IG} ) )"),
        ("a3", "usgrf1oedg", "ii e",
         f"|- ( G e. USGraph -> {IG} : dom {IG} -1-1-onto-> E )"),
        ("a4", "fvex", "", f"|- {IG} e. _V"),
        ("a5", "dmex", "a4", f"|- dom {IG} e. _V"),
        ("a6", "f1oeng", "",
         f"|- ( ( dom {IG} e. _V /\\ {IG} : dom {IG} -1-1-onto-> E ) -> "
         f"dom {IG} ~~ E )"),
        ("a7", "sylancr", "a5 a3 a6"),
        ("a8", "hasheni", "",
         f"|- ( dom {IG} ~~ E -> ( # ` dom {IG} ) = ( # ` E ) )"),
        ("a9", "syl", "a7 a8"),
        ("a10", "adantr", "a9",
         f"|- ( {CT} -> ( # ` dom {IG} ) = ( # ` E ) )"),
        ("qed", "breqtrd", "a2 a10"),
    ],
)

ES = "( Edg ` S )"
NE = "E. e e. {} {{ N , x }} C_ e"
subgrnbgrss = dict(
    label="subgrnbgrss", lean="SimpleGraph.Subgraph.neighborSet__subset",
    module=SUB,
    text="The neighbors of a vertex in a subgraph are neighbors of the vertex "
    "in the graph.",
    dvlines=dvs(("x", "e"), ("G", "N", "S")) + ["$d e x $."],
    hyps=[],
    concl="|- ( S SubGraph G -> ( S NeighbVtx N ) C_ ( G NeighbVtx N ) )",
    steps=[
        VI, EI,
        ("vs", "eqid", "", f"|- {VS} = {VS}"),
        ("es", "eqid", "", f"|- {ES} = {ES}"),
        ("n1", "subgrprop3", "vs vi es ei",
         f"|- ( S SubGraph G -> ( {VS} C_ {VG} /\\ {ES} C_ {EG} ) )"),
        ("n2", "simpld", "n1"),
        ("s1", "ssel", "",
         f"|- ( {VS} C_ {VG} -> ( x e. {VS} -> x e. {VG} ) )"),
        ("n3", "syl", "n2 s1"),
        ("s2", "ssel", "",
         f"|- ( {VS} C_ {VG} -> ( N e. {VS} -> N e. {VG} ) )"),
        ("n4", "syl", "n2 s2"),
        ("n5", "anim12d", "n3 n4"),
        ("n6", "idd", "", "|- ( S SubGraph G -> ( x =/= N -> x =/= N ) )"),
        ("n7", "simprd", "n1"),
        ("s3", "ssrexv", "",
         f"|- ( {ES} C_ {EG} -> ( {NE.format(ES)} -> {NE.format(EG)} ) )"),
        ("n8", "syl", "n7 s3"),
        ("n9", "3anim123d", "n5 n6 n8"),
        ("n10", "nbgrel", "vs es",
         f"|- ( x e. ( S NeighbVtx N ) <-> ( ( x e. {VS} /\\ N e. {VS} ) "
         f"/\\ x =/= N /\\ {NE.format(ES)} ) )"),
        ("n11", "nbgrel", "vi ei",
         f"|- ( x e. ( G NeighbVtx N ) <-> ( ( x e. {VG} /\\ N e. {VG} ) "
         f"/\\ x =/= N /\\ {NE.format(EG)} ) )"),
        ("n12", "3imtr4g", "n9 n10 n11"),
        ("qed", "ssrdv", "n12"),
    ],
)

ALL = [wlkonv0, revwlkon, wlkonexsym, wlkonexcom, conngrwlkon, uvtxwlkon,
       usgredgwlkon, subgrwlkon, subgrwlkonex, spthhashvtx, trlhashle,
       usgrtrlhashedg, subgrnbgrss]
