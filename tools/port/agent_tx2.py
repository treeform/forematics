"""Open boxes in binary product topologies, from Mathlib's
Constructions.SumProd."""
AUTHOR = "opus"
SP = "Mathlib.Topology.Constructions.SumProd"
HX = ("1", "|- X = U. R")
HY = ("2", "|- Y = U. S")
T = "( R tX S )"
RS = "( R e. Top /\\ S e. Top )"
AB = "( A C_ X /\\ B C_ Y )"
PH = f"( {RS} /\\ {AB} )"
XP = "( A X. B )"
IA = "( ( int ` R ) ` A )"
IB = "( ( int ` S ) ` B )"
OP = f"{XP} e. {T}"
P1 = "( A e. R /\\ B e. S )"
P2 = "( A = (/) \\/ B = (/) )"
Q = f"( ( {PH} /\\ {OP} ) /\\ -. {P2} )"
txopnb = dict(
    label="txopnb", lean="isOpen__prod__iff'", module=SP,
    text="A product of sets is open in the product topology iff both sets "
    "are open or one of them is empty.  Compare ~ txopn and ~ txntr .",
    hyps=[HX, HY],
    concl=f"|- ( {PH} -> ( {OP} <-> ( {P1} \\/ {P2} ) ) )",
    steps=[
        ("rs", "simpl", "", f"|- ( {PH} -> {RS} )"),
        ("r", "simpll", "", f"|- ( {PH} -> R e. Top )"),
        ("s", "simplr", "", f"|- ( {PH} -> S e. Top )"),
        ("ax", "simprl", "", f"|- ( {PH} -> A C_ X )"),
        ("bx", "simprr", "", f"|- ( {PH} -> B C_ Y )"),
        ("t0", "txtop", "", f"|- ( {RS} -> {T} e. Top )"),
        ("t", "syl", "rs t0"),
        # Open factors give an open box, and an empty box is open.
        ("b0", "txopn", "", f"|- ( ( {RS} /\\ {P1} ) -> {OP} )"),
        ("b1", "sylan", "rs b0", f"|- ( ( {PH} /\\ {P1} ) -> {OP} )"),
        ("b2", "ex", "b1"),
        ("c0", "0opn", "", f"|- ( {T} e. Top -> (/) e. {T} )"),
        ("c1", "syl", "t c0"),
        ("c2", "eleq1", "", f"|- ( {XP} = (/) -> ( {OP} <-> "
         f"(/) e. {T} ) )"),
        ("c3", "syl5ibrcom", "c1 c2"),
        ("c4", "xpeq0", "", f"|- ( {XP} = (/) <-> {P2} )"),
        ("c5", "biimtrrid", "c4 c3"),
        ("bw", "jaod", "b2 c5"),
        # A nonempty open box has open factors.
        ("q1", "simpr", "", f"|- ( {Q} -> -. {P2} )"),
        ("q2", "neanior", "", f"|- ( ( A =/= (/) /\\ B =/= (/) ) <-> "
         f"-. {P2} )"),
        ("q3", "sylibr", "q1 q2"),
        ("o", "simplr", "", f"|- ( {Q} -> {OP} )"),
        ("pq", "simpll", "", f"|- ( {Q} -> {PH} )"),
        ("tq", "syl", "pq t"),
        ("i1", "isopn3i", "", f"|- ( ( {T} e. Top /\\ {OP} ) -> "
         f"( ( int ` {T} ) ` {XP} ) = {XP} )"),
        ("i2", "syl2anc", "tq o i1"),
        ("j0", "txntr", "1 2", f"|- ( {PH} -> ( ( int ` {T} ) ` {XP} ) = "
         f"( {IA} X. {IB} ) )"),
        ("j1", "syl", "pq j0"),
        ("j2", "eqtr3d", "i2 j1"),
        ("x1", "xp11", "", f"|- ( ( A =/= (/) /\\ B =/= (/) ) -> ( {XP} = "
         f"( {IA} X. {IB} ) <-> ( A = {IA} /\\ B = {IB} ) ) )"),
        ("x2", "syl", "q3 x1"),
        ("x3", "mpbid", "j2 x2"),
        ("a1", "simpld", "x3"),
        ("a2", "eqcomd", "a1"),
        ("a3", "isopn3", "1", f"|- ( ( R e. Top /\\ A C_ X ) -> ( A e. R <-> "
         f"{IA} = A ) )"),
        ("a4", "syl", "pq r"),
        ("a5", "syl", "pq ax"),
        ("a6", "syl2anc", "a4 a5 a3"),
        ("a7", "mpbird", "a2 a6"),
        ("d1", "simprd", "x3"),
        ("d2", "eqcomd", "d1"),
        ("d3", "isopn3", "2", f"|- ( ( S e. Top /\\ B C_ Y ) -> ( B e. S <-> "
         f"{IB} = B ) )"),
        ("d4", "syl", "pq s"),
        ("d5", "syl", "pq bx"),
        ("d6", "syl2anc", "d4 d5 d3"),
        ("d7", "mpbird", "d2 d6"),
        ("e1", "jca", "a7 d7"),
        ("e2", "ex", "e1"),
        ("e3", "orrd", "e2"),
        ("e4", "orcomd", "e3"),
        ("fw", "ex", "e4"),
        ("qed", "impbid", "fw bw"),
    ],
)

NR = "( ( nei ` R ) ` { P } )"
NS = "( ( nei ` S ) ` { Q } )"
OPQ = "<. P , Q >."
NB = f"( ( nei ` {T} ) ` {{ {OPQ} }} )"
EE = f"E. u e. {NR} E. v e. {NS} ( u X. v ) C_ N"
PN = f"( {RS} /\\ ( P e. X /\\ Q e. Y ) /\\ N C_ ( X X. Y ) )"
B1 = f"( {PN} /\\ ( u e. {NR} /\\ v e. {NS} ) )"
B2 = f"( {B1} /\\ ( u X. v ) C_ N )"
F1 = f"( {PN} /\\ N e. {NB} )"
GG = f"( g e. {T} /\\ ( {{ {OPQ} }} C_ g /\\ g C_ N ) )"
F2 = f"( {F1} /\\ {GG} )"
F3 = f"( {F2} /\\ ( x e. R /\\ y e. S ) )"
ZZ = f"( {OPQ} e. ( x X. y ) /\\ ( x X. y ) C_ g )"
F4 = f"( {F3} /\\ {ZZ} )"
BX = "E. x e. R E. y e. S"
neitxex = dict(
    label="neitxex", lean="mem__nhds__prod__iff", module=SP,
    text="A subset of a product space is a neighborhood of a point iff it "
    "includes the product of a neighborhood of each coordinate.  Compare "
    "~ neitx and ~ txneib .",
    hyps=[HX, HY],
    concl=f"|- ( {PN} -> ( N e. {NB} <-> {EE} ) )",
    steps=[
        ("rs", "simp1", "", f"|- ( {PN} -> {RS} )"),
        ("r", "simp1l", "", f"|- ( {PN} -> R e. Top )"),
        ("s", "simp1r", "", f"|- ( {PN} -> S e. Top )"),
        ("p", "simp2l", "", f"|- ( {PN} -> P e. X )"),
        ("q", "simp2r", "", f"|- ( {PN} -> Q e. Y )"),
        ("n", "simp3", "", f"|- ( {PN} -> N C_ ( X X. Y ) )"),
        ("t0", "txtop", "", f"|- ( {RS} -> {T} e. Top )"),
        ("t", "syl", "rs t0"),
        ("un0", "txuni", "1 2", f"|- ( {RS} -> ( X X. Y ) = U. {T} )"),
        ("un", "syl", "rs un0"),
        ("nu", "sseqtrd", "n un"),
        ("xs0", "xpsng", "", f"|- ( ( P e. X /\\ Q e. Y ) -> ( {{ P }} X. "
         f"{{ Q }} ) = {{ {OPQ} }} )"),
        ("xs", "syl2anc", "p q xs0"),
        ("xs2", "fveq2d", "xs", f"|- ( {PN} -> ( ( nei ` {T} ) ` ( {{ P }} "
         f"X. {{ Q }} ) ) = {NB} )"),
        ("e", "eqid", "", f"|- U. {T} = U. {T}"),
        # A product of neighborhoods inside N makes N a neighborhood.
        ("bu", "simplrl", "", f"|- ( {B2} -> u e. {NR} )"),
        ("bv", "simplrr", "", f"|- ( {B2} -> v e. {NS} )"),
        ("bp", "simpll", "", f"|- ( {B2} -> {PN} )"),
        ("brs", "syl", "bp rs"),
        ("b0", "neitx", "1 2", f"|- ( ( {RS} /\\ ( u e. {NR} /\\ v e. {NS} "
         f") ) -> ( u X. v ) e. ( ( nei ` {T} ) ` ( {{ P }} X. "
         "{ Q } ) ) )"),
        ("b1", "syl12anc", "brs bu bv b0"),
        ("b2", "syl", "bp xs2"),
        ("b3", "eleqtrd", "b1 b2"),
        ("b4", "simpr", "", f"|- ( {B2} -> ( u X. v ) C_ N )"),
        ("bt", "syl", "bp t"),
        ("bnu", "syl", "bp nu"),
        ("b5", "ssnei2", "e", f"|- ( ( ( {T} e. Top /\\ ( u X. v ) e. {NB} "
         f") /\\ ( ( u X. v ) C_ N /\\ N C_ U. {T} ) ) -> N e. {NB} )"),
        ("b6", "syl22anc", "bt b3 b4 bnu b5"),
        ("b7", "ex", "b6"),
        ("bw", "rexlimdvva", "b7", f"|- ( {PN} -> ( {EE} -> N e. {NB} ) )"),
        # An open box around the point inside N gives the neighborhoods.
        ("f4p", "simp-4l", "", f"|- ( {F4} -> {PN} )"),
        ("f4r", "syl", "f4p r"),
        ("f4s", "syl", "f4p s"),
        ("f4g", "simpllr", "", f"|- ( {F4} -> {GG} )"),
        ("f4n", "simprrd", "f4g"),
        ("f4x", "simplrl", "", f"|- ( {F4} -> x e. R )"),
        ("f4y", "simplrr", "", f"|- ( {F4} -> y e. S )"),
        ("f4o", "simprl", "", f"|- ( {F4} -> {OPQ} e. ( x X. y ) )"),
        ("f4c", "simprr", "", f"|- ( {F4} -> ( x X. y ) C_ g )"),
        ("o1", "opelxp", "", f"|- ( {OPQ} e. ( x X. y ) <-> ( P e. x /\\ "
         "Q e. y ) )"),
        ("o2", "sylib", "f4o o1"),
        ("o3", "simpld", "o2"),
        ("o4", "simprd", "o2"),
        ("nx0", "opnneip", "", f"|- ( ( R e. Top /\\ x e. R /\\ P e. x ) -> "
         f"x e. {NR} )"),
        ("nx", "syl3anc", "f4r f4x o3 nx0"),
        ("ny0", "opnneip", "", f"|- ( ( S e. Top /\\ y e. S /\\ Q e. y ) -> "
         f"y e. {NS} )"),
        ("ny", "syl3anc", "f4s f4y o4 ny0"),
        ("sc", "sstrd", "f4c f4n"),
        ("e1", "xpeq1", "", "|- ( u = x -> ( u X. v ) = ( x X. v ) )"),
        ("e2", "sseq1d", "e1", "|- ( u = x -> ( ( u X. v ) C_ N <-> "
         "( x X. v ) C_ N ) )"),
        ("e3", "xpeq2", "", "|- ( v = y -> ( x X. v ) = ( x X. y ) )"),
        ("e4", "sseq1d", "e3", "|- ( v = y -> ( ( x X. v ) C_ N <-> "
         "( x X. y ) C_ N ) )"),
        ("e5", "rspc2ev", "e2 e4", f"|- ( ( x e. {NR} /\\ y e. {NS} /\\ "
         f"( x X. y ) C_ N ) -> {EE} )"),
        ("e6", "syl3anc", "nx ny sc e5"),
        ("e7", "ex", "e6"),
        ("e8", "rexlimdvva", "e7", f"|- ( {F2} -> ( {BX} {ZZ} -> {EE} ) )"),
        ("f2p", "simpll", "", f"|- ( {F2} -> {PN} )"),
        ("f2rs", "syl", "f2p rs"),
        ("f2g", "simprl", "", f"|- ( {F2} -> g e. {T} )"),
        ("f2sn", "simprrl", "", f"|- ( {F2} -> {{ {OPQ} }} C_ g )"),
        ("op0", "opex", "", f"|- {OPQ} e. _V"),
        ("op1", "snssg", "", f"|- ( {OPQ} e. _V -> ( {OPQ} e. g <-> "
         f"{{ {OPQ} }} C_ g ) )"),
        ("op2", "ax-mp", "op0 op1"),
        ("op3", "sylibr", "f2sn op2"),
        ("x0", "eltx", "", f"|- ( ( R e. Top /\\ S e. Top ) -> ( g e. {T} "
         "<-> A. p e. g E. x e. R E. y e. S ( p e. ( x X. y ) /\\ "
         "( x X. y ) C_ g ) ) )"),
        ("x1", "syl", "f2rs x0"),
        ("x2", "mpbid", "f2g x1"),
        ("s1", "eleq1", "", f"|- ( p = {OPQ} -> ( p e. ( x X. y ) <-> "
         f"{OPQ} e. ( x X. y ) ) )"),
        ("s2", "anbi1d", "s1", f"|- ( p = {OPQ} -> ( ( p e. ( x X. y ) /\\ "
         f"( x X. y ) C_ g ) <-> {ZZ} ) )"),
        ("s3", "2rexbidv", "s2", f"|- ( p = {OPQ} -> ( {BX} ( p e. ( x X. y "
         f") /\\ ( x X. y ) C_ g ) <-> {BX} {ZZ} ) )"),
        ("s4", "rspcv", "s3", f"|- ( {OPQ} e. g -> ( A. p e. g {BX} ( p e. "
         f"( x X. y ) /\\ ( x X. y ) C_ g ) -> {BX} {ZZ} ) )"),
        ("s5", "sylc", "op3 x2 s4"),
        ("s6", "mpd", "s5 e8"),
        ("s7", "rexlimdvaa", "s6"),
        ("f1p", "simpl", "", f"|- ( {F1} -> {PN} )"),
        ("f1t", "syl", "f1p t"),
        ("f1n", "simpr", "", f"|- ( {F1} -> N e. {NB} )"),
        ("m0", "neii2", "", f"|- ( ( {T} e. Top /\\ N e. {NB} ) -> "
         f"E. g e. {T} ( {{ {OPQ} }} C_ g /\\ g C_ N ) )"),
        ("m1", "syl2anc", "f1t f1n m0"),
        ("m2", "mpd", "m1 s7"),
        ("fw", "ex", "m2"),
        ("qed", "impbid", "fw bw"),
    ],
    dvlines=[
        "$d g p u v x y $.", "$d g p u v x y N $.", "$d g p u v x y P $.",
        "$d g p u v x y Q $.", "$d g p u v x y R $.",
        "$d g p u v x y S $.", "$d g p u v x y X $.",
        "$d g p u v x y Y $.",
    ],
)

ALL = [txopnb, neitxex]
