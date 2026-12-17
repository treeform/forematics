"""First and second countable spaces, from Mathlib.Topology.Sequences and
Mathlib.Topology.Bases."""
AUTHOR = "opus"
SEQ = "Mathlib.Topology.Sequences"
BASES = "Mathlib.Topology.Bases"
HX = ("1", "|- X = U. J")


def thm(label, lean, module, text, ante, concl, steps, hyps=(), dv=None):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


P1 = "( J e. 1stc /\\ S C_ X )"
CS = "( ( cls ` J ) ` S )"
SQ = "( f : NN --> S /\\ f ( ~~>t ` J ) x )"
stccld = thm(
    "1stccld", "isSeqClosed__iff__isClosed", SEQ,
    "In a first-countable space, a set is closed iff it contains the limit "
    "of every convergent sequence of its points.  Mathlib states this for "
    "sequential spaces, which include first-countable spaces.  Compare "
    "~ metcld and ~ 1stcelcls .",
    P1, f"( S e. ( Clsd ` J ) <-> A. x A. f ( {SQ} -> x e. S ) )",
    [
        ("j", "simpl", "", f"|- ( {P1} -> J e. 1stc )"),
        ("t0", "1stctop", "", "|- ( J e. 1stc -> J e. Top )"),
        ("t", "syl", "j t0"),
        ("s", "simpr", "", f"|- ( {P1} -> S C_ X )"),
        ("c0", "iscld4", "1", f"|- ( ( J e. Top /\\ S C_ X ) -> ( S e. "
         f"( Clsd ` J ) <-> {CS} C_ S ) )"),
        ("c", "syl2anc", "t s c0"),
        ("d", "df-ss", "", f"|- ( {CS} C_ S <-> A. x ( x e. {CS} -> x e. "
         "S ) )"),
        ("e0", "1stcelcls", "1", f"|- ( {P1} -> ( x e. {CS} <-> E. f "
         f"{SQ} ) )"),
        ("e1", "imbi1d", "e0", f"|- ( {P1} -> ( ( x e. {CS} -> x e. S ) "
         f"<-> ( E. f {SQ} -> x e. S ) ) )"),
        ("e2", "19.23v", "", f"|- ( A. f ( {SQ} -> x e. S ) <-> ( E. f "
         f"{SQ} -> x e. S ) )"),
        ("e3", "bitr4di", "e1 e2"),
        ("e4", "albidv", "e3", f"|- ( {P1} -> ( A. x ( x e. {CS} -> x e. S ) "
         f"<-> A. x A. f ( {SQ} -> x e. S ) ) )"),
        ("e5", "bitrid", "d e4"),
        ("qed", "bitrd", "c e5"),
    ],
    hyps=[HX],
    dv=["$d f x J $.", "$d f x S $.", "$d f x X $.", "$d f x $."],
)

P2 = "( J e. 2ndc /\\ A C_ J )"
G2 = "E. x e. ~P A ( x ~<_ _om /\\ U. x = U. A )"
BB = "( b ~<_ _om /\\ ( topGen ` b ) = J )"
C = "{ t e. b | E. a e. A t C_ a }"
Q2 = f"( {P2} /\\ ( b e. TopBases /\\ {BB} ) )"
GG = f"( g : {C} --> A /\\ A. w e. {C} w C_ ( g ` w ) )"
R2 = f"( {Q2} /\\ {GG} )"
R3 = f"( ( {R2} /\\ u e. A ) /\\ p e. u )"
R4 = f"( {R3} /\\ ( v e. b /\\ ( p e. v /\\ v C_ u ) ) )"
UG = "U. ran g"
stndcunictb = thm(
    "2ndcunictb", "TopologicalSpace.isOpen__sUnion__countable", BASES,
    "In a second-countable space, every family of open sets has a "
    "countable subfamily with the same union.  In particular every open "
    "cover has a countable subcover, so the space is Lindelof.  Compare "
    "~ 2ndcdisj2 .",
    P2, G2,
    [
        ("j", "simpl", "", f"|- ( {P2} -> J e. 2ndc )"),
        ("aj", "simpr", "", f"|- ( {P2} -> A C_ J )"),
        ("i0", "is2ndc", "", f"|- ( J e. 2ndc <-> E. b e. TopBases {BB} )"),
        ("i1", "sylib", "j i0"),
        ("av0", "ssexg", "", "|- ( ( A C_ J /\\ J e. 2ndc ) -> A e. _V )"),
        ("av", "syl2anc", "aj j av0"),
        # A countable basis b; the basis sets inside some member of A.
        ("qb", "simprl", "", f"|- ( {Q2} -> b e. TopBases )"),
        ("qc", "simprrl", "", f"|- ( {Q2} -> b ~<_ _om )"),
        ("qt", "simprrr", "", f"|- ( {Q2} -> ( topGen ` b ) = J )"),
        ("cv0", "rabexg", "", f"|- ( b e. TopBases -> {C} e. _V )"),
        ("cv", "syl", "qb cv0"),
        ("cb", "ssrab2", "", f"|- {C} C_ b"),
        ("cd0", "ssdomg", "", f"|- ( b e. TopBases -> ( {C} C_ b -> {C} "
         "~<_ b ) )"),
        ("cd1", "syl", "qb cd0"),
        ("cd", "mpi", "cb cd1"),
        ("cw0", "domtr", "", f"|- ( ( {C} ~<_ b /\\ b ~<_ _om ) -> {C} "
         "~<_ _om )"),
        ("cw", "syl2anc", "cd qc cw0"),
        ("hc0", "sseq1", "", "|- ( t = w -> ( t C_ a <-> w C_ a ) )"),
        ("hc1", "rexbidv", "hc0", "|- ( t = w -> ( E. a e. A t C_ a <-> "
         "E. a e. A w C_ a ) )"),
        ("h0", "elrab", "hc1", f"|- ( w e. {C} <-> ( w e. b /\\ E. a e. A "
         "w C_ a ) )"),
        ("h1", "simprbi", "h0"),
        ("h2", "rgen", "h1"),
        ("ae", "sseq2", "", "|- ( a = ( g ` w ) -> ( w C_ a <-> w C_ ( g ` "
         "w ) ) )"),
        ("ac0", "ac6sg", "ae", f"|- ( {C} e. _V -> ( A. w e. {C} E. a e. A "
         f"w C_ a -> E. g {GG} ) )"),
        ("ac1", "syl", "cv ac0"),
        ("ac", "mpi", "h2 ac1"),
        # A choice function g; its range is the countable subfamily.
        ("rg", "simprl", "", f"|- ( {R2} -> g : {C} --> A )"),
        ("rs", "simprr", "", f"|- ( {R2} -> A. w e. {C} w C_ ( g ` w ) )"),
        ("rr", "frnd", "rg"),
        ("rav", "ad2antrr", "av", f"|- ( {R2} -> A e. _V )"),
        ("rp0", "elpw2g", "", "|- ( A e. _V -> ( ran g e. ~P A <-> ran g C_ "
         "A ) )"),
        ("rp1", "syl", "rav rp0"),
        ("rp", "mpbird", "rr rp1"),
        ("rn", "ffnd", "rg"),
        ("rcv", "adantr", "cv", f"|- ( {R2} -> {C} e. _V )"),
        ("rd0", "fnrndomg", "", f"|- ( {C} e. _V -> ( g Fn {C} -> ran g "
         f"~<_ {C} ) )"),
        ("rd", "sylc", "rcv rn rd0"),
        ("rcw", "adantr", "cw", f"|- ( {R2} -> {C} ~<_ _om )"),
        ("rct0", "domtr", "", f"|- ( ( ran g ~<_ {C} /\\ {C} ~<_ _om ) -> "
         "ran g ~<_ _om )"),
        ("rct", "syl2anc", "rd rcw rct0"),
        ("u1", "uniss", "", f"|- ( ran g C_ A -> {UG} C_ U. A )"),
        ("u1a", "syl", "rr u1"),
        # Every point of U. A lies in some g ` v .
        ("raj", "ad2antrr", "aj", f"|- ( {R2} -> A C_ J )"),
        ("rqt", "adantr", "qt", f"|- ( {R2} -> ( topGen ` b ) = J )"),
        ("p3u", "simplr", "", f"|- ( {R3} -> u e. A )"),
        ("p3p", "simpr", "", f"|- ( {R3} -> p e. u )"),
        ("p3aj", "ad2antrr", "raj", f"|- ( {R3} -> A C_ J )"),
        ("p3uj", "sseldd", "p3aj p3u"),
        ("p3t", "ad2antrr", "rqt", f"|- ( {R3} -> ( topGen ` b ) = J )"),
        ("p3ut", "eleqtrrd", "p3uj p3t"),
        ("tg0", "tg2", "", "|- ( ( u e. ( topGen ` b ) /\\ p e. u ) -> E. v "
         "e. b ( p e. v /\\ v C_ u ) )"),
        ("tg", "syl2anc", "p3ut p3p tg0"),
        ("vb", "simprl", "", f"|- ( {R4} -> v e. b )"),
        ("pv", "simprrl", "", f"|- ( {R4} -> p e. v )"),
        ("vu", "simprrr", "", f"|- ( {R4} -> v C_ u )"),
        ("u4", "adantr", "p3u", f"|- ( {R4} -> u e. A )"),
        ("ve0", "sseq2", "", "|- ( a = u -> ( v C_ a <-> v C_ u ) )"),
        ("ve1", "rspcev", "ve0", "|- ( ( u e. A /\\ v C_ u ) -> E. a e. A v "
         "C_ a )"),
        ("ve", "syl2anc", "u4 vu ve1"),
        ("vc0", "sseq1", "", "|- ( t = v -> ( t C_ a <-> v C_ a ) )"),
        ("vc1", "rexbidv", "vc0", "|- ( t = v -> ( E. a e. A t C_ a <-> "
         "E. a e. A v C_ a ) )"),
        ("vc2", "elrab", "vc1", f"|- ( v e. {C} <-> ( v e. b /\\ E. a e. A "
         "v C_ a ) )"),
        ("vc", "sylanbrc", "vb ve vc2"),
        ("rn4", "ad3antrrr", "rn", f"|- ( {R4} -> g Fn {C} )"),
        ("gv0", "fnfvelrn", "", f"|- ( ( g Fn {C} /\\ v e. {C} ) -> ( g ` v "
         ") e. ran g )"),
        ("gv", "syl2anc", "rn4 vc gv0"),
        ("rs4", "ad3antrrr", "rs", f"|- ( {R4} -> A. w e. {C} w C_ ( g ` w "
         ") )"),
        ("wg0", "id", "", "|- ( w = v -> w = v )"),
        ("wg1", "fveq2", "", "|- ( w = v -> ( g ` w ) = ( g ` v ) )"),
        ("wg2", "sseq12d", "wg0 wg1"),
        ("wg3", "rspcv", "wg2", f"|- ( v e. {C} -> ( A. w e. {C} w C_ ( g "
         "` w ) -> v C_ ( g ` v ) ) )"),
        ("wg", "sylc", "vc rs4 wg3"),
        ("pg", "sseldd", "wg pv"),
        ("pu0", "elunii", "", f"|- ( ( p e. ( g ` v ) /\\ ( g ` v ) e. ran "
         f"g ) -> p e. {UG} )"),
        ("pu", "syl2anc", "pg gv pu0"),
        ("g1", "rexlimdvaa", "pu"),
        ("g2", "mpd", "tg g1"),
        ("g3", "ex", "g2"),
        ("g4", "rexlimdva", "g3"),
        ("g5", "eluni2", "", "|- ( p e. U. A <-> E. u e. A p e. u )"),
        ("g6", "biimtrid", "g5 g4"),
        ("ss", "ssrdv", "g6"),
        ("ue", "eqssd", "u1a ss"),
        ("rq", "jca", "rct ue"),
        ("x1", "breq1", "", "|- ( x = ran g -> ( x ~<_ _om <-> ran g ~<_ "
         "_om ) )"),
        ("x2", "unieq", "", f"|- ( x = ran g -> U. x = {UG} )"),
        ("x3", "eqeq1d", "x2", f"|- ( x = ran g -> ( U. x = U. A <-> {UG} = "
         "U. A ) )"),
        ("x4", "anbi12d", "x1 x3"),
        ("x5", "rspcev", "x4", f"|- ( ( ran g e. ~P A /\\ ( ran g ~<_ _om "
         f"/\\ {UG} = U. A ) ) -> {G2} )"),
        ("gq", "syl2anc", "rp rq x5"),
        ("k1", "ex", "gq"),
        ("k2", "exlimdv", "k1", f"|- ( {Q2} -> ( E. g {GG} -> {G2} ) )"),
        ("k3", "mpd", "ac k2"),
        ("k4", "rexlimdvaa", "k3"),
        ("qed", "mpd", "i1 k4"),
    ],
    dv=["$d a b g p t u v w x A $.", "$d a b g p t u v w x J $.",
        "$d a b g p t u v w x $."],
)

ALL = [stccld, stndcunictb]
