"""Constant maps and filters, principal cluster points and ultrafilters
meeting filters, from Mathlib."""
AUTHOR = "opus"
MAP = "Mathlib.Order.Filter.Map"
UDEFS = "Mathlib.Order.Filter.Ultrafilter.Defs"
CLUS = "Mathlib.Topology.ClusterPt"
NBHD = "Mathlib.Topology.Neighborhoods"

F = "( Y X. { A } )"
FM = f"( X FilMap {F} )"
P1 = "( X e. V /\\ L e. ( Fil ` Y ) /\\ A e. X )"
Q1 = f"( {P1} /\\ y e. L )"
MPT = f"( y e. L |-> ( {F} \" y ) )"
fmconst = dict(
    label="fmconst", lean="Filter.map__const", module=MAP,
    text="The image filter of a filter under a constant function is the "
    "filter of all sets containing the constant, which is Mathlib's pure "
    "filter.  Compare ~ fmfgsnsn .",
    hyps=[],
    concl=f"|- ( {P1} -> ( {FM} ` L ) = ( X filGen {{ {{ A }} }} ) )",
    dvlines=["$d y A $.", "$d y L $.", "$d y V $.", "$d y X $.",
             "$d y Y $."],
    steps=[
        ("x", "simp1", "", f"|- ( {P1} -> X e. V )"),
        ("l", "simp2", "", f"|- ( {P1} -> L e. ( Fil ` Y ) )"),
        ("a", "simp3", "", f"|- ( {P1} -> A e. X )"),
        ("lb0", "filfbas", "",
         "|- ( L e. ( Fil ` Y ) -> L e. ( fBas ` Y ) )"),
        ("lb", "syl", "l lb0"),
        ("f0", "fconst6g", "", f"|- ( A e. X -> {F} : Y --> X )"),
        ("f", "syl", "a f0"),
        ("fv0", "fmval", "",
         f"|- ( ( X e. V /\\ L e. ( fBas ` Y ) /\\ {F} : Y --> X ) -> "
         f"( {FM} ` L ) = ( X filGen ran {MPT} ) )"),
        ("fv", "syl3anc", "x lb f fv0"),
        ("ql", "simpl2", "", f"|- ( {Q1} -> L e. ( Fil ` Y ) )"),
        ("qy", "simpr", "", f"|- ( {Q1} -> y e. L )"),
        ("ss0", "filelss", "",
         "|- ( ( L e. ( Fil ` Y ) /\\ y e. L ) -> y C_ Y )"),
        ("ss", "syl2anc", "ql qy ss0"),
        ("nz0", "fileln0", "",
         "|- ( ( L e. ( Fil ` Y ) /\\ y e. L ) -> y =/= (/) )"),
        ("nz", "syl2anc", "ql qy nz0"),
        ("in0", "sseqin2", "", "|- ( y C_ Y <-> ( Y i^i y ) = y )"),
        ("in", "sylib", "ss in0"),
        ("ne", "eqnetrd", "in nz"),
        ("im0", "xpima2", "",
         f"|- ( ( Y i^i y ) =/= (/) -> ( {F} \" y ) = {{ A }} )"),
        ("im", "syl", "ne im0"),
        ("mp", "mpteq2dva", "im",
         f"|- ( {P1} -> {MPT} = ( y e. L |-> {{ A }} ) )"),
        ("rn", "rneqd", "mp"),
        ("me", "eqid", "",
         "|- ( y e. L |-> { A } ) = ( y e. L |-> { A } )"),
        ("ln0", "filn0", "", "|- ( L e. ( Fil ` Y ) -> L =/= (/) )"),
        ("ln", "syl", "l ln0"),
        ("rc", "rnmptc", "me ln",
         f"|- ( {P1} -> ran ( y e. L |-> {{ A }} ) = {{ {{ A }} }} )"),
        ("r", "eqtrd", "rn rc"),
        ("g", "oveq2d", "r",
         f"|- ( {P1} -> ( X filGen ran {MPT} ) = "
         "( X filGen { { A } } ) )"),
        ("qed", "eqtrd", "fv g"),
    ],
)

JT = "J e. ( TopOn ` X )"
P2 = f"( {JT} /\\ L e. ( Fil ` Y ) /\\ A e. X )"
G2 = "( X filGen { { A } } )"
flfconst = dict(
    label="flfconst", lean="tendsto__const__nhds", module=NBHD,
    text="A constant function tends to its value along any filter.  Compare "
    "~ lmconst .",
    hyps=[],
    concl=f"|- ( {P2} -> A e. ( ( J fLimf L ) ` {F} ) )",
    steps=[
        ("j", "simp1", "", f"|- ( {P2} -> {JT} )"),
        ("l", "simp2", "", f"|- ( {P2} -> L e. ( Fil ` Y ) )"),
        ("a", "simp3", "", f"|- ( {P2} -> A e. X )"),
        ("f0", "fconst6g", "", f"|- ( A e. X -> {F} : Y --> X )"),
        ("f", "syl", "a f0"),
        ("fv0", "flfval", "",
         f"|- ( ( {JT} /\\ L e. ( Fil ` Y ) /\\ {F} : Y --> X ) -> "
         f"( ( J fLimf L ) ` {F} ) = ( J fLim ( {FM} ` L ) ) )"),
        ("fv", "syl3anc", "j l f fv0"),
        ("xj0", "toponmax", "", f"|- ( {JT} -> X e. J )"),
        ("xj", "syl", "j xj0"),
        ("mc0", "fmconst", "",
         f"|- ( ( X e. J /\\ L e. ( Fil ` Y ) /\\ A e. X ) -> "
         f"( {FM} ` L ) = {G2} )"),
        ("mc", "syl3anc", "xj l a mc0"),
        ("fl", "oveq2d", "mc",
         f"|- ( {P2} -> ( J fLim ( {FM} ` L ) ) = ( J fLim {G2} ) )"),
        ("e1", "eqtrd", "fv fl"),
        ("jt0", "topontop", "", f"|- ( {JT} -> J e. Top )"),
        ("jt", "syl", "j jt0"),
        ("un0", "toponuni", "", f"|- ( {JT} -> X = U. J )"),
        ("un", "syl", "j un0"),
        ("aj", "eleqtrd", "a un"),
        ("ue", "eqid", "", "|- U. J = U. J"),
        ("fg0", "flimfgsn", "ue",
         "|- ( ( J e. Top /\\ A e. U. J ) -> "
         "A e. ( J fLim ( U. J filGen { { A } } ) ) )"),
        ("fg", "syl2anc", "jt aj fg0"),
        ("g2", "oveq1d", "un",
         f"|- ( {P2} -> {G2} = ( U. J filGen {{ {{ A }} }} ) )"),
        ("g3", "oveq2d", "g2",
         f"|- ( {P2} -> ( J fLim {G2} ) = "
         "( J fLim ( U. J filGen { { A } } ) ) )"),
        ("l1", "eleqtrrd", "fg g3"),
        ("qed", "eleqtrrd", "l1 e1"),
    ],
)

P3 = "( J e. Top /\\ S C_ X /\\ S =/= (/) )"
Q3 = f"( {P3} /\\ A e. X )"
CS = "( ( cls ` J ) ` S )"
NA = "A. n e. ( ( nei ` J ) ` { A } ) ( n i^i S ) =/= (/)"
fclsfgnei = dict(
    label="fclsfgnei", lean="clusterPt__principal__iff", module=CLUS,
    text="A point is a cluster point of the filter generated by a nonempty "
    "set, which is Mathlib's principal filter, if and only if each of its "
    "neighborhoods meets the set.  Compare ~ clsfcls and ~ neindisj2 .",
    hyps=[("x", "|- X = U. J")],
    dvlines=["$d n A $.", "$d n J $.", "$d n S $.", "$d n X $."],
    concl=f"|- ( {Q3} -> ( A e. ( J fClus ( X filGen {{ S }} ) ) <-> "
    f"{NA} ) )",
    steps=[
        ("p", "simpl", "", f"|- ( {Q3} -> {P3} )"),
        ("c0", "clsfcls", "x",
         f"|- ( {P3} -> ( A e. {CS} <-> "
         "A e. ( J fClus ( X filGen { S } ) ) ) )"),
        ("c", "syl", "p c0"),
        ("jt", "simpl1", "", f"|- ( {Q3} -> J e. Top )"),
        ("ss", "simpl2", "", f"|- ( {Q3} -> S C_ X )"),
        ("ax", "simpr", "", f"|- ( {Q3} -> A e. X )"),
        ("n0", "neindisj2", "x",
         f"|- ( ( J e. Top /\\ S C_ X /\\ A e. X ) -> "
         f"( A e. {CS} <-> {NA} ) )"),
        ("n", "syl3anc", "jt ss ax n0"),
        ("qed", "bitr3d", "c n"),
    ],
)

AL = "A. x e. F A. y e. G ( x i^i y ) =/= (/)"
P4 = "( F e. ( UFil ` X ) /\\ G e. ( Fil ` X ) )"
R4 = f"( ( {P4} /\\ G C_ F ) /\\ ( x e. F /\\ y e. G ) )"
ufilfilssb = dict(
    label="ufilfilssb", lean="Ultrafilter.inf__neBot__iff", module=UDEFS,
    text="Every member of an ultrafilter meets every member of a filter if "
    "and only if the filter is contained in the ultrafilter, that is, the "
    "ultrafilter is finer.  Compare ~ ufilfilss .",
    hyps=[],
    concl=f"|- ( {P4} -> ( {AL} <-> G C_ F ) )",
    dvlines=["$d x y X $.", "$d x y F $.", "$d x y G $."],
    steps=[
        ("fw0", "ufilfilss", "",
         f"|- ( ( F e. ( UFil ` X ) /\\ G e. ( Fil ` X ) /\\ {AL} ) -> "
         "G C_ F )"),
        ("fw1", "3expa", "fw0", f"|- ( ( {P4} /\\ {AL} ) -> G C_ F )"),
        ("fw", "ex", "fw1"),
        ("uf", "simplll", "", f"|- ( {R4} -> F e. ( UFil ` X ) )"),
        ("ff0", "ufilfil", "",
         "|- ( F e. ( UFil ` X ) -> F e. ( Fil ` X ) )"),
        ("ff", "syl", "uf ff0"),
        ("xf", "simprl", "", f"|- ( {R4} -> x e. F )"),
        ("yg", "simprr", "", f"|- ( {R4} -> y e. G )"),
        ("gf", "simplr", "", f"|- ( {R4} -> G C_ F )"),
        ("yf", "sseldd", "gf yg"),
        ("in0", "filin", "",
         "|- ( ( F e. ( Fil ` X ) /\\ x e. F /\\ y e. F ) -> "
         "( x i^i y ) e. F )"),
        ("in", "syl3anc", "ff xf yf in0"),
        ("nz0", "fileln0", "",
         "|- ( ( F e. ( Fil ` X ) /\\ ( x i^i y ) e. F ) -> "
         "( x i^i y ) =/= (/) )"),
        ("nz", "syl2anc", "ff in nz0"),
        ("ra", "ralrimivva", "nz", f"|- ( ( {P4} /\\ G C_ F ) -> {AL} )"),
        ("bw", "ex", "ra"),
        ("qed", "impbid", "fw bw"),
    ],
)

ALL = [fmconst, flfconst, fclsfgnei, ufilfilssb]
