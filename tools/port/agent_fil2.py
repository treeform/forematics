"""Filters, ultrafilters, limits and cluster points, from Mathlib."""
AUTHOR = "opus"
TEND = "Mathlib.Order.Filter.Tendsto"
FIN = "Mathlib.Order.Filter.Finite"
UDEFS = "Mathlib.Order.Filter.Ultrafilter.Defs"
CLUS = "Mathlib.Topology.ClusterPt"
NBHD = "Mathlib.Topology.Neighborhoods"
HAUS = "Mathlib.Topology.Separation.Hausdorff"

JT = "J e. ( TopOn ` X )"
XJ = "|- X = U. J"
ML = "( ( X FilMap F ) ` L )"
MM = "( ( X FilMap F ) ` M )"
HM = (f"( ( {JT} /\\ L e. ( Fil ` Y ) /\\ M e. ( Fil ` Y ) ) /\\ "
      "( F : Y --> X /\\ L C_ M ) )")


def monosteps(op, fop):
    """Returns the shared steps of the monotonicity theorems."""
    return [
        ("j", "simpl1", "", f"|- ( {HM} -> {JT} )"),
        ("l", "simpl2", "", f"|- ( {HM} -> L e. ( Fil ` Y ) )"),
        ("m", "simpl3", "", f"|- ( {HM} -> M e. ( Fil ` Y ) )"),
        ("f", "simprl", "", f"|- ( {HM} -> F : Y --> X )"),
        ("lm", "simprr", "", f"|- ( {HM} -> L C_ M )"),
        ("xj0", "toponmax", "", f"|- ( {JT} -> X e. J )"),
        ("xj", "syl", "j xj0"),
        ("lb0", "filfbas", "",
         "|- ( L e. ( Fil ` Y ) -> L e. ( fBas ` Y ) )"),
        ("lb", "syl", "l lb0"),
        ("mb0", "filfbas", "",
         "|- ( M e. ( Fil ` Y ) -> M e. ( fBas ` Y ) )"),
        ("mb", "syl", "m mb0"),
        ("fs0", "fmss", "", "|- ( ( ( X e. J /\\ L e. ( fBas ` Y ) /\\ "
         "M e. ( fBas ` Y ) ) /\\ ( F : Y --> X /\\ L C_ M ) ) -> "
         f"{ML} C_ {MM} )"),
        ("fs", "syl32anc", "xj lb mb f lm fs0"),
        ("vl0", fop, "", f"|- ( ( {JT} /\\ L e. ( Fil ` Y ) /\\ "
         f"F : Y --> X ) -> ( ( J {op}f L ) ` F ) = ( J {op} {ML} ) )"),
        ("vl", "syl3anc", "j l f vl0"),
        ("vm0", fop, "", f"|- ( ( {JT} /\\ M e. ( Fil ` Y ) /\\ "
         f"F : Y --> X ) -> ( ( J {op}f M ) ` F ) = ( J {op} {MM} ) )"),
        ("vm", "syl3anc", "j m f vm0"),
    ]


flfss = dict(
    label="flfss", lean="Filter.Tendsto.mono__left", module=TEND,
    text="A limit of a function along a filter is also a limit along any "
    "finer filter.  Compare ~ flimss2 .",
    hyps=[],
    concl=f"|- ( {HM} -> ( ( J fLimf L ) ` F ) C_ ( ( J fLimf M ) ` F ) )",
    steps=monosteps("fLim", "flfval") + [
        ("ff0", "fmfil", "", "|- ( ( X e. J /\\ M e. ( fBas ` Y ) /\\ "
         f"F : Y --> X ) -> {MM} e. ( Fil ` X ) )"),
        ("ff", "syl3anc", "xj mb f ff0"),
        ("ls0", "flimss2", "", f"|- ( ( {JT} /\\ {MM} e. ( Fil ` X ) /\\ "
         f"{ML} C_ {MM} ) -> ( J fLim {ML} ) C_ ( J fLim {MM} ) )"),
        ("ls", "syl3anc", "j ff fs ls0"),
        ("qed", "3sstr4d", "ls vl vm"),
    ],
)

fcfss = dict(
    label="fcfss", lean="MapClusterPt.mono", module=CLUS,
    text="A cluster point of a function along a filter is also a cluster "
    "point along any coarser filter.  Compare ~ fclsss2 .",
    hyps=[],
    concl=f"|- ( {HM} -> ( ( J fClusf M ) ` F ) C_ "
    "( ( J fClusf L ) ` F ) )",
    steps=monosteps("fClus", "fcfval") + [
        ("ff0", "fmfil", "", "|- ( ( X e. J /\\ L e. ( fBas ` Y ) /\\ "
         f"F : Y --> X ) -> {ML} e. ( Fil ` X ) )"),
        ("ff", "syl3anc", "xj lb f ff0"),
        ("ls0", "fclsss2", "", f"|- ( ( {JT} /\\ {ML} e. ( Fil ` X ) /\\ "
         f"{ML} C_ {MM} ) -> ( J fClus {MM} ) C_ ( J fClus {ML} ) )"),
        ("ls", "syl3anc", "j ff fs ls0"),
        ("qed", "3sstr4d", "ls vm vl"),
    ],
)

HC = (f"( ( {JT} /\\ Y e. V /\\ L e. ( Fil ` Z ) ) /\\ "
      "( F : Y --> X /\\ G : Z --> Y ) )")
GL = "( ( Y FilMap G ) ` L )"
FGL = f"( ( X FilMap F ) ` {GL} )"
CGL = "( ( X FilMap ( F o. G ) ) ` L )"


def costeps(op, fop):
    """Returns the shared steps of the composition theorems."""
    return [
        ("j", "simpl1", "", f"|- ( {HC} -> {JT} )"),
        ("y", "simpl2", "", f"|- ( {HC} -> Y e. V )"),
        ("l", "simpl3", "", f"|- ( {HC} -> L e. ( Fil ` Z ) )"),
        ("f", "simprl", "", f"|- ( {HC} -> F : Y --> X )"),
        ("g", "simprr", "", f"|- ( {HC} -> G : Z --> Y )"),
        ("xj0", "toponmax", "", f"|- ( {JT} -> X e. J )"),
        ("xj", "syl", "j xj0"),
        ("lb0", "filfbas", "",
         "|- ( L e. ( Fil ` Z ) -> L e. ( fBas ` Z ) )"),
        ("lb", "syl", "l lb0"),
        ("gf0", "fmfil", "", "|- ( ( Y e. V /\\ L e. ( fBas ` Z ) /\\ "
         f"G : Z --> Y ) -> {GL} e. ( Fil ` Y ) )"),
        ("gf", "syl3anc", "y lb g gf0"),
        ("v10", fop, "", f"|- ( ( {JT} /\\ {GL} e. ( Fil ` Y ) /\\ "
         f"F : Y --> X ) -> ( ( J {op}f {GL} ) ` F ) = ( J {op} {FGL} ) )"),
        ("v1", "syl3anc", "j gf f v10"),
        ("co0", "fco", "", "|- ( ( F : Y --> X /\\ G : Z --> Y ) -> "
         "( F o. G ) : Z --> X )"),
        ("co", "syl2anc", "f g co0"),
        ("v20", fop, "", f"|- ( ( {JT} /\\ L e. ( Fil ` Z ) /\\ "
         "( F o. G ) : Z --> X ) -> "
         f"( ( J {op}f L ) ` ( F o. G ) ) = ( J {op} {CGL} ) )"),
        ("v2", "syl3anc", "j l co v20"),
        ("mc0", "fmco", "", "|- ( ( ( X e. J /\\ Y e. V /\\ "
         "L e. ( fBas ` Z ) ) /\\ ( F : Y --> X /\\ G : Z --> Y ) ) -> "
         f"{CGL} = {FGL} )"),
        ("mc", "syl32anc", "xj y lb f g mc0"),
        ("oc", "oveq2d", "mc",
         f"|- ( {HC} -> ( J {op} {CGL} ) = ( J {op} {FGL} ) )"),
        ("cb", "eqtrd", "v2 oc"),
    ]


flfco = dict(
    label="flfco", lean="Filter.tendsto__map'__iff", module=TEND,
    text="The limits of a function along the image of a filter are the "
    "limits of the composition along the filter.",
    hyps=[],
    concl=f"|- ( {HC} -> ( ( J fLimf {GL} ) ` F ) = "
    "( ( J fLimf L ) ` ( F o. G ) ) )",
    steps=costeps("fLim", "flfval") + [
        ("qed", "eqtr4d", "v1 cb"),
    ],
)

fcfco = dict(
    label="fcfco", lean="mapClusterPt__comp", module=CLUS,
    text="The cluster points of a composition along a filter are the "
    "cluster points of the outer function along the image filter.",
    hyps=[],
    concl=f"|- ( {HC} -> ( ( J fClusf L ) ` ( F o. G ) ) = "
    f"( ( J fClusf {GL} ) ` F ) )",
    steps=costeps("fClus", "fcfval") + [
        ("qed", "eqtr4d", "cb v1"),
    ],
)

H5 = "( J e. Top /\\ F e. ( Fil ` X ) )"
CT = "( ( cls ` J ) ` t )"
IN = f"|^|_ t e. F {CT}"
CL = "( Clsd ` J )"
fclscld = dict(
    label="fclscld", lean="isClosed__setOfPred__clusterPt", module=CLUS,
    text="The set of cluster points of a filter is closed.",
    hyps=[("x", XJ)],
    concl=f"|- ( {H5} -> ( J fClus F ) e. {CL} )",
    steps=[
        ("v", "fclsval", "x", f"|- ( {H5} -> ( J fClus F ) = "
         f"if ( X = X , {IN} , (/) ) )"),
        ("jt", "simpl", "", f"|- ( {H5} -> J e. Top )"),
        ("ff", "simpr", "", f"|- ( {H5} -> F e. ( Fil ` X ) )"),
        ("n00", "filn0", "", "|- ( F e. ( Fil ` X ) -> F =/= (/) )"),
        ("n0", "syl", "ff n00"),
        ("r1", "simpll", "", f"|- ( ( {H5} /\\ t e. F ) -> J e. Top )"),
        ("r2", "filelss", "",
         "|- ( ( F e. ( Fil ` X ) /\\ t e. F ) -> t C_ X )"),
        ("r3", "adantll", "r2", f"|- ( ( {H5} /\\ t e. F ) -> t C_ X )"),
        ("r4", "clscld", "x",
         f"|- ( ( J e. Top /\\ t C_ X ) -> {CT} e. {CL} )"),
        ("r5", "syl2anc", "r1 r3 r4"),
        ("ra", "ralrimiva", "r5", f"|- ( {H5} -> A. t e. F {CT} e. {CL} )"),
        ("ic0", "iincld", "", f"|- ( ( F =/= (/) /\\ A. t e. F {CT} e. "
         f"{CL} ) -> {IN} e. {CL} )"),
        ("ic", "syl2anc", "n0 ra ic0"),
        ("z0", "0cld", "", f"|- ( J e. Top -> (/) e. {CL} )"),
        ("z", "syl", "jt z0"),
        ("ie", "ifcld", "ic z",
         f"|- ( {H5} -> if ( X = X , {IN} , (/) ) e. {CL} )"),
        ("qed", "eqeltrd", "v ie"),
    ],
    dvlines=["$d t F $.", "$d t J $.", "$d t X $."],
)

S6 = "( ( J fLimf L ) ` F )"
H6a = "( J e. Haus /\\ L e. ( Fil ` Y ) /\\ F : Y --> X )"
H6 = f"( {H6a} /\\ ( A e. {S6} /\\ B e. {S6} ) )"
hausflfeq = dict(
    label="hausflfeq", lean="tendsto__nhds__unique", module=HAUS,
    text="In a Hausdorff space, a function has at most one limit along a "
    "filter.  Compare ~ hausflf .",
    hyps=[("x", XJ)],
    concl=f"|- ( {H6} -> A = B )",
    steps=[
        ("h", "simpl", "", f"|- ( {H6} -> {H6a} )"),
        ("mo0", "hausflf", "x", f"|- ( {H6a} -> E* x x e. {S6} )"),
        ("mo", "syl", "h mo0"),
        ("me", "moel", "",
         f"|- ( E* x x e. {S6} <-> A. x e. {S6} A. y e. {S6} x = y )"),
        ("al", "sylib", "mo me"),
        ("ab", "simpr", "", f"|- ( {H6} -> ( A e. {S6} /\\ B e. {S6} ) )"),
        ("e1", "eqeq1", "", "|- ( x = A -> ( x = y <-> A = y ) )"),
        ("e2", "eqeq2", "", "|- ( y = B -> ( A = y <-> A = B ) )"),
        ("rv", "rspc2va", "e1 e2", f"|- ( ( ( A e. {S6} /\\ B e. {S6} ) "
         f"/\\ A. x e. {S6} A. y e. {S6} x = y ) -> A = B )"),
        ("qed", "syl2anc", "ab al rv"),
    ],
    dvlines=["$d x y A $.", "$d x y B $.", "$d x y F $.", "$d x y J $.",
             "$d x y L $.", "$d x y X $.", "$d x y Y $."],
)

UI = "|^| { f e. ( UFil ` X ) | F C_ f }"
filssufilb = dict(
    label="filssufilb", lean="Filter.le__iff__ultrafilter", module=UDEFS,
    text="A set of sets is contained in a filter if and only if it is "
    "contained in every ultrafilter containing the filter.  Compare "
    "~ filufint .",
    hyps=[],
    concl="|- ( F e. ( Fil ` X ) -> ( G C_ F <-> "
    "A. f e. ( UFil ` X ) ( F C_ f -> G C_ f ) ) )",
    steps=[
        ("a", "filufint", "", f"|- ( F e. ( Fil ` X ) -> {UI} = F )"),
        ("b", "sseq2d", "a",
         f"|- ( F e. ( Fil ` X ) -> ( G C_ {UI} <-> G C_ F ) )"),
        ("c", "ssintrab", "", f"|- ( G C_ {UI} <-> "
         "A. f e. ( UFil ` X ) ( F C_ f -> G C_ f ) )"),
        ("qed", "bitr3di", "b c"),
    ],
    dvlines=["$d f F $.", "$d f G $.", "$d f X $."],
)

H8 = "( F e. ( Fil ` X ) /\\ A C_ X )"
elfilufil = dict(
    label="elfilufil", lean="Filter.mem__iff__ultrafilter", module=UDEFS,
    text="A subset belongs to a filter if and only if it belongs to every "
    "ultrafilter containing the filter.",
    hyps=[],
    concl=f"|- ( {H8} -> ( A e. F <-> "
    "A. f e. ( UFil ` X ) ( F C_ f -> A e. f ) ) )",
    steps=[
        ("fx", "simpl", "", f"|- ( {H8} -> F e. ( Fil ` X ) )"),
        ("ax", "simpr", "", f"|- ( {H8} -> A C_ X )"),
        ("t0", "filtop", "", "|- ( F e. ( Fil ` X ) -> X e. F )"),
        ("t", "syl", "fx t0"),
        ("av", "ssexd", "t ax"),
        ("ei0", "elintrabg", "", f"|- ( A e. _V -> ( A e. {UI} <-> "
         "A. f e. ( UFil ` X ) ( F C_ f -> A e. f ) ) )"),
        ("ei", "syl", "av ei0"),
        ("u0", "filufint", "", f"|- ( F e. ( Fil ` X ) -> {UI} = F )"),
        ("u", "syl", "fx u0"),
        ("e2", "eleq2d", "u", f"|- ( {H8} -> ( A e. {UI} <-> A e. F ) )"),
        ("qed", "bitr3d", "e2 ei"),
    ],
    dvlines=["$d f A $.", "$d f F $.", "$d f X $."],
)

AL = "A. x e. F A. y e. G ( x i^i y ) =/= (/)"
P9 = f"( F e. ( UFil ` X ) /\\ G e. ( Fil ` X ) /\\ {AL} )"
Q9 = f"( {P9} /\\ z e. G )"
D9 = "( X \\ z )"
NE = f"( {D9} i^i z ) =/= (/)"
R9 = f"( {Q9} /\\ {D9} e. F )"
ufilfilss = dict(
    label="ufilfilss", lean="Ultrafilter.le__of__inf__neBot", module=UDEFS,
    text="If every member of an ultrafilter meets every member of a filter, "
    "then the filter is contained in the ultrafilter.",
    hyps=[],
    concl=f"|- ( {P9} -> G C_ F )",
    steps=[
        ("q1", "simpl1", "", f"|- ( {Q9} -> F e. ( UFil ` X ) )"),
        ("q2", "simpl2", "", f"|- ( {Q9} -> G e. ( Fil ` X ) )"),
        ("q3", "simpl3", "", f"|- ( {Q9} -> {AL} )"),
        ("qz", "simpr", "", f"|- ( {Q9} -> z e. G )"),
        ("fl", "filelss", "",
         "|- ( ( G e. ( Fil ` X ) /\\ z e. G ) -> z C_ X )"),
        ("zs", "syl2anc", "q2 qz fl"),
        ("ub0", "ufilb", "", "|- ( ( F e. ( UFil ` X ) /\\ z C_ X ) -> "
         f"( -. z e. F <-> {D9} e. F ) )"),
        ("ub", "syl2anc", "q1 zs ub0"),
        ("s1", "ineq1", "",
         f"|- ( x = {D9} -> ( x i^i y ) = ( {D9} i^i y ) )"),
        ("s1b", "neeq1d", "s1", f"|- ( x = {D9} -> ( ( x i^i y ) =/= (/) "
         f"<-> ( {D9} i^i y ) =/= (/) ) )"),
        ("s2", "ineq2", "",
         f"|- ( y = z -> ( {D9} i^i y ) = ( {D9} i^i z ) )"),
        ("s2b", "neeq1d", "s2",
         f"|- ( y = z -> ( ( {D9} i^i y ) =/= (/) <-> {NE} ) )"),
        ("rv", "rspc2va", "s1b s2b",
         f"|- ( ( ( {D9} e. F /\\ z e. G ) /\\ {AL} ) -> {NE} )"),
        ("w1", "simpr", "", f"|- ( {R9} -> {D9} e. F )"),
        ("w2", "adantr", "qz", f"|- ( {R9} -> z e. G )"),
        ("w3", "adantr", "q3", f"|- ( {R9} -> {AL} )"),
        ("c1", "syl21anc", "w1 w2 w3 rv"),
        ("dj", "disjdifr", "", f"|- ( {D9} i^i z ) = (/)"),
        ("nn", "nne", "", f"|- ( -. {NE} <-> ( {D9} i^i z ) = (/) )"),
        ("nn2", "mpbir", "dj nn"),
        ("c2", "a1i", "nn2", f"|- ( {R9} -> -. {NE} )"),
        ("c3", "pm2.65da", "c1 c2"),
        ("c4", "mtbird", "c3 ub"),
        ("c5", "notnotrd", "c4"),
        ("c6", "ex", "c5", f"|- ( {P9} -> ( z e. G -> z e. F ) )"),
        ("qed", "ssrdv", "c6"),
    ],
    dvlines=["$d x y z X $.", "$d x y z F $.", "$d x y z G $."],
)

P10 = "( J e. Top /\\ S C_ X /\\ S =/= (/) )"
G10 = "( X filGen { S } )"
CS = "( ( cls ` J ) ` S )"
CSs = "( ( cls ` J ) ` s )"
P10a = f"( {P10} /\\ A e. {CS} )"
R10 = f"( {P10a} /\\ s e. {G10} )"
EX = "E. u e. { S } u C_ s"
clsfcls = dict(
    label="clsfcls", lean="mem__closure__iff__clusterPt", module=CLUS,
    text="A point is in the closure of a nonempty set if and only if it is "
    "a cluster point of the filter generated by the set, which is "
    "Mathlib's principal filter.",
    hyps=[("x", XJ)],
    concl=f"|- ( {P10} -> ( A e. {CS} <-> A e. ( J fClus {G10} ) ) )",
    steps=[
        ("jt", "simp1", "", f"|- ( {P10} -> J e. Top )"),
        ("sx", "simp2", "", f"|- ( {P10} -> S C_ X )"),
        ("s0", "simp3", "", f"|- ( {P10} -> S =/= (/) )"),
        ("tp", "toptopon", "x", f"|- ( J e. Top <-> {JT} )"),
        ("jo", "sylib", "jt tp"),
        ("xj0", "toponmax", "", f"|- ( {JT} -> X e. J )"),
        ("xj", "syl", "jo xj0"),
        ("sb0", "snfbas", "", "|- ( ( S C_ X /\\ S =/= (/) /\\ X e. J ) "
         "-> { S } e. ( fBas ` X ) )"),
        ("sb", "syl3anc", "sx s0 xj sb0"),
        ("gf0", "fgcl", "", "|- ( { S } e. ( fBas ` X ) -> "
         f"{G10} e. ( Fil ` X ) )"),
        ("gf", "syl", "sb gf0"),
        ("sv", "ssexd", "xj sx"),
        ("si0", "snidg", "", "|- ( S e. _V -> S e. { S } )"),
        ("si", "syl", "sv si0"),
        ("sg0", "ssfg", "",
         f"|- ( {{ S }} e. ( fBas ` X ) -> {{ S }} C_ {G10} )"),
        ("sg", "syl", "sb sg0"),
        ("sG", "sseldd", "sg si"),
        ("rv0", "fclssscls", "",
         f"|- ( S e. {G10} -> ( J fClus {G10} ) C_ {CS} )"),
        ("rv", "syl", "sG rv0"),
        ("bw", "sseld", "rv",
         f"|- ( {P10} -> ( A e. ( J fClus {G10} ) -> A e. {CS} ) )"),
        ("eg0", "elfg", "", f"|- ( {{ S }} e. ( fBas ` X ) -> "
         f"( s e. {G10} <-> ( s C_ X /\\ {EX} ) ) )"),
        ("eg", "syl", "sb eg0"),
        ("eg2", "biimpa", "eg", f"|- ( ( {P10} /\\ s e. {G10} ) -> "
         f"( s C_ X /\\ {EX} ) )"),
        ("eg3", "adantlr", "eg2", f"|- ( {R10} -> ( s C_ X /\\ {EX} ) )"),
        ("r1", "simpld", "eg3"),
        ("r2", "simprd", "eg3"),
        ("sq", "sseq1", "", "|- ( u = S -> ( u C_ s <-> S C_ s ) )"),
        ("rs0", "rexsng", "sq",
         f"|- ( S e. _V -> ( {EX} <-> S C_ s ) )"),
        ("sv2", "adantr", "sv", f"|- ( {P10a} -> S e. _V )"),
        ("sv3", "adantr", "sv2", f"|- ( {R10} -> S e. _V )"),
        ("rs", "syl", "sv3 rs0"),
        ("r3", "mpbid", "r2 rs"),
        ("rj0", "simpll", "", f"|- ( {R10} -> {P10} )"),
        ("rj", "simp1d", "rj0"),
        ("cs0", "clsss", "x", "|- ( ( J e. Top /\\ s C_ X /\\ S C_ s ) -> "
         f"{CS} C_ {CSs} )"),
        ("cs", "syl3anc", "rj r1 r3 cs0"),
        ("ra", "simplr", "", f"|- ( {R10} -> A e. {CS} )"),
        ("r4", "sseldd", "cs ra"),
        ("r5", "ralrimiva", "r4",
         f"|- ( {P10a} -> A. s e. {G10} A e. {CSs} )"),
        ("ic0", "isfcls2", "", f"|- ( ( {JT} /\\ {G10} e. ( Fil ` X ) ) "
         f"-> ( A e. ( J fClus {G10} ) <-> A. s e. {G10} A e. {CSs} ) )"),
        ("ic", "syl2anc", "jo gf ic0"),
        ("ic2", "adantr", "ic", f"|- ( {P10a} -> ( A e. ( J fClus {G10} ) "
         f"<-> A. s e. {G10} A e. {CSs} ) )"),
        ("fw", "mpbird", "r5 ic2"),
        ("fw2", "ex", "fw"),
        ("qed", "impbid", "fw2 bw"),
    ],
    dvlines=["$d s u A $.", "$d s u J $.", "$d s u S $.", "$d s u X $."],
)

P11 = "( J e. Top /\\ A e. X )"
G11 = "( X filGen { { A } } )"
N11 = "( ( nei ` J ) ` { A } )"
R11 = "{ n e. ~P X | A e. n }"
K11 = f"( {P11} /\\ n e. {N11} )"
flimfgsn = dict(
    label="flimfgsn", lean="pure__le__nhds", module=NBHD,
    text="A point is a limit of the filter of all sets containing it, which "
    "is Mathlib's pure filter.  Compare ~ neiflim .",
    hyps=[("x", XJ)],
    concl=f"|- ( {P11} -> A e. ( J fLim {G11} ) )",
    steps=[
        ("jt", "simpl", "", f"|- ( {P11} -> J e. Top )"),
        ("ax", "simpr", "", f"|- ( {P11} -> A e. X )"),
        ("tp", "toptopon", "x", f"|- ( J e. Top <-> {JT} )"),
        ("jo", "sylib", "jt tp"),
        ("xj0", "toponmax", "", f"|- ( {JT} -> X e. J )"),
        ("xj", "syl", "jo xj0"),
        ("uf0", "uffix", "", "|- ( ( X e. J /\\ A e. X ) -> "
         f"( {{ {{ A }} }} e. ( fBas ` X ) /\\ {R11} = {G11} ) )"),
        ("uf", "syl2anc", "xj ax uf0"),
        ("fb", "simpld", "uf"),
        ("req", "simprd", "uf"),
        ("gf0", "fgcl", "", "|- ( { { A } } e. ( fBas ` X ) -> "
         f"{G11} e. ( Fil ` X ) )"),
        ("gf", "syl", "fb gf0"),
        ("ns0", "neisspw", "x", f"|- ( J e. Top -> {N11} C_ ~P X )"),
        ("ns", "syl", "jt ns0"),
        ("k1", "simpll", "", f"|- ( {K11} -> J e. Top )"),
        ("k2", "simpr", "", f"|- ( {K11} -> n e. {N11} )"),
        ("k3", "ssnei", "", f"|- ( ( J e. Top /\\ n e. {N11} ) -> "
         "{ A } C_ n )"),
        ("k4", "syl2anc", "k1 k2 k3"),
        ("k5", "simplr", "", f"|- ( {K11} -> A e. X )"),
        ("k6", "snssg", "", "|- ( A e. X -> ( A e. n <-> { A } C_ n ) )"),
        ("k7", "syl", "k5 k6"),
        ("k8", "mpbird", "k4 k7"),
        ("k9", "ralrimiva", "k8", f"|- ( {P11} -> A. n e. {N11} A e. n )"),
        ("sr0", "ssrab", "", f"|- ( {N11} C_ {R11} <-> "
         f"( {N11} C_ ~P X /\\ A. n e. {N11} A e. n ) )"),
        ("sr1", "jca", "ns k9"),
        ("sr", "sylibr", "sr1 sr0"),
        ("sg", "sseqtrd", "sr req"),
        ("nf0", "neiflim", "", f"|- ( ( {JT} /\\ A e. X ) -> "
         f"A e. ( J fLim {N11} ) )"),
        ("nf", "syl2anc", "jo ax nf0"),
        ("fs0", "flimss2", "", f"|- ( ( {JT} /\\ {G11} e. ( Fil ` X ) /\\ "
         f"{N11} C_ {G11} ) -> ( J fLim {N11} ) C_ ( J fLim {G11} ) )"),
        ("fs", "syl3anc", "jo gf sg fs0"),
        ("qed", "sseldd", "fs nf"),
    ],
    dvlines=["$d n A $.", "$d n J $.", "$d n X $."],
)

P12 = ("( F e. ( Fil ` X ) /\\ "
       "( A C_ ~P X /\\ A =/= (/) /\\ A e. Fin ) )")
Q12 = f"( {P12} /\\ |^| A e. F )"
W12 = f"( {Q12} /\\ t e. A )"
V12 = f"( {P12} /\\ A C_ F )"
filintb = dict(
    label="filintb", lean="Filter.sInter__mem", module=FIN,
    text="The intersection of a finite nonempty collection of subsets of "
    "the base set belongs to a filter if and only if every member of the "
    "collection does.  Compare ~ filfi .",
    hyps=[],
    concl=f"|- ( {P12} -> ( |^| A e. F <-> A C_ F ) )",
    steps=[
        ("w1", "simplll", "", f"|- ( {W12} -> F e. ( Fil ` X ) )"),
        ("w2", "simplr", "", f"|- ( {W12} -> |^| A e. F )"),
        ("w3", "simpr", "", f"|- ( {W12} -> t e. A )"),
        ("pa", "simpr1", "", f"|- ( {P12} -> A C_ ~P X )"),
        ("pa2", "adantr", "pa", f"|- ( {Q12} -> A C_ ~P X )"),
        ("pa3", "adantr", "pa2", f"|- ( {W12} -> A C_ ~P X )"),
        ("w5", "sseldd", "pa3 w3"),
        ("w6", "elpwid", "w5"),
        ("w7", "intss1", "", "|- ( t e. A -> |^| A C_ t )"),
        ("w8", "syl", "w3 w7"),
        ("w9", "filss", "", "|- ( ( F e. ( Fil ` X ) /\\ ( |^| A e. F "
         "/\\ t C_ X /\\ |^| A C_ t ) ) -> t e. F )"),
        ("w10", "syl13anc", "w1 w2 w6 w8 w9"),
        ("w11", "ex", "w10", f"|- ( {Q12} -> ( t e. A -> t e. F ) )"),
        ("fw", "ssrdv", "w11"),
        ("v1", "simpll", "", f"|- ( {V12} -> F e. ( Fil ` X ) )"),
        ("v2", "simpr", "", f"|- ( {V12} -> A C_ F )"),
        ("v3", "simplr2", "", f"|- ( {V12} -> A =/= (/) )"),
        ("v4", "simplr3", "", f"|- ( {V12} -> A e. Fin )"),
        ("v5", "elfir", "", "|- ( ( F e. ( Fil ` X ) /\\ ( A C_ F /\\ "
         "A =/= (/) /\\ A e. Fin ) ) -> |^| A e. ( fi ` F ) )"),
        ("v6", "syl13anc", "v1 v2 v3 v4 v5"),
        ("v7", "filfi", "",
         "|- ( F e. ( Fil ` X ) -> ( fi ` F ) = F )"),
        ("v8", "syl", "v1 v7"),
        ("bw", "eleqtrd", "v6 v8"),
        ("qed", "impbida", "fw bw"),
    ],
    dvlines=["$d t A $.", "$d t F $.", "$d t X $."],
)

P13 = (f"( ( {JT} /\\ A e. X /\\ F e. ( Fil ` X ) ) /\\ "
       f"F C_ {N11} )")
fclsneiss = dict(
    label="fclsneiss", lean="ClusterPt.of__nhds__le", module=CLUS,
    text="A point is a cluster point of every filter contained in its "
    "neighborhood filter.",
    hyps=[],
    concl=f"|- ( {P13} -> A e. ( J fClus F ) )",
    steps=[
        ("j", "simpl1", "", f"|- ( {P13} -> {JT} )"),
        ("a", "simpl2", "", f"|- ( {P13} -> A e. X )"),
        ("f", "simpl3", "", f"|- ( {P13} -> F e. ( Fil ` X ) )"),
        ("s", "simpr", "", f"|- ( {P13} -> F C_ {N11} )"),
        ("nl0", "neiflim", "", f"|- ( ( {JT} /\\ A e. X ) -> "
         f"A e. ( J fLim {N11} ) )"),
        ("nl", "syl2anc", "j a nl0"),
        ("fc", "flimfcls", "",
         f"|- ( J fLim {N11} ) C_ ( J fClus {N11} )"),
        ("nc", "sselid", "fc nl"),
        ("fs0", "fclsss2", "", f"|- ( ( {JT} /\\ F e. ( Fil ` X ) /\\ "
         f"F C_ {N11} ) -> ( J fClus {N11} ) C_ ( J fClus F ) )"),
        ("fs", "syl3anc", "j f s fs0"),
        ("qed", "sseldd", "fs nc"),
    ],
)

ALL = [filintb, filssufilb, elfilufil, ufilfilss, flfss, fcfss, flfco,
       fcfco, fclscld, hausflfeq, clsfcls, flimfgsn, fclsneiss]
