"""Cauchy sequences and limits of distances in metric spaces."""
AUTHOR = "opus"
UCAUCHY = "Mathlib.Topology.UniformSpace.Cauchy"
MCAUCHY = "Mathlib.Topology.MetricSpace.Cauchy"
PCONS = "Mathlib.Topology.MetricSpace.Pseudo.Constructions"

HZ = ("z", "|- Z = ( ZZ>= ` M )")
MO = "( MetOpen ` D )"
LMO = f"( ~~>t ` {MO} )"
CP = "( Z X. { P } )"
XM = "D e. ( *Met ` X )"
UJ = "( ZZ>= ` j )"


def dvs(bound, others):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} $."] if len(bound) > 1 else []
    return lines + [f"$d {' '.join(bound)} {v} $." for v in others]


A0 = f"( {XM} /\\ P e. X /\\ M e. ZZ )"
cauconst = dict(
    label="cauconst", lean="cauchySeq__const", module=UCAUCHY,
    text="A constant sequence is a Cauchy sequence.  Compare ~ lmconst and "
    "~ lmcau .",
    hyps=[HZ],
    concl=f"|- ( {A0} -> {CP} e. ( Cau ` D ) )",
    steps=[
        ("e", "eqid", "", f"|- {MO} = {MO}"),
        ("d", "simp1", "", f"|- ( {A0} -> {XM} )"),
        ("p", "simp2", "", f"|- ( {A0} -> P e. X )"),
        ("m", "simp3", "", f"|- ( {A0} -> M e. ZZ )"),
        ("t0", "mopntopon", "e", f"|- ( {XM} -> {MO} e. ( TopOn ` X ) )"),
        ("t", "syl", "d t0"),
        ("c0", "lmconst", "z", f"|- ( ( {MO} e. ( TopOn ` X ) /\\ P e. X "
         f"/\\ M e. ZZ ) -> {CP} {LMO} P )"),
        ("c", "syl3anc", "t p m c0"),
        ("r0", "lmrel", "", f"|- Rel {LMO}"),
        ("r", "a1i", "r0", f"|- ( {A0} -> Rel {LMO} )"),
        ("dm0", "releldm", "", f"|- ( ( Rel {LMO} /\\ {CP} {LMO} P ) -> "
         f"{CP} e. dom {LMO} )"),
        ("dm", "syl2anc", "r c dm0"),
        ("s0", "lmcau", "e", f"|- ( {XM} -> dom {LMO} C_ ( Cau ` D ) )"),
        ("s", "syl", "d s0"),
        ("qed", "sseldd", "s dm"),
    ],
)

TC = "( TopOpen ` CCfld )"
FG = "( ( F ` n ) D ( G ` n ) )"
lmdist = dict(
    label="lmdist", lean="Filter.Tendsto.dist", module=PCONS,
    text="If two sequences converge in a metric space, the sequence of their "
    "distances converges to the distance of the limits.  Compare ~ metdcn "
    "and ~ lmcn2 .",
    hyps=[
        HZ,
        ("j", "|- J = ( MetOpen ` D )"),
        ("d", "|- ( ph -> D e. ( Met ` X ) )"),
        ("m", "|- ( ph -> M e. ZZ )"),
        ("f", "|- ( ph -> F : Z --> X )"),
        ("g", "|- ( ph -> G : Z --> X )"),
        ("p", "|- ( ph -> F ( ~~>t ` J ) P )"),
        ("q", "|- ( ph -> G ( ~~>t ` J ) Q )"),
        ("h", f"|- H = ( n e. Z |-> {FG} )"),
    ],
    concl="|- ( ph -> H ~~> ( P D Q ) )",
    steps=[
        ("x0", "metxmet", "", "|- ( D e. ( Met ` X ) -> D e. ( *Met ` X ) )"),
        ("x", "syl", "d x0"),
        ("t0", "mopntopon", "j", "|- ( D e. ( *Met ` X ) -> "
         "J e. ( TopOn ` X ) )"),
        ("t", "syl", "x t0"),
        ("e", "eqid", "", f"|- {TC} = {TC}"),
        ("c0", "metdcn", "j e", "|- ( D e. ( Met ` X ) -> "
         f"D e. ( ( J tX J ) Cn {TC} ) )"),
        ("c", "syl", "d c0"),
        ("l", "lmcn2", "z m t t f g p q c h",
         f"|- ( ph -> H ( ~~>t ` {TC} ) ( P D Q ) )"),
        ("nd", "adantr", "d", "|- ( ( ph /\\ n e. Z ) -> D e. ( Met ` X ) )"),
        ("nf", "ffvelcdmda", "f", "|- ( ( ph /\\ n e. Z ) -> "
         "( F ` n ) e. X )"),
        ("ng", "ffvelcdmda", "g", "|- ( ( ph /\\ n e. Z ) -> "
         "( G ` n ) e. X )"),
        ("nc0", "metcl", "", "|- ( ( D e. ( Met ` X ) /\\ ( F ` n ) e. X "
         f"/\\ ( G ` n ) e. X ) -> {FG} e. RR )"),
        ("nc", "syl3anc", "nd nf ng nc0"),
        ("ncc", "recnd", "nc"),
        ("hf", "fmptd", "ncc h", "|- ( ph -> H : Z --> CC )"),
        ("b0", "lmclimf", "e z", f"|- ( ( M e. ZZ /\\ H : Z --> CC ) -> "
         f"( H ( ~~>t ` {TC} ) ( P D Q ) <-> H ~~> ( P D Q ) ) )"),
        ("b", "syl2anc", "m hf b0"),
        ("qed", "mpbid", "l b"),
    ],
    dvlines=dvs(["n"], ["D", "F", "G", "J", "X", "Z", "ph"]),
)

GO = "( G o. F )"
FJ = "( F ` j )"
FK = "( F ` k )"
GJ = f"( G ` {FJ} )"
GK = f"( G ` {FK} )"
AB = "A. a e. X A. b e. X ( ( a C b ) < c -> ( ( G ` a ) D ( G ` b ) ) < x )"
UNIF = f"A. x e. RR+ E. c e. RR+ {AB}"
CF = f"A. x e. RR+ E. j e. Z A. k e. {UJ} ( {FJ} C {FK} ) < x"
CFC = f"E. j e. Z A. k e. {UJ} ( {FJ} C {FK} ) < c"
CG = f"E. j e. Z A. k e. {UJ} ( {GJ} D {GK} ) < x"
E1 = "( ph /\\ x e. RR+ )"
E2 = f"( ( {E1} /\\ c e. RR+ ) /\\ {AB} )"
E3 = f"( {E2} /\\ j e. Z )"
E4 = f"( {E3} /\\ k e. {UJ} )"
cauucn = dict(
    label="cauucn", lean="UniformContinuous.comp__cauchySeq",
    module=UCAUCHY,
    text="A uniformly continuous map between extended metric spaces maps "
    "Cauchy sequences to Cauchy sequences.  Compare ~ metucn and "
    "~ equivcau .",
    hyps=[
        HZ,
        ("u", "|- U = ( metUnif ` C )"),
        ("v", "|- V = ( metUnif ` D )"),
        ("y", "|- ( ph -> Y =/= (/) )"),
        ("c", "|- ( ph -> C e. ( *Met ` X ) )"),
        ("d", "|- ( ph -> D e. ( *Met ` Y ) )"),
        ("m", "|- ( ph -> M e. ZZ )"),
        ("f", "|- ( ph -> F : Z --> X )"),
        ("h", "|- ( ph -> F e. ( Cau ` C ) )"),
        ("g", "|- ( ph -> G e. ( U uCn V ) )"),
    ],
    concl=f"|- ( ph -> {GO} e. ( Cau ` D ) )",
    steps=[
        ("x0", "caun0", "", "|- ( ( C e. ( *Met ` X ) /\\ F e. ( Cau ` C ) )"
         " -> X =/= (/) )"),
        ("xn", "syl2anc", "c h x0"),
        ("cp0", "xmetpsmet", "",
         "|- ( C e. ( *Met ` X ) -> C e. ( PsMet ` X ) )"),
        ("cp", "syl", "c cp0"),
        ("dp0", "xmetpsmet", "",
         "|- ( D e. ( *Met ` Y ) -> D e. ( PsMet ` Y ) )"),
        ("dp", "syl", "d dp0"),
        ("mu", "metucn", "u v xn y cp dp", f"|- ( ph -> ( G e. ( U uCn V ) "
         f"<-> ( G : X --> Y /\\ {UNIF} ) ) )"),
        ("mb", "mpbid", "g mu"),
        ("gf", "simpld", "mb"),
        ("un", "simprd", "mb"),
        ("ek", "eqidd", "", f"|- ( ( ph /\\ k e. Z ) -> {FK} = {FK} )"),
        ("ej", "eqidd", "", f"|- ( ( ph /\\ j e. Z ) -> {FJ} = {FJ} )"),
        ("hc", "iscauf", "z c m ek ej f",
         f"|- ( ph -> ( F e. ( Cau ` C ) <-> {CF} ) )"),
        ("cf", "mpbid", "h hc"),
        # Context E4: x, a radius c for G, j and k are fixed.
        ("p4", "simp-5l", "", f"|- ( {E4} -> ph )"),
        ("ab4", "simpllr", "", f"|- ( {E4} -> {AB} )"),
        ("j4", "simplr", "", f"|- ( {E4} -> j e. Z )"),
        ("k4", "simpr", "", f"|- ( {E4} -> k e. {UJ} )"),
        ("kz0", "uztrn2", "z", f"|- ( ( j e. Z /\\ k e. {UJ} ) -> k e. Z )"),
        ("kz", "syl2anc", "j4 k4 kz0"),
        ("f4", "syl", "p4 f"),
        ("fj", "ffvelcdmd", "f4 j4"),
        ("fk", "ffvelcdmd", "f4 kz"),
        ("e0", "oveq1", "", f"|- ( a = {FJ} -> ( a C b ) = ( {FJ} C b ) )"),
        ("e1", "breq1d", "e0", f"|- ( a = {FJ} -> ( ( a C b ) < c <-> "
         f"( {FJ} C b ) < c ) )"),
        ("e2", "fveq2", "", f"|- ( a = {FJ} -> ( G ` a ) = {GJ} )"),
        ("e3", "oveq1d", "e2", f"|- ( a = {FJ} -> ( ( G ` a ) D ( G ` b ) )"
         f" = ( {GJ} D ( G ` b ) ) )"),
        ("e4", "breq1d", "e3", f"|- ( a = {FJ} -> ( ( ( G ` a ) D ( G ` b ) )"
         f" < x <-> ( {GJ} D ( G ` b ) ) < x ) )"),
        ("e5", "imbi12d", "e1 e4"),
        ("g1", "oveq2", "", f"|- ( b = {FK} -> ( {FJ} C b ) = "
         f"( {FJ} C {FK} ) )"),
        ("g2", "breq1d", "g1", f"|- ( b = {FK} -> ( ( {FJ} C b ) < c <-> "
         f"( {FJ} C {FK} ) < c ) )"),
        ("g3", "fveq2", "", f"|- ( b = {FK} -> ( G ` b ) = {GK} )"),
        ("g4", "oveq2d", "g3", f"|- ( b = {FK} -> ( {GJ} D ( G ` b ) ) = "
         f"( {GJ} D {GK} ) )"),
        ("g5", "breq1d", "g4", f"|- ( b = {FK} -> ( ( {GJ} D ( G ` b ) ) "
         f"< x <-> ( {GJ} D {GK} ) < x ) )"),
        ("g6", "imbi12d", "g2 g5"),
        ("rc", "rspc2v", "e5 g6", f"|- ( ( {FJ} e. X /\\ {FK} e. X ) -> "
         f"( {AB} -> ( ( {FJ} C {FK} ) < c -> ( {GJ} D {GK} ) < x ) ) )"),
        ("r1", "syl2anc", "fj fk rc"),
        ("r2", "mpd", "ab4 r1"),
        ("r3", "ralimdva", "r2", f"|- ( {E3} -> ( A. k e. {UJ} "
         f"( {FJ} C {FK} ) < c -> A. k e. {UJ} ( {GJ} D {GK} ) < x ) )"),
        ("r4", "reximdva", "r3", f"|- ( {E2} -> ( {CFC} -> {CG} ) )"),
        # Cauchy property of F at radius c, in context E2.
        ("p2", "simplll", "", f"|- ( {E2} -> ph )"),
        ("c2", "simplr", "", f"|- ( {E2} -> c e. RR+ )"),
        ("cf2", "syl", "p2 cf"),
        ("s1", "breq2", "", f"|- ( x = c -> ( ( {FJ} C {FK} ) < x <-> "
         f"( {FJ} C {FK} ) < c ) )"),
        ("s2", "ralbidv", "s1", f"|- ( x = c -> ( A. k e. {UJ} "
         f"( {FJ} C {FK} ) < x <-> A. k e. {UJ} ( {FJ} C {FK} ) < c ) )"),
        ("s3", "rexbidv", "s2", f"|- ( x = c -> ( E. j e. Z A. k e. {UJ} "
         f"( {FJ} C {FK} ) < x <-> {CFC} ) )"),
        ("s4", "rspcv", "s3", f"|- ( c e. RR+ -> ( {CF} -> {CFC} ) )"),
        ("s5", "sylc", "c2 cf2 s4"),
        ("r5", "mpd", "s5 r4"),
        ("r6", "ex", "r5"),
        ("r7", "rexlimdva", "r6", f"|- ( {E1} -> ( E. c e. RR+ {AB} -> "
         f"{CG} ) )"),
        ("u1", "adantr", "un", f"|- ( {E1} -> {UNIF} )"),
        ("u2", "simpr", "", f"|- ( {E1} -> x e. RR+ )"),
        ("u3", "rsp", "", f"|- ( {UNIF} -> ( x e. RR+ -> "
         f"E. c e. RR+ {AB} ) )"),
        ("u4", "sylc", "u1 u2 u3"),
        ("r8", "mpd", "u4 r7"),
        ("r9", "ralrimiva", "r8", f"|- ( ph -> A. x e. RR+ {CG} )"),
        # The composition as a sequence in Y.
        ("co0", "fco", "", f"|- ( ( G : X --> Y /\\ F : Z --> X ) -> "
         f"{GO} : Z --> Y )"),
        ("co", "syl2anc", "gf f co0"),
        ("vk0", "fvco3", "", f"|- ( ( F : Z --> X /\\ k e. Z ) -> "
         f"( {GO} ` k ) = {GK} )"),
        ("vk", "sylan", "f vk0", f"|- ( ( ph /\\ k e. Z ) -> "
         f"( {GO} ` k ) = {GK} )"),
        ("vj0", "fvco3", "", f"|- ( ( F : Z --> X /\\ j e. Z ) -> "
         f"( {GO} ` j ) = {GJ} )"),
        ("vj", "sylan", "f vj0", f"|- ( ( ph /\\ j e. Z ) -> "
         f"( {GO} ` j ) = {GJ} )"),
        ("hg", "iscauf", "z d m vk vj co",
         f"|- ( ph -> ( {GO} e. ( Cau ` D ) <-> A. x e. RR+ {CG} ) )"),
        ("qed", "mpbird", "r9 hg"),
    ],
    dvlines=dvs(["a", "b", "c", "j", "k", "x"],
                ["C", "D", "F", "G", "M", "U", "V", "X", "Y", "Z", "ph"]),
)

BJ = "( B ` j )"
DJK = f"( {FJ} D {FK} )"
AN = f"A. n e. {UJ} ( abs ` ( B ` n ) ) < x"
G2 = f"( ( {E1} /\\ j e. Z ) /\\ {AN} )"
G3 = f"( {G2} /\\ k e. {UJ} )"
cauleclim = dict(
    label="cauleclim", lean="cauchySeq__of__le__tendsto__0'",
    module=MCAUCHY,
    text="A sequence is a Cauchy sequence if the distance from each term to "
    "every later term is bounded by a real sequence ` B ` that converges to "
    "zero.  Compare ~ iscauf .",
    hyps=[
        HZ,
        ("d", f"|- ( ph -> {XM} )"),
        ("m", "|- ( ph -> M e. ZZ )"),
        ("f", "|- ( ph -> F : Z --> X )"),
        ("b", "|- ( ph -> B : Z --> RR )"),
        ("l", f"|- ( ( ph /\\ ( j e. Z /\\ k e. {UJ} ) ) ->\n      "
         f"{DJK} <_ {BJ} )"),
        ("c", "|- ( ph -> B ~~> 0 )"),
    ],
    concl="|- ( ph -> F e. ( Cau ` D ) )",
    steps=[
        # Context G3: x, j with small bounds after j, and k after j.
        ("p3", "simp-4l", "", f"|- ( {G3} -> ph )"),
        ("x3", "simp-4r", "", f"|- ( {G3} -> x e. RR+ )"),
        ("j3", "simpllr", "", f"|- ( {G3} -> j e. Z )"),
        ("a3", "simplr", "", f"|- ( {G3} -> {AN} )"),
        ("k3", "simpr", "", f"|- ( {G3} -> k e. {UJ} )"),
        ("le", "syl12anc", "p3 j3 k3 l"),
        ("jz0", "eluzelz", "", "|- ( j e. ( ZZ>= ` M ) -> j e. ZZ )"),
        ("jm", "eleqtrdi", "j3 z", f"|- ( {G3} -> j e. ( ZZ>= ` M ) )"),
        ("jz", "syl", "jm jz0"),
        ("ju0", "uzid", "", f"|- ( j e. ZZ -> j e. {UJ} )"),
        ("ju", "syl", "jz ju0"),
        ("n1", "fveq2", "", f"|- ( n = j -> ( B ` n ) = {BJ} )"),
        ("n2", "fveq2d", "n1", f"|- ( n = j -> ( abs ` ( B ` n ) ) = "
         f"( abs ` {BJ} ) )"),
        ("n3", "breq1d", "n2", f"|- ( n = j -> ( ( abs ` ( B ` n ) ) < x "
         f"<-> ( abs ` {BJ} ) < x ) )"),
        ("n4", "rspcv", "n3", f"|- ( j e. {UJ} -> ( {AN} -> "
         f"( abs ` {BJ} ) < x ) )"),
        ("ab", "sylc", "ju a3 n4"),
        ("b3", "syl", "p3 b"),
        ("bj", "ffvelcdmd", "b3 j3"),
        ("ba", "leabsd", "bj", f"|- ( {G3} -> {BJ} <_ ( abs ` {BJ} ) )"),
        ("bac", "recnd", "bj"),
        ("aa", "abscld", "bac"),
        ("xr", "rpred", "x3"),
        ("blt", "lelttrd", "bj aa xr ba ab"),
        ("d3", "syl", "p3 d"),
        ("f3", "syl", "p3 f"),
        ("kz0", "uztrn2", "z", f"|- ( ( j e. Z /\\ k e. {UJ} ) -> k e. Z )"),
        ("kz", "syl2anc", "j3 k3 kz0"),
        ("fj", "ffvelcdmd", "f3 j3"),
        ("fk", "ffvelcdmd", "f3 kz"),
        ("dc0", "xmetcl", "", f"|- ( ( {XM} /\\ {FJ} e. X /\\ {FK} e. X ) "
         f"-> {DJK} e. RR* )"),
        ("dc", "syl3anc", "d3 fj fk dc0"),
        ("bx", "rexrd", "bj"),
        ("xx", "rpxrd", "x3"),
        ("t0", "xrlelttr", "", f"|- ( ( {DJK} e. RR* /\\ {BJ} e. RR* /\\ "
         f"x e. RR* ) -> ( ( {DJK} <_ {BJ} /\\ {BJ} < x ) -> {DJK} < x ) )"),
        ("t1", "syl3anc", "dc bx xx t0"),
        ("t", "mp2and", "le blt t1"),
        ("r1", "ralrimiva", "t", f"|- ( {G2} -> A. k e. {UJ} {DJK} < x )"),
        ("r2", "ex", "r1"),
        ("r3", "reximdva", "r2", f"|- ( {E1} -> ( E. j e. Z {AN} -> "
         f"E. j e. Z A. k e. {UJ} {DJK} < x ) )"),
        ("cm", "adantr", "m", f"|- ( {E1} -> M e. ZZ )"),
        ("cx", "simpr", "", f"|- ( {E1} -> x e. RR+ )"),
        ("ce", "eqidd", "", "|- ( ( ph /\\ n e. Z ) -> ( B ` n ) = "
         "( B ` n ) )"),
        ("cea", "adantlr", "ce", f"|- ( ( {E1} /\\ n e. Z ) -> ( B ` n ) = "
         "( B ` n ) )"),
        ("cc", "adantr", "c", f"|- ( {E1} -> B ~~> 0 )"),
        ("ci", "climi0", "z cm cx cea cc",
         f"|- ( {E1} -> E. j e. Z {AN} )"),
        ("r4", "mpd", "ci r3"),
        ("r5", "ralrimiva", "r4", f"|- ( ph -> A. x e. RR+ E. j e. Z "
         f"A. k e. {UJ} {DJK} < x )"),
        ("ek", "eqidd", "", f"|- ( ( ph /\\ k e. Z ) -> {FK} = {FK} )"),
        ("ej", "eqidd", "", f"|- ( ( ph /\\ j e. Z ) -> {FJ} = {FJ} )"),
        ("ic", "iscauf", "z d m ek ej f", f"|- ( ph -> ( F e. ( Cau ` D ) "
         f"<-> A. x e. RR+ E. j e. Z A. k e. {UJ} {DJK} < x ) )"),
        ("qed", "mpbird", "r5 ic"),
    ],
    dvlines=dvs(["j", "k", "n", "x"], ["B", "D", "F", "M", "X", "Z", "ph"]),
)

ALL = [cauconst, lmdist, cauucn, cauleclim]
