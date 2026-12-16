"""Cauchy sequences and continuity in epsilon form for metric spaces."""
AUTHOR = "opus"
PDEFS = "Mathlib.Topology.MetricSpace.Pseudo.Defs"
CAUCHY = "Mathlib.Topology.MetricSpace.Cauchy"
XM = "D e. ( *Met ` X )"

# Cauchy sequences, Metric.cauchySeq_iff.
UJ = "( ZZ>= ` j )"
FJ = "( F ` j )"
FK = "( F ` k )"
FM = "( F ` m )"
FN = "( F ` n )"
H2 = "( x / 2 )"


def pj(r):
    """Returns the one-index Cauchy condition of ~ iscauf at radius r."""
    return f"A. n e. {UJ} ( {FJ} D {FN} ) < {r}"


def qj(r):
    """Returns the two-index Cauchy condition at radius r."""
    return f"A. m e. {UJ} A. k e. {UJ} ( {FM} D {FK} ) < {r}"


A1 = "( ph /\\ x e. RR+ )"
A2 = f"( {A1} /\\ j e. Z )"
A3 = f"( {A2} /\\ {pj(H2)} )"
A4 = f"( {A3} /\\ ( m e. {UJ} /\\ k e. {UJ} ) )"
DJM = f"( {FJ} D {FM} )"
DJK = f"( {FJ} D {FK} )"
DMK = f"( {FM} D {FK} )"
SUM = f"( {DJM} +e {DJK} )"
B1 = "( ph /\\ y e. RR+ )"
B2 = f"( {B1} /\\ j e. Z )"
LHS = f"A. y e. RR+ E. j e. Z {pj('y')}"
RHS = f"A. x e. RR+ E. j e. Z {qj('x')}"


def xcl(name, ctx, a, b, fd, fa, fb):
    """Returns steps proving that a distance is an extended real."""
    return [
        (name + "i", "xmetcl", "", f"|- ( ( {XM} /\\ {a} e. X /\\ {b} e. X )"
         f" -> ( {a} D {b} ) e. RR* )"),
        (name, "syl3anc", f"{fd} {fa} {fb} {name}i"),
    ]


cauf2 = dict(
    label="cauf2", lean="Metric.cauchySeq__iff", module=CAUCHY,
    text="Express the property \" ` F ` is a Cauchy sequence of metric "
    "` D ` \" by requiring that any two late terms are close, for a "
    "function ` F ` .  Compare ~ iscauf and ~ iscau3 .",
    hyps=[
        ("1", "|- Z = ( ZZ>= ` M )"),
        ("2", f"|- ( ph -> {XM} )"),
        ("3", "|- ( ph -> M e. ZZ )"),
        ("4", "|- ( ph -> F : Z --> X )"),
    ],
    concl=f"|- ( ph -> ( F e. ( Cau ` D ) <-> {RHS} ) )",
    steps=[
        ("ek", "eqidd", "", f"|- ( ( ph /\\ n e. Z ) -> {FN} = {FN} )"),
        ("ej", "eqidd", "", f"|- ( ( ph /\\ j e. Z ) -> {FJ} = {FJ} )"),
        ("ic", "iscauf", "1 2 3 ek ej 4",
         f"|- ( ph -> ( F e. ( Cau ` D ) <-> {LHS} ) )"),
        # Forward direction, in the context A4.
        ("d4", "ad4antr", "2", f"|- ( {A4} -> {XM} )"),
        ("f4", "ad4antr", "4", f"|- ( {A4} -> F : Z --> X )"),
        ("x1", "simpr", "", f"|- ( {A1} -> x e. RR+ )"),
        ("x4", "ad3antrrr", "x1", f"|- ( {A4} -> x e. RR+ )"),
        ("j2", "simpr", "", f"|- ( {A2} -> j e. Z )"),
        ("j4", "ad2antrr", "j2", f"|- ( {A4} -> j e. Z )"),
        ("p4", "simplr", "", f"|- ( {A4} -> {pj(H2)} )"),
        ("m4", "simprl", "", f"|- ( {A4} -> m e. {UJ} )"),
        ("k4", "simprr", "", f"|- ( {A4} -> k e. {UJ} )"),
        ("mzi", "uztrn2", "1", f"|- ( ( j e. Z /\\ m e. {UJ} ) -> m e. Z )"),
        ("mz", "syl2anc", "j4 m4 mzi"),
        ("kzi", "uztrn2", "1", f"|- ( ( j e. Z /\\ k e. {UJ} ) -> k e. Z )"),
        ("kz", "syl2anc", "j4 k4 kzi"),
        ("fj", "ffvelcdmd", "f4 j4", f"|- ( {A4} -> {FJ} e. X )"),
        ("fm", "ffvelcdmd", "f4 mz", f"|- ( {A4} -> {FM} e. X )"),
        ("fk", "ffvelcdmd", "f4 kz", f"|- ( {A4} -> {FK} e. X )"),
        ("e1", "fveq2", "", f"|- ( n = m -> {FN} = {FM} )"),
        ("e2", "oveq2d", "e1", f"|- ( n = m -> ( {FJ} D {FN} ) = {DJM} )"),
        ("e3", "breq1d", "e2", f"|- ( n = m -> ( ( {FJ} D {FN} ) < {H2} "
         f"<-> {DJM} < {H2} ) )"),
        ("rv", "rspcv", "e3", f"|- ( m e. {UJ} -> ( {pj(H2)} -> "
         f"{DJM} < {H2} ) )"),
        ("am", "sylc", "m4 p4 rv"),
        ("f1", "fveq2", "", f"|- ( n = k -> {FN} = {FK} )"),
        ("f2", "oveq2d", "f1", f"|- ( n = k -> ( {FJ} D {FN} ) = {DJK} )"),
        ("f3", "breq1d", "f2", f"|- ( n = k -> ( ( {FJ} D {FN} ) < {H2} "
         f"<-> {DJK} < {H2} ) )"),
        ("rk", "rspcv", "f3", f"|- ( k e. {UJ} -> ( {pj(H2)} -> "
         f"{DJK} < {H2} ) )"),
        ("ak", "sylc", "k4 p4 rk"),
    ] + xcl("cjm", A4, FJ, FM, "d4", "fj", "fm")
    + xcl("cjk", A4, FJ, FK, "d4", "fj", "fk")
    + xcl("cmk", A4, FM, FK, "d4", "fm", "fk") + [
        ("hp", "rphalfcld", "x4"),
        ("hx", "rpxrd", "hp"),
        ("tri", "xmettri2", "", f"|- ( ( {XM} /\\ ( {FJ} e. X /\\ "
         f"{FM} e. X /\\ {FK} e. X ) ) -> {DMK} <_ {SUM} )"),
        ("t", "syl13anc", "d4 fj fm fk tri"),
        ("l2i", "xlt2add", "", f"|- ( ( ( {DJM} e. RR* /\\ {DJK} e. RR* ) "
         f"/\\ ( {H2} e. RR* /\\ {H2} e. RR* ) ) -> ( ( {DJM} < {H2} /\\ "
         f"{DJK} < {H2} ) -> {SUM} < ( {H2} +e {H2} ) ) )"),
        ("l2", "syl22anc", "cjm cjk hx hx l2i"),
        ("lt", "mp2and", "am ak l2"),
        ("xre", "rpred", "x4"),
        ("hr", "rehalfcld", "xre"),
        ("xa", "rexaddd", "hr hr", f"|- ( {A4} -> ( {H2} +e {H2} ) = "
         f"( {H2} + {H2} ) )"),
        ("xc", "rpcnd", "x4"),
        ("twi", "2halves", "", f"|- ( x e. CC -> ( {H2} + {H2} ) = x )"),
        ("tw", "syl", "xc twi"),
        ("xe", "eqtrd", "xa tw"),
        ("lte", "breqtrd", "lt xe"),
        ("s", "xaddcld", "cjm cjk"),
        ("xx", "rpxrd", "x4"),
        ("fini", "xrlelttr", "", f"|- ( ( {DMK} e. RR* /\\ {SUM} e. RR* "
         f"/\\ x e. RR* ) -> ( ( {DMK} <_ {SUM} /\\ {SUM} < x ) -> "
         f"{DMK} < x ) )"),
        ("fin3", "syl3anc", "cmk s xx fini"),
        ("fin", "mp2and", "t lte fin3"),
        ("qq", "ralrimivva", "fin", f"|- ( {A3} -> {qj('x')} )"),
        ("qe", "ex", "qq"),
        ("qr", "reximdva", "qe", f"|- ( {A1} -> ( E. j e. Z {pj(H2)} -> "
         f"E. j e. Z {qj('x')} ) )"),
        ("y1", "breq2", "", f"|- ( y = {H2} -> ( ( {FJ} D {FN} ) < y <-> "
         f"( {FJ} D {FN} ) < {H2} ) )"),
        ("y2", "ralbidv", "y1", f"|- ( y = {H2} -> ( {pj('y')} <-> "
         f"{pj(H2)} ) )"),
        ("y3", "rexbidv", "y2", f"|- ( y = {H2} -> ( E. j e. Z {pj('y')} "
         f"<-> E. j e. Z {pj(H2)} ) )"),
        ("yv", "rspcv", "y3", f"|- ( {H2} e. RR+ -> ( {LHS} -> "
         f"E. j e. Z {pj(H2)} ) )"),
        ("h1", "rphalfcld", "x1"),
        ("yh", "syl", "h1 yv"),
        ("fw1", "syld", "yh qr"),
        ("fw", "ralrimdva", "fw1", f"|- ( ph -> ( {LHS} -> {RHS} ) )"),
        # Backward direction.
        ("z1", "breq2", "", f"|- ( x = y -> ( {DMK} < x <-> {DMK} < y ) )"),
        ("z2", "ralbidv", "z1", f"|- ( x = y -> ( A. k e. {UJ} {DMK} < x "
         f"<-> A. k e. {UJ} {DMK} < y ) )"),
        ("z3", "ralbidv", "z2", f"|- ( x = y -> ( {qj('x')} <-> "
         f"{qj('y')} ) )"),
        ("z4", "rexbidv", "z3", f"|- ( x = y -> ( E. j e. Z {qj('x')} <-> "
         f"E. j e. Z {qj('y')} ) )"),
        ("zv", "rspcv", "z4", f"|- ( y e. RR+ -> ( {RHS} -> "
         f"E. j e. Z {qj('y')} ) )"),
        ("yb", "simpr", "", f"|- ( {B1} -> y e. RR+ )"),
        ("zy", "syl", "yb zv"),
        ("w1", "fveq2", "", f"|- ( m = j -> {FM} = {FJ} )"),
        ("w2", "oveq1d", "w1", f"|- ( m = j -> {DMK} = {DJK} )"),
        ("w3", "breq1d", "w2", f"|- ( m = j -> ( {DMK} < y <-> "
         f"{DJK} < y ) )"),
        ("w4", "ralbidv", "w3", f"|- ( m = j -> ( A. k e. {UJ} {DMK} < y "
         f"<-> A. k e. {UJ} {DJK} < y ) )"),
        ("wv", "rspcv", "w4", f"|- ( j e. {UJ} -> ( {qj('y')} -> "
         f"A. k e. {UJ} {DJK} < y ) )"),
        ("c1", "fveq2", "", f"|- ( k = n -> {FK} = {FN} )"),
        ("c2", "oveq2d", "c1", f"|- ( k = n -> {DJK} = ( {FJ} D {FN} ) )"),
        ("c3", "breq1d", "c2", f"|- ( k = n -> ( {DJK} < y <-> "
         f"( {FJ} D {FN} ) < y ) )"),
        ("cv", "cbvralvw", "c3", f"|- ( A. k e. {UJ} {DJK} < y <-> "
         f"{pj('y')} )"),
        ("jb", "simpr", "", f"|- ( {B2} -> j e. Z )"),
        ("jm", "eleqtrdi", "jb 1", f"|- ( {B2} -> j e. ( ZZ>= ` M ) )"),
        ("jz", "eluzelz", "", f"|- ( j e. ( ZZ>= ` M ) -> j e. ZZ )"),
        ("jzz", "syl", "jm jz"),
        ("ju", "uzid", "", f"|- ( j e. ZZ -> j e. {UJ} )"),
        ("juu", "syl", "jzz ju"),
        ("wj0", "syl", "juu wv"),
        ("wj", "imbitrdi", "wj0 cv"),
        ("wr", "reximdva", "wj"),
        ("bw1", "syld", "zy wr"),
        ("bw", "ralrimdva", "bw1", f"|- ( ph -> ( {RHS} -> {LHS} ) )"),
        ("eq", "impbid", "fw bw"),
        ("qed", "bitrd", "ic eq"),
    ],
    dvlines=[
        "$d j k m n x y D $.", "$d j k m n x y F $.",
        "$d j k m n x y ph $.", "$d j k m n x y X $.",
        "$d j k m n x y Z $.", "$d j k m n x y M $.", "$d j k m n x y $.",
    ],
)

# Continuity at a point with a topological domain, Metric.continuousAt_iff'.
HJ = "( J e. ( TopOn ` Y ) /\\ D e. ( *Met ` X ) /\\ P e. Y )"
FP = "( F ` P )"
NJ = "( ( nei ` J ) ` { P } )"
NK = f"( ( nei ` K ) ` {{ {FP} }} )"
CNP = "F e. ( ( J CnP K ) ` P )"
G = f"( {HJ} /\\ F : Y --> X )"


def bx(r):
    """Returns the ball around ( F ` P ) of radius r."""
    return f"( {FP} ( ball ` D ) {r} )"


def ev(r):
    """Returns the neighborhood condition at radius r."""
    return f"A. y e. u ( ( F ` y ) D {FP} ) < {r}"


IC = f"A. v e. {NK} E. u e. {NJ} ( F \" u ) C_ v"
RC = f"A. x e. RR+ E. u e. {NJ} {ev('x')}"


def lemma(p, c, r, n):
    """Returns steps proving ( c -> ( ( F " u ) C_ ball <-> ev ) ).

    The dictionary n names earlier steps in context c for the metric,
    F : Y --> X, J e. Top, dom F = U. J, dom F = Y, ( F ` P ) e. X,
    the radius in RR+ and u in the neighborhoods of P.
    """
    c3 = f"( {c} /\\ y e. u )"
    return [
        (p + "ui", "eqid", "", "|- U. J = U. J"),
        (p + "uni", "neii1", p + "ui", f"|- ( ( J e. Top /\\ u e. {NJ} ) -> "
         "u C_ U. J )"),
        (p + "uu", "syl2anc", f"{n['t']} {n['u']} {p}uni"),
        (p + "ud", "sseqtrrd", f"{p}uu {n['du']}"),
        (p + "uy", "sseqtrd", f"{p}ud {n['df']}"),
        (p + "fu", "ffund", n["f"]),
        (p + "fii", "funimass4", "", f"|- ( ( Fun F /\\ u C_ dom F ) -> "
         f"( ( F \" u ) C_ {bx(r)} <-> A. y e. u ( F ` y ) e. {bx(r)} ) )"),
        (p + "fi", "syl2anc", f"{p}fu {p}ud {p}fii"),
        (p + "d3", "adantr", n["d"], f"|- ( {c3} -> {XM} )"),
        (p + "xr", "rpxrd", n["r"]),
        (p + "xr3", "adantr", p + "xr", f"|- ( {c3} -> {r} e. RR* )"),
        (p + "fp3", "adantr", n["fp"], f"|- ( {c3} -> {FP} e. X )"),
        (p + "f3", "adantr", n["f"], f"|- ( {c3} -> F : Y --> X )"),
        (p + "uy3", "adantr", p + "uy", f"|- ( {c3} -> u C_ Y )"),
        (p + "y3", "simpr", "", f"|- ( {c3} -> y e. u )"),
        (p + "yy", "sseldd", f"{p}uy3 {p}y3"),
        (p + "fy", "ffvelcdmd", f"{p}f3 {p}yy", f"|- ( {c3} -> ( F ` y ) "
         "e. X )"),
        (p + "ei", "elbl3", "", f"|- ( ( ( {XM} /\\ {r} e. RR* ) /\\ "
         f"( {FP} e. X /\\ ( F ` y ) e. X ) ) -> ( ( F ` y ) e. {bx(r)} "
         f"<-> ( ( F ` y ) D {FP} ) < {r} ) )"),
        (p + "e", "syl22anc", f"{p}d3 {p}xr3 {p}fp3 {p}fy {p}ei"),
        (p + "ra", "ralbidva", p + "e"),
        (p, "bitrd", f"{p}fi {p}ra"),
    ]


G1 = f"( {G} /\\ x e. RR+ )"
G2 = f"( {G1} /\\ u e. {NJ} )"
W1 = f"( {G} /\\ v e. {NK} )"
W2 = f"( {W1} /\\ r e. RR+ )"
W3 = f"( {W2} /\\ {bx('r')} C_ v )"
W4 = f"( {W3} /\\ u e. {NJ} )"

metcnpnei = dict(
    label="metcnpnei", lean="Metric.continuousAt__iff'", module=PDEFS,
    text="Two ways to say that a function from a topological space to a "
    "metric space is continuous at ` P ` : for every positive ` x ` , all "
    "points of some neighborhood of ` P ` are mapped closer than ` x ` to "
    "the image of ` P ` .  Compare ~ metcnp .",
    hyps=[("1", "|- K = ( MetOpen ` D )")],
    concl=f"|- ( {HJ} -> ( {CNP} <-> ( F : Y --> X /\\ {RC} ) ) )",
    steps=[
        ("hj", "simp1", "", f"|- ( {HJ} -> J e. ( TopOn ` Y ) )"),
        ("hd", "simp2", "", f"|- ( {HJ} -> {XM} )"),
        ("hp", "simp3", "", f"|- ( {HJ} -> P e. Y )"),
        ("hki", "mopntopon", "1", f"|- ( {XM} -> K e. ( TopOn ` X ) )"),
        ("hk", "syl", "hd hki"),
        ("cni", "iscnp4", "", f"|- ( ( J e. ( TopOn ` Y ) /\\ "
         f"K e. ( TopOn ` X ) /\\ P e. Y ) -> ( {CNP} <-> "
         f"( F : Y --> X /\\ {IC} ) ) )"),
        ("cn", "syl3anc", "hj hk hp cni"),
        ("gj", "simpl1", "", f"|- ( {G} -> J e. ( TopOn ` Y ) )"),
        ("gd", "simpl2", "", f"|- ( {G} -> {XM} )"),
        ("gp", "simpl3", "", f"|- ( {G} -> P e. Y )"),
        ("gf", "simpr", "", f"|- ( {G} -> F : Y --> X )"),
        ("gt", "topontop", "", "|- ( J e. ( TopOn ` Y ) -> J e. Top )"),
        ("gtt", "syl", "gj gt"),
        ("guy", "toponuni", "", "|- ( J e. ( TopOn ` Y ) -> Y = U. J )"),
        ("guu", "syl", "gj guy"),
        ("gdf", "fdmd", "gf"),
        ("gdu", "eqtrd", "gdf guu"),
        ("gfp", "ffvelcdmd", "gf gp", f"|- ( {G} -> {FP} e. X )"),
        # Forward direction, context G2.
        ("ad", "ad2antrr", "gd", f"|- ( {G2} -> {XM} )"),
        ("af", "ad2antrr", "gf", f"|- ( {G2} -> F : Y --> X )"),
        ("at", "ad2antrr", "gtt", f"|- ( {G2} -> J e. Top )"),
        ("adu", "ad2antrr", "gdu", f"|- ( {G2} -> dom F = U. J )"),
        ("adf", "ad2antrr", "gdf", f"|- ( {G2} -> dom F = Y )"),
        ("afp", "ad2antrr", "gfp", f"|- ( {G2} -> {FP} e. X )"),
        ("ax", "simplr", "", f"|- ( {G2} -> x e. RR+ )"),
        ("au", "simpr", "", f"|- ( {G2} -> u e. {NJ} )"),
    ] + lemma("la", G2, "x", dict(d="ad", f="af", t="at", du="adu",
                                  df="adf", fp="afp", r="ax", u="au")) + [
        ("bd", "adantr", "gd", f"|- ( {G1} -> {XM} )"),
        ("bfp", "adantr", "gfp", f"|- ( {G1} -> {FP} e. X )"),
        ("bx", "simpr", "", f"|- ( {G1} -> x e. RR+ )"),
        ("bni", "blnei", "1", f"|- ( ( {XM} /\\ {FP} e. X /\\ x e. RR+ ) -> "
         f"{bx('x')} e. {NK} )"),
        ("bn", "syl3anc", "bd bfp bx bni"),
        ("v1", "sseq2", "", f"|- ( v = {bx('x')} -> ( ( F \" u ) C_ v <-> "
         f"( F \" u ) C_ {bx('x')} ) )"),
        ("v2", "rexbidv", "v1", f"|- ( v = {bx('x')} -> ( E. u e. {NJ} "
         f"( F \" u ) C_ v <-> E. u e. {NJ} ( F \" u ) C_ {bx('x')} ) )"),
        ("vv", "rspcv", "v2", f"|- ( {bx('x')} e. {NK} -> ( {IC} -> "
         f"E. u e. {NJ} ( F \" u ) C_ {bx('x')} ) )"),
        ("s1", "syl", "bn vv"),
        ("rb", "rexbidva", "la"),
        ("s2", "sylibd", "s1 rb"),
        ("fw", "ralrimdva", "s2", f"|- ( {G} -> ( {IC} -> {RC} ) )"),
        # Backward direction, context W4.
        ("cd", "ad4antr", "gd", f"|- ( {W4} -> {XM} )"),
        ("cf", "ad4antr", "gf", f"|- ( {W4} -> F : Y --> X )"),
        ("ct", "ad4antr", "gtt", f"|- ( {W4} -> J e. Top )"),
        ("cdu", "ad4antr", "gdu", f"|- ( {W4} -> dom F = U. J )"),
        ("cdf", "ad4antr", "gdf", f"|- ( {W4} -> dom F = Y )"),
        ("cfp", "ad4antr", "gfp", f"|- ( {W4} -> {FP} e. X )"),
        ("r2", "simpr", "", f"|- ( {W2} -> r e. RR+ )"),
        ("cr", "ad2antrr", "r2", f"|- ( {W4} -> r e. RR+ )"),
        ("cu", "simpr", "", f"|- ( {W4} -> u e. {NJ} )"),
    ] + lemma("lb", W4, "r", dict(d="cd", f="cf", t="ct", du="cdu",
                                  df="cdf", fp="cfp", r="cr", u="cu")) + [
        ("im", "biimprd", "lb"),
        ("sb3", "simpr", "", f"|- ( {W3} -> {bx('r')} C_ v )"),
        ("sb", "adantr", "sb3", f"|- ( {W4} -> {bx('r')} C_ v )"),
        ("sti", "sstr2", "", f"|- ( ( F \" u ) C_ {bx('r')} -> "
         f"( {bx('r')} C_ v -> ( F \" u ) C_ v ) )"),
        ("stc", "com12", "sti"),
        ("st", "syl", "sb stc"),
        ("is", "syld", "im st"),
        ("ix", "reximdva", "is"),
        ("q1", "breq2", "", f"|- ( x = r -> ( ( ( F ` y ) D {FP} ) < x <-> "
         f"( ( F ` y ) D {FP} ) < r ) )"),
        ("q2", "ralbidv", "q1", f"|- ( x = r -> ( {ev('x')} <-> "
         f"{ev('r')} ) )"),
        ("q3", "rexbidv", "q2", f"|- ( x = r -> ( E. u e. {NJ} {ev('x')} "
         f"<-> E. u e. {NJ} {ev('r')} ) )"),
        ("qv", "rspcv", "q3", f"|- ( r e. RR+ -> ( {RC} -> "
         f"E. u e. {NJ} {ev('r')} ) )"),
        ("qr", "syl", "r2 qv"),
        ("qr3", "adantr", "qr", f"|- ( {W3} -> ( {RC} -> "
         f"E. u e. {NJ} {ev('r')} ) )"),
        ("w3", "syld", "qr3 ix"),
        ("w2", "ex", "w3"),
        ("w1", "rexlimdva", "w2"),
        ("nbi", "neibl", "1", f"|- ( ( {XM} /\\ {FP} e. X ) -> ( v e. {NK} "
         f"<-> ( v C_ X /\\ E. r e. RR+ {bx('r')} C_ v ) ) )"),
        ("wd", "adantr", "gd", f"|- ( {W1} -> {XM} )"),
        ("wfp", "adantr", "gfp", f"|- ( {W1} -> {FP} e. X )"),
        ("nb", "syl2anc", "wd wfp nbi"),
        ("wv", "simpr", "", f"|- ( {W1} -> v e. {NK} )"),
        ("nv", "mpbid", "wv nb"),
        ("ne", "simprd", "nv"),
        ("w0", "mpd", "ne w1"),
        ("bw", "ralrimdva", "w0", f"|- ( {G} -> ( {RC} -> {IC} ) )"),
        ("eq", "impbid", "fw bw"),
        ("pm", "pm5.32da", "eq"),
        ("qed", "bitrd", "cn pm"),
    ],
    dvlines=[
        "$d r u v x y D $.", "$d r u v x y F $.", "$d r u v x y J $.",
        "$d r u v x y K $.", "$d r u v x y P $.", "$d r u v x y X $.",
        "$d r u v x y Y $.", "$d r u v x y $.",
    ],
)

# Continuity everywhere, Metric.continuous_iff'.
HC = "( J e. ( TopOn ` Y ) /\\ D e. ( *Met ` X ) )"
GC = f"( ( {HC} /\\ F : Y --> X ) /\\ a e. Y )"
NA = "( ( nei ` J ) ` { a } )"
EA = f"A. x e. RR+ E. u e. {NA} A. y e. u ( ( F ` y ) D ( F ` a ) ) < x"

metcnnei = dict(
    label="metcnnei", lean="Metric.continuous__iff'", module=PDEFS,
    text="Two ways to say that a function from a topological space to a "
    "metric space is continuous, with neighborhoods in the domain.  "
    "Compare ~ metcn and ~ metcnpnei .",
    hyps=[("1", "|- K = ( MetOpen ` D )")],
    concl=f"|- ( {HC} -> ( F e. ( J Cn K ) <-> ( F : Y --> X /\\ "
    f"A. a e. Y {EA} ) ) )",
    steps=[
        ("hj", "simpl", "", f"|- ( {HC} -> J e. ( TopOn ` Y ) )"),
        ("hd", "simpr", "", f"|- ( {HC} -> {XM} )"),
        ("hki", "mopntopon", "1", f"|- ( {XM} -> K e. ( TopOn ` X ) )"),
        ("hk", "syl", "hd hki"),
        ("cni", "cncnp", "", f"|- ( ( J e. ( TopOn ` Y ) /\\ "
         "K e. ( TopOn ` X ) ) -> ( F e. ( J Cn K ) <-> ( F : Y --> X /\\ "
         "A. a e. Y F e. ( ( J CnP K ) ` a ) ) ) )"),
        ("cn", "syl2anc", "hj hk cni"),
        ("gj", "simplll", "", f"|- ( {GC} -> J e. ( TopOn ` Y ) )"),
        ("gd", "simpllr", "", f"|- ( {GC} -> {XM} )"),
        ("ga", "simpr", "", f"|- ( {GC} -> a e. Y )"),
        ("gf", "simplr", "", f"|- ( {GC} -> F : Y --> X )"),
        ("pi", "metcnpnei", "1", f"|- ( ( J e. ( TopOn ` Y ) /\\ {XM} /\\ "
         "a e. Y ) -> ( F e. ( ( J CnP K ) ` a ) <-> ( F : Y --> X /\\ "
         f"{EA} ) ) )"),
        ("p", "syl3anc", "gj gd ga pi"),
        ("b", "biantrurd", "gf", f"|- ( {GC} -> ( {EA} <-> "
         f"( F : Y --> X /\\ {EA} ) ) )"),
        ("e", "bitr4d", "p b"),
        ("ra", "ralbidva", "e"),
        ("pm", "pm5.32da", "ra"),
        ("qed", "bitrd", "cn pm"),
    ],
    dvlines=[
        "$d a u x y D $.", "$d a u x y F $.", "$d a u x y J $.",
        "$d a u x y K $.", "$d a u x y X $.", "$d a u x y Y $.",
        "$d a u x y $.",
    ],
)

ALL = [cauf2, metcnpnei, metcnnei]
