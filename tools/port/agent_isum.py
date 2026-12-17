"""Infinite series of complex and real numbers, from Mathlib's Summable,
HasSum and tsum lemmas, in the hypothesis style of isumadd and isermulc2."""
AUTHOR = "opus"
BASIC = "Mathlib.Topology.Algebra.InfiniteSum.Basic"
DEFS = "Mathlib.Topology.Algebra.InfiniteSum.Defs"
GROUP = "Mathlib.Topology.Algebra.InfiniteSum.Group"
ORDER = "Mathlib.Topology.Algebra.InfiniteSum.Order"
REAL = "Mathlib.Topology.Algebra.InfiniteSum.Real"
RING = "Mathlib.Topology.Algebra.InfiniteSum.Ring"
NORMED = "Mathlib.Analysis.Normed.Group.InfiniteSum"

P = "( ph /\\ k e. Z )"
PJ = "( ph /\\ j e. Z )"
Q = "( ( ph /\\ j e. Z ) /\\ k e. ( M ... j ) )"
FK = "( F ` k )"
GK = "( G ` k )"
HK = "( H ` k )"
SF = "seq M ( + , F )"
SG = "seq M ( + , G )"
SH = "seq M ( + , H )"
HZ = ("1", "|- Z = ( ZZ>= ` M )")
HM = ("2", "|- ( ph -> M e. ZZ )")


def dv(a, names):
    """Returns distinct variable lines between a and the given names."""
    return [f"$d {a} {v} $." for v in names.split()]


def todm(tag, src, ser, lim):
    """Steps from ( ph -> ser ~~> lim ) (step src) to convergence."""
    return [
        (tag + "r", "climrel", ""),
        (tag + "i", "releldmi", tag + "r",
         f"|- ( {ser} ~~> {lim} -> {ser} e. dom ~~> )"),
        (tag, "syl", f"{src} {tag}i"),
    ]


def fromdm(tag, src, ser):
    """Steps from ( ph -> ser e. dom ~~> ) (step src) to a limit."""
    return [
        (tag + "i", "climdm", "",
         f"|- ( {ser} e. dom ~~> <-> {ser} ~~> ( ~~> ` {ser} ) )"),
        (tag, "sylib", f"{src} {tag}i"),
    ]


def lim(ser):
    """The limit of a convergent sequence, as climdm writes it."""
    return f"( ~~> ` {ser} )"


def serop(label, lean, op, clim, ser):
    """The series of a termwise sum or difference converges to the sum or
    difference of the limits."""
    word = "sum" if op == "+" else "difference"
    return dict(
        label=label, lean=lean, module=BASIC if op == "+" else GROUP,
        text=f"The {word} of two convergent series converges to the "
        f"{word} of their limits.  Compare ~ isermulc2 .",
        hyps=[HZ, HM, ("3", f"|- ( ph -> {SF} ~~> A )"),
              ("4", f"|- ( ph -> {SG} ~~> B )"),
              ("5", f"|- ( {P} -> {FK} e. CC )"),
              ("6", f"|- ( {P} -> {GK} e. CC )"),
              ("7", f"|- ( {P} -> {HK} =\n      ( {FK} {op} {GK} ) )")],
        concl=f"|- ( ph -> {SH} ~~> ( A {op} B ) )",
        steps=[
            ("q1", "simpr", "", f"|- ( {Q} -> k e. ( M ... j ) )"),
            ("q2i", "elfzuz", "",
             "|- ( k e. ( M ... j ) -> k e. ( ZZ>= ` M ) )"),
            ("q2", "syl", "q1 q2i"),
            ("q3", "eleqtrrdi", "q2 1", f"|- ( {Q} -> k e. Z )"),
            ("q4", "simpll", "", f"|- ( {Q} -> ph )"),
            ("qf", "syl2anc", "q4 q3 5"),
            ("qg", "syl2anc", "q4 q3 6"),
            ("qh", "syl2anc", "q4 q3 7"),
            ("j1", "simpr", "", f"|- ( {PJ} -> j e. Z )"),
            ("j2", "eleqtrdi", "j1 1",
             f"|- ( {PJ} -> j e. ( ZZ>= ` M ) )"),
            ("sa", ser, "j2 qf qg qh"),
            ("sf", "serf", "1 2 5"),
            ("sfj", "ffvelcdmda", "sf",
             f"|- ( {PJ} -> ( {SF} ` j ) e. CC )"),
            ("sg", "serf", "1 2 6"),
            ("sgj", "ffvelcdmda", "sg",
             f"|- ( {PJ} -> ( {SG} ` j ) e. CC )"),
            ("hx", "seqex", "", f"|- {SH} e. _V"),
            ("hv", "a1i", "hx", f"|- ( ph -> {SH} e. _V )"),
            ("qed", clim, "1 2 3 hv 4 sfj sgj sa"),
        ],
        dvlines=["$d j k $."] + dv("j", "A B F G H M Z ph")
        + dv("k", "F G H M Z ph"),
    )


iseradd = serop("iseradd", "HasSum.add", "+", "climadd", "seradd")
isersub = serop("isersub", "HasSum.sub", "-", "climsub", "sersub")

DVK = dv("k", "A C F G M Z ph")

isermulc1 = dict(
    label="isermulc1", lean="HasSum.mul__right", module=RING,
    text="Multiplication of a convergent series by a constant on the "
    "right.  Compare ~ isermulc2 .",
    hyps=[HZ, HM, ("3", "|- ( ph -> C e. CC )"),
          ("4", f"|- ( ph -> {SF} ~~> A )"),
          ("5", f"|- ( {P} -> {FK} e. CC )"),
          ("6", f"|- ( {P} -> {GK} = ( {FK} x. C ) )")],
    concl=f"|- ( ph -> {SG} ~~> ( A x. C ) )",
    steps=[
        ("c", "adantr", "3", f"|- ( {P} -> C e. CC )"),
        ("m", "mulcomd", "5 c"),
        ("e", "eqtrd", "6 m"),
        ("l", "isermulc2", "1 2 3 4 5 e"),
        ("aci", "climcl", "", f"|- ( {SF} ~~> A -> A e. CC )"),
        ("ac", "syl", "4 aci"),
        ("cm", "mulcomd", "ac 3"),
        ("qed", "breqtrrd", "l cm"),
    ],
    dvlines=DVK,
)

iserdivc = dict(
    label="iserdivc", lean="HasSum.div__const", module=RING,
    text="Division of a convergent series by a nonzero constant.",
    hyps=[HZ, HM, ("3", "|- ( ph -> C e. CC )"),
          ("4", "|- ( ph -> C =/= 0 )"),
          ("5", f"|- ( ph -> {SF} ~~> A )"),
          ("6", f"|- ( {P} -> {FK} e. CC )"),
          ("7", f"|- ( {P} -> {GK} = ( {FK} / C ) )")],
    concl=f"|- ( ph -> {SG} ~~> ( A / C ) )",
    steps=[
        ("r", "reccld", "3 4"),
        ("c", "adantr", "3", f"|- ( {P} -> C e. CC )"),
        ("n", "adantr", "4", f"|- ( {P} -> C =/= 0 )"),
        ("d", "divrecd", "6 c n"),
        ("e", "eqtrd", "7 d"),
        ("l", "isermulc1", "1 2 r 5 6 e"),
        ("aci", "climcl", "", f"|- ( {SF} ~~> A -> A e. CC )"),
        ("ac", "syl", "5 aci"),
        ("dd", "divrecd", "ac 3 4"),
        ("qed", "breqtrrd", "l dd"),
    ],
    dvlines=DVK,
)

iserneg = dict(
    label="iserneg", lean="HasSum.neg", module=GROUP,
    text="The termwise negation of a convergent series converges to the "
    "negated limit.",
    hyps=[HZ, HM, ("3", f"|- ( ph -> {SF} ~~> A )"),
          ("4", f"|- ( {P} -> {FK} e. CC )"),
          ("5", f"|- ( {P} -> {GK} = -u {FK} )")],
    concl=f"|- ( ph -> {SG} ~~> -u A )",
    steps=[
        ("n1i", "neg1cn", ""),
        ("n1", "a1i", "n1i", "|- ( ph -> -u 1 e. CC )"),
        ("m", "mulm1d", "4"),
        ("e", "eqtr4d", "5 m"),
        ("l", "isermulc2", "1 2 n1 3 4 e"),
        ("aci", "climcl", "", f"|- ( {SF} ~~> A -> A e. CC )"),
        ("ac", "syl", "3 aci"),
        ("ma", "mulm1d", "ac"),
        ("qed", "breqtrd", "l ma"),
    ],
    dvlines=DVK,
)


def cvgop(label, lean, op, ref):
    """The series of a termwise sum or difference of two convergent
    series converges."""
    word = "sum" if op == "+" else "difference"
    return dict(
        label=label, lean=lean, module=BASIC if op == "+" else GROUP,
        text=f"The termwise {word} of two convergent series is a "
        "convergent series.",
        hyps=[HZ, HM, ("3", f"|- ( {P} -> {FK} e. CC )"),
              ("4", f"|- ( {P} -> {GK} e. CC )"),
              ("5", f"|- ( {P} -> {HK} =\n      ( {FK} {op} {GK} ) )"),
              ("6", f"|- ( ph -> {SF} e. dom ~~> )"),
              ("7", f"|- ( ph -> {SG} e. dom ~~> )")],
        concl=f"|- ( ph -> {SH} e. dom ~~> )",
        steps=fromdm("f", "6", SF) + fromdm("g", "7", SG) + [
            ("l", ref, "1 2 f g 3 4 5"),
        ] + todm("qed", "l", SH, f"( {lim(SF)} {op} {lim(SG)} )"),
        dvlines=dv("k", "F G H M Z ph"),
    )


cvgadd = cvgop("cvgadd", "Summable.add", "+", "iseradd")
cvgsub = cvgop("cvgsub", "Summable.sub", "-", "isersub")

cvgmulc2 = dict(
    label="cvgmulc2", lean="Summable.mul__left", module=RING,
    text="Multiplying the terms of a convergent series by a constant "
    "gives a convergent series.",
    hyps=[HZ, HM, ("3", "|- ( ph -> C e. CC )"),
          ("4", f"|- ( {P} -> {FK} e. CC )"),
          ("5", f"|- ( {P} -> {GK} = ( C x. {FK} ) )"),
          ("6", f"|- ( ph -> {SF} e. dom ~~> )")],
    concl=f"|- ( ph -> {SG} e. dom ~~> )",
    steps=fromdm("f", "6", SF) + [
        ("l", "isermulc2", "1 2 3 f 4 5"),
    ] + todm("qed", "l", SG, f"( C x. {lim(SF)} )"),
    dvlines=dv("k", "C F G M Z ph"),
)

R1 = f"( ph /\\ {SG} e. dom ~~> )"
R2 = f"( ph /\\ {SF} e. dom ~~> )"
RC = "( 1 / C )"

cvgmulc2b = dict(
    label="cvgmulc2b", lean="summable__mul__left__iff", module=RING,
    text="Multiplying the terms of a series by a nonzero constant does "
    "not change whether it converges.  Compare ~ cvgmulc2 .",
    hyps=[HZ, HM, ("3", "|- ( ph -> C e. CC )"),
          ("4", "|- ( ph -> C =/= 0 )"),
          ("5", f"|- ( {P} -> {FK} e. CC )"),
          ("6", f"|- ( {P} -> {GK} = ( C x. {FK} ) )")],
    concl=f"|- ( ph -> ( {SG} e. dom ~~> <-> {SF} e. dom ~~> ) )",
    steps=[
        ("c", "adantr", "3", f"|- ( {P} -> C e. CC )"),
        ("n", "adantr", "4", f"|- ( {P} -> C =/= 0 )"),
        ("gc", "mulcld", "c 5"),
        ("gcc", "eqeltrd", "6 gc"),
        ("e1", "divrec2d", "gcc c n"),
        ("e2", "oveq1d", "6",
         f"|- ( {P} -> ( {GK} / C ) = ( ( C x. {FK} ) / C ) )"),
        ("e3", "divcan3d", "5 c n"),
        ("e4", "eqtrd", "e2 e3"),
        ("e5", "eqtr3d", "e4 e1"),
        ("a2", "adantr", "2", f"|- ( {R1} -> M e. ZZ )"),
        ("ar", "reccld", "3 4"),
        ("a3", "adantr", "ar", f"|- ( {R1} -> {RC} e. CC )"),
        ("ag", "adantlr", "gcc",
         f"|- ( ( {R1} /\\ k e. Z ) -> {GK} e. CC )"),
        ("ae", "adantlr", "e5",
         f"|- ( ( {R1} /\\ k e. Z ) -> {FK} = ( {RC} x. {GK} ) )"),
        ("ad", "simpr", "", f"|- ( {R1} -> {SG} e. dom ~~> )"),
        ("fw", "cvgmulc2", "1 a2 a3 ag ae ad"),
        ("b2", "adantr", "2", f"|- ( {R2} -> M e. ZZ )"),
        ("b3", "adantr", "3", f"|- ( {R2} -> C e. CC )"),
        ("bf", "adantlr", "5",
         f"|- ( ( {R2} /\\ k e. Z ) -> {FK} e. CC )"),
        ("be", "adantlr", "6",
         f"|- ( ( {R2} /\\ k e. Z ) -> {GK} = ( C x. {FK} ) )"),
        ("bd", "simpr", "", f"|- ( {R2} -> {SF} e. dom ~~> )"),
        ("bw", "cvgmulc2", "1 b2 b3 bf be bd"),
        ("qed", "impbida", "fw bw"),
    ],
    dvlines=dv("k", "C F G M Z ph"),
)

cvgnegb = dict(
    label="cvgnegb", lean="summable__neg__iff", module=GROUP,
    text="Negating the terms of a series does not change whether it "
    "converges.",
    hyps=[HZ, HM, ("3", f"|- ( {P} -> {FK} e. CC )"),
          ("4", f"|- ( {P} -> {GK} = -u {FK} )")],
    concl=f"|- ( ph -> ( {SG} e. dom ~~> <-> {SF} e. dom ~~> ) )",
    steps=[
        ("n1i", "neg1cn", ""),
        ("n1", "a1i", "n1i", "|- ( ph -> -u 1 e. CC )"),
        ("n0i", "neg1ne0", ""),
        ("n0", "a1i", "n0i", "|- ( ph -> -u 1 =/= 0 )"),
        ("m", "mulm1d", "3"),
        ("e", "eqtr4d", "4 m"),
        ("qed", "cvgmulc2b", "1 2 n1 n0 3 e"),
    ],
    dvlines=dv("k", "F G M Z ph"),
)

cvgdivc = dict(
    label="cvgdivc", lean="Summable.div__const", module=RING,
    text="Dividing the terms of a convergent series by a nonzero "
    "constant gives a convergent series.",
    hyps=[HZ, HM, ("3", "|- ( ph -> C e. CC )"),
          ("4", "|- ( ph -> C =/= 0 )"),
          ("5", f"|- ( {P} -> {FK} e. CC )"),
          ("6", f"|- ( {P} -> {GK} = ( {FK} / C ) )"),
          ("7", f"|- ( ph -> {SF} e. dom ~~> )")],
    concl=f"|- ( ph -> {SG} e. dom ~~> )",
    steps=[
        ("r", "reccld", "3 4"),
        ("c", "adantr", "3", f"|- ( {P} -> C e. CC )"),
        ("n", "adantr", "4", f"|- ( {P} -> C =/= 0 )"),
        ("d", "divrec2d", "5 c n"),
        ("e", "eqtrd", "6 d"),
        ("qed", "cvgmulc2", "1 2 r 5 e 7"),
    ],
    dvlines=dv("k", "C F G M Z ph"),
)

# Sums ` sum_ k e. Z A ` with the hypotheses of isumadd.
HA = ("3", f"|- ( {P} -> {FK} = A )")
HAC = ("4", f"|- ( {P} -> A e. CC )")
HAR = ("4", f"|- ( {P} -> A e. RR )")
SA = "sum_ k e. Z A"
SB = "sum_ k e. Z B"
DVS = ["$d j k m F $.", "$d j k m G $.", "$d j k M $.", "$d j k ph $.",
       "$d j k m Z $.", "$d j A $.", "$d j B $."]
MZ = "( m e. Z |-> ( ( G ` m ) - ( F ` m ) ) )"


def hval(tag, mz, f, g, op):
    """Steps for ( P -> ( mz ` k ) = ( ( f ` k ) op ( g ` k ) ) ), given
    a step tag + 'c' with ( P -> ( ( f ` k ) op ( g ` k ) ) e. CC )."""
    return [
        (tag + "q", "eqid", "", f"|- {mz} = {mz}"),
        (tag + "1", "fveq2", "", f"|- ( m = k -> ( {f} ` m ) = ( {f} ` k ) )"),
        (tag + "2", "fveq2", "", f"|- ( m = k -> ( {g} ` m ) = ( {g} ` k ) )"),
        (tag + "3", "oveq12d", f"{tag}1 {tag}2",
         f"|- ( m = k -> ( ( {f} ` m ) {op} ( {g} ` m ) ) = "
         f"( ( {f} ` k ) {op} ( {g} ` k ) ) )"),
        (tag + "k", "simpr", "", f"|- ( {P} -> k e. Z )"),
        (tag, "fvmptd3", f"{tag}q {tag}3 {tag}k {tag}c"),
    ]


MS = "( m e. Z |-> ( ( F ` m ) - ( G ` m ) ) )"

isumsub = dict(
    label="isumsub", lean="Summable.tsum__sub", module=GROUP,
    text="Subtraction of infinite sums.  Compare ~ isumadd .",
    hyps=[HZ, HM, HA, HAC, ("5", f"|- ( {P} -> {GK} = B )"),
          ("6", f"|- ( {P} -> B e. CC )"),
          ("7", f"|- ( ph -> {SF} e. dom ~~> )"),
          ("8", f"|- ( ph -> {SG} e. dom ~~> )")],
    concl=f"|- ( ph -> sum_ k e. Z ( A - B ) = ( {SA} - {SB} ) )",
    steps=[
        ("fc", "eqeltrd", "3 4"),
        ("gc", "eqeltrd", "5 6"),
        ("hc", "subcld", "fc gc"),
    ] + hval("h", MS, "F", "G", "-") + [
        ("cf", "isumclim2", "1 2 3 4 7"),
        ("cg", "isumclim2", "1 2 5 6 8"),
        ("l", "isersub", "1 2 cf cg fc gc h"),
        ("ab", "oveq12d", "3 5",
         f"|- ( {P} -> ( {FK} - {GK} ) = ( A - B ) )"),
        ("ha", "eqtrd", "h ab"),
        ("abc", "subcld", "4 6"),
        ("qed", "isumclim", "1 2 ha abc l"),
    ],
    dvlines=DVS,
)

isumclimb = dict(
    label="isumclimb", lean="Summable.hasSum__iff", module=DEFS,
    text="A convergent series converges to ` B ` exactly when its sum "
    "is ` B ` .  Compare ~ isumclim and ~ isumclim2 .",
    hyps=[HZ, HM, HA, HAC, ("5", f"|- ( ph -> {SF} e. dom ~~> )")],
    concl=f"|- ( ph -> ( {SF} ~~> B <-> {SA} = B ) )",
    steps=[
        ("c", "isumclim2", "1 2 3 4 5"),
        ("f1", "adantr", "c", f"|- ( ( ph /\\ {SF} ~~> B ) -> {SF} ~~> {SA} )"),
        ("f2", "simpr", "", f"|- ( ( ph /\\ {SF} ~~> B ) -> {SF} ~~> B )"),
        ("fu", "climuni", "",
         f"|- ( ( {SF} ~~> {SA} /\\ {SF} ~~> B ) -> {SA} = B )"),
        ("fw", "syl2anc", "f1 f2 fu"),
        ("b1", "adantr", "c", f"|- ( ( ph /\\ {SA} = B ) -> {SF} ~~> {SA} )"),
        ("b2", "simpr", "", f"|- ( ( ph /\\ {SA} = B ) -> {SA} = B )"),
        ("bw", "breqtrd", "b1 b2"),
        ("qed", "impbida", "fw bw"),
    ],
    dvlines=dv("k", "B F M Z ph"),
)

FN = "( F ` N )"

iserfvle = dict(
    label="iserfvle", lean="le__hasSum", module=ORDER,
    text="A term of a convergent series of nonnegative real numbers is "
    "at most its limit.  Mathlib only needs the other terms to be "
    "nonnegative.  Compare ~ climserle .",
    hyps=[HZ, HM, ("3", f"|- ( ph -> {SF} ~~> A )"),
          ("4", f"|- ( {P} -> {FK} e. RR )"),
          ("5", f"|- ( {P} -> 0 <_ {FK} )"),
          ("6", "|- ( ph -> N e. Z )")],
    concl=f"|- ( ph -> {FN} <_ A )",
    steps=[
        ("fc", "recnd", "4"),
        ("e", "eqidd", "", f"|- ( {P} -> {FK} = {FK} )"),
        ("s", "isumclim", "1 2 e fc 3"),
    ] + todm("d", "3", SF, "A") + [
        ("sfi", "snfi", "", "|- { N } e. Fin"),
        ("sf", "a1i", "sfi", "|- ( ph -> { N } e. Fin )"),
        ("ss", "snssd", "6"),
        ("l", "isumless", "1 2 sf ss e 4 5 d"),
        ("fq", "fveq2", "", f"|- ( k = N -> {FK} = {FN} )"),
        ("fe", "eleq1d", "fq", f"|- ( k = N -> ( {FK} e. CC <-> {FN} e. CC ) )"),
        ("fa", "ralrimiva", "fc"),
        ("fn", "rspcdva", "fe fa 6"),
        ("sni", "sumsn", "fq",
         f"|- ( ( N e. Z /\\ {FN} e. CC ) -> sum_ k e. {{ N }} {FK} = {FN} )"),
        ("sn", "syl2anc", "6 fn sni"),
        ("l2", "eqbrtrrd", "sn l"),
        ("qed", "breqtrd", "l2 s"),
    ],
    dvlines=dv("k", "F M N Z ph"),
)

HN = ("7", "|- ( k = N -> A = B )")
HNZ = ("8", "|- ( ph -> N e. Z )")


def atn(tag, stmt_k, stmt_n, src, eqref, nz):
    """Steps ( ph -> stmt_n ) from ( P -> stmt_k ) (step src) at k = N,
    with eqref giving ( k = N -> ( stmt_k <-> stmt_n ) )."""
    return [
        (tag + "a", "ralrimiva", src),
        (tag, "rspcdva", f"{eqref} {tag}a {nz}"),
    ]


isumgt0 = dict(
    label="isumgt0", lean="Summable.tsum__pos", module=ORDER,
    text="A convergent series of nonnegative real numbers with a "
    "positive term has a positive sum.  Compare ~ isumge0 .",
    hyps=[HZ, HM, HA, HAR, ("5", f"|- ( {P} -> 0 <_ A )"),
          ("6", f"|- ( ph -> {SF} e. dom ~~> )"), HN, HNZ,
          ("9", "|- ( ph -> 0 < B )")],
    concl=f"|- ( ph -> 0 < {SA} )",
    steps=[
        ("ac", "recnd", "4"),
        ("fr", "eqeltrd", "3 4"),
        ("f0", "breqtrrd", "5 3"),
        ("cv", "isumclim2", "1 2 3 ac 6"),
        ("le", "iserfvle", "1 2 cv fr f0 8"),
        ("fq", "fveq2", "", f"|- ( k = N -> {FK} = {FN} )"),
        ("fe", "eqeq12d", "fq 7"),
    ] + atn("fn", "", "", "3", "fe", "8") + [
        ("le2", "eqbrtrrd", "fn le"),
        ("be", "eleq1d", "7", "|- ( k = N -> ( A e. RR <-> B e. RR ) )"),
    ] + atn("br", "", "", "4", "be", "8") + [
        ("sr", "isumrecl", "1 2 3 4 6"),
        ("z", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("qed", "ltletrd", "z br sr 9 le2"),
    ],
    dvlines=dv("k", "B F M N Z ph"),
)

HB = ("5", f"|- ( {P} -> {GK} = B )")
HBR = ("6", f"|- ( {P} -> B e. RR )")

isumlt = dict(
    label="isumlt", lean="Summable.tsum__lt__tsum", module=ORDER,
    text="Strict comparison of infinite sums: if every term of a "
    "convergent real series is at most the corresponding term of "
    "another, and one is strictly smaller, then so is the sum.  "
    "Compare ~ isumle .",
    hyps=[HZ, HM, HA, HAR, HB, HBR,
          ("7", f"|- ( {P} -> A <_ B )"),
          ("8", f"|- ( ph -> {SF} e. dom ~~> )"),
          ("9", f"|- ( ph -> {SG} e. dom ~~> )"),
          ("10", "|- ( k = N -> A = C )"),
          ("11", "|- ( k = N -> B = D )"),
          ("12", "|- ( ph -> N e. Z )"),
          ("13", "|- ( ph -> C < D )")],
    concl=f"|- ( ph -> {SA} < {SB} )",
    steps=[
        ("ac", "recnd", "4"),
        ("bc", "recnd", "6"),
        ("fc", "eqeltrd", "3 ac"),
        ("gc", "eqeltrd", "5 bc"),
        ("hc", "subcld", "gc fc"),
    ] + hval("h", MZ, "G", "F", "-") + [
        ("hd", "cvgsub", "1 2 gc fc h 9 8"),
        ("ba", "oveq12d", "5 3",
         f"|- ( {P} -> ( {GK} - {FK} ) = ( B - A ) )"),
        ("ha", "eqtrd", "h ba"),
        ("br", "resubcld", "6 4"),
        ("b0i", "subge0d", "6 4"),
        ("b0", "mpbird", "7 b0i"),
        ("sb", "oveq12d", "11 10",
         "|- ( k = N -> ( B - A ) = ( D - C ) )"),
        ("ce", "eleq1d", "10", "|- ( k = N -> ( A e. RR <-> C e. RR ) )"),
    ] + atn("cr", "", "", "4", "ce", "12") + [
        ("de", "eleq1d", "11", "|- ( k = N -> ( B e. RR <-> D e. RR ) )"),
    ] + atn("dr", "", "", "6", "de", "12") + [
        ("dci", "posdifd", "cr dr"),
        ("dc", "mpbid", "13 dci"),
        ("g0", "isumgt0", "1 2 ha br b0 hd sb 12 dc"),
        ("ss", "isumsub", "1 2 5 bc 3 ac 9 8"),
        ("g1", "breqtrd", "g0 ss"),
        ("sa", "isumrecl", "1 2 3 4 8"),
        ("sbr", "isumrecl", "1 2 5 6 9"),
        ("qi", "posdifd", "sa sbr"),
        ("qed", "mpbird", "g1 qi"),
    ],
    dvlines=DVS + dv("k", "C D N") + ["$d m k $.", "$d m M $.",
                                      "$d m ph $."],
)

G0 = "( ( ZZ>= ` M ) X. { 0 } )"
G0K = f"( {G0} ` k )"

isumle0 = dict(
    label="isumle0", lean="tsum__nonpos", module=ORDER,
    text="An infinite sum of nonpositive terms is nonpositive.  "
    "Compare ~ isumge0 .",
    hyps=[HZ, HM, HA, HAR, ("5", f"|- ( {P} -> A <_ 0 )"),
          ("6", f"|- ( ph -> {SF} e. dom ~~> )")],
    concl=f"|- ( ph -> {SA} <_ 0 )",
    steps=[
        ("zi", "serclim0", "", f"|- ( M e. ZZ -> seq M ( + , {G0} ) ~~> 0 )"),
        ("zl", "syl", "2 zi"),
    ] + todm("zd", "zl", f"seq M ( + , {G0} )", "0") + [
        ("k1", "simpr", "", f"|- ( {P} -> k e. Z )"),
        ("ku", "eleqtrdi", "k1 1", f"|- ( {P} -> k e. ( ZZ>= ` M ) )"),
        ("c0", "c0ex", ""),
        ("fci", "fvconst2", "c0",
         f"|- ( k e. ( ZZ>= ` M ) -> {G0K} = 0 )"),
        ("gk", "syl", "ku fci"),
        ("z", "0red", "", f"|- ( {P} -> 0 e. RR )"),
        ("le", "isumle", "1 2 3 4 gk z 5 6 zd"),
        ("zs", "eqimssi", "1"),
        ("zo", "orci", "zs",
         "|- ( Z C_ ( ZZ>= ` M ) \\/ Z e. Fin )"),
        ("zz", "sumz", "", "|- ( ( Z C_ ( ZZ>= ` M ) \\/ Z e. Fin ) -> "
         "sum_ k e. Z 0 = 0 )"),
        ("z0", "ax-mp", "zo zz"),
        ("qed", "breqtrdi", "le z0"),
    ],
    dvlines=dv("k", "F M Z ph"),
)

T = "( ph /\\ A. j e. Z ( F ` j ) = 0 )"
S0 = f"( ph /\\ {SF} ~~> 0 )"
U = f"( {S0} /\\ j e. Z )"
FJ = "( F ` j )"

isereq0 = dict(
    label="isereq0", lean="hasSum__zero__iff__of__nonneg", module=ORDER,
    text="A series of nonnegative real numbers converges to zero exactly "
    "when all its terms are zero.",
    hyps=[HZ, HM, ("3", f"|- ( {P} -> {FK} e. RR )"),
          ("4", f"|- ( {P} -> 0 <_ {FK} )")],
    concl=f"|- ( ph -> ( {SF} ~~> 0 <-> A. k e. Z {FK} = 0 ) )",
    steps=[
        # Forward: every term is at most the limit 0.
        ("u2", "adantr", "2", f"|- ( {S0} -> M e. ZZ )"),
        ("u2b", "adantr", "u2", f"|- ( {U} -> M e. ZZ )"),
        ("u3", "simplr", "", f"|- ( {U} -> {SF} ~~> 0 )"),
        ("u4a", "adantlr", "3",
         f"|- ( ( {S0} /\\ k e. Z ) -> {FK} e. RR )"),
        ("u4", "adantlr", "u4a", f"|- ( ( {U} /\\ k e. Z ) -> {FK} e. RR )"),
        ("u5a", "adantlr", "4",
         f"|- ( ( {S0} /\\ k e. Z ) -> 0 <_ {FK} )"),
        ("u5", "adantlr", "u5a",
         f"|- ( ( {U} /\\ k e. Z ) -> 0 <_ {FK} )"),
        ("uj", "simpr", "", f"|- ( {U} -> j e. Z )"),
        ("ule", "iserfvle", "1 u2b u3 u4 u5 uj"),
        ("fq", "fveq2", "", f"|- ( k = j -> {FK} = {FJ} )"),
        ("fre", "eleq1d", "fq", f"|- ( k = j -> ( {FK} e. RR <-> {FJ} e. RR ) )"),
        ("fra", "ralrimiva", "3"),
        ("frb", "ad2antrr", "fra", f"|- ( {U} -> A. k e. Z {FK} e. RR )"),
        ("ufr", "rspcdva", "fre frb uj"),
        ("f0e", "breq2d", "fq", f"|- ( k = j -> ( 0 <_ {FK} <-> 0 <_ {FJ} ) )"),
        ("f0a", "ralrimiva", "4"),
        ("f0b", "ad2antrr", "f0a", f"|- ( {U} -> A. k e. Z 0 <_ {FK} )"),
        ("uf0", "rspcdva", "f0e f0b uj"),
        ("uz", "0red", "", f"|- ( {U} -> 0 e. RR )"),
        ("ut", "letri3d", "ufr uz"),
        ("uc", "jca", "ule uf0"),
        ("ueq", "mpbird", "uc ut"),
        ("fw", "ralrimiva", "ueq"),
        # Backward: the partial sums are those of the zero series.
        ("t1", "simpr", "", f"|- ( {T} -> A. j e. Z {FJ} = 0 )"),
        ("t2", "adantr", "2", f"|- ( {T} -> M e. ZZ )"),
        ("tk", "simpr", "",
         f"|- ( ( {T} /\\ k e. ( ZZ>= ` M ) ) -> k e. ( ZZ>= ` M ) )"),
        ("tkz", "eleqtrrdi", "tk 1",
         f"|- ( ( {T} /\\ k e. ( ZZ>= ` M ) ) -> k e. Z )"),
        ("ta", "adantr", "t1",
         f"|- ( ( {T} /\\ k e. ( ZZ>= ` M ) ) -> A. j e. Z {FJ} = 0 )"),
        ("jq", "fveq2", "", f"|- ( j = k -> {FJ} = {FK} )"),
        ("je", "eqeq1d", "jq", f"|- ( j = k -> ( {FJ} = 0 <-> {FK} = 0 ) )"),
        ("tf", "rspcdva", "je ta tkz"),
        ("c0", "c0ex", ""),
        ("fci", "fvconst2", "c0",
         f"|- ( k e. ( ZZ>= ` M ) -> {G0K} = 0 )"),
        ("tg", "syl", "tk fci"),
        ("te", "eqtr4d", "tf tg"),
        ("ts", "seqfeq", "t2 te", f"|- ( {T} -> {SF} = seq M ( + , {G0} ) )"),
        ("zi", "serclim0", "", f"|- ( M e. ZZ -> seq M ( + , {G0} ) ~~> 0 )"),
        ("zl", "syl", "t2 zi"),
        ("bw", "eqbrtrd", "ts zl"),
        ("ib", "impbida", "fw bw"),
        ("cb", "cbvralvw", "je",
         f"|- ( A. j e. Z {FJ} = 0 <-> A. k e. Z {FK} = 0 )"),
        ("qed", "bitrdi", "ib cb"),
    ],
    dvlines=["$d j k $."] + dv("j", "F M Z ph") + dv("k", "F M Z ph"),
)

HC = ("5", "|- ( ph -> C e. RR )")
HSC = ("6", f"|- ( {PJ} -> ( {SF} ` j ) <_ C )")
EX = f"E. x e. RR A. j e. Z ( {SF} ` j ) <_ x"

cvgub = dict(
    label="cvgub", lean="summable__of__sum__range__le", module=REAL,
    text="A series of nonnegative real numbers whose partial sums are "
    "bounded above converges.  Compare ~ isumsup2 .",
    hyps=[HZ, HM, ("3", f"|- ( {P} -> {FK} e. RR )"),
          ("4", f"|- ( {P} -> 0 <_ {FK} )"), HC, HSC],
    concl=f"|- ( ph -> {SF} e. dom ~~> )",
    steps=[
        ("gq", "eqid", "", f"|- {SF} = {SF}"),
        ("e", "eqidd", "", f"|- ( {P} -> {FK} = {FK} )"),
        ("ra", "ralrimiva", "6"),
        ("xb", "breq2", "",
         f"|- ( x = C -> ( ( {SF} ` j ) <_ x <-> ( {SF} ` j ) <_ C ) )"),
        ("xr", "ralbidv", "xb",
         f"|- ( x = C -> ( A. j e. Z ( {SF} ` j ) <_ x <-> "
         f"A. j e. Z ( {SF} ` j ) <_ C ) )"),
        ("xe", "rspcev", "xr",
         f"|- ( ( C e. RR /\\ A. j e. Z ( {SF} ` j ) <_ C ) -> {EX} )"),
        ("ex", "syl2anc", "5 ra xe"),
        ("l", "isumsup2", "1 gq 2 e 3 4 ex"),
    ] + todm("qed", "l", SF, f"sup ( ran {SF} , RR , < )"),
    dvlines=["$d j k $.", "$d j x $.", "$d k x $."] + dv("j", "C F M Z ph")
    + dv("k", "F M Z ph") + dv("x", "C F M Z ph"),
)

ZC = "( Z X. { C } )"

isumlub = dict(
    label="isumlub", lean="Real.tsum__le__of__sum__range__le", module=REAL,
    text="An upper bound of the partial sums of a series of nonnegative "
    "real numbers is an upper bound of its sum.  Compare ~ cvgub .",
    hyps=[HZ, HM, HA, HAR, ("5", f"|- ( {P} -> 0 <_ A )"),
          ("6", "|- ( ph -> C e. RR )"),
          ("7", f"|- ( {PJ} -> ( {SF} ` j ) <_ C )")],
    concl=f"|- ( ph -> {SA} <_ C )",
    steps=[
        ("ac", "recnd", "4"),
        ("fr", "eqeltrd", "3 4"),
        ("f0", "breqtrrd", "5 3"),
        ("d", "cvgub", "1 2 fr f0 6 7"),
        ("cv", "isumclim2", "1 2 3 ac d"),
        ("zs", "eqimss2i", "1"),
        ("fv", "fvex", "", "|- ( ZZ>= ` M ) e. _V"),
        ("zv", "eqeltri", "1 fv"),
        ("cci", "climconst2", "zs zv",
         f"|- ( ( C e. CC /\\ M e. ZZ ) -> {ZC} ~~> C )"),
        ("cc", "recnd", "6"),
        ("cl", "syl2anc", "cc 2 cci"),
        ("sr", "serfre", "1 2 fr"),
        ("sj", "ffvelcdmda", "sr", f"|- ( {PJ} -> ( {SF} ` j ) e. RR )"),
        ("jc", "adantr", "6", f"|- ( {PJ} -> C e. RR )"),
        ("jz", "simpr", "", f"|- ( {PJ} -> j e. Z )"),
        ("jvi", "fvconst2g", "",
         f"|- ( ( C e. RR /\\ j e. Z ) -> ( {ZC} ` j ) = C )"),
        ("jv", "syl2anc", "jc jz jvi"),
        ("jr", "eqeltrd", "jv jc"),
        ("jl", "breqtrrd", "7 jv"),
        ("qed", "climle", "1 2 cv cl sj jr jl"),
    ],
    dvlines=["$d j k $."] + dv("j", "A C F M Z ph") + dv("k", "C F M Z ph"),
)

isumabs = dict(
    label="isumabs", lean="norm__tsum__le__tsum__norm", module=NORMED,
    text="Triangle inequality for an absolutely convergent infinite sum.  "
    "Compare ~ fsumabs and ~ iserabs .",
    hyps=[HZ, HM, HA, HAC, ("5", f"|- ( {P} -> {GK} = ( abs ` A ) )"),
          ("6", f"|- ( ph -> {SG} e. dom ~~> )")],
    concl=f"|- ( ph -> ( abs ` {SA} ) <_ sum_ k e. Z ( abs ` A ) )",
    steps=[
        ("fc", "eqeltrd", "3 4"),
        ("fa", "fveq2d", "3", f"|- ( {P} -> ( abs ` {FK} ) = ( abs ` A ) )"),
        ("g2", "eqtr4d", "5 fa"),
        ("df", "abscvgcvg", "1 2 g2 fc 6"),
        ("cf", "isumclim2", "1 2 3 4 df"),
        ("ar", "abscld", "4"),
        ("acc", "recnd", "ar"),
        ("cg", "isumclim2", "1 2 5 acc 6"),
        ("qed", "iserabs", "1 cf cg 2 fc g2"),
    ],
    dvlines=dv("k", "F G M Z ph"),
)

ALL = [iseradd, isersub, isermulc1, iserdivc, iserneg, cvgadd, cvgsub,
       cvgmulc2, cvgmulc2b, cvgnegb, cvgdivc, isumsub, isumclimb, iserfvle,
       isumgt0, isumlt, isumle0, isereq0, cvgub, isumlub, isumabs]
