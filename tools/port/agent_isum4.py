"""Infinite series, a fourth pass: comparison with a bounding series, the
geometric series with ratio one half in limit form and over tails, and a
bound for the sum of a geometric series, in the hypothesis style of isumle,
geolim and cvggeohalf."""
AUTHOR = "opus"
SBASIC = "Mathlib.Analysis.SpecificLimits.Basic"
SNORMED = "Mathlib.Analysis.SpecificLimits.Normed"
NORMED = "Mathlib.Analysis.Normed.Group.InfiniteSum"

P = "( ph /\\ k e. Z )"
U = "( ph /\\ k e. ( ZZ>= ` M ) )"
FK = "( F ` k )"
GK = "( G ` k )"
SF = "seq M ( + , F )"
SG = "seq M ( + , G )"
HZ = ("1", "|- Z = ( ZZ>= ` M )")
HM = ("2", "|- ( ph -> M e. ZZ )")
HALF = "( 1 / 2 )"
HN = "( n e. NN0 |-> ( ( 1 / 2 ) ^ n ) )"
T = "( T. /\\ k e. NN0 )"


def dv(a, names):
    """Returns distinct variable lines between a and the given names."""
    return [f"$d {a} {v} $." for v in names.split()]


def hval(tag, ctx):
    """Steps for ( ctx -> ( HN ` k ) = ( ( 1 / 2 ) ^ k ) ), given a step
    hc for halfcn and a step tag + k for k e. NN0 under ctx."""
    return [
        (tag + "h", "a1i", "hc", f"|- ( {ctx} -> {HALF} e. CC )"),
        (tag + "c", "expcld", f"{tag}h {tag}k"),
        (tag + "q", "eqid", "", f"|- {HN} = {HN}"),
        (tag + "s", "oveq2", "",
         f"|- ( n = k -> ( {HALF} ^ n ) = ( {HALF} ^ k ) )"),
        (tag, "fvmptd3", f"{tag}q {tag}s {tag}k {tag}c"),
    ]


# Steps proving |- ( abs ` ( 1 / 2 ) ) < 1 as step "lti".
HALFLT = [
    ("h0", "halfge0", ""),
    ("hr", "halfre", ""),
    ("ai", "absidi", "hr",
     f"|- ( 0 <_ {HALF} -> ( abs ` {HALF} ) = {HALF} )"),
    ("a", "ax-mp", "h0 ai"),
    ("h1", "halflt1", ""),
    ("lti", "eqbrtri", "a h1"),
]

H = "( n e. Z |-> ( abs ` ( F ` n ) ) )"
HK = f"( {H} ` k )"

isumabsle = dict(
    label="isumabsle", lean="tsum__of__norm__bounded", module=NORMED,
    text="If the absolute values of the terms of a series are bounded by "
    "the terms of a series with sum ` B ` , then the absolute value of its "
    "sum is at most ` B ` .  The first series converges by ~ cvgcmp and "
    "~ abscvgcvg .  Compare ~ isumabs .",
    hyps=[HZ, HM, ("3", f"|- ( {P} -> {FK} = A )"),
          ("4", f"|- ( {P} -> A e. CC )"),
          ("5", f"|- ( {P} -> {GK} e. RR )"),
          ("6", f"|- ( {P} -> ( abs ` A ) <_ {GK} )"),
          ("7", f"|- ( ph -> {SG} ~~> B )")],
    concl="|- ( ph -> ( abs ` sum_ k e. Z A ) <_ B )",
    steps=[
        ("fc", "eqeltrd", "3 4"),
        ("hq", "eqid", "", f"|- {H} = {H}"),
        ("n1", "fveq2", "", f"|- ( n = k -> ( F ` n ) = {FK} )"),
        ("n2", "fveq2d", "n1",
         f"|- ( n = k -> ( abs ` ( F ` n ) ) = ( abs ` {FK} ) )"),
        ("kz", "simpr", "", f"|- ( {P} -> k e. Z )"),
        ("fa", "abscld", "fc"),
        ("hk", "fvmptd3", "hq n2 kz fa"),
        ("af", "fveq2d", "3", f"|- ( {P} -> ( abs ` {FK} ) = ( abs ` A ) )"),
        ("hk2", "eqtrd", "hk af"),
        ("ar", "abscld", "4"),
        ("hr", "eqeltrd", "hk2 ar"),
        ("h0a", "absge0d", "4"),
        ("h0", "breqtrrd", "h0a hk2"),
        ("hle", "eqbrtrd", "hk2 6"),
        ("uk", "simpr", "", f"|- ( {U} -> k e. ( ZZ>= ` M ) )"),
        ("uz", "eleqtrrdi", "uk 1", f"|- ( {U} -> k e. Z )"),
        ("up", "simpl", "", f"|- ( {U} -> ph )"),
        ("u0", "syl2anc", "up uz h0"),
        ("ule", "syl2anc", "up uz hle"),
        ("mu", "uzid", "", "|- ( M e. ZZ -> M e. ( ZZ>= ` M ) )"),
        ("m1", "syl", "2 mu"),
        ("mz", "eleqtrrdi", "m1 1", "|- ( ph -> M e. Z )"),
        ("cr", "climrel", ""),
        ("gi", "releldmi", "cr", f"|- ( {SG} ~~> B -> {SG} e. dom ~~> )"),
        ("gd", "syl", "7 gi"),
        ("hd", "cvgcmp", "1 mz 5 hr gd u0 ule"),
        ("fd", "abscvgcvg", "1 2 hk fc hd"),
        ("fsi", "climdm", "",
         f"|- ( {SF} e. dom ~~> <-> {SF} ~~> ( ~~> ` {SF} ) )"),
        ("fs", "sylib", "fd fsi"),
        ("arc", "recnd", "ar"),
        ("hsi", "climdm", "",
         f"|- ( seq M ( + , {H} ) e. dom ~~> <-> "
         f"seq M ( + , {H} ) ~~> ( ~~> ` seq M ( + , {H} ) ) )"),
        ("hs", "sylib", "hd hsi"),
        ("ab", "iserabs", "1 fs hs 2 fc hk"),
        ("le", "iserle", "1 2 hs 7 hr 5 hle"),
        ("cli", "climcl", "",
         f"|- ( {SF} ~~> ( ~~> ` {SF} ) -> ( ~~> ` {SF} ) e. CC )"),
        ("cl", "syl", "fs cli"),
        ("sa", "abscld", "cl"),
        ("sr", "isumrecl", "1 2 hk2 ar hd"),
        ("hl", "isumclim", "1 2 hk2 arc hs"),
        ("hlr", "eqeltrrd", "hl sr"),
        ("ge", "eqidd", "", f"|- ( {P} -> {GK} = {GK} )"),
        ("gc", "recnd", "5"),
        ("bs", "isumclim", "1 2 ge gc 7"),
        ("bsr", "isumrecl", "1 2 ge 5 gd"),
        ("br", "eqeltrrd", "bs bsr"),
        ("lt", "letrd", "sa hlr br ab le"),
        ("fl", "isumclim", "1 2 3 4 fs"),
        ("fa2", "fveq2d", "fl",
         f"|- ( ph -> ( abs ` sum_ k e. Z A ) = ( abs ` ( ~~> ` {SF} ) ) )"),
        ("qed", "eqbrtrd", "fa2 lt"),
    ],
    dvlines=dv("k", "B F G M Z ph") + dv("n", "F Z k"),
)

iserabsle = dict(
    label="iserabsle", lean="HasSum.norm__le__of__bounded", module=NORMED,
    text="If the absolute values of the terms of a convergent series are "
    "bounded by the terms of a series with sum ` B ` , then the absolute "
    "value of its sum is at most ` B ` .  Compare ~ iserabs .",
    hyps=[HZ, HM, ("3", f"|- ( ph -> {SF} ~~> A )"),
          ("4", f"|- ( ph -> {SG} ~~> B )"),
          ("5", f"|- ( {P} -> {FK} e. CC )"),
          ("6", f"|- ( {P} -> {GK} e. RR )"),
          ("7", f"|- ( {P} -> ( abs ` {FK} ) <_ {GK} )")],
    concl="|- ( ph -> ( abs ` A ) <_ B )",
    steps=[
        ("fe", "eqidd", "", f"|- ( {P} -> {FK} = {FK} )"),
        ("s", "isumabsle", "1 2 fe 5 6 7 4"),
        ("c", "isumclim", "1 2 fe 5 3"),
        ("a", "fveq2d", "c",
         f"|- ( ph -> ( abs ` sum_ k e. Z {FK} ) = ( abs ` A ) )"),
        ("qed", "eqbrtrrd", "a s"),
    ],
    dvlines=dv("k", "A B F G M Z ph"),
)

X = "( A e. CC /\\ ( abs ` A ) < 1 )"
SUM0 = "sum_ k e. NN0 ( A ^ k )"
OA = "( 1 - A )"

geoisumabsle = dict(
    label="geoisumabsle", lean="tsum__geometric__le__of__norm__lt__one",
    module=SNORMED,
    text="Bound for the absolute value of the sum of a geometric series.  "
    "Mathlib states it in a normed ring with an extra term, the norm of 1 "
    "minus 1, which is zero here.  Compare ~ geoisum .",
    hyps=[],
    concl=f"|- ( {X} -> ( abs ` {SUM0} ) <_ ( 1 / ( 1 - ( abs ` A ) ) ) )",
    steps=[
        ("g", "geoisum", "", f"|- ( {X} -> {SUM0} = ( 1 / {OA} ) )"),
        ("ga", "fveq2d", "g",
         f"|- ( {X} -> ( abs ` {SUM0} ) = ( abs ` ( 1 / {OA} ) ) )"),
        ("a", "simpl", "", f"|- ( {X} -> A e. CC )"),
        ("l", "simpr", "", f"|- ( {X} -> ( abs ` A ) < 1 )"),
        ("1c", "1cnd", "", f"|- ( {X} -> 1 e. CC )"),
        ("s", "subcld", "1c a"),
        ("ar", "abscld", "a"),
        ("1r", "1red", "", f"|- ( {X} -> 1 e. RR )"),
        ("dri", "difrp", "",
         "|- ( ( ( abs ` A ) e. RR /\\ 1 e. RR ) -> ( ( abs ` A ) < 1 <-> "
         "( 1 - ( abs ` A ) ) e. RR+ ) )"),
        ("db", "syl2anc", "ar 1r dri"),
        ("rp", "mpbid", "l db"),
        ("ad", "abs2difd", "1c a"),
        ("a1", "abs1", ""),
        ("e1", "oveq1i", "a1",
         "|- ( ( abs ` 1 ) - ( abs ` A ) ) = ( 1 - ( abs ` A ) )"),
        ("le", "eqbrtrrid", "e1 ad"),
        ("sr", "abscld", "s"),
        ("rqi", "rpgecl", "",
         f"|- ( ( ( 1 - ( abs ` A ) ) e. RR+ /\\ ( abs ` {OA} ) e. RR /\\ "
         f"( 1 - ( abs ` A ) ) <_ ( abs ` {OA} ) ) -> "
         f"( abs ` {OA} ) e. RR+ )"),
        ("rq", "syl3anc", "rp sr le rqi"),
        ("gti", "absgt0", "",
         f"|- ( {OA} e. CC -> ( {OA} =/= 0 <-> 0 < ( abs ` {OA} ) ) )"),
        ("gb", "syl", "s gti"),
        ("g0", "rpgt0d", "rq"),
        ("sn", "mpbird", "g0 gb"),
        ("ad2", "absdivd", "1c s sn"),
        ("e2", "oveq1i", "a1",
         f"|- ( ( abs ` 1 ) / ( abs ` {OA} ) ) = ( 1 / ( abs ` {OA} ) )"),
        ("ad3", "eqtrdi", "ad2 e2"),
        ("e", "eqtrd", "ga ad3"),
        ("01i", "0le1", ""),
        ("01", "a1i", "01i", f"|- ( {X} -> 0 <_ 1 )"),
        ("ld", "lediv2ad", "rp rq 1r 01 le"),
        ("qed", "eqbrtrd", "e ld"),
    ],
    dvlines=["$d k A $."],
)

# Steps proving ( X -> ( 1 - A ) =/= 0 ) as step "sn", with "a", "s",
# "1c" and "g" (the value from geoisum ) along the way.
NZ = [
    ("g", "geoisum", "", f"|- ( {X} -> {SUM0} = ( 1 / {OA} ) )"),
    ("a", "simpl", "", f"|- ( {X} -> A e. CC )"),
    ("l", "simpr", "", f"|- ( {X} -> ( abs ` A ) < 1 )"),
    ("1c", "1cnd", "", f"|- ( {X} -> 1 e. CC )"),
    ("s", "subcld", "1c a"),
    ("ar", "abscld", "a"),
    ("1r", "1red", "", f"|- ( {X} -> 1 e. RR )"),
    ("ln", "ltned", "ar l"),
    ("e1", "fveq2", "", "|- ( A = 1 -> ( abs ` A ) = ( abs ` 1 ) )"),
    ("a1", "abs1", ""),
    ("e2", "eqtrdi", "e1 a1", "|- ( A = 1 -> ( abs ` A ) = 1 )"),
    ("n1", "necon3i", "e2", "|- ( ( abs ` A ) =/= 1 -> A =/= 1 )"),
    ("an", "syl", "ln n1"),
    ("na", "necomd", "an"),
    ("sn", "subne0d", "1c a na"),
]

geoisummul = dict(
    label="geoisummul", lean="geom__series__mul__neg", module=SNORMED,
    text="The sum of a geometric series times one minus its ratio is one.  "
    "Compare ~ geoisum .",
    hyps=[],
    concl=f"|- ( {X} -> ( {SUM0} x. {OA} ) = 1 )",
    steps=NZ + [
        ("o", "oveq1d", "g",
         f"|- ( {X} -> ( {SUM0} x. {OA} ) = ( ( 1 / {OA} ) x. {OA} ) )"),
        ("r", "recid2d", "s sn"),
        ("qed", "eqtrd", "o r"),
    ],
    dvlines=["$d k A $."],
)

geoisummul2 = dict(
    label="geoisummul2", lean="mul__neg__geom__series", module=SNORMED,
    text="One minus the ratio of a geometric series times its sum is one.  "
    "Compare ~ geoisummul .",
    hyps=[],
    concl=f"|- ( {X} -> ( {OA} x. {SUM0} ) = 1 )",
    steps=NZ + [
        ("o", "oveq2d", "g",
         f"|- ( {X} -> ( {OA} x. {SUM0} ) = ( {OA} x. ( 1 / {OA} ) ) )"),
        ("r", "recidd", "s sn"),
        ("qed", "eqtrd", "o r"),
    ],
    dvlines=["$d k A $."],
)

S1 = f"( 1 x. {SUM0} )"
AS = f"( A x. {SUM0} )"

geoisum1pmul = dict(
    label="geoisum1pmul", lean="geom__series__mul__one__add",
    module=SNORMED,
    text="One plus the ratio of a geometric series times its sum.  "
    "Compare ~ geoisummul2 .",
    hyps=[],
    concl=f"|- ( {X} -> ( ( 1 + A ) x. {SUM0} ) = "
    f"( ( 2 x. {SUM0} ) - 1 ) )",
    steps=NZ + [
        ("rc", "reccld", "s sn"),
        ("sc", "eqeltrd", "g rc"),
        ("asc", "mulcld", "a sc"),
        ("m2", "geoisummul2", "", f"|- ( {X} -> ( {OA} x. {SUM0} ) = 1 )"),
        ("sd", "subdird", "1c a sc"),
        ("eq", "eqtr3d", "sd m2"),
        ("ml", "mullidd", "sc"),
        ("mo", "oveq1d", "ml",
         f"|- ( {X} -> ( {S1} - {AS} ) = ( {SUM0} - {AS} ) )"),
        ("eq2", "eqtr3d", "mo eq"),
        ("sb", "subaddd", "sc asc 1c"),
        ("sb2", "mpbid", "eq2 sb"),
        ("sb3", "subadd2d", "sc 1c asc"),
        ("as", "mpbird", "sb2 sb3"),
        ("ad", "adddird", "1c a sc"),
        ("asr", "eqcomd", "as"),
        ("ad2", "oveq12d", "ml asr",
         f"|- ( {X} -> ( {S1} + {AS} ) = ( {SUM0} + ( {SUM0} - 1 ) ) )"),
        ("ad3", "eqtrd", "ad ad2"),
        ("as2", "addsubassd", "sc sc 1c"),
        ("tt", "2timesd", "sc"),
        ("tt2", "oveq1d", "tt",
         f"|- ( {X} -> ( ( 2 x. {SUM0} ) - 1 ) = "
         f"( ( {SUM0} + {SUM0} ) - 1 ) )"),
        ("tt3", "eqtrd", "tt2 as2"),
        ("qed", "eqtr4d", "ad3 tt3"),
    ],
    dvlines=["$d k A $."],
)

GN = "( n e. NN0 |-> ( A ^ n ) )"
QX = f"( {X} /\\ k e. NN0 )"

geoisummulsh = dict(
    label="geoisummulsh", lean="geom__series__mul__shift", module=SNORMED,
    text="The ratio of a geometric series times its sum is the sum of the "
    "series shifted by one term.  Compare ~ geoisum1 .",
    hyps=[],
    concl=f"|- ( {X} -> ( A x. {SUM0} ) = "
    "sum_ k e. NN0 ( A ^ ( k + 1 ) ) )",
    steps=[
        ("a", "simpl", "", f"|- ( {X} -> A e. CC )"),
        ("l", "simpr", "", f"|- ( {X} -> ( abs ` A ) < 1 )"),
        ("nz", "nn0uz", ""),
        ("z0", "0zd", "", f"|- ( {X} -> 0 e. ZZ )"),
        ("vk", "simpr", "", f"|- ( {QX} -> k e. NN0 )"),
        ("qa", "adantr", "a", f"|- ( {QX} -> A e. CC )"),
        ("ke", "expcld", "qa vk"),
        ("gq", "eqid", "", f"|- {GN} = {GN}"),
        ("ns", "oveq2", "", "|- ( n = k -> ( A ^ n ) = ( A ^ k ) )"),
        ("gk", "fvmptd3", "gq ns vk ke"),
        ("cv", "cvggeo", "a l gk"),
        ("mc", "isummulc2", "nz z0 gk ke cv a"),
        ("ep", "expp1d", "qa vk"),
        ("cm", "mulcomd", "qa ke"),
        ("e", "eqtr4d", "cm ep"),
        ("se", "sumeq2dv", "e",
         f"|- ( {X} -> sum_ k e. NN0 ( A x. ( A ^ k ) ) = "
         "sum_ k e. NN0 ( A ^ ( k + 1 ) ) )"),
        ("qed", "eqtrd", "mc se"),
    ],
    dvlines=["$d k n $.", "$d k A $.", "$d n A $."],
)

QA = "( ph /\\ k e. NN0 )"

cvggeoabs = dict(
    label="cvggeoabs", lean="summable__norm__geometric__of__norm__lt__one",
    module=SNORMED,
    text="The series of absolute values of a geometric series with ratio "
    "of absolute value less than one converges.  Compare ~ cvggeo .",
    hyps=[("1", "|- ( ph -> A e. CC )"),
          ("2", "|- ( ph -> ( abs ` A ) < 1 )"),
          ("3", f"|- ( {QA} -> {FK} = ( abs ` ( A ^ k ) ) )")],
    concl="|- ( ph -> seq 0 ( + , F ) e. dom ~~> )",
    steps=[
        ("ka", "adantr", "1", f"|- ( {QA} -> A e. CC )"),
        ("kk", "simpr", "", f"|- ( {QA} -> k e. NN0 )"),
        ("e", "absexpd", "ka kk"),
        ("f", "eqtrd", "3 e"),
        ("ar", "abscld", "1"),
        ("arc", "recnd", "ar"),
        ("a0", "absge0d", "1"),
        ("aa", "absidd", "ar a0"),
        ("al", "eqbrtrd", "aa 2"),
        ("qed", "cvggeo", "arc al f"),
    ],
    dvlines=dv("k", "A F ph"),
)

X3 = "( A e. CC /\\ ( abs ` A ) < 1 /\\ M e. NN0 )"
W = "( ZZ>= ` M )"
GW = f"( n e. {W} |-> ( A ^ n ) )"
Q3 = f"( {X3} /\\ k e. {W} )"

isumgeouz = dict(
    label="isumgeouz", lean=None, module=SBASIC,
    text="The sum of a geometric series starting at the term of index "
    "` M ` .  Compare ~ geolim2 and ~ geoisum .",
    hyps=[],
    concl=f"|- ( {X3} -> sum_ k e. {W} ( A ^ k ) = "
    "( ( A ^ M ) / ( 1 - A ) ) )",
    steps=[
        ("a", "simp1", "", f"|- ( {X3} -> A e. CC )"),
        ("l", "simp2", "", f"|- ( {X3} -> ( abs ` A ) < 1 )"),
        ("m", "simp3", "", f"|- ( {X3} -> M e. NN0 )"),
        ("qk", "simpr", "", f"|- ( {Q3} -> k e. {W} )"),
        ("qm", "adantr", "m", f"|- ( {Q3} -> M e. NN0 )"),
        ("kni", "eluznn0", "",
         f"|- ( ( M e. NN0 /\\ k e. {W} ) -> k e. NN0 )"),
        ("kn", "syl2anc", "qm qk kni"),
        ("qa", "adantr", "a", f"|- ( {Q3} -> A e. CC )"),
        ("ke", "expcld", "qa kn"),
        ("gq", "eqid", "", f"|- {GW} = {GW}"),
        ("ns", "oveq2", "", "|- ( n = k -> ( A ^ n ) = ( A ^ k ) )"),
        ("gk", "fvmptd3", "gq ns qk ke"),
        ("lim", "geolim2", "a l m gk"),
        ("wq", "eqid", "", f"|- {W} = {W}"),
        ("mz", "nn0zd", "m"),
        ("qed", "isumclim", "wq mz gk ke lim"),
    ],
    dvlines=["$d k n $."] + dv("k", "A M") + dv("n", "A M"),
)

HN2 = f"( ( {HALF} ^ N ) / ( 1 - {HALF} ) )"
XN = f"( {HALF} ^ N )"

isumgeohalfuz = dict(
    label="isumgeohalfuz", lean="tsum__geometric__inv__two__ge",
    module=SBASIC,
    text="The tail of the geometric series 1 + 1/2 + 1/4 + ... from the "
    "term of index ` N ` sums to twice that term.  Compare ~ isumgeohalf .",
    hyps=[],
    concl=f"|- ( N e. NN0 -> sum_ k e. ( ZZ>= ` N ) ( {HALF} ^ k ) = "
    f"( 2 x. {XN} ) )",
    steps=[
        ("hc", "halfcn", ""),
    ] + HALFLT + [
        ("gi", "isumgeouz", "",
         f"|- ( ( {HALF} e. CC /\\ ( abs ` {HALF} ) < 1 /\\ N e. NN0 ) -> "
         f"sum_ k e. ( ZZ>= ` N ) ( {HALF} ^ k ) = {HN2} )"),
        ("g", "mp3an12", "hc lti gi"),
        ("mh", "1mhlfehlf", ""),
        ("m", "oveq2i", "mh", f"|- {HN2} = ( {XN} / {HALF} )"),
        ("g2", "eqtrdi", "g m"),
        ("hc1", "a1i", "hc", f"|- ( N e. NN0 -> {HALF} e. CC )"),
        ("ni", "id", "", "|- ( N e. NN0 -> N e. NN0 )"),
        ("xc", "expcld", "hc1 ni"),
        ("2c", "2cnd", "", "|- ( N e. NN0 -> 2 e. CC )"),
        ("2ni", "2ne0", ""),
        ("2n", "a1i", "2ni", "|- ( N e. NN0 -> 2 =/= 0 )"),
        ("hn", "recne0d", "2c 2n"),
        ("dr", "divrecd", "xc hc1 hn"),
        ("c2", "2cn", ""),
        ("ri", "recrec", "",
         f"|- ( ( 2 e. CC /\\ 2 =/= 0 ) -> ( 1 / {HALF} ) = 2 )"),
        ("r", "mp2an", "c2 2ni ri"),
        ("ro", "oveq2i", "r",
         f"|- ( {XN} x. ( 1 / {HALF} ) ) = ( {XN} x. 2 )"),
        ("dr2", "eqtrdi", "dr ro"),
        ("mc", "mulcomd", "xc 2c"),
        ("e", "eqtrd", "dr2 mc"),
        ("qed", "eqtrd", "g2 e"),
    ],
    dvlines=["$d k N $."],
)

geolimhalf = dict(
    label="geolimhalf", lean="hasSum__geometric__two", module=SBASIC,
    text="The geometric series 1 + 1/2 + 1/4 + ... converges to 2.  "
    "Compare ~ isumgeohalf and ~ geo2lim .",
    hyps=[],
    concl=f"|- seq 0 ( + , {HN} ) ~~> 2",
    steps=[
        ("hc", "halfcn", ""),
        ("h", "a1i", "hc", f"|- ( T. -> {HALF} e. CC )"),
    ] + HALFLT + [
        ("lt", "a1i", "lti", f"|- ( T. -> ( abs ` {HALF} ) < 1 )"),
        ("vk", "simpr", "", f"|- ( {T} -> k e. NN0 )"),
    ] + hval("v", T) + [
        ("g", "geolim", "h lt v"),
        ("gm", "mptru", "g"),
        ("mh", "1mhlfehlf", ""),
        ("m", "oveq2i", "mh",
         f"|- ( 1 / ( 1 - {HALF} ) ) = ( 1 / {HALF} )"),
        ("c2", "2cn", ""),
        ("n2", "2ne0", ""),
        ("ri", "recrec", "",
         f"|- ( ( 2 e. CC /\\ 2 =/= 0 ) -> ( 1 / {HALF} ) = 2 )"),
        ("r", "mp2an", "c2 n2 ri"),
        ("e", "eqtri", "m r"),
        ("qed", "breqtri", "gm e"),
    ],
    dvlines=["$d k n $."],
)

Q = "( ph /\\ k e. NN0 )"
A2 = "( A / 2 )"
TK = "( 2 ^ k )"
GA = "( n e. NN0 |-> ( ( A / 2 ) / ( 2 ^ n ) ) )"

geolimhalf2 = dict(
    label="geolimhalf2", lean="hasSum__geometric__two'", module=SBASIC,
    text="The series A/2 + A/4 + A/8 + ... converges to ` A ` .  Mathlib "
    "states it for real numbers.  Compare ~ isumgeohalf2 and ~ geo2lim .",
    hyps=[("1", "|- ( ph -> A e. CC )")],
    concl=f"|- ( ph -> seq 0 ( + , {GA} ) ~~> A )",
    steps=[
        ("hc", "halfcn", ""),
        ("vk", "simpr", "", f"|- ( {Q} -> k e. NN0 )"),
    ] + hval("v", Q) + [
        ("fk", "eqeltrd", "v vc"),
        ("nz", "nn0uz", ""),
        ("z0", "0zd", "", "|- ( ph -> 0 e. ZZ )"),
        ("gl", "geolimhalf", "", f"|- seq 0 ( + , {HN} ) ~~> 2"),
        ("g", "a1i", "gl", f"|- ( ph -> seq 0 ( + , {HN} ) ~~> 2 )"),
        ("2c", "2cnd", "", "|- ( ph -> 2 e. CC )"),
        ("2ni", "2ne0", ""),
        ("2n", "a1i", "2ni", "|- ( ph -> 2 =/= 0 )"),
        ("ac", "divcld", "1 2c 2n"),
        ("q2c", "2cnd", "", f"|- ( {Q} -> 2 e. CC )"),
        ("q2n", "a1i", "2ni", f"|- ( {Q} -> 2 =/= 0 )"),
        ("qkz", "nn0zd", "vk"),
        ("er", "exprecd", "q2c q2n qkz"),
        ("e1", "oveq2d", "er",
         f"|- ( {Q} -> ( {A2} x. ( {HALF} ^ k ) ) = "
         f"( {A2} x. ( 1 / {TK} ) ) )"),
        ("qa", "adantr", "ac", f"|- ( {Q} -> {A2} e. CC )"),
        ("tc", "expcld", "q2c vk"),
        ("tn", "expne0d", "q2c q2n qkz"),
        ("e2", "divrecd", "qa tc tn"),
        ("e3", "eqtr4d", "e1 e2"),
        ("gq", "eqid", "", f"|- {GA} = {GA}"),
        ("t1", "oveq2", "", "|- ( n = k -> ( 2 ^ n ) = ( 2 ^ k ) )"),
        ("t2", "oveq2d", "t1",
         f"|- ( n = k -> ( {A2} / ( 2 ^ n ) ) = ( {A2} / {TK} ) )"),
        ("dc", "divcld", "qa tc tn"),
        ("gk", "fvmptd3", "gq t2 vk dc"),
        ("gk2", "eqtr4d", "gk e3"),
        ("ov", "oveq2d", "v",
         f"|- ( {Q} -> ( {A2} x. ( {HN} ` k ) ) = "
         f"( {A2} x. ( {HALF} ^ k ) ) )"),
        ("gk3", "eqtr4d", "gk2 ov"),
        ("l", "isermulc2", "nz z0 ac g fk gk3"),
        ("dd", "divcan1d", "1 2c 2n"),
        ("qed", "breqtrd", "l dd"),
    ],
    dvlines=["$d k n $."] + dv("k", "A ph") + ["$d n A $."],
)

cvggeohalf2 = dict(
    label="cvggeohalf2", lean="summable__geometric__two'", module=SBASIC,
    text="The series A/2 + A/4 + A/8 + ... converges.  Mathlib states it "
    "for real numbers.  Compare ~ cvggeohalf .",
    hyps=[("1", "|- ( ph -> A e. CC )")],
    concl=f"|- ( ph -> seq 0 ( + , {GA} ) e. dom ~~> )",
    steps=[
        ("l", "geolimhalf2", "1", f"|- ( ph -> seq 0 ( + , {GA} ) ~~> A )"),
        ("r", "climrel", ""),
        ("ri", "releldmi", "r",
         f"|- ( seq 0 ( + , {GA} ) ~~> A -> "
         f"seq 0 ( + , {GA} ) e. dom ~~> )"),
        ("qed", "syl", "l ri"),
    ],
    dvlines=["$d n A $."],
)

QN = "( N e. NN0 /\\ k e. NN0 )"

fzogeohalfle = dict(
    label="fzogeohalfle", lean="sum__geometric__two__le", module=SBASIC,
    text="A partial sum of the geometric series 1 + 1/2 + 1/4 + ... is at "
    "most 2.  Compare ~ isumgeohalf .",
    hyps=[],
    concl=f"|- ( N e. NN0 -> sum_ k e. ( 0 ..^ N ) ( {HALF} ^ k ) <_ 2 )",
    steps=[
        ("nz", "nn0uz", ""),
        ("z0", "0zd", "", "|- ( N e. NN0 -> 0 e. ZZ )"),
        ("fi", "fzofi", "", "|- ( 0 ..^ N ) e. Fin"),
        ("f", "a1i", "fi", "|- ( N e. NN0 -> ( 0 ..^ N ) e. Fin )"),
        ("s0", "0nn0", ""),
        ("ssi", "fzossnn0", "",
         "|- ( 0 e. NN0 -> ( 0 ..^ N ) C_ NN0 )"),
        ("ss", "ax-mp", "s0 ssi"),
        ("s", "a1i", "ss", "|- ( N e. NN0 -> ( 0 ..^ N ) C_ NN0 )"),
        ("hc", "halfcn", ""),
        ("vk", "simpr", "", f"|- ( {QN} -> k e. NN0 )"),
    ] + hval("v", QN) + [
        ("hr", "halfre", ""),
        ("qh", "a1i", "hr", f"|- ( {QN} -> {HALF} e. RR )"),
        ("re", "reexpcld", "qh vk"),
        ("h0", "halfge0", ""),
        ("q0", "a1i", "h0", f"|- ( {QN} -> 0 <_ {HALF} )"),
        ("ge", "expge0d", "qh vk q0"),
        ("cg", "cvggeohalf", "", f"|- seq 0 ( + , {HN} ) e. dom ~~>"),
        ("c", "a1i", "cg",
         f"|- ( N e. NN0 -> seq 0 ( + , {HN} ) e. dom ~~> )"),
        ("l", "isumless", "nz z0 f s v re ge c"),
        ("gh", "isumgeohalf", "", f"|- sum_ k e. NN0 ( {HALF} ^ k ) = 2"),
        ("qed", "breqtrdi", "l gh"),
    ],
    dvlines=["$d k n $.", "$d k N $."],
)

RA = "( 1 / A )"
HR = "( n e. NN0 |-> ( ( 1 / A ) ^ n ) )"
UG = "( ph /\\ k e. ( ZZ>= ` 0 ) )"
AG = "( A ^ ( G ` k ) )"

cvgrecexp = dict(
    label="cvgrecexp", lean="summable__one__div__pow__of__le",
    module=SBASIC,
    text="A series whose terms are reciprocals of powers of a number "
    "greater than one, with exponents at least the index, converges.  "
    "Compare ~ cvggeo .",
    hyps=[("1", "|- ( ph -> A e. RR )"),
          ("2", "|- ( ph -> 1 < A )"),
          ("3", f"|- ( {Q} -> {GK} e. NN0 )"),
          ("4", f"|- ( {Q} -> k <_ {GK} )"),
          ("5", f"|- ( {Q} -> {FK} = ( 1 / {AG} ) )")],
    concl="|- ( ph -> seq 0 ( + , F ) e. dom ~~> )",
    steps=[
        ("0r", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("1r", "1red", "", "|- ( ph -> 1 e. RR )"),
        ("01i", "0lt1", ""),
        ("01", "a1i", "01i", "|- ( ph -> 0 < 1 )"),
        ("a0", "lttrd", "0r 1r 1 01 2"),
        ("ap", "elrpd", "1 a0"),
        ("ri", "rpreccld", "ap"),
        ("rr", "rpred", "ri"),
        ("rc", "recnd", "rr"),
        ("rgi", "recgt1", "",
         f"|- ( ( A e. RR /\\ 0 < A ) -> ( 1 < A <-> {RA} < 1 ) )"),
        ("rg", "syl2anc", "1 a0 rgi"),
        ("rl", "mpbid", "2 rg"),
        ("r0", "rpge0d", "ri"),
        ("ra", "absidd", "rr r0"),
        ("al", "eqbrtrd", "ra rl"),
        ("hq", "eqid", "", f"|- {HR} = {HR}"),
        ("ns", "oveq2", "",
         f"|- ( n = k -> ( {RA} ^ n ) = ( {RA} ^ k ) )"),
        ("vk", "simpr", "", f"|- ( {Q} -> k e. NN0 )"),
        ("qr", "adantr", "rr", f"|- ( {Q} -> {RA} e. RR )"),
        ("qe", "reexpcld", "qr vk"),
        ("hk", "fvmptd3", "hq ns vk qe"),
        ("hd", "cvggeo", "rc al hk"),
        ("hr", "eqeltrd", "hk qe"),
        ("qap", "adantr", "ap", f"|- ( {Q} -> A e. RR+ )"),
        ("gz", "nn0zd", "3"),
        ("pe", "rpexpcld", "qap gz"),
        ("fr", "rpreccld", "pe"),
        ("fre", "rpred", "fr"),
        ("f1", "eqeltrd", "5 fre"),
        ("f0a", "rpge0d", "fr"),
        ("f0", "breqtrrd", "f0a 5"),
        ("kz", "nn0zd", "vk"),
        ("ek", "rpexpcld", "qap kz"),
        ("qar", "rpred", "qap"),
        ("l1a", "ltled", "1r 1 2"),
        ("l1", "adantr", "l1a", f"|- ( {Q} -> 1 <_ A )"),
        ("eui", "eluz", "",
         f"|- ( ( k e. ZZ /\\ {GK} e. ZZ ) -> "
         f"( {GK} e. ( ZZ>= ` k ) <-> k <_ {GK} ) )"),
        ("eub", "syl2anc", "kz gz eui"),
        ("eu", "mpbird", "4 eub"),
        ("lx", "leexp2ad", "qar l1 eu"),
        ("q1", "1red", "", f"|- ( {Q} -> 1 e. RR )"),
        ("q01i", "0le1", ""),
        ("q01", "a1i", "q01i", f"|- ( {Q} -> 0 <_ 1 )"),
        ("ld", "lediv2ad", "ek pe q1 q01 lx"),
        ("qac", "recnd", "qar"),
        ("qan", "rpne0d", "qap"),
        ("er", "exprecd", "qac qan kz"),
        ("hk2", "eqtrd", "hk er"),
        ("le1", "breqtrrd", "ld hk2"),
        ("le2", "eqbrtrd", "5 le1"),
        ("nz", "nn0uz", ""),
        ("z0i", "0nn0", ""),
        ("z0", "a1i", "z0i", "|- ( ph -> 0 e. NN0 )"),
        ("uk", "simpr", "", f"|- ( {UG} -> k e. ( ZZ>= ` 0 ) )"),
        ("uz", "eleqtrrdi", "uk nz", f"|- ( {UG} -> k e. NN0 )"),
        ("up", "simpl", "", f"|- ( {UG} -> ph )"),
        ("u0", "syl2anc", "up uz f0"),
        ("ule", "syl2anc", "up uz le2"),
        ("qed", "cvgcmp", "nz z0 hr f1 hd u0 ule"),
    ],
    dvlines=["$d k n $."] + dv("k", "A F G ph") + ["$d n A $."],
)

ALL = [isumabsle, iserabsle, geoisumabsle, isumgeouz, isumgeohalfuz,
       geolimhalf, geolimhalf2, cvggeohalf2, fzogeohalfle, cvgrecexp,
       geoisummul, geoisummul2, geoisum1pmul, geoisummulsh, cvggeoabs]
