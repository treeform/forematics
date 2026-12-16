"""Limits of sequences of reals, second batch: minimum and bounded ranges."""
AUTHOR = "opus"
OCL = "Mathlib.Topology.Order.OrderClosed"
LL = "Mathlib.Topology.Order.LiminfLimsup"

FK = "( F ` k )"
GK = "( G ` k )"
FN = "( F ` n )"
GN = "( G ` n )"
P = "( ph /\\ k e. Z )"
HZ = ("1", "|- Z = ( ZZ>= ` M )")
HM = ("2", "|- ( ph -> M e. ZZ )")
HFA = "|- ( ph -> F ~~> A )"
FRR = f"|- ( {P} -> {FK} e. RR )"
SS = f"( n e. Z |-> ( {FN} + {GN} ) )"
XX = f"( n e. Z |-> if ( {FN} <_ {GN} , {GN} , {FN} ) )"
SK = f"( {FK} + {GK} )"
MX = f"if ( {FK} <_ {GK} , {GK} , {FK} )"
MN = f"if ( {FK} <_ {GK} , {FK} , {GK} )"


def mval(tag, mpt, body_k, eq, cl):
    """Returns steps for a sequence given by a maps-to and its value."""
    return [
        (tag + "x", "mptex", "zv", f"|- {mpt} e. _V"),
        (tag + "v", "a1i", tag + "x", f"|- ( ph -> {mpt} e. _V )"),
        (tag + "q", "eqid", "", f"|- {mpt} = {mpt}"),
        (tag + "k", "fvmptd3", f"{tag}q {eq} kz {cl}",
         f"|- ( {P} -> ( {mpt} ` k ) = {body_k} )"),
    ]


climmin = dict(
    label="climmin", lean="Filter.Tendsto.min", module=OCL,
    text="The termwise minimum of two converging sequences of reals "
    "converges to the minimum of their limits.  Compare ~ climmax .",
    hyps=[HZ, HM, ("3", HFA), ("4", "|- ( ph -> G ~~> B )"),
          ("5", "|- ( ph -> H e. X )"), ("6", FRR),
          ("7", f"|- ( {P} -> {GK} e. RR )"),
          ("8", f"|- ( {P} ->\n      ( H ` k ) = {MN} )")],
    concl="|- ( ph -> H ~~> if ( A <_ B , A , B ) )",
    steps=[
        ("zv0", "fvex", "", "|- ( ZZ>= ` M ) e. _V"),
        ("zv", "eqeltri", "1 zv0"),
        ("kz", "simpr", "", f"|- ( {P} -> k e. Z )"),
        ("fc", "recnd", "6"),
        ("gc", "recnd", "7"),
        ("ef", "fveq2", "", f"|- ( n = k -> {FN} = {FK} )"),
        ("eg", "fveq2", "", f"|- ( n = k -> {GN} = {GK} )"),
        ("bs", "oveq12d", "ef eg",
         f"|- ( n = k -> ( {FN} + {GN} ) = {SK} )"),
        ("bl", "breq12d", "ef eg",
         f"|- ( n = k -> ( {FN} <_ {GN} <-> {FK} <_ {GK} ) )"),
        ("bm", "ifbieq12d", "bl eg ef",
         f"|- ( n = k -> if ( {FN} <_ {GN} , {GN} , {FN} ) = {MX} )"),
        ("sc", "addcld", "fc gc"),
        ("mr", "ifcld", "7 6", f"|- ( {P} -> {MX} e. RR )"),
        ("mc", "recnd", "mr"),
    ] + mval("s", SS, SK, "bs", "sc") + mval("x", XX, MX, "bm", "mc") + [
        ("sl", "climadd", "1 2 3 sv 4 fc gc sk"),
        ("xl", "climmax", "1 2 3 4 xv 6 7 xk"),
        ("skc", "eqeltrd", "sk sc"),
        ("xkc", "eqeltrd", "xk mc"),
        ("nr", "ifcld", "6 7", f"|- ( {P} -> {MN} e. RR )"),
        ("nc", "recnd", "nr"),
        ("am", "minaddmaxd", "6 7"),
        ("sb", "subadd2d", "sc mc nc",
         f"|- ( {P} -> ( ( {SK} - {MX} ) = {MN} <-> "
         f"( {MN} + {MX} ) = {SK} ) )"),
        ("sd", "mpbird", "am sb"),
        ("hm", "eqtr4d", "8 sd"),
        ("hs", "oveq12d", "sk xk",
         f"|- ( {P} -> ( ( {SS} ` k ) - ( {XX} ` k ) ) = "
         f"( {SK} - {MX} ) )"),
        ("hk", "eqtr4d", "hm hs"),
        ("hl", "climsub", "1 2 sl 5 xl skc xkc hk"),
        ("ar", "climrecl", "1 2 3 6"),
        ("br", "climrecl", "1 2 4 7"),
        ("ac", "recnd", "ar"),
        ("bc", "recnd", "br"),
        ("abc", "addcld", "ac bc"),
        ("xr", "ifcld", "br ar", "|- ( ph -> if ( A <_ B , B , A ) e. RR )"),
        ("xc", "recnd", "xr"),
        ("nlr", "ifcld", "ar br", "|- ( ph -> if ( A <_ B , A , B ) e. RR )"),
        ("nlc", "recnd", "nlr"),
        ("lam", "minaddmaxd", "ar br"),
        ("lsb", "subadd2d", "abc xc nlc",
         "|- ( ph -> ( ( ( A + B ) - if ( A <_ B , B , A ) ) = "
         "if ( A <_ B , A , B ) <-> ( if ( A <_ B , A , B ) + "
         "if ( A <_ B , B , A ) ) = ( A + B ) ) )"),
        ("lsd", "mpbird", "lam lsb"),
        ("qed", "breqtrd", "hl lsd"),
    ],
    dvlines=[f"$d k {v} $." for v in "ph A B F G H M Z".split()] + [
        "$d n F $.", "$d n G $.", "$d k n $.", "$d n M $.", "$d n Z $.",
        "$d n ph $."],
)

ABS = f"( abs ` {FK} )"
BDV = [f"$d {a} {b} $." for a in "x y k".split()
       for b in "ph F M Z A".split()] + [
    "$d k x $.", "$d k y $.", "$d x y $."]


def bdd(v):
    """Returns steps giving ( ph -> E. v e. RR A. k e. Z |F k| <_ v )."""
    q = f"( ( ph /\\ {v} e. RR ) /\\ k e. Z )"
    return [
        ("ri", "climrel", ""),
        ("dmi", "releldmi", "ri", "|- ( F ~~> A -> F e. dom ~~> )"),
        ("dm", "syl", "3 dmi"),
        ("fc", "recnd", "4"),
        ("al", "ralrimiva", "fc"),
        ("bdi", "climbdd", "1",
         f"|- ( ( M e. ZZ /\\ F e. dom ~~> /\\ A. k e. Z {FK} e. CC ) -> "
         f"E. {v} e. RR A. k e. Z {ABS} <_ {v} )"),
        ("bd", "syl3anc", "2 dm al bdi"),
        ("qfr", "adantlr", "4", f"|- ( {q} -> {FK} e. RR )"),
        ("qyr", "simplr", "", f"|- ( {q} -> {v} e. RR )"),
        ("ab", "absled", "qfr qyr"),
        ("abi", "biimpd", "ab"),
    ]


climbddub = dict(
    label="climbddub", lean="Filter.Tendsto.bddAbove__range", module=LL,
    text="A converging sequence of reals is bounded above.  Compare "
    "~ climbdd .",
    hyps=[HZ, HM, ("3", HFA), ("4", FRR)],
    concl="|- ( ph -> E. x e. RR A. k e. Z ( F ` k ) <_ x )",
    steps=bdd("x") + [
        ("pi", "simpr", "",
         f"|- ( ( -u x <_ {FK} /\\ {FK} <_ x ) -> {FK} <_ x )"),
        ("pk", "syl6", "abi pi"),
        ("ra", "ralimdva", "pk"),
        ("rx", "reximdva", "ra"),
        ("qed", "mpd", "bd rx"),
    ],
    dvlines=BDV,
)

climbddlb = dict(
    label="climbddlb", lean="Filter.Tendsto.bddBelow__range", module=LL,
    text="A converging sequence of reals is bounded below.  Compare "
    "~ climbdd .",
    hyps=[HZ, HM, ("3", HFA), ("4", FRR)],
    concl="|- ( ph -> E. x e. RR A. k e. Z x <_ ( F ` k ) )",
    steps=bdd("y") + [
        ("pi", "simpl", "",
         f"|- ( ( -u y <_ {FK} /\\ {FK} <_ y ) -> -u y <_ {FK} )"),
        ("pk", "syl6", "abi pi"),
        ("ra", "ralimdva", "pk"),
        ("yr", "simpr", "", "|- ( ( ph /\\ y e. RR ) -> y e. RR )"),
        ("nr", "renegcld", "yr"),
        ("be", "breq1", "",
         f"|- ( x = -u y -> ( x <_ {FK} <-> -u y <_ {FK} ) )"),
        ("bv", "ralbidv", "be",
         f"|- ( x = -u y -> ( A. k e. Z x <_ {FK} <-> "
         f"A. k e. Z -u y <_ {FK} ) )"),
        ("ba", "adantl", "bv",
         f"|- ( ( ( ph /\\ y e. RR ) /\\ x = -u y ) -> "
         f"( A. k e. Z x <_ {FK} <-> A. k e. Z -u y <_ {FK} ) )"),
        ("ex", "rspcedv", "nr ba",
         f"|- ( ( ph /\\ y e. RR ) -> ( A. k e. Z -u y <_ {FK} -> "
         f"E. x e. RR A. k e. Z x <_ {FK} ) )"),
        ("rs", "syld", "ra ex"),
        ("rl", "rexlimdva", "rs"),
        ("qed", "mpd", "bd rl"),
    ],
    dvlines=BDV,
)

ALL = [climmin, climbddub, climbddlb]
