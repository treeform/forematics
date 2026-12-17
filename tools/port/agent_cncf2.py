"""Continuous functions on closed real intervals, second batch, from Mathlib."""
AUTHOR = "opus"
IVT = "Mathlib.Topology.Order.IntermediateValue"
CMP = "Mathlib.Topology.Order.Compact"

AB = "( A [,] B )"
H1 = ("1", "|- ( ph -> A e. RR )")
H2 = ("2", "|- ( ph -> B e. RR )")
H3 = ("3", f"|- ( ph -> F e. ( {AB} -cn-> RR ) )")
H4 = ("4", f"|- ( ph -> C e. {AB} )")
FC = "( F ` C )"
SUP = "sup ( ran F , RR , < )"
INF = "inf ( ran F , RR , < )"


def common():
    """Returns steps for F : AB --> RR, ran F C_ RR and F C e. ran F."""
    return [
        ("cf", "cncff", "",
         f"|- ( F e. ( {AB} -cn-> RR ) -> F : {AB} --> RR )"),
        ("ff", "syl", "3 cf"),
        ("fn", "ffnd", "ff"),
        ("rs", "frnd", "ff"),
        ("fc0", "fnfvelrn", "",
         f"|- ( ( F Fn {AB} /\\ C e. {AB} ) -> {FC} e. ran F )"),
        ("fc", "syl2anc", "fn 4 fc0"),
    ]


P = f"( ( ph /\\ x e. {AB} ) /\\ A. y e. {AB} ( F ` y ) <_ ( F ` x ) )"
RW = "A. w e. ran F w <_ ( F ` x )"
cncficcsupub = dict(
    label="cncficcsupub", lean="ContinuousOn.le__sSup__image__Icc",
    module=CMP,
    text="A value of a continuous real function on a closed interval is at "
    "most the supremum of its range.  The proof uses ~ evthicc .",
    hyps=[H1, H2, H3, H4],
    concl=f"|- ( ph -> {FC} <_ {SUP} )",
    steps=common() + [
        ("ne", "ne0d", "fc"),
        ("el0", "elicc2", "",
         f"|- ( ( A e. RR /\\ B e. RR ) -> ( C e. {AB} <-> "
         "( C e. RR /\\ A <_ C /\\ C <_ B ) ) )"),
        ("el", "syl2anc", "1 2 el0"),
        ("e3", "mpbid", "4 el"),
        ("cr", "simp1d", "e3"),
        ("ac", "simp2d", "e3"),
        ("cb", "simp3d", "e3"),
        ("ab", "letrd", "1 cr 2 ac cb"),
        ("ev", "evthicc", "1 2 ab 3",
         f"|- ( ph -> ( E. x e. {AB} A. y e. {AB} ( F ` y ) <_ ( F ` x ) "
         f"/\\ E. z e. {AB} A. w e. {AB} ( F ` z ) <_ ( F ` w ) ) )"),
        ("evl", "simpld", "ev"),
        ("fx0", "ffvelcdmda", "ff",
         f"|- ( ( ph /\\ x e. {AB} ) -> ( F ` x ) e. RR )"),
        ("fx", "adantr", "fx0", f"|- ( {P} -> ( F ` x ) e. RR )"),
        ("pph", "simpll", "", f"|- ( {P} -> ph )"),
        ("pfn", "syl", "pph fn"),
        ("rb", "breq1", "",
         "|- ( w = ( F ` y ) -> ( w <_ ( F ` x ) <-> "
         "( F ` y ) <_ ( F ` x ) ) )"),
        ("rr", "ralrn", "rb",
         f"|- ( F Fn {AB} -> ( {RW} <-> "
         f"A. y e. {AB} ( F ` y ) <_ ( F ` x ) ) )"),
        ("prr", "syl", "pfn rr"),
        ("pal", "simpr", "",
         f"|- ( {P} -> A. y e. {AB} ( F ` y ) <_ ( F ` x ) )"),
        ("pw", "mpbird", "pal prr"),
        ("zb", "breq2", "",
         "|- ( z = ( F ` x ) -> ( w <_ z <-> w <_ ( F ` x ) ) )"),
        ("zr", "ralbidv", "zb",
         f"|- ( z = ( F ` x ) -> ( A. w e. ran F w <_ z <-> {RW} ) )"),
        ("rce", "rspcev", "zr",
         f"|- ( ( ( F ` x ) e. RR /\\ {RW} ) -> "
         "E. z e. RR A. w e. ran F w <_ z )"),
        ("pex", "syl2anc", "fx pw rce"),
        ("bd", "rexlimdva2", "pex"),
        ("ub", "mpd", "evl bd"),
        ("qed", "suprubd", "rs ne ub fc"),
    ],
    dvlines=["$d w x y z A $.", "$d w x y z B $.", "$d w x y z C $.",
             "$d w x y z F $.", "$d w x y z ph $."],
)

cncficcinflb = dict(
    label="cncficcinflb", lean="ContinuousOn.sInf__image__Icc__le",
    module=CMP,
    text="The infimum of the range of a continuous real function on a closed "
    "interval is at most each of its values.  The proof uses "
    "~ cncficcbdlb .",
    hyps=[H1, H2, H3, H4],
    concl=f"|- ( ph -> {INF} <_ {FC} )",
    steps=common() + [
        ("lb0", "cncficcbdlb", "",
         f"|- ( ( A e. RR /\\ B e. RR /\\ F e. ( {AB} -cn-> RR ) ) -> "
         f"E. x e. RR A. y e. {AB} x <_ ( F ` y ) )"),
        ("lb", "syl3anc", "1 2 3 lb0"),
        ("rb", "breq2", "",
         "|- ( w = ( F ` y ) -> ( x <_ w <-> x <_ ( F ` y ) ) )"),
        ("rr0", "ralrn", "rb",
         f"|- ( F Fn {AB} -> ( A. w e. ran F x <_ w <-> "
         f"A. y e. {AB} x <_ ( F ` y ) ) )"),
        ("rr", "syl", "fn rr0"),
        ("rx", "rexbidv", "rr",
         f"|- ( ph -> ( E. x e. RR A. w e. ran F x <_ w <-> "
         f"E. x e. RR A. y e. {AB} x <_ ( F ` y ) ) )"),
        ("lbr", "mpbird", "lb rx"),
        ("inf0", "infrelb", "",
         f"|- ( ( ran F C_ RR /\\ E. x e. RR A. w e. ran F x <_ w /\\ "
         f"{FC} e. ran F ) -> {INF} <_ {FC} )"),
        ("qed", "syl3anc", "rs lbr fc inf0"),
    ],
    dvlines=["$d w x y A $.", "$d w x y B $.", "$d w x y C $.",
             "$d w x y F $.", "$d w x y ph $."],
)


MN = "if ( A <_ B , A , B )"
MX = "if ( A <_ B , B , A )"
II = "( M [,] N )"
G = f"( y e. {II} |-> ( ( F ` y ) - y ) )"
GA = f"( {G} ` A )"
GB = f"( {G} ` B )"
FA = "( F ` A )"
FB = "( F ` B )"


def gval(name, ctx, pt, mem, real):
    """Returns steps giving ( ctx -> ( G ` pt ) = ( ( F ` pt ) - pt ) )."""
    c2 = f"( {ctx} /\\ y = {pt} )"
    return [
        (name + "g", "eqidd", "", f"|- ( {ctx} -> {G} = {G} )"),
        (name + "y", "simpr", "", f"|- ( {c2} -> y = {pt} )"),
        (name + "f", "fveq2d", name + "y",
         f"|- ( {c2} -> ( F ` y ) = ( F ` {pt} ) )"),
        (name + "o", "oveq12d", f"{name}f {name}y",
         f"|- ( {c2} -> ( ( F ` y ) - y ) = ( ( F ` {pt} ) - {pt} ) )"),
        (name, "fvmptd", f"{name}g {name}o {mem} {real}",
         f"|- ( {ctx} -> ( {G} ` {pt} ) = ( ( F ` {pt} ) - {pt} ) )"),
    ]


def inii(name, pt, nlem, xlem, real):
    """Returns steps giving ( ph -> pt e. II ) from min and max bounds."""
    return [
        (name + "e0", "elicc2", "",
         f"|- ( ( M e. RR /\\ N e. RR ) -> ( {pt} e. {II} <-> "
         f"( {pt} e. RR /\\ M <_ {pt} /\\ {pt} <_ N ) ) )"),
        (name + "e", "syl2anc", f"mn mx {name}e0"),
        (name + "n0", nlem, "",
         f"|- ( ( A e. RR /\\ B e. RR ) -> {MN} <_ {pt} )"),
        (name + "n1", "syl2anc", f"1 2 {name}n0"),
        (name + "n", "eqbrtrd", f"3 {name}n1"),
        (name + "x0", xlem, "",
         f"|- ( ( A e. RR /\\ B e. RR ) -> {pt} <_ {MX} )"),
        (name + "x1", "syl2anc", f"1 2 {name}x0"),
        (name + "x", "breqtrrd", f"{name}x1 4"),
        (name, "mpbir3and", f"{real} {name}n {name}x {name}e"),
    ]


K = f"( ph /\\ c e. {II} )"
ivthiccfp3 = dict(
    label="ivthiccfp3", lean="exists__mem__uIcc__isFixedPt", module=IVT,
    text="A continuous real function ` F ` on the closed interval between "
    "` A ` and ` B ` (in either order) with ` A <_ ( F `` A ) ` and "
    "` ( F `` B ) <_ B ` has a fixed point.  Here ` M ` and ` N ` are the "
    "minimum and the maximum of ` A ` and ` B ` .  Compare ~ ivthiccfp , which "
    "needs ` A <_ B ` .  The proof applies ~ ivthicc to "
    "` ( ( F `` y ) - y ) ` between ` B ` and ` A ` .",
    hyps=[H1, H2, ("3", f"|- ( ph -> M = {MN} )"),
          ("4", f"|- ( ph -> N = {MX} )"),
          ("5", f"|- ( ph -> F e. ( {II} -cn-> RR ) )"),
          ("6", f"|- ( ph -> A <_ {FA} )"),
          ("7", f"|- ( ph -> {FB} <_ B )")],
    concl=f"|- ( ph -> E. c e. {II} ( F ` c ) = c )",
    steps=[
        ("mn0", "ifcld", "1 2", f"|- ( ph -> {MN} e. RR )"),
        ("mn", "eqeltrd", "3 mn0"),
        ("mx0", "ifcld", "2 1", f"|- ( ph -> {MX} e. RR )"),
        ("mx", "eqeltrd", "4 mx0"),
    ] + inii("ai", "A", "min1", "max1", "1")
    + inii("bi", "B", "min2", "max2", "2") + [
        ("sr0", "iccssre", "",
         f"|- ( ( M e. RR /\\ N e. RR ) -> {II} C_ RR )"),
        ("sr", "syl2anc", "mn mx sr0"),
        ("rc", "ax-resscn", ""),
        ("cf", "cncff", "",
         f"|- ( F e. ( {II} -cn-> RR ) -> F : {II} --> RR )"),
        ("ff", "syl", "5 cf"),
        ("fa", "ffvelcdmd", "ff ai"),
        ("fb", "ffvelcdmd", "ff bi"),
        ("sc", "sstrdi", "sr rc"),
        ("cc", "ssidd", "", "|- ( ph -> CC C_ CC )"),
        ("id0", "cncfmptid", "",
         f"|- ( ( {II} C_ CC /\\ CC C_ CC ) -> "
         f"( y e. {II} |-> y ) e. ( {II} -cn-> CC ) )"),
        ("id", "syl2anc", "sc cc id0"),
        ("fe", "feqmptd", "ff",
         f"|- ( ph -> F = ( y e. {II} |-> ( F ` y ) ) )"),
        ("ssc", "ssid", "", "|- CC C_ CC"),
        ("cs0", "cncfss", "",
         f"|- ( ( RR C_ CC /\\ CC C_ CC ) -> "
         f"( {II} -cn-> RR ) C_ ( {II} -cn-> CC ) )"),
        ("cs", "mp2an", "rc ssc cs0"),
        ("fc", "sselid", "cs 5"),
        ("fm", "eqeltrrd", "fe fc"),
        ("gc", "subcncf", "fm id"),
        ("yr", "sselda", "sr", f"|- ( ( ph /\\ y e. {II} ) -> y e. RR )"),
        ("fy", "ffvelcdmda", "ff",
         f"|- ( ( ph /\\ y e. {II} ) -> ( F ` y ) e. RR )"),
        ("gy", "resubcld", "fy yr"),
        ("geq", "eqid", "", f"|- {G} = {G}"),
        ("gf", "fmptd", "gy geq"),
        ("gx", "ffvelcdmda", "gf",
         f"|- ( ( ph /\\ x e. {II} ) -> ( {G} ` x ) e. RR )"),
        ("gar", "resubcld", "fa 1"),
        ("gbr", "resubcld", "fb 2"),
    ] + gval("ga", "ph", "A", "ai", "gar")
    + gval("gb", "ph", "B", "bi", "gbr") + [
        ("gaR", "eqeltrd", "ga gar"),
        ("gbR", "eqeltrd", "gb gbr"),
        ("l1", "suble0d", "fb 2"),
        ("l2", "mpbird", "7 l1"),
        ("l3", "eqbrtrd", "gb l2"),
        ("u1", "subge0d", "fa 1"),
        ("u2", "mpbird", "6 u1"),
        ("u3", "breqtrrd", "u2 ga"),
        ("z", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("el0", "elicc2", "",
         f"|- ( ( {GB} e. RR /\\ {GA} e. RR ) -> ( 0 e. ( {GB} [,] {GA} ) "
         f"<-> ( 0 e. RR /\\ {GB} <_ 0 /\\ 0 <_ {GA} ) ) )"),
        ("el", "syl2anc", "gbR gaR el0"),
        ("zin", "mpbir3and", "z l3 u3 el"),
        ("ssi", "ssidd", "", f"|- ( ph -> {II} C_ {II} )"),
        ("iv", "ivthicc", "mn mx bi ai ssi gc gx"),
        ("zr", "sseldd", "iv zin"),
        ("gfn", "ffnd", "gf"),
        ("fr0", "fvelrnb", "",
         f"|- ( {G} Fn {II} -> ( 0 e. ran {G} <-> "
         f"E. c e. {II} ( {G} ` c ) = 0 ) )"),
        ("fr", "syl", "gfn fr0"),
        ("ex", "mpbid", "zr fr"),
        ("kc", "simpr", "", f"|- ( {K} -> c e. {II} )"),
        ("kcr", "sselda", "sr", f"|- ( {K} -> c e. RR )"),
        ("kfc", "ffvelcdmda", "ff", f"|- ( {K} -> ( F ` c ) e. RR )"),
        ("kgr", "resubcld", "kfc kcr"),
    ] + gval("gk", K, "c", "kc", "kgr") + [
        ("b1", "eqeq1d", "gk",
         f"|- ( {K} -> ( ( {G} ` c ) = 0 <-> ( ( F ` c ) - c ) = 0 ) )"),
        ("kcc", "recnd", "kcr"),
        ("kfcc", "recnd", "kfc"),
        ("b2", "subeq0ad", "kfcc kcc"),
        ("b3", "bitrd", "b1 b2"),
        ("b4", "biimpd", "b3"),
        ("rx", "reximdva", "b4"),
        ("qed", "mpd", "ex rx"),
    ],
    dvlines=["$d c x y A $.", "$d c x y B $.", "$d c x y F $.",
             "$d c x y M $.", "$d c x y N $.", "$d c x y ph $."],
)

ALL = [cncficcsupub, cncficcinflb, ivthiccfp3]
