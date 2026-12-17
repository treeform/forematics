"""Continuous functions on subsets of the complex numbers, from Mathlib."""
AUTHOR = "opus"
IVT = "Mathlib.Topology.Order.IntermediateValue"
OCL = "Mathlib.Topology.Order.OrderClosed"
CMP = "Mathlib.Topology.Order.Compact"
CON = "Mathlib.Topology.ContinuousOn"

AB = "( A [,] B )"
FA = "( F ` A )"
FB = "( F ` B )"
H1 = ("1", "|- ( ph -> A e. RR )")
H2 = ("2", "|- ( ph -> B e. RR )")
H3 = ("3", "|- ( ph -> U e. RR )")
H4 = ("4", "|- ( ph -> A <_ B )")
H5 = ("5", f"|- ( ph -> {AB} C_ D )")
H7 = ("7", "|- ( ph -> F e. ( D -cn-> CC ) )")
H8 = ("8", f"|- ( ( ph /\\ x e. {AB} ) -> ( F ` x ) e. RR )")
IVDV = ["$d c x A $.", "$d c x B $.", "$d c x D $.", "$d c x F $.",
        "$d c x U $.", "$d c x ph $."]


def fval(name, pt, mem):
    """Returns steps giving ( ph -> ( F ` pt ) e. RR ) from hypothesis 8."""
    return [
        (name + "q", "fveq2", "", f"|- ( x = {pt} -> ( F ` x ) = ( F ` {pt} ) )"),
        (name + "b", "eleq1d", name + "q",
         f"|- ( x = {pt} -> ( ( F ` x ) e. RR <-> ( F ` {pt} ) e. RR ) )"),
        (name, "rspcdva", f"{name}b ral {mem}"),
    ]


def ivt(label, lean, h9, cint, strict, rel, eqside):
    """Builds a half-open intermediate value theorem.

    h9 is the hypothesis on U, cint the interval of the conclusion, strict
    the theorem used when the inequality is strict, rel a pair (lo, hi) for
    the non-strict part of h9 and eqside the endpoint of the equality case.
    """
    lo, hi = rel
    ps = f"( ph /\\ {lo} < {hi} )"
    concl = f"E. c e. {cint} ( F ` c ) = U"
    ioo = "( A (,) B )"
    left = cint == "( A [,) B )"
    # Which conjunct of h9 is the non-strict one.
    nsfirst = h9.split(" /\\ ")[0].count("<_") == 1
    steps = [
        ("ar", "rexrd", "1"), ("br", "rexrd", "2"),
        ("a0", "lbicc2", "",
         f"|- ( ( A e. RR* /\\ B e. RR* /\\ A <_ B ) -> A e. {AB} )"),
        ("aicc", "syl3anc", "ar br 4 a0"),
        ("b0", "ubicc2", "",
         f"|- ( ( A e. RR* /\\ B e. RR* /\\ A <_ B ) -> B e. {AB} )"),
        ("bicc", "syl3anc", "ar br 4 b0"),
        ("ral", "ralrimiva", "8"),
    ] + fval("fa", "A", "aicc") + fval("fb", "B", "bicc") + [
        ("hl", "simpld", "9"), ("hr", "simprd", "9"),
    ]
    ns, st = ("hl", "hr") if nsfirst else ("hr", "hl")
    body = h9[len("|- ( ph -> ( "):-len(" ) )")]
    c1, c2s = body.split(" /\\ ")
    sstmt = c2s if nsfirst else c1
    # Order of F A and F B: the chain lo' <_ U < hi' or lo' < U <_ hi'.
    up = "( F ` A ) <_ U" in h9 or "U <_ ( F ` B )" in h9
    first, last = ("fa", "fb") if up else ("fb", "fa")
    chain = "lelttrd" if nsfirst else "ltletrd"
    steps += [("ord", chain, f"{first} 3 {last} hl hr")]
    if up:
        steps += [("ne0", "ltned", f"{first} ord"), ("ne", "necomd", "ne0")]
    else:
        steps += [("ne", "ltned", f"{first} ord")]
    steps += [
        ("feq", "fveq2", "", f"|- ( B = A -> {FB} = {FA} )"),
        ("nei", "necon3i", "feq"),
        ("bna", "syl", "ne nei"),
        ("altb", "leneltd", "1 2 4 bna"),
    ]
    # Strict case under ps.
    p8 = f"|- ( ( {ps} /\\ x e. {AB} ) -> ( F ` x ) e. RR )"
    want = ("|- ( ph -> ( ( F ` A ) < U /\\ U < ( F ` B ) ) )"
            if strict == "ivth" else
            "|- ( ph -> ( ( F ` B ) < U /\\ U < ( F ` A ) ) )")
    sfirst = want.split(" /\\ ")[0].endswith(f"{lo} < {hi}")
    steps += [
        ("p1", "adantr", "1", f"|- ( {ps} -> A e. RR )"),
        ("p2", "adantr", "2", f"|- ( {ps} -> B e. RR )"),
        ("p3", "adantr", "3", f"|- ( {ps} -> U e. RR )"),
        ("p4", "adantr", "altb", f"|- ( {ps} -> A < B )"),
        ("p5", "adantr", "5", f"|- ( {ps} -> {AB} C_ D )"),
        ("p7", "adantr", "7", f"|- ( {ps} -> F e. ( D -cn-> CC ) )"),
        ("p8", "adantlr", "8", p8),
        ("ps", "simpr", "", f"|- ( {ps} -> {lo} < {hi} )"),
        ("po0", "adantr", st, f"|- ( {ps} -> {sstmt} )"),
    ]
    steps += [("p9", "jca", "ps po0" if sfirst else "po0 ps")]
    steps += [("iv", strict, "p1 p2 p3 p4 p5 p7 p8 p9",
               f"|- ( {ps} -> E. c e. {ioo} ( F ` c ) = U )")]
    if left:
        steps += [
            ("ss0", "ioossico", "", f"|- {ioo} C_ {cint}"),
            ("ss", "a1i", "ss0", f"|- ( ph -> {ioo} C_ {cint} )"),
        ]
    else:
        steps += [
            ("un0", "ioounsn", "",
             "|- ( ( A e. RR* /\\ B e. RR* /\\ A < B ) -> "
             f"( {ioo} u. {{ B }} ) = {cint} )"),
            ("un", "syl3anc", "ar br altb un0"),
            ("ss0", "ssun1", "", f"|- {ioo} C_ ( {ioo} u. {{ B }} )"),
            ("ss", "sseqtrid", "ss0 un"),
        ]
    steps += [
        ("rx0", "ssrexv", "",
         f"|- ( {ioo} C_ {cint} -> ( E. c e. {ioo} ( F ` c ) = U -> "
         f"{concl} ) )"),
        ("rx", "syl", "ss rx0"),
        ("rxp", "adantr", "rx",
         f"|- ( {ps} -> ( E. c e. {ioo} ( F ` c ) = U -> {concl} ) )"),
        ("sc", "mpd", "iv rxp"),
        ("case1", "ex", "sc"),
    ]
    # Equality case.
    e = eqside
    fe = f"( F ` {e} )"
    if left:
        steps += [("m0", "lbico1", "",
                   f"|- ( ( A e. RR* /\\ B e. RR* /\\ A < B ) -> A e. {cint} )")]
    else:
        steps += [("m0", "ubioc1", "",
                   f"|- ( ( A e. RR* /\\ B e. RR* /\\ A < B ) -> B e. {cint} )")]
    steps += [
        ("mem", "syl3anc", "ar br altb m0"),
        ("cq", "fveq2", "", f"|- ( c = {e} -> ( F ` c ) = {fe} )"),
        ("cb", "eqeq1d", "cq",
         f"|- ( c = {e} -> ( ( F ` c ) = U <-> {fe} = U ) )"),
        ("rc", "rspcev", "cb",
         f"|- ( ( {e} e. {cint} /\\ {fe} = U ) -> {concl} )"),
        ("e1", "sylan", "mem rc"),
        ("e2", "ex", "e1"),
    ]
    if lo == fe:
        c2 = "e2"
    else:
        steps += [
            ("ec", "eqcom", "", f"|- ( U = {fe} <-> {fe} = U )"),
            ("case2", "biimtrid", "ec e2"),
        ]
        c2 = "case2"
    lor = "fa" if lo == FA else ("fb" if lo == FB else "3")
    hir = "fa" if hi == FA else ("fb" if hi == FB else "3")
    steps += [
        ("lb", "leloed", f"{lor} {hir}"),
        ("dj", "mpbid", f"{ns} lb"),
        ("qed", "mpjaod", f"case1 {c2} dj"),
    ]
    return dict(
        label=label, lean=lean, module=IVT,
        hyps=[H1, H2, H3, H4, H5, H7, H8, ("9", h9)],
        concl=f"|- ( ph -> {concl} )",
        steps=steps,
        dvlines=IVDV,
    )


ivthico = ivt(
    "ivthico", "intermediate__value__Ico",
    "|- ( ph -> ( ( F ` A ) <_ U /\\ U < ( F ` B ) ) )",
    "( A [,) B )", "ivth", (FA, "U"), "A")
ivthico["text"] = (
    "Intermediate value theorem on a half-open interval: a continuous real "
    "function on ` ( A [,] B ) ` takes every value of ` ( ( F `` A ) [,) "
    "( F `` B ) ) ` on ` ( A [,) B ) ` .  Compare ~ ivth and ~ ivthle .")

ivthico2 = ivt(
    "ivthico2", "intermediate__value__Ico'",
    "|- ( ph -> ( ( F ` B ) < U /\\ U <_ ( F ` A ) ) )",
    "( A [,) B )", "ivth2", ("U", FA), "A")
ivthico2["text"] = (
    "Intermediate value theorem on a half-open interval, decreasing case: "
    "every value of ` ( ( F `` B ) (,] ( F `` A ) ) ` is taken on "
    "` ( A [,) B ) ` .  Compare ~ ivth2 .")

ivthioc = ivt(
    "ivthioc", "intermediate__value__Ioc",
    "|- ( ph -> ( ( F ` A ) < U /\\ U <_ ( F ` B ) ) )",
    "( A (,] B )", "ivth", ("U", FB), "B")
ivthioc["text"] = (
    "Intermediate value theorem on a half-open interval: every value of "
    "` ( ( F `` A ) (,] ( F `` B ) ) ` is taken on ` ( A (,] B ) ` .  "
    "Compare ~ ivth .")

ivthioc2 = ivt(
    "ivthioc2", "intermediate__value__Ioc'",
    "|- ( ph -> ( ( F ` B ) <_ U /\\ U < ( F ` A ) ) )",
    "( A (,] B )", "ivth2", (FB, "U"), "B")
ivthioc2["text"] = (
    "Intermediate value theorem on a half-open interval, decreasing case: "
    "every value of ` ( ( F `` B ) [,) ( F `` A ) ) ` is taken on "
    "` ( A (,] B ) ` .  Compare ~ ivth2 .")


G = f"( y e. {AB} |-> ( y - ( F ` y ) ) )"
GA = f"( {G} ` A )"
GB = f"( {G} ` B )"
ENDS = [
    ("ar", "rexrd", "1"), ("br", "rexrd", "2"),
    ("a0", "lbicc2", "",
     f"|- ( ( A e. RR* /\\ B e. RR* /\\ A <_ B ) -> A e. {AB} )"),
    ("aicc", "syl3anc", "ar br 3 a0"),
    ("b0", "ubicc2", "",
     f"|- ( ( A e. RR* /\\ B e. RR* /\\ A <_ B ) -> B e. {AB} )"),
    ("bicc", "syl3anc", "ar br 3 b0"),
    ("sr0", "iccssre", "", f"|- ( ( A e. RR /\\ B e. RR ) -> {AB} C_ RR )"),
    ("sr", "syl2anc", "1 2 sr0"),
    ("rc", "ax-resscn", ""),
]
FPDV = ["$d c x y A $.", "$d c x y B $.", "$d c x y F $.", "$d c x y ph $."]


def gval(name, ctx, pt, mem, real):
    """Returns steps giving ( ctx -> ( G ` pt ) = ( pt - ( F ` pt ) ) )."""
    c2 = f"( {ctx} /\\ y = {pt} )"
    return [
        (name + "g", "eqidd", "", f"|- ( {ctx} -> {G} = {G} )"),
        (name + "y", "simpr", "", f"|- ( {c2} -> y = {pt} )"),
        (name + "f", "fveq2d", name + "y",
         f"|- ( {c2} -> ( F ` y ) = ( F ` {pt} ) )"),
        (name + "o", "oveq12d", f"{name}y {name}f",
         f"|- ( {c2} -> ( y - ( F ` y ) ) = ( {pt} - ( F ` {pt} ) ) )"),
        (name, "fvmptd", f"{name}g {name}o {mem} {real}",
         f"|- ( {ctx} -> ( {G} ` {pt} ) = ( {pt} - ( F ` {pt} ) ) )"),
    ]


K = f"( ph /\\ c e. {AB} )"
ivthiccfp = dict(
    label="ivthiccfp", lean="exists__mem__Icc__isFixedPt", module=IVT,
    text="A continuous real function ` F ` on ` ( A [,] B ) ` with "
    "` A <_ ( F `` A ) ` and ` ( F `` B ) <_ B ` has a fixed point.  "
    "The proof applies ~ ivthicc to "
    "` ( y e. ( A [,] B ) |-> ( y - ( F `` y ) ) ) ` .",
    hyps=[H1, H2, ("3", "|- ( ph -> A <_ B )"),
          ("4", f"|- ( ph -> F e. ( {AB} -cn-> RR ) )"),
          ("5", f"|- ( ph -> A <_ {FA} )"),
          ("6", f"|- ( ph -> {FB} <_ B )")],
    concl=f"|- ( ph -> E. c e. {AB} ( F ` c ) = c )",
    steps=ENDS + [
        ("cf", "cncff", "",
         f"|- ( F e. ( {AB} -cn-> RR ) -> F : {AB} --> RR )"),
        ("ff", "syl", "4 cf"),
        ("fa", "ffvelcdmd", "ff aicc"),
        ("fb", "ffvelcdmd", "ff bicc"),
        ("sc", "sstrdi", "sr rc"),
        ("cc", "ssidd", "", "|- ( ph -> CC C_ CC )"),
        ("id0", "cncfmptid", "",
         f"|- ( ( {AB} C_ CC /\\ CC C_ CC ) -> "
         f"( y e. {AB} |-> y ) e. ( {AB} -cn-> CC ) )"),
        ("id", "syl2anc", "sc cc id0"),
        ("fe", "feqmptd", "ff",
         f"|- ( ph -> F = ( y e. {AB} |-> ( F ` y ) ) )"),
        ("ssc", "ssid", "", "|- CC C_ CC"),
        ("cs0", "cncfss", "",
         f"|- ( ( RR C_ CC /\\ CC C_ CC ) -> "
         f"( {AB} -cn-> RR ) C_ ( {AB} -cn-> CC ) )"),
        ("cs", "mp2an", "rc ssc cs0"),
        ("fc", "sselid", "cs 4"),
        ("fm", "eqeltrrd", "fe fc"),
        ("gc", "subcncf", "id fm"),
        ("yr", "sselda", "sr", f"|- ( ( ph /\\ y e. {AB} ) -> y e. RR )"),
        ("fy", "ffvelcdmda", "ff",
         f"|- ( ( ph /\\ y e. {AB} ) -> ( F ` y ) e. RR )"),
        ("gy", "resubcld", "yr fy"),
        ("geq", "eqid", "", f"|- {G} = {G}"),
        ("gf", "fmptd", "gy geq"),
        ("gx", "ffvelcdmda", "gf",
         f"|- ( ( ph /\\ x e. {AB} ) -> ( {G} ` x ) e. RR )"),
        ("gar", "resubcld", "1 fa"),
        ("gbr", "resubcld", "2 fb"),
    ] + gval("ga", "ph", "A", "aicc", "gar")
    + gval("gb", "ph", "B", "bicc", "gbr") + [
        ("gaR", "eqeltrd", "ga gar"),
        ("gbR", "eqeltrd", "gb gbr"),
        ("l1", "suble0d", "1 fa"),
        ("l2", "mpbird", "5 l1"),
        ("l3", "eqbrtrd", "ga l2"),
        ("u1", "subge0d", "2 fb"),
        ("u2", "mpbird", "6 u1"),
        ("u3", "breqtrrd", "u2 gb"),
        ("z", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("el0", "elicc2", "",
         f"|- ( ( {GA} e. RR /\\ {GB} e. RR ) -> ( 0 e. ( {GA} [,] {GB} ) "
         f"<-> ( 0 e. RR /\\ {GA} <_ 0 /\\ 0 <_ {GB} ) ) )"),
        ("el", "syl2anc", "gaR gbR el0"),
        ("zin", "mpbir3and", "z l3 u3 el"),
        ("ssab", "ssidd", "", f"|- ( ph -> {AB} C_ {AB} )"),
        ("iv", "ivthicc", "1 2 aicc bicc ssab gc gx"),
        ("zr", "sseldd", "iv zin"),
        ("gfn", "ffnd", "gf"),
        ("fr0", "fvelrnb", "",
         f"|- ( {G} Fn {AB} -> ( 0 e. ran {G} <-> "
         f"E. c e. {AB} ( {G} ` c ) = 0 ) )"),
        ("fr", "syl", "gfn fr0"),
        ("ex", "mpbid", "zr fr"),
        ("kc", "simpr", "", f"|- ( {K} -> c e. {AB} )"),
        ("kcr", "sselda", "sr", f"|- ( {K} -> c e. RR )"),
        ("kfc", "ffvelcdmda", "ff", f"|- ( {K} -> ( F ` c ) e. RR )"),
        ("kgr", "resubcld", "kcr kfc"),
    ] + gval("gk", K, "c", "kc", "kgr") + [
        ("b1", "eqeq1d", "gk",
         f"|- ( {K} -> ( ( {G} ` c ) = 0 <-> ( c - ( F ` c ) ) = 0 ) )"),
        ("kcc", "recnd", "kcr"),
        ("kfcc", "recnd", "kfc"),
        ("b2", "subeq0ad", "kcc kfcc"),
        ("b3", "bitrd", "b1 b2"),
        ("b4", "eqcom", "", "|- ( c = ( F ` c ) <-> ( F ` c ) = c )"),
        ("b5", "bitrdi", "b3 b4"),
        ("b6", "biimpd", "b5"),
        ("rx", "reximdva", "b6"),
        ("qed", "mpd", "ex rx"),
    ],
    dvlines=FPDV,
)

ivthiccfp2 = dict(
    label="ivthiccfp2", lean="exists__mem__Icc__isFixedPt__of__mapsTo",
    module=IVT,
    text="A continuous function from ` ( A [,] B ) ` to itself has a fixed "
    "point.  Compare ~ ivthiccfp .",
    hyps=[H1, H2, ("3", "|- ( ph -> A <_ B )"),
          ("4", f"|- ( ph -> F e. ( {AB} -cn-> {AB} ) )")],
    concl=f"|- ( ph -> E. c e. {AB} ( F ` c ) = c )",
    steps=ENDS + [
        ("rca", "a1i", "rc", "|- ( ph -> RR C_ CC )"),
        ("cs0", "cncfss", "",
         f"|- ( ( {AB} C_ RR /\\ RR C_ CC ) -> "
         f"( {AB} -cn-> {AB} ) C_ ( {AB} -cn-> RR ) )"),
        ("cs", "syl2anc", "sr rca cs0"),
        ("fr", "sseldd", "cs 4"),
        ("cf", "cncff", "",
         f"|- ( F e. ( {AB} -cn-> {AB} ) -> F : {AB} --> {AB} )"),
        ("ff", "syl", "4 cf"),
        ("fa", "ffvelcdmd", "ff aicc"),
        ("fb", "ffvelcdmd", "ff bicc"),
        ("ea0", "elicc2", "",
         f"|- ( ( A e. RR /\\ B e. RR ) -> ( {FA} e. {AB} <-> "
         f"( {FA} e. RR /\\ A <_ {FA} /\\ {FA} <_ B ) ) )"),
        ("ea1", "syl2anc", "1 2 ea0"),
        ("ea", "mpbid", "fa ea1"),
        ("la", "simp2d", "ea"),
        ("eb0", "elicc2", "",
         f"|- ( ( A e. RR /\\ B e. RR ) -> ( {FB} e. {AB} <-> "
         f"( {FB} e. RR /\\ A <_ {FB} /\\ {FB} <_ B ) ) )"),
        ("eb1", "syl2anc", "1 2 eb0"),
        ("eb", "mpbid", "fb eb1"),
        ("lb", "simp3d", "eb"),
        ("qed", "ivthiccfp", "1 2 3 fr la lb",
         f"|- ( ph -> E. c e. {AB} ( F ` c ) = c )"),
    ],
    dvlines=["$d c A $.", "$d c B $.", "$d c F $.", "$d c ph $."],
)


MA = "( x e. X |-> A )"
MB = "( x e. X |-> B )"
MX = "if ( A <_ B , B , A )"
MN = "if ( A <_ B , A , B )"
PX = "( ph /\\ x e. X )"
HA = ("a", f"|- ( ph -> {MA} e. ( X -cn-> RR ) )")
HB = ("b", f"|- ( ph -> {MB} e. ( X -cn-> RR ) )")
MMDV = ["$d x X $.", "$d x ph $."]


def tocc():
    """Returns steps moving both hypotheses to ( X -cn-> CC )."""
    return [
        ("rc", "ax-resscn", ""),
        ("sc", "ssid", "", "|- CC C_ CC"),
        ("cs0", "cncfss", "",
         "|- ( ( RR C_ CC /\\ CC C_ CC ) -> "
         "( X -cn-> RR ) C_ ( X -cn-> CC ) )"),
        ("cs", "mp2an", "rc sc cs0"),
        ("ac", "sselid", "cs a"),
        ("bc", "sselid", "cs b"),
        ("af0", "cncff", "", f"|- ( {MA} e. ( X -cn-> RR ) -> {MA} : X --> RR )"),
        ("af", "syl", "a af0"),
        ("bf0", "cncff", "", f"|- ( {MB} e. ( X -cn-> RR ) -> {MB} : X --> RR )"),
        ("bf", "syl", "b bf0"),
        ("ar", "fvmptelcdm", "af"),
        ("br", "fvmptelcdm", "bf"),
        ("s", "addcncf", "ac bc"),
    ]


def tore(term, cc):
    """Returns steps moving ( x e. X |-> term ) from CC to RR codomain."""
    m = f"( x e. X |-> {term} )"
    return [
        ("tr", "ifcld", "br ar" if term == MX else "ar br",
         f"|- ( {PX} -> {term} e. RR )"),
        ("teq", "eqid", "", f"|- {m} = {m}"),
        ("tf", "fmptd", "tr teq"),
        ("rca", "a1i", "rc", "|- ( ph -> RR C_ CC )"),
        ("cd0", "cncfcdm", "",
         f"|- ( ( RR C_ CC /\\ {m} e. ( X -cn-> CC ) ) -> "
         f"( {m} e. ( X -cn-> RR ) <-> {m} : X --> RR ) )"),
        ("cd", "syl2anc", f"rca {cc} cd0"),
        ("qed", "mpbird", "tf cd"),
    ]


S2 = "( ( ( A + B ) + ( abs ` ( A - B ) ) ) / 2 )"
maxcncf = dict(
    label="maxcncf", lean="Continuous.max", module=OCL,
    text="The maximum of two continuous real functions is continuous.  The "
    "proof uses ~ absmax .",
    hyps=[HA, HB],
    concl=f"|- ( ph -> ( x e. X |-> {MX} ) e. ( X -cn-> RR ) )",
    steps=tocc() + [
        ("d", "subcncf", "ac bc"),
        ("ab0", "abscncf", ""),
        ("abs0", "cncfss", "",
         "|- ( ( RR C_ CC /\\ CC C_ CC ) -> "
         "( CC -cn-> RR ) C_ ( CC -cn-> CC ) )"),
        ("abs1", "mp2an", "rc sc abs0"),
        ("abs2", "sselii", "abs1 ab0"),
        ("absc", "a1i", "abs2", "|- ( ph -> abs e. ( CC -cn-> CC ) )"),
        ("ad", "cncfmpt1f", "absc d"),
        ("t", "addcncf", "s ad"),
        ("x0", "cncfrss", "", f"|- ( {MA} e. ( X -cn-> RR ) -> X C_ CC )"),
        ("xs", "syl", "a x0"),
        ("n0", "2ne0", ""),
        ("t0", "2cn", ""),
        ("t1", "eldifsn", "", "|- ( 2 e. ( CC \\ { 0 } ) <-> "
         "( 2 e. CC /\\ 2 =/= 0 ) )"),
        ("t2", "mpbir2an", "t0 n0 t1"),
        ("t3", "a1i", "t2", "|- ( ph -> 2 e. ( CC \\ { 0 } ) )"),
        ("t4", "difss", "", "|- ( CC \\ { 0 } ) C_ CC"),
        ("t5", "a1i", "t4", "|- ( ph -> ( CC \\ { 0 } ) C_ CC )"),
        ("t6", "cncfmptc", "",
         "|- ( ( 2 e. ( CC \\ { 0 } ) /\\ X C_ CC /\\ "
         "( CC \\ { 0 } ) C_ CC ) -> ( x e. X |-> 2 ) e. "
         "( X -cn-> ( CC \\ { 0 } ) ) )"),
        ("two", "syl3anc", "t3 xs t5 t6"),
        ("q", "divcncf", "t two"),
        ("e0", "absmax", "",
         f"|- ( ( A e. RR /\\ B e. RR ) -> {MX} = {S2} )"),
        ("e", "syl2anc", "ar br e0"),
        ("me", "mpteq2dva", "e"),
        ("mc", "eqeltrd", "me q"),
    ] + tore(MX, "mc"),
    dvlines=MMDV,
)

mincncf = dict(
    label="mincncf", lean=None, module=OCL,
    text="The minimum of two continuous real functions is continuous, "
    "the order dual of Continuous.max in Lean's Mathlib.  "
    "Compare ~ maxcncf .",
    hyps=[HA, HB],
    concl=f"|- ( ph -> ( x e. X |-> {MN} ) e. ( X -cn-> RR ) )",
    steps=tocc() + [
        ("mx", "maxcncf", "a b"),
        ("mxc", "sselid", "cs mx"),
        ("d", "subcncf", "s mxc"),
        ("arc", "recnd", "ar"),
        ("brc", "recnd", "br"),
        ("pc", "addcld", "arc brc"),
        ("xr", "ifcld", "br ar", f"|- ( {PX} -> {MX} e. RR )"),
        ("xc", "recnd", "xr"),
        ("nr", "ifcld", "ar br", f"|- ( {PX} -> {MN} e. RR )"),
        ("nc", "recnd", "nr"),
        ("e0", "subadd2d", "pc xc nc"),
        ("e1", "minaddmaxd", "ar br"),
        ("e2", "mpbird", "e1 e0"),
        ("e", "eqcomd", "e2"),
        ("me", "mpteq2dva", "e"),
        ("mc", "eqeltrd", "me d"),
    ] + tore(MN, "mc"),
    dvlines=MMDV,
)

EL = ("A. x e. (/) A. y e. RR+ E. z e. RR+ A. w e. (/) ( ( abs ` ( x - w ) ) "
      "< z -> ( abs ` ( ( (/) ` x ) - ( (/) ` w ) ) ) < y )")
cncf0 = dict(
    label="cncf0", lean="continuousOn__empty", module=CON,
    text="The empty function is continuous on the empty set.",
    hyps=[],
    concl="|- ( B C_ CC -> (/) e. ( (/) -cn-> B ) )",
    steps=[
        ("z0", "0ss", "", "|- (/) C_ CC"),
        ("z", "a1i", "z0", "|- ( B C_ CC -> (/) C_ CC )"),
        ("i", "id", "", "|- ( B C_ CC -> B C_ CC )"),
        ("e0", "elcncf", "",
         "|- ( ( (/) C_ CC /\\ B C_ CC ) -> ( (/) e. ( (/) -cn-> B ) <-> "
         f"( (/) : (/) --> B /\\ {EL} ) ) )"),
        ("e", "syl2anc", "z i e0"),
        ("f0", "f0", "", "|- (/) : (/) --> B"),
        ("f", "a1i", "f0", "|- ( B C_ CC -> (/) : (/) --> B )"),
        ("r0", "ral0", "", f"|- {EL}"),
        ("r", "a1i", "r0", f"|- ( B C_ CC -> {EL} )"),
        ("j", "jca", "f r"),
        ("qed", "mpbird", "j e"),
    ],
    dvlines=["$d x y z w B $."],
)

cncfreseq = dict(
    label="cncfreseq", lean="ContinuousOn.congr", module=CON,
    text="A function that agrees on ` A ` with a continuous function ` F ` "
    "is continuous on ` A ` .",
    hyps=[("1", "|- ( ph -> F e. ( A -cn-> B ) )"),
          ("2", "|- ( ph -> G Fn C )"),
          ("3", "|- ( ph -> A C_ C )"),
          ("4", "|- ( ( ph /\\ x e. A ) -> ( G ` x ) = ( F ` x ) )")],
    concl="|- ( ph -> ( G |` A ) e. ( A -cn-> B ) )",
    steps=[
        ("rf", "fnssresd", "2 3"),
        ("cf", "cncff", "", "|- ( F e. ( A -cn-> B ) -> F : A --> B )"),
        ("ff", "syl", "1 cf"),
        ("fn", "ffnd", "ff"),
        ("v0", "fvres", "", "|- ( x e. A -> ( ( G |` A ) ` x ) = ( G ` x ) )"),
        ("v", "adantl", "v0",
         "|- ( ( ph /\\ x e. A ) -> ( ( G |` A ) ` x ) = ( G ` x ) )"),
        ("e", "eqtrd", "v 4"),
        ("eq", "eqfnfvd", "rf fn e"),
        ("qed", "eqeltrd", "eq 1"),
    ],
    dvlines=["$d x A $.", "$d x F $.", "$d x G $.", "$d x ph $."],
)

P3 = f"( A e. RR /\\ B e. RR /\\ F e. ( {AB} -cn-> RR ) )"
Q = f"( {P3} /\\ z e. RR )"
QY = f"( {Q} /\\ y e. {AB} )"
R1 = f"A. y e. {AB} ( abs ` ( F ` y ) ) <_ z"
R2 = f"A. y e. {AB} -u z <_ ( F ` y )"
EX = f"E. x e. RR A. y e. {AB} x <_ ( F ` y )"
cncficcbdlb = dict(
    label="cncficcbdlb", lean="IsCompact.bddBelow__image", module=CMP,
    text="A continuous real function on a closed interval is bounded below.  "
    "Compare ~ cniccbdd and ~ bndth .",
    hyps=[],
    concl=f"|- ( {P3} -> {EX} )",
    steps=[
        ("p1", "simp1", "", f"|- ( {P3} -> A e. RR )"),
        ("p2", "simp2", "", f"|- ( {P3} -> B e. RR )"),
        ("p3", "simp3", "", f"|- ( {P3} -> F e. ( {AB} -cn-> RR ) )"),
        ("rc", "ax-resscn", ""),
        ("sc", "ssid", "", "|- CC C_ CC"),
        ("cs0", "cncfss", "",
         f"|- ( ( RR C_ CC /\\ CC C_ CC ) -> "
         f"( {AB} -cn-> RR ) C_ ( {AB} -cn-> CC ) )"),
        ("cs", "mp2an", "rc sc cs0"),
        ("fc", "sselid", "cs p3"),
        ("bd0", "cniccbdd", "",
         f"|- ( ( A e. RR /\\ B e. RR /\\ F e. ( {AB} -cn-> CC ) ) -> "
         f"E. z e. RR {R1} )"),
        ("bd", "syl3anc", "p1 p2 fc bd0"),
        ("cf", "cncff", "",
         f"|- ( F e. ( {AB} -cn-> RR ) -> F : {AB} --> RR )"),
        ("ff", "syl", "p3 cf"),
        ("fy0", "ffvelcdmda", "ff",
         f"|- ( ( {P3} /\\ y e. {AB} ) -> ( F ` y ) e. RR )"),
        ("fy", "adantlr", "fy0", f"|- ( {QY} -> ( F ` y ) e. RR )"),
        ("zr", "simplr", "", f"|- ( {QY} -> z e. RR )"),
        ("ab", "absled", "fy zr"),
        ("ai", "biimpd", "ab"),
        ("sl", "simpl", "",
         "|- ( ( -u z <_ ( F ` y ) /\\ ( F ` y ) <_ z ) -> -u z <_ ( F ` y ) )"),
        ("i", "syl6", "ai sl"),
        ("ra", "ralimdva", "i"),
        ("zr2", "simpr", "", f"|- ( {Q} -> z e. RR )"),
        ("rn", "renegcl", "", "|- ( z e. RR -> -u z e. RR )"),
        ("nz", "syl", "zr2 rn"),
        ("bq", "breq1", "",
         "|- ( x = -u z -> ( x <_ ( F ` y ) <-> -u z <_ ( F ` y ) ) )"),
        ("rb", "ralbidv", "bq",
         f"|- ( x = -u z -> ( A. y e. {AB} x <_ ( F ` y ) <-> {R2} ) )"),
        ("rce", "rspcev", "rb", f"|- ( ( -u z e. RR /\\ {R2} ) -> {EX} )"),
        ("q1", "adantr", "nz", f"|- ( ( {Q} /\\ {R1} ) -> -u z e. RR )"),
        ("q2", "imp", "ra"),
        ("q3", "syl2anc", "q1 q2 rce"),
        ("q4", "ex", "q3"),
        ("q5", "rexlimdva", "q4"),
        ("qed", "mpd", "bd q5"),
    ],
    dvlines=["$d x y z A $.", "$d x y z B $.", "$d x y z F $."],
)

ALL = [ivthico, ivthico2, ivthioc, ivthioc2, ivthiccfp, ivthiccfp2,
       maxcncf, mincncf, cncf0, cncfreseq, cncficcbdlb]
