"""Element facts for prime ideals from Mathlib."""
AUTHOR = "opus"
PRIME = "Mathlib.RingTheory.Ideal.Prime"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "t": "|- .x. = ( .r ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "z": "|- .0. = ( 0g ` R )",
    "e": "|- E = ( Unit ` R )",
    "g": "|- .^ = ( .g ` ( mulGrp ` R ) )",
}
PI = "( PrmIdeal ` R )"
LI = "( LIdeal ` R )"
RP = f"( R e. Ring /\\ P e. {PI} )"
CP = f"( R e. CRing /\\ P e. {PI} )"
XY = "( X .x. Y )"


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def crng(c, r="cr", p="p"):
    """Returns steps giving the ring and the prime ideal as a left ideal."""
    return [
        ("cri", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("r", "syl", f"{r} cri", f"|- ( {c} -> R e. Ring )"),
        ("pli", "prmidlidl", "", f"|- ( {RP} -> P e. {LI} )"),
        ("pl", "syl2anc", f"r {p} pli", f"|- ( {c} -> P e. {LI} )"),
    ]


prmidln1 = dict(
    label="prmidln1", lean="Ideal.IsPrime.one__notMem", module=PRIME,
    text="A prime ideal does not contain the unity.  Compare ~ pridln1 .",
    hyps=hyps("b o"),
    concl=f"|- ( {RP} -> -. .1. e. P )",
    steps=[
        eqid("t", "( .r ` R )"),
        ("r", "simpl", "", f"|- ( {RP} -> R e. Ring )"),
        ("pli", "prmidlidl", "", f"|- ( {RP} -> P e. {LI} )"),
        ("nr", "prmidlnr", "b t", f"|- ( {RP} -> P =/= B )"),
        ("ni", "pridln1", "b o",
         f"|- ( ( R e. Ring /\\ P e. {LI} /\\ P =/= B ) -> -. .1. e. P )"),
        ("qed", "syl3anc", "r pli nr ni"),
    ],
)

CU = f"( {RP} /\\ X e. E )"
DU = f"( {CU} /\\ X e. P )"
JX = "( ( invr ` R ) ` X )"
prmidlnunit = dict(
    label="prmidlnunit", lean="Ideal.notMem__of__isUnit", module=PRIME,
    text="A prime ideal contains no unit.  Compare ~ prmidln1 .",
    hyps=hyps("b e"),
    concl=f"|- ( {CU} -> -. X e. P )",
    steps=[
        eqid("t", "( .r ` R )"),
        eqid("o", "( 1r ` R )"),
        eqid("ji", "( invr ` R )"),
        eqid("le", LI),
        ("r", "simplll", "", f"|- ( {DU} -> R e. Ring )"),
        ("p", "simpllr", "", f"|- ( {DU} -> P e. {PI} )"),
        ("x", "simplr", "", f"|- ( {DU} -> X e. E )"),
        ("xp", "simpr", "", f"|- ( {DU} -> X e. P )"),
        ("pli", "prmidlidl", "", f"|- ( {RP} -> P e. {LI} )"),
        ("pl", "syl2anc", "r p pli"),
        ("us", "unitss", "b e"),
        ("jei", "unitinvcl", "e ji",
         f"|- ( ( R e. Ring /\\ X e. E ) -> {JX} e. E )"),
        ("je", "syl2anc", "r x jei"),
        ("jb", "sselid", "us je"),
        ("lii", "unitlinv", "e ji t o",
         f"|- ( ( R e. Ring /\\ X e. E ) -> "
         f"( {JX} ( .r ` R ) X ) = ( 1r ` R ) )"),
        ("li", "syl2anc", "r x lii"),
        ("lvi", "lidllinvel", "le b t o",
         f"|- ( ( ( R e. Ring /\\ P e. {LI} ) /\\ ( X e. P /\\ {JX} e. B /\\ "
         f"( {JX} ( .r ` R ) X ) = ( 1r ` R ) ) ) -> P = B )"),
        ("eq", "syl23anc", "r pl xp jb li lvi"),
        ("ex", "ex", "eq", f"|- ( {CU} -> ( X e. P -> P = B ) )"),
        ("nc", "necon3ad", "ex", f"|- ( {CU} -> ( P =/= B -> -. X e. P ) )"),
        ("nri", "prmidlnr", "b t", f"|- ( {RP} -> P =/= B )"),
        ("nr", "adantr", "nri", f"|- ( {CU} -> P =/= B )"),
        ("qed", "mpd", "nr nc"),
    ],
)

C0 = f"( {CP} /\\ ( X e. B /\\ Y e. B /\\ {XY} = .0. ) )"
prmidlmul0 = dict(
    label="prmidlmul0", lean="Ideal.IsPrime.mem__or__mem__of__mul__eq__zero",
    module=PRIME,
    text="If a product is zero, one of the factors is in a given prime "
    "ideal of a commutative ring.  Compare ~ prmidlc .",
    hyps=hyps("b t z"),
    concl=f"|- ( {C0} -> ( X e. P \\/ Y e. P ) )",
    steps=[
        eqid("le", LI),
        ("cr", "simpll", "", f"|- ( {C0} -> R e. CRing )"),
        ("p", "simplr", "", f"|- ( {C0} -> P e. {PI} )"),
        ("x", "simpr1", "", f"|- ( {C0} -> X e. B )"),
        ("y", "simpr2", "", f"|- ( {C0} -> Y e. B )"),
        ("e0", "simpr3", "", f"|- ( {C0} -> {XY} = .0. )"),
        *crng(C0),
        ("z0i", "lidl0cl", "le z",
         f"|- ( ( R e. Ring /\\ P e. {LI} ) -> .0. e. P )"),
        ("z0", "syl2anc", "r pl z0i"),
        ("xyp", "eqeltrd", "e0 z0", f"|- ( {C0} -> {XY} e. P )"),
        ("ci", "prmidlc", "b t",
         f"|- ( ( {CP} /\\ ( X e. B /\\ Y e. B /\\ {XY} e. P ) ) -> "
         "( X e. P \\/ Y e. P ) )"),
        ("qed", "syl23anc", "cr p x y xyp ci"),
    ],
)

CB = f"( {CP} /\\ ( X e. B /\\ Y e. B ) )"
DB = f"( {CB} /\\ {XY} e. P )"
EX = f"( {CB} /\\ X e. P )"
EY = f"( {CB} /\\ Y e. P )"
prmidlmulb = dict(
    label="prmidlmulb", lean="Ideal.IsPrime.mul__mem__iff__mem__or__mem",
    module=PRIME,
    text="A product is in a prime ideal of a commutative ring iff one of "
    "the factors is.  Compare ~ prmidlc .",
    hyps=hyps("b t"),
    concl=f"|- ( {CB} -> ( {XY} e. P <-> ( X e. P \\/ Y e. P ) ) )",
    steps=[
        eqid("le", LI),
        ("cr1", "simplll", "", f"|- ( {DB} -> R e. CRing )"),
        ("p1", "simpllr", "", f"|- ( {DB} -> P e. {PI} )"),
        ("x1", "simplrl", "", f"|- ( {DB} -> X e. B )"),
        ("y1", "simplrr", "", f"|- ( {DB} -> Y e. B )"),
        ("xy1", "simpr", "", f"|- ( {DB} -> {XY} e. P )"),
        ("cr", "simpll", "", f"|- ( {CB} -> R e. CRing )"),
        ("p", "simplr", "", f"|- ( {CB} -> P e. {PI} )"),
        ("x", "simprl", "", f"|- ( {CB} -> X e. B )"),
        ("y", "simprr", "", f"|- ( {CB} -> Y e. B )"),
        ("ci", "prmidlc", "b t",
         f"|- ( ( {CP} /\\ ( X e. B /\\ Y e. B /\\ {XY} e. P ) ) -> "
         "( X e. P \\/ Y e. P ) )"),
        ("c1", "syl23anc", "cr1 p1 x1 y1 xy1 ci"),
        ("d1", "ex", "c1"),
        *crng(CB),
        ("mci", "lidlmcl", "le b t",
         f"|- ( ( ( R e. Ring /\\ P e. {LI} ) /\\ ( Y e. B /\\ X e. P ) ) "
         "-> ( Y .x. X ) e. P )"),
        ("rx", "adantr", "r", f"|- ( {EX} -> R e. Ring )"),
        ("plx", "adantr", "pl", f"|- ( {EX} -> P e. {LI} )"),
        ("yx", "adantr", "y", f"|- ( {EX} -> Y e. B )"),
        ("xx", "simpr", "", f"|- ( {EX} -> X e. P )"),
        ("m1", "syl22anc", "rx plx yx xx mci"),
        ("cmi", "crngcom", "b t",
         f"|- ( ( R e. CRing /\\ X e. B /\\ Y e. B ) -> "
         f"{XY} = ( Y .x. X ) )"),
        ("cm", "syl3anc", "cr x y cmi"),
        ("cmx", "adantr", "cm", f"|- ( {EX} -> {XY} = ( Y .x. X ) )"),
        ("m2", "eqeltrd", "cmx m1"),
        ("d2", "ex", "m2"),
        ("mci2", "lidlmcl", "le b t",
         f"|- ( ( ( R e. Ring /\\ P e. {LI} ) /\\ ( X e. B /\\ Y e. P ) ) "
         f"-> {XY} e. P )"),
        ("ry", "adantr", "r", f"|- ( {EY} -> R e. Ring )"),
        ("ply", "adantr", "pl", f"|- ( {EY} -> P e. {LI} )"),
        ("xy", "adantr", "x", f"|- ( {EY} -> X e. B )"),
        ("yy", "simpr", "", f"|- ( {EY} -> Y e. P )"),
        ("m3", "syl22anc", "ry ply xy yy mci2"),
        ("d3", "ex", "m3"),
        ("d4", "jaod", "d2 d3"),
        ("qed", "impbid", "d1 d4"),
    ],
)

CL = f"( {CP} /\\ ( X e. ( B \\ P ) /\\ Y e. B ) )"
prmidlmulbl = dict(
    label="prmidlmulbl", lean="Ideal.IsPrime.mul__mem__left__iff",
    module=PRIME,
    text="If the left factor is not in a prime ideal of a commutative "
    "ring, a product is in the ideal iff the right factor is.  Compare "
    "~ prmidlc2 .",
    hyps=hyps("b t"),
    concl=f"|- ( {CL} -> ( {XY} e. P <-> Y e. P ) )",
    steps=[
        ("cp", "simpl", "", f"|- ( {CL} -> {CP} )"),
        ("xd", "simprl", "", f"|- ( {CL} -> X e. ( B \\ P ) )"),
        ("x", "eldifad", "xd"),
        ("y", "simprr", "", f"|- ( {CL} -> Y e. B )"),
        ("xn", "eldifbd", "xd"),
        ("bi", "prmidlmulb", "b t",
         f"|- ( ( {CP} /\\ ( X e. B /\\ Y e. B ) ) -> "
         f"( {XY} e. P <-> ( X e. P \\/ Y e. P ) ) )"),
        ("b1", "syl12anc", "cp x y bi"),
        ("ofi", "biorf", "",
         "|- ( -. X e. P -> ( Y e. P <-> ( X e. P \\/ Y e. P ) ) )"),
        ("of", "syl", "xn ofi"),
        ("qed", "bitr4d", "b1 of"),
    ],
)

CR = f"( {CP} /\\ ( X e. B /\\ Y e. ( B \\ P ) ) )"
prmidlmulbr = dict(
    label="prmidlmulbr", lean="Ideal.IsPrime.mul__mem__right__iff",
    module=PRIME,
    text="If the right factor is not in a prime ideal of a commutative "
    "ring, a product is in the ideal iff the left factor is.  Compare "
    "~ prmidlmulbl .",
    hyps=hyps("b t"),
    concl=f"|- ( {CR} -> ( {XY} e. P <-> X e. P ) )",
    steps=[
        ("cp", "simpl", "", f"|- ( {CR} -> {CP} )"),
        ("x", "simprl", "", f"|- ( {CR} -> X e. B )"),
        ("yd", "simprr", "", f"|- ( {CR} -> Y e. ( B \\ P ) )"),
        ("y", "eldifad", "yd"),
        ("yn", "eldifbd", "yd"),
        ("bi", "prmidlmulb", "b t",
         f"|- ( ( {CP} /\\ ( X e. B /\\ Y e. B ) ) -> "
         f"( {XY} e. P <-> ( X e. P \\/ Y e. P ) ) )"),
        ("b1", "syl12anc", "cp x y bi"),
        ("ofi", "biorf", "",
         "|- ( -. Y e. P -> ( X e. P <-> ( Y e. P \\/ X e. P ) ) )"),
        ("of", "syl", "yn ofi"),
        ("oc", "orcom", "",
         "|- ( ( X e. P \\/ Y e. P ) <-> ( Y e. P \\/ X e. P ) )"),
        ("of2", "bitr4di", "of oc"),
        ("qed", "bitr4d", "b1 of2"),
    ],
)

NX = "( N .^ X )"
MG = "( mulGrp ` R )"
CE = f"( {CP} /\\ ( X e. B /\\ N e. NN0 /\\ {NX} e. P ) )"
DE = f"( {CE} /\\ -. X e. P )"
prmidlexp = dict(
    label="prmidlexp", lean="Ideal.IsPrime.mem__of__pow__mem", module=PRIME,
    text="If a power of an element is in a prime ideal of a commutative "
    "ring, so is the element.  Compare ~ prmidlsubm .",
    hyps=hyps("b g"),
    concl=f"|- ( {CE} -> X e. P )",
    steps=[
        ("cr", "simplll", "", f"|- ( {DE} -> R e. CRing )"),
        ("p", "simpllr", "", f"|- ( {DE} -> P e. {PI} )"),
        ("x", "simplr1", "", f"|- ( {DE} -> X e. B )"),
        ("n", "simplr2", "", f"|- ( {DE} -> N e. NN0 )"),
        ("xn", "simpr", "", f"|- ( {DE} -> -. X e. P )"),
        ("xd", "eldifd", "x xn"),
        ("sm", "prmidlsubm", "b cr p",
         f"|- ( {DE} -> ( B \\ P ) e. ( SubMnd ` {MG} ) )"),
        ("mci", "submmulgcl", "g",
         f"|- ( ( ( B \\ P ) e. ( SubMnd ` {MG} ) /\\ N e. NN0 /\\ "
         f"X e. ( B \\ P ) ) -> {NX} e. ( B \\ P ) )"),
        ("mc", "syl3anc", "sm n xd mci"),
        ("mn", "eldifbd", "mc"),
        ("ex", "ex", "mn",
         f"|- ( {CE} -> ( -. X e. P -> -. {NX} e. P ) )"),
        ("c4", "con4d", "ex"),
        ("np", "simpr3", "", f"|- ( {CE} -> {NX} e. P )"),
        ("qed", "mpd", "np c4"),
    ],
)

CF = f"( {CP} /\\ ( X e. B /\\ N e. NN ) )"
DF = f"( {CF} /\\ X e. P )"
GF = f"( {CF} /\\ {NX} e. P )"
prmidlexpb = dict(
    label="prmidlexpb", lean="Ideal.IsPrime.pow__mem__iff__mem", module=PRIME,
    text="A positive power of an element is in a prime ideal of a "
    "commutative ring iff the element is.  Compare ~ prmidlexp and "
    "~ lidlexpcl .",
    hyps=hyps("b g"),
    concl=f"|- ( {CF} -> ( {NX} e. P <-> X e. P ) )",
    steps=[
        eqid("t", "( .r ` R )"),
        eqid("le", LI),
        ("cp", "simpll", "", f"|- ( {GF} -> {CP} )"),
        ("x1", "simplrl", "", f"|- ( {GF} -> X e. B )"),
        ("nn", "simplrr", "", f"|- ( {GF} -> N e. NN )"),
        ("n0i", "nnnn0", "", "|- ( N e. NN -> N e. NN0 )"),
        ("n0", "syl", "nn n0i"),
        ("np", "simpr", "", f"|- ( {GF} -> {NX} e. P )"),
        ("ei", "prmidlexp", "b g",
         f"|- ( ( {CP} /\\ ( X e. B /\\ N e. NN0 /\\ {NX} e. P ) ) -> "
         "X e. P )"),
        ("e1", "syl13anc", "cp x1 n0 np ei"),
        ("d1", "ex", "e1"),
        ("cr", "simplll", "", f"|- ( {DF} -> R e. CRing )"),
        ("p", "simpllr", "", f"|- ( {DF} -> P e. {PI} )"),
        *crng(DF),
        ("xp", "simpr", "", f"|- ( {DF} -> X e. P )"),
        ("n", "simplrr", "", f"|- ( {DF} -> N e. NN )"),
        ("eci", "lidlexpcl", "le g",
         f"|- ( ( ( R e. Ring /\\ P e. {LI} ) /\\ ( X e. P /\\ N e. NN ) ) "
         f"-> {NX} e. P )"),
        ("ec", "syl22anc", "r pl xp n eci"),
        ("d2", "ex", "ec"),
        ("qed", "impbid", "d1 d2"),
    ],
)

Z1 = "{ .0. }"
CD = f"( R e. DivRing /\\ P e. {PI} )"
prmidldrng = dict(
    label="prmidldrng", lean="Ideal.eq__bot__of__prime", module=PRIME,
    text="The only prime ideal of a division ring is the zero ideal.  "
    "Compare ~ drngnidl .",
    hyps=hyps("b z"),
    concl=f"|- ( {CD} -> P = {Z1} )",
    steps=[
        eqid("t", "( .r ` R )"),
        eqid("le", LI),
        ("d", "simpl", "", f"|- ( {CD} -> R e. DivRing )"),
        ("p", "simpr", "", f"|- ( {CD} -> P e. {PI} )"),
        ("ri", "drngring", "", "|- ( R e. DivRing -> R e. Ring )"),
        ("r", "syl", "d ri"),
        ("pli", "prmidlidl", "", f"|- ( {RP} -> P e. {LI} )"),
        ("pl", "syl2anc", "r p pli"),
        ("ni", "drngnidl", "b z le",
         f"|- ( R e. DivRing -> {LI} = {{ {Z1} , B }} )"),
        ("n", "syl", "d ni"),
        ("pp", "eleqtrd", "pl n"),
        ("o", "elpri", "", f"|- ( P e. {{ {Z1} , B }} -> "
         f"( P = {Z1} \\/ P = B ) )"),
        ("o1", "syl", "pp o"),
        ("o2", "orcomd", "o1"),
        ("o3", "ord", "o2", f"|- ( {CD} -> ( -. P = B -> P = {Z1} ) )"),
        ("nri", "prmidlnr", "b t", f"|- ( {RP} -> P =/= B )"),
        ("nr", "syl2anc", "r p nri"),
        ("nn", "neneqd", "nr"),
        ("qed", "mpd", "nn o3"),
    ],
)

ALL = [
    prmidln1, prmidlnunit, prmidlmul0, prmidlmulb, prmidlmulbl,
    prmidlmulbr, prmidlexp, prmidlexpb, prmidldrng,
]
