"""Order isomorphisms and strictly monotone maps in relational form."""
AUTHOR = "opus"
HOM = "Mathlib.Order.Hom.Basic"
IVL = "Mathlib.Order.Interval.Set.OrderIso"
MONO = "Mathlib.Order.Monotone.Basic"
WF = "Mathlib.Order.WellFounded"
ISO = "H Isom R , S ( A , B )"
F1O = "H : A -1-1-onto-> B"
CH = "( H ` C )"
DH = "( H ` D )"
CD = "( `' H ` D )"
CC = "( `' H ` C )"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


def isof(p):
    """Steps giving the isomorphism and its bijection under ` p ` ."""
    return [
        ("iso", "simpl", "", f"|- ( {p} -> {ISO} )"),
        ("fi", "isof1o", "", f"|- ( {ISO} -> {F1O} )"),
        ("f", "syl", "iso fi"),
    ]


P1 = f"( {ISO} /\\ ( C e. A /\\ D e. B ) )"
isorelcnv1 = dict(
    label="isorelcnv1", lean="OrderIso.lt__symm__apply", module=HOM,
    text="An element is related to the inverse image of a point exactly "
    "when its image is related to that point.  Compare ~ isorel .",
    hyps=[],
    concl=f"|- ( {P1} -> ( C R {CD} <-> {CH} S D ) )",
    steps=[
        *isof(P1),
        ("ca", "simprl", "", f"|- ( {P1} -> C e. A )"),
        ("db", "simprr", "", f"|- ( {P1} -> D e. B )"),
        ("cdi", "f1ocnvdm", "", f"|- ( ( {F1O} /\\ D e. B ) -> {CD} e. A )"),
        ("cd", "syl2anc", "f db cdi"),
        ("ri", "isorel", "",
         f"|- ( ( {ISO} /\\ ( C e. A /\\ {CD} e. A ) ) -> "
         f"( C R {CD} <-> {CH} S ( H ` {CD} ) ) )"),
        ("r", "syl12anc", "iso ca cd ri"),
        ("ei", "f1ocnvfv2", "",
         f"|- ( ( {F1O} /\\ D e. B ) -> ( H ` {CD} ) = D )"),
        ("e", "syl2anc", "f db ei"),
        ("b", "breq2d", "e",
         f"|- ( {P1} -> ( {CH} S ( H ` {CD} ) <-> {CH} S D ) )"),
        ("qed", "bitrd", "r b"),
    ],
)

isorelcnv2 = dict(
    label="isorelcnv2", lean="OrderIso.symm__apply__lt", module=HOM,
    text="The inverse image of a point is related to an element exactly "
    "when the point is related to the image of the element.  Compare "
    "~ isorelcnv1 .",
    hyps=[],
    concl=f"|- ( {P1} -> ( {CD} R C <-> D S {CH} ) )",
    steps=[
        *isof(P1),
        ("ca", "simprl", "", f"|- ( {P1} -> C e. A )"),
        ("db", "simprr", "", f"|- ( {P1} -> D e. B )"),
        ("cdi", "f1ocnvdm", "", f"|- ( ( {F1O} /\\ D e. B ) -> {CD} e. A )"),
        ("cd", "syl2anc", "f db cdi"),
        ("ri", "isorel", "",
         f"|- ( ( {ISO} /\\ ( {CD} e. A /\\ C e. A ) ) -> "
         f"( {CD} R C <-> ( H ` {CD} ) S {CH} ) )"),
        ("r", "syl12anc", "iso cd ca ri"),
        ("ei", "f1ocnvfv2", "",
         f"|- ( ( {F1O} /\\ D e. B ) -> ( H ` {CD} ) = D )"),
        ("e", "syl2anc", "f db ei"),
        ("b", "breq1d", "e",
         f"|- ( {P1} -> ( ( H ` {CD} ) S {CH} <-> D S {CH} ) )"),
        ("qed", "bitrd", "r b"),
    ],
)

ICNV = "`' H Isom S , R ( B , A )"
isoinicnv = dict(
    label="isoinicnv", lean="OrderIso.preimage__Iio", module=IVL,
    text="The preimage of an initial segment under an isomorphism is the "
    "initial segment of the inverse image.  Compare ~ isoini .",
    hyps=[],
    concl=f"|- ( ( {ISO} /\\ D e. B ) -> "
    f"( `' H \" ( B i^i ( `' S \" {{ D }} ) ) ) = "
    f"( A i^i ( `' R \" {{ {CD} }} ) ) )",
    steps=[
        ("c", "isocnv", "", f"|- ( {ISO} -> {ICNV} )"),
        ("i", "isoini", "",
         f"|- ( ( {ICNV} /\\ D e. B ) -> "
         f"( `' H \" ( B i^i ( `' S \" {{ D }} ) ) ) = "
         f"( A i^i ( `' R \" {{ {CD} }} ) ) )"),
        ("qed", "sylan", "c i"),
    ],
)


def ioo(a, r, c, d):
    """Returns the open interval between ` c ` and ` d ` in ` a ` ."""
    return f"( ( {a} i^i ( {r} \" {{ {c} }} ) ) i^i ( `' {r} \" {{ {d} }} ) )"


def ioo2(a, r, c, d):
    """Returns the same interval as an intersection of two rays."""
    return (f"( ( {a} i^i ( {r} \" {{ {c} }} ) ) i^i "
            f"( {a} i^i ( `' {r} \" {{ {d} }} ) ) )")


def iooeq(tag, a, r, c, d):
    """Steps proving that the two forms of an open interval are equal."""
    return [
        (tag + "1", "inass", "",
         f"|- {ioo(a, r, c, d)} = ( {a} i^i ( ( {r} \" {{ {c} }} ) i^i "
         f"( `' {r} \" {{ {d} }} ) ) )"),
        (tag + "2", "inindi", "",
         f"|- ( {a} i^i ( ( {r} \" {{ {c} }} ) i^i "
         f"( `' {r} \" {{ {d} }} ) ) ) = {ioo2(a, r, c, d)}"),
        (tag, "eqtri", f"{tag}1 {tag}2"),
    ]


IC = "H Isom `' R , `' S ( A , B )"
P2 = f"( {ISO} /\\ ( C e. A /\\ D e. A ) )"
XC = "( A i^i ( R \" { C } ) )"
YD = "( A i^i ( `' R \" { D } ) )"
SC = f"( B i^i ( S \" {{ {CH} }} ) )"
TD = f"( B i^i ( `' S \" {{ {DH} }} ) )"
isoimaioo = dict(
    label="isoimaioo", lean="OrderIso.image__Ioo", module=IVL,
    text="The image of an open interval under an isomorphism is the open "
    "interval between the images of its endpoints.  Compare ~ isoini .",
    hyps=[],
    concl=f"|- ( {P2} -> ( H \" {ioo('A', 'R', 'C', 'D')} ) = "
    f"{ioo('B', 'S', CH, DH)} )",
    steps=[
        *isof(P2),
        ("ca", "simprl", "", f"|- ( {P2} -> C e. A )"),
        ("da", "simprr", "", f"|- ( {P2} -> D e. A )"),
        *iooeq("ea", "A", "R", "C", "D"),
        ("la", "imaeq2i", "ea",
         f"|- ( H \" {ioo('A', 'R', 'C', 'D')} ) = "
         f"( H \" {ioo2('A', 'R', 'C', 'D')} )"),
        ("l", "a1i", "la",
         f"|- ( {P2} -> ( H \" {ioo('A', 'R', 'C', 'D')} ) = "
         f"( H \" {ioo2('A', 'R', 'C', 'D')} ) )"),
        ("cv", "f1ocnv", "", f"|- ( {F1O} -> `' H : B -1-1-onto-> A )"),
        ("fun", "f1ofun", "", "|- ( `' H : B -1-1-onto-> A -> Fun `' H )"),
        ("fc", "syl", "f cv"),
        ("fu", "syl", "fc fun"),
        ("mi", "imain", "",
         f"|- ( Fun `' H -> ( H \" {ioo2('A', 'R', 'C', 'D')} ) = "
         f"( ( H \" {XC} ) i^i ( H \" {YD} ) ) )"),
        ("m", "syl", "fu mi"),
        ("c2i", "isocnv2", "", f"|- ( {ISO} <-> {IC} )"),
        ("c2", "biimpi", "c2i"),
        ("ici", "isoini", "",
         f"|- ( ( {IC} /\\ C e. A ) -> "
         f"( H \" ( A i^i ( `' `' R \" {{ C }} ) ) ) = "
         f"( B i^i ( `' `' S \" {{ {CH} }} ) ) )"),
        ("icj", "sylan", "c2 ici"),
        ("ic", "syl2anc", "iso ca icj"),
        ("rr", "imacnvcnv", "", "|- ( `' `' R \" { C } ) = ( R \" { C } )"),
        ("rr2", "ineq2i", "rr",
         f"|- ( A i^i ( `' `' R \" {{ C }} ) ) = {XC}"),
        ("rr3", "imaeq2i", "rr2",
         f"|- ( H \" ( A i^i ( `' `' R \" {{ C }} ) ) ) = ( H \" {XC} )"),
        ("ss", "imacnvcnv", "",
         f"|- ( `' `' S \" {{ {CH} }} ) = ( S \" {{ {CH} }} )"),
        ("ss2", "ineq2i", "ss",
         f"|- ( B i^i ( `' `' S \" {{ {CH} }} ) ) = {SC}"),
        ("x", "3eqtr3g", "ic rr3 ss2"),
        ("yi", "isoini", "",
         f"|- ( ( {ISO} /\\ D e. A ) -> ( H \" {YD} ) = {TD} )"),
        ("y", "syl2anc", "iso da yi"),
        ("xy", "ineq12d", "x y",
         f"|- ( {P2} -> ( ( H \" {XC} ) i^i ( H \" {YD} ) ) = "
         f"( {SC} i^i {TD} ) )"),
        *iooeq("eb", "B", "S", CH, DH),
        ("r", "a1i", "eb",
         f"|- ( {P2} -> {ioo('B', 'S', CH, DH)} = ( {SC} i^i {TD} ) )"),
        ("lm", "eqtrd", "l m"),
        ("lx", "eqtrd", "lm xy"),
        ("qed", "eqtr4d", "lx r"),
    ],
)

P3 = f"( {ISO} /\\ ( C e. B /\\ D e. B ) )"
isocnvioo = dict(
    label="isocnvioo", lean="OrderIso.preimage__Ioo", module=IVL,
    text="The preimage of an open interval under an isomorphism is the open "
    "interval between the inverse images of its endpoints.",
    hyps=[],
    concl=f"|- ( {P3} -> ( `' H \" {ioo('B', 'S', 'C', 'D')} ) = "
    f"{ioo('A', 'R', CC, CD)} )",
    steps=[
        ("c", "isocnv", "", f"|- ( {ISO} -> {ICNV} )"),
        ("i", "isoimaioo", "",
         f"|- ( ( {ICNV} /\\ ( C e. B /\\ D e. B ) ) -> "
         f"( `' H \" {ioo('B', 'S', 'C', 'D')} ) = "
         f"{ioo('A', 'R', CC, CD)} )"),
        ("qed", "sylan", "c i"),
    ],
)

P4 = f"( {ISO} /\\ C e. A )"
isomax = dict(
    label="isomax", lean="OrderIso.isMax__apply", module=HOM,
    text="An isomorphism maps maximal elements to maximal elements, and "
    "only those.  Compare ~ isomin .",
    dvlines=dvs(("x", "y"), ("A", "B", "C", "H", "R", "S")) + ["$d x y $."],
    hyps=[],
    concl=f"|- ( {P4} -> ( A. y e. B -. {CH} S y <-> "
    f"A. x e. A -. C R x ) )",
    steps=[
        *isof(P4),
        ("fni", "f1ofn", "", f"|- ( {F1O} -> H Fn A )"),
        ("fn", "syl", "f fni"),
        ("h1", "breq2", "",
         f"|- ( y = ( H ` x ) -> ( {CH} S y <-> {CH} S ( H ` x ) ) )"),
        ("h", "notbid", "h1",
         f"|- ( y = ( H ` x ) -> ( -. {CH} S y <-> "
         f"-. {CH} S ( H ` x ) ) )"),
        ("rni", "ralrn", "h",
         f"|- ( H Fn A -> ( A. y e. ran H -. {CH} S y <-> "
         f"A. x e. A -. {CH} S ( H ` x ) ) )"),
        ("rn", "syl", "fn rni"),
        ("foi", "f1ofo", "", f"|- ( {F1O} -> H : A -onto-> B )"),
        ("fo", "syl", "f foi"),
        ("rbi", "forn", "", "|- ( H : A -onto-> B -> ran H = B )"),
        ("rb", "syl", "fo rbi"),
        ("eq", "raleqdv", "rb",
         f"|- ( {P4} -> ( A. y e. ran H -. {CH} S y <-> "
         f"A. y e. B -. {CH} S y ) )"),
        ("ri", "isorel", "",
         f"|- ( ( {ISO} /\\ ( C e. A /\\ x e. A ) ) -> "
         f"( C R x <-> {CH} S ( H ` x ) ) )"),
        ("r", "anassrs", "ri"),
        ("rn2", "notbid", "r",
         f"|- ( ( {P4} /\\ x e. A ) -> ( -. C R x <-> "
         f"-. {CH} S ( H ` x ) ) )"),
        ("all", "ralbidva", "rn2",
         f"|- ( {P4} -> ( A. x e. A -. C R x <-> "
         f"A. x e. A -. {CH} S ( H ` x ) ) )"),
        ("s", "bitr3d", "eq rn"),
        ("qed", "bitr4d", "s all"),
    ],
)

MIN = "( A. x e. A -. x R C /\\ A. y e. B -. y S D )"
P5 = f"( ( {ISO} /\\ S Or B ) /\\ ( C e. A /\\ D e. B ) /\\ {MIN} )"
isomineq = dict(
    label="isomineq", lean="OrderIso.map__bot'", module=HOM,
    text="An isomorphism onto a strict total order maps a minimal element "
    "to the minimal element.  Compare ~ isomin .",
    dvlines=dvs(("x", "y"), ("A", "B", "C", "D", "H", "R", "S")),
    hyps=[],
    concl=f"|- ( {P5} -> {CH} = D )",
    steps=[
        ("iso", "simp1l", "", f"|- ( {P5} -> {ISO} )"),
        ("so", "simp1r", "", f"|- ( {P5} -> S Or B )"),
        ("ca", "simp2l", "", f"|- ( {P5} -> C e. A )"),
        ("db", "simp2r", "", f"|- ( {P5} -> D e. B )"),
        ("ma", "simp3l", "", f"|- ( {P5} -> A. x e. A -. x R C )"),
        ("mb", "simp3r", "", f"|- ( {P5} -> A. y e. B -. y S D )"),
        ("fi", "isof1o", "", f"|- ( {ISO} -> {F1O} )"),
        ("f", "syl", "iso fi"),
        ("ffi", "f1of", "", f"|- ( {F1O} -> H : A --> B )"),
        ("ff", "syl", "f ffi"),
        ("cb", "ffvelcdmd", "ff ca", f"|- ( {P5} -> {CH} e. B )"),
        ("s1", "breq1", "", f"|- ( y = {CH} -> ( y S D <-> {CH} S D ) )"),
        ("s2", "notbid", "s1",
         f"|- ( y = {CH} -> ( -. y S D <-> -. {CH} S D ) )"),
        ("n1", "rspcdva", "s2 mb cb", f"|- ( {P5} -> -. {CH} S D )"),
        ("cdi", "f1ocnvdm", "", f"|- ( ( {F1O} /\\ D e. B ) -> {CD} e. A )"),
        ("cd", "syl2anc", "f db cdi"),
        ("t1", "breq1", "", f"|- ( x = {CD} -> ( x R C <-> {CD} R C ) )"),
        ("t2", "notbid", "t1",
         f"|- ( x = {CD} -> ( -. x R C <-> -. {CD} R C ) )"),
        ("n2", "rspcdva", "t2 ma cd", f"|- ( {P5} -> -. {CD} R C )"),
        ("rci", "isorelcnv2", "",
         f"|- ( ( {ISO} /\\ ( C e. A /\\ D e. B ) ) -> "
         f"( {CD} R C <-> D S {CH} ) )"),
        ("rc", "syl12anc", "iso ca db rci"),
        ("n3", "notbid", "rc",
         f"|- ( {P5} -> ( -. {CD} R C <-> -. D S {CH} ) )"),
        ("n4", "mpbid", "n2 n3"),
        ("j", "jca", "n1 n4"),
        ("ti", "sotrieq2", "",
         f"|- ( ( S Or B /\\ ( {CH} e. B /\\ D e. B ) ) -> "
         f"( {CH} = D <-> ( -. {CH} S D /\\ -. D S {CH} ) ) )"),
        ("t", "syl12anc", "so cb db ti"),
        ("qed", "mpbird", "j t"),
    ],
)

FX = "( F ` x )"
FY = "( F ` y )"
FW = "( F ` w )"
FFW = "( F ` ( F ` w ) )"
MONO1 = f"A. x e. A A. y e. A ( x R y -> {FX} R {FY} )"
WE = "( R We A /\\ R Se A )"
Q = f"( {WE} /\\ ( F : A --> A /\\ {MONO1} ) /\\ C e. A )"
K = f"( {Q} /\\ ( F ` C ) R C )"
BS = "{ z e. A | ( F ` z ) R z }"
L = f"( ( {K} /\\ w e. {BS} ) /\\ A. y e. {BS} -. y R w )"
NC = "-. ( F ` C ) R C"


def sub(tag, t):
    """Steps proving ` ( z = t -> ( ( F ` z ) R z <-> ( F ` t ) R t ) ) ` ."""
    return [
        (tag + "a", "fveq2", "", f"|- ( z = {t} -> ( F ` z ) = ( F ` {t} ) )"),
        (tag + "b", "id", "", f"|- ( z = {t} -> z = {t} )"),
        (tag, "breq12d", f"{tag}a {tag}b",
         f"|- ( z = {t} -> ( ( F ` z ) R z <-> ( F ` {t} ) R {t} ) )"),
    ]


wesmogt = dict(
    label="wesmogt", lean="StrictMono.le__apply", module=WF,
    text="A strictly increasing map from a set-like well-ordered class to "
    "itself never moves an element down.  Compare ~ smogt and ~ weniso .",
    dvlines=dvs(("w", "x", "y", "z"), ("A", "F", "R")) + dvs(
        ("w", "z"), ("C", "x", "y")) + ["$d w z $.", "$d x y $."],
    hyps=[],
    concl=f"|- ( {Q} -> {NC} )",
    steps=[
        ("we", "simpl1", "", f"|- ( {K} -> {WE} )"),
        ("ssi", "ssrab2", "", f"|- {BS} C_ A"),
        ("ss", "a1i", "ssi", f"|- ( {K} -> {BS} C_ A )"),
        ("ca", "simpl3", "", f"|- ( {K} -> C e. A )"),
        ("fc", "simpr", "", f"|- ( {K} -> ( F ` C ) R C )"),
        *sub("sc", "C"),
        ("cb", "elrabd", "sc ca fc", f"|- ( {K} -> C e. {BS} )"),
        ("nei", "ne0i", "", f"|- ( C e. {BS} -> {BS} =/= (/) )"),
        ("ne", "syl", "cb nei"),
        ("eui", "wereu2", "",
         f"|- ( ( {WE} /\\ ( {BS} C_ A /\\ {BS} =/= (/) ) ) -> "
         f"E! w e. {BS} A. y e. {BS} -. y R w )"),
        ("eu", "syl12anc", "we ss ne eui"),
        ("exi", "reurex", "",
         f"|- ( E! w e. {BS} A. y e. {BS} -. y R w -> "
         f"E. w e. {BS} A. y e. {BS} -. y R w )"),
        ("ex", "syl", "eu exi"),
        ("wbs", "simplr", "", f"|- ( {L} -> w e. {BS} )"),
        *sub("sw", "w"),
        ("wel", "elrab", "sw",
         f"|- ( w e. {BS} <-> ( w e. A /\\ {FW} R w ) )"),
        ("wb", "sylib", "wbs wel"),
        ("wa", "simpld", "wb"),
        ("fw", "simprd", "wb"),
        ("mk", "simpl2", "",
         f"|- ( {K} -> ( F : A --> A /\\ {MONO1} ) )"),
        ("m", "ad2antrr", "mk",
         f"|- ( {L} -> ( F : A --> A /\\ {MONO1} ) )"),
        ("ff", "simpld", "m"),
        ("mo", "simprd", "m"),
        ("fwa", "ffvelcdmd", "ff wa", f"|- ( {L} -> {FW} e. A )"),
        ("x1", "breq1", "", f"|- ( x = {FW} -> ( x R y <-> {FW} R y ) )"),
        ("x2", "fveq2", "", f"|- ( x = {FW} -> {FX} = {FFW} )"),
        ("x3", "breq1d", "x2",
         f"|- ( x = {FW} -> ( {FX} R {FY} <-> {FFW} R {FY} ) )"),
        ("x4", "imbi12d", "x1 x3",
         f"|- ( x = {FW} -> ( ( x R y -> {FX} R {FY} ) <-> "
         f"( {FW} R y -> {FFW} R {FY} ) ) )"),
        ("y1", "breq2", "", f"|- ( y = w -> ( {FW} R y <-> {FW} R w ) )"),
        ("y2", "fveq2", "", f"|- ( y = w -> {FY} = {FW} )"),
        ("y3", "breq2d", "y2",
         f"|- ( y = w -> ( {FFW} R {FY} <-> {FFW} R {FW} ) )"),
        ("y4", "imbi12d", "y1 y3",
         f"|- ( y = w -> ( ( {FW} R y -> {FFW} R {FY} ) <-> "
         f"( {FW} R w -> {FFW} R {FW} ) ) )"),
        ("rsi", "rspc2va", "x4 y4",
         f"|- ( ( ( {FW} e. A /\\ w e. A ) /\\ {MONO1} ) -> "
         f"( {FW} R w -> {FFW} R {FW} ) )"),
        ("rs", "syl21anc", "fwa wa mo rsi"),
        ("ffw", "mpd", "fw rs"),
        *sub("sf", FW),
        ("fwb", "elrabd", "sf fwa ffw", f"|- ( {L} -> {FW} e. {BS} )"),
        ("mn", "simpr", "", f"|- ( {L} -> A. y e. {BS} -. y R w )"),
        ("n1", "breq1", "", f"|- ( y = {FW} -> ( y R w <-> {FW} R w ) )"),
        ("n2", "notbid", "n1",
         f"|- ( y = {FW} -> ( -. y R w <-> -. {FW} R w ) )"),
        ("nfw", "rspcdva", "n2 mn fwb", f"|- ( {L} -> -. {FW} R w )"),
        ("abs", "pm2.21dd", "fw nfw", f"|- ( {L} -> {NC} )"),
        ("abse", "ex", "abs"),
        ("lim", "rexlimdva", "abse",
         f"|- ( {K} -> ( E. w e. {BS} A. y e. {BS} -. y R w -> {NC} ) )"),
        ("n", "mpd", "ex lim"),
        ("qed", "pm2.65da", "fc n"),
    ],
)

MONO2 = f"A. x e. A A. y e. A ( x R y -> {FX} S {FY} )"
P6 = f"( ( R Or A /\\ S Po B ) /\\ ( F : A --> B /\\ {MONO2} ) )"
DVF = dvs(("x", "y"), ("A", "B", "F", "R", "S"))
soisorn = dict(
    label="soisorn", lean=None, module=MONO,
    text="A strictly increasing map from a strict total order to a partial "
    "order is an isomorphism onto its range, as Mathlib's "
    "StrictMono.orderIso.  Compare ~ soisoi and ~ soisores .",
    dvlines=DVF,
    hyps=[],
    concl=f"|- ( {P6} -> F Isom R , S ( A , ran F ) )",
    steps=[
        ("ro", "simpll", "", f"|- ( {P6} -> R Or A )"),
        ("sp", "simplr", "", f"|- ( {P6} -> S Po B )"),
        ("f", "simprl", "", f"|- ( {P6} -> F : A --> B )"),
        ("m", "simprr", "", f"|- ( {P6} -> {MONO2} )"),
        ("rni", "frn", "", "|- ( F : A --> B -> ran F C_ B )"),
        ("rn", "syl", "f rni"),
        ("psi", "poss", "", "|- ( ran F C_ B -> ( S Po B -> S Po ran F ) )"),
        ("ps", "syl", "rn psi"),
        ("po", "mpd", "sp ps"),
        ("fni", "ffn", "", "|- ( F : A --> B -> F Fn A )"),
        ("fn", "syl", "f fni"),
        ("foi", "dffn4", "", "|- ( F Fn A <-> F : A -onto-> ran F )"),
        ("fo", "sylib", "fn foi"),
        ("si", "soisoi", "",
         f"|- ( ( ( R Or A /\\ S Po ran F ) /\\ "
         f"( F : A -onto-> ran F /\\ {MONO2} ) ) -> "
         f"F Isom R , S ( A , ran F ) )"),
        ("qed", "syl22anc", "ro po fo m si"),
    ],
)

soisof1 = dict(
    label="soisof1", lean="StrictMono.injective", module=MONO,
    text="A strictly increasing map from a strict total order to a partial "
    "order is one-to-one.",
    dvlines=DVF,
    hyps=[],
    concl=f"|- ( {P6} -> F : A -1-1-> B )",
    steps=[
        ("i", "soisorn", "", f"|- ( {P6} -> F Isom R , S ( A , ran F ) )"),
        ("fi", "isof1o", "",
         "|- ( F Isom R , S ( A , ran F ) -> F : A -1-1-onto-> ran F )"),
        ("f", "syl", "i fi"),
        ("f1i", "f1of1", "",
         "|- ( F : A -1-1-onto-> ran F -> F : A -1-1-> ran F )"),
        ("f1", "syl", "f f1i"),
        ("g", "simprl", "", f"|- ( {P6} -> F : A --> B )"),
        ("rni", "frn", "", "|- ( F : A --> B -> ran F C_ B )"),
        ("rn", "syl", "g rni"),
        ("ssi", "f1ss", "",
         "|- ( ( F : A -1-1-> ran F /\\ ran F C_ B ) -> F : A -1-1-> B )"),
        ("qed", "syl2anc", "f1 rn ssi"),
    ],
)

soisorel = dict(
    label="soisorel", lean="StrictMono.lt__iff__lt", module=MONO,
    text="A strictly increasing map from a strict total order to a partial "
    "order reflects the order.  Compare ~ isorel .",
    dvlines=DVF,
    hyps=[],
    concl=f"|- ( ( {P6} /\\ ( C e. A /\\ D e. A ) ) -> "
    "( C R D <-> ( F ` C ) S ( F ` D ) ) )",
    steps=[
        ("i", "soisorn", "", f"|- ( {P6} -> F Isom R , S ( A , ran F ) )"),
        ("ri", "isorel", "",
         "|- ( ( F Isom R , S ( A , ran F ) /\\ ( C e. A /\\ D e. A ) ) -> "
         "( C R D <-> ( F ` C ) S ( F ` D ) ) )"),
        ("qed", "sylan", "i ri"),
    ],
)

ALL = [isorelcnv1, isorelcnv2, isoinicnv, isoimaioo, isocnvioo, isomax,
       isomineq, wesmogt, soisorn, soisof1, soisorel]
