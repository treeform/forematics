"""Full and faithful functors, from Mathlib."""
AUTHOR = "opus"
FF = "Mathlib.CategoryTheory.Functor.FullyFaithful"

HB = ("b", "|- B = ( Base ` C )")
HH = ("h", "|- H = ( Hom ` C )")
HJ = ("j", "|- J = ( Hom ` D )")
HFF = ("f", "|- ( ph -> F ( ( C Full D ) i^i ( C Faith D ) ) G )")
HX = ("x", "|- ( ph -> X e. B )")
HY = ("y", "|- ( ph -> Y e. B )")
HZ = ("z", "|- ( ph -> Z e. B )")

BC = "( Base ` C )"
HC = "( Hom ` C )"
HD = "( Hom ` D )"
HE = "( Hom ` E )"
K = "( G o.func F )"
PX = "( ( 1st ` F ) ` x )"
PY = "( ( 1st ` F ) ` y )"
M = "( x ( 2nd ` F ) y )"
L = f"( {PX} ( 2nd ` G ) {PY} )"
S = f"( x {HC} y )"
T = f"( {PX} {HD} {PY} )"
U = f"( ( ( 1st ` G ) ` {PX} ) {HE} ( ( 1st ` G ) ` {PY} ) )"
LM = f"( {L} o. {M} )"
CTX = f"( ph /\\ ( x e. {BC} /\\ y e. {BC} ) )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def lift(pairs):
    """Returns adantr steps that move hypotheses into the context."""
    return [
        (f"{n}'", "adantr", n, f"|- ( {CTX} -> {body} )")
        for n, body in pairs
    ]


def relform(name, fun, rel, relthm, hyp):
    """Returns steps turning ` fun e. rel ` into the relation form."""
    return [
        (f"{name}0", relthm, "", f"|- Rel {rel}"),
        (f"{name}1", "1st2ndbr", "",
         f"|- ( ( Rel {rel} /\\ {fun} e. {rel} ) -> "
         f"( 1st ` {fun} ) {rel} ( 2nd ` {fun} ) )"),
        (name, "sylancr", f"{name}0 {hyp} {name}1"),
    ]


def finish(rel, all_, iso, quant, ids="eB eH eJ"):
    """Returns the steps from the quantified statement to ` F e. rel ` ."""
    return [
        ("th", iso, ids,
         f"|- ( ( 1st ` F ) {rel} ( 2nd ` F ) <-> "
         f"( ( 1st ` F ) ( C Func D ) ( 2nd ` F ) /\\ "
         f"A. x e. {BC} A. y e. {BC} {quant} ) )"),
        ("br", "sylanbrc", f"fr {all_} th"),
        ("db", "df-br", "",
         f"|- ( ( 1st ` F ) {rel} ( 2nd ` F ) <-> "
         f"<. ( 1st ` F ) , ( 2nd ` F ) >. e. {rel} )"),
        ("bd", "sylib", "br db"),
        ("e0", "1st2nd", "",
         "|- ( ( Rel ( C Func D ) /\\ F e. ( C Func D ) ) -> "
         "F = <. ( 1st ` F ) , ( 2nd ` F ) >. )"),
        ("eq", "sylancr", "fr0 f e0"),
        ("qed", "eqeltrd", "eq bd"),
    ]


IDS = [
    eqid("eB", BC), eqid("eH", HC), eqid("eJ", HD), eqid("eK", HE),
]
DVS = ["$d x y C $.", "$d x y D $.", "$d x y E $.", "$d x y F $.",
       "$d x y G $.", "$d x y ph $."]

fthcofth = dict(
    label="fthcofth", lean="CategoryTheory.Functor.Faithful.of__comp",
    module=FF,
    text="If the composite ` G o. F ` of two functors is faithful, then "
    "` F ` is faithful.  Compare ~ cofth .",
    hyps=[("f", "|- ( ph -> F e. ( C Func D ) )"),
          ("g", "|- ( ph -> G e. ( D Func E ) )"),
          ("k", f"|- ( ph -> {K} e. ( C Faith E ) )")],
    concl="|- ( ph -> F e. ( C Faith D ) )",
    dvlines=DVS,
    steps=IDS + relform("fr", "F", "( C Func D )", "relfunc", "f")
    + relform("kr", K, "( C Faith E )", "relfth", "k") + [
        ("xb", "simprl", "", f"|- ( {CTX} -> x e. {BC} )"),
        ("yb", "simprr", "", f"|- ( {CTX} -> y e. {BC} )"),
    ] + lift([("f", "F e. ( C Func D )"), ("g", "G e. ( D Func E )"),
              ("fr", "( 1st ` F ) ( C Func D ) ( 2nd ` F )"),
              ("kr", f"( 1st ` {K} ) ( C Faith E ) ( 2nd ` {K} )")]) + [
        ("mf", "funcf2", "eB eH eJ fr' xb yb"),
        ("kf", "fthf1", "eB eH eK kr' xb yb"),
        ("c2", "cofu2nd", "eB f' g' xb yb"),
        ("e1", "f1eq1", "",
         f"|- ( ( x ( 2nd ` {K} ) y ) = {LM} -> "
         f"( ( x ( 2nd ` {K} ) y ) : {S} -1-1-> "
         f"( ( ( 1st ` {K} ) ` x ) {HE} ( ( 1st ` {K} ) ` y ) ) <-> "
         f"{LM} : {S} -1-1-> "
         f"( ( ( 1st ` {K} ) ` x ) {HE} ( ( 1st ` {K} ) ` y ) ) ) )"),
        ("e2", "syl", "c2 e1"),
        ("lm", "mpbid", "kf e2"),
        ("co1", "coass", "",
         f"|- ( ( `' {LM} o. {L} ) o. {M} ) = ( `' {LM} o. {LM} )"),
        ("co2a", "f1cocnv1", "",
         f"|- ( {LM} : {S} -1-1-> "
         f"( ( ( 1st ` {K} ) ` x ) {HE} ( ( 1st ` {K} ) ` y ) ) -> "
         f"( `' {LM} o. {LM} ) = ( _I |` {S} ) )"),
        ("co2", "syl", "lm co2a"),
        ("co3", "eqtrid", "co1 co2"),
        ("fc", "fcof1", "",
         f"|- ( ( {M} : {S} --> {T} /\\ "
         f"( ( `' {LM} o. {L} ) o. {M} ) = ( _I |` {S} ) ) -> "
         f"{M} : {S} -1-1-> {T} )"),
        ("inj", "syl2anc", "mf co3 fc"),
        ("all", "ralrimivva", "inj"),
    ] + finish("( C Faith D )", "all", "isfth2", f"{M} : {S} -1-1-> {T}"),
)

fullcofull = dict(
    label="fullcofull",
    lean="CategoryTheory.Functor.Full.of__comp__faithful", module=FF,
    text="If the composite ` G o. F ` of two functors is full and ` G ` is "
    "faithful, then ` F ` is full.  Compare ~ cofull .",
    hyps=[("f", "|- ( ph -> F e. ( C Func D ) )"),
          ("g", "|- ( ph -> G e. ( D Faith E ) )"),
          ("k", f"|- ( ph -> {K} e. ( C Full E ) )")],
    concl="|- ( ph -> F e. ( C Full D ) )",
    dvlines=DVS,
    steps=IDS + [
        eqid("eBD", "( Base ` D )"),
        ("ff", "fthfunc", "", "|- ( D Faith E ) C_ ( D Func E )"),
        ("g2", "sselid", "ff g"),
    ] + relform("fr", "F", "( C Func D )", "relfunc", "f")
    + relform("gr", "G", "( D Faith E )", "relfth", "g")
    + relform("kr", K, "( C Full E )", "relfull", "k") + [
        ("xb", "simprl", "", f"|- ( {CTX} -> x e. {BC} )"),
        ("yb", "simprr", "", f"|- ( {CTX} -> y e. {BC} )"),
    ] + lift([("f", "F e. ( C Func D )"), ("g2", "G e. ( D Func E )"),
              ("fr", "( 1st ` F ) ( C Func D ) ( 2nd ` F )"),
              ("gr", "( 1st ` G ) ( D Faith E ) ( 2nd ` G )"),
              ("kr", f"( 1st ` {K} ) ( C Full E ) ( 2nd ` {K} )")]) + [
        ("mf", "funcf2", "eB eH eJ fr' xb yb"),
        ("fp", "funcf1", "eB eBD fr'"),
        ("px", "ffvelcdmd", "fp xb"),
        ("py", "ffvelcdmd", "fp yb"),
        ("lf", "fthf1", "eBD eJ eK gr' px py"),
        ("kf", "fullfo", "eB eK eH kr' xb yb"),
        ("c1x", "cofu1", "eB f' g2' xb"),
        ("c1y", "cofu1", "eB f' g2' yb"),
        ("cu", "oveq12d", "c1x c1y",
         f"|- ( {CTX} -> ( ( ( 1st ` {K} ) ` x ) {HE} "
         f"( ( 1st ` {K} ) ` y ) ) = {U} )"),
        ("c2", "cofu2nd", "eB f' g2' xb yb"),
        ("se", "eqidd", "", f"|- ( {CTX} -> {S} = {S} )"),
        ("e1", "foeq123d", "c2 se cu"),
        ("lm", "mpbid", "kf e1"),
        ("rn1a", "forn", "",
         f"|- ( {LM} : {S} -onto-> {U} -> ran {LM} = {U} )"),
        ("rn1", "syl", "lm rn1a"),
        ("rn2", "rncoss", "", f"|- ran {LM} C_ ran {L}"),
        ("rn2'", "a1i", "rn2", f"|- ( {CTX} -> ran {LM} C_ ran {L} )"),
        ("rn3", "eqsstrrd", "rn1 rn2'"),
        ("lfa", "f1f", "", f"|- ( {L} : {T} -1-1-> {U} -> {L} : {T} --> {U} )"),
        ("lff", "syl", "lf lfa"),
        ("rn4a", "frn", "", f"|- ( {L} : {T} --> {U} -> ran {L} C_ {U} )"),
        ("rn4", "syl", "lff rn4a"),
        ("rn", "eqssd", "rn4 rn3"),
        ("dfo", "dff1o5", "",
         f"|- ( {L} : {T} -1-1-onto-> {U} <-> "
         f"( {L} : {T} -1-1-> {U} /\\ ran {L} = {U} ) )"),
        ("lo", "sylanbrc", "lf rn dfo"),
        ("lca", "f1ocnv", "",
         f"|- ( {L} : {T} -1-1-onto-> {U} -> `' {L} : {U} -1-1-onto-> {T} )"),
        ("lc", "syl", "lo lca"),
        ("lcoa", "f1ofo", "",
         f"|- ( `' {L} : {U} -1-1-onto-> {T} -> `' {L} : {U} -onto-> {T} )"),
        ("lco", "syl", "lc lcoa"),
        ("fca", "foco", "",
         f"|- ( ( `' {L} : {U} -onto-> {T} /\\ {LM} : {S} -onto-> {U} ) -> "
         f"( `' {L} o. {LM} ) : {S} -onto-> {T} )"),
        ("fc", "syl2anc", "lco lm fca"),
        ("e3a", "coass", "",
         f"|- ( ( `' {L} o. {L} ) o. {M} ) = ( `' {L} o. {LM} )"),
        ("e4a", "f1cocnv1", "",
         f"|- ( {L} : {T} -1-1-> {U} -> ( `' {L} o. {L} ) = ( _I |` {T} ) )"),
        ("e4", "syl", "lf e4a"),
        ("e5", "coeq1d", "e4",
         f"|- ( {CTX} -> ( ( `' {L} o. {L} ) o. {M} ) = "
         f"( ( _I |` {T} ) o. {M} ) )"),
        ("e6a", "fcoi2", "",
         f"|- ( {M} : {S} --> {T} -> ( ( _I |` {T} ) o. {M} ) = {M} )"),
        ("e6", "syl", "mf e6a"),
        ("e7", "eqtrd", "e5 e6"),
        ("e8", "eqtr3id", "e3a e7"),
        ("e9a", "foeq1", "",
         f"|- ( ( `' {L} o. {LM} ) = {M} -> "
         f"( ( `' {L} o. {LM} ) : {S} -onto-> {T} <-> "
         f"{M} : {S} -onto-> {T} ) )"),
        ("e9", "syl", "e8 e9a"),
        ("onto", "mpbid", "fc e9"),
        ("all", "ralrimivva", "onto"),
    ] + finish("( C Full D )", "all", "isfull2", f"{M} : {S} -onto-> {T}",
                 "eB eJ eH"),
)

XGY = "( X G Y )"
FXY = "( ( F ` X ) J ( F ` Y ) )"
ffthcnvfv = dict(
    label="ffthcnvfv", lean="CategoryTheory.Functor.preimage__map", module=FF,
    text="The preimage under a fully faithful functor of the image of a "
    "morphism is the morphism itself.  Compare ~ ffthf1o .",
    hyps=[HB, HH, HJ, HFF, HX, HY, ("r", "|- ( ph -> R e. ( X H Y ) )")],
    concl=f"|- ( ph -> ( `' {XGY} ` ( {XGY} ` R ) ) = R )",
    steps=[
        ("fo", "ffthf1o", "b h j f x y"),
        ("a", "f1ocnvfv1", "",
         f"|- ( ( {XGY} : ( X H Y ) -1-1-onto-> {FXY} /\\ R e. ( X H Y ) ) "
         f"-> ( `' {XGY} ` ( {XGY} ` R ) ) = R )"),
        ("qed", "syl2anc", "fo r a"),
    ],
)


def functor():
    """Returns steps for ` F ( C Func D ) G ` and ` C e. Cat ` ."""
    return [
        ("br", "brin", "",
         "|- ( F ( ( C Full D ) i^i ( C Faith D ) ) G <-> "
         "( F ( C Full D ) G /\\ F ( C Faith D ) G ) )"),
        ("br1", "sylib", "f br"),
        ("fl", "simpld", "br1"),
        ("ss", "fullfunc", "", "|- ( C Full D ) C_ ( C Func D )"),
        ("ss1", "ssbri", "ss",
         "|- ( F ( C Full D ) G -> F ( C Func D ) G )"),
        ("fu", "syl", "fl ss1"),
        ("p", "df-br", "",
         "|- ( F ( C Func D ) G <-> <. F , G >. e. ( C Func D ) )"),
        ("p1", "sylib", "fu p"),
        ("rc", "funcrcl", "",
         "|- ( <. F , G >. e. ( C Func D ) -> ( C e. Cat /\\ D e. Cat ) )"),
        ("cc", "syl", "p1 rc"),
        ("cat", "simpld", "cc"),
    ]


XGX = "( X G X )"
FXX = "( ( F ` X ) J ( F ` X ) )"
ffthcnvid = dict(
    label="ffthcnvid", lean="CategoryTheory.Functor.preimage__id", module=FF,
    text="The preimage under a fully faithful functor of an identity "
    "morphism is an identity morphism.  Compare ~ funcid .",
    hyps=[HB, HH, HJ, ("1", "|- .1. = ( Id ` C )"),
          ("i", "|- I = ( Id ` D )"), HFF, HX],
    concl=f"|- ( ph -> ( `' {XGX} ` ( I ` ( F ` X ) ) ) = ( .1. ` X ) )",
    steps=functor() + [
        ("fo", "ffthf1o", "b h j f x x"),
        ("idc", "catidcl", "b h 1 cat x"),
        ("fid", "funcid", "b 1 i fu x"),
        ("a", "f1ocnvfv", "",
         f"|- ( ( {XGX} : ( X H X ) -1-1-onto-> {FXX} /\\ "
         "( .1. ` X ) e. ( X H X ) ) -> "
         f"( ( {XGX} ` ( .1. ` X ) ) = ( I ` ( F ` X ) ) -> "
         f"( `' {XGX} ` ( I ` ( F ` X ) ) ) = ( .1. ` X ) ) )"),
        ("b", "syl2anc", "fo idc a"),
        ("qed", "mpd", "fid b"),
    ],
)

RI = "( `' ( X G Y ) ` R )"
SI = "( `' ( Y G Z ) ` S )"
SR = "( S ( <. ( F ` X ) , ( F ` Y ) >. O ( F ` Z ) ) R )"
SRI = f"( {SI} ( <. X , Y >. .x. Z ) {RI} )"
FYZ = "( ( F ` Y ) J ( F ` Z ) )"
FXZ = "( ( F ` X ) J ( F ` Z ) )"


def preimage(n, a, b, fab, r):
    """Returns steps that the preimage of ` r ` is a morphism."""
    g = f"( {a} G {b} )"
    return [
        (f"{n}o", "ffthf1o", f"b h j f {a.lower()} {b.lower()}"),
        (f"{n}ca", "f1ocnv", "",
         f"|- ( {g} : ( {a} H {b} ) -1-1-onto-> {fab} -> "
         f"`' {g} : {fab} -1-1-onto-> ( {a} H {b} ) )"),
        (f"{n}c", "syl", f"{n}o {n}ca"),
        (f"{n}fa", "f1of", "",
         f"|- ( `' {g} : {fab} -1-1-onto-> ( {a} H {b} ) -> "
         f"`' {g} : {fab} --> ( {a} H {b} ) )"),
        (f"{n}f", "syl", f"{n}c {n}fa"),
        (f"{n}m", "ffvelcdmd", f"{n}f {r}"),
        (f"{n}va", "f1ocnvfv2", "",
         f"|- ( ( {g} : ( {a} H {b} ) -1-1-onto-> {fab} /\\ "
         f"{r.upper()} e. {fab} ) -> "
         f"( {g} ` ( `' {g} ` {r.upper()} ) ) = {r.upper()} )"),
        (f"{n}v", "syl2anc", f"{n}o {r} {n}va"),
    ]


ffthcnvco = dict(
    label="ffthcnvco", lean="CategoryTheory.Functor.preimage__comp",
    module=FF,
    text="The preimage under a fully faithful functor of a composite is "
    "the composite of the preimages.  Compare ~ funcco .",
    hyps=[HB, HH, HJ, ("o", "|- .x. = ( comp ` C )"),
          ("O", "|- O = ( comp ` D )"), HFF, HX, HY, HZ,
          ("r", f"|- ( ph -> R e. {FXY} )"),
          ("s", f"|- ( ph -> S e. {FYZ} )")],
    concl=f"|- ( ph -> ( `' ( X G Z ) ` {SR} ) = {SRI} )",
    steps=functor() + preimage("u", "X", "Y", FXY, "r")
    + preimage("w", "Y", "Z", FYZ, "s") + [
        ("fc", "funcco", "b h o O fu x y z um wm"),
        ("v", "oveq12d", "wv uv",
         f"|- ( ph -> ( ( ( Y G Z ) ` {SI} ) "
         f"( <. ( F ` X ) , ( F ` Y ) >. O ( F ` Z ) ) "
         f"( ( X G Y ) ` {RI} ) ) = {SR} )"),
        ("e", "eqtrd", "fc v"),
        ("xz", "ffthf1o", "b h j f x z"),
        ("cl", "catcocl", "b h o cat x y z um wm"),
        ("a", "f1ocnvfv", "",
         f"|- ( ( ( X G Z ) : ( X H Z ) -1-1-onto-> {FXZ} /\\ "
         f"{SRI} e. ( X H Z ) ) -> "
         f"( ( ( X G Z ) ` {SRI} ) = {SR} -> "
         f"( `' ( X G Z ) ` {SR} ) = {SRI} ) )"),
        ("a1", "syl2anc", "xz cl a"),
        ("qed", "mpd", "e a1"),
    ],
)

ALL = [fthcofth, fullcofull, ffthcnvfv, ffthcnvid, ffthcnvco]
