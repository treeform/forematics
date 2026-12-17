"""Zero objects, isomorphic objects and fully faithful functors, from
Mathlib."""
AUTHOR = "opus"
ZO = "Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects"
IT = "Mathlib.CategoryTheory.Limits.Shapes.IsTerminal"
ISO = "Mathlib.CategoryTheory.Iso"
FF = "Mathlib.CategoryTheory.Functor.FullyFaithful"

HB = ("b", "|- B = ( Base ` C )")
HH = ("h", "|- H = ( Hom ` C )")
HC = ("c", "|- ( ph -> C e. Cat )")
HX = ("x", "|- ( ph -> X e. B )")
FF2 = "( ( C Full D ) i^i ( C Faith D ) )"
FX = "( F ` X )"
BD = "( Base ` D )"
JD = "( Hom ` D )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def lift(ctx, pairs):
    """Returns adantr steps that move hypotheses into a context."""
    return [
        (f"{n}'", "adantr", n, f"|- ( {ctx} -> {body} )")
        for n, body in pairs
    ]


def zfacts(o="O", ohyp="o", p=""):
    """Returns steps showing that a zero object is initial and terminal."""
    return [
        (p + "z0", "iszeroi", "",
         f"|- ( ( C e. Cat /\\ {o} e. ( ZeroO ` C ) ) -> "
         f"( {o} e. ( Base ` C ) /\\ ( {o} e. ( InitO ` C ) /\\ "
         f"{o} e. ( TermO ` C ) ) ) )"),
        (p + "z1", "syl2anc", f"c {ohyp} {p}z0"),
        (p + "z2", "simprd", p + "z1"),
        (p + "zi", "simpld", p + "z2"),
        (p + "zt", "simprd", p + "z2"),
    ]


OZ = ("o", "|- ( ph -> O e. ( ZeroO ` C ) )")


def homeq(src):
    """Returns the theorem that two morphisms out of (or into) a zero object
    agree."""
    hs = "( O H X )" if src else "( X H O )"
    return dict(
        label="zeroohomeq1" if src else "zeroohomeq2",
        lean="CategoryTheory.Limits.IsZero.eq__of__src" if src
        else "CategoryTheory.Limits.IsZero.eq__of__tgt",
        module=ZO,
        text="Any two morphisms " + ("out of" if src else "into")
        + " a zero object are equal.  Compare ~ "
        + ("initohomeq ." if src else "termohomeq ."),
        hyps=[HB, HH, HC, OZ, HX,
              ("f", f"|- ( ph -> F e. {hs} )"),
              ("g", f"|- ( ph -> G e. {hs} )")],
        concl="|- ( ph -> F = G )",
        steps=zfacts() + [
            ("qed", "initohomeq" if src else "termohomeq",
             "b h c " + ("zi" if src else "zt") + " x f g"),
        ],
    )


zeroohomeq1 = homeq(True)
zeroohomeq2 = homeq(False)

zerooepi = dict(
    label="zerooepi", lean="CategoryTheory.Limits.IsZero.epi", module=ZO,
    text="Any morphism into a zero object is an epimorphism.  Compare "
    "~ initoepi .",
    hyps=[HB, HH, ("e", "|- E = ( Epi ` C )"), HC, OZ, HX,
          ("f", "|- ( ph -> F e. ( X H O ) )")],
    concl="|- ( ph -> F e. ( X E O ) )",
    steps=zfacts() + [("qed", "initoepi", "b h e c zi x f")],
)

zeroomon = dict(
    label="zeroomon", lean=None, module=ZO,
    text="Any morphism out of a zero object is a monomorphism.  This is the "
    "dual of ~ zerooepi .  Compare ~ termomon .",
    hyps=[HB, HH, ("m", "|- M = ( Mono ` C )"), HC, OZ, HX,
          ("f", "|- ( ph -> F e. ( O H X ) )")],
    concl="|- ( ph -> F e. ( O M X ) )",
    steps=zfacts() + [("qed", "termomon", "b h m c zt x f")],
)

ZAB = [HC, ("a", "|- ( ph -> A e. ( ZeroO ` C ) )"),
       ("bz", "|- ( ph -> B e. ( ZeroO ` C ) )")]

zerooiso = dict(
    label="zerooiso", lean="CategoryTheory.Limits.IsZero.isIso", module=ZO,
    text="Any morphism between zero objects is an isomorphism.  Compare "
    "~ initoiso .",
    hyps=ZAB + [("f", "|- ( ph -> F e. ( A ( Hom ` C ) B ) )")],
    concl="|- ( ph -> F e. ( A ( Iso ` C ) B ) )",
    steps=zfacts("A", "a", "a") + zfacts("B", "bz", "b") + [
        ("qed", "initoiso", "c azi bzi f"),
    ],
)

zeroocic = dict(
    label="zeroocic", lean=None, module=ZO,
    text="Any two zero objects are isomorphic.  This is the statement "
    "behind the construction IsZero.iso in Mathlib.  Compare ~ initoeu1w .",
    hyps=ZAB,
    concl="|- ( ph -> A ( ~=c ` C ) B )",
    steps=zfacts("A", "a", "a") + zfacts("B", "bz", "b") + [
        ("qed", "initoeu1w", "c azi bzi"),
    ],
)

# Isomorphic objects and functors.
FXY = "( F ` X ) ( ~=c ` E ) ( F ` Y )"
IDS = "( X ( Iso ` D ) Y )"
CF = f"( ph /\\ m e. {IDS} )"

funccic = dict(
    label="funccic", lean=None, module=ISO,
    text="A functor maps isomorphic objects to isomorphic objects.  This is "
    "the statement behind the construction Functor.mapIso in Mathlib.  "
    "Compare ~ funciso .",
    hyps=[("b", "|- B = ( Base ` D )"),
          ("f", "|- ( ph -> F ( D Func E ) G )"),
          ("x", "|- ( ph -> X e. B )"),
          ("y", "|- ( ph -> Y e. B )"),
          ("i", "|- ( ph -> X ( ~=c ` D ) Y )")],
    concl=f"|- ( ph -> {FXY} )",
    dvlines=["$d m B $.  $d m D $.  $d m E $.  $d m F $.  $d m G $.",
             "$d m X $.  $d m Y $.  $d m ph $."],
    steps=[
        ("p", "df-br", "",
         "|- ( F ( D Func E ) G <-> <. F , G >. e. ( D Func E ) )"),
        ("p1", "sylib", "f p"),
        ("rc", "funcrcl", "",
         "|- ( <. F , G >. e. ( D Func E ) -> ( D e. Cat /\\ E e. Cat ) )"),
        ("cc", "syl", "p1 rc"),
        ("dc", "simpld", "cc"),
        ("ec", "simprd", "cc"),
        eqid("eI", "( Iso ` D )"), eqid("eJ", "( Iso ` E )"),
        eqid("eB", "( Base ` E )"),
        ("c1", "cic", "eI b dc x y",
         f"|- ( ph -> ( X ( ~=c ` D ) Y <-> E. m m e. {IDS} ) )"),
        ("ex", "mpbid", "i c1"),
        ("fb", "funcf1", "b eB f"),
        ("fx", "ffvelcdmd", "fb x"),
        ("fy", "ffvelcdmd", "fb y"),
        ("mi", "simpr", "", f"|- ( {CF} -> m e. {IDS} )"),
    ] + lift(CF, [("f", "F ( D Func E ) G"), ("x", "X e. B"),
                  ("y", "Y e. B"), ("ec", "E e. Cat"),
                  ("fx", "( F ` X ) e. ( Base ` E )"),
                  ("fy", "( F ` Y ) e. ( Base ` E )")]) + [
        ("gi", "funciso", "b eI eJ f' x' y' mi"),
        ("cc1", "brcici", "eJ eB ec' fx' fy' gi"),
        ("cc2", "ex", "cc1"),
        ("cc3", "exlimdv", "cc2",
         f"|- ( ph -> ( E. m m e. {IDS} -> {FXY} ) )"),
        ("qed", "mpd", "ex cc3"),
    ],
)


def functor():
    """Returns steps for ` F ( C Func D ) G ` , ` C e. Cat ` and
    ` D e. Cat ` ."""
    return [
        ("br", "brin", "",
         f"|- ( F {FF2} G <-> ( F ( C Full D ) G /\\ F ( C Faith D ) G ) )"),
        ("br1", "sylib", "f br"),
        ("fl", "simpld", "br1"),
        ("ft", "simprd", "br1"),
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
        ("c", "simpld", "cc"),
        ("dc", "simprd", "cc"),
    ]


IC = "( X ( Iso ` C ) Y )"
FY = "( F ` Y )"
ID = f"( {FX} ( Iso ` D ) {FY} )"
HXY = "( X H Y )"
JXY = f"( {FX} ( Hom ` D ) {FY} )"
GM = "( ( X G Y ) ` m )"
CA = f"( ph /\\ n e. {ID} )"
CB = f"( {CA} /\\ m e. {HXY} )"
CD = f"( ph /\\ X ( ~=c ` C ) Y )"
ICX = f"{IC} =/= (/)"
IDX = f"E. n n e. {ID}"

ffthcic = dict(
    label="ffthcic", lean=None, module=FF,
    text="A fully faithful functor preserves and reflects isomorphic "
    "objects.  This is the statement behind the construction "
    "Functor.FullyFaithful.preimageIso in Mathlib.  Compare ~ ffthiso and "
    "~ funccic .",
    hyps=[HB, HH, ("f", f"|- ( ph -> F {FF2} G )"), HX,
          ("y", "|- ( ph -> Y e. B )")],
    concl=f"|- ( ph -> ( X ( ~=c ` C ) Y <-> "
    f"{FX} ( ~=c ` D ) {FY} ) )",
    dvlines=["$d m n B $.  $d m n C $.  $d m n D $.  $d m n F $.",
             "$d m n G $.  $d m n H $.  $d m n X $.  $d m n Y $.",
             "$d m n ph $."],
    steps=functor() + [
        eqid("eI", "( Iso ` C )"), eqid("eK", "( Iso ` D )"),
        eqid("eB", BD), eqid("eJ", JD),
        ("fb", "funcf1", "b eB fu"),
        ("fx", "ffvelcdmd", "fb x"),
        ("fy", "ffvelcdmd", "fb y"),
        # Forward direction.
        ("di", "simpr", "", f"|- ( {CD} -> X ( ~=c ` C ) Y )"),
    ] + lift(CD, [("fu", "F ( C Func D ) G"), ("x", "X e. B"),
                  ("y", "Y e. B")]) + [
        ("fw1", "funccic", "b fu' x' y' di"),
        ("fw", "ex", "fw1"),
        # Backward direction.
        ("c1", "brcic", "eI b c x y",
         f"|- ( ph -> ( X ( ~=c ` C ) Y <-> {ICX} ) )"),
        ("c2", "cic", "eK eB dc fx fy",
         f"|- ( ph -> ( {FX} ( ~=c ` D ) {FY} <-> {IDX} ) )"),
        ("sub", "isohom", "eB eJ eK dc fx fy"),
        ("ni", "simpr", "", f"|- ( {CA} -> n e. {ID} )"),
    ] + lift(CA, [("sub", f"{ID} C_ {JXY}"), ("fl", "F ( C Full D ) G"),
                  ("ft", "F ( C Faith D ) G"), ("x", "X e. B"),
                  ("y", "Y e. B")]) + [
        ("nj", "sseldd", "sub' ni"),
        ("pre", "fulli", "b eJ h fl' x' y' nj",
         f"|- ( {CA} -> E. m e. {HXY} n = {GM} )"),
        ("mh", "simpr", "", f"|- ( {CB} -> m e. {HXY} )"),
        ("ni2", "simplr", "", f"|- ( {CB} -> n e. {ID} )"),
    ] + lift(CB, [("fl'", "F ( C Full D ) G"),
                  ("ft'", "F ( C Faith D ) G"), ("x'", "X e. B"),
                  ("y'", "Y e. B")]) + [
        ("iso", "ffthiso", "b h ft'' x'' y'' mh fl'' eI eK",
         f"|- ( {CB} -> ( m e. {IC} <-> {GM} e. {ID} ) )"),
        ("e1", "eleq1", "",
         f"|- ( n = {GM} -> ( n e. {ID} <-> {GM} e. {ID} ) )"),
        ("e2", "biimpcd", "e1",
         f"|- ( n e. {ID} -> ( n = {GM} -> {GM} e. {ID} ) )"),
        ("e3", "syl", "ni2 e2"),
        ("e4", "sylibrd", "e3 iso"),
        ("e5", "ne0i", "", f"|- ( m e. {IC} -> {ICX} )"),
        ("e6", "syl6", "e4 e5"),
        ("e7", "rexlimdva", "e6",
         f"|- ( {CA} -> ( E. m e. {HXY} n = {GM} -> {ICX} ) )"),
        ("e8", "mpd", "pre e7"),
        ("e9", "ex", "e8"),
        ("e10", "exlimdv", "e9", f"|- ( ph -> ( {IDX} -> {ICX} ) )"),
        ("bw", "3imtr4d", "e10 c2 c1"),
        ("qed", "impbid", "fw bw"),
    ],
)


def ffthobj(term):
    """Returns the theorem that a fully faithful functor reflects initial
    (or terminal) objects."""
    kind = "TermO" if term else "InitO"
    pre = "termo" if term else "inito"
    fb = "( F ` b )"
    if term:
        hcb, hdb, hdd = "( b H X )", f"( {fb} {JD} {FX} )", f"( d {JD} {FX} )"
        thm = "istermoi"
    else:
        hcb, hdb, hdd = "( X H b )", f"( {FX} {JD} {fb} )", f"( {FX} {JD} d )"
        thm = "isinitoi"
    ct = "( ph /\\ b e. B )"
    gb = "( b G X )" if term else "( X G b )"
    f1o = f"{gb} : {hcb} -1-1-onto-> {hdb}"
    word = "terminal" if term else "initial"
    return dict(
        label=f"ffth{pre}", lean=None, module=FF,
        text=f"A fully faithful functor reflects {word} objects: if the "
        f"image of ` X ` is {word}, so is ` X ` .  Compare ~ ffthf1o .",
        hyps=[HB, HH, ("f", f"|- ( ph -> F {FF2} G )"), HX,
              ("o", f"|- ( ph -> {FX} e. ( {kind} ` D ) )")],
        concl=f"|- ( ph -> X e. ( {kind} ` C ) )",
        dvlines=["$d b d h k B $.", "$d b d h k C $.", "$d b d h k D $.",
                 "$d b d h k F $.", "$d b d h k G $.", "$d b d h k H $.",
                 "$d b d h k X $.", "$d b d h k ph $."],
        steps=functor() + [
            eqid("eB", BD), eqid("eJ", JD),
            ("a", thm, "eB eJ dc",
             f"|- ( ( ph /\\ {FX} e. ( {kind} ` D ) ) -> ( {FX} e. {BD} "
             f"/\\ A. d e. {BD} E! k k e. {hdd} ) )"),
            ("a1", "mpdan", "o a"),
            ("all", "simprd", "a1"),
            ("fm", "funcf1", "b eB fu"),
            ("bb", "simpr", "", f"|- ( {ct} -> b e. B )"),
        ] + lift(ct, [("all", f"A. d e. {BD} E! k k e. {hdd}"),
                      ("fm", f"F : B --> {BD}"), ("f", f"F {FF2} G"),
                      ("x", "X e. B")]) + [
            ("fbb", "ffvelcdmd", "fm' bb"),
            ("s1", "oveq1" if term else "oveq2", "",
             f"|- ( d = {fb} -> {hdd} = {hdb} )"),
            ("s2", "eleq2d", "s1",
             f"|- ( d = {fb} -> ( k e. {hdd} <-> k e. {hdb} ) )"),
            ("s3", "eubidv", "s2",
             f"|- ( d = {fb} -> ( E! k k e. {hdd} <-> E! k k e. {hdb} ) )"),
            ("eu1", "rspcdva", "s3 all' fbb"),
            ("f1", "ffthf1o", "b h eJ f' bb x'" if term
             else "b h eJ f' x' bb"),
            ("en0", "f1oeng", "",
             f"|- ( ( {hcb} e. _V /\\ {f1o} ) -> {hcb} ~~ {hdb} )"),
            ("ov", "ovex", "", f"|- {hcb} e. _V"),
            ("en1", "mpan", "ov en0"),
            ("en", "syl", "f1 en1"),
            ("e2", "enen1", "",
             f"|- ( {hcb} ~~ {hdb} -> ( {hcb} ~~ 1o <-> {hdb} ~~ 1o ) )"),
            ("e3", "syl", "en e2"),
            ("u1", "euen1b", "", f"|- ( {hcb} ~~ 1o <-> E! h h e. {hcb} )"),
            ("u2", "euen1b", "", f"|- ( {hdb} ~~ 1o <-> E! k k e. {hdb} )"),
            ("e4", "3bitr3g", "e3 u1 u2"),
            ("e5", "mpbird", "eu1 e4"),
            ("ra", "ralrimiva", "e5"),
            ("isi", "istermo" if term else "isinito", "b h c x",
             f"|- ( ph -> ( X e. ( {kind} ` C ) <-> "
             f"A. b e. B E! h h e. {hcb} ) )"),
            ("qed", "mpbird", "ra isi"),
        ],
    )


ffthinito = ffthobj(False)
ffthtermo = ffthobj(True)

ffthzeroo = dict(
    label="ffthzeroo",
    lean="CategoryTheory.Limits.IsZero.of__full__of__faithful__of__isZero",
    module=ZO,
    text="A fully faithful functor reflects zero objects.  Compare "
    "~ ffthinito and ~ ffthtermo .",
    hyps=[HB, HH, ("f", f"|- ( ph -> F {FF2} G )"), HX,
          ("o", f"|- ( ph -> {FX} e. ( ZeroO ` D ) )")],
    concl="|- ( ph -> X e. ( ZeroO ` C ) )",
    steps=functor() + [
        eqid("eB", BD), eqid("eJ", JD),
        ("fm", "funcf1", "b eB fu"),
        ("fx", "ffvelcdmd", "fm x"),
        ("zd", "iszeroo", "eB eJ dc fx"),
        ("z1", "mpbid", "o zd"),
        ("zi", "simpld", "z1"),
        ("zt", "simprd", "z1"),
        ("i", "ffthinito", "b h f x zi"),
        ("t", "ffthtermo", "b h f x zt"),
        ("it", "jca", "i t"),
        ("zc", "iszeroo", "b h c x"),
        ("qed", "mpbird", "it zc"),
    ],
)

ALL = [
    zeroohomeq1, zeroohomeq2, zerooepi, zeroomon, zerooiso, zeroocic,
    funccic, ffthcic, ffthinito, ffthtermo, ffthzeroo,
]
