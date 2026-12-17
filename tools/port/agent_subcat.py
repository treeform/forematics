"""Isomorphisms, monos and epis in subcategories, from Mathlib."""
AUTHOR = "opus"
FS = "Mathlib.CategoryTheory.ObjectProperty.FullSubcategory"
EM = "Mathlib.CategoryTheory.Functor.EpiMono"

INC = "( idFunc ` D )"
F1, F2 = f"( 1st ` {INC} )", f"( 2nd ` {INC} )"
F1X, F1Y = f"( {F1} ` X )", f"( {F1} ` Y )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def g(x, y, m):
    """Returns the image of ` m ` under the inclusion functor."""
    return f"( ( {x} {F2} {y} ) ` {m} )"


def brfunc(kind, rel, src):
    """Returns steps for ` ( 1st ` I ) ( D kind C ) ( 2nd ` I ) ` ."""
    return [
        (kind + "r0", rel, "", f"|- Rel ( D {kind} C )"),
        (kind + "r1", "1st2ndbr", "",
         f"|- ( ( Rel ( D {kind} C ) /\\ {INC} e. ( D {kind} C ) ) -> "
         f"{F1} ( D {kind} C ) {F2} )"),
        (kind, "sylancr", f"{kind}r0 {src} {kind}r1"),
    ]


# Full subcategories ( C |`s S ).
HD = ("d", "|- D = ( C |`s S )")
HB = ("b", "|- B = ( Base ` D )")
HC = ("c", "|- ( ph -> C e. Cat )")
HS = ("s", "|- ( ph -> S e. V )")
HX = ("x", "|- ( ph -> X e. B )")
HY = ("y", "|- ( ph -> Y e. B )")

FULL = [
    eqid("eI", INC), eqid("eHD", "( Hom ` D )"),
    ("ff0", "ressffth", "d eI",
     f"|- ( ( C e. Cat /\\ S e. V ) -> {INC} e. "
     "( ( D Full C ) i^i ( D Faith C ) ) )"),
    ("ff", "syl2anc", "c s ff0"),
    ("dc0", "resscat", "",
     "|- ( ( C e. Cat /\\ S e. V ) -> ( C |`s S ) e. Cat )"),
    ("dc1", "syl2anc", "c s dc0"),
    ("dc", "eqeltrid", "d dc1"),
    ("fl0", "inss1", "",
     "|- ( ( D Full C ) i^i ( D Faith C ) ) C_ ( D Full C )"),
    ("fl1", "sselid", "fl0 ff"),
] + brfunc("Full", "relfull", "fl1") + [
    ("ft0", "inss2", "",
     "|- ( ( D Full C ) i^i ( D Faith C ) ) C_ ( D Faith C )"),
    ("ft1", "sselid", "ft0 ff"),
] + brfunc("Faith", "relfth", "ft1") + [
    ("fc0", "fthfunc", "", "|- ( D Faith C ) C_ ( D Func C )"),
    ("fc1", "sselid", "fc0 ft1"),
] + brfunc("Func", "relfunc", "fc1") + [
    ("ix", "idfu1", "eI b dc x"),
    ("iy", "idfu1", "eI b dc y"),
]

subcfulliso = dict(
    label="subcfulliso", lean="CategoryTheory.ObjectProperty.isIso__hom__iff",
    module=FS,
    text="A morphism between objects of a full subcategory is an isomorphism "
    "of the category iff it is an isomorphism of the full subcategory.",
    hyps=[HD, HB, ("h", "|- H = ( Hom ` C )"), HC, HS, HX, HY,
          ("f", "|- ( ph -> F e. ( X H Y ) )"),
          ("i", "|- I = ( Iso ` C )"), ("j", "|- J = ( Iso ` D )")],
    concl="|- ( ph -> ( F e. ( X I Y ) <-> F e. ( X J Y ) ) )",
    steps=FULL + [
        ("hh0", "resshom", "d h",
         "|- ( S e. V -> H = ( Hom ` D ) )"),
        ("hh", "syl", "s hh0"),
        ("hh1", "oveqd", "hh",
         "|- ( ph -> ( X H Y ) = ( X ( Hom ` D ) Y ) )"),
        ("fd", "eleqtrd", "f hh1"),
        ("is", "ffthiso", "b eHD Faith x y fd Full j i"),
        ("g1", "idfu2", "eI b dc eHD x y fd"),
        ("o1", "oveq12d", "ix iy",
         f"|- ( ph -> ( {F1X} I {F1Y} ) = ( X I Y ) )"),
        ("e1", "eleq12d", "g1 o1"),
        ("e2", "bitrd", "is e1"),
        ("qed", "bicomd", "e2"),
    ],
)

MI = "( ( X M Y ) ` F )"

subcfullinv = dict(
    label="subcfullinv", lean="CategoryTheory.ObjectProperty.hom__inv",
    module=FS,
    text="The inverse of an isomorphism of a full subcategory is its inverse "
    "in the category.",
    hyps=[HD, HB, HC, HS, HX, HY, ("j", "|- J = ( Iso ` D )"),
          ("m", "|- M = ( Inv ` D )"), ("n", "|- N = ( Inv ` C )"),
          ("f", "|- ( ph -> F e. ( X J Y ) )")],
    concl=f"|- ( ph -> {MI} = ( ( X N Y ) ` F ) )",
    steps=FULL + [
        ("g1", "invisoinvr", "b j m dc x y f"),
        ("g2", "funcinv", "b m n Func x y g1"),
        ("h1", "isohom", "b eHD j dc x y"),
        ("h2", "sseldd", "h1 f"),
        ("h3", "invf", "b m dc x y j"),
        ("h4", "ffvelcdmd", "h3 f"),
        ("h5", "isohom", "b eHD j dc y x"),
        ("h6", "sseldd", "h5 h4"),
        ("k1", "idfu2", "eI b dc eHD x y h2"),
        ("k2", "idfu2", "eI b dc eHD y x h6"),
        ("k3", "oveq12d", "ix iy",
         f"|- ( ph -> ( {F1X} N {F1Y} ) = ( X N Y ) )"),
        ("k4", "breq123d", "k1 k3 k2"),
        ("k5", "mpbid", "g2 k4"),
        eqid("eBC", "( Base ` C )"),
        ("b0", "ressbas", "d eBC",
         "|- ( S e. V -> ( S i^i ( Base ` C ) ) = ( Base ` D ) )"),
        ("b1", "syl", "s b0"),
        ("b2", "eqtr4di", "b1 b",
         "|- ( ph -> ( S i^i ( Base ` C ) ) = B )"),
        ("bx", "eleqtrrd", "x b2"),
        ("bx1", "elin2d", "bx"),
        ("by", "eleqtrrd", "y b2"),
        ("by1", "elin2d", "by"),
        ("fn", "invfun", "eBC n c bx1 by1"),
        ("fv", "funbrfv", "",
         f"|- ( Fun ( X N Y ) -> ( F ( X N Y ) {MI} -> "
         f"( ( X N Y ) ` F ) = {MI} ) )"),
        ("v", "sylc", "fn k5 fv"),
        ("qed", "eqcomd", "v"),
    ],
)

subcfullid = dict(
    label="subcfullid",
    lean="CategoryTheory.ObjectProperty.FullSubcategory.id__hom", module=FS,
    text="The identity morphism of an object of a full subcategory is its "
    "identity morphism in the category.  Compare ~ subcid .",
    hyps=[HD, HB, HC, HS, HX, ("1", "|- .1. = ( Id ` C )")],
    concl="|- ( ph -> ( ( Id ` D ) ` X ) = ( .1. ` X ) )",
    steps=[t for t in FULL if t[0] != "iy"] + [
        eqid("eID", "( Id ` D )"),
        ("i1", "funcid", "b eID 1 Func x"),
        ("i2", "catidcl", "b eHD eID dc x"),
        ("i3", "idfu2", "eI b dc eHD x x i2"),
        ("i4", "fveq2d", "ix",
         f"|- ( ph -> ( .1. ` {F1X} ) = ( .1. ` X ) )"),
        ("i5", "eqtrd", "i1 i4"),
        ("qed", "eqtr3d", "i3 i5"),
    ],
)

# Arbitrary subcategories ( C |`cat J ).
SD = ("d", "|- D = ( C |`cat J )")
SJ = ("j", "|- ( ph -> J e. ( Subcat ` C ) )")
SS = ("s", "|- ( ph -> J Fn ( S X. S ) )")
SX = ("x", "|- ( ph -> X e. S )")
SY = ("y", "|- ( ph -> Y e. S )")

SUB = [
    eqid("eI", INC), eqid("eHD", "( Hom ` D )"), eqid("eBC", "( Base ` C )"),
    eqid("eBD", "( Base ` D )"),
    ("cc0", "subcrcl", "",
     "|- ( J e. ( Subcat ` C ) -> C e. Cat )"),
    ("cc", "syl", "j cc0"),
    ("dc", "subccat", "d j"),
    ("ss", "subcss1", "j s eBC"),
    ("sb", "rescbas", "d eBC cc s ss"),
    ("xb", "eleqtrd", "x sb"),
    ("yb", "eleqtrd", "y sb"),
    ("ft1", "rescfth", "d eI",
     f"|- ( J e. ( Subcat ` C ) -> {INC} e. ( D Faith C ) )"),
    ("ft2", "syl", "j ft1"),
] + brfunc("Faith", "relfth", "ft2") + [
    ("fc0", "fthfunc", "", "|- ( D Faith C ) C_ ( D Func C )"),
    ("fc1", "sselid", "fc0 ft2"),
] + brfunc("Func", "relfunc", "fc1") + [
    ("ix", "idfu1", "eI eBD dc xb"),
    ("iy", "idfu1", "eI eBD dc yb"),
]

subciso = dict(
    label="subciso", lean=None, module=FS,
    text="An isomorphism of a subcategory is an isomorphism of the category. "
    " This is CategoryTheory.Functor.map__isIso applied to the inclusion "
    "functor; see also CategoryTheory.ObjectProperty.isIso__hom__iff for "
    "full subcategories and ~ subcfulliso .",
    hyps=[SD, SJ, SS, SX, SY, ("i", "|- I = ( Iso ` C )"),
          ("k", "|- K = ( Iso ` D )"),
          ("f", "|- ( ph -> F e. ( X K Y ) )")],
    concl="|- ( ph -> F e. ( X I Y ) )",
    steps=SUB + [
        ("m1", "funciso", "eBD k i Func xb yb f"),
        ("h1", "isohom", "eBD eHD k dc xb yb"),
        ("h2", "sseldd", "h1 f"),
        ("g1", "idfu2", "eI eBD dc eHD xb yb h2"),
        ("o1", "oveq12d", "ix iy",
         f"|- ( ph -> ( {F1X} I {F1Y} ) = ( X I Y ) )"),
        ("qed", "3eltr3d", "m1 g1 o1"),
    ],
)


def monoepi(mono):
    """Returns ~ subcmon or ~ subcepi ."""
    kind = "Mono" if mono else "Epi"
    name = "mono" if mono else "epi"
    word = "a monomorphism" if mono else "an epimorphism"
    return dict(
        label="subcmon" if mono else "subcepi", lean=None, module=EM,
        text=f"A morphism of a subcategory which is {word} of the "
        f"category is {word} of the subcategory.  This is "
        f"CategoryTheory.Functor.{name}__of__{name}__map for the inclusion "
        "functor, which is faithful by ~ rescfth .",
        hyps=[SD, SJ, SS, SX, SY,
              ("f", "|- ( ph -> F e. ( X J Y ) )"),
              ("m", f"|- M = ( {kind} ` C )"),
              ("n", f"|- N = ( {kind} ` D )"),
              ("g", "|- ( ph -> F e. ( X M Y ) )")],
        concl="|- ( ph -> F e. ( X N Y ) )",
        steps=SUB + [
            ("hh0", "reschom", "d eBC cc s ss"),
            ("hh1", "oveqd", "hh0",
             "|- ( ph -> ( X J Y ) = ( X ( Hom ` D ) Y ) )"),
            ("fd", "eleqtrd", "f hh1"),
            ("g1", "idfu2", "eI eBD dc eHD xb yb fd"),
            ("o1", "oveq12d", "ix iy",
             f"|- ( ph -> ( {F1X} M {F1Y} ) = ( X M Y ) )"),
            ("e1", "eleq12d", "g1 o1"),
            ("e2", "mpbird", "g e1"),
            ("qed", "fthmon" if mono else "fthepi",
             "eBD eHD Faith xb yb fd n m e2"),
        ],
    )


subcmon = monoepi(True)
subcepi = monoepi(False)

ALL = [subcfulliso, subcfullinv, subcfullid, subciso, subcmon, subcepi]
