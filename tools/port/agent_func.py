"""Functors and isomorphisms, from Mathlib."""
AUTHOR = "opus"
ISO = "Mathlib.CategoryTheory.Iso"

HB = ("b", "|- B = ( Base ` D )")
HI = ("i", "|- I = ( Iso ` D )")
HN = ("n", "|- N = ( Inv ` D )")
HJ = ("j", "|- J = ( Inv ` E )")
HO = ("o", "|- O = ( comp ` E )")
H1 = ("1", "|- .1. = ( Id ` E )")
HF = ("fu", "|- ( ph -> F ( D Func E ) G )")
HX = ("x", "|- ( ph -> X e. B )")
HY = ("y", "|- ( ph -> Y e. B )")
HM = ("m", "|- ( ph -> M e. ( X I Y ) )")

MI = "( ( X N Y ) ` M )"
GM = "( ( X G Y ) ` M )"
GMI = f"( ( Y G X ) ` {MI} )"
FX = "( F ` X )"
FY = "( F ` Y )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


CATS = [
    ("p", "df-br", "",
     "|- ( F ( D Func E ) G <-> <. F , G >. e. ( D Func E ) )"),
    ("p1", "sylib", "fu p"),
    ("rc", "funcrcl", "",
     "|- ( <. F , G >. e. ( D Func E ) -> ( D e. Cat /\\ E e. Cat ) )"),
    ("cc", "syl", "p1 rc"),
    ("dc", "simpld", "cc"),
    ("ec", "simprd", "cc"),
]

funcinvfv = dict(
    label="funcinvfv", lean="CategoryTheory.Functor.map__inv", module=ISO,
    text="A functor maps the inverse of an isomorphism to the inverse of the "
    "image.  Function value form of ~ funcinv .",
    hyps=[HB, HI, HN, HJ, HF, HX, HY, HM],
    concl=f"|- ( ph -> {GMI} = ( ( {FX} J {FY} ) ` {GM} ) )",
    steps=CATS + [
        ("r", "invisoinvr", "b i n dc x y m"),
        ("fi", "funcinv", "b n j fu x y r"),
        eqid("be", "( Base ` E )"),
        ("f1", "funcf1", "b be fu"),
        ("fx", "ffvelcdmd", "f1 x"),
        ("fy", "ffvelcdmd", "f1 y"),
        ("fun", "invfun", "be j ec fx fy"),
        ("fv", "funbrfv", "",
         f"|- ( Fun ( {FX} J {FY} ) -> ( {GM} ( {FX} J {FY} ) {GMI} -> "
         f"( ( {FX} J {FY} ) ` {GM} ) = {GMI} ) )"),
        ("v", "sylc", "fun fi fv"),
        ("qed", "eqcomd", "v"),
    ],
)

MORPHS = [
    eqid("h", "( Hom ` D )"),
    eqid("co", "( comp ` D )"),
    eqid("id", "( Id ` D )"),
    ("mi", "invf", "b n dc x y i"),
    ("miv", "ffvelcdmd", "mi m"),
    ("ihxy", "isohom", "b h i dc x y"),
    ("mh", "sseldd", "ihxy m"),
    ("ihyx", "isohom", "b h i dc y x"),
    ("mivh", "sseldd", "ihyx miv"),
]

funchominv = dict(
    label="funchominv", lean="CategoryTheory.Functor.map__hom__inv",
    module=ISO,
    text="A functor maps an isomorphism followed by its inverse to an "
    "identity.  Compare ~ invcoisoid .",
    hyps=[HB, HI, HN, HO, H1, HF, HX, HY, HM],
    concl=f"|- ( ph -> ( {GMI} ( <. {FX} , {FY} >. O {FX} ) {GM} ) = "
    f"( .1. ` {FX} ) )",
    steps=CATS + MORPHS + [
        eqid("oo", "( <. X , Y >. ( comp ` D ) X )"),
        ("l", "invcoisoid", "b i n dc x y m id oo"),
        ("l1", "fveq2d", "l",
         f"|- ( ph -> ( ( X G X ) ` ( {MI} ( <. X , Y >. ( comp ` D ) X ) "
         "M ) ) = ( ( X G X ) ` ( ( Id ` D ) ` X ) ) )"),
        ("l2", "funcid", "b id 1 fu x"),
        ("l3", "eqtrd", "l1 l2"),
        ("c", "funcco", "b h co o fu x y x mh mivh"),
        ("qed", "eqtr3d", "c l3"),
    ],
)

funcinvhom = dict(
    label="funcinvhom", lean="CategoryTheory.Functor.map__inv__hom",
    module=ISO,
    text="A functor maps the inverse of an isomorphism followed by the "
    "isomorphism to an identity.  Compare ~ isocoinvid .",
    hyps=[HB, HI, HN, HO, H1, HF, HX, HY, HM],
    concl=f"|- ( ph -> ( {GM} ( <. {FY} , {FX} >. O {FY} ) {GMI} ) = "
    f"( .1. ` {FY} ) )",
    steps=CATS + MORPHS + [
        eqid("oo", "( <. Y , X >. ( comp ` D ) Y )"),
        ("l", "isocoinvid", "b i n dc x y m id oo"),
        ("l1", "fveq2d", "l",
         f"|- ( ph -> ( ( Y G Y ) ` ( M ( <. Y , X >. ( comp ` D ) Y ) "
         f"{MI} ) ) = ( ( Y G Y ) ` ( ( Id ` D ) ` Y ) ) )"),
        ("l2", "funcid", "b id 1 fu y"),
        ("l3", "eqtrd", "l1 l2"),
        ("c", "funcco", "b h co o fu y x y mivh mh"),
        ("qed", "eqtr3d", "c l3"),
    ],
)

ALL = [funcinvfv, funchominv, funcinvhom]
