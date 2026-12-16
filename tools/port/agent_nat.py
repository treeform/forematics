"""Natural transformations, from Mathlib."""
AUTHOR = "opus"
NT = "Mathlib.CategoryTheory.NatTrans"


def co(g, x, y, z, f):
    """Returns the composite of ` f : x --> y ` and ` g : y --> z ` ."""
    return f"( {g} ( <. {x} , {y} >. .x. {z} ) {f} )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


FX, FY, KX, KY = "( F ` X )", "( F ` Y )", "( K ` X )", "( K ` Y )"
AX, AY = "( A ` X )", "( A ` Y )"
GR, LR = "( ( X G Y ) ` R )", "( ( X L Y ) ` R )"
BD = "( Base ` D )"
LHS = co(co("S", FY, KY, "W", AY), FX, FY, "W", GR)
RHS = co(co("S", KX, KY, "W", LR), FX, KX, "W", AX)
FG = "<. F , G >. ( C Func D )"

natiass = dict(
    label="natiass", lean="CategoryTheory.NatTrans.naturality__assoc",
    module=NT,
    text="Naturality property of a natural transformation, composed with a "
    "further morphism.  Reassociated form of ~ nati .",
    hyps=[("n", "|- N = ( C Nat D )"),
          ("a", "|- ( ph -> A e. ( <. F , G >. N <. K , L >. ) )"),
          ("b", "|- B = ( Base ` C )"),
          ("h", "|- H = ( Hom ` C )"),
          ("j", "|- J = ( Hom ` D )"),
          ("o", "|- .x. = ( comp ` D )"),
          ("x", "|- ( ph -> X e. B )"),
          ("y", "|- ( ph -> Y e. B )"),
          ("r", "|- ( ph -> R e. ( X H Y ) )"),
          ("w", f"|- ( ph -> W e. {BD} )"),
          ("s", f"|- ( ph -> S e. ( {KY} J W ) )")],
    concl=f"|- ( ph -> {LHS} = {RHS} )",
    steps=[
        eqid("eD", BD),
        ("rc", "natrcl", "n",
         "|- ( A e. ( <. F , G >. N <. K , L >. ) -> "
         "( <. F , G >. e. ( C Func D ) /\\ <. K , L >. e. ( C Func D ) ) )"),
        ("rc1", "syl", "a rc"),
        ("fe", "simpld", "rc1"),
        ("ke", "simprd", "rc1"),
        ("fb0", "df-br", "",
         "|- ( F ( C Func D ) G <-> <. F , G >. e. ( C Func D ) )"),
        ("fb", "sylibr", "fe fb0"),
        ("kb0", "df-br", "",
         "|- ( K ( C Func D ) L <-> <. K , L >. e. ( C Func D ) )"),
        ("kb", "sylibr", "ke kb0"),
        ("cc0", "funcrcl", "",
         "|- ( <. F , G >. e. ( C Func D ) -> ( C e. Cat /\\ D e. Cat ) )"),
        ("cc", "syl", "fe cc0"),
        ("dc", "simprd", "cc"),
        ("ff", "funcf1", "b eD fb"),
        ("fx", "ffvelcdmd", "ff x"),
        ("fy", "ffvelcdmd", "ff y"),
        ("kf", "funcf1", "b eD kb"),
        ("kx", "ffvelcdmd", "kf x"),
        ("ky", "ffvelcdmd", "kf y"),
        ("gf", "funcf2", "b h j fb x y"),
        ("gr", "ffvelcdmd", "gf r"),
        ("lf", "funcf2", "b h j kb x y"),
        ("lr", "ffvelcdmd", "lf r"),
        ("ax", "natcl", "n a b j x"),
        ("ay", "natcl", "n a b j y"),
        ("a1", "catass", "eD j o dc fx fy ky gr ay w s"),
        ("a2", "catass", "eD j o dc fx kx ky ax lr w s"),
        ("na", "nati", "n a b h o x y r"),
        ("na1", "oveq2d", "na",
         f"|- ( ph -> ( S ( <. {FX} , {KY} >. .x. W ) "
         f"{co(AY, FX, FY, KY, GR)} ) = "
         f"( S ( <. {FX} , {KY} >. .x. W ) {co(LR, FX, KX, KY, AX)} ) )"),
        ("qed", "3eqtr4d", "na1 a1 a2"),
    ],
)

natidfv = dict(
    label="natidfv", lean="CategoryTheory.NatTrans.id__app'", module=NT,
    text="A component of the identity natural transformation of a functor "
    "is an identity morphism.  Compare ~ fucid .",
    hyps=[("q", "|- Q = ( C FuncCat D )"), ("i", "|- I = ( Id ` Q )"),
          ("1", "|- .1. = ( Id ` D )"), ("b", "|- B = ( Base ` C )"),
          ("f", "|- ( ph -> F e. ( C Func D ) )"),
          ("x", "|- ( ph -> X e. B )")],
    concl="|- ( ph -> ( ( I ` F ) ` X ) = ( .1. ` ( ( 1st ` F ) ` X ) ) )",
    steps=[
        eqid("eD", BD),
        ("fi", "fucid", "q i 1 f"),
        ("e1", "fveq1d", "fi",
         "|- ( ph -> ( ( I ` F ) ` X ) = ( ( .1. o. ( 1st ` F ) ) ` X ) )"),
        ("rf", "relfunc", "", "|- Rel ( C Func D )"),
        ("fr0", "1st2ndbr", "",
         "|- ( ( Rel ( C Func D ) /\\ F e. ( C Func D ) ) -> "
         "( 1st ` F ) ( C Func D ) ( 2nd ` F ) )"),
        ("fr", "sylancr", "rf f fr0"),
        ("ff", "funcf1", "b eD fr"),
        ("e2a", "fvco3", "",
         f"|- ( ( ( 1st ` F ) : B --> {BD} /\\ X e. B ) -> "
         "( ( .1. o. ( 1st ` F ) ) ` X ) = ( .1. ` ( ( 1st ` F ) ` X ) ) )"),
        ("e2", "syl2anc", "ff x e2a"),
        ("qed", "eqtrd", "e1 e2"),
    ],
)

ALL = [natiass, natidfv]
