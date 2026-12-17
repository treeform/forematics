"""The kernel of a ring homomorphism into an integral domain is prime, and
comaximal ideals, from Mathlib's RingTheory.Ideal.Maps and
RingTheory.Ideal.Operations."""
AUTHOR = "opus"
MAPS = "Mathlib.RingTheory.Ideal.Maps"
OPS = "Mathlib.RingTheory.Ideal.Operations"
RH = "F e. ( R RingHom S )"
Q = f"( {RH} /\\ S e. IDomn )"
KER = "( `' F \" { Z } )"
PS = "( PrmIdeal ` S )"
LI = "( LIdeal ` R )"
IJ = "( I .(+) J )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


rhmkerprmidl = dict(
    label="rhmkerprmidl", lean="RingHom.ker__isPrime", module=MAPS,
    text="The kernel of a ring homomorphism into an integral domain is a "
    "prime ideal.  Mathlib only needs a codomain without zero divisors; "
    "here it is commutative because prime ideals are defined ideal-wise.  "
    "Compare ~ rhmpreimaprmidl and ~ prmidl0 .",
    hyps=[("z", "|- Z = ( 0g ` S )"), ("p", "|- P = ( PrmIdeal ` R )")],
    concl=f"|- ( {Q} -> {KER} e. P )",
    steps=[
        ("pi", "prmidl0", "z",
         f"|- ( ( S e. CRing /\\ {{ Z }} e. {PS} ) <-> S e. IDomn )"),
        ("pj", "biimpri", "pi"),
        ("sp", "simpr", "", f"|- ( {Q} -> S e. IDomn )"),
        ("c", "syl", "sp pj",
         f"|- ( {Q} -> ( S e. CRing /\\ {{ Z }} e. {PS} ) )"),
        ("cr", "simpld", "c"),
        ("zp", "simprd", "c"),
        ("f", "simpl", "", f"|- ( {Q} -> {RH} )"),
        ("cf", "jca", "cr f", f"|- ( {Q} -> ( S e. CRing /\\ {RH} ) )"),
        ("m", "rhmpreimaprmidl", "p",
         f"|- ( ( ( S e. CRing /\\ {RH} ) /\\ {{ Z }} e. {PS} ) -> "
         f"{KER} e. P )"),
        ("qed", "syl2anc", "cf zp m"),
    ],
)

EX = "E. x e. I E. y e. J"
lidllsm1 = dict(
    label="lidllsm1", lean="Ideal.add__eq__one__iff", module=OPS,
    text="Two ideals are comaximal, that is their sum is the whole ring, "
    "exactly when the unity is the sum of an element of each.  Compare "
    "~ lsmidl and ~ lidl1el .",
    hyps=[("b", "|- B = ( Base ` R )"), ("p", "|- .+ = ( +g ` R )"),
          ("o", "|- .(+) = ( LSSum ` R )"), ("1", "|- .1. = ( 1r ` R )"),
          ("r", "|- ( ph -> R e. Ring )"),
          ("i", f"|- ( ph -> I e. {LI} )"),
          ("j", f"|- ( ph -> J e. {LI} )")],
    concl=f"|- ( ph -> ( {IJ} = B <-> {EX} ( x .+ y ) = .1. ) )",
    dvlines=[f"$d x y {v} $." for v in
             ("B", "I", "J", "R", ".+", ".(+)", ".1.", "ph")],
    steps=[
        eqid("k", "( RSpan ` R )"),
        ("s", "lsmidl", "b o k r i j", f"|- ( ph -> {IJ} e. {LI} )"),
        eqid("u", LI),
        ("l0", "lidl1el", "u b 1",
         f"|- ( ( R e. Ring /\\ {IJ} e. {LI} ) -> "
         f"( .1. e. {IJ} <-> {IJ} = B ) )"),
        ("l", "syl2anc", "r s l0"),
        ("gi0", "lidlsubg", "u",
         f"|- ( ( R e. Ring /\\ I e. {LI} ) -> I e. ( SubGrp ` R ) )"),
        ("gi", "syl2anc", "r i gi0"),
        ("gj0", "lidlsubg", "u",
         f"|- ( ( R e. Ring /\\ J e. {LI} ) -> J e. ( SubGrp ` R ) )"),
        ("gj", "syl2anc", "r j gj0"),
        ("e0", "lsmelval", "p o",
         "|- ( ( I e. ( SubGrp ` R ) /\\ J e. ( SubGrp ` R ) ) -> "
         f"( .1. e. {IJ} <-> {EX} .1. = ( x .+ y ) ) )"),
        ("e", "syl2anc", "gi gj e0"),
        ("t", "bitr3d", "l e",
         f"|- ( ph -> ( {IJ} = B <-> {EX} .1. = ( x .+ y ) ) )"),
        ("cm", "eqcom", "", "|- ( .1. = ( x .+ y ) <-> ( x .+ y ) = .1. )"),
        ("cm2", "2rexbii", "cm",
         f"|- ( {EX} .1. = ( x .+ y ) <-> {EX} ( x .+ y ) = .1. )"),
        ("qed", "bitrdi", "t cm2"),
    ],
)

ALL = [rhmkerprmidl, lidllsm1]
