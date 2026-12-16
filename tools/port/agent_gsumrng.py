"""Finite sums and products in subrings and under ring homomorphisms."""
AUTHOR = "opus"
SBASIC = "Mathlib.Algebra.Ring.Subring.Basic"
FDEFS = "Mathlib.Algebra.BigOperators.Group.Finset.Defs"
HA = ("a", "|- ( ph -> A e. V )")
HS = ("s", "|- ( ph -> S e. ( SubRing ` R ) )")
HF = ("f", "|- ( ph -> F : A --> S )")
HM = ("m", "|- M = ( mulGrp ` R )")
HU = ("u", "|- .1. = ( 1r ` R )")
HK = ("k", "|- ( ph -> K e. ( R RingHom S ) )")
HB = ("b", "|- B = ( Base ` R )")
SR = "S e. ( SubRing ` R )"
KR = "K e. ( R RingHom S )"

gsumsubrgcl = dict(
    label="gsumsubrgcl", lean="Subring.sum__mem", module=SBASIC,
    text="A finite sum of elements of a subring belongs to the subring.  "
    "Ring version of ~ gsumsubgcl .",
    hyps=[("z", "|- .0. = ( 0g ` R )"), HA, HS, HF,
          ("w", "|- ( ph -> F finSupp .0. )")],
    concl="|- ( ph -> ( R gsum F ) e. S )",
    steps=[
        ("ri", "subrgrcl", "", f"|- ( {SR} -> R e. Ring )"),
        ("r", "syl", "s ri"),
        ("gi", "ringabl", "", "|- ( R e. Ring -> R e. Abel )"),
        ("g", "syl", "r gi"),
        ("ti", "subrgsubg", "", f"|- ( {SR} -> S e. ( SubGrp ` R ) )"),
        ("t", "syl", "s ti"),
        ("qed", "gsumsubgcl", "z g a t f w"),
    ],
)

gsumsubrgmcl = dict(
    label="gsumsubrgmcl", lean="Subring.prod__mem", module=SBASIC,
    text="A finite product of elements of a subring of a commutative ring "
    "belongs to the subring.  The product is a group sum in the "
    "multiplicative monoid ` M ` .",
    hyps=[HM, HU, ("r", "|- ( ph -> R e. CRing )"), HA, HS, HF,
          ("w", "|- ( ph -> F finSupp .1. )")],
    concl="|- ( ph -> ( M gsum F ) e. S )",
    steps=[
        ("o", "ringidval", "m u", "|- .1. = ( 0g ` M )"),
        ("ci", "crngmgp", "m", "|- ( R e. CRing -> M e. CMnd )"),
        ("c", "syl", "r ci"),
        ("ti", "subrgsubm", "m", f"|- ( {SR} -> S e. ( SubMnd ` M ) )"),
        ("t", "syl", "s ti"),
        ("qed", "gsumsubmcl", "o c a t f w"),
    ],
)

gsumrhm = dict(
    label="gsumrhm", lean="map__sum", module=FDEFS,
    text="A ring homomorphism maps a finite sum to the sum of the images.  "
    "Ring version of ~ gsummhm .",
    hyps=[HB, ("z", "|- .0. = ( 0g ` R )"), HA, HK,
          ("f", "|- ( ph -> F : A --> B )"),
          ("w", "|- ( ph -> F finSupp .0. )")],
    concl="|- ( ph -> ( S gsum ( K o. F ) ) = ( K ` ( R gsum F ) ) )",
    steps=[
        ("r1i", "rhmrcl1", "", f"|- ( {KR} -> R e. Ring )"),
        ("r1", "syl", "k r1i"),
        ("gi", "ringcmn", "", "|- ( R e. Ring -> R e. CMnd )"),
        ("g", "syl", "r1 gi"),
        ("r2i", "rhmrcl2", "", f"|- ( {KR} -> S e. Ring )"),
        ("r2", "syl", "k r2i"),
        ("hi", "ringmnd", "", "|- ( S e. Ring -> S e. Mnd )"),
        ("h", "syl", "r2 hi"),
        ("k1i", "rhmghm", "", f"|- ( {KR} -> K e. ( R GrpHom S ) )"),
        ("k1", "syl", "k k1i"),
        ("k2i", "ghmmhm", "",
         "|- ( K e. ( R GrpHom S ) -> K e. ( R MndHom S ) )"),
        ("k2", "syl", "k1 k2i"),
        ("qed", "gsummhm", "b z g h a k2 f w"),
    ],
)

gsumrhmmgp = dict(
    label="gsumrhmmgp", lean="map__prod", module=FDEFS,
    text="A ring homomorphism from a commutative ring maps a finite product "
    "to the product of the images.  The products are group sums in the "
    "multiplicative monoids ` M ` and ` N ` .",
    hyps=[HM, ("n", "|- N = ( mulGrp ` S )"), HB, HU,
          ("r", "|- ( ph -> R e. CRing )"), HA, HK,
          ("f", "|- ( ph -> F : A --> B )"),
          ("w", "|- ( ph -> F finSupp .1. )")],
    concl="|- ( ph -> ( N gsum ( K o. F ) ) = ( K ` ( M gsum F ) ) )",
    steps=[
        ("bm", "mgpbas", "m b", "|- B = ( Base ` M )"),
        ("o", "ringidval", "m u", "|- .1. = ( 0g ` M )"),
        ("ci", "crngmgp", "m", "|- ( R e. CRing -> M e. CMnd )"),
        ("c", "syl", "r ci"),
        ("r2i", "rhmrcl2", "", f"|- ( {KR} -> S e. Ring )"),
        ("r2", "syl", "k r2i"),
        ("hi", "ringmgp", "n", "|- ( S e. Ring -> N e. Mnd )"),
        ("h", "syl", "r2 hi"),
        ("k1i", "rhmmhm", "m n", f"|- ( {KR} -> K e. ( M MndHom N ) )"),
        ("k1", "syl", "k k1i"),
        ("qed", "gsummhm", "bm o c h a k1 f w"),
    ],
)

ALL = [gsumsubrgcl, gsumsubrgmcl, gsumrhm, gsumrhmmgp]
