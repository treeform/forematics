"""The algebra map sends finite sums and products to sums and products."""
AUTHOR = "opus"
ABASIC = "Mathlib.Algebra.Algebra.Basic"
HA = ("a", "|- A = ( algSc ` W )")
HF = ("f", "|- F = ( Scalar ` W )")
HK = ("k", "|- K = ( Base ` F )")
HW = ("w", "|- ( ph -> W e. AssAlg )")
HI = ("i", "|- ( ph -> I e. V )")
HG = ("g", "|- ( ph -> G : I --> K )")
KH = "A e. ( F RingHom W )"
HOM = [
    ("r0", "asclrhm", "a f", f"|- ( W e. AssAlg -> {KH} )"),
    ("r", "syl", "w r0"),
]

asclgsum = dict(
    label="asclgsum", lean="algebraMap.coe__sum", module=ABASIC,
    text="The algebra scalar injection maps a finite sum of scalars to the "
    "sum of their images.  Compare ~ gsumrhm .",
    hyps=[HA, HF, HK, ("z", "|- .0. = ( 0g ` F )"), HW, HI, HG,
          ("s", "|- ( ph -> G finSupp .0. )")],
    concl="|- ( ph -> ( A ` ( F gsum G ) ) = ( W gsum ( A o. G ) ) )",
    steps=HOM + [
        ("e", "gsumrhm", "k z i r g s",
         "|- ( ph -> ( W gsum ( A o. G ) ) = ( A ` ( F gsum G ) ) )"),
        ("qed", "eqcomd", "e"),
    ],
)

asclgsummgp = dict(
    label="asclgsummgp", lean="algebraMap.coe__prod", module=ABASIC,
    text="The algebra scalar injection maps a finite product of scalars to "
    "the product of their images, if the scalar ring is commutative.  The "
    "products are group sums in the multiplicative monoids ` M ` and "
    "` N ` .  Compare ~ gsumrhmmgp .",
    hyps=[HA, HF, ("m", "|- M = ( mulGrp ` F )"),
          ("n", "|- N = ( mulGrp ` W )"), HK, ("u", "|- .1. = ( 1r ` F )"),
          HW, ("c", "|- ( ph -> F e. CRing )"), HI, HG,
          ("s", "|- ( ph -> G finSupp .1. )")],
    concl="|- ( ph -> ( A ` ( M gsum G ) ) = ( N gsum ( A o. G ) ) )",
    steps=HOM + [
        ("e", "gsumrhmmgp", "m n k u c i r g s",
         "|- ( ph -> ( N gsum ( A o. G ) ) = ( A ` ( M gsum G ) ) )"),
        ("qed", "eqcomd", "e"),
    ],
)

ALL = [asclgsum, asclgsummgp]
