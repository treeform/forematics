"""Finite sums in a monoid whose terms vanish, from Mathlib."""
AUTHOR = "opus"
FBASIC = "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
HB = ("b", "|- B = ( Base ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
HG = ("g", "|- ( ph -> G e. Mnd )")
HA = ("a", "|- ( ph -> A e. V )")
SUM = "( G gsum ( k e. A |-> X ) )"


def dvs(names):
    """Returns the distinct variable lines for the bound variable ` k ` ."""
    return [f"$d k {v} $." for v in names]


gsummptz = dict(
    label="gsummptz", lean="Finset.sum__eq__zero", module=FBASIC,
    text="A finite sum in a monoid vanishes when every term vanishes.  "
    "Variant of ~ gsumz with a term that depends on the index.",
    dvlines=dvs(["A", "G", "V", "ph", ".0."]),
    hyps=[HZ, HG, HA, ("x", "|- ( ( ph /\\ k e. A ) -> X = .0. )")],
    concl=f"|- ( ph -> {SUM} = .0. )",
    steps=[
        ("m", "mpteq2dva", "x",
         "|- ( ph -> ( k e. A |-> X ) = ( k e. A |-> .0. ) )"),
        ("s", "oveq2d", "m",
         f"|- ( ph -> {SUM} = ( G gsum ( k e. A |-> .0. ) ) )"),
        ("zi", "gsumz", "z",
         "|- ( ( G e. Mnd /\\ A e. V ) -> "
         "( G gsum ( k e. A |-> .0. ) ) = .0. )"),
        ("zz", "syl2anc", "g a zi"),
        ("qed", "eqtrd", "s zz"),
    ],
)

F = "( k e. A |-> X )"
gsummptpt = dict(
    label="gsummptpt", lean="Finset.sum__eq__single__of__mem",
    module=FBASIC,
    text="A finite sum in a monoid whose terms vanish except possibly at "
    "one index ` M ` equals the term at ` M ` .  Variant of ~ gsumpt for "
    "a function given by a maps-to expression.",
    dvlines=dvs(["A", "B", "G", "M", "V", "Y", "ph", ".0."]),
    hyps=[
        HB, HZ, HG, HA,
        ("e", "|- ( ( ph /\\ k e. A ) -> X e. B )"),
        ("m", "|- ( ph -> M e. A )"),
        ("y", "|- ( ph -> Y e. B )"),
        ("s", "|- ( ( ph /\\ k = M ) -> X = Y )"),
        ("n", "|- ( ( ph /\\ k e. ( A \\ { M } ) ) -> X = .0. )"),
    ],
    concl=f"|- ( ph -> {SUM} = Y )",
    steps=[
        ("fe", "eqid", "", f"|- {F} = {F}"),
        ("f", "fmptd", "e fe", f"|- ( ph -> {F} : A --> B )"),
        ("p", "suppss2", "n a", f"|- ( ph -> ( {F} supp .0. ) C_ {{ M }} )"),
        ("t", "gsumpt", "b z g a m f p",
         f"|- ( ph -> {SUM} = ( {F} ` M ) )"),
        ("v", "fvmptd2", "fe s m y", f"|- ( ph -> ( {F} ` M ) = Y )"),
        ("qed", "eqtrd", "t v"),
    ],
)

ALL = [gsummptz, gsummptpt]
