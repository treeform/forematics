"""Sign of a finite sum in an ordered monoid, from Mathlib."""
AUTHOR = "opus"
OFIN = "Mathlib.Algebra.Order.BigOperators.Group.Finset"
HYPS = [
    ("b", "|- B = ( Base ` M )"),
    ("l", "|- .<_ = ( le ` M )"),
    ("z", "|- .0. = ( 0g ` M )"),
    ("m", "|- ( ph -> M e. oMnd )"),
    ("n", "|- ( ph -> M e. CMnd )"),
    ("a", "|- ( ph -> A e. Fin )"),
    ("x", "|- ( ( ph /\\ k e. A ) -> X e. B )"),
]
DV = [f"$d k {v} $." for v in ("A", "B", "M", "ph", ".<_", ".0.")]
Z = "( k e. A |-> .0. )"
F = "( k e. A |-> X )"
SZ = f"( M gsum {Z} )"
SF = f"( M gsum {F} )"


def common():
    """Steps for the zero function and the evaluation of its sum."""
    return [
        ("om", "omndmnd", "", "|- ( M e. oMnd -> M e. Mnd )"),
        ("mm", "syl", "m om"),
        ("zbi", "mndidcl", "b z", "|- ( M e. Mnd -> .0. e. B )"),
        ("zb", "syl", "mm zbi"),
        ("zb2", "adantr", "zb", "|- ( ( ph /\\ k e. A ) -> .0. e. B )"),
        ("ez", "eqid", "", f"|- {Z} = {Z}"),
        ("fz", "fmptd", "zb2 ez", f"|- ( ph -> {Z} : A --> B )"),
        ("ef", "eqid", "", f"|- {F} = {F}"),
        ("ff", "fmptd", "x ef", f"|- ( ph -> {F} : A --> B )"),
        ("ezd", "eqidd", "", f"|- ( ph -> {Z} = {Z} )"),
        ("efd", "eqidd", "", f"|- ( ph -> {F} = {F} )"),
        ("zi", "gsumz", "z",
         f"|- ( ( M e. Mnd /\\ A e. Fin ) -> {SZ} = .0. )"),
        ("zz", "syl2anc", "mm a zi"),
    ]


gsumge0 = dict(
    label="gsumge0", lean="Finset.sum__nonneg", module=OFIN,
    text="A finite sum of nonnegative elements of an ordered commutative "
    "monoid is nonnegative.",
    dvlines=DV,
    hyps=HYPS + [("c", "|- ( ( ph /\\ k e. A ) -> .0. .<_ X )")],
    concl=f"|- ( ph -> .0. .<_ {SF} )",
    steps=common() + [
        ("r", "ralrimiva", "c", "|- ( ph -> A. k e. A .0. .<_ X )"),
        ("o", "ofrfval2", "a zb2 x ezd efd",
         f"|- ( ph -> ( {Z} oR .<_ {F} <-> A. k e. A .0. .<_ X ) )"),
        ("c2", "mpbird", "r o"),
        ("le", "gsumle", "b l m n a fz ff c2",
         f"|- ( ph -> {SZ} .<_ {SF} )"),
        ("qed", "eqbrtrrd", "zz le"),
    ],
)

gsumle0 = dict(
    label="gsumle0", lean="Finset.sum__nonpos", module=OFIN,
    text="A finite sum of nonpositive elements of an ordered commutative "
    "monoid is nonpositive.",
    dvlines=DV,
    hyps=HYPS + [("c", "|- ( ( ph /\\ k e. A ) -> X .<_ .0. )")],
    concl=f"|- ( ph -> {SF} .<_ .0. )",
    steps=common() + [
        ("r", "ralrimiva", "c", "|- ( ph -> A. k e. A X .<_ .0. )"),
        ("o", "ofrfval2", "a x zb2 efd ezd",
         f"|- ( ph -> ( {F} oR .<_ {Z} <-> A. k e. A X .<_ .0. ) )"),
        ("c2", "mpbird", "r o"),
        ("le", "gsumle", "b l m n a ff fz c2",
         f"|- ( ph -> {SF} .<_ {SZ} )"),
        ("qed", "breqtrd", "le zz"),
    ],
)

ALL = [gsumge0, gsumle0]
