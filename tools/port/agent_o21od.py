"""An element whose positive multiple has finite order has finite order.

Mathlib's ` IsOfFinOrder x ` is written ` ( O ` A ) e. NN ` , as in
~ odnnmulg ."""
AUTHOR = "opus"
OOE = "Mathlib.GroupTheory.OrderOfElement"

NA = "( N .x. A )"
ONA = f"( O ` {NA} )"
OA = "( O ` A )"
K = f"( {ONA} x. N )"
C = f"( ( G e. Mnd /\\ A e. X /\\ N e. NN ) /\\ {ONA} e. NN )"


def posit(ctx, m, k, ms, ks, ds):
    """Steps proving ` ( ctx -> m e. NN ) ` from ` m e. NN0 ` (step ms),
    ` k e. NN ` (step ks) and ` m || k ` (step ds); the last is pqed."""
    return [
        ("pe1", "breq1", "", f"|- ( {m} = 0 -> ( {m} || {k} <-> "
         f"0 || {k} ) )"),
        ("pe2", "syl5ibcom", f"{ds} pe1"),
        ("pkz", "nnzd", ks),
        ("pe3", "0dvds", "", f"|- ( {k} e. ZZ -> ( 0 || {k} <-> "
         f"{k} = 0 ) )"),
        ("pe4", "syl", "pkz pe3"),
        ("pe5", "sylibd", "pe2 pe4"),
        ("pe6", "necon3d", "pe5"),
        ("pkn", "nnne0d", ks),
        ("pe7", "mpd", "pkn pe6"),
        ("pe8", "elnnne0", "", f"|- ( {m} e. NN <-> ( {m} e. NN0 /\\ "
         f"{m} =/= 0 ) )"),
        ("pqed", "sylanbrc", f"{ms} pe7 pe8"),
    ]


odnnmulgr = dict(
    label="odnnmulgr", lean="IsOfFinOrder.of__pow", module=OOE,
    text="An element of a monoid whose positive multiple has finite order "
    "has finite order.  Converse of ~ odnnmulg .",
    hyps=[
        ("b", "|- X = ( Base ` G )"),
        ("o", "|- O = ( od ` G )"),
        ("t", "|- .x. = ( .g ` G )"),
        ("z", "|- .0. = ( 0g ` G )"),
    ],
    concl=f"|- ( {C} -> {OA} e. NN )",
    steps=[
        ("g", "simpl1", "", f"|- ( {C} -> G e. Mnd )"),
        ("a", "simpl2", "", f"|- ( {C} -> A e. X )"),
        ("n", "simpl3", "", f"|- ( {C} -> N e. NN )"),
        ("k", "simpr", "", f"|- ( {C} -> {ONA} e. NN )"),
        ("n0", "nnnn0d", "n"),
        ("k0", "nnnn0d", "k"),
        ("cl0", "mulgnn0cl", "b t", f"|- ( ( G e. Mnd /\\ N e. NN0 /\\ "
         f"A e. X ) -> {NA} e. X )"),
        ("cl", "syl3anc", "g n0 a cl0"),
        ("i0", "odid", "b o t z", f"|- ( {NA} e. X -> "
         f"( {ONA} .x. {NA} ) = .0. )"),
        ("i", "syl", "cl i0"),
        ("as0", "mulgnn0ass", "b t", f"|- ( ( G e. Mnd /\\ ( {ONA} e. NN0 "
         f"/\\ N e. NN0 /\\ A e. X ) ) -> ( {K} .x. A ) = "
         f"( {ONA} .x. {NA} ) )"),
        ("as", "syl13anc", "g k0 n0 a as0"),
        ("e", "eqtrd", "as i"),
        ("kn", "nnmulcld", "k n"),
        ("kn0", "nnnn0d", "kn"),
        ("dv0", "oddvdsnn0", "b o t z", f"|- ( ( G e. Mnd /\\ A e. X /\\ "
         f"{K} e. NN0 ) -> ( {OA} || {K} <-> ( {K} .x. A ) = .0. ) )"),
        ("dv1", "syl3anc", "g a kn0 dv0"),
        ("dv", "mpbird", "e dv1"),
        ("m0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("m", "syl", "a m0"),
    ] + posit(C, OA, K, "m", "kn", "dv"),
)

ALL = [odnnmulgr]
