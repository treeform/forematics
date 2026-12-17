"""Square matrices: symmetric matrices (transpose equal to itself), Mathlib."""
AUTHOR = "opus"
SYM = "Mathlib.LinearAlgebra.Matrix.Symmetric"
HA = ("a", "|- A = ( N Mat R )")
HB = ("b", "|- B = ( Base ` A )")
HP = ("p", "|- .+ = ( +g ` A )")
HT = ("t", "|- .x. = ( .r ` A )")
HW = ("w", "|- W = ( invg ` A )")
HM = ("m", "|- ( ph -> M e. B )")
HX = ("x", "|- ( ph -> X e. B )")
HY = ("y", "|- ( ph -> Y e. B )")
SX = ("sx", "|- ( ph -> tpos X = X )")
SY = ("sy", "|- ( ph -> tpos Y = Y )")
HRR = ("r", "|- ( ph -> R e. Ring )")
HRC = ("r", "|- ( ph -> R e. CRing )")


def tt(src="m", v="M"):
    """Steps giving ( ph -> tpos tpos V = V ) as step tt."""
    return [
        ("tti", "mattpostpos", "a b", f"|- ( {v} e. B -> tpos tpos {v} = {v} )"),
        ("tt", "syl", f"{src} tti"),
    ]


def tc(src="m", v="M"):
    """Steps giving ( ph -> tpos V e. B ) as step tm."""
    return [
        ("tmi", "mattposcl", "a b", f"|- ( {v} e. B -> tpos {v} e. B )"),
        ("tm", "syl", f"{src} tmi"),
    ]


def nfin(src="m", v="M"):
    """Steps giving ( ph -> N e. Fin ) as step nf."""
    return [
        ("nri", "matrcl", "a b",
         f"|- ( {v} e. B -> ( N e. Fin /\\ R e. _V ) )"),
        ("nr", "syl", f"{src} nri"),
        ("nf", "simpld", "nr"),
    ]


matsymtposb = dict(
    label="matsymtposb", lean="Matrix.isSymm__transpose__iff", module=SYM,
    text="The transpose of a square matrix is symmetric iff the matrix is "
    "symmetric.",
    hyps=[HA, HB, HM],
    concl="|- ( ph -> ( tpos tpos M = tpos M <-> tpos M = M ) )",
    steps=tt() + [
        ("e", "eqeq1d", "tt",
         "|- ( ph -> ( tpos tpos M = tpos M <-> M = tpos M ) )"),
        ("c", "eqcom", "", "|- ( M = tpos M <-> tpos M = M )"),
        ("qed", "bitrdi", "e c"),
    ],
)

matsymadd = dict(
    label="matsymadd", lean="Matrix.IsSymm.add", module=SYM,
    text="The sum of two symmetric square matrices is symmetric.",
    hyps=[HA, HB, HP, HX, HY, SX, SY],
    concl="|- ( ph -> tpos ( X .+ Y ) = ( X .+ Y ) )",
    steps=[
        ("ai", "mattposadd", "a b p",
         "|- ( ( X e. B /\\ Y e. B ) -> "
         "tpos ( X .+ Y ) = ( tpos X .+ tpos Y ) )"),
        ("a1", "syl2anc", "x y ai"),
        ("o", "oveq12d", "sx sy",
         "|- ( ph -> ( tpos X .+ tpos Y ) = ( X .+ Y ) )"),
        ("qed", "eqtrd", "a1 o"),
    ],
)

HS = ("s", "|- .- = ( -g ` A )")
matsymsub = dict(
    label="matsymsub", lean="Matrix.IsSymm.sub", module=SYM,
    text="The difference of two symmetric square matrices is symmetric.",
    hyps=[HA, HB, HS, HRR, HX, HY, SX, SY],
    concl="|- ( ph -> tpos ( X .- Y ) = ( X .- Y ) )",
    steps=[
        ("ai", "mattpossub", "a b s",
         "|- ( ( R e. Ring /\\ X e. B /\\ Y e. B ) -> "
         "tpos ( X .- Y ) = ( tpos X .- tpos Y ) )"),
        ("a1", "syl3anc", "r x y ai"),
        ("o", "oveq12d", "sx sy",
         "|- ( ph -> ( tpos X .- tpos Y ) = ( X .- Y ) )"),
        ("qed", "eqtrd", "a1 o"),
    ],
)

matsyminvg = dict(
    label="matsyminvg", lean="Matrix.IsSymm.neg", module=SYM,
    text="The negative of a symmetric square matrix is symmetric.",
    hyps=[HA, HB, HW, HRR, HX, SX],
    concl="|- ( ph -> tpos ( W ` X ) = ( W ` X ) )",
    steps=[
        ("ai", "mattposinvg", "a b w",
         "|- ( ( R e. Ring /\\ X e. B ) -> "
         "tpos ( W ` X ) = ( W ` tpos X ) )"),
        ("a1", "syl2anc", "r x ai"),
        ("o", "fveq2d", "sx", "|- ( ph -> ( W ` tpos X ) = ( W ` X ) )"),
        ("qed", "eqtrd", "a1 o"),
    ],
)

matsyminvgb = dict(
    label="matsyminvgb", lean="Matrix.isSymm__neg__iff", module=SYM,
    text="The negative of a square matrix is symmetric iff the matrix is "
    "symmetric.",
    hyps=[HA, HB, HW, HRR, HX],
    concl="|- ( ph -> ( tpos ( W ` X ) = ( W ` X ) <-> tpos X = X ) )",
    steps=nfin("x", "X") + tc("x", "X") + [
        ("ai", "mattposinvg", "a b w",
         "|- ( ( R e. Ring /\\ X e. B ) -> "
         "tpos ( W ` X ) = ( W ` tpos X ) )"),
        ("a1", "syl2anc", "r x ai"),
        ("e", "eqeq1d", "a1",
         "|- ( ph -> ( tpos ( W ` X ) = ( W ` X ) <-> "
         "( W ` tpos X ) = ( W ` X ) ) )"),
        ("gi", "matgrp", "a", "|- ( ( N e. Fin /\\ R e. Ring ) -> A e. Grp )"),
        ("g", "syl2anc", "nf r gi"),
        ("i", "grpinv11", "b w g tm x",
         "|- ( ph -> ( ( W ` tpos X ) = ( W ` X ) <-> tpos X = X ) )"),
        ("qed", "bitrd", "e i"),
    ],
)

HK = ("k", "|- K = ( Base ` R )")
HV = ("v", "|- .x. = ( .s ` A )")
matsymvs = dict(
    label="matsymvs", lean="Matrix.IsSymm.smul", module=SYM,
    text="A scalar multiple of a symmetric square matrix is symmetric.",
    hyps=[HA, HB, HK, HV, ("c", "|- ( ph -> C e. K )"), HX, SX],
    concl="|- ( ph -> tpos ( C .x. X ) = ( C .x. X ) )",
    steps=[
        ("ai", "mattposvs", "a b k v",
         "|- ( ( C e. K /\\ X e. B ) -> "
         "tpos ( C .x. X ) = ( C .x. tpos X ) )"),
        ("a1", "syl2anc", "c x ai"),
        ("o", "oveq2d", "sx", "|- ( ph -> ( C .x. tpos X ) = ( C .x. X ) )"),
        ("qed", "eqtrd", "a1 o"),
    ],
)

matsymmtpos = dict(
    label="matsymmtpos", lean="Matrix.isSymm__mul__transpose__self",
    module=SYM,
    text="The product of a square matrix with its transpose is symmetric.",
    hyps=[HA, HB, HT, HRC, HM],
    concl="|- ( ph -> tpos ( M .x. tpos M ) = ( M .x. tpos M ) )",
    steps=tc() + tt() + [
        ("ai", "mattposm", "a b t",
         "|- ( ( R e. CRing /\\ M e. B /\\ tpos M e. B ) -> "
         "tpos ( M .x. tpos M ) = ( tpos tpos M .x. tpos M ) )"),
        ("a1", "syl3anc", "r m tm ai"),
        ("o", "oveq1d", "tt",
         "|- ( ph -> ( tpos tpos M .x. tpos M ) = ( M .x. tpos M ) )"),
        ("qed", "eqtrd", "a1 o"),
    ],
)

matsymtposm = dict(
    label="matsymtposm", lean="Matrix.isSymm__transpose__mul__self",
    module=SYM,
    text="The product of the transpose of a square matrix with the matrix "
    "is symmetric.",
    hyps=[HA, HB, HT, HRC, HM],
    concl="|- ( ph -> tpos ( tpos M .x. M ) = ( tpos M .x. M ) )",
    steps=tc() + tt() + [
        ("ai", "mattposm", "a b t",
         "|- ( ( R e. CRing /\\ tpos M e. B /\\ M e. B ) -> "
         "tpos ( tpos M .x. M ) = ( tpos M .x. tpos tpos M ) )"),
        ("a1", "syl3anc", "r tm m ai"),
        ("o", "oveq2d", "tt",
         "|- ( ph -> ( tpos M .x. tpos tpos M ) = ( tpos M .x. M ) )"),
        ("qed", "eqtrd", "a1 o"),
    ],
)


def abel():
    """Steps giving ( ph -> A e. Abel ) as step ab."""
    return nfin() + [
        ("rgi", "matring", "a",
         "|- ( ( N e. Fin /\\ R e. Ring ) -> A e. Ring )"),
        ("rg", "syl2anc", "nf r rgi"),
        ("abi", "ringabl", "", "|- ( A e. Ring -> A e. Abel )"),
        ("ab", "syl", "rg abi"),
    ]


matsymaddtpos = dict(
    label="matsymaddtpos", lean="Matrix.isSymm__add__transpose__self",
    module=SYM,
    text="The sum of a square matrix and its transpose is symmetric.",
    hyps=[HA, HB, HP, HRR, HM],
    concl="|- ( ph -> tpos ( M .+ tpos M ) = ( M .+ tpos M ) )",
    steps=tc() + tt() + abel() + [
        ("ai", "mattposadd", "a b p",
         "|- ( ( M e. B /\\ tpos M e. B ) -> "
         "tpos ( M .+ tpos M ) = ( tpos M .+ tpos tpos M ) )"),
        ("a1", "syl2anc", "m tm ai"),
        ("o", "oveq2d", "tt",
         "|- ( ph -> ( tpos M .+ tpos tpos M ) = ( tpos M .+ M ) )"),
        ("ci", "ablcom", "b p",
         "|- ( ( A e. Abel /\\ tpos M e. B /\\ M e. B ) -> "
         "( tpos M .+ M ) = ( M .+ tpos M ) )"),
        ("c", "syl3anc", "ab tm m ci"),
        ("qed", "3eqtrd", "a1 o c"),
    ],
)

matsymtposadd = dict(
    label="matsymtposadd", lean="Matrix.isSymm__transpose__add__self",
    module=SYM,
    text="The sum of the transpose of a square matrix and the matrix is "
    "symmetric.",
    hyps=[HA, HB, HP, HRR, HM],
    concl="|- ( ph -> tpos ( tpos M .+ M ) = ( tpos M .+ M ) )",
    steps=tc() + tt() + abel() + [
        ("ai", "mattposadd", "a b p",
         "|- ( ( tpos M e. B /\\ M e. B ) -> "
         "tpos ( tpos M .+ M ) = ( tpos tpos M .+ tpos M ) )"),
        ("a1", "syl2anc", "tm m ai"),
        ("o", "oveq1d", "tt",
         "|- ( ph -> ( tpos tpos M .+ tpos M ) = ( M .+ tpos M ) )"),
        ("ci", "ablcom", "b p",
         "|- ( ( A e. Abel /\\ M e. B /\\ tpos M e. B ) -> "
         "( M .+ tpos M ) = ( tpos M .+ M ) )"),
        ("c", "syl3anc", "ab m tm ci"),
        ("qed", "3eqtrd", "a1 o c"),
    ],
)

ALL = [matsymtposb, matsymadd, matsymsub, matsyminvg, matsyminvgb, matsymvs,
       matsymmtpos, matsymtposm, matsymaddtpos, matsymtposadd]
