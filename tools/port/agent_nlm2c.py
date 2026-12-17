"""Normed subcomplex vector spaces: rescaling a vector, from Mathlib."""
AUTHOR = "opus"
RC = "Mathlib.Analysis.Normed.Module.RCLike.Basic"
NV = "G e. ( NrmVec i^i CVec )"
NA = "( N ` A )"
Q = f"( R / {NA} )"
P = (f"( {NV} /\\ ( A e. X /\\ A =/= .0. ) /\\ "
     f"( ( R e. RR /\\ 0 <_ R ) /\\ {Q} e. K ) )")

ncvs1r = dict(
    label="ncvs1r", lean="norm__smul__inv__norm'", module=RC,
    text="From any nonzero vector of a normed subcomplex vector space, "
    "construct a collinear vector whose norm is a given nonnegative real "
    "number.  Mathlib writes the scalar as the product of ` R ` and the "
    "inverse of the norm.  Compare ~ ncvs1 .",
    hyps=[("x", "|- X = ( Base ` G )"), ("n", "|- N = ( norm ` G )"),
          ("z", "|- .0. = ( 0g ` G )"), ("s", "|- .x. = ( .s ` G )"),
          ("f", "|- F = ( Scalar ` G )"), ("k", "|- K = ( Base ` F )")],
    concl=f"|- ( {P} -> ( N ` ( {Q} .x. A ) ) = R )",
    steps=[
        ("g", "simp1", "", f"|- ( {P} -> {NV} )"),
        ("anz", "simp2", "", f"|- ( {P} -> ( A e. X /\\ A =/= .0. ) )"),
        ("a", "simpld", "anz"),
        ("nz", "simprd", "anz"),
        ("rk", "simp3", "",
         f"|- ( {P} -> ( ( R e. RR /\\ 0 <_ R ) /\\ {Q} e. K ) )"),
        ("r0", "simpld", "rk"),
        ("r", "simpld", "r0"),
        ("rle", "simprd", "r0"),
        ("qk", "simprd", "rk"),
        ("nvi", "elinel1", "",
         f"|- ( {NV} -> G e. NrmVec )"),
        ("nv", "syl", "g nvi"),
        ("nmi", "nvcnlm", "", "|- ( G e. NrmVec -> G e. NrmMod )"),
        ("nm", "syl", "nv nmi"),
        ("ngi", "nlmngp", "", "|- ( G e. NrmMod -> G e. NrmGrp )"),
        ("ng", "syl", "nm ngi"),
        ("npi", "nmrpcl", "x n z",
         f"|- ( ( G e. NrmGrp /\\ A e. X /\\ A =/= .0. ) -> {NA} e. RR+ )"),
        ("np", "syl3anc", "ng a nz npi"),
        ("nr", "rpred", "np"),
        ("nn0", "rpne0d", "np"),
        ("qr", "redivcld", "r nr nn0"),
        ("qkr", "elind", "qk qr"),
        ("q0", "divge0d", "r np rle"),
        ("qq", "jca", "qkr q0"),
        ("ei", "ncvsge0", "x n s f k",
         f"|- ( ( {NV} /\\ ( {Q} e. ( K i^i RR ) /\\ 0 <_ {Q} ) /\\ "
         f"A e. X ) -> ( N ` ( {Q} .x. A ) ) = ( {Q} x. {NA} ) )"),
        ("e", "syl3anc", "g qq a ei"),
        ("rc", "recnd", "r"),
        ("nc", "recnd", "nr"),
        ("dc", "divcan1d", "rc nc nn0"),
        ("qed", "eqtrd", "e dc"),
    ],
)

ALL = [ncvs1r]
