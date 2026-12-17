"""Univariate polynomials, fourth pass: degrees and leading coefficients of
constants, of powers of the variable, of the variable plus or minus a
constant and of a constant times the variable, from Mathlib."""
AUTHOR = "opus"
COEFF = "Mathlib.Algebra.Polynomial.Coeff"
DDEFS = "Mathlib.Algebra.Polynomial.Degree.Defs"
OPS = "Mathlib.Algebra.Polynomial.Degree.Operations"
MONIC = "Mathlib.Algebra.Polynomial.Monic"

HD = ("d", "|- D = ( deg1 ` R )")
HP = ("p", "|- P = ( Poly1 ` R )")
HB = ("b", "|- B = ( Base ` P )")
HK = ("k", "|- K = ( Base ` R )")
HA = ("a", "|- A = ( algSc ` P )")
HX = ("x", "|- X = ( var1 ` R )")
HN = ("n", "|- N = ( mulGrp ` P )")
HE = ("e", "|- .^ = ( .g ` N )")
HQ = ("q", "|- .+ = ( +g ` P )")
HO = ("o", "|- .1. = ( 1r ` R )")
HT = ("t", "|- .xb = ( .r ` P )")
HZ = ("z", "|- .0. = ( 0g ` R )")
HM = ("m", "|- M = ( Monic1p ` R )")
UB = "( Base ` P )"
OR = "( 1r ` R )"
ZR = "( 0g ` R )"
ZP = "( 0g ` P )"
MP = "( Monic1p ` R )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def ldg(g):
    """Returns the leading coefficient of the polynomial g."""
    return f"( ( coe1 ` {g} ) ` ( D ` {g} ) )"


PS = "( R e. Ring /\\ F e. K )"
deg1scllt = dict(
    label="deg1scllt", lean="Polynomial.degree__C__lt", module=DDEFS,
    text="A constant polynomial has degree less than one.  Compare "
    "~ deg1sclle .",
    hyps=[HD, HP, HK, HA],
    concl=f"|- ( {PS} -> ( D ` ( A ` F ) ) < 1 )",
    steps=[
        eqid("be", UB),
        ("le", "deg1sclle", "d p k a",
         f"|- ( {PS} -> ( D ` ( A ` F ) ) <_ 0 )"),
        ("ab", "ply1sclcl", "p a k be", f"|- ( {PS} -> ( A ` F ) e. {UB} )"),
        ("axi", "deg1xrcl", "d p be",
         f"|- ( ( A ` F ) e. {UB} -> ( D ` ( A ` F ) ) e. RR* )"),
        ("ax", "syl", "ab axi"),
        ("z", "0xr", ""),
        ("za", "a1i", "z", f"|- ( {PS} -> 0 e. RR* )"),
        ("w", "1xr", ""),
        ("wa", "a1i", "w", f"|- ( {PS} -> 1 e. RR* )"),
        ("l1", "0lt1", ""),
        ("l1a", "a1i", "l1", f"|- ( {PS} -> 0 < 1 )"),
        ("qed", "xrlelttrd", "ax za wa le l1a"),
    ],
)

PW = "( R e. NzRing /\\ F e. NN0 )"
FX = "( F .^ X )"
deg1pwldg = dict(
    label="deg1pwldg", lean="Polynomial.leadingCoeff__X__pow", module=DDEFS,
    text="The leading coefficient of a power of the variable is one, over "
    "a nonzero ring.  Compare ~ vr1pwmon1p .",
    hyps=[HD, HP, HX, HN, HE, HO],
    concl=f"|- ( {PW} -> {ldg(FX)} = .1. )",
    steps=[
        eqid("me", MP),
        ("mi", "vr1pwmon1p", "p x n e me", f"|- ( {PW} -> {FX} e. {MP} )"),
        ("li", "mon1pldg", "d o me",
         f"|- ( {FX} e. {MP} -> {ldg(FX)} = .1. )"),
        ("qed", "syl", "mi li"),
    ],
)

PC = "( R e. NzRing /\\ N e. K )"
XA = "( X .+ ( A ` N ) )"
deg1xaddcldg = dict(
    label="deg1xaddcldg", lean="Polynomial.leadingCoeff__X__add__C",
    module=OPS,
    text="The leading coefficient of the variable plus a constant is one, "
    "over a nonzero ring.  Compare ~ mon1pxaddc .",
    hyps=[HD, HP, HX, HK, HA, HQ, HO],
    concl=f"|- ( {PC} -> {ldg(XA)} = .1. )",
    steps=[
        eqid("me", MP),
        ("mi", "mon1pxaddc", "p x k a q me", f"|- ( {PC} -> {XA} e. {MP} )"),
        ("li", "mon1pldg", "d o me",
         f"|- ( {XA} e. {MP} -> {ldg(XA)} = .1. )"),
        ("qed", "syl", "mi li"),
    ],
)

XS = "( X .- ( A ` N ) )"
deg1xsubcldg = dict(
    label="deg1xsubcldg", lean="Polynomial.leadingCoeff__X__sub__C",
    module=OPS,
    text="The leading coefficient of the variable minus a constant is one, "
    "over a nonzero commutative ring.  Compare ~ ply1remlem .",
    hyps=[HD, HP, HX, HK, HA, ("m", "|- .- = ( -g ` P )"), HO,
          ("nz", "|- ( ph -> R e. NzRing )"),
          ("cr", "|- ( ph -> R e. CRing )"),
          ("c", "|- ( ph -> N e. K )")],
    concl=f"|- ( ph -> {ldg(XS)} = .1. )",
    steps=[
        eqid("be", UB),
        eqid("ge", XS),
        eqid("oe", "( eval1 ` R )"),
        eqid("me", MP),
        eqid("ze", ZR),
        ("pl", "ply1remlem", "p be k x m a ge oe nz cr c me d ze",
         f"|- ( ph -> ( {XS} e. {MP} /\\ ( D ` {XS} ) = 1 /\\ "
         f"( `' ( ( eval1 ` R ) ` {XS} ) \" {{ {ZR} }} ) = {{ N }} ) )"),
        ("gm", "simp1d", "pl"),
        ("li", "mon1pldg", "d o me",
         f"|- ( {XS} e. {MP} -> {ldg(XS)} = .1. )"),
        ("qed", "syl", "gm li"),
    ],
)

FC = "( F .- ( A ` C ) )"
deg1subc = dict(
    label="deg1subc", lean="Polynomial.degree__sub__C", module=OPS,
    text="Subtracting a constant from a polynomial of positive degree does "
    "not change the degree.  Compare ~ deg1addc .",
    hyps=[HP, HD, ("r", "|- ( ph -> R e. Ring )"), HB,
          ("m", "|- .- = ( -g ` P )"), HK, HA,
          ("f", "|- ( ph -> F e. B )"), ("c", "|- ( ph -> C e. K )"),
          ("l", "|- ( ph -> 0 < ( D ` F ) )")],
    concl=f"|- ( ph -> ( D ` {FC} ) = ( D ` F ) )",
    steps=[
        ("abi", "ply1sclcl", "p a k b",
         "|- ( ( R e. Ring /\\ C e. K ) -> ( A ` C ) e. B )"),
        ("ab", "syl2anc", "r c abi"),
        ("sli", "deg1sclle", "d p k a",
         "|- ( ( R e. Ring /\\ C e. K ) -> ( D ` ( A ` C ) ) <_ 0 )"),
        ("sl", "syl2anc", "r c sli"),
        ("axi", "deg1xrcl", "d p b",
         "|- ( ( A ` C ) e. B -> ( D ` ( A ` C ) ) e. RR* )"),
        ("ax", "syl", "ab axi"),
        ("fxi", "deg1xrcl", "d p b", "|- ( F e. B -> ( D ` F ) e. RR* )"),
        ("fx", "syl", "f fxi"),
        ("z", "0xr", ""),
        ("za", "a1i", "z", "|- ( ph -> 0 e. RR* )"),
        ("lt", "xrlelttrd", "ax za fx sl l"),
        ("qed", "deg1sub", "p d r b m f ab lt"),
    ],
)

P3 = "( R e. Ring /\\ C e. K /\\ N e. NN0 )"
CX = "( ( A ` C ) .xb X )"
coe1sclmulvr1 = dict(
    label="coe1sclmulvr1", lean="Polynomial.coeff__C__mul__X", module=COEFF,
    text="The coefficients of a constant times the variable.  Compare "
    "~ coe1sclmulfv and ~ coe1vr1fv .",
    hyps=[HP, HX, HA, HK, HT, HZ],
    concl=f"|- ( {P3} -> ( ( coe1 ` {CX} ) ` N ) = if ( N = 1 , C , .0. ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {P3} -> R e. Ring )"),
        ("c", "simp2", "", f"|- ( {P3} -> C e. K )"),
        ("nn", "simp3", "", f"|- ( {P3} -> N e. NN0 )"),
        eqid("be", UB),
        eqid("te", "( .r ` R )"),
        eqid("ue", OR),
        ("xbi", "vr1cl", "x p be", f"|- ( R e. Ring -> X e. {UB} )"),
        ("xb", "syl", "r xbi"),
        ("cx", "jca", "c xb", f"|- ( {P3} -> ( C e. K /\\ X e. {UB} ) )"),
        ("cmi", "coe1sclmulfv", "p be k a t te",
         f"|- ( ( R e. Ring /\\ ( C e. K /\\ X e. {UB} ) /\\ N e. NN0 ) -> "
         f"( ( coe1 ` {CX} ) ` N ) = "
         "( C ( .r ` R ) ( ( coe1 ` X ) ` N ) ) )"),
        ("cm", "syl3anc", "r cx nn cmi"),
        ("vi", "coe1vr1fv", "p x z ue",
         f"|- ( ( R e. Ring /\\ N e. NN0 ) -> ( ( coe1 ` X ) ` N ) = "
         f"if ( N = 1 , {OR} , .0. ) )"),
        ("v", "syl2anc", "r nn vi"),
        ("o2", "oveq2d", "v",
         f"|- ( {P3} -> ( C ( .r ` R ) ( ( coe1 ` X ) ` N ) ) = "
         f"( C ( .r ` R ) if ( N = 1 , {OR} , .0. ) ) )"),
        ("oi", "ovif2", "",
         f"|- ( C ( .r ` R ) if ( N = 1 , {OR} , .0. ) ) = "
         f"if ( N = 1 , ( C ( .r ` R ) {OR} ) , ( C ( .r ` R ) .0. ) )"),
        ("rid", "ringridm", "k te ue",
         f"|- ( ( R e. Ring /\\ C e. K ) -> ( C ( .r ` R ) {OR} ) = C )"),
        ("ri", "syl2anc", "r c rid"),
        ("rzi", "ringrz", "k te z",
         "|- ( ( R e. Ring /\\ C e. K ) -> ( C ( .r ` R ) .0. ) = .0. )"),
        ("rz", "syl2anc", "r c rzi"),
        ("i2", "ifeq12d", "ri rz",
         f"|- ( {P3} -> if ( N = 1 , ( C ( .r ` R ) {OR} ) , "
         "( C ( .r ` R ) .0. ) ) = if ( N = 1 , C , .0. ) )"),
        ("e1", "eqtrd", "cm o2"),
        ("e2", "eqtrdi", "e1 oi"),
        ("qed", "eqtrd", "e2 i2"),
    ],
)

PZ = "( R e. Ring /\\ C e. K /\\ C =/= .0. )"
deg1sclmulvr1 = dict(
    label="deg1sclmulvr1", lean="Polynomial.degree__C__mul__X", module=DDEFS,
    text="A nonzero constant times the variable has degree one.  Compare "
    "~ deg1mulvr1 .",
    hyps=[HD, HP, HK, HA, HT, HX, HZ],
    concl=f"|- ( {PZ} -> ( D ` {CX} ) = 1 )",
    steps=[
        ("r", "simp1", "", f"|- ( {PZ} -> R e. Ring )"),
        ("c", "simp2", "", f"|- ( {PZ} -> C e. K )"),
        ("cz", "simp3", "", f"|- ( {PZ} -> C =/= .0. )"),
        ("ebi", "eldifsn", "",
         "|- ( C e. ( K \\ { .0. } ) <-> ( C e. K /\\ C =/= .0. ) )"),
        ("cd", "sylanbrc", "c cz ebi"),
        ("nzi", "ringelnzr", "z k",
         "|- ( ( R e. Ring /\\ C e. ( K \\ { .0. } ) ) -> R e. NzRing )"),
        ("nz", "syl2anc", "r cd nzi"),
        eqid("be", UB),
        eqid("zp", ZP),
        ("abi", "ply1sclcl", "p a k be",
         f"|- ( ( R e. Ring /\\ C e. K ) -> ( A ` C ) e. {UB} )"),
        ("ab", "syl2anc", "r c abi"),
        ("az", "ply1scln0", "p a z zp k",
         f"|- ( {PZ} -> ( A ` C ) =/= {ZP} )"),
        ("dm", "deg1mulvr1", "d p be t zp x nz ab az"),
        ("ds", "deg1scl", "d p k a z", f"|- ( {PZ} -> ( D ` ( A ` C ) ) = 0 )"),
        ("o1", "oveq1d", "ds",
         f"|- ( {PZ} -> ( ( D ` ( A ` C ) ) + 1 ) = ( 0 + 1 ) )"),
        ("p1", "0p1e1", ""),
        ("e1", "eqtrd", "dm o1"),
        ("qed", "eqtrdi", "e1 p1"),
    ],
)

ldg1sclmulvr1 = dict(
    label="ldg1sclmulvr1", lean="Polynomial.leadingCoeff__C__mul__X",
    module=DDEFS,
    text="The leading coefficient of a nonzero constant times the variable "
    "is the constant.  Compare ~ deg1sclmulvr1 .",
    hyps=[HD, HP, HK, HA, HT, HX, HZ],
    concl=f"|- ( {PZ} -> {ldg(CX)} = C )",
    steps=[
        ("dg", "deg1sclmulvr1", "d p k a t x z",
         f"|- ( {PZ} -> ( D ` {CX} ) = 1 )"),
        ("f", "fveq2d", "dg",
         f"|- ( {PZ} -> {ldg(CX)} = ( ( coe1 ` {CX} ) ` 1 ) )"),
        ("r", "simp1", "", f"|- ( {PZ} -> R e. Ring )"),
        ("c", "simp2", "", f"|- ( {PZ} -> C e. K )"),
        ("w", "1nn0", ""),
        ("wa", "a1i", "w", f"|- ( {PZ} -> 1 e. NN0 )"),
        ("cfi", "coe1sclmulvr1", "p x a k t z",
         "|- ( ( R e. Ring /\\ C e. K /\\ 1 e. NN0 ) -> "
         f"( ( coe1 ` {CX} ) ` 1 ) = if ( 1 = 1 , C , .0. ) )"),
        ("cf", "syl3anc", "r c wa cfi"),
        ("e", "eqid", "", "|- 1 = 1"),
        ("iti", "iftrue", "", "|- ( 1 = 1 -> if ( 1 = 1 , C , .0. ) = C )"),
        ("it", "ax-mp", "e iti"),
        ("e1", "eqtrdi", "cf it"),
        ("qed", "eqtrd", "f e1"),
    ],
)

PA = "( R e. NzRing /\\ F e. NN /\\ C e. K )"
GA = "( ( F .^ X ) .+ ( A ` C ) )"


def pwsteps():
    """Returns common steps: the power is monic of positive degree F."""
    return [
        ("nz", "simp1", "", f"|- ( {PA} -> R e. NzRing )"),
        ("fn", "simp2", "", f"|- ( {PA} -> F e. NN )"),
        ("c", "simp3", "", f"|- ( {PA} -> C e. K )"),
        ("rri", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("rr", "syl", "nz rri"),
        ("fn0", "nnnn0d", "fn"),
        eqid("de", "( deg1 ` R )"),
        eqid("be", UB),
        eqid("mp", MP),
        ("mi", "vr1pwmon1p", "p x n e mp",
         f"|- ( ( R e. NzRing /\\ F e. NN0 ) -> {FX} e. {MP} )"),
        ("mo", "syl2anc", "nz fn0 mi"),
        ("pwi", "deg1pw", "de p x n e",
         f"|- ( ( R e. NzRing /\\ F e. NN0 ) -> "
         f"( ( deg1 ` R ) ` {FX} ) = F )"),
        ("pw", "syl2anc", "nz fn0 pwi"),
        ("gt", "nngt0d", "fn"),
        ("gt2", "breqtrrd", "gt pw"),
    ]


mon1ppwaddc = dict(
    label="mon1ppwaddc", lean="Polynomial.monic__X__pow__add__C",
    module=MONIC,
    text="A positive power of the variable plus a constant is monic, over a "
    "nonzero ring.  Compare ~ mon1pxaddc .",
    hyps=[HP, HX, HN, HE, HK, HA, HQ, HM],
    concl=f"|- ( {PA} -> {GA} e. M )",
    steps=pwsteps() + [
        ("abi", "ply1sclcl", "p a k be",
         f"|- ( ( R e. Ring /\\ C e. K ) -> ( A ` C ) e. {UB} )"),
        ("ab", "syl2anc", "rr c abi"),
        ("sli", "deg1sclle", "de p k a",
         "|- ( ( R e. Ring /\\ C e. K ) -> "
         "( ( deg1 ` R ) ` ( A ` C ) ) <_ 0 )"),
        ("sl", "syl2anc", "rr c sli"),
        ("axi", "deg1xrcl", "de p be",
         f"|- ( ( A ` C ) e. {UB} -> ( ( deg1 ` R ) ` ( A ` C ) ) e. RR* )"),
        ("ax", "syl", "ab axi"),
        ("fr", "nnred", "fn"),
        ("fxr", "rexrd", "fr"),
        ("px", "eqeltrd", "pw fxr"),
        ("z", "0xr", ""),
        ("za", "a1i", "z", f"|- ( {PA} -> 0 e. RR* )"),
        ("lt", "xrlelttrd", "ax za px sl gt2"),
        ("ad", "mon1paddl", "p de rr be q mp mo ab lt",
         f"|- ( {PA} -> {GA} e. {MP} )"),
        ("qed", "eleqtrrdi", "ad m"),
    ],
)

deg1pwaddc = dict(
    label="deg1pwaddc", lean="Polynomial.degree__X__pow__add__C", module=OPS,
    text="A positive power of the variable plus a constant has degree equal "
    "to the exponent, over a nonzero ring.  Compare ~ deg1xaddc .",
    hyps=[HD, HP, HX, HN, HE, HK, HA, HQ],
    concl=f"|- ( {PA} -> ( D ` {GA} ) = F )",
    steps=pwsteps() + [
        ("pbi", "mon1pcl", "p be mp", f"|- ( {FX} e. {MP} -> {FX} e. {UB} )"),
        ("pb", "syl", "mo pbi"),
        ("ad", "deg1addc", "p de rr be q k a pb c gt2",
         f"|- ( {PA} -> ( ( deg1 ` R ) ` {GA} ) = ( ( deg1 ` R ) ` {FX} ) )"),
        ("e1", "eqtrd", "ad pw"),
        ("dd", "fveq1i", "d", f"|- ( D ` {GA} ) = ( ( deg1 ` R ) ` {GA} )"),
        ("qed", "eqtrid", "dd e1"),
    ],
)

deg1pwaddcldg = dict(
    label="deg1pwaddcldg", lean="Polynomial.leadingCoeff__X__pow__add__C",
    module=OPS,
    text="The leading coefficient of a positive power of the variable plus "
    "a constant is one, over a nonzero ring.  Compare ~ mon1ppwaddc .",
    hyps=[HD, HP, HX, HN, HE, HK, HA, HQ, HO],
    concl=f"|- ( {PA} -> {ldg(GA)} = .1. )",
    steps=[
        eqid("me", MP),
        ("mi", "mon1ppwaddc", "p x n e k a q me",
         f"|- ( {PA} -> {GA} e. {MP} )"),
        ("li", "mon1pldg", "d o me",
         f"|- ( {GA} e. {MP} -> {ldg(GA)} = .1. )"),
        ("qed", "syl", "mi li"),
    ],
)

ALL = [deg1scllt, deg1pwldg, deg1xaddcldg, deg1xsubcldg, deg1subc,
       coe1sclmulvr1, deg1sclmulvr1, ldg1sclmulvr1, mon1ppwaddc, deg1pwaddc,
       deg1pwaddcldg]
