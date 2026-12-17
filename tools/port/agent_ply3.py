"""Univariate polynomials, third pass: coefficients of constants and of
the variable, degree bounds, leading coefficients, monic sums, quotients
and remainders by one and by themselves, and evaluation, from Mathlib."""
AUTHOR = "opus"
BASIC = "Mathlib.Algebra.Polynomial.Basic"
DDEFS = "Mathlib.Algebra.Polynomial.Degree.Defs"
OPS = "Mathlib.Algebra.Polynomial.Degree.Operations"
MONIC = "Mathlib.Algebra.Polynomial.Monic"
DIV = "Mathlib.Algebra.Polynomial.Div"
EDEFS = "Mathlib.Algebra.Polynomial.Eval.Defs"

HD = ("d", "|- D = ( deg1 ` R )")
HP = ("p", "|- P = ( Poly1 ` R )")
HB = ("b", "|- B = ( Base ` P )")
HK = ("k", "|- K = ( Base ` R )")
HA = ("a", "|- A = ( algSc ` P )")
HX = ("x", "|- X = ( var1 ` R )")
HN = ("n", "|- N = ( mulGrp ` P )")
HE = ("e", "|- .^ = ( .g ` N )")
UB = "( Base ` P )"
OR = "( 1r ` R )"
ZR = "( 0g ` R )"
ZP = "( 0g ` P )"
MG = "( mulGrp ` P )"
GM = "( .g ` ( mulGrp ` P ) )"
MP = "( Monic1p ` R )"
UC = "( Unic1p ` R )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def degx(p, ant, nz, rr, d="D"):
    """Returns steps ending in {p}dx, that the variable has degree one.

    The steps nz and rr give ( ant -> R e. NzRing ) and ( ant -> R e. Ring ).
    """
    x1 = f"( 1 {GM} X )"
    return [
        eqid(f"{p}mg", MG),
        eqid(f"{p}ge", GM),
        eqid(f"{p}be", UB),
        eqid(f"{p}bm", f"( Base ` {MG} )"),
        (f"{p}o", "1nn0", ""),
        (f"{p}oa", "a1i", f"{p}o", f"|- ( {ant} -> 1 e. NN0 )"),
        (f"{p}pwi", "deg1pw", f"d p x {p}mg {p}ge",
         f"|- ( ( R e. NzRing /\\ 1 e. NN0 ) -> ( {d} ` {x1} ) = 1 )"),
        (f"{p}pw", "syl2anc", f"{nz} {p}oa {p}pwi"),
        (f"{p}xbi", "vr1cl", f"x p {p}be",
         f"|- ( R e. Ring -> X e. {UB} )"),
        (f"{p}xb", "syl", f"{rr} {p}xbi"),
        (f"{p}mb", "mgpbas", f"{p}mg {p}be",
         f"|- {UB} = ( Base ` {MG} )"),
        (f"{p}xm", "eleqtrdi", f"{p}xb {p}mb"),
        (f"{p}m1i", "mulg1", f"{p}bm {p}ge",
         f"|- ( X e. ( Base ` {MG} ) -> "
         f"{x1} = X )"),
        (f"{p}m1", "syl", f"{p}xm {p}m1i"),
        (f"{p}f", "fveq2d", f"{p}m1",
         f"|- ( {ant} -> ( {d} ` {x1} ) = ( {d} ` X ) )"),
        (f"{p}dx", "eqtr3d", f"{p}f {p}pw"),
    ]


PS = "( R e. Ring /\\ X e. K /\\ N e. NN0 )"
coe1sclp1 = dict(
    label="coe1sclp1", lean="Polynomial.coeff__C__succ", module=BASIC,
    text="The coefficients of a constant polynomial at positive degrees "
    "are zero.  Compare ~ coe1sclfv .",
    hyps=[HP, HA, HK, ("z", "|- .0. = ( 0g ` R )")],
    concl=f"|- ( {PS} -> ( ( coe1 ` ( A ` X ) ) ` ( N + 1 ) ) = .0. )",
    steps=[
        ("r", "simp1", "", f"|- ( {PS} -> R e. Ring )"),
        ("xk", "simp2", "", f"|- ( {PS} -> X e. K )"),
        ("nn", "simp3", "", f"|- ( {PS} -> N e. NN0 )"),
        ("n1i", "nn0p1nn", "", "|- ( N e. NN0 -> ( N + 1 ) e. NN )"),
        ("n1", "syl", "nn n1i"),
        ("nzi", "nnne0", "", "|- ( ( N + 1 ) e. NN -> ( N + 1 ) =/= 0 )"),
        ("nz", "syl", "n1 nzi"),
        ("npi", "nnnn0", "", "|- ( ( N + 1 ) e. NN -> ( N + 1 ) e. NN0 )"),
        ("np", "syl", "n1 npi"),
        ("cfi", "coe1sclfv", "p a k z",
         "|- ( ( R e. Ring /\\ X e. K /\\ ( N + 1 ) e. NN0 ) -> "
         "( ( coe1 ` ( A ` X ) ) ` ( N + 1 ) ) = "
         "if ( ( N + 1 ) = 0 , X , .0. ) )"),
        ("cf", "syl3anc", "r xk np cfi"),
        ("ifi", "ifnefalse", "",
         "|- ( ( N + 1 ) =/= 0 -> if ( ( N + 1 ) = 0 , X , .0. ) = .0. )"),
        ("if", "syl", "nz ifi"),
        ("qed", "eqtrd", "cf if"),
    ],
)

PV = "( R e. Ring /\\ N e. NN0 /\\ N =/= 1 )"
coe1vr1ne1 = dict(
    label="coe1vr1ne1", lean="Polynomial.coeff__X__of__ne__one", module=BASIC,
    text="The coefficients of the variable at degrees other than one are "
    "zero.  Compare ~ coe1vr1fv .",
    hyps=[HP, HX, ("z", "|- .0. = ( 0g ` R )")],
    concl=f"|- ( {PV} -> ( ( coe1 ` X ) ` N ) = .0. )",
    steps=[
        eqid("ue", OR),
        ("r", "simp1", "", f"|- ( {PV} -> R e. Ring )"),
        ("nn", "simp2", "", f"|- ( {PV} -> N e. NN0 )"),
        ("ne", "simp3", "", f"|- ( {PV} -> N =/= 1 )"),
        ("cfi", "coe1vr1fv", "p x z ue",
         f"|- ( ( R e. Ring /\\ N e. NN0 ) -> ( ( coe1 ` X ) ` N ) = "
         f"if ( N = 1 , {OR} , .0. ) )"),
        ("cf", "syl2anc", "r nn cfi"),
        ("ifi", "ifnefalse", "",
         f"|- ( N =/= 1 -> if ( N = 1 , {OR} , .0. ) = .0. )"),
        ("if", "syl", "ne ifi"),
        ("qed", "eqtrd", "cf if"),
    ],
)

X1 = f"( 1 {GM} X )"
deg1vr1le = dict(
    label="deg1vr1le", lean="Polynomial.degree__X__le", module=DDEFS,
    text="The variable has degree at most one, over any ring.  Compare "
    "~ deg1pwle .",
    hyps=[HD, HP, HX],
    concl="|- ( R e. Ring -> ( D ` X ) <_ 1 )",
    steps=[
        eqid("mg", MG),
        eqid("ge", GM),
        eqid("be", UB),
        eqid("bm", f"( Base ` {MG} )"),
        ("pwi", "deg1pwle", "d p x mg ge",
         f"|- ( ( R e. Ring /\\ 1 e. NN0 ) -> ( D ` {X1} ) <_ 1 )"),
        ("o", "1nn0", ""),
        ("oa", "a1i", "o", "|- ( R e. Ring -> 1 e. NN0 )"),
        ("pw", "mpdan", "oa pwi"),
        ("xb", "vr1cl", "x p be", f"|- ( R e. Ring -> X e. {UB} )"),
        ("mb", "mgpbas", "mg be", f"|- {UB} = ( Base ` {MG} )"),
        ("xm", "eleqtrdi", "xb mb"),
        ("m1i", "mulg1", "bm ge",
         f"|- ( X e. ( Base ` {MG} ) -> {X1} = X )"),
        ("m1", "syl", "xm m1i"),
        ("f", "fveq2d", "m1",
         f"|- ( R e. Ring -> ( D ` {X1} ) = ( D ` X ) )"),
        ("qed", "eqbrtrrd", "f pw"),
    ],
)

S1 = f"( ( algSc ` P ) ` {OR} )"
deg1idle = dict(
    label="deg1idle", lean="Polynomial.degree__one__le", module=DDEFS,
    text="The unit polynomial has degree at most zero, over any ring.  "
    "Compare ~ mon1pid .",
    hyps=[HD, HP, ("o", "|- .1. = ( 1r ` P )")],
    concl="|- ( R e. Ring -> ( D ` .1. ) <_ 0 )",
    steps=[
        eqid("ke", "( Base ` R )"),
        eqid("ae", "( algSc ` P )"),
        eqid("ue", OR),
        ("rc", "ringidcl", "ke ue",
         f"|- ( R e. Ring -> {OR} e. ( Base ` R ) )"),
        ("sli", "deg1sclle", "d p ke ae",
         f"|- ( ( R e. Ring /\\ {OR} e. ( Base ` R ) ) -> "
         f"( D ` {S1} ) <_ 0 )"),
        ("sl", "mpdan", "rc sli"),
        ("s1", "ply1scl1", "p ae ue o", f"|- ( R e. Ring -> {S1} = .1. )"),
        ("f", "fveq2d", "s1",
         f"|- ( R e. Ring -> ( D ` {S1} ) = ( D ` .1. ) )"),
        ("qed", "eqbrtrrd", "f sl"),
    ],
)


PT = "( R e. Ring /\\ ( C e. K /\\ C =/= .0. ) /\\ F e. NN0 )"
TM = "( C .x. ( F .^ X ) )"
deg1tmldg = dict(
    label="deg1tmldg", lean="Polynomial.leadingCoeff__C__mul__X__pow",
    module=DDEFS,
    text="The leading coefficient of a nonzero term is its coefficient.  "
    "Compare ~ deg1tm and ~ coe1tmfv1 .",
    hyps=[HD, HK, HP, HX, ("m", "|- .x. = ( .s ` P )"), HN, HE,
          ("z", "|- .0. = ( 0g ` R )")],
    concl=f"|- ( {PT} -> ( ( coe1 ` {TM} ) ` ( D ` {TM} ) ) = C )",
    steps=[
        ("dg", "deg1tm", "d k p x m n e z",
         f"|- ( {PT} -> ( D ` {TM} ) = F )"),
        ("f", "fveq2d", "dg",
         f"|- ( {PT} -> ( ( coe1 ` {TM} ) ` ( D ` {TM} ) ) = "
         f"( ( coe1 ` {TM} ) ` F ) )"),
        ("r", "simp1", "", f"|- ( {PT} -> R e. Ring )"),
        ("c", "simp2l", "", f"|- ( {PT} -> C e. K )"),
        ("fn", "simp3", "", f"|- ( {PT} -> F e. NN0 )"),
        ("ci", "coe1tmfv1", "z k p x m n e",
         f"|- ( ( R e. Ring /\\ C e. K /\\ F e. NN0 ) -> "
         f"( ( coe1 ` {TM} ) ` F ) = C )"),
        ("cv", "syl3anc", "r c fn ci"),
        ("qed", "eqtrd", "f cv"),
    ],
)


PG = "( R e. Ring /\\ F e. B /\\ F =/= .0. )"
IF = "( I ` F )"
LF = "( ( coe1 ` F ) ` ( D ` F ) )"
deg1negldg = dict(
    label="deg1negldg", lean="Polynomial.leadingCoeff__neg", module=DDEFS,
    text="The leading coefficient of the negative of a nonzero polynomial "
    "is the negative of its leading coefficient.  Compare ~ deg1invg .",
    hyps=[HP, HD, HB, ("i", "|- I = ( invg ` P )"),
          ("n", "|- N = ( invg ` R )"), ("z", "|- .0. = ( 0g ` P )")],
    concl=f"|- ( {PG} -> ( ( coe1 ` {IF} ) ` ( D ` {IF} ) ) = "
    f"( N ` {LF} ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {PG} -> R e. Ring )"),
        ("f", "simp2", "", f"|- ( {PG} -> F e. B )"),
        ("dg", "deg1invg", "p d r b i f",
         f"|- ( {PG} -> ( D ` {IF} ) = ( D ` F ) )"),
        ("fv", "fveq2d", "dg",
         f"|- ( {PG} -> ( ( coe1 ` {IF} ) ` ( D ` {IF} ) ) = "
         f"( ( coe1 ` {IF} ) ` ( D ` F ) ) )"),
        ("dn", "deg1nn0cl", "d p z b",
         f"|- ( {PG} -> ( D ` F ) e. NN0 )"),
        ("rf", "3simpa", "",
         f"|- ( {PG} -> ( R e. Ring /\\ F e. B ) )"),
        ("cni", "coe1negfv", "p b i n",
         "|- ( ( ( R e. Ring /\\ F e. B ) /\\ ( D ` F ) e. NN0 ) -> "
         f"( ( coe1 ` {IF} ) ` ( D ` F ) ) = ( N ` {LF} ) )"),
        ("cn", "syl2anc", "rf dn cni"),
        ("qed", "eqtrd", "fv cn"),
    ],
)

FG = "( F .+ G )"
LG = "( ( coe1 ` G ) ` ( D ` G ) )"
HQ = ("q", "|- .+ = ( +g ` P )")
HR = ("r", "|- ( ph -> R e. Ring )")
HF = ("f", "|- ( ph -> F e. B )")
HG = ("g", "|- ( ph -> G e. B )")
deg1addrldg = dict(
    label="deg1addrldg", lean="Polynomial.leadingCoeff__add__of__degree__lt",
    module=OPS,
    text="Adding a polynomial of smaller degree does not change the leading "
    "coefficient.  Compare ~ deg1addr .",
    hyps=[HP, HD, HR, HB, HQ, HF, HG,
          ("l", "|- ( ph -> ( D ` F ) < ( D ` G ) )")],
    concl=f"|- ( ph -> ( ( coe1 ` {FG} ) ` ( D ` {FG} ) ) = {LG} )",
    steps=[
        eqid("ke", "( Base ` R )"),
        eqid("pe", "( +g ` R )"),
        eqid("ze", ZR),
        eqid("cf", "( coe1 ` F )"),
        eqid("cg", "( coe1 ` G )"),
        ("dg", "deg1addr", "p d r b q f g l"),
        ("fv", "fveq2d", "dg",
         f"|- ( ph -> ( ( coe1 ` {FG} ) ` ( D ` {FG} ) ) = "
         f"( ( coe1 ` {FG} ) ` ( D ` G ) ) )"),
        # The degree of G is a natural number.
        ("fxi", "deg1xrcl", "d p b", "|- ( F e. B -> ( D ` F ) e. RR* )"),
        ("fx", "syl", "f fxi"),
        ("gxi", "deg1xrcl", "d p b", "|- ( G e. B -> ( D ` G ) e. RR* )"),
        ("gx", "syl", "g gxi"),
        ("mx", "mnfxr", ""),
        ("mxa", "a1i", "mx", "|- ( ph -> -oo e. RR* )"),
        ("mli", "mnfle", "", "|- ( ( D ` F ) e. RR* -> -oo <_ ( D ` F ) )"),
        ("ml", "syl", "fx mli"),
        ("mg", "xrlelttrd", "mxa fx gx ml l"),
        ("ne", "xrltne", "",
         "|- ( ( -oo e. RR* /\\ ( D ` G ) e. RR* /\\ -oo < ( D ` G ) ) "
         "-> ( D ` G ) =/= -oo )"),
        ("nm", "syl3anc", "mxa gx mg ne"),
        ("gci", "deg1cl", "d p b",
         "|- ( G e. B -> ( D ` G ) e. ( NN0 u. { -oo } ) )"),
        ("gc", "syl", "g gci"),
        ("eui", "elunsn", "",
         "|- ( ( D ` G ) e. RR* -> ( ( D ` G ) e. ( NN0 u. { -oo } ) <-> "
         "( ( D ` G ) e. NN0 \\/ ( D ` G ) = -oo ) ) )"),
        ("eu", "syl", "gx eui"),
        ("or", "mpbid", "gc eu"),
        ("gn", "ord", "or",
         "|- ( ph -> ( -. ( D ` G ) e. NN0 -> ( D ` G ) = -oo ) )"),
        ("gn2", "necon1ad", "gn",
         "|- ( ph -> ( ( D ` G ) =/= -oo -> ( D ` G ) e. NN0 ) )"),
        ("gnn", "mpd", "nm gn2"),
        # Coefficients of the sum at that degree.
        ("cai", "coe1addfv", "p b q pe",
         f"|- ( ( ( R e. Ring /\\ F e. B /\\ G e. B ) /\\ "
         f"( D ` G ) e. NN0 ) -> ( ( coe1 ` {FG} ) ` ( D ` G ) ) = "
         f"( ( ( coe1 ` F ) ` ( D ` G ) ) ( +g ` R ) {LG} ) )"),
        ("rfg", "3jca", "r f g",
         "|- ( ph -> ( R e. Ring /\\ F e. B /\\ G e. B ) )"),
        ("ca", "syl2anc", "rfg gnn cai"),
        ("lzi", "deg1lt", "d p b ze cf",
         "|- ( ( F e. B /\\ ( D ` G ) e. NN0 /\\ ( D ` F ) < ( D ` G ) ) "
         f"-> ( ( coe1 ` F ) ` ( D ` G ) ) = {ZR} )"),
        ("lz", "syl3anc", "f gnn l lzi"),
        ("o1", "oveq1d", "lz",
         f"|- ( ph -> ( ( ( coe1 ` F ) ` ( D ` G ) ) ( +g ` R ) {LG} ) = "
         f"( {ZR} ( +g ` R ) {LG} ) )"),
        ("rgi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("rg", "syl", "r rgi"),
        ("lki", "coe1fvalcl", "cg b p ke",
         f"|- ( ( G e. B /\\ ( D ` G ) e. NN0 ) -> {LG} e. ( Base ` R ) )"),
        ("lk", "syl2anc", "g gnn lki"),
        ("idi", "grplid", "ke pe ze",
         f"|- ( ( R e. Grp /\\ {LG} e. ( Base ` R ) ) -> "
         f"( {ZR} ( +g ` R ) {LG} ) = {LG} )"),
        ("id", "syl2anc", "rg lk idi"),
        ("e1", "eqtrd", "ca o1"),
        ("e2", "eqtrd", "e1 id"),
        ("qed", "eqtrd", "fv e2"),
    ],
)

GF = "( G .+ F )"
deg1addldg = dict(
    label="deg1addldg",
    lean="Polynomial.leadingCoeff__add__of__degree__lt'", module=OPS,
    text="Adding a polynomial of smaller degree on the right does not "
    "change the leading coefficient.  Compare ~ deg1add .",
    hyps=[HP, HD, HR, HB, HQ, HF, HG,
          ("l", "|- ( ph -> ( D ` G ) < ( D ` F ) )")],
    concl=f"|- ( ph -> ( ( coe1 ` {FG} ) ` ( D ` {FG} ) ) = {LF} )",
    steps=[
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "r pri"),
        ("cmi", "ringcom", "b q",
         f"|- ( ( P e. Ring /\\ G e. B /\\ F e. B ) -> {GF} = {FG} )"),
        ("cm", "syl3anc", "pr g f cmi"),
        ("ld", "deg1addrldg", "p d r b q g f l",
         f"|- ( ph -> ( ( coe1 ` {GF} ) ` ( D ` {GF} ) ) = {LF} )"),
        ("c1", "fveq2d", "cm",
         f"|- ( ph -> ( coe1 ` {GF} ) = ( coe1 ` {FG} ) )"),
        ("d1", "fveq2d", "cm",
         f"|- ( ph -> ( D ` {GF} ) = ( D ` {FG} ) )"),
        ("e1", "fveq12d", "c1 d1",
         f"|- ( ph -> ( ( coe1 ` {GF} ) ` ( D ` {GF} ) ) = "
         f"( ( coe1 ` {FG} ) ` ( D ` {FG} ) ) )"),
        ("qed", "eqtr3d", "e1 ld"),
    ],
)

HM = ("m", "|- M = ( Monic1p ` R )")
mon1paddr = dict(
    label="mon1paddr", lean="Polynomial.Monic.add__of__right", module=MONIC,
    text="Adding a polynomial of smaller degree to a monic polynomial gives "
    "a monic polynomial.  Compare ~ deg1addrldg .",
    hyps=[HP, HD, HR, HB, HQ, HM, HF,
          ("g", "|- ( ph -> G e. M )"),
          ("l", "|- ( ph -> ( D ` F ) < ( D ` G ) )")],
    concl=f"|- ( ph -> {FG} e. M )",
    steps=[
        eqid("ze", ZP),
        eqid("ue", OR),
        ("gbi", "mon1pcl", "p b m", "|- ( G e. M -> G e. B )"),
        ("gb", "syl", "g gbi"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "r pri"),
        ("abi", "ringacl", "b q",
         f"|- ( ( P e. Ring /\\ F e. B /\\ G e. B ) -> {FG} e. B )"),
        ("ab", "syl3anc", "pr f gb abi"),
        ("dg", "deg1addr", "p d r b q f gb l"),
        ("gzi", "mon1pn0", "p ze m", f"|- ( G e. M -> G =/= {ZP} )"),
        ("gz", "syl", "g gzi"),
        ("gni", "deg1nn0cl", "d p ze b",
         f"|- ( ( R e. Ring /\\ G e. B /\\ G =/= {ZP} ) -> "
         "( D ` G ) e. NN0 )"),
        ("gn", "syl3anc", "r gb gz gni"),
        ("sn", "eqeltrd", "dg gn"),
        ("nbi", "deg1nn0clb", "d p ze b",
         f"|- ( ( R e. Ring /\\ {FG} e. B ) -> ( {FG} =/= {ZP} <-> "
         f"( D ` {FG} ) e. NN0 ) )"),
        ("nb", "syl2anc", "r ab nbi"),
        ("sz", "mpbird", "sn nb"),
        ("ld", "deg1addrldg", "p d r b q f gb l"),
        ("l1i", "mon1pldg", "d ue m", f"|- ( G e. M -> {LG} = {OR} )"),
        ("l1", "syl", "g l1i"),
        ("sl", "eqtrd", "ld l1"),
        ("im", "ismon1p", "p b ze d m ue",
         f"|- ( {FG} e. M <-> ( {FG} e. B /\\ {FG} =/= {ZP} /\\ "
         f"( ( coe1 ` {FG} ) ` ( D ` {FG} ) ) = {OR} ) )"),
        ("qed", "syl3anbrc", "ab sz sl im"),
    ],
)

mon1paddl = dict(
    label="mon1paddl", lean="Polynomial.Monic.add__of__left", module=MONIC,
    text="Adding a polynomial of smaller degree on the right of a monic "
    "polynomial gives a monic polynomial.  Compare ~ mon1paddr .",
    hyps=[HP, HD, HR, HB, HQ, HM, ("f", "|- ( ph -> F e. M )"), HG,
          ("l", "|- ( ph -> ( D ` G ) < ( D ` F ) )")],
    concl=f"|- ( ph -> {FG} e. M )",
    steps=[
        ("fbi", "mon1pcl", "p b m", "|- ( F e. M -> F e. B )"),
        ("fb", "syl", "f fbi"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "r pri"),
        ("cmi", "ringcom", "b q",
         f"|- ( ( P e. Ring /\\ G e. B /\\ F e. B ) -> {GF} = {FG} )"),
        ("cm", "syl3anc", "pr g fb cmi"),
        ("ad", "mon1paddr", "p d r b q m g f l",
         f"|- ( ph -> {GF} e. M )"),
        ("qed", "eqeltrrd", "cm ad"),
    ],
)

FM = "( F .xb G )"
deg1mulldg = dict(
    label="deg1mulldg", lean="Polynomial.leadingCoeff__mul", module=OPS,
    text="Over a domain, the leading coefficient of a product of nonzero "
    "polynomials is the product of their leading coefficients.  Compare "
    "~ deg1mul and ~ coe1mul4 .",
    hyps=[HP, ("t", "|- .xb = ( .r ` P )"), ("u", "|- .x. = ( .r ` R )"),
          HB, HD, ("z", "|- .0. = ( 0g ` P )"),
          ("dm", "|- ( ph -> R e. Domn )"),
          ("f1", "|- ( ph -> F e. B )"), ("f2", "|- ( ph -> F =/= .0. )"),
          ("g1", "|- ( ph -> G e. B )"), ("g2", "|- ( ph -> G =/= .0. )")],
    concl=f"|- ( ph -> ( ( coe1 ` {FM} ) ` ( D ` {FM} ) ) = "
    f"( {LF} .x. {LG} ) )",
    steps=[
        ("dg", "deg1mul", "d p b t z dm f1 f2 g1 g2"),
        ("fv", "fveq2d", "dg",
         f"|- ( ph -> ( ( coe1 ` {FM} ) ` ( D ` {FM} ) ) = "
         f"( ( coe1 ` {FM} ) ` ( ( D ` F ) + ( D ` G ) ) ) )"),
        ("rri", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
        ("rr", "syl", "dm rri"),
        ("c4", "coe1mul4", "p t u b d z rr f1 f2 g1 g2"),
        ("qed", "eqtrd", "fv c4"),
    ],
)

PQ = "( R e. NzRing /\\ F e. B )"
q1p1 = dict(
    label="q1p1", lean="Polynomial.divByMonic__one", module=DIV,
    text="The quotient of a polynomial by one is the polynomial itself, "
    "over a nonzero ring.",
    hyps=[("q", "|- Q = ( quot1p ` R )"), HP, HB,
          ("o", "|- .1. = ( 1r ` P )")],
    concl=f"|- ( {PQ} -> ( F Q .1. ) = F )",
    steps=[
        eqid("de", "( deg1 ` R )"),
        eqid("me", "( -g ` P )"),
        eqid("te", "( .r ` P )"),
        eqid("ce", UC),
        eqid("mp", MP),
        eqid("ze", ZP),
        ("nz", "simpl", "", f"|- ( {PQ} -> R e. NzRing )"),
        ("fb", "simpr", "", f"|- ( {PQ} -> F e. B )"),
        ("rri", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("rr", "syl", "nz rri"),
        ("mii", "mon1pid", "p o mp de",
         f"|- ( R e. NzRing -> ( .1. e. {MP} /\\ "
         "( ( deg1 ` R ) ` .1. ) = 0 ) )"),
        ("mi", "syl", "nz mii"),
        ("om", "simpld", "mi"),
        ("od", "simprd", "mi"),
        ("oci", "mon1puc1p", "ce mp",
         f"|- ( ( R e. Ring /\\ .1. e. {MP} ) -> .1. e. {UC} )"),
        ("oc", "syl2anc", "rr om oci"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "rr pri"),
        ("rmi", "ringridm", "b te o",
         f"|- ( ( P e. Ring /\\ F e. B ) -> ( F ( .r ` P ) .1. ) = F )"),
        ("rm", "syl2anc", "pr fb rmi"),
        ("s1", "oveq2d", "rm",
         f"|- ( {PQ} -> ( F ( -g ` P ) ( F ( .r ` P ) .1. ) ) = "
         "( F ( -g ` P ) F ) )"),
        ("pgi", "ringgrp", "", "|- ( P e. Ring -> P e. Grp )"),
        ("pg", "syl", "pr pgi"),
        ("sbi", "grpsubid", "b ze me",
         f"|- ( ( P e. Grp /\\ F e. B ) -> ( F ( -g ` P ) F ) = {ZP} )"),
        ("sb", "syl2anc", "pg fb sbi"),
        ("s2", "eqtrd", "s1 sb"),
        ("s3", "fveq2d", "s2",
         f"|- ( {PQ} -> ( ( deg1 ` R ) ` ( F ( -g ` P ) "
         f"( F ( .r ` P ) .1. ) ) ) = ( ( deg1 ` R ) ` {ZP} ) )"),
        ("dzi", "deg1z", "de p ze",
         f"|- ( R e. Ring -> ( ( deg1 ` R ) ` {ZP} ) = -oo )"),
        ("dz", "syl", "rr dzi"),
        ("s4", "eqtrd", "s3 dz"),
        ("m0", "mnflt0", ""),
        ("m0a", "a1i", "m0", f"|- ( {PQ} -> -oo < 0 )"),
        ("s5", "eqbrtrd", "s4 m0a"),
        ("s6", "breqtrrd", "s5 od"),
        ("eqi", "q1peqb", "q p b de me te ce",
         f"|- ( ( R e. Ring /\\ F e. B /\\ .1. e. {UC} ) -> "
         f"( ( F e. B /\\ ( ( deg1 ` R ) ` ( F ( -g ` P ) "
         f"( F ( .r ` P ) .1. ) ) ) < ( ( deg1 ` R ) ` .1. ) ) <-> "
         "( F Q .1. ) = F ) )"),
        ("eq", "syl3anc", "rr fb oc eqi"),
        ("qed", "mpbi2and", "fb s6 eq"),
    ],
)

r1p1 = dict(
    label="r1p1", lean="Polynomial.modByMonic__one", module=DIV,
    text="The remainder of a polynomial by one is zero, over a nonzero "
    "ring.  Compare ~ q1p1 .",
    hyps=[("e", "|- E = ( rem1p ` R )"), HP, HB,
          ("o", "|- .1. = ( 1r ` P )"), ("z", "|- .0. = ( 0g ` P )")],
    concl=f"|- ( {PQ} -> ( F E .1. ) = .0. )",
    steps=[
        eqid("qe", "( quot1p ` R )"),
        eqid("me", "( -g ` P )"),
        eqid("te", "( .r ` P )"),
        ("nz", "simpl", "", f"|- ( {PQ} -> R e. NzRing )"),
        ("fb", "simpr", "", f"|- ( {PQ} -> F e. B )"),
        ("rri", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("rr", "syl", "nz rri"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "rr pri"),
        ("obi", "ringidcl", "b o", "|- ( P e. Ring -> .1. e. B )"),
        ("ob", "syl", "pr obi"),
        ("vi", "r1pval", "e p b qe te me",
         "|- ( ( F e. B /\\ .1. e. B ) -> ( F E .1. ) = ( F ( -g ` P ) "
         "( ( F ( quot1p ` R ) .1. ) ( .r ` P ) .1. ) ) )"),
        ("v", "syl2anc", "fb ob vi"),
        ("q1", "q1p1", "qe p b o",
         f"|- ( {PQ} -> ( F ( quot1p ` R ) .1. ) = F )"),
        ("t1", "oveq1d", "q1",
         f"|- ( {PQ} -> ( ( F ( quot1p ` R ) .1. ) ( .r ` P ) .1. ) = "
         "( F ( .r ` P ) .1. ) )"),
        ("rmi", "ringridm", "b te o",
         "|- ( ( P e. Ring /\\ F e. B ) -> ( F ( .r ` P ) .1. ) = F )"),
        ("rm", "syl2anc", "pr fb rmi"),
        ("t2", "eqtrd", "t1 rm"),
        ("t3", "oveq2d", "t2",
         f"|- ( {PQ} -> ( F ( -g ` P ) ( ( F ( quot1p ` R ) .1. ) "
         "( .r ` P ) .1. ) ) = ( F ( -g ` P ) F ) )"),
        ("pgi", "ringgrp", "", "|- ( P e. Ring -> P e. Grp )"),
        ("pg", "syl", "pr pgi"),
        ("sbi", "grpsubid", "b z me",
         "|- ( ( P e. Grp /\\ F e. B ) -> ( F ( -g ` P ) F ) = .0. )"),
        ("sb", "syl2anc", "pg fb sbi"),
        ("t4", "eqtrd", "t3 sb"),
        ("qed", "eqtrd", "v t4"),
    ],
)

PZ = "( R e. Ring /\\ G e. C )"
q1p0 = dict(
    label="q1p0", lean="Polynomial.zero__divByMonic", module=DIV,
    text="The quotient of zero by a unitic polynomial is zero.  Compare "
    "~ r1p0 .",
    hyps=[("q", "|- Q = ( quot1p ` R )"), HP,
          ("c", "|- C = ( Unic1p ` R )"), ("z", "|- .0. = ( 0g ` P )")],
    concl=f"|- ( {PZ} -> ( .0. Q G ) = .0. )",
    steps=[
        eqid("be", UB),
        eqid("de", "( deg1 ` R )"),
        ("r", "simpl", "", f"|- ( {PZ} -> R e. Ring )"),
        ("gc", "simpr", "", f"|- ( {PZ} -> G e. C )"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "r pri"),
        ("zbi", "ring0cl", "be z", f"|- ( P e. Ring -> .0. e. {UB} )"),
        ("zb", "syl", "pr zbi"),
        ("dzi", "deg1z", "de p z",
         "|- ( R e. Ring -> ( ( deg1 ` R ) ` .0. ) = -oo )"),
        ("dz", "syl", "r dzi"),
        ("dgi", "uc1pdeg", "de c",
         f"|- ( {PZ} -> ( ( deg1 ` R ) ` G ) e. NN0 )"),
        ("dre", "nn0red", "dgi"),
        ("mli", "mnfltd", "dre",
         f"|- ( {PZ} -> -oo < ( ( deg1 ` R ) ` G ) )"),
        ("lt", "eqbrtrd", "dz mli"),
        ("eqi", "q1peq0", "q p be de z c",
         f"|- ( ( R e. Ring /\\ .0. e. {UB} /\\ G e. C ) -> "
         "( ( .0. Q G ) = .0. <-> ( ( deg1 ` R ) ` .0. ) < "
         "( ( deg1 ` R ) ` G ) ) )"),
        ("eq", "syl3anc", "r zb gc eqi"),
        ("qed", "mpbird", "lt eq"),
    ],
)

PF = "( R e. Ring /\\ F e. C )"
r1pself = dict(
    label="r1pself", lean="Polynomial.modByMonic__self", module=DIV,
    text="The remainder of a unitic polynomial by itself is zero.  "
    "Mathlib states this for monic polynomials.",
    hyps=[("e", "|- E = ( rem1p ` R )"), HP,
          ("c", "|- C = ( Unic1p ` R )"), ("z", "|- .0. = ( 0g ` P )")],
    concl=f"|- ( {PF} -> ( F E F ) = .0. )",
    steps=[
        eqid("be", UB),
        eqid("dv", "( ||r ` P )"),
        ("r", "simpl", "", f"|- ( {PF} -> R e. Ring )"),
        ("fc", "simpr", "", f"|- ( {PF} -> F e. C )"),
        ("fbi", "uc1pcl", "p be c", f"|- ( F e. C -> F e. {UB} )"),
        ("fb", "syl", "fc fbi"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "r pri"),
        ("dsi", "dvdsrid", "be dv",
         f"|- ( ( P e. Ring /\\ F e. {UB} ) -> F ( ||r ` P ) F )"),
        ("ds", "syl2anc", "pr fb dsi"),
        ("eqi", "dvdsr1p", "p dv be c z e",
         f"|- ( ( R e. Ring /\\ F e. {UB} /\\ F e. C ) -> "
         "( F ( ||r ` P ) F <-> ( F E F ) = .0. ) )"),
        ("eq", "syl3anc", "r fb fc eqi"),
        ("qed", "mpbid", "ds eq"),
    ],
)

HO = ("q", "|- O = ( eval1 ` R )")
HBR = ("b", "|- B = ( Base ` R )")
HU = ("u", "|- U = ( Base ` P )")
HTP = ("t", "|- .xb = ( .r ` P )")
HTR = ("s", "|- .x. = ( .r ` R )")
PE = "( R e. CRing /\\ ( X e. B /\\ M e. U ) /\\ Y e. B )"
OM = "( ( O ` M ) ` Y )"
evl1sclmulfv = dict(
    label="evl1sclmulfv", lean="Polynomial.eval__C__mul", module=EDEFS,
    text="The value of a constant times a polynomial is the constant times "
    "its value.  Compare ~ evl1vsfv .",
    hyps=[HO, HP, HBR, HU, HTP, HTR, HA],
    concl=f"|- ( {PE} -> ( ( O ` ( ( A ` X ) .xb M ) ) ` Y ) = "
    f"( X .x. {OM} ) )",
    steps=[
        ("cr", "simp1", "", f"|- ( {PE} -> R e. CRing )"),
        ("xb", "simp2l", "", f"|- ( {PE} -> X e. B )"),
        ("mu", "simp2r", "", f"|- ( {PE} -> M e. U )"),
        ("yb", "simp3", "", f"|- ( {PE} -> Y e. B )"),
        ("rri", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("rr", "syl", "cr rri"),
        ("axi", "ply1sclcl", "p a b u",
         "|- ( ( R e. Ring /\\ X e. B ) -> ( A ` X ) e. U )"),
        ("ax", "syl2anc", "rr xb axi"),
        ("am", "jca", "ax mu",
         f"|- ( {PE} -> ( ( A ` X ) e. U /\\ M e. U ) )"),
        ("mfi", "evl1mulfv", "q p b u t s",
         "|- ( ( R e. CRing /\\ ( ( A ` X ) e. U /\\ M e. U ) /\\ Y e. B ) "
         "-> ( ( O ` ( ( A ` X ) .xb M ) ) ` Y ) = "
         f"( ( ( O ` ( A ` X ) ) ` Y ) .x. {OM} ) )"),
        ("mf", "syl3anc", "cr am yb mfi"),
        ("sci", "evl1scafv", "q p b a",
         "|- ( ( R e. CRing /\\ X e. B /\\ Y e. B ) -> "
         "( ( O ` ( A ` X ) ) ` Y ) = X )"),
        ("sc", "syl3anc", "cr xb yb sci"),
        ("o", "oveq1d", "sc",
         f"|- ( {PE} -> ( ( ( O ` ( A ` X ) ) ` Y ) .x. {OM} ) = "
         f"( X .x. {OM} ) )"),
        ("qed", "eqtrd", "mf o"),
    ],
)

PM = "( R e. CRing /\\ M e. U /\\ Y e. B )"
evl1mulvr1fv = dict(
    label="evl1mulvr1fv", lean="Polynomial.eval__mul__X", module=EDEFS,
    text="The value of a polynomial times the variable is its value times "
    "the point.  Compare ~ evl1varfv .",
    hyps=[HO, HP, HBR, HU, HTP, HTR, HX],
    concl=f"|- ( {PM} -> ( ( O ` ( M .xb X ) ) ` Y ) = ( {OM} .x. Y ) )",
    steps=[
        ("cr", "simp1", "", f"|- ( {PM} -> R e. CRing )"),
        ("mu", "simp2", "", f"|- ( {PM} -> M e. U )"),
        ("yb", "simp3", "", f"|- ( {PM} -> Y e. B )"),
        ("rri", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("rr", "syl", "cr rri"),
        ("xui", "vr1cl", "x p u", "|- ( R e. Ring -> X e. U )"),
        ("xu", "syl", "rr xui"),
        ("mx", "jca", "mu xu", f"|- ( {PM} -> ( M e. U /\\ X e. U ) )"),
        ("mfi", "evl1mulfv", "q p b u t s",
         "|- ( ( R e. CRing /\\ ( M e. U /\\ X e. U ) /\\ Y e. B ) -> "
         f"( ( O ` ( M .xb X ) ) ` Y ) = ( {OM} .x. "
         "( ( O ` X ) ` Y ) ) )"),
        ("mf", "syl3anc", "cr mx yb mfi"),
        ("vfi", "evl1varfv", "q x b",
         "|- ( ( R e. CRing /\\ Y e. B ) -> ( ( O ` X ) ` Y ) = Y )"),
        ("vf", "syl2anc", "cr yb vfi"),
        ("o", "oveq2d", "vf",
         f"|- ( {PM} -> ( {OM} .x. ( ( O ` X ) ` Y ) ) = ( {OM} .x. Y ) )"),
        ("qed", "eqtrd", "mf o"),
    ],
)

FC = "( F .+ ( A ` C ) )"
deg1addc = dict(
    label="deg1addc", lean="Polynomial.degree__add__C", module=OPS,
    text="Adding a constant to a polynomial of positive degree does not "
    "change the degree.  Compare ~ deg1add .",
    hyps=[HP, HD, HR, HB, HQ, HK, HA, HF,
          ("c", "|- ( ph -> C e. K )"),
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
        ("qed", "deg1add", "p d r b q f ab lt"),
    ],
)

FX = "( F .xb X )"
HZ = ("z", "|- .0. = ( 0g ` P )")
HNZ = ("nz", "|- ( ph -> R e. NzRing )")
HFZ = ("fz", "|- ( ph -> F =/= .0. )")
deg1mulvr1 = dict(
    label="deg1mulvr1", lean="Polynomial.degree__mul__X", module=OPS,
    text="Multiplying a nonzero polynomial by the variable raises the "
    "degree by one, over a nonzero ring.  Compare ~ deg1mulmon .",
    hyps=[HD, HP, HB, HTP, HZ, HX, HNZ, HF, HFZ],
    concl=f"|- ( ph -> ( D ` {FX} ) = ( ( D ` F ) + 1 ) )",
    steps=[
        eqid("me", MP),
        ("rri", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("rr", "syl", "nz rri"),
        ("xmi", "vr1mon1p", "p x me", f"|- ( R e. NzRing -> X e. {MP} )"),
        ("xm", "syl", "nz xmi"),
        ("dm", "deg1mulmon", "d p b t z me rr f fz xm",
         f"|- ( ph -> ( D ` {FX} ) = ( ( D ` F ) + ( D ` X ) ) )"),
    ] + degx("v", "ph", "nz", "rr") + [
        ("o", "oveq2d", "vdx",
         "|- ( ph -> ( ( D ` F ) + ( D ` X ) ) = "
         "( ( D ` F ) + 1 ) )"),
        ("qed", "eqtrd", "dm o"),
    ],
)

deg1ltmulvr1 = dict(
    label="deg1ltmulvr1", lean="Polynomial.degree__lt__degree__mul__X",
    module=OPS,
    text="Multiplying a nonzero polynomial by the variable raises the "
    "degree, over a nonzero ring.  Compare ~ deg1mulvr1 .",
    hyps=[HD, HP, HB, HTP, HZ, HX, HNZ, HF, HFZ],
    concl=f"|- ( ph -> ( D ` F ) < ( D ` {FX} ) )",
    steps=[
        ("rri", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("rr", "syl", "nz rri"),
        ("dni", "deg1nn0cl", "d p z b",
         "|- ( ( R e. Ring /\\ F e. B /\\ F =/= .0. ) -> "
         "( D ` F ) e. NN0 )"),
        ("dn", "syl3anc", "rr f fz dni"),
        ("dr", "nn0red", "dn"),
        ("lt", "ltp1d", "dr"),
        ("dm", "deg1mulvr1", "d p b t z x nz f fz"),
        ("qed", "breqtrrd", "lt dm"),
    ],
)

ALL = [coe1sclp1, coe1vr1ne1, deg1vr1le, deg1idle, deg1tmldg, deg1negldg,
       deg1addrldg, deg1addldg, mon1paddr, mon1paddl, deg1mulldg, q1p1, r1p1,
       q1p0, r1pself, evl1sclmulfv, evl1mulvr1fv, deg1addc, deg1mulvr1,
       deg1ltmulvr1]
