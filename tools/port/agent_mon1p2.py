"""Constant polynomials and units, quotients by unitic polynomials and
leading coefficients of products with monic polynomials, from Mathlib."""
AUTHOR = "opus"
BASIC = "Mathlib.Algebra.Polynomial.Basic"
COEFF = "Mathlib.Algebra.Polynomial.Coeff"
UNITS = "Mathlib.Algebra.Polynomial.Degree.Units"
DIV = "Mathlib.Algebra.Polynomial.Div"
OPS = "Mathlib.Algebra.Polynomial.Degree.Operations"
MONIC = "Mathlib.Algebra.Polynomial.Monic"

HD = ("d", "|- D = ( deg1 ` R )")
HP = ("p", "|- P = ( Poly1 ` R )")
HB = ("b", "|- B = ( Base ` P )")
HK = ("k", "|- K = ( Base ` R )")
HA = ("a", "|- A = ( algSc ` P )")
HM = ("m", "|- M = ( Monic1p ` R )")
HR = ("r", "|- ( ph -> R e. Ring )")
UB = "( Base ` P )"
DG = "( deg1 ` R )"
OR = "( 1r ` R )"
OP = "( 1r ` P )"
TR = "( .r ` R )"
TP = "( .r ` P )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def unit(p, w, x, y, bs, bh, th, uh, us, oh, xb, yb, yx, xy):
    """Returns steps ending in {p}u, that x is a unit of the ring w.

    The steps xb, yb give x and y in bs (named by hypothesis bh), yx gives
    ( y .x. x ) = 1 and xy gives ( x .x. y ) = 1, where th names the
    multiplication of w, uh the unit group us and oh the unity.
    """
    m = f"( .r ` {w} )"
    o = f"( oppR ` {w} )"
    one = f"( 1r ` {w} )"
    return [
        eqid(f"{p}dr", f"( ||r ` {w} )"),
        eqid(f"{p}oo", o),
        eqid(f"{p}do", f"( ||r ` {o} )"),
        eqid(f"{p}to", f"( .r ` {o} )"),
        (f"{p}m1i", "dvdsrmul", f"{bh} {p}dr {th}",
         f"|- ( ( {x} e. {bs} /\\ {y} e. {bs} ) -> "
         f"{x} ( ||r ` {w} ) ( {y} {m} {x} ) )"),
        (f"{p}m1", "syl2anc", f"{xb} {yb} {p}m1i"),
        (f"{p}d1", "breqtrd", f"{p}m1 {yx}"),
        (f"{p}ob", "opprbas", f"{p}oo {bh}", f"|- {bs} = ( Base ` {o} )"),
        (f"{p}m2i", "dvdsrmul", f"{p}ob {p}do {p}to",
         f"|- ( ( {x} e. {bs} /\\ {y} e. {bs} ) -> "
         f"{x} ( ||r ` {o} ) ( {y} ( .r ` {o} ) {x} ) )"),
        (f"{p}m2", "syl2anc", f"{xb} {yb} {p}m2i"),
        (f"{p}om", "opprmul", f"{bh} {th} {p}oo {p}to",
         f"|- ( {y} ( .r ` {o} ) {x} ) = ( {x} {m} {y} )"),
        (f"{p}m3", "breqtrdi", f"{p}m2 {p}om"),
        (f"{p}d2", "breqtrd", f"{p}m3 {xy}"),
        (f"{p}iu", "isunit", f"{uh} {oh} {p}dr {p}oo {p}do",
         f"|- ( {x} e. {us} <-> ( {x} ( ||r ` {w} ) {one} /\\ "
         f"{x} ( ||r ` {o} ) {one} ) )"),
        (f"{p}u", "sylanbrc", f"{p}d1 {p}d2 {p}iu"),
    ]


P1 = "( R e. Ring /\\ X e. K /\\ Y e. K )"
AXY = "( ( A ` X ) .xb ( A ` Y ) )"
CQ = f"( ( coe1 ` {AXY} ) ` 0 )"
CY = "( ( coe1 ` ( A ` Y ) ) ` 0 )"
ply1sclmul = dict(
    label="ply1sclmul", lean="Polynomial.C__mul", module=BASIC,
    text="The constant polynomial of a product is the product of the "
    "constant polynomials, over any ring.  Compare ~ asclrhm for "
    "commutative rings.",
    hyps=[HP, HA, HK, ("t", "|- .x. = ( .r ` R )"),
          ("m", "|- .xb = ( .r ` P )")],
    concl=f"|- ( {P1} -> ( A ` ( X .x. Y ) ) = {AXY} )",
    steps=[
        ("r", "simp1", "", f"|- ( {P1} -> R e. Ring )"),
        ("x", "simp2", "", f"|- ( {P1} -> X e. K )"),
        ("y", "simp3", "", f"|- ( {P1} -> Y e. K )"),
        eqid("be", UB),
        eqid("de", DG),
        ("axi", "ply1sclcl", "p a k be",
         f"|- ( ( R e. Ring /\\ X e. K ) -> ( A ` X ) e. {UB} )"),
        ("ax", "syl2anc", "r x axi"),
        ("ayi", "ply1sclcl", "p a k be",
         f"|- ( ( R e. Ring /\\ Y e. K ) -> ( A ` Y ) e. {UB} )"),
        ("ay", "syl2anc", "r y ayi"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "r pri"),
        ("qbi", "ringcl", "be m",
         f"|- ( ( P e. Ring /\\ ( A ` X ) e. {UB} /\\ ( A ` Y ) e. {UB} ) "
         f"-> {AXY} e. {UB} )"),
        ("qb", "syl3anc", "pr ax ay qbi"),
        ("dxi", "deg1sclle", "de p k a",
         f"|- ( ( R e. Ring /\\ X e. K ) -> ( {DG} ` ( A ` X ) ) <_ 0 )"),
        ("dx", "syl2anc", "r x dxi"),
        ("dyi", "deg1sclle", "de p k a",
         f"|- ( ( R e. Ring /\\ Y e. K ) -> ( {DG} ` ( A ` Y ) ) <_ 0 )"),
        ("dy", "syl2anc", "r y dyi"),
        ("z0", "0nn0", ""),
        ("z0a", "a1i", "z0", f"|- ( {P1} -> 0 e. NN0 )"),
        ("ml", "deg1mulle2", "p de r be m ax ay z0a z0a dx dy",
         f"|- ( {P1} -> ( {DG} ` {AXY} ) <_ ( 0 + 0 ) )"),
        ("zz", "00id", ""),
        ("m0", "breqtrdi", "ml zz"),
        ("lei", "deg1le0", "de p be a",
         f"|- ( ( R e. Ring /\\ {AXY} e. {UB} ) -> "
         f"( ( {DG} ` {AXY} ) <_ 0 <-> {AXY} = ( A ` {CQ} ) ) )"),
        ("le", "syl2anc", "r qb lei"),
        ("qe", "mpbid", "m0 le"),
        ("xay", "jca", "x ay", f"|- ( {P1} -> ( X e. K /\\ ( A ` Y ) e. {UB} ) )"),
        ("cfi", "coe1sclmulfv", "p be k a m t",
         f"|- ( ( R e. Ring /\\ ( X e. K /\\ ( A ` Y ) e. {UB} ) /\\ "
         f"0 e. NN0 ) -> {CQ} = ( X .x. {CY} ) )"),
        ("cf", "syl3anc", "r xay z0a cfi"),
        ("sidi", "ply1sclid", "p a k",
         f"|- ( ( R e. Ring /\\ Y e. K ) -> Y = {CY} )"),
        ("sid", "syl2anc", "r y sidi"),
        ("o", "oveq2d", "sid",
         f"|- ( {P1} -> ( X .x. Y ) = ( X .x. {CY} ) )"),
        ("c2", "eqtr4d", "cf o"),
        ("fa", "fveq2d", "c2",
         f"|- ( {P1} -> ( A ` {CQ} ) = ( A ` ( X .x. Y ) ) )"),
        ("e", "eqtrd", "qe fa"),
        ("qed", "eqcomd", "e"),
    ],
)

PU = "( R e. Ring /\\ X e. K )"
C1 = f"( {PU} /\\ ( A ` X ) e. U )"
C2 = f"( {PU} /\\ X e. V )"
IP = "( invr ` P )"
GI = f"( {IP} ` ( A ` X ) )"
G0 = f"( ( coe1 ` {GI} ) ` 0 )"
SI = "( ( invr ` R ) ` X )"
ply1sclunit = dict(
    label="ply1sclunit", lean="Polynomial.isUnit__C", module=COEFF,
    text="A constant polynomial is a unit iff its constant is a unit, over "
    "any ring.  Compare ~ ply1asclunit for fields.",
    hyps=[HP, HA, HK, ("u", "|- U = ( Unit ` P )"),
          ("v", "|- V = ( Unit ` R )")],
    concl=f"|- ( {PU} -> ( ( A ` X ) e. U <-> X e. V ) )",
    steps=[
        eqid("be", UB),
        eqid("tp", TP),
        eqid("tr", TR),
        eqid("ip", IP),
        eqid("ir", "( invr ` R )"),
        eqid("o1", OR),
        eqid("op", OP),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("s1i", "ply1scl1", "p a o1 op", f"|- ( R e. Ring -> ( A ` {OR} ) = {OP} )"),
        ("abi", "ply1sclcl", "p a k be",
         f"|- ( ( R e. Ring /\\ X e. K ) -> ( A ` X ) e. {UB} )"),
        ("z0", "0nn0", ""),
        # Forward direction.
        ("fr", "simpll", "", f"|- ( {C1} -> R e. Ring )"),
        ("fx", "simplr", "", f"|- ( {C1} -> X e. K )"),
        ("fa", "simpr", "", f"|- ( {C1} -> ( A ` X ) e. U )"),
        ("fp", "syl", "fr pri"),
        ("gui", "unitinvcl", "u ip",
         f"|- ( ( P e. Ring /\\ ( A ` X ) e. U ) -> {GI} e. U )"),
        ("gu", "syl2anc", "fp fa gui"),
        ("gbi", "unitcl", "be u", f"|- ( {GI} e. U -> {GI} e. {UB} )"),
        ("gb", "syl", "gu gbi"),
        ("rii", "unitrinv", "u ip tp op",
         f"|- ( ( P e. Ring /\\ ( A ` X ) e. U ) -> "
         f"( ( A ` X ) {TP} {GI} ) = {OP} )"),
        ("ri", "syl2anc", "fp fa rii"),
        ("lii", "unitlinv", "u ip tp op",
         f"|- ( ( P e. Ring /\\ ( A ` X ) e. U ) -> "
         f"( {GI} {TP} ( A ` X ) ) = {OP} )"),
        ("li", "syl2anc", "fp fa lii"),
        ("s1", "syl", "fr s1i"),
        ("oci", "ringidcl", "k o1", f"|- ( R e. Ring -> {OR} e. K )"),
        ("oc", "syl", "fr oci"),
        ("sdi", "ply1sclid", "p a k",
         f"|- ( ( R e. Ring /\\ {OR} e. K ) -> "
         f"{OR} = ( ( coe1 ` ( A ` {OR} ) ) ` 0 ) )"),
        ("sd", "syl2anc", "fr oc sdi"),
        ("s2", "fveq2d", "s1",
         f"|- ( {C1} -> ( coe1 ` ( A ` {OR} ) ) = ( coe1 ` {OP} ) )"),
        ("s3", "fveq1d", "s2",
         f"|- ( {C1} -> ( ( coe1 ` ( A ` {OR} ) ) ` 0 ) = "
         f"( ( coe1 ` {OP} ) ` 0 ) )"),
        ("w1", "eqtrd", "sd s3"),
        ("za", "a1i", "z0", f"|- ( {C1} -> 0 e. NN0 )"),
        ("xg", "jca", "fx gb", f"|- ( {C1} -> ( X e. K /\\ {GI} e. {UB} ) )"),
        ("cfi", "coe1sclmulfv", "p be k a tp tr",
         f"|- ( ( R e. Ring /\\ ( X e. K /\\ {GI} e. {UB} ) /\\ 0 e. NN0 ) "
         f"-> ( ( coe1 ` ( ( A ` X ) {TP} {GI} ) ) ` 0 ) = "
         f"( X {TR} {G0} ) )"),
        ("cf", "syl3anc", "fr xg za cfi"),
        ("cr1", "fveq2d", "ri",
         f"|- ( {C1} -> ( coe1 ` ( ( A ` X ) {TP} {GI} ) ) = "
         f"( coe1 ` {OP} ) )"),
        ("cr", "fveq1d", "cr1",
         f"|- ( {C1} -> ( ( coe1 ` ( ( A ` X ) {TP} {GI} ) ) ` 0 ) = "
         f"( ( coe1 ` {OP} ) ` 0 ) )"),
        ("e1a", "eqtr3d", "cf cr"),
        ("e1", "eqtr4d", "e1a w1"),
        ("cgi", "coe1sclmul2fv", "p be k a tp tr",
         f"|- ( ( R e. Ring /\\ ( X e. K /\\ {GI} e. {UB} ) /\\ 0 e. NN0 ) "
         f"-> ( ( coe1 ` ( {GI} {TP} ( A ` X ) ) ) ` 0 ) = "
         f"( {G0} {TR} X ) )"),
        ("cg", "syl3anc", "fr xg za cgi"),
        ("cl1", "fveq2d", "li",
         f"|- ( {C1} -> ( coe1 ` ( {GI} {TP} ( A ` X ) ) ) = "
         f"( coe1 ` {OP} ) )"),
        ("cl", "fveq1d", "cl1",
         f"|- ( {C1} -> ( ( coe1 ` ( {GI} {TP} ( A ` X ) ) ) ` 0 ) = "
         f"( ( coe1 ` {OP} ) ` 0 ) )"),
        ("e2a", "eqtr3d", "cg cl"),
        ("e2", "eqtr4d", "e2a w1"),
        eqid("ce", f"( coe1 ` {GI} )"),
        ("gki", "coe1fvalcl", "ce be p k",
         f"|- ( ( {GI} e. {UB} /\\ 0 e. NN0 ) -> {G0} e. K )"),
        ("gk", "syl2anc", "gb za gki"),
    ] + unit("f", "R", "X", G0, "K", "k", "tr", "v", "V", "o1",
             "fx", "gk", "e2", "e1") + [
        ("fw", "ex", "fu", f"|- ( {PU} -> ( ( A ` X ) e. U -> X e. V ) )"),
        # Backward direction.
        ("br", "simpll", "", f"|- ( {C2} -> R e. Ring )"),
        ("bx", "simplr", "", f"|- ( {C2} -> X e. K )"),
        ("bv", "simpr", "", f"|- ( {C2} -> X e. V )"),
        ("svi", "unitinvcl", "v ir",
         f"|- ( ( R e. Ring /\\ X e. V ) -> {SI} e. V )"),
        ("sv", "syl2anc", "br bv svi"),
        ("ski", "unitcl", "k v", f"|- ( {SI} e. V -> {SI} e. K )"),
        ("sk", "syl", "sv ski"),
        ("bax", "syl2anc", "br bx abi"),
        ("basi", "ply1sclcl", "p a k be",
         f"|- ( ( R e. Ring /\\ {SI} e. K ) -> ( A ` {SI} ) e. {UB} )"),
        ("bas", "syl2anc", "br sk basi"),
        ("m1i", "ply1sclmul", "p a k tr tp",
         f"|- ( ( R e. Ring /\\ X e. K /\\ {SI} e. K ) -> "
         f"( A ` ( X {TR} {SI} ) ) = ( ( A ` X ) {TP} ( A ` {SI} ) ) )"),
        ("m1", "syl3anc", "br bx sk m1i"),
        ("rri", "unitrinv", "v ir tr o1",
         f"|- ( ( R e. Ring /\\ X e. V ) -> ( X {TR} {SI} ) = {OR} )"),
        ("rr", "syl2anc", "br bv rri"),
        ("rr2", "fveq2d", "rr",
         f"|- ( {C2} -> ( A ` ( X {TR} {SI} ) ) = ( A ` {OR} ) )"),
        ("bs1", "syl", "br s1i"),
        ("rr3", "eqtr3d", "m1 rr2"),
        ("bxy", "eqtrd", "rr3 bs1"),
        ("m2i", "ply1sclmul", "p a k tr tp",
         f"|- ( ( R e. Ring /\\ {SI} e. K /\\ X e. K ) -> "
         f"( A ` ( {SI} {TR} X ) ) = ( ( A ` {SI} ) {TP} ( A ` X ) ) )"),
        ("m2", "syl3anc", "br sk bx m2i"),
        ("rli", "unitlinv", "v ir tr o1",
         f"|- ( ( R e. Ring /\\ X e. V ) -> ( {SI} {TR} X ) = {OR} )"),
        ("rl", "syl2anc", "br bv rli"),
        ("rl2", "fveq2d", "rl",
         f"|- ( {C2} -> ( A ` ( {SI} {TR} X ) ) = ( A ` {OR} ) )"),
        ("rl3", "eqtr3d", "m2 rl2"),
        ("byx", "eqtrd", "rl3 bs1"),
    ] + unit("b", "P", "( A ` X )", "( A ` " + SI + " )", UB, "be", "tp",
             "u", "U", "op", "bax", "bas", "byx", "bxy") + [
        ("bw", "ex", "bu", f"|- ( {PU} -> ( X e. V -> ( A ` X ) e. U ) )"),
        ("qed", "impbid", "fw bw"),
    ],
)

PD = "( R e. Domn /\\ F e. U )"
PX = "( R e. Domn /\\ x e. V )"
CF = "( ( coe1 ` F ) ` 0 )"
ply1domunit = dict(
    label="ply1domunit", lean="Polynomial.isUnit__iff", module=UNITS,
    text="The units of the polynomial ring over a domain are the constant "
    "polynomials of the units.  Compare ~ deg1unit .",
    hyps=[HP, HA, ("u", "|- U = ( Unit ` P )"),
          ("v", "|- V = ( Unit ` R )")],
    concl="|- ( R e. Domn -> ( F e. U <-> E. x e. V ( A ` x ) = F ) )",
    dvlines=["$d x A $.", "$d x F $.", "$d x P $.", "$d x R $.",
             "$d x U $.", "$d x V $."],
    steps=[
        eqid("de", DG),
        eqid("be", UB),
        eqid("k", "( Base ` R )"),
        eqid("ce", "( coe1 ` F )"),
        ("rri", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
        ("rd", "simpl", "", f"|- ( {PD} -> R e. Domn )"),
        ("fu", "simpr", "", f"|- ( {PD} -> F e. U )"),
        ("rr", "syl", "rd rri"),
        ("du", "deg1unit", "de p u", f"|- ( {PD} -> ( {DG} ` F ) = 0 )"),
        ("fbi", "unitcl", "be u", f"|- ( F e. U -> F e. {UB} )"),
        ("fb", "syl", "fu fbi"),
        ("fei", "deg1eq0", "de p be a",
         f"|- ( ( R e. Ring /\\ F e. {UB} /\\ ( {DG} ` F ) = 0 ) -> "
         f"F = ( A ` {CF} ) )"),
        ("fe", "syl3anc", "rr fb du fei"),
        ("z0", "0nn0", ""),
        ("za", "a1i", "z0", f"|- ( {PD} -> 0 e. NN0 )"),
        ("cki", "coe1fvalcl", "ce be p k",
         f"|- ( ( F e. {UB} /\\ 0 e. NN0 ) -> {CF} e. ( Base ` R ) )"),
        ("ck", "syl2anc", "fb za cki"),
        ("au", "eqeltrrd", "fe fu"),
        ("sui", "ply1sclunit", "p a k u v",
         f"|- ( ( R e. Ring /\\ {CF} e. ( Base ` R ) ) -> "
         f"( ( A ` {CF} ) e. U <-> {CF} e. V ) )"),
        ("su", "syl2anc", "rr ck sui"),
        ("cv", "mpbid", "au su"),
        ("fe2", "eqcomd", "fe"),
        ("sub", "fveqeq2", "",
         f"|- ( x = {CF} -> ( ( A ` x ) = F <-> ( A ` {CF} ) = F ) )"),
        ("rsi", "rspcev", "sub",
         f"|- ( ( {CF} e. V /\\ ( A ` {CF} ) = F ) -> "
         "E. x e. V ( A ` x ) = F )"),
        ("rs", "syl2anc", "cv fe2 rsi"),
        ("fw", "ex", "rs",
         "|- ( R e. Domn -> ( F e. U -> E. x e. V ( A ` x ) = F ) )"),
        ("xd", "simpl", "", f"|- ( {PX} -> R e. Domn )"),
        ("xv", "simpr", "", f"|- ( {PX} -> x e. V )"),
        ("xr", "syl", "xd rri"),
        ("xki", "unitcl", "k v", "|- ( x e. V -> x e. ( Base ` R ) )"),
        ("xk", "syl", "xv xki"),
        ("xsi", "ply1sclunit", "p a k u v",
         "|- ( ( R e. Ring /\\ x e. ( Base ` R ) ) -> "
         "( ( A ` x ) e. U <-> x e. V ) )"),
        ("xs", "syl2anc", "xr xk xsi"),
        ("xa", "mpbird", "xv xs"),
        ("xe", "eleq1", "",
         "|- ( ( A ` x ) = F -> ( ( A ` x ) e. U <-> F e. U ) )"),
        ("xi", "syl5ibcom", "xa xe"),
        ("bw", "rexlimdva", "xi",
         "|- ( R e. Domn -> ( E. x e. V ( A ` x ) = F -> F e. U ) )"),
        ("qed", "impbid", "fw bw"),
    ],
)

P3 = "( R e. Ring /\\ F e. B /\\ G e. C )"
ZG = "( .0. ( .r ` P ) G )"
FZ = f"( F ( -g ` P ) {ZG} )"
q1peq0 = dict(
    label="q1peq0", lean="Polynomial.divByMonic__eq__zero__iff", module=DIV,
    text="The quotient of a division by a unitic polynomial is zero iff the "
    "dividend has smaller degree than the divisor.  Mathlib states this for "
    "monic divisors.  Compare ~ r1pid2 .",
    hyps=[("q", "|- Q = ( quot1p ` R )"), HP, HB, HD,
          ("z", "|- .0. = ( 0g ` P )"), ("c", "|- C = ( Unic1p ` R )")],
    concl=f"|- ( {P3} -> ( ( F Q G ) = .0. <-> ( D ` F ) < ( D ` G ) ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {P3} -> R e. Ring )"),
        ("f", "simp2", "", f"|- ( {P3} -> F e. B )"),
        ("g", "simp3", "", f"|- ( {P3} -> G e. C )"),
        eqid("me", "( -g ` P )"),
        eqid("te", TP),
        ("qbi", "q1peqb", "q p b d me te c",
         f"|- ( {P3} -> ( ( .0. e. B /\\ ( D ` {FZ} ) < ( D ` G ) ) <-> "
         "( F Q G ) = .0. ) )"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "r pri"),
        ("zbi", "ring0cl", "b z", "|- ( P e. Ring -> .0. e. B )"),
        ("zb", "syl", "pr zbi"),
        ("gbi", "uc1pcl", "p b c", "|- ( G e. C -> G e. B )"),
        ("gb", "syl", "g gbi"),
        ("lzi", "ringlz", "b te z",
         f"|- ( ( P e. Ring /\\ G e. B ) -> {ZG} = .0. )"),
        ("lz", "syl2anc", "pr gb lzi"),
        ("o", "oveq2d", "lz",
         f"|- ( {P3} -> {FZ} = ( F ( -g ` P ) .0. ) )"),
        ("pgi", "ringgrp", "", "|- ( P e. Ring -> P e. Grp )"),
        ("pg", "syl", "pr pgi"),
        ("sii", "grpsubid1", "b z me",
         "|- ( ( P e. Grp /\\ F e. B ) -> ( F ( -g ` P ) .0. ) = F )"),
        ("si", "syl2anc", "pg f sii"),
        ("e", "eqtrd", "o si"),
        ("de", "fveq2d", "e", f"|- ( {P3} -> ( D ` {FZ} ) = ( D ` F ) )"),
        ("lt", "breq1d", "de",
         f"|- ( {P3} -> ( ( D ` {FZ} ) < ( D ` G ) <-> "
         "( D ` F ) < ( D ` G ) ) )"),
        ("an", "anbi2d", "lt",
         f"|- ( {P3} -> ( ( .0. e. B /\\ ( D ` {FZ} ) < ( D ` G ) ) <-> "
         "( .0. e. B /\\ ( D ` F ) < ( D ` G ) ) ) )"),
        ("bt", "biantrurd", "zb",
         f"|- ( {P3} -> ( ( D ` F ) < ( D ` G ) <-> "
         "( .0. e. B /\\ ( D ` F ) < ( D ` G ) ) ) )"),
        ("b1", "bitr3d", "qbi an"),
        ("qed", "bitr4d", "b1 bt"),
    ],
)

FG = "( F .x. G )"
GF = "( G .x. F )"
LF = "( ( coe1 ` F ) ` ( D ` F ) )"
LG = "( ( coe1 ` G ) ` ( D ` G ) )"
Z1 = "( ph /\\ F = .0. )"
Z2 = "( ph /\\ F =/= .0. )"
HYPS = [HD, HP, HB, ("t", "|- .x. = ( .r ` P )"),
        ("z", "|- .0. = ( 0g ` P )"), HM, HR,
        ("f", "|- ( ph -> F e. B )"), ("g", "|- ( ph -> G e. M )")]


def common():
    """Returns steps for the monic G, the ring P and both cases of F."""
    return [
        ("gbi", "mon1pcl", "p b m", "|- ( G e. M -> G e. B )"),
        ("gb", "syl", "g gbi"),
        ("gni", "mon1pn0", "p z m", "|- ( G e. M -> G =/= .0. )"),
        ("gn", "syl", "g gni"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "r pri"),
        eqid("ue", TR),
        eqid("oe", OR),
        eqid("ke", "( Base ` R )"),
        eqid("ce", "( coe1 ` F )"),
        ("gli", "mon1pldg", "d oe m", f"|- ( G e. M -> {LG} = {OR} )"),
        ("gl", "syl", "g gli"),
        ("f0", "simpr", "", f"|- ( {Z1} -> F = .0. )"),
        ("r2", "adantr", "r", f"|- ( {Z2} -> R e. Ring )"),
        ("f2", "adantr", "f", f"|- ( {Z2} -> F e. B )"),
        ("fn", "simpr", "", f"|- ( {Z2} -> F =/= .0. )"),
        ("gb2", "adantr", "gb", f"|- ( {Z2} -> G e. B )"),
        ("gn2", "adantr", "gn", f"|- ( {Z2} -> G =/= .0. )"),
        ("gl2", "adantr", "gl", f"|- ( {Z2} -> {LG} = {OR} )"),
        ("dfi", "deg1nn0cl", "d p z b",
         "|- ( ( R e. Ring /\\ F e. B /\\ F =/= .0. ) -> "
         "( D ` F ) e. NN0 )"),
        ("df", "syl3anc", "r2 f2 fn dfi"),
        ("lki", "coe1fvalcl", "ce b p ke",
         f"|- ( ( F e. B /\\ ( D ` F ) e. NN0 ) -> {LF} e. ( Base ` R ) )"),
        ("lk", "syl2anc", "f2 df lki"),
    ]


def zfg():
    """Returns steps ending in fg0, that F .x. G is F when F is zero."""
    return [
        ("o", "oveq1d", "f0", f"|- ( {Z1} -> {FG} = ( .0. .x. G ) )"),
        ("lzi", "ringlz", "b t z",
         "|- ( ( P e. Ring /\\ G e. B ) -> ( .0. .x. G ) = .0. )"),
        ("lz", "syl2anc", "pr gb lzi"),
        ("lz2", "adantr", "lz", f"|- ( {Z1} -> ( .0. .x. G ) = .0. )"),
        ("fgz", "eqtrd", "o lz2"),
        ("fg0", "eqtr4d", "fgz f0"),
    ]


def zgf():
    """Returns steps ending in gf0, that G .x. F is F when F is zero."""
    return [
        ("o3", "oveq2d", "f0", f"|- ( {Z1} -> {GF} = ( G .x. .0. ) )"),
        ("rzi", "ringrz", "b t z",
         "|- ( ( P e. Ring /\\ G e. B ) -> ( G .x. .0. ) = .0. )"),
        ("rz", "syl2anc", "pr gb rzi"),
        ("rz2", "adantr", "rz", f"|- ( {Z1} -> ( G .x. .0. ) = .0. )"),
        ("gfz", "eqtrd", "o3 rz2"),
        ("gf0", "eqtr4d", "gfz f0"),
    ]


def reg():
    """Returns steps ending in dgf, the degree of G .x. F for F nonzero."""
    return [
        eqid("re", "( RLReg ` R )"),
        eqid("uu", "( Unit ` R )"),
        ("1ui", "1unit", "uu oe", f"|- ( R e. Ring -> {OR} e. ( Unit ` R ) )"),
        ("1u", "syl", "r2 1ui"),
        ("ssi", "unitrrg", "re uu",
         "|- ( R e. Ring -> ( Unit ` R ) C_ ( RLReg ` R ) )"),
        ("ss", "syl", "r2 ssi"),
        ("1r", "sseldd", "ss 1u"),
        ("lr", "eqeltrd", "gl2 1r"),
        ("dgf", "deg1mul2", "d p re b t z r2 gb2 gn2 lr f2 fn",
         f"|- ( {Z2} -> ( D ` {GF} ) = ( ( D ` G ) + ( D ` F ) ) )"),
    ]


ldg1mulmon = dict(
    label="ldg1mulmon", lean="Polynomial.leadingCoeff__mul__monic",
    module=OPS,
    text="Multiplying on the right by a monic polynomial does not change "
    "the leading coefficient.  Compare ~ deg1mulmon .",
    hyps=HYPS,
    concl=f"|- ( ph -> ( ( coe1 ` {FG} ) ` ( D ` {FG} ) ) = {LF} )",
    steps=common() + zfg() + [
        ("c1", "fveq2d", "fg0", f"|- ( {Z1} -> ( coe1 ` {FG} ) = ( coe1 ` F ) )"),
        ("d1", "fveq2d", "fg0", f"|- ( {Z1} -> ( D ` {FG} ) = ( D ` F ) )"),
        ("a1", "fveq12d", "c1 d1"),
        ("g2", "adantr", "g", f"|- ( {Z2} -> G e. M )"),
        ("dm", "deg1mulmon", "d p b t z m r2 f2 fn g2",
         f"|- ( {Z2} -> ( D ` {FG} ) = ( ( D ` F ) + ( D ` G ) ) )"),
        ("cv", "fveq2d", "dm",
         f"|- ( {Z2} -> ( ( coe1 ` {FG} ) ` ( D ` {FG} ) ) = "
         f"( ( coe1 ` {FG} ) ` ( ( D ` F ) + ( D ` G ) ) ) )"),
        ("c4", "coe1mul4", "p t ue b d z r2 f2 fn gb2 gn2",
         f"|- ( {Z2} -> ( ( coe1 ` {FG} ) ` ( ( D ` F ) + ( D ` G ) ) ) = "
         f"( {LF} {TR} {LG} ) )"),
        ("o2", "oveq2d", "gl2",
         f"|- ( {Z2} -> ( {LF} {TR} {LG} ) = ( {LF} {TR} {OR} ) )"),
        ("rdi", "ringridm", "ke ue oe",
         f"|- ( ( R e. Ring /\\ {LF} e. ( Base ` R ) ) -> "
         f"( {LF} {TR} {OR} ) = {LF} )"),
        ("rd", "syl2anc", "r2 lk rdi"),
        ("b1", "eqtrd", "cv c4"),
        ("b2", "eqtrd", "b1 o2"),
        ("b3", "eqtrd", "b2 rd"),
        ("qed", "pm2.61dane", "a1 b3"),
    ],
)

ldg1monmul = dict(
    label="ldg1monmul", lean="Polynomial.leadingCoeff__monic__mul",
    module=OPS,
    text="Multiplying on the left by a monic polynomial does not change "
    "the leading coefficient.  Compare ~ ldg1mulmon .",
    hyps=HYPS,
    concl=f"|- ( ph -> ( ( coe1 ` {GF} ) ` ( D ` {GF} ) ) = {LF} )",
    steps=common() + zgf() + [
        ("c1", "fveq2d", "gf0", f"|- ( {Z1} -> ( coe1 ` {GF} ) = ( coe1 ` F ) )"),
        ("d1", "fveq2d", "gf0", f"|- ( {Z1} -> ( D ` {GF} ) = ( D ` F ) )"),
        ("a1", "fveq12d", "c1 d1"),
    ] + reg() + [
        ("cv", "fveq2d", "dgf",
         f"|- ( {Z2} -> ( ( coe1 ` {GF} ) ` ( D ` {GF} ) ) = "
         f"( ( coe1 ` {GF} ) ` ( ( D ` G ) + ( D ` F ) ) ) )"),
        ("c4", "coe1mul4", "p t ue b d z r2 gb2 gn2 f2 fn",
         f"|- ( {Z2} -> ( ( coe1 ` {GF} ) ` ( ( D ` G ) + ( D ` F ) ) ) = "
         f"( {LG} {TR} {LF} ) )"),
        ("o2", "oveq1d", "gl2",
         f"|- ( {Z2} -> ( {LG} {TR} {LF} ) = ( {OR} {TR} {LF} ) )"),
        ("rdi", "ringlidm", "ke ue oe",
         f"|- ( ( R e. Ring /\\ {LF} e. ( Base ` R ) ) -> "
         f"( {OR} {TR} {LF} ) = {LF} )"),
        ("rd", "syl2anc", "r2 lk rdi"),
        ("b1", "eqtrd", "cv c4"),
        ("b2", "eqtrd", "b1 o2"),
        ("b3", "eqtrd", "b2 rd"),
        ("qed", "pm2.61dane", "a1 b3"),
    ],
)

deg1moncom = dict(
    label="deg1moncom", lean="Polynomial.Monic.degree__mul__comm",
    module=MONIC,
    text="Multiplying by a monic polynomial on the left or on the right "
    "gives the same degree.  Compare ~ deg1mulmon .",
    hyps=HYPS,
    concl=f"|- ( ph -> ( D ` {GF} ) = ( D ` {FG} ) )",
    steps=common() + zfg() + zgf() + [
        ("e0", "eqtr4d", "gf0 fg0"),
        ("a1", "fveq2d", "e0", f"|- ( {Z1} -> ( D ` {GF} ) = ( D ` {FG} ) )"),
    ] + reg() + [
        ("g2", "adantr", "g", f"|- ( {Z2} -> G e. M )"),
        ("dm", "deg1mulmon", "d p b t z m r2 f2 fn g2",
         f"|- ( {Z2} -> ( D ` {FG} ) = ( ( D ` F ) + ( D ` G ) ) )"),
        ("dgi", "deg1nn0cl", "d p z b",
         "|- ( ( R e. Ring /\\ G e. B /\\ G =/= .0. ) -> "
         "( D ` G ) e. NN0 )"),
        ("dg", "syl3anc", "r2 gb2 gn2 dgi"),
        ("dgc", "nn0cnd", "dg"),
        ("dfc", "nn0cnd", "df"),
        ("ac", "addcomd", "dgc dfc"),
        ("b1", "eqtrd", "dgf ac"),
        ("b2", "eqtr4d", "b1 dm"),
        ("qed", "pm2.61dane", "a1 b2"),
    ],
)

ALL = [ply1sclmul, ply1sclunit, ply1domunit, q1peq0, ldg1mulmon, ldg1monmul,
       deg1moncom]
