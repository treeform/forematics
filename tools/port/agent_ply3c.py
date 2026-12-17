"""Complex polynomials: coefficients of constants and of powers of the
variable, degrees of sums with constants and of products with constants,
and the linear polynomials X + C a and X - C a, from Mathlib."""
AUTHOR = "opus"
BASIC = "Mathlib.Algebra.Polynomial.Basic"
COEFF = "Mathlib.Algebra.Polynomial.Coeff"
DDEFS = "Mathlib.Algebra.Polynomial.Degree.Defs"
OPS = "Mathlib.Algebra.Polynomial.Degree.Operations"
LEMMAS = "Mathlib.Algebra.Polynomial.Degree.Lemmas"

PC = "( Poly ` CC )"
K = "( CC X. { A } )"
CK = f"( coeff ` {K} )"
H = "( z e. CC |-> ( z ^ N ) )"
H1 = "( z e. CC |-> ( 1 x. ( z ^ N ) ) )"
XS = f"( Xp oF - {K} )"
XA = f"( Xp oF + {K} )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


PA = "( A e. CC /\\ N e. NN0 )"
T0 = "( z e. CC |-> ( A x. ( z ^ 0 ) ) )"
coeconst = dict(
    label="coeconst", lean="Polynomial.coeff__C", module=BASIC,
    text="The coefficients of a constant polynomial.  Compare ~ coe1term "
    "and ~ coe1sclfv .",
    hyps=[],
    dvlines=["$d z A $.", "$d z N $."],
    concl=f"|- ( {PA} -> ( {CK} ` N ) = if ( N = 0 , A , 0 ) )",
    steps=[
        ("a", "simpl", "", f"|- ( {PA} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {PA} -> N e. NN0 )"),
        ("zc", "simpr", "", f"|- ( ( {PA} /\\ z e. CC ) -> z e. CC )"),
        ("e0i", "exp0", "", "|- ( z e. CC -> ( z ^ 0 ) = 1 )"),
        ("e0", "syl", "zc e0i"),
        ("o2", "oveq2d", "e0",
         f"|- ( ( {PA} /\\ z e. CC ) -> ( A x. ( z ^ 0 ) ) = ( A x. 1 ) )"),
        ("a2", "adantr", "a", f"|- ( ( {PA} /\\ z e. CC ) -> A e. CC )"),
        ("mr", "mulridd", "a2"),
        ("t", "eqtrd", "o2 mr"),
        ("mp", "mpteq2dva", "t", f"|- ( {PA} -> {T0} = ( z e. CC |-> A ) )"),
        ("fc", "fconstmpt", "", f"|- {K} = ( z e. CC |-> A )"),
        ("te", "eqtr4di", "mp fc"),
        ("cf", "fveq2d", "te", f"|- ( {PA} -> ( coeff ` {T0} ) = {CK} )"),
        ("cv", "fveq1d", "cf",
         f"|- ( {PA} -> ( ( coeff ` {T0} ) ` N ) = ( {CK} ` N ) )"),
        eqid("tq", T0),
        ("z0", "0nn0", ""),
        ("z0a", "a1i", "z0", f"|- ( {PA} -> 0 e. NN0 )"),
        ("cti", "coe1term", "tq",
         f"|- ( ( A e. CC /\\ 0 e. NN0 /\\ N e. NN0 ) -> "
         f"( ( coeff ` {T0} ) ` N ) = if ( N = 0 , A , 0 ) )"),
        ("ct", "syl3anc", "a z0a n cti"),
        ("qed", "eqtr3d", "cv ct"),
    ],
)

coeconst0 = dict(
    label="coeconst0", lean="Polynomial.coeff__C__zero", module=BASIC,
    text="The constant coefficient of a constant polynomial is the "
    "constant.  Compare ~ coeconst .",
    hyps=[],
    concl=f"|- ( A e. CC -> ( {CK} ` 0 ) = A )",
    steps=[
        ("z0", "0nn0", ""),
        ("ci", "coeconst", "",
         f"|- ( ( A e. CC /\\ 0 e. NN0 ) -> ( {CK} ` 0 ) = "
         "if ( 0 = 0 , A , 0 ) )"),
        ("c", "mpan2", "z0 ci"),
        ("e", "eqid", "", "|- 0 = 0"),
        ("iti", "iftrue", "", "|- ( 0 = 0 -> if ( 0 = 0 , A , 0 ) = A )"),
        ("it", "ax-mp", "e iti"),
        ("qed", "eqtrdi", "c it"),
    ],
)

coeconstp1 = dict(
    label="coeconstp1", lean="Polynomial.coeff__C__succ", module=BASIC,
    text="The coefficients of a constant polynomial at positive degrees are "
    "zero.  Compare ~ coeconst .",
    hyps=[],
    concl=f"|- ( {PA} -> ( {CK} ` ( N + 1 ) ) = 0 )",
    steps=[
        ("a", "simpl", "", f"|- ( {PA} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {PA} -> N e. NN0 )"),
        ("n1i", "nn0p1nn", "", "|- ( N e. NN0 -> ( N + 1 ) e. NN )"),
        ("n1", "syl", "n n1i"),
        ("nzi", "nnne0", "", "|- ( ( N + 1 ) e. NN -> ( N + 1 ) =/= 0 )"),
        ("nz", "syl", "n1 nzi"),
        ("npi", "nnnn0", "", "|- ( ( N + 1 ) e. NN -> ( N + 1 ) e. NN0 )"),
        ("np", "syl", "n1 npi"),
        ("cfi", "coeconst", "",
         f"|- ( ( A e. CC /\\ ( N + 1 ) e. NN0 ) -> ( {CK} ` ( N + 1 ) ) = "
         "if ( ( N + 1 ) = 0 , A , 0 ) )"),
        ("cf", "syl2anc", "a np cfi"),
        ("ifi", "ifnefalse", "",
         "|- ( ( N + 1 ) =/= 0 -> if ( ( N + 1 ) = 0 , A , 0 ) = 0 )"),
        ("if", "syl", "nz ifi"),
        ("qed", "eqtrd", "cf if"),
    ],
)

coeconsthi = dict(
    label="coeconsthi", lean="Polynomial.leadingCoeff__C", module=DDEFS,
    text="The leading coefficient of a constant polynomial is the "
    "constant.  Compare ~ 0dgr and ~ coeconst0 .",
    hyps=[],
    concl=f"|- ( A e. CC -> ( {CK} ` ( deg ` {K} ) ) = A )",
    steps=[
        ("d", "0dgr", "", f"|- ( A e. CC -> ( deg ` {K} ) = 0 )"),
        ("f", "fveq2d", "d",
         f"|- ( A e. CC -> ( {CK} ` ( deg ` {K} ) ) = ( {CK} ` 0 ) )"),
        ("c", "coeconst0", "", f"|- ( A e. CC -> ( {CK} ` 0 ) = A )"),
        ("qed", "eqtrd", "f c"),
    ],
)

PN = "( N e. NN0 /\\ z e. CC )"
dgrxpw = dict(
    label="dgrxpw", lean="Polynomial.natDegree__X__pow", module=DDEFS,
    text="The degree of a power of the variable is the exponent.  Compare "
    "~ dgrid and ~ dgr1term .",
    hyps=[],
    dvlines=["$d z N $."],
    concl=f"|- ( N e. NN0 -> ( deg ` {H} ) = N )",
    steps=[
        eqid("he", H1),
        ("c1", "ax-1cn", ""),
        ("n10", "ax-1ne0", ""),
        ("dgi", "dgr1term", "he",
         f"|- ( ( 1 e. CC /\\ 1 =/= 0 /\\ N e. NN0 ) -> "
         f"( deg ` {H1} ) = N )"),
        ("dg", "mp3an12", "c1 n10 dgi"),
        ("zc", "simpr", "", f"|- ( {PN} -> z e. CC )"),
        ("nz", "simpl", "", f"|- ( {PN} -> N e. NN0 )"),
        ("ec", "expcld", "zc nz"),
        ("ml", "mullidd", "ec"),
        ("heq", "mpteq2dva", "ml", f"|- ( N e. NN0 -> {H1} = {H} )"),
        ("dh", "fveq2d", "heq",
         f"|- ( N e. NN0 -> ( deg ` {H1} ) = ( deg ` {H} ) )"),
        ("qed", "eqtr3d", "dh dg"),
    ],
)

PM = "( N e. NN0 /\\ M e. NN0 )"
PMZ = f"( {PM} /\\ z e. CC )"
coexpw = dict(
    label="coexpw", lean="Polynomial.coeff__X__pow", module=COEFF,
    text="The coefficients of a power of the variable.  Compare "
    "~ coe1term and ~ coeidp .",
    hyps=[],
    dvlines=["$d z N $.", "$d z M $."],
    concl=f"|- ( {PM} -> ( ( coeff ` {H} ) ` M ) = if ( M = N , 1 , 0 ) )",
    steps=[
        eqid("he", H1),
        ("c1", "ax-1cn", ""),
        ("ci", "coe1term", "he",
         f"|- ( ( 1 e. CC /\\ N e. NN0 /\\ M e. NN0 ) -> "
         f"( ( coeff ` {H1} ) ` M ) = if ( M = N , 1 , 0 ) )"),
        ("c", "mp3an1", "c1 ci"),
        ("zc", "simpr", "", f"|- ( {PMZ} -> z e. CC )"),
        ("nz", "simpll", "", f"|- ( {PMZ} -> N e. NN0 )"),
        ("ec", "expcld", "zc nz"),
        ("ml", "mullidd", "ec"),
        ("heq", "mpteq2dva", "ml", f"|- ( {PM} -> {H1} = {H} )"),
        ("cf", "fveq2d", "heq",
         f"|- ( {PM} -> ( coeff ` {H1} ) = ( coeff ` {H} ) )"),
        ("cv", "fveq1d", "cf",
         f"|- ( {PM} -> ( ( coeff ` {H1} ) ` M ) = "
         f"( ( coeff ` {H} ) ` M ) )"),
        ("qed", "eqtr3d", "cv c"),
    ],
)

coeidp1 = dict(
    label="coeidp1", lean="Polynomial.coeff__X__one", module=BASIC,
    text="The coefficient of the variable at degree one is one.  Compare "
    "~ coeidp .",
    hyps=[],
    concl="|- ( ( coeff ` Xp ) ` 1 ) = 1",
    steps=[
        ("o", "1nn0", ""),
        ("ci", "coeidp", "",
         "|- ( 1 e. NN0 -> ( ( coeff ` Xp ) ` 1 ) = if ( 1 = 1 , 1 , 0 ) )"),
        ("c", "ax-mp", "o ci"),
        ("e", "eqid", "", "|- 1 = 1"),
        ("iti", "iftrue", "", "|- ( 1 = 1 -> if ( 1 = 1 , 1 , 0 ) = 1 )"),
        ("it", "ax-mp", "e iti"),
        ("qed", "eqtri", "c it"),
    ],
)

coeidp0 = dict(
    label="coeidp0", lean="Polynomial.coeff__X__zero", module=BASIC,
    text="The constant coefficient of the variable is zero.  Compare "
    "~ coeidp .",
    hyps=[],
    concl="|- ( ( coeff ` Xp ) ` 0 ) = 0",
    steps=[
        ("o", "0nn0", ""),
        ("ci", "coeidp", "",
         "|- ( 0 e. NN0 -> ( ( coeff ` Xp ) ` 0 ) = if ( 0 = 1 , 1 , 0 ) )"),
        ("c", "ax-mp", "o ci"),
        ("ne", "0ne1", ""),
        ("ifi", "ifnefalse", "",
         "|- ( 0 =/= 1 -> if ( 0 = 1 , 1 , 0 ) = 0 )"),
        ("if", "ax-mp", "ne ifi"),
        ("qed", "eqtri", "c if"),
    ],
)

P3 = "( A e. CC /\\ A =/= 0 /\\ F e. ( Poly ` S ) )"
dgrmulc2 = dict(
    label="dgrmulc2", lean="Polynomial.natDegree__mul__C", module=LEMMAS,
    text="Multiplying a polynomial on the right by a nonzero constant does "
    "not change its degree.  Compare ~ dgrmulc .",
    hyps=[],
    dvlines=["$d x y A $.", "$d x y F $.", "$d x y S $."],
    concl=f"|- ( {P3} -> ( deg ` ( F oF x. {K} ) ) = ( deg ` F ) )",
    steps=[
        ("a", "simp1", "", f"|- ( {P3} -> A e. CC )"),
        ("f", "simp3", "", f"|- ( {P3} -> F e. ( Poly ` S ) )"),
        ("ffi", "plyf", "", "|- ( F e. ( Poly ` S ) -> F : CC --> CC )"),
        ("ff", "syl", "f ffi"),
        ("kfi", "fconst6g", "", f"|- ( A e. CC -> {K} : CC --> CC )"),
        ("kf", "syl", "a kfi"),
        ("cx", "cnex", ""),
        ("cxa", "a1i", "cx", f"|- ( {P3} -> CC e. _V )"),
        ("mci", "mulcom", "",
         "|- ( ( x e. CC /\\ y e. CC ) -> ( x x. y ) = ( y x. x ) )"),
        ("mc", "adantl", "mci",
         f"|- ( ( {P3} /\\ ( x e. CC /\\ y e. CC ) ) -> "
         "( x x. y ) = ( y x. x ) )"),
        ("cm", "caofcom", "cxa ff kf mc",
         f"|- ( {P3} -> ( F oF x. {K} ) = ( {K} oF x. F ) )"),
        ("cd", "fveq2d", "cm",
         f"|- ( {P3} -> ( deg ` ( F oF x. {K} ) ) = "
         f"( deg ` ( {K} oF x. F ) ) )"),
        ("dm", "dgrmulc", "",
         f"|- ( {P3} -> ( deg ` ( {K} oF x. F ) ) = ( deg ` F ) )"),
        ("qed", "eqtrd", "cd dm"),
    ],
)

PL = "( F e. ( Poly ` S ) /\\ G e. ( Poly ` S ) /\\ N < M )"
PLX = f"( {PL} /\\ ( x e. CC /\\ y e. CC ) )"
dgraddl = dict(
    label="dgraddl",
    lean="Polynomial.natDegree__add__eq__left__of__natDegree__lt",
    module=OPS,
    text="The degree of a sum of polynomials is the degree of the first "
    "summand when it is larger than the degree of the second.  Compare "
    "~ dgradd2 .",
    hyps=[("1", "|- M = ( deg ` F )"), ("2", "|- N = ( deg ` G )")],
    dvlines=["$d x y F $.", "$d x y G $.", "$d x y M $.", "$d x y N $.",
             "$d x y S $."],
    concl=f"|- ( {PL} -> ( deg ` ( F oF + G ) ) = M )",
    steps=[
        ("f", "simp1", "", f"|- ( {PL} -> F e. ( Poly ` S ) )"),
        ("g", "simp2", "", f"|- ( {PL} -> G e. ( Poly ` S ) )"),
        ("l", "simp3", "", f"|- ( {PL} -> N < M )"),
        ("adi", "dgradd2", "2 1",
         "|- ( ( G e. ( Poly ` S ) /\\ F e. ( Poly ` S ) /\\ N < M ) -> "
         "( deg ` ( G oF + F ) ) = M )"),
        ("ad", "syl3anc", "g f l adi"),
        ("cx", "cnex", ""),
        ("cxa", "a1i", "cx", f"|- ( {PL} -> CC e. _V )"),
        ("ffi", "plyf", "", "|- ( F e. ( Poly ` S ) -> F : CC --> CC )"),
        ("ff", "syl", "f ffi"),
        ("gfi", "plyf", "", "|- ( G e. ( Poly ` S ) -> G : CC --> CC )"),
        ("gf", "syl", "g gfi"),
        ("aci", "addcom", "",
         "|- ( ( x e. CC /\\ y e. CC ) -> ( x + y ) = ( y + x ) )"),
        ("ac", "adantl", "aci", f"|- ( {PLX} -> ( x + y ) = ( y + x ) )"),
        ("cm", "caofcom", "cxa ff gf ac",
         f"|- ( {PL} -> ( F oF + G ) = ( G oF + F ) )"),
        ("cd", "fveq2d", "cm",
         f"|- ( {PL} -> ( deg ` ( F oF + G ) ) = ( deg ` ( G oF + F ) ) )"),
        ("qed", "eqtrd", "cd ad"),
    ],
)

PF = "( F e. ( Poly ` S ) /\\ A e. CC )"
Q1 = f"( {PF} /\\ ( deg ` F ) = 0 )"
Q2 = f"( {PF} /\\ ( deg ` F ) =/= 0 )"
F0 = "( CC X. { ( F ` 0 ) } )"
FA = "( CC X. { ( ( F ` 0 ) + A ) } )"
FK = f"( F oF + {K} )"
dgraddc = dict(
    label="dgraddc", lean="Polynomial.natDegree__add__C", module=OPS,
    text="Adding a constant to a polynomial does not change its degree.  "
    "Compare ~ dgradd2 and ~ 0dgrb .",
    hyps=[],
    dvlines=["$d x y A $.", "$d x y F $.", "$d x y S $."],
    concl=f"|- ( {PF} -> ( deg ` {FK} ) = ( deg ` F ) )",
    steps=[
        ("f", "simpl", "", f"|- ( {PF} -> F e. ( Poly ` S ) )"),
        ("a", "simpr", "", f"|- ( {PF} -> A e. CC )"),
        ("ffi", "plyf", "", "|- ( F e. ( Poly ` S ) -> F : CC --> CC )"),
        ("cx", "cnex", ""),
        # The degree of F is zero, so F is a constant.
        ("f1", "adantr", "f", f"|- ( {Q1} -> F e. ( Poly ` S ) )"),
        ("a1", "adantr", "a", f"|- ( {Q1} -> A e. CC )"),
        ("d0", "simpr", "", f"|- ( {Q1} -> ( deg ` F ) = 0 )"),
        ("cbi", "0dgrb", "",
         f"|- ( F e. ( Poly ` S ) -> ( ( deg ` F ) = 0 <-> F = {F0} ) )"),
        ("cb", "syl", "f1 cbi"),
        ("fk", "mpbid", "d0 cb"),
        ("o1", "oveq1d", "fk", f"|- ( {Q1} -> {FK} = ( {F0} oF + {K} ) )"),
        ("cxa", "a1i", "cx", f"|- ( {Q1} -> CC e. _V )"),
        ("ff", "syl", "f1 ffi"),
        ("z", "0cn", ""),
        ("za", "a1i", "z", f"|- ( {Q1} -> 0 e. CC )"),
        ("f0", "ffvelcdmd", "ff za"),
        ("oc", "ofc12", "cxa f0 a1",
         f"|- ( {Q1} -> ( {F0} oF + {K} ) = {FA} )"),
        ("e1", "eqtrd", "o1 oc"),
        ("dd", "fveq2d", "e1", f"|- ( {Q1} -> ( deg ` {FK} ) = ( deg ` {FA} ) )"),
        ("sc", "addcld", "f0 a1"),
        ("d0ci", "0dgr", "",
         f"|- ( ( ( F ` 0 ) + A ) e. CC -> ( deg ` {FA} ) = 0 )"),
        ("d0c", "syl", "sc d0ci"),
        ("e2", "eqtrd", "dd d0c"),
        ("c1", "eqtr4d", "e2 d0"),
        # The degree of F is positive, larger than that of the constant.
        ("f2", "adantr", "f", f"|- ( {Q2} -> F e. ( Poly ` S ) )"),
        ("a2", "adantr", "a", f"|- ( {Q2} -> A e. CC )"),
        ("dci", "dgrcl", "",
         "|- ( F e. ( Poly ` S ) -> ( deg ` F ) e. NN0 )"),
        ("dc", "syl", "f2 dci"),
        ("dn", "simpr", "", f"|- ( {Q2} -> ( deg ` F ) =/= 0 )"),
        ("nnb", "elnnne0", "",
         "|- ( ( deg ` F ) e. NN <-> "
         "( ( deg ` F ) e. NN0 /\\ ( deg ` F ) =/= 0 ) )"),
        ("nn", "sylanbrc", "dc dn nnb"),
        ("gt", "nngt0d", "nn"),
        ("dki", "0dgr", "", f"|- ( A e. CC -> ( deg ` {K} ) = 0 )"),
        ("dk", "syl", "a2 dki"),
        ("lt", "eqbrtrd", "dk gt"),
        ("ss", "plyssc", "", f"|- ( Poly ` S ) C_ {PC}"),
        ("fci", "sseli", "ss", f"|- ( F e. ( Poly ` S ) -> F e. {PC} )"),
        ("fc", "syl", "f2 fci"),
        ("cs", "ssid", "", "|- CC C_ CC"),
        ("kpi", "plyconst", "",
         f"|- ( ( CC C_ CC /\\ A e. CC ) -> {K} e. {PC} )"),
        ("kp0", "mpan", "cs kpi"),
        ("kp", "syl", "a2 kp0"),
        eqid("me", f"( deg ` {K} )"),
        eqid("ne", "( deg ` F )"),
        ("adi", "dgradd2", "me ne",
         f"|- ( ( {K} e. {PC} /\\ F e. {PC} /\\ "
         f"( deg ` {K} ) < ( deg ` F ) ) -> "
         f"( deg ` ( {K} oF + F ) ) = ( deg ` F ) )"),
        ("ad", "syl3anc", "kp fc lt adi"),
        ("cxb", "a1i", "cx", f"|- ( {Q2} -> CC e. _V )"),
        ("ff2", "syl", "f2 ffi"),
        ("kfi", "fconst6g", "", f"|- ( A e. CC -> {K} : CC --> CC )"),
        ("kf", "syl", "a2 kfi"),
        ("aci", "addcom", "",
         "|- ( ( x e. CC /\\ y e. CC ) -> ( x + y ) = ( y + x ) )"),
        ("ac", "adantl", "aci",
         f"|- ( ( {Q2} /\\ ( x e. CC /\\ y e. CC ) ) -> "
         "( x + y ) = ( y + x ) )"),
        ("cm", "caofcom", "cxb ff2 kf ac",
         f"|- ( {Q2} -> {FK} = ( {K} oF + F ) )"),
        ("cd", "fveq2d", "cm",
         f"|- ( {Q2} -> ( deg ` {FK} ) = ( deg ` ( {K} oF + F ) ) )"),
        ("c2", "eqtrd", "cd ad"),
        ("qed", "pm2.61dane", "c1 c2"),
    ],
)

NK = "( CC X. { ( -u 1 x. A ) } )"
M1 = "( CC X. { -u 1 } )"
dgrsubc = dict(
    label="dgrsubc", lean="Polynomial.natDegree__sub__C", module=OPS,
    text="Subtracting a constant from a polynomial does not change its "
    "degree.  Compare ~ dgraddc .",
    hyps=[],
    concl=f"|- ( {PF} -> ( deg ` ( F oF - {K} ) ) = ( deg ` F ) )",
    steps=[
        ("f", "simpl", "", f"|- ( {PF} -> F e. ( Poly ` S ) )"),
        ("a", "simpr", "", f"|- ( {PF} -> A e. CC )"),
        ("m1", "neg1cn", ""),
        ("m1a", "a1i", "m1", f"|- ( {PF} -> -u 1 e. CC )"),
        ("cx", "cnex", ""),
        ("cxa", "a1i", "cx", f"|- ( {PF} -> CC e. _V )"),
        ("oc", "ofc12", "cxa m1a a",
         f"|- ( {PF} -> ( {M1} oF x. {K} ) = {NK} )"),
        ("o2", "oveq2d", "oc",
         f"|- ( {PF} -> ( F oF + ( {M1} oF x. {K} ) ) = ( F oF + {NK} ) )"),
        ("ffi", "plyf", "", "|- ( F e. ( Poly ` S ) -> F : CC --> CC )"),
        ("ff", "syl", "f ffi"),
        ("kfi", "fconst6g", "", f"|- ( A e. CC -> {K} : CC --> CC )"),
        ("kf", "syl", "a kfi"),
        ("oni", "ofnegsub", "",
         f"|- ( ( CC e. _V /\\ F : CC --> CC /\\ {K} : CC --> CC ) -> "
         f"( F oF + ( {M1} oF x. {K} ) ) = ( F oF - {K} ) )"),
        ("on", "syl3anc", "cxa ff kf oni"),
        ("e1", "eqtr3d", "on o2"),
        ("dd", "fveq2d", "e1",
         f"|- ( {PF} -> ( deg ` ( F oF - {K} ) ) = "
         f"( deg ` ( F oF + {NK} ) ) )"),
        ("ma", "mulcld", "m1a a"),
        ("adi", "dgraddc", "",
         f"|- ( ( F e. ( Poly ` S ) /\\ ( -u 1 x. A ) e. CC ) -> "
         f"( deg ` ( F oF + {NK} ) ) = ( deg ` F ) )"),
        ("ad", "syl2anc", "f ma adi"),
        ("qed", "eqtrd", "dd ad"),
    ],
)


def xpoly(p):
    """Returns steps proving that the variable is a polynomial."""
    return [
        (f"{p}cs", "ssid", "", "|- CC C_ CC"),
        (f"{p}c1", "ax-1cn", ""),
        (f"{p}xpi", "plyid", "",
         f"|- ( ( CC C_ CC /\\ 1 e. CC ) -> Xp e. {PC} )"),
        (f"{p}xp", "mp2an", f"{p}cs {p}c1 {p}xpi"),
    ]


dgrxaddc = dict(
    label="dgrxaddc", lean="Polynomial.natDegree__X__add__C", module=OPS,
    text="The variable plus a constant has degree one.  Compare "
    "~ plyremlem .",
    hyps=[],
    concl=f"|- ( A e. CC -> ( deg ` {XA} ) = 1 )",
    steps=xpoly("v") + [
        ("adi", "dgraddc", "",
         f"|- ( ( Xp e. {PC} /\\ A e. CC ) -> "
         f"( deg ` {XA} ) = ( deg ` Xp ) )"),
        ("ad", "mpan", "vxp adi"),
        ("di", "dgrid", ""),
        ("qed", "eqtrdi", "ad di"),
    ],
)

PH = "( N e. NN0 /\\ A e. CC )"
HK = f"( {H} oF + {K} )"
dgrxpwaddc = dict(
    label="dgrxpwaddc", lean="Polynomial.natDegree__X__pow__add__C",
    module=OPS,
    text="Adding a constant to a power of the variable gives a polynomial "
    "whose degree is the exponent.  Compare ~ dgrxpw and ~ dgraddc .",
    hyps=[],
    dvlines=["$d z N $.", "$d z A $."],
    concl=f"|- ( {PH} -> ( deg ` {HK} ) = N )",
    steps=[
        ("n", "simpl", "", f"|- ( {PH} -> N e. NN0 )"),
        ("a", "simpr", "", f"|- ( {PH} -> A e. CC )"),
        ("cs", "ssid", "", "|- CC C_ CC"),
        ("c1", "ax-1cn", ""),
        ("hpi", "plypow", "",
         f"|- ( ( CC C_ CC /\\ 1 e. CC /\\ N e. NN0 ) -> {H} e. {PC} )"),
        ("hp0", "mp3an12", "cs c1 hpi"),
        ("hp", "syl", "n hp0"),
        ("adi", "dgraddc", "",
         f"|- ( ( {H} e. {PC} /\\ A e. CC ) -> "
         f"( deg ` {HK} ) = ( deg ` {H} ) )"),
        ("ad", "syl2anc", "hp a adi"),
        ("dhi", "dgrxpw", "", f"|- ( N e. NN0 -> ( deg ` {H} ) = N )"),
        ("dh", "syl", "n dhi"),
        ("qed", "eqtrd", "ad dh"),
    ],
)


def nonzero(g, dg):
    """Returns steps from {dg}, ( A e. CC -> ( deg ` g ) = 1 ), to g =/= 0p."""
    return [
        ("one", "ax-1ne0", ""),
        ("onea", "a1i", "one", "|- ( A e. CC -> 1 =/= 0 )"),
        ("n1", "eqnetrd", f"{dg} onea"),
        ("d0", "dgr0", ""),
        ("d0a", "a1i", "d0", "|- ( A e. CC -> ( deg ` 0p ) = 0 )"),
        ("n2", "neeqtrrd", "n1 d0a"),
        ("fv", "fveq2", "", f"|- ( {g} = 0p -> ( deg ` {g} ) = ( deg ` 0p ) )"),
        ("fva", "a1i", "fv",
         f"|- ( A e. CC -> ( {g} = 0p -> ( deg ` {g} ) = ( deg ` 0p ) ) )"),
        ("nc", "necon3d", "fva",
         f"|- ( A e. CC -> ( ( deg ` {g} ) =/= ( deg ` 0p ) -> {g} =/= 0p ) )"),
        ("qed", "mpd", "n2 nc"),
    ]


def remlem():
    """Returns steps ending in dg, that ` Xp - A ` has degree one."""
    return [
        eqid("ge", XS),
        ("pli", "plyremlem", "ge",
         f"|- ( A e. CC -> ( {XS} e. {PC} /\\ ( deg ` {XS} ) = 1 /\\ "
         f"( `' {XS} \" {{ 0 }} ) = {{ A }} ) )"),
        ("dg", "simp2d", "pli"),
    ]


xpsubcn0 = dict(
    label="xpsubcn0", lean="Polynomial.X__sub__C__ne__zero", module=OPS,
    text="The variable minus a constant is not the zero polynomial.  "
    "Compare ~ plyremlem .",
    hyps=[],
    concl=f"|- ( A e. CC -> {XS} =/= 0p )",
    steps=remlem() + nonzero(XS, "dg"),
)

xpaddcn0 = dict(
    label="xpaddcn0", lean="Polynomial.X__add__C__ne__zero", module=OPS,
    text="The variable plus a constant is not the zero polynomial.  "
    "Compare ~ dgrxaddc .",
    hyps=[],
    concl=f"|- ( A e. CC -> {XA} =/= 0p )",
    steps=[
        ("dg", "dgrxaddc", "", f"|- ( A e. CC -> ( deg ` {XA} ) = 1 )"),
    ] + nonzero(XA, "dg"),
)

CX = "( coeff ` Xp )"


def lead(g, oprec, dgsteps, coelab, pm, one):
    """Returns steps for the leading coefficient of Xp op A being one."""
    cg = f"( coeff ` {g} )"
    of = f"( {CX} {oprec} {CK} )"
    return dgsteps + [
        ("f", "fveq2d", "dg",
         f"|- ( A e. CC -> ( {cg} ` ( deg ` {g} ) ) = ( {cg} ` 1 ) )"),
    ] + xpoly("v") + [
        ("kpi", "plyconst", "",
         f"|- ( ( CC C_ CC /\\ A e. CC ) -> {K} e. {PC} )"),
        ("kp", "mpan", "vcs kpi"),
        eqid("xe", CX),
        eqid("ke", CK),
        ("csi", coelab, "xe ke",
         f"|- ( ( Xp e. {PC} /\\ {K} e. {PC} ) -> {cg} = {of} )"),
        ("cs3", "mpan", "vxp csi"),
        ("cs2", "syl", "kp cs3"),
        ("cv", "fveq1d", "cs2",
         f"|- ( A e. CC -> ( {cg} ` 1 ) = ( {of} ` 1 ) )"),
        ("xfi", "coef3", "xe", f"|- ( Xp e. {PC} -> {CX} : NN0 --> CC )"),
        ("xf", "ax-mp", "vxp xfi"),
        ("xfni", "ffn", "", f"|- ( {CX} : NN0 --> CC -> {CX} Fn NN0 )"),
        ("xfn", "ax-mp", "xf xfni"),
        ("xfna", "a1i", "xfn", f"|- ( A e. CC -> {CX} Fn NN0 )"),
        ("kfi", "coef3", "ke", f"|- ( {K} e. {PC} -> {CK} : NN0 --> CC )"),
        ("kf", "syl", "kp kfi"),
        ("kfn", "ffnd", "kf"),
        ("fj", "jca", "xfna kfn",
         f"|- ( A e. CC -> ( {CX} Fn NN0 /\\ {CK} Fn NN0 ) )"),
        ("nx", "nn0ex", ""),
        ("o", "1nn0", ""),
        ("fvi", "fnfvof", "",
         f"|- ( ( ( {CX} Fn NN0 /\\ {CK} Fn NN0 ) /\\ "
         f"( NN0 e. _V /\\ 1 e. NN0 ) ) -> ( {of} ` 1 ) = "
         f"( ( {CX} ` 1 ) {pm} ( {CK} ` 1 ) ) )"),
        ("fv2", "mpanr12", "nx o fvi"),
        ("fv", "syl", "fj fv2"),
        ("k1i", "coeconst", "",
         f"|- ( ( A e. CC /\\ 1 e. NN0 ) -> ( {CK} ` 1 ) = "
         "if ( 1 = 0 , A , 0 ) )"),
        ("k1", "mpan2", "o k1i"),
        ("one", "ax-1ne0", ""),
        ("ifi", "ifnefalse", "",
         "|- ( 1 =/= 0 -> if ( 1 = 0 , A , 0 ) = 0 )"),
        ("if", "ax-mp", "one ifi"),
        ("k0", "eqtrdi", "k1 if"),
        ("x1", "coeidp1", ""),
        ("x1a", "a1i", "x1", f"|- ( A e. CC -> ( {CX} ` 1 ) = 1 )"),
        ("ov", "oveq12d", "x1a k0",
         f"|- ( A e. CC -> ( ( {CX} ` 1 ) {pm} ( {CK} ` 1 ) ) = "
         f"( 1 {pm} 0 ) )"),
        ("s", one, ""),
        ("ov2", "eqtrdi", "ov s"),
        ("e1", "eqtrd", "fv ov2"),
        ("e2", "eqtrd", "cv e1"),
        ("qed", "eqtrd", "f e2"),
    ]


coexsubchi = dict(
    label="coexsubchi", lean="Polynomial.leadingCoeff__X__sub__C",
    module=OPS,
    text="The leading coefficient of the variable minus a constant is one.  "
    "Compare "
    "~ plyremlem .",
    hyps=[],
    concl=f"|- ( A e. CC -> ( ( coeff ` {XS} ) ` ( deg ` {XS} ) ) = 1 )",
    steps=lead(XS, "oF -", remlem(), "coesub", "-", "1m0e1"),
)

coexaddchi = dict(
    label="coexaddchi", lean="Polynomial.leadingCoeff__X__add__C",
    module=OPS,
    text="The leading coefficient of the variable plus a constant is one.  "
    "Compare "
    "~ dgrxaddc .",
    hyps=[],
    concl=f"|- ( A e. CC -> ( ( coeff ` {XA} ) ` ( deg ` {XA} ) ) = 1 )",
    steps=lead(XA, "oF +",
               [("dg", "dgrxaddc", "",
                 f"|- ( A e. CC -> ( deg ` {XA} ) = 1 )")],
               "coeadd", "+", "1p0e1"),
)

ALL = [coeconst, coeconst0, coeconstp1, coeconsthi, dgrxpw, coexpw, coeidp1,
       coeidp0, dgrmulc2, dgraddl, dgraddc, dgrsubc, dgrxaddc, dgrxpwaddc,
       xpsubcn0, xpaddcn0, coexsubchi, coexaddchi]
