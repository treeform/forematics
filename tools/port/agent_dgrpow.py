"""Degrees of powers and root counts of complex polynomials, from Mathlib."""
AUTHOR = "opus"
DOMAIN = "Mathlib.Algebra.Polynomial.Degree.Domain"
ROOTS = "Mathlib.Algebra.Polynomial.Roots"
OPS = "Mathlib.Algebra.Polynomial.Degree.Operations"

PS = "( F e. ( Poly ` S ) /\\ N e. NN0 )"
H = "( z e. CC |-> ( z ^ N ) )"
H1 = "( z e. CC |-> ( 1 x. ( z ^ N ) ) )"
PW = "( x e. CC |-> ( ( F ` x ) ^ N ) )"
PZ = f"( {PS} /\\ z e. CC )"
PX = f"( {PS} /\\ x e. CC )"
PC = "( Poly ` CC )"

dgrpow = dict(
    label="dgrpow", lean="Polynomial.natDegree__pow", module=DOMAIN,
    text="The degree of a power of a polynomial is the exponent times the "
    "degree of the polynomial.  Compare ~ dgrcolem1 , which requires "
    "positive exponent and degree.",
    hyps=[],
    dvlines=["$d x z F $.", "$d x z N $.", "$d x z S $."],
    concl=f"|- ( {PS} -> ( deg ` {PW} ) = ( N x. ( deg ` F ) ) )",
    steps=[
        ("f", "simpl", "", f"|- ( {PS} -> F e. ( Poly ` S ) )"),
        ("n", "simpr", "", f"|- ( {PS} -> N e. NN0 )"),
        ("ss", "plyssc", "", f"|- ( Poly ` S ) C_ {PC}"),
        ("fci", "sseli", "ss", f"|- ( F e. ( Poly ` S ) -> F e. {PC} )"),
        ("fc", "syl", "f fci"),
        ("cs", "ssid", "", "|- CC C_ CC"),
        ("c1", "ax-1cn", ""),
        ("hpi", "plypow", "",
         f"|- ( ( CC C_ CC /\\ 1 e. CC /\\ N e. NN0 ) -> {H} e. {PC} )"),
        ("hp0", "mp3an12", "cs c1 hpi"),
        ("hp", "syl", "n hp0"),
        ("he", "eqid", "", f"|- {H1} = {H1}"),
        ("n10", "ax-1ne0", ""),
        ("dgi", "dgr1term", "he",
         f"|- ( ( 1 e. CC /\\ 1 =/= 0 /\\ N e. NN0 ) -> "
         f"( deg ` {H1} ) = N )"),
        ("dg0", "mp3an12", "c1 n10 dgi"),
        ("dg", "syl", "n dg0"),
        ("zc", "simpr", "", f"|- ( {PZ} -> z e. CC )"),
        ("nz", "adantr", "n", f"|- ( {PZ} -> N e. NN0 )"),
        ("ec", "expcld", "zc nz"),
        ("ml", "mullidd", "ec"),
        ("heq", "mpteq2dva", "ml", f"|- ( {PS} -> {H1} = {H} )"),
        ("dh", "fveq2d", "heq",
         f"|- ( {PS} -> ( deg ` {H1} ) = ( deg ` {H} ) )"),
        ("dh2", "eqtr3d", "dh dg"),
        ("me", "eqid", "", f"|- ( deg ` {H} ) = ( deg ` {H} )"),
        ("ne", "eqid", "", "|- ( deg ` F ) = ( deg ` F )"),
        ("co", "dgrco", "me ne hp fc",
         f"|- ( {PS} -> ( deg ` ( {H} o. F ) ) = "
         f"( ( deg ` {H} ) x. ( deg ` F ) ) )"),
        ("co2", "oveq1d", "dh2",
         f"|- ( {PS} -> ( ( deg ` {H} ) x. ( deg ` F ) ) = "
         "( N x. ( deg ` F ) ) )"),
        ("co3", "eqtrd", "co co2"),
        ("ffi", "plyf", "", f"|- ( F e. ( Poly ` S ) -> F : CC --> CC )"),
        ("ff", "syl", "f ffi"),
        ("fv", "ffvelcdmda", "ff", f"|- ( {PX} -> ( F ` x ) e. CC )"),
        ("fm", "feqmptd", "ff",
         f"|- ( {PS} -> F = ( x e. CC |-> ( F ` x ) ) )"),
        ("hm", "eqidd", "", f"|- ( {PS} -> {H} = {H} )"),
        ("sb", "oveq1", "",
         "|- ( z = ( F ` x ) -> ( z ^ N ) = ( ( F ` x ) ^ N ) )"),
        ("cm", "fmptco", "fv fm hm sb",
         f"|- ( {PS} -> ( {H} o. F ) = {PW} )"),
        ("cd", "fveq2d", "cm",
         f"|- ( {PS} -> ( deg ` ( {H} o. F ) ) = ( deg ` {PW} ) )"),
        ("qed", "eqtr3d", "cd co3"),
    ],
)

P3 = "( F e. ( Poly ` S ) /\\ A C_ R /\\ ( deg ` F ) < ( # ` A ) )"
PN = f"( {P3} /\\ F =/= 0p )"
fta1eq0 = dict(
    label="fta1eq0",
    lean="Polynomial.eq__zero__of__natDegree__lt__card__of__eval__eq__zero'",
    module=ROOTS,
    text="A complex polynomial with more roots than its degree is the zero "
    "polynomial.  Contrapositive of ~ fta1 .",
    hyps=[("1", "|- R = ( `' F \" { 0 } )")],
    concl=f"|- ( {P3} -> F = 0p )",
    steps=[
        ("f", "simp1", "", f"|- ( {P3} -> F e. ( Poly ` S ) )"),
        ("s", "simp2", "", f"|- ( {P3} -> A C_ R )"),
        ("l", "simp3", "", f"|- ( {P3} -> ( deg ` F ) < ( # ` A ) )"),
        ("f2", "adantr", "f", f"|- ( {PN} -> F e. ( Poly ` S ) )"),
        ("s2", "adantr", "s", f"|- ( {PN} -> A C_ R )"),
        ("l2", "adantr", "l", f"|- ( {PN} -> ( deg ` F ) < ( # ` A ) )"),
        ("fn", "simpr", "", f"|- ( {PN} -> F =/= 0p )"),
        ("fai", "fta1", "1",
         "|- ( ( F e. ( Poly ` S ) /\\ F =/= 0p ) -> "
         "( R e. Fin /\\ ( # ` R ) <_ ( deg ` F ) ) )"),
        ("fa", "syl2anc", "f2 fn fai"),
        ("rf", "simpld", "fa"),
        ("rl", "simprd", "fa"),
        ("hsi", "hashss", "",
         "|- ( ( R e. Fin /\\ A C_ R ) -> ( # ` A ) <_ ( # ` R ) )"),
        ("hs", "syl2anc", "rf s2 hsi"),
        ("aei", "ssexg", "", "|- ( ( A C_ R /\\ R e. Fin ) -> A e. _V )"),
        ("ae", "syl2anc", "s2 rf aei"),
        ("axi", "hashxrcl", "", "|- ( A e. _V -> ( # ` A ) e. RR* )"),
        ("ax", "syl", "ae axi"),
        ("rxi", "hashxrcl", "", "|- ( R e. Fin -> ( # ` R ) e. RR* )"),
        ("rx", "syl", "rf rxi"),
        ("dci", "dgrcl", "",
         "|- ( F e. ( Poly ` S ) -> ( deg ` F ) e. NN0 )"),
        ("dc", "syl", "f2 dci"),
        ("dr", "nn0red", "dc"),
        ("dx", "rexrd", "dr"),
        ("t1", "xrletrd", "ax rx dx hs rl"),
        ("t2", "xrlelttrd", "ax dx ax t1 l2"),
        ("nli", "xrltnr", "",
         "|- ( ( # ` A ) e. RR* -> -. ( # ` A ) < ( # ` A ) )"),
        ("nl", "syl", "ax nli"),
        ("pm", "pm2.65da", "t2 nl"),
        ("ne", "nne", "", "|- ( -. F =/= 0p <-> F = 0p )"),
        ("qed", "sylib", "pm ne"),
    ],
)

NG = "( ( CC X. { -u 1 } ) oF x. G )"
HM = ("1", "|- M = ( deg ` F )")
HN = ("2", "|- N = ( deg ` G )")


def eqid_step(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def substeps(p3):
    """Returns steps writing the difference as a sum with -1 times G."""
    return [
        ("f", "simp1", "", f"|- ( {p3} -> F e. ( Poly ` S ) )"),
        ("g", "simp2", "", f"|- ( {p3} -> G e. ( Poly ` S ) )"),
        ("ss", "plyssc", "", f"|- ( Poly ` S ) C_ {PC}"),
        ("fci", "sseli", "ss", f"|- ( F e. ( Poly ` S ) -> F e. {PC} )"),
        ("fc", "syl", "f fci"),
        ("gci", "sseli", "ss", f"|- ( G e. ( Poly ` S ) -> G e. {PC} )"),
        ("gc", "syl", "g gci"),
        ("cs", "ssid", "", "|- CC C_ CC"),
        ("m1", "neg1cn", ""),
        ("kpi", "plyconst", "",
         "|- ( ( CC C_ CC /\\ -u 1 e. CC ) -> "
         f"( CC X. {{ -u 1 }} ) e. {PC} )"),
        ("kp", "mp2an", "cs m1 kpi"),
        ("npi", "plymulcl", "",
         f"|- ( ( ( CC X. {{ -u 1 }} ) e. {PC} /\\ G e. {PC} ) -> "
         f"{NG} e. {PC} )"),
        ("np0", "mpan", "kp npi"),
        ("np", "syl", "gc np0"),
        ("m0", "neg1ne0", ""),
        ("dmi", "dgrmulc", "",
         "|- ( ( -u 1 e. CC /\\ -u 1 =/= 0 /\\ G e. ( Poly ` S ) ) -> "
         f"( deg ` {NG} ) = ( deg ` G ) )"),
        ("dm0", "mp3an12", "m1 m0 dmi"),
        ("dm", "syl", "g dm0"),
        ("n2", "eqcomi", "2", "|- ( deg ` G ) = N"),
        ("dn", "eqtrdi", "dm n2"),
        ("cx", "cnex", ""),
        ("cxa", "a1i", "cx", f"|- ( {p3} -> CC e. _V )"),
        ("ffi", "plyf", "", "|- ( F e. ( Poly ` S ) -> F : CC --> CC )"),
        ("ff", "syl", "f ffi"),
        ("gfi", "plyf", "", "|- ( G e. ( Poly ` S ) -> G : CC --> CC )"),
        ("gf", "syl", "g gfi"),
        ("oni", "ofnegsub", "",
         "|- ( ( CC e. _V /\\ F : CC --> CC /\\ G : CC --> CC ) -> "
         f"( F oF + {NG} ) = ( F oF - G ) )"),
        ("on", "syl3anc", "cxa ff gf oni"),
        ("fv", "fveq2d", "on",
         f"|- ( {p3} -> ( deg ` ( F oF + {NG} ) ) = "
         "( deg ` ( F oF - G ) ) )"),
        eqid_step("ne", f"( deg ` {NG} )"),
    ]


PR = "( F e. ( Poly ` S ) /\\ G e. ( Poly ` S ) /\\ M < N )"
dgrsubr = dict(
    label="dgrsubr",
    lean="Polynomial.degree__sub__eq__right__of__degree__lt", module=OPS,
    text="The degree of a difference of polynomials is the degree of the "
    "subtrahend when it is larger than the degree of the minuend.  Compare "
    "~ dgradd2 .",
    hyps=[HM, HN],
    concl=f"|- ( {PR} -> ( deg ` ( F oF - G ) ) = N )",
    steps=substeps(PR) + [
        ("l", "simp3", "", f"|- ( {PR} -> M < N )"),
        ("lt", "breqtrrd", "l dn"),
        ("adi", "dgradd2", "1 ne",
         f"|- ( ( F e. {PC} /\\ {NG} e. {PC} /\\ M < ( deg ` {NG} ) ) -> "
         f"( deg ` ( F oF + {NG} ) ) = ( deg ` {NG} ) )"),
        ("ad", "syl3anc", "fc np lt adi"),
        ("e1", "eqtr3d", "fv ad"),
        ("qed", "eqtrd", "e1 dn"),
    ],
)

PL = "( F e. ( Poly ` S ) /\\ G e. ( Poly ` S ) /\\ N < M )"
PLX = f"( {PL} /\\ ( x e. CC /\\ y e. CC ) )"
dgrsubl = dict(
    label="dgrsubl",
    lean="Polynomial.degree__sub__eq__left__of__degree__lt", module=OPS,
    text="The degree of a difference of polynomials is the degree of the "
    "minuend when it is larger than the degree of the subtrahend.  Compare "
    "~ dgradd2 .",
    hyps=[HM, HN],
    dvlines=["$d x y F $.", "$d x y G $.", "$d x y M $.", "$d x y N $.",
             "$d x y S $."],
    concl=f"|- ( {PL} -> ( deg ` ( F oF - G ) ) = M )",
    steps=substeps(PL) + [
        ("l", "simp3", "", f"|- ( {PL} -> N < M )"),
        ("lt", "eqbrtrd", "dn l"),
        ("adi", "dgradd2", "ne 1",
         f"|- ( ( {NG} e. {PC} /\\ F e. {PC} /\\ ( deg ` {NG} ) < M ) -> "
         f"( deg ` ( {NG} oF + F ) ) = M )"),
        ("ad", "syl3anc", "np fc lt adi"),
        ("npf", "plyf", "", f"|- ( {NG} e. {PC} -> {NG} : CC --> CC )"),
        ("nf", "syl", "np npf"),
        ("aci", "addcom", "",
         "|- ( ( x e. CC /\\ y e. CC ) -> ( x + y ) = ( y + x ) )"),
        ("ac", "adantl", "aci", f"|- ( {PLX} -> ( x + y ) = ( y + x ) )"),
        ("cm", "caofcom", "cxa ff nf ac",
         f"|- ( {PL} -> ( F oF + {NG} ) = ( {NG} oF + F ) )"),
        ("cd", "fveq2d", "cm",
         f"|- ( {PL} -> ( deg ` ( F oF + {NG} ) ) = "
         f"( deg ` ( {NG} oF + F ) ) )"),
        ("e1", "eqtr3d", "fv cd"),
        ("qed", "eqtrd", "e1 ad"),
    ],
)

ALL = [dgrpow, fta1eq0, dgrsubr, dgrsubl]
