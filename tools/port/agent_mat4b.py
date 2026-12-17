"""Square matrices: products of matrices with zero vectors, Mathlib."""
AUTHOR = "opus"
MUL = "Mathlib.Data.Matrix.Mul"
HA = ("a", "|- A = ( N Mat R )")
HM = ("m", "|- .X. = ( R maVecMul <. N , N >. )")
HB = ("b", "|- B = ( Base ` R )")
HZ = ("z", "|- .0. = ( 0g ` R )")
HR = ("r", "|- ( ph -> R e. Ring )")
HN = ("n", "|- ( ph -> N e. Fin )")
V0 = "( N X. { .0. } )"
T = "( .r ` R )"
PI = "( ph /\\ i e. N )"
C = f"( {PI} /\\ j e. N )"
DV = ["$d i j A $.", "$d i j B $.", "$d i j N $.", "$d i j R $.",
      "$d i j .0. $.", "$d i j .X. $.", "$d i j ph $."]


def tail(inner):
    """Steps from ( C -> inner = .0. ) as e1 and the value mv to the end."""
    return [
        ("mp", "mpteq2dva", "e1",
         f"|- ( {PI} -> ( j e. N |-> {inner} ) = ( j e. N |-> .0. ) )"),
        ("g1", "oveq2d", "mp",
         f"|- ( {PI} -> ( R gsum ( j e. N |-> {inner} ) ) = "
         "( R gsum ( j e. N |-> .0. ) ) )"),
        ("rmi", "ringmnd", "", "|- ( R e. Ring -> R e. Mnd )"),
        ("rm", "syl", "r rmi"),
        ("rmc", "adantr", "rm", f"|- ( {PI} -> R e. Mnd )"),
        ("nc", "adantr", "n", f"|- ( {PI} -> N e. Fin )"),
        ("gzi", "gsumz", "z",
         "|- ( ( R e. Mnd /\\ N e. Fin ) -> "
         "( R gsum ( j e. N |-> .0. ) ) = .0. )"),
        ("gz", "syl2anc", "rmc nc gzi"),
        ("e2", "eqtrd", "g1 gz"),
        ("mp2", "mpteq2dva", "e2",
         f"|- ( ph -> ( i e. N |-> ( R gsum ( j e. N |-> {inner} ) ) ) = "
         "( i e. N |-> .0. ) )"),
        ("e3", "eqtrd", "mv mp2"),
        ("fm", "fconstmpt", "", f"|- {V0} = ( i e. N |-> .0. )"),
        ("qed", "eqtr4di", "e3 fm"),
    ]


CTX = [
    ("rc0", "adantr", "r", f"|- ( {PI} -> R e. Ring )"),
    ("rc", "adantr", "rc0", f"|- ( {C} -> R e. Ring )"),
    ("in", "simplr", "", f"|- ( {C} -> i e. N )"),
    ("jn", "simpr", "", f"|- ( {C} -> j e. N )"),
    ("te", "eqid", "", f"|- {T} = {T}"),
]

IN0 = f"( ( i X j ) {T} ( {V0} ` j ) )"
mavmul0v = dict(
    label="mavmul0v", lean="Matrix.mulVec__zero", module=MUL,
    text="The product of a square matrix with the zero vector is the zero "
    "vector.",
    hyps=[HA, HM, HB, HZ, HR, HN, ("x", "|- ( ph -> X e. ( Base ` A ) )")],
    concl=f"|- ( ph -> ( X .X. {V0} ) = {V0} )",
    dvlines=DV + ["$d i j X $."],
    steps=CTX + [
        ("zci", "ring0cl", "b z", "|- ( R e. Ring -> .0. e. B )"),
        ("zc", "syl", "r zci"),
        ("fci", "fconst6g", "", f"|- ( .0. e. B -> {V0} : N --> B )"),
        ("fc", "syl", "zc fci"),
        ("bv", "fvexi", "b", "|- B e. _V"),
        ("bvd", "a1i", "bv", "|- ( ph -> B e. _V )"),
        ("yv", "elmapdd", "bvd n fc", f"|- ( ph -> {V0} e. ( B ^m N ) )"),
        ("mv", "mavmulval", "a m b te r n x yv",
         f"|- ( ph -> ( X .X. {V0} ) = ( i e. N |-> "
         f"( R gsum ( j e. N |-> {IN0} ) ) ) )"),
        ("c00", "adantr", "zc", f"|- ( {PI} -> .0. e. B )"),
        ("c0", "adantr", "c00", f"|- ( {C} -> .0. e. B )"),
        ("fvi", "fvconst2g", "",
         f"|- ( ( .0. e. B /\\ j e. N ) -> ( {V0} ` j ) = .0. )"),
        ("fv", "syl2anc", "c0 jn fvi"),
        ("o1", "oveq2d", "fv",
         f"|- ( {C} -> {IN0} = ( ( i X j ) {T} .0. ) )"),
        ("x0", "adantr", "x", f"|- ( {PI} -> X e. ( Base ` A ) )"),
        ("xc", "adantr", "x0", f"|- ( {C} -> X e. ( Base ` A ) )"),
        ("eli", "matecl", "a b",
         "|- ( ( i e. N /\\ j e. N /\\ X e. ( Base ` A ) ) -> "
         "( i X j ) e. B )"),
        ("el", "syl3anc", "in jn xc eli"),
        ("rzi", "ringrz", "b te z",
         f"|- ( ( R e. Ring /\\ ( i X j ) e. B ) -> "
         f"( ( i X j ) {T} .0. ) = .0. )"),
        ("rz", "syl2anc", "rc el rzi"),
        ("e1", "eqtrd", "o1 rz"),
    ] + tail(IN0),
)

Z = "( 0g ` A )"
INZ = f"( ( i {Z} j ) {T} ( Y ` j ) )"
NR = "( N e. Fin /\\ R e. Ring )"
mavmul0m = dict(
    label="0mavmul", lean="Matrix.zero__mulVec", module=MUL,
    text="The product of the zero square matrix with a vector is the zero "
    "vector.",
    hyps=[HA, HM, HB, HZ, HR, HN, ("y", "|- ( ph -> Y e. ( B ^m N ) )")],
    concl=f"|- ( ph -> ( {Z} .X. Y ) = {V0} )",
    dvlines=DV + ["$d i j Y $."],
    steps=CTX + [
        ("nr", "jca", "n r", f"|- ( ph -> {NR} )"),
        ("rai", "matring", "a", f"|- ( {NR} -> A e. Ring )"),
        ("ra", "syl", "nr rai"),
        ("ae", "eqid", "", "|- ( Base ` A ) = ( Base ` A )"),
        ("ze", "eqid", "", f"|- {Z} = {Z}"),
        ("zai", "ring0cl", "ae ze",
         f"|- ( A e. Ring -> {Z} e. ( Base ` A ) )"),
        ("za", "syl", "ra zai"),
        ("mv", "mavmulval", "a m b te r n za y",
         f"|- ( ph -> ( {Z} .X. Y ) = ( i e. N |-> "
         f"( R gsum ( j e. N |-> {INZ} ) ) ) )"),
        ("nr0", "adantr", "nr", f"|- ( {PI} -> {NR} )"),
        ("nrc", "adantr", "nr0", f"|- ( {C} -> {NR} )"),
        ("ij", "jca", "in jn", f"|- ( {C} -> ( i e. N /\\ j e. N ) )"),
        ("m0i", "mat0ov", "a z",
         f"|- ( ( {NR} /\\ ( i e. N /\\ j e. N ) ) -> "
         f"( i {Z} j ) = .0. )"),
        ("m0", "syl2anc", "nrc ij m0i"),
        ("o1", "oveq1d", "m0",
         f"|- ( {C} -> {INZ} = ( .0. {T} ( Y ` j ) ) )"),
        ("yfi", "elmapi", "",
         "|- ( Y e. ( B ^m N ) -> Y : N --> B )"),
        ("yf", "syl", "y yfi"),
        ("yf0", "adantr", "yf", f"|- ( {PI} -> Y : N --> B )"),
        ("yfc", "adantr", "yf0", f"|- ( {C} -> Y : N --> B )"),
        ("yj", "ffvelcdmd", "yfc jn", f"|- ( {C} -> ( Y ` j ) e. B )"),
        ("lzi", "ringlz", "b te z",
         f"|- ( ( R e. Ring /\\ ( Y ` j ) e. B ) -> "
         f"( .0. {T} ( Y ` j ) ) = .0. )"),
        ("lz", "syl2anc", "rc yj lzi"),
        ("e1", "eqtrd", "o1 lz"),
    ] + tail(INZ),
)

HP = ("p", "|- .+ = ( +g ` R )")
HZV = ("z", "|- ( ph -> Z e. ( B ^m N ) )")
DV2 = [f"$d i j {v} $." for v in ("X", "Y", "Z", ".+")]


def split(lhs, inl, p1, p2, u, v):
    """From e1: ( C -> inl = ( p1 .+ p2 ) ), c1, c2, mv, mv1, mv2."""
    g1 = f"( R gsum ( j e. N |-> {p1} ) )"
    g2 = f"( R gsum ( j e. N |-> {p2} ) )"
    return [
        ("mp", "mpteq2dva", "e1",
         f"|- ( {PI} -> ( j e. N |-> {inl} ) = "
         f"( j e. N |-> ( {p1} .+ {p2} ) ) )"),
        ("g1", "oveq2d", "mp",
         f"|- ( {PI} -> ( R gsum ( j e. N |-> {inl} ) ) = "
         f"( R gsum ( j e. N |-> ( {p1} .+ {p2} ) ) ) )"),
        ("cmi", "ringcmn", "", "|- ( R e. Ring -> R e. CMnd )"),
        ("cm", "syl", "r cmi"),
        ("cmc", "adantr", "cm", f"|- ( {PI} -> R e. CMnd )"),
        ("nc", "adantr", "n", f"|- ( {PI} -> N e. Fin )"),
        ("f1e", "eqid", "",
         f"|- ( j e. N |-> {p1} ) = ( j e. N |-> {p1} )"),
        ("f2e", "eqid", "",
         f"|- ( j e. N |-> {p2} ) = ( j e. N |-> {p2} )"),
        ("gs", "gsummptfidmadd", "b p cmc nc c1 c2 f1e f2e",
         f"|- ( {PI} -> ( R gsum ( j e. N |-> ( {p1} .+ {p2} ) ) ) = "
         f"( {g1} .+ {g2} ) )"),
        ("e2", "eqtrd", "g1 gs"),
        ("mp2", "mpteq2dva", "e2",
         f"|- ( ph -> ( i e. N |-> ( R gsum ( j e. N |-> {inl} ) ) ) = "
         f"( i e. N |-> ( {g1} .+ {g2} ) ) )"),
        ("e3", "eqtrd", "mv mp2"),
        ("o1", "ovexd", "", f"|- ( {PI} -> {g1} e. _V )"),
        ("o2", "ovexd", "", f"|- ( {PI} -> {g2} e. _V )"),
        ("of", "offval2", "n o1 o2 mv1 mv2",
         f"|- ( ph -> ( {u} oF .+ {v} ) = "
         f"( i e. N |-> ( {g1} .+ {g2} ) ) )"),
        ("qed", "eqtr4d", "e3 of"),
    ]


def ent(v, src):
    """Steps giving ( C -> ( i V j ) e. B ) as step el<v>."""
    return [
        (f"x0{v}", "adantr", src, f"|- ( {PI} -> {v} e. ( Base ` A ) )"),
        (f"xc{v}", "adantr", f"x0{v}", f"|- ( {C} -> {v} e. ( Base ` A ) )"),
        (f"eli{v}", "matecl", "a b",
         f"|- ( ( i e. N /\\ j e. N /\\ {v} e. ( Base ` A ) ) -> "
         f"( i {v} j ) e. B )"),
        (f"el{v}", "syl3anc", f"in jn xc{v} eli{v}"),
    ]


def vent(v, src):
    """Steps giving ( ph -> V : N --> B ) as f<v>, ( C -> ( V ` j ) e. B )."""
    return [
        (f"fi{v}", "elmapi", "", f"|- ( {v} e. ( B ^m N ) -> {v} : N --> B )"),
        (f"f{v}", "syl", f"{src} fi{v}"),
        (f"f0{v}", "adantr", f"f{v}", f"|- ( {PI} -> {v} : N --> B )"),
        (f"fc{v}", "adantr", f"f0{v}", f"|- ( {C} -> {v} : N --> B )"),
        (f"vj{v}", "ffvelcdmd", f"fc{v} jn", f"|- ( {C} -> ( {v} ` j ) e. B )"),
    ]


def prod(name, l, r, lc, rc):
    """Steps giving ( C -> ( l .x. r ) e. B ) as step name."""
    return [
        (name + "i", "ringcl", "b te",
         f"|- ( ( R e. Ring /\\ {l} e. B /\\ {r} e. B ) -> "
         f"( {l} {T} {r} ) e. B )"),
        (name, "syl3anc", f"rc {lc} {rc} {name}i"),
    ]


def gs(p):
    return f"( R gsum ( j e. N |-> {p} ) )"


YZ = "( Y oF .+ Z )"
IND = f"( ( i X j ) {T} ( {YZ} ` j ) )"
PY = f"( ( i X j ) {T} ( Y ` j ) )"
PZ = f"( ( i X j ) {T} ( Z ` j ) )"
mavmuldi = dict(
    label="mavmuldi", lean="Matrix.mulVec__add", module=MUL,
    text="The product of a square matrix with a sum of vectors is the sum of "
    "the products.",
    hyps=[HA, HM, HB, HP, HR, HN, ("x", "|- ( ph -> X e. ( Base ` A ) )"),
          ("y", "|- ( ph -> Y e. ( B ^m N ) )"), HZV],
    concl=f"|- ( ph -> ( X .X. {YZ} ) = ( ( X .X. Y ) oF .+ ( X .X. Z ) ) )",
    dvlines=[f"$d x y {v} $." for v in
             ("B", "N", "R", "X", "Y", "Z", ".+", "ph")] + DV + DV2,
    steps=CTX + ent("X", "x") + vent("Y", "y") + vent("Z", "z") + [
        ("ad", "ringacl", "b p",
         "|- ( ( R e. Ring /\\ x e. B /\\ y e. B ) -> ( x .+ y ) e. B )"),
        ("ad3", "3expb", "ad",
         "|- ( ( R e. Ring /\\ ( x e. B /\\ y e. B ) ) -> "
         "( x .+ y ) e. B )"),
        ("ad2", "sylan", "r ad3",
         "|- ( ( ph /\\ ( x e. B /\\ y e. B ) ) -> ( x .+ y ) e. B )"),
        ("in2", "inidm", "", "|- ( N i^i N ) = N"),
        ("sf", "off", "ad2 fY fZ n n in2", f"|- ( ph -> {YZ} : N --> B )"),
        ("bv", "fvexi", "b", "|- B e. _V"),
        ("bvd", "a1i", "bv", "|- ( ph -> B e. _V )"),
        ("sm", "elmapdd", "bvd n sf", f"|- ( ph -> {YZ} e. ( B ^m N ) )"),
        ("mv", "mavmulval", "a m b te r n x sm",
         f"|- ( ph -> ( X .X. {YZ} ) = ( i e. N |-> {gs(IND)} ) )"),
        ("mv1", "mavmulval", "a m b te r n x y",
         f"|- ( ph -> ( X .X. Y ) = ( i e. N |-> {gs(PY)} ) )"),
        ("mv2", "mavmulval", "a m b te r n x z",
         f"|- ( ph -> ( X .X. Z ) = ( i e. N |-> {gs(PZ)} ) )"),
        ("fny", "ffnd", "fcY", f"|- ( {C} -> Y Fn N )"),
        ("fnz", "ffnd", "fcZ", f"|- ( {C} -> Z Fn N )"),
        ("fnyz", "jca", "fny fnz", f"|- ( {C} -> ( Y Fn N /\\ Z Fn N ) )"),
        ("n0", "adantr", "n", f"|- ( {PI} -> N e. Fin )"),
        ("nc0", "adantr", "n0", f"|- ( {C} -> N e. Fin )"),
        ("nj", "jca", "nc0 jn", f"|- ( {C} -> ( N e. Fin /\\ j e. N ) )"),
        ("fvi", "fnfvof", "",
         "|- ( ( ( Y Fn N /\\ Z Fn N ) /\\ ( N e. Fin /\\ j e. N ) ) -> "
         f"( {YZ} ` j ) = ( ( Y ` j ) .+ ( Z ` j ) ) )"),
        ("fv", "syl2anc", "fnyz nj fvi"),
        ("o1", "oveq2d", "fv",
         f"|- ( {C} -> {IND} = "
         f"( ( i X j ) {T} ( ( Y ` j ) .+ ( Z ` j ) ) ) )"),
        ("dii", "ringdi", "b p te",
         "|- ( ( R e. Ring /\\ ( ( i X j ) e. B /\\ ( Y ` j ) e. B /\\ "
         "( Z ` j ) e. B ) ) -> "
         f"( ( i X j ) {T} ( ( Y ` j ) .+ ( Z ` j ) ) ) = "
         f"( {PY} .+ {PZ} ) )"),
        ("el3", "3jca", "elX vjY vjZ",
         "|- ( " + C + " -> ( ( i X j ) e. B /\\ ( Y ` j ) e. B /\\ "
         "( Z ` j ) e. B ) )"),
        ("di", "syl2anc", "rc el3 dii"),
        ("e1", "eqtrd", "o1 di"),
    ] + prod("c1", "( i X j )", "( Y ` j )", "elX", "vjY")
      + prod("c2", "( i X j )", "( Z ` j )", "elX", "vjZ")
      + split(f"( X .X. {YZ} )", IND, PY, PZ, "( X .X. Y )", "( X .X. Z )"),
)

XY = "( X .+b Y )"
INR = f"( ( i {XY} j ) {T} ( Z ` j ) )"
QX = f"( ( i X j ) {T} ( Z ` j ) )"
QY = f"( ( i Y j ) {T} ( Z ` j ) )"
BA = "( Base ` A )"
mavmuldir = dict(
    label="mavmuldir", lean="Matrix.add__mulVec", module=MUL,
    text="The product of a sum of square matrices with a vector is the sum "
    "of the products.",
    hyps=[HA, HM, HB, HP, ("q", "|- .+b = ( +g ` A )"), HR, HN,
          ("x", "|- ( ph -> X e. ( Base ` A ) )"),
          ("y", "|- ( ph -> Y e. ( Base ` A ) )"), HZV],
    concl=f"|- ( ph -> ( {XY} .X. Z ) = ( ( X .X. Z ) oF .+ ( Y .X. Z ) ) )",
    dvlines=DV + DV2 + ["$d i j .+b $."],
    steps=CTX + ent("X", "x") + ent("Y", "y") + vent("Z", "z") + [
        ("gi", "matgrp", "a", "|- ( ( N e. Fin /\\ R e. Ring ) -> A e. Grp )"),
        ("g", "syl2anc", "n r gi"),
        ("ae", "eqid", "", f"|- {BA} = {BA}"),
        ("sci", "grpcl", "ae q",
         f"|- ( ( A e. Grp /\\ X e. {BA} /\\ Y e. {BA} ) -> {XY} e. {BA} )"),
        ("sc", "syl3anc", "g x y sci"),
        ("mv", "mavmulval", "a m b te r n sc z",
         f"|- ( ph -> ( {XY} .X. Z ) = ( i e. N |-> {gs(INR)} ) )"),
        ("mv1", "mavmulval", "a m b te r n x z",
         f"|- ( ph -> ( X .X. Z ) = ( i e. N |-> {gs(QX)} ) )"),
        ("mv2", "mavmulval", "a m b te r n y z",
         f"|- ( ph -> ( Y .X. Z ) = ( i e. N |-> {gs(QY)} ) )"),
        ("xyc", "jca", "xcX xcY",
         f"|- ( {C} -> ( X e. {BA} /\\ Y e. {BA} ) )"),
        ("ij", "jca", "in jn", f"|- ( {C} -> ( i e. N /\\ j e. N ) )"),
        ("pci", "matplusgcell", "a ae q p",
         f"|- ( ( ( X e. {BA} /\\ Y e. {BA} ) /\\ ( i e. N /\\ j e. N ) ) "
         f"-> ( i {XY} j ) = ( ( i X j ) .+ ( i Y j ) ) )"),
        ("pc", "syl2anc", "xyc ij pci"),
        ("o1", "oveq1d", "pc",
         f"|- ( {C} -> {INR} = "
         f"( ( ( i X j ) .+ ( i Y j ) ) {T} ( Z ` j ) ) )"),
        ("dii", "ringdir", "b p te",
         "|- ( ( R e. Ring /\\ ( ( i X j ) e. B /\\ ( i Y j ) e. B /\\ "
         "( Z ` j ) e. B ) ) -> "
         f"( ( ( i X j ) .+ ( i Y j ) ) {T} ( Z ` j ) ) = "
         f"( {QX} .+ {QY} ) )"),
        ("el3", "3jca", "elX elY vjZ",
         "|- ( " + C + " -> ( ( i X j ) e. B /\\ ( i Y j ) e. B /\\ "
         "( Z ` j ) e. B ) )"),
        ("di", "syl2anc", "rc el3 dii"),
        ("e1", "eqtrd", "o1 di"),
    ] + prod("c1", "( i X j )", "( Z ` j )", "elX", "vjZ")
      + prod("c2", "( i Y j )", "( Z ` j )", "elY", "vjZ")
      + split(f"( {XY} .X. Z )", INR, QX, QY, "( X .X. Z )", "( Y .X. Z )"),
)

ALL = [mavmul0v, mavmul0m, mavmuldi, mavmuldir]
