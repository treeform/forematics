"""Square matrices: products of matrices with negated, subtracted and scaled
vectors, Mathlib."""
from agent_mat4b import (HA, HM, HB, HR, HN, HZV, T, PI, C, DV, DV2, CTX,
                         ent, vent, prod, gs)
AUTHOR = "opus"
MUL = "Mathlib.Data.Matrix.Mul"
HV = ("v", "|- I = ( invg ` R )")
HS = ("s", "|- .- = ( -g ` R )")
BA = "( Base ` A )"
PY = f"( ( i X j ) {T} ( Y ` j ) )"
XY = "( X .X. Y )"


def vmap(v, src, form):
    """Steps giving ( ph -> form e. ( B ^m N ) ) as step src from fV."""
    return [
        ("bv", "fvexi", "b", "|- B e. _V"),
        ("bvd", "a1i", "bv", "|- ( ph -> B e. _V )"),
        (src, "elmapdd", f"bvd n f{v}", f"|- ( ph -> {form} e. ( B ^m N ) )"),
    ]


def negtail(inner):
    """From e1: ( C -> inner = ( I ` PY ) ) and mv for the vector product
    on the left, steps to ( ph -> lhs = ( I o. ( X .X. Y ) ) )."""
    return [
        ("mp", "mpteq2dva", "e1",
         f"|- ( {PI} -> ( j e. N |-> {inner} ) = "
         f"( j e. N |-> ( I ` {PY} ) ) )"),
        ("g1", "oveq2d", "mp",
         f"|- ( {PI} -> {gs(inner)} = ( R gsum ( j e. N |-> "
         f"( I ` {PY} ) ) ) )"),
        ("cmi", "ringcmn", "", "|- ( R e. Ring -> R e. CMnd )"),
        ("cm", "syl", "r cmi"),
        ("cmc", "adantr", "cm", f"|- ( {PI} -> R e. CMnd )"),
        ("rmi", "ringmnd", "", "|- ( R e. Ring -> R e. Mnd )"),
        ("rm", "syl", "r rmi"),
        ("rmc", "adantr", "rm", f"|- ( {PI} -> R e. Mnd )"),
        ("nc", "adantr", "n", f"|- ( {PI} -> N e. Fin )"),
        ("abi", "ringabl", "", "|- ( R e. Ring -> R e. Abel )"),
        ("ab", "syl", "r abi"),
        ("hmi", "invghm", "b v", "|- ( R e. Abel <-> I e. ( R GrpHom R ) )"),
        ("hm", "sylib", "ab hmi"),
        ("mhi", "ghmmhm", "",
         "|- ( I e. ( R GrpHom R ) -> I e. ( R MndHom R ) )"),
        ("mh", "syl", "hm mhi"),
        ("mhc", "adantr", "mh", f"|- ( {PI} -> I e. ( R MndHom R ) )"),
        ("ze", "eqid", "", "|- ( 0g ` R ) = ( 0g ` R )"),
        ("fe", "eqid", "",
         f"|- ( j e. N |-> {PY} ) = ( j e. N |-> {PY} )"),
        ("zv", "fvexd", "", f"|- ( {PI} -> ( 0g ` R ) e. _V )"),
        ("fs", "fsuppmptdm", "fe nc c1 zv",
         f"|- ( {PI} -> ( j e. N |-> {PY} ) finSupp ( 0g ` R ) )"),
        ("gm", "gsummptmhm", "b ze cmc rmc nc mhc c1 fs",
         f"|- ( {PI} -> ( R gsum ( j e. N |-> ( I ` {PY} ) ) ) = "
         f"( I ` {gs(PY)} ) )"),
        ("y0", "adantr", "y", f"|- ( {PI} -> Y e. ( B ^m N ) )"),
        ("ip", "simpr", "", f"|- ( {PI} -> i e. N )"),
        ("mf", "mavmulfv", "a m b te rc0 nc x0X y0 ip",
         f"|- ( {PI} -> ( {XY} ` i ) = {gs(PY)} )"),
        ("fd", "fveq2d", "mf",
         f"|- ( {PI} -> ( I ` ( {XY} ` i ) ) = ( I ` {gs(PY)} ) )"),
        ("e2", "eqtrd", "g1 gm"),
        ("e3", "eqtr4d", "e2 fd",
         f"|- ( {PI} -> {gs(inner)} = ( I ` ( {XY} ` i ) ) )"),
        ("mp2", "mpteq2dva", "e3",
         f"|- ( ph -> ( i e. N |-> {gs(inner)} ) = "
         f"( i e. N |-> ( I ` ( {XY} ` i ) ) ) )"),
        ("e4", "eqtrd", "mv mp2"),
        ("gi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r gi"),
        ("ifi", "grpinvf", "b v", "|- ( R e. Grp -> I : B --> B )"),
        ("if", "syl", "g ifi"),
        ("mc", "mavmulcl", "a m b te r n x y",
         f"|- ( ph -> {XY} e. ( B ^m N ) )"),
        ("mcfi", "elmapi", "",
         f"|- ( {XY} e. ( B ^m N ) -> {XY} : N --> B )"),
        ("mcf", "syl", "mc mcfi"),
        ("fci", "fcompt", "",
         f"|- ( ( I : B --> B /\\ {XY} : N --> B ) -> ( I o. {XY} ) = "
         f"( i e. N |-> ( I ` ( {XY} ` i ) ) ) )"),
        ("fc", "syl2anc", "if mcf fci"),
        ("qed", "eqtr4d", "e4 fc"),
    ]


IY = "( I o. Y )"
INN = f"( ( i X j ) {T} ( {IY} ` j ) )"
mavmulneg2 = dict(
    label="mavmulneg2", lean="Matrix.mulVec__neg", module=MUL,
    text="The product of a square matrix with the negative of a vector is "
    "the negative of the product.",
    hyps=[HA, HM, HB, HV, HR, HN, ("x", "|- ( ph -> X e. ( Base ` A ) )"),
          ("y", "|- ( ph -> Y e. ( B ^m N ) )")],
    concl=f"|- ( ph -> ( X .X. {IY} ) = ( I o. {XY} ) )",
    dvlines=DV + ["$d i j X $.", "$d i j Y $.", "$d i j I $."],
    steps=CTX + ent("X", "x") + vent("Y", "y") + [
        ("gi0", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g0", "syl", "r gi0"),
        ("ifi0", "grpinvf", "b v", "|- ( R e. Grp -> I : B --> B )"),
        ("if0", "syl", "g0 ifi0"),
        ("coi", "fco", "",
         f"|- ( ( I : B --> B /\\ Y : N --> B ) -> {IY} : N --> B )"),
        ("fIY", "syl2anc", "if0 fY coi"),
    ] + vmap("IY", "sm", IY) + [
        ("mv", "mavmulval", "a m b te r n x sm",
         f"|- ( ph -> ( X .X. {IY} ) = ( i e. N |-> {gs(INN)} ) )"),
        ("fvi", "fvco3", "",
         f"|- ( ( Y : N --> B /\\ j e. N ) -> ( {IY} ` j ) = "
         "( I ` ( Y ` j ) ) )"),
        ("fv", "syl2anc", "fcY jn fvi"),
        ("o1", "oveq2d", "fv",
         f"|- ( {C} -> {INN} = ( ( i X j ) {T} ( I ` ( Y ` j ) ) ) )"),
        ("mn", "ringmneg2", "b te v rc elX vjY",
         f"|- ( {C} -> ( ( i X j ) {T} ( I ` ( Y ` j ) ) ) = "
         f"( I ` {PY} ) )"),
        ("e1", "eqtrd", "o1 mn"),
    ] + prod("c1", "( i X j )", "( Y ` j )", "elX", "vjY") + negtail(INN),
)

WX = "( W ` X )"
INW = f"( ( i {WX} j ) {T} ( Y ` j ) )"
mavmulneg1 = dict(
    label="mavmulneg1", lean="Matrix.neg__mulVec", module=MUL,
    text="The product of the negative of a square matrix with a vector is "
    "the negative of the product.",
    hyps=[HA, HM, HB, HV, ("w", "|- W = ( invg ` A )"), HR, HN,
          ("x", "|- ( ph -> X e. ( Base ` A ) )"),
          ("y", "|- ( ph -> Y e. ( B ^m N ) )")],
    concl=f"|- ( ph -> ( {WX} .X. Y ) = ( I o. {XY} ) )",
    dvlines=DV + ["$d i j X $.", "$d i j Y $.", "$d i j I $.",
                  "$d i j W $."],
    steps=CTX + ent("X", "x") + vent("Y", "y") + [
        ("gai", "matgrp", "a", "|- ( ( N e. Fin /\\ R e. Ring ) -> A e. Grp )"),
        ("ga", "syl2anc", "n r gai"),
        ("ae", "eqid", "", f"|- {BA} = {BA}"),
        ("wci", "grpinvcl", "ae w",
         f"|- ( ( A e. Grp /\\ X e. {BA} ) -> {WX} e. {BA} )"),
        ("wc", "syl2anc", "ga x wci"),
        ("mv", "mavmulval", "a m b te r n wc y",
         f"|- ( ph -> ( {WX} .X. Y ) = ( i e. N |-> {gs(INW)} ) )"),
        ("ij", "jca", "in jn", f"|- ( {C} -> ( i e. N /\\ j e. N ) )"),
        ("ici", "matinvgcell", "a ae v w",
         f"|- ( ( R e. Ring /\\ X e. {BA} /\\ ( i e. N /\\ j e. N ) ) -> "
         "( i ( W ` X ) j ) = ( I ` ( i X j ) ) )"),
        ("ic", "syl3anc", "rc xcX ij ici"),
        ("o1", "oveq1d", "ic",
         f"|- ( {C} -> {INW} = ( ( I ` ( i X j ) ) {T} ( Y ` j ) ) )"),
        ("mn", "ringmneg1", "b te v rc elX vjY",
         f"|- ( {C} -> ( ( I ` ( i X j ) ) {T} ( Y ` j ) ) = "
         f"( I ` {PY} ) )"),
        ("e1", "eqtrd", "o1 mn"),
    ] + prod("c1", "( i X j )", "( Y ` j )", "elX", "vjY") + negtail(INW),
)


def subtail(inl, p1, p2, u, v):
    """From e1: ( C -> inl = ( p1 .- p2 ) ), c1, c2, mv, mv1, mv2."""
    g1 = gs(p1)
    g2 = gs(p2)
    return [
        ("mp", "mpteq2dva", "e1",
         f"|- ( {PI} -> ( j e. N |-> {inl} ) = "
         f"( j e. N |-> ( {p1} .- {p2} ) ) )"),
        ("g1", "oveq2d", "mp",
         f"|- ( {PI} -> {gs(inl)} = {gs(f'( {p1} .- {p2} )')} )"),
        ("abi", "ringabl", "", "|- ( R e. Ring -> R e. Abel )"),
        ("ab", "syl", "r abi"),
        ("abc", "adantr", "ab", f"|- ( {PI} -> R e. Abel )"),
        ("nc", "adantr", "n", f"|- ( {PI} -> N e. Fin )"),
        ("f1e", "eqid", "",
         f"|- ( j e. N |-> {p1} ) = ( j e. N |-> {p1} )"),
        ("f2e", "eqid", "",
         f"|- ( j e. N |-> {p2} ) = ( j e. N |-> {p2} )"),
        ("gsb", "gsummptfidmsub", "b s abc nc c1 c2 f1e f2e",
         f"|- ( {PI} -> {gs(f'( {p1} .- {p2} )')} = ( {g1} .- {g2} ) )"),
        ("e2", "eqtrd", "g1 gsb"),
        ("mp2", "mpteq2dva", "e2",
         f"|- ( ph -> ( i e. N |-> {gs(inl)} ) = "
         f"( i e. N |-> ( {g1} .- {g2} ) ) )"),
        ("e3", "eqtrd", "mv mp2"),
        ("o1", "ovexd", "", f"|- ( {PI} -> {g1} e. _V )"),
        ("o2", "ovexd", "", f"|- ( {PI} -> {g2} e. _V )"),
        ("of", "offval2", "n o1 o2 mv1 mv2",
         f"|- ( ph -> ( {u} oF .- {v} ) = "
         f"( i e. N |-> ( {g1} .- {g2} ) ) )"),
        ("qed", "eqtr4d", "e3 of"),
    ]


YZ = "( Y oF .- Z )"
IND = f"( ( i X j ) {T} ( {YZ} ` j ) )"
PZ = f"( ( i X j ) {T} ( Z ` j ) )"
mavmulsubdi = dict(
    label="mavmulsubdi", lean="Matrix.mulVec__sub", module=MUL,
    text="The product of a square matrix with a difference of vectors is the "
    "difference of the products.",
    hyps=[HA, HM, HB, HS, HR, HN, ("x", "|- ( ph -> X e. ( Base ` A ) )"),
          ("y", "|- ( ph -> Y e. ( B ^m N ) )"), HZV],
    concl=f"|- ( ph -> ( X .X. {YZ} ) = ( ( X .X. Y ) oF .- ( X .X. Z ) ) )",
    dvlines=[f"$d x y {v} $." for v in
             ("B", "N", "R", "X", "Y", "Z", ".-", "ph")] + DV
    + [f"$d i j {v} $." for v in ("X", "Y", "Z", ".-")],
    steps=CTX + ent("X", "x") + vent("Y", "y") + vent("Z", "z") + [
        ("gi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r gi"),
        ("ad", "grpsubcl", "b s",
         "|- ( ( R e. Grp /\\ x e. B /\\ y e. B ) -> ( x .- y ) e. B )"),
        ("ad3", "3expb", "ad",
         "|- ( ( R e. Grp /\\ ( x e. B /\\ y e. B ) ) -> "
         "( x .- y ) e. B )"),
        ("ad2", "sylan", "g ad3",
         "|- ( ( ph /\\ ( x e. B /\\ y e. B ) ) -> ( x .- y ) e. B )"),
        ("in2", "inidm", "", "|- ( N i^i N ) = N"),
        ("fYZ", "off", "ad2 fY fZ n n in2", f"|- ( ph -> {YZ} : N --> B )"),
    ] + vmap("YZ", "sm", YZ) + [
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
         f"( {YZ} ` j ) = ( ( Y ` j ) .- ( Z ` j ) ) )"),
        ("fv", "syl2anc", "fnyz nj fvi"),
        ("o1", "oveq2d", "fv",
         f"|- ( {C} -> {IND} = "
         f"( ( i X j ) {T} ( ( Y ` j ) .- ( Z ` j ) ) ) )"),
        ("di", "ringsubdi", "b te s rc elX vjY vjZ",
         f"|- ( {C} -> ( ( i X j ) {T} ( ( Y ` j ) .- ( Z ` j ) ) ) = "
         f"( {PY} .- {PZ} ) )"),
        ("e1", "eqtrd", "o1 di"),
    ] + prod("c1", "( i X j )", "( Y ` j )", "elX", "vjY")
      + prod("c2", "( i X j )", "( Z ` j )", "elX", "vjZ")
      + subtail(IND, PY, PZ, "( X .X. Y )", "( X .X. Z )"),
)

XS = "( X S Y )"
INR = f"( ( i {XS} j ) {T} ( Z ` j ) )"
QX = f"( ( i X j ) {T} ( Z ` j ) )"
QY = f"( ( i Y j ) {T} ( Z ` j ) )"
mavmulsubdir = dict(
    label="mavmulsubdir", lean="Matrix.sub__mulVec", module=MUL,
    text="The product of a difference of square matrices with a vector is "
    "the difference of the products.",
    hyps=[HA, HM, HB, HS, ("q", "|- S = ( -g ` A )"), HR, HN,
          ("x", "|- ( ph -> X e. ( Base ` A ) )"),
          ("y", "|- ( ph -> Y e. ( Base ` A ) )"), HZV],
    concl=f"|- ( ph -> ( {XS} .X. Z ) = ( ( X .X. Z ) oF .- ( Y .X. Z ) ) )",
    dvlines=DV + [f"$d i j {v} $." for v in ("X", "Y", "Z", ".-", "S")],
    steps=CTX + ent("X", "x") + ent("Y", "y") + vent("Z", "z") + [
        ("gi", "matgrp", "a", "|- ( ( N e. Fin /\\ R e. Ring ) -> A e. Grp )"),
        ("g", "syl2anc", "n r gi"),
        ("ae", "eqid", "", f"|- {BA} = {BA}"),
        ("sci", "grpsubcl", "ae q",
         f"|- ( ( A e. Grp /\\ X e. {BA} /\\ Y e. {BA} ) -> {XS} e. {BA} )"),
        ("sc", "syl3anc", "g x y sci"),
        ("mv", "mavmulval", "a m b te r n sc z",
         f"|- ( ph -> ( {XS} .X. Z ) = ( i e. N |-> {gs(INR)} ) )"),
        ("mv1", "mavmulval", "a m b te r n x z",
         f"|- ( ph -> ( X .X. Z ) = ( i e. N |-> {gs(QX)} ) )"),
        ("mv2", "mavmulval", "a m b te r n y z",
         f"|- ( ph -> ( Y .X. Z ) = ( i e. N |-> {gs(QY)} ) )"),
        ("xyc", "jca", "xcX xcY",
         f"|- ( {C} -> ( X e. {BA} /\\ Y e. {BA} ) )"),
        ("ij", "jca", "in jn", f"|- ( {C} -> ( i e. N /\\ j e. N ) )"),
        ("pci", "matsubgcell", "a ae q s",
         f"|- ( ( R e. Ring /\\ ( X e. {BA} /\\ Y e. {BA} ) /\\ "
         f"( i e. N /\\ j e. N ) ) "
         f"-> ( i {XS} j ) = ( ( i X j ) .- ( i Y j ) ) )"),
        ("pc", "syl3anc", "rc xyc ij pci"),
        ("o1", "oveq1d", "pc",
         f"|- ( {C} -> {INR} = "
         f"( ( ( i X j ) .- ( i Y j ) ) {T} ( Z ` j ) ) )"),
        ("di", "ringsubdir", "b te s rc elX elY vjZ",
         f"|- ( {C} -> ( ( ( i X j ) .- ( i Y j ) ) {T} ( Z ` j ) ) = "
         f"( {QX} .- {QY} ) )"),
        ("e1", "eqtrd", "o1 di"),
    ] + prod("c1", "( i X j )", "( Z ` j )", "elX", "vjZ")
      + prod("c2", "( i Y j )", "( Z ` j )", "elY", "vjZ")
      + subtail(INR, QX, QY, "( X .X. Z )", "( Y .X. Z )"),
)

CY = "( ( N X. { K } ) oF .x. Y )"
CXY = f"( ( N X. {{ K }} ) oF .x. {XY} )"
PYT = "( ( i X j ) .x. ( Y ` j ) )"


def sctail(inner):
    """From e1: ( C -> inner = ( K .x. PYT ) ), c1, mv, mv1 to the end."""
    return [
        ("mp", "mpteq2dva", "e1",
         f"|- ( {PI} -> ( j e. N |-> {inner} ) = "
         f"( j e. N |-> ( K .x. {PYT} ) ) )"),
        ("g1", "oveq2d", "mp",
         f"|- ( {PI} -> {gs(inner)} = {gs(f'( K .x. {PYT} )')} )"),
        ("nc", "adantr", "n", f"|- ( {PI} -> N e. Fin )"),
        ("ze", "eqid", "", "|- ( 0g ` R ) = ( 0g ` R )"),
        ("fe", "eqid", "",
         f"|- ( j e. N |-> {PYT} ) = ( j e. N |-> {PYT} )"),
        ("zv", "fvexd", "", f"|- ( {PI} -> ( 0g ` R ) e. _V )"),
        ("fs", "fsuppmptdm", "fe nc c1 zv",
         f"|- ( {PI} -> ( j e. N |-> {PYT} ) finSupp ( 0g ` R ) )"),
        ("gm", "gsummulc2", "b ze t rc0 nc kc0 c1 fs",
         f"|- ( {PI} -> {gs(f'( K .x. {PYT} )')} = "
         f"( K .x. {gs(PYT)} ) )"),
        ("e2", "eqtrd", "g1 gm"),
        ("mp2", "mpteq2dva", "e2",
         f"|- ( ph -> ( i e. N |-> {gs(inner)} ) = "
         f"( i e. N |-> ( K .x. {gs(PYT)} ) ) )"),
        ("e3", "eqtrd", "mv mp2"),
        ("kd", "adantr", "k", "|- ( ( ph /\\ i e. N ) -> K e. B )"),
        ("o2", "ovexd", "", f"|- ( {PI} -> {gs(PYT)} e. _V )"),
        ("fk", "fconstmpt", "", "|- ( N X. { K } ) = ( i e. N |-> K )"),
        ("fkd", "a1i", "fk",
         "|- ( ph -> ( N X. { K } ) = ( i e. N |-> K ) )"),
        ("of", "offval2", "n kd o2 fkd mv1",
         f"|- ( ph -> {CXY} = ( i e. N |-> ( K .x. {gs(PYT)} ) ) )"),
        ("qed", "eqtr4d", "e3 of"),
    ]


HT = ("t", "|- .x. = ( .r ` R )")
HK = ("k", "|- ( ph -> K e. B )")
SCTX = [
    ("kc0", "adantr", "k", f"|- ( {PI} -> K e. B )"),
    ("rc", "adantr", "rc0", f"|- ( {C} -> R e. Ring )"),
    ("in", "simplr", "", f"|- ( {C} -> i e. N )"),
    ("jn", "simpr", "", f"|- ( {C} -> j e. N )"),
    ("kc", "adantr", "kc0", f"|- ( {C} -> K e. B )"),
]


def sprod(name, l, r, lc, rc):
    """Steps giving ( C -> ( l .x. r ) e. B ) as step name."""
    return [
        (name + "i", "ringcl", "b t",
         f"|- ( ( R e. Ring /\\ {l} e. B /\\ {r} e. B ) -> "
         f"( {l} .x. {r} ) e. B )"),
        (name, "syl3anc", f"rc {lc} {rc} {name}i"),
    ]


INC = f"( ( i X j ) .x. ( {CY} ` j ) )"
mavmulvs2 = dict(
    label="mavmulvs2", lean="Matrix.mulVec__smul", module=MUL,
    text="The product of a square matrix over a commutative ring with a "
    "scalar multiple of a vector is the scalar multiple of the product.",
    hyps=[HA, HM, HB, HT, ("r", "|- ( ph -> R e. CRing )"), HN, HK,
          ("x", "|- ( ph -> X e. ( Base ` A ) )"),
          ("y", "|- ( ph -> Y e. ( B ^m N ) )")],
    concl=f"|- ( ph -> ( X .X. {CY} ) = {CXY} )",
    dvlines=[f"$d x y {v} $." for v in
             ("B", "N", "R", "K", "Y", ".x.", "ph")] + DV
    + [f"$d i j {v} $." for v in ("X", "Y", "K", ".x.")],
    steps=[
        ("rri", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("rr", "syl", "r rri"),
        ("rc0", "adantr", "rr", f"|- ( {PI} -> R e. Ring )"),
    ] + SCTX + [
        ("rcc0", "adantr", "r", f"|- ( {PI} -> R e. CRing )"),
        ("rcc", "adantr", "rcc0", f"|- ( {C} -> R e. CRing )"),
    ] + ent("X", "x") + vent("Y", "y") + [
        ("ad", "ringcl", "b t",
         "|- ( ( R e. Ring /\\ x e. B /\\ y e. B ) -> ( x .x. y ) e. B )"),
        ("ad3", "3expb", "ad",
         "|- ( ( R e. Ring /\\ ( x e. B /\\ y e. B ) ) -> "
         "( x .x. y ) e. B )"),
        ("ad2", "sylan", "rr ad3",
         "|- ( ( ph /\\ ( x e. B /\\ y e. B ) ) -> ( x .x. y ) e. B )"),
        ("fki", "fconst6g", "", "|- ( K e. B -> ( N X. { K } ) : N --> B )"),
        ("fk0", "syl", "k fki"),
        ("in2", "inidm", "", "|- ( N i^i N ) = N"),
        ("fCY", "off", "ad2 fk0 fY n n in2", f"|- ( ph -> {CY} : N --> B )"),
    ] + vmap("CY", "sm", CY) + [
        ("mv", "mavmulval", "a m b t rr n x sm",
         f"|- ( ph -> ( X .X. {CY} ) = ( i e. N |-> {gs(INC)} ) )"),
        ("mv1", "mavmulval", "a m b t rr n x y",
         f"|- ( ph -> {XY} = ( i e. N |-> {gs(PYT)} ) )"),
        ("n0", "adantr", "n", f"|- ( {PI} -> N e. Fin )"),
        ("fy0", "ffnd", "f0Y", f"|- ( {PI} -> Y Fn N )"),
        ("yj", "eqidd", "", f"|- ( {C} -> ( Y ` j ) = ( Y ` j ) )"),
        ("fv", "ofc1", "n0 kc0 fy0 yj",
         f"|- ( {C} -> ( {CY} ` j ) = ( K .x. ( Y ` j ) ) )"),
        ("o1", "oveq2d", "fv",
         f"|- ( {C} -> {INC} = ( ( i X j ) .x. ( K .x. ( Y ` j ) ) ) )"),
        ("cm", "crng12d", "b t rcc elX kc vjY",
         f"|- ( {C} -> ( ( i X j ) .x. ( K .x. ( Y ` j ) ) ) = "
         f"( K .x. {PYT} ) )"),
        ("e1", "eqtrd", "o1 cm"),
    ] + sprod("c1", "( i X j )", "( Y ` j )", "elX", "vjY") + sctail(INC),
)

KX = "( K .xb X )"
INV = f"( ( i {KX} j ) .x. ( Y ` j ) )"
mavmulvs1 = dict(
    label="mavmulvs1", lean="Matrix.smul__mulVec", module=MUL,
    text="The product of a scalar multiple of a square matrix with a vector "
    "is the scalar multiple of the product.",
    hyps=[HA, HM, HB, HT, ("e", "|- .xb = ( .s ` A )"), HR, HN, HK,
          ("x", "|- ( ph -> X e. ( Base ` A ) )"),
          ("y", "|- ( ph -> Y e. ( B ^m N ) )")],
    concl=f"|- ( ph -> ( {KX} .X. Y ) = {CXY} )",
    dvlines=DV + [f"$d i j {v} $." for v in ("X", "Y", "K", ".x.", ".xb")],
    steps=[
        ("rc0", "adantr", "r", f"|- ( {PI} -> R e. Ring )"),
    ] + SCTX + ent("X", "x") + vent("Y", "y") + [
        ("ae", "eqid", "", f"|- {BA} = {BA}"),
        ("vci", "matvscl", "b a ae e",
         f"|- ( ( ( N e. Fin /\\ R e. Ring ) /\\ ( K e. B /\\ X e. {BA} ) )"
         f" -> {KX} e. {BA} )"),
        ("nr", "jca", "n r", "|- ( ph -> ( N e. Fin /\\ R e. Ring ) )"),
        ("kx", "jca", "k x", f"|- ( ph -> ( K e. B /\\ X e. {BA} ) )"),
        ("vc", "syl2anc", "nr kx vci"),
        ("mv", "mavmulval", "a m b t r n vc y",
         f"|- ( ph -> ( {KX} .X. Y ) = ( i e. N |-> {gs(INV)} ) )"),
        ("mv1", "mavmulval", "a m b t r n x y",
         f"|- ( ph -> {XY} = ( i e. N |-> {gs(PYT)} ) )"),
        ("kxc", "jca", "kc xcX", f"|- ( {C} -> ( K e. B /\\ X e. {BA} ) )"),
        ("ij", "jca", "in jn", f"|- ( {C} -> ( i e. N /\\ j e. N ) )"),
        ("vci2", "matvscacell", "a ae b e t",
         f"|- ( ( R e. Ring /\\ ( K e. B /\\ X e. {BA} ) /\\ "
         f"( i e. N /\\ j e. N ) ) -> ( i {KX} j ) = ( K .x. ( i X j ) ) )"),
        ("vcc", "syl3anc", "rc kxc ij vci2"),
        ("o1", "oveq1d", "vcc",
         f"|- ( {C} -> {INV} = ( ( K .x. ( i X j ) ) .x. ( Y ` j ) ) )"),
        ("asi", "ringass", "b t",
         "|- ( ( R e. Ring /\\ ( K e. B /\\ ( i X j ) e. B /\\ "
         "( Y ` j ) e. B ) ) -> ( ( K .x. ( i X j ) ) .x. ( Y ` j ) ) = "
         f"( K .x. {PYT} ) )"),
        ("el3", "3jca", "kc elX vjY",
         f"|- ( {C} -> ( K e. B /\\ ( i X j ) e. B /\\ ( Y ` j ) e. B ) )"),
        ("as", "syl2anc", "rc el3 asi"),
        ("e1", "eqtrd", "o1 as"),
    ] + sprod("c1", "( i X j )", "( Y ` j )", "elX", "vjY") + sctail(INV),
)

mavmulneg12 = dict(
    label="mavmulneg12", lean="Matrix.neg__mulVec__neg", module=MUL,
    text="The product of the negative of a square matrix with the negative "
    "of a vector is the product of the matrix with the vector.",
    hyps=[HA, HM, HB, HV, ("w", "|- W = ( invg ` A )"), HR, HN,
          ("x", "|- ( ph -> X e. ( Base ` A ) )"),
          ("y", "|- ( ph -> Y e. ( B ^m N ) )")],
    concl=f"|- ( ph -> ( {WX} .X. {IY} ) = {XY} )",
    steps=[
        ("gi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r gi"),
        ("ifi", "grpinvf", "b v", "|- ( R e. Grp -> I : B --> B )"),
        ("if", "syl", "g ifi"),
        ("fYi", "elmapi", "", "|- ( Y e. ( B ^m N ) -> Y : N --> B )"),
        ("fY", "syl", "y fYi"),
        ("coi", "fco", "",
         f"|- ( ( I : B --> B /\\ Y : N --> B ) -> {IY} : N --> B )"),
        ("fIY", "syl2anc", "if fY coi"),
    ] + vmap("IY", "sm", IY) + [
        ("n1", "mavmulneg1", "a m b v w r n x sm",
         f"|- ( ph -> ( {WX} .X. {IY} ) = ( I o. ( X .X. {IY} ) ) )"),
        ("n2", "mavmulneg2", "a m b v r n x y"),
        ("n3", "coeq2d", "n2",
         f"|- ( ph -> ( I o. ( X .X. {IY} ) ) = ( I o. ( I o. {XY} ) ) )"),
        ("as", "coass", "",
         f"|- ( ( I o. I ) o. {XY} ) = ( I o. ( I o. {XY} ) )"),
        ("fo", "grpinvf1o", "b v g", "|- ( ph -> I : B -1-1-onto-> B )"),
        ("cci", "f1ococnv2", "",
         "|- ( I : B -1-1-onto-> B -> ( I o. `' I ) = ( _I |` B ) )"),
        ("cc", "syl", "fo cci"),
        ("cvi", "grpinvcnv", "b v", "|- ( R e. Grp -> `' I = I )"),
        ("cv", "syl", "g cvi"),
        ("cv2", "coeq2d", "cv", "|- ( ph -> ( I o. `' I ) = ( I o. I ) )"),
        ("ii", "eqtr3d", "cv2 cc", "|- ( ph -> ( I o. I ) = ( _I |` B ) )"),
        ("ii2", "coeq1d", "ii",
         f"|- ( ph -> ( ( I o. I ) o. {XY} ) = ( ( _I |` B ) o. {XY} ) )"),
        ("te", "eqid", "", f"|- {T} = {T}"),
        ("mc", "mavmulcl", "a m b te r n x y",
         f"|- ( ph -> {XY} e. ( B ^m N ) )"),
        ("mcfi", "elmapi", "",
         f"|- ( {XY} e. ( B ^m N ) -> {XY} : N --> B )"),
        ("mcf", "syl", "mc mcfi"),
        ("fii", "fcoi2", "",
         f"|- ( {XY} : N --> B -> ( ( _I |` B ) o. {XY} ) = {XY} )"),
        ("fi", "syl", "mcf fii"),
        ("e1", "eqtrd", "ii2 fi"),
        ("e2", "eqtr3id", "as e1",
         f"|- ( ph -> ( I o. ( I o. {XY} ) ) = {XY} )"),
        ("qed", "3eqtrd", "n1 n3 e2"),
    ],
)

ALL = [mavmulneg2, mavmulneg1, mavmulneg12, mavmulsubdi, mavmulsubdir, mavmulvs1,
       mavmulvs2]
