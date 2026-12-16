"""Degrees, leading coefficients and monic polynomials, from Mathlib."""
AUTHOR = "opus"
DDEFS = "Mathlib.Algebra.Polynomial.Degree.Defs"
Z = "( 0g ` Y )"
T = "( ( D ` F ) +e ( D ` G ) )"
DM = "( D ` ( F .x. G ) )"
C1 = f"( ph /\\ F = {Z} )"
CF = f"( ph /\\ F =/= {Z} )"
C2 = f"( {CF} /\\ G = {Z} )"
C3 = f"( {CF} /\\ G =/= {Z} )"


def zcase(c, lift, eq, ref, prod):
    """Returns steps proving the bound when one factor is zero."""
    return [
        (c + "a", "simpr", "", f"|- ( {eq[0]} -> {eq[1]} )"),
        (c + "o", ref[0], c + "a",
         f"|- ( {eq[0]} -> ( F .x. G ) = {prod} )"),
        (c + "l", lift, ref[1], f"|- ( {eq[0]} -> {prod} = {Z} )"),
        (c + "p", "eqtrd", f"{c}o {c}l"),
        (c + "q", "fveq2d", c + "p",
         f"|- ( {eq[0]} -> {DM} = ( D ` {Z} ) )"),
        (c + "z", lift, "dz", f"|- ( {eq[0]} -> ( D ` {Z} ) = -oo )"),
        (c + "r", "eqtrd", f"{c}q {c}z"),
        (c + "m", lift, "mz", f"|- ( {eq[0]} -> -oo <_ {T} )"),
        (c, "eqbrtrd", f"{c}r {c}m"),
    ]


deg1mulle = dict(
    label="deg1mulle", lean="degree__mul__le", module=DDEFS,
    text="The degree of a product of polynomials is at most the sum of "
    "their degrees, as extended reals.  Compare ~ deg1mulle2 .",
    hyps=[("y", "|- Y = ( Poly1 ` R )"), ("d", "|- D = ( deg1 ` R )"),
          ("r", "|- ( ph -> R e. Ring )"), ("b", "|- B = ( Base ` Y )"),
          ("t", "|- .x. = ( .r ` Y )"), ("f", "|- ( ph -> F e. B )"),
          ("g", "|- ( ph -> G e. B )")],
    concl=f"|- ( ph -> {DM} <_ {T} )",
    steps=[
        ("yri", "ply1ring", "y", "|- ( R e. Ring -> Y e. Ring )"),
        ("yr", "syl", "r yri"),
        ("fxi", "deg1xrcl", "d y b", "|- ( F e. B -> ( D ` F ) e. RR* )"),
        ("fx", "syl", "f fxi"),
        ("gxi", "deg1xrcl", "d y b", "|- ( G e. B -> ( D ` G ) e. RR* )"),
        ("gx", "syl", "g gxi"),
        ("tx", "xaddcld", "fx gx"),
        ("mzi", "mnfle", "", f"|- ( {T} e. RR* -> -oo <_ {T} )"),
        ("mz", "syl", "tx mzi"),
        ("ze", "eqid", "", f"|- {Z} = {Z}"),
        ("dzi", "deg1z", "d y ze", f"|- ( R e. Ring -> ( D ` {Z} ) = -oo )"),
        ("dz", "syl", "r dzi"),
        ("lzi", "ringlz", "b t ze",
         f"|- ( ( Y e. Ring /\\ G e. B ) -> ( {Z} .x. G ) = {Z} )"),
        ("lz", "syl2anc", "yr g lzi"),
        ("rzi", "ringrz", "b t ze",
         f"|- ( ( Y e. Ring /\\ F e. B ) -> ( F .x. {Z} ) = {Z} )"),
        ("rz", "syl2anc", "yr f rzi"),
    ] + zcase("ca", "adantr", (C1, f"F = {Z}"), ("oveq1d", "lz"),
              f"( {Z} .x. G )")
    + zcase("cb", "ad2antrr", (C2, f"G = {Z}"), ("oveq2d", "rz"),
            f"( F .x. {Z} )") + [
        ("rr", "ad2antrr", "r", f"|- ( {C3} -> R e. Ring )"),
        ("f3", "ad2antrr", "f", f"|- ( {C3} -> F e. B )"),
        ("g3", "ad2antrr", "g", f"|- ( {C3} -> G e. B )"),
        ("fn", "simplr", "", f"|- ( {C3} -> F =/= {Z} )"),
        ("gn", "simpr", "", f"|- ( {C3} -> G =/= {Z} )"),
        ("dfi", "deg1nn0cl", "d y ze b",
         f"|- ( ( R e. Ring /\\ F e. B /\\ F =/= {Z} ) -> "
         "( D ` F ) e. NN0 )"),
        ("df", "syl3anc", "rr f3 fn dfi"),
        ("dgi", "deg1nn0cl", "d y ze b",
         f"|- ( ( R e. Ring /\\ G e. B /\\ G =/= {Z} ) -> "
         "( D ` G ) e. NN0 )"),
        ("dg", "syl3anc", "rr g3 gn dgi"),
        ("fr", "nn0red", "df"),
        ("gr", "nn0red", "dg"),
        ("lf", "leidd", "fr"),
        ("lg", "leidd", "gr"),
        ("m", "deg1mulle2", "y d rr b t f3 g3 df dg lf lg"),
        ("xi", "rexadd", "",
         "|- ( ( ( D ` F ) e. RR /\\ ( D ` G ) e. RR ) -> "
         f"{T} = ( ( D ` F ) + ( D ` G ) ) )"),
        ("x", "syl2anc", "fr gr xi"),
        ("cc", "breqtrrd", "m x"),
        ("cd", "pm2.61dane", "cb cc"),
        ("qed", "pm2.61dane", "ca cd"),
    ],
)

PS = "( R e. Ring /\\ F e. K /\\ F =/= .0. )"
CA = "( coe1 ` ( A ` F ) )"
deg1sclldg = dict(
    label="deg1sclldg", lean="leadingCoeff__C", module=DDEFS,
    text="The leading coefficient of a nonzero constant polynomial is the "
    "constant.  The hypothesis ` F =/= .0. ` is needed because the degree "
    "of the zero polynomial is ` -oo ` .",
    hyps=[("d", "|- D = ( deg1 ` R )"), ("p", "|- P = ( Poly1 ` R )"),
          ("k", "|- K = ( Base ` R )"), ("a", "|- A = ( algSc ` P )"),
          ("z", "|- .0. = ( 0g ` R )")],
    concl=f"|- ( {PS} -> ( {CA} ` ( D ` ( A ` F ) ) ) = F )",
    steps=[
        ("d0", "deg1scl", "d p k a z",
         f"|- ( {PS} -> ( D ` ( A ` F ) ) = 0 )"),
        ("f1", "fveq2d", "d0",
         f"|- ( {PS} -> ( {CA} ` ( D ` ( A ` F ) ) ) = ( {CA} ` 0 ) )"),
        ("idi", "ply1sclid", "p a k",
         f"|- ( ( R e. Ring /\\ F e. K ) -> F = ( {CA} ` 0 ) )"),
        ("id", "3adant3", "idi", f"|- ( {PS} -> F = ( {CA} ` 0 ) )"),
        ("qed", "eqtr4d", "f1 id"),
    ],
)

PN = "( R e. NzRing /\\ D e. NN0 )"
DG = "( deg1 ` R )"
ZP = "( 0g ` P )"
ONE = "( 1r ` R )"
SC = "( 1r ` ( Scalar ` P ) )"
VS = "( .s ` P )"
UB = "( Base ` P )"
HP = ("p", "|- P = ( Poly1 ` R )")
HX = ("x", "|- X = ( var1 ` R )")
HM = ("m", "|- M = ( Monic1p ` R )")
vr1pwmon1p = dict(
    label="vr1pwmon1p", lean="monic__X__pow", module=DDEFS,
    text="A power of the variable is a monic polynomial over a nonzero "
    "ring.",
    hyps=[HP, HX, ("n", "|- N = ( mulGrp ` P )"),
          ("e", "|- .^ = ( .g ` N )"), HM],
    concl=f"|- ( {PN} -> ( D .^ X ) e. M )",
    steps=[
        ("r", "simpl", "", f"|- ( {PN} -> R e. NzRing )"),
        ("d", "simpr", "", f"|- ( {PN} -> D e. NN0 )"),
        ("rri", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("rr", "syl", "r rri"),
        ("be", "eqid", "", f"|- {UB} = {UB}"),
        ("de", "eqid", "", f"|- {DG} = {DG}"),
        ("ze", "eqid", "", f"|- {ZP} = {ZP}"),
        ("oe", "eqid", "", f"|- {ONE} = {ONE}"),
        ("ke", "eqid", "", "|- ( Base ` R ) = ( Base ` R )"),
        ("se", "eqid", "", "|- ( Scalar ` P ) = ( Scalar ` P )"),
        ("ue", "eqid", "", f"|- {SC} = {SC}"),
        ("ve", "eqid", "", f"|- {VS} = {VS}"),
        ("ze2", "eqid", "", "|- ( 0g ` R ) = ( 0g ` R )"),
        ("mci", "ply1moncl", "p x n e be",
         f"|- ( ( R e. Ring /\\ D e. NN0 ) -> ( D .^ X ) e. {UB} )"),
        ("mc", "syl2anc", "rr d mci"),
        ("dg", "deg1pw", "de p x n e",
         f"|- ( {PN} -> ( {DG} ` ( D .^ X ) ) = D )"),
        ("dn", "eqeltrd", "dg d",
         f"|- ( {PN} -> ( {DG} ` ( D .^ X ) ) e. NN0 )"),
        ("nbi", "deg1nn0clb", "de p ze be",
         f"|- ( ( R e. Ring /\\ ( D .^ X ) e. {UB} ) -> "
         f"( ( D .^ X ) =/= {ZP} <-> ( {DG} ` ( D .^ X ) ) e. NN0 ) )"),
        ("nb", "syl2anc", "rr mc nbi"),
        ("nz", "mpbird", "dn nb"),
        ("c1i", "ringidcl", "ke oe",
         f"|- ( R e. Ring -> {ONE} e. ( Base ` R ) )"),
        ("c1", "syl", "rr c1i"),
        ("tmi", "coe1tmfv1", "ze2 ke p x ve n e",
         f"|- ( ( R e. Ring /\\ {ONE} e. ( Base ` R ) /\\ D e. NN0 ) -> "
         f"( ( coe1 ` ( {ONE} {VS} ( D .^ X ) ) ) ` D ) = {ONE} )"),
        ("tm", "syl3anc", "rr c1 d tmi"),
        ("li", "ply1lmod", "p", "|- ( R e. Ring -> P e. LMod )"),
        ("l", "syl", "rr li"),
        ("vi", "lmodvs1", "be se ve ue",
         f"|- ( ( P e. LMod /\\ ( D .^ X ) e. {UB} ) -> "
         f"( {SC} {VS} ( D .^ X ) ) = ( D .^ X ) )"),
        ("v", "syl2anc", "l mc vi"),
        ("sci", "ply1sca", "p", "|- ( R e. Ring -> R = ( Scalar ` P ) )"),
        ("sc", "syl", "rr sci"),
        ("o1", "fveq2d", "sc", f"|- ( {PN} -> {ONE} = {SC} )"),
        ("o2", "oveq1d", "o1",
         f"|- ( {PN} -> ( {ONE} {VS} ( D .^ X ) ) = "
         f"( {SC} {VS} ( D .^ X ) ) )"),
        ("o3", "eqtrd", "o2 v"),
        ("o4", "fveq2d", "o3",
         f"|- ( {PN} -> ( coe1 ` ( {ONE} {VS} ( D .^ X ) ) ) = "
         "( coe1 ` ( D .^ X ) ) )"),
        ("o5", "fveq1d", "o4",
         f"|- ( {PN} -> ( ( coe1 ` ( {ONE} {VS} ( D .^ X ) ) ) ` D ) = "
         "( ( coe1 ` ( D .^ X ) ) ` D ) )"),
        ("o6", "eqtr3d", "o5 tm"),
        ("o7", "fveq2d", "dg",
         f"|- ( {PN} -> ( ( coe1 ` ( D .^ X ) ) ` ( {DG} ` ( D .^ X ) ) ) "
         "= ( ( coe1 ` ( D .^ X ) ) ` D ) )"),
        ("lc", "eqtrd", "o7 o6"),
        ("mi", "ismon1p", "p be ze de m oe",
         f"|- ( ( D .^ X ) e. M <-> ( ( D .^ X ) e. {UB} /\\ "
         f"( D .^ X ) =/= {ZP} /\\ "
         f"( ( coe1 ` ( D .^ X ) ) ` ( {DG} ` ( D .^ X ) ) ) = {ONE} ) )"),
        ("qed", "syl3anbrc", "mc nz lc mi"),
    ],
)

G = "( .g ` ( mulGrp ` P ) )"
MX = f"( 1 {G} X )"
vr1mon1p = dict(
    label="vr1mon1p", lean="monic__X", module=DDEFS,
    text="The variable is a monic polynomial over a nonzero ring.",
    hyps=[HP, HX, HM],
    concl="|- ( R e. NzRing -> X e. M )",
    steps=[
        ("ne", "eqid", "", "|- ( mulGrp ` P ) = ( mulGrp ` P )"),
        ("ee", "eqid", "", f"|- {G} = {G}"),
        ("be", "eqid", "", f"|- {UB} = {UB}"),
        ("on", "1nn0", ""),
        ("ai", "vr1pwmon1p", "p x ne ee m",
         f"|- ( ( R e. NzRing /\\ 1 e. NN0 ) -> {MX} e. M )"),
        ("a", "mpan2", "on ai"),
        ("mb", "mgpbas", "ne be",
         f"|- {UB} = ( Base ` ( mulGrp ` P ) )"),
        ("m1i", "mulg1", "mb ee", f"|- ( X e. {UB} -> {MX} = X )"),
        ("vci", "vr1cl", "x p be", f"|- ( R e. Ring -> X e. {UB} )"),
        ("rri", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("vc", "syl", "rri vci"),
        ("m1", "syl", "vc m1i"),
        ("qed", "eqeltrrd", "m1 a"),
    ],
)

ALL = [deg1mulle, deg1sclldg, vr1pwmon1p, vr1mon1p]
