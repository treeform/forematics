"""Compositions of Lipschitz maps and Lipschitz images of Cauchy sequences."""
AUTHOR = "opus"
ELIP = "Mathlib.Topology.EMetricSpace.Lipschitz"
ALIP = "Mathlib.Topology.Algebra.MetricSpace.Lipschitz"


def dvs(bound, others):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} $."] if len(bound) > 1 else []
    return lines + [f"$d {' '.join(bound)} {v} $." for v in others]


A3 = "( ph /\\ ( x e. X /\\ y e. X ) )"
FX = "( F ` x )"
FY = "( F ` y )"
GFX = f"( G ` {FX} )"
GFY = f"( G ` {FY} )"
CXY = "( x C y )"
DF = f"( {FX} D {FY} )"
EG = f"( {GFX} E {GFY} )"
GUV = "( ( G ` u ) E ( G ` v ) ) <_ ( Q x. ( u D v ) )"
metlipco = dict(
    label="metlipco", lean="LipschitzWith.comp", module=ELIP,
    text="The composition of maps between metric spaces with Lipschitz "
    "bounds ` R ` and ` Q ` has Lipschitz bound ` ( Q x. R ) ` .  Compare "
    "~ metlipucn .",
    hyps=[
        ("c", "|- ( ph -> C e. ( Met ` X ) )"),
        ("d", "|- ( ph -> D e. ( Met ` Y ) )"),
        ("e", "|- ( ph -> E e. ( Met ` W ) )"),
        ("f", "|- ( ph -> F : X --> Y )"),
        ("g", "|- ( ph -> G : Y --> W )"),
        ("r", "|- ( ph -> R e. RR+ )"),
        ("q", "|- ( ph -> Q e. RR+ )"),
        ("l", f"|- ( {A3} ->\n      {DF} <_ ( R x. {CXY} ) )"),
        ("k", "|- ( ( ph /\\ ( u e. Y /\\ v e. Y ) ) ->\n      "
         f"{GUV} )"),
    ],
    concl=f"|- ( {A3} -> ( ( ( G o. F ) ` x ) E ( ( G o. F ) ` y ) ) "
    "<_ ( ( Q x. R ) x. ( x C y ) ) )",
    steps=[
        ("p", "simpl", "", f"|- ( {A3} -> ph )"),
        ("xx", "simprl", "", f"|- ( {A3} -> x e. X )"),
        ("yy", "simprr", "", f"|- ( {A3} -> y e. X )"),
        ("qc", "syl", "p c", f"|- ( {A3} -> C e. ( Met ` X ) )"),
        ("qd", "syl", "p d", f"|- ( {A3} -> D e. ( Met ` Y ) )"),
        ("qe", "syl", "p e", f"|- ( {A3} -> E e. ( Met ` W ) )"),
        ("qf", "syl", "p f", f"|- ( {A3} -> F : X --> Y )"),
        ("qg", "syl", "p g", f"|- ( {A3} -> G : Y --> W )"),
        ("qr", "syl", "p r", f"|- ( {A3} -> R e. RR+ )"),
        ("qq", "syl", "p q", f"|- ( {A3} -> Q e. RR+ )"),
        ("fx", "ffvelcdmd", "qf xx"),
        ("fy", "ffvelcdmd", "qf yy"),
        ("gfx", "ffvelcdmd", "qg fx"),
        ("gfy", "ffvelcdmd", "qg fy"),
        ("m1i", "metcl", "", f"|- ( ( E e. ( Met ` W ) /\\ {GFX} e. W /\\ "
         f"{GFY} e. W ) -> {EG} e. RR )"),
        ("m1", "syl3anc", "qe gfx gfy m1i"),
        ("m2i", "metcl", "", f"|- ( ( D e. ( Met ` Y ) /\\ {FX} e. Y /\\ "
         f"{FY} e. Y ) -> {DF} e. RR )"),
        ("m2", "syl3anc", "qd fx fy m2i"),
        ("m3i", "metcl", "", "|- ( ( C e. ( Met ` X ) /\\ x e. X /\\ "
         f"y e. X ) -> {CXY} e. RR )"),
        ("m3", "syl3anc", "qc xx yy m3i"),
        ("rre", "rpred", "qr"),
        ("qre", "rpred", "qq"),
        ("q0", "rpge0d", "qq"),
        ("rc", "remulcld", "rre m3"),
        ("qdf", "remulcld", "qre m2"),
        ("qrc", "remulcld", "qre rc"),
        # The bound for G at F ` x and F ` y.
        ("kall", "ralrimivva", "k",
         f"|- ( ph -> A. u e. Y A. v e. Y {GUV} )"),
        ("kall2", "adantr", "kall",
         f"|- ( {A3} -> A. u e. Y A. v e. Y {GUV} )"),
        ("s1a", "fveq2", "", f"|- ( u = {FX} -> ( G ` u ) = {GFX} )"),
        ("s1b", "oveq1d", "s1a", f"|- ( u = {FX} -> ( ( G ` u ) E "
         f"( G ` v ) ) = ( {GFX} E ( G ` v ) ) )"),
        ("s1c", "oveq1", "", f"|- ( u = {FX} -> ( u D v ) = "
         f"( {FX} D v ) )"),
        ("s1d", "oveq2d", "s1c", f"|- ( u = {FX} -> ( Q x. ( u D v ) ) = "
         f"( Q x. ( {FX} D v ) ) )"),
        ("s1", "breq12d", "s1b s1d", f"|- ( u = {FX} -> ( {GUV} <-> "
         f"( {GFX} E ( G ` v ) ) <_ ( Q x. ( {FX} D v ) ) ) )"),
        ("s2a", "fveq2", "", f"|- ( v = {FY} -> ( G ` v ) = {GFY} )"),
        ("s2b", "oveq2d", "s2a", f"|- ( v = {FY} -> ( {GFX} E "
         f"( G ` v ) ) = {EG} )"),
        ("s2c", "oveq2", "", f"|- ( v = {FY} -> ( {FX} D v ) = {DF} )"),
        ("s2d", "oveq2d", "s2c", f"|- ( v = {FY} -> ( Q x. ( {FX} D v ) ) "
         f"= ( Q x. {DF} ) )"),
        ("s2", "breq12d", "s2b s2d", f"|- ( v = {FY} -> ( ( {GFX} E "
         f"( G ` v ) ) <_ ( Q x. ( {FX} D v ) ) <-> "
         f"{EG} <_ ( Q x. {DF} ) ) )"),
        ("kg", "rspc2dv", "s1 s2 kall2 fx fy"),
        # Chain the two bounds.
        ("lm", "lemul2ad", "m2 rc qre q0 l",
         f"|- ( {A3} -> ( Q x. {DF} ) <_ ( Q x. ( R x. {CXY} ) ) )"),
        ("t1", "letrd", "m1 qdf qrc kg lm"),
        ("qcc", "recnd", "qre"),
        ("rcc", "recnd", "rre"),
        ("ccc", "recnd", "m3"),
        ("as", "mulassd", "qcc rcc ccc",
         f"|- ( {A3} -> ( ( Q x. R ) x. {CXY} ) = "
         f"( Q x. ( R x. {CXY} ) ) )"),
        ("t2", "breqtrrd", "t1 as"),
        ("cxi", "fvco3", "", f"|- ( ( F : X --> Y /\\ x e. X ) -> "
         f"( ( G o. F ) ` x ) = {GFX} )"),
        ("cx", "syl2anc", "qf xx cxi"),
        ("cyi", "fvco3", "", f"|- ( ( F : X --> Y /\\ y e. X ) -> "
         f"( ( G o. F ) ` y ) = {GFY} )"),
        ("cy", "syl2anc", "qf yy cyi"),
        ("ce", "oveq12d", "cx cy", f"|- ( {A3} -> ( ( ( G o. F ) ` x ) E "
         f"( ( G o. F ) ` y ) ) = {EG} )"),
        ("qed", "eqbrtrd", "ce t2"),
    ],
    dvlines=dvs(["u", "v"], ["E", "F", "G", "Q", "W", "Y", "D", "ph", "x",
                             "y"]),
)

GO = "( G o. F )"
GXY = "( ( G ` x ) D ( G ` y ) )"
caulip = dict(
    label="caulip", lean="LipschitzWith.cauchySeq__comp", module=ALIP,
    text="A map between metric spaces with a Lipschitz bound ` R ` maps "
    "Cauchy sequences to Cauchy sequences.  Compare ~ cauucn and "
    "~ metlipucn .",
    hyps=[
        ("z", "|- Z = ( ZZ>= ` M )"),
        ("c", "|- ( ph -> C e. ( Met ` X ) )"),
        ("d", "|- ( ph -> D e. ( Met ` Y ) )"),
        ("m", "|- ( ph -> M e. ZZ )"),
        ("f", "|- ( ph -> F : Z --> X )"),
        ("h", "|- ( ph -> F e. ( Cau ` C ) )"),
        ("g", "|- ( ph -> G : X --> Y )"),
        ("r", "|- ( ph -> R e. RR+ )"),
        ("l", f"|- ( {A3} ->\n      {GXY} <_ ( R x. {CXY} ) )"),
    ],
    concl=f"|- ( ph -> {GO} e. ( Cau ` D ) )",
    steps=[
        ("mz0", "uzid", "", "|- ( M e. ZZ -> M e. ( ZZ>= ` M ) )"),
        ("mz1", "syl", "m mz0"),
        ("zz", "a1i", "z", "|- ( ph -> Z = ( ZZ>= ` M ) )"),
        ("mz", "eleqtrrd", "mz1 zz", "|- ( ph -> M e. Z )"),
        ("fm", "ffvelcdmd", "f mz"),
        ("xn", "ne0d", "fm"),
        ("gm", "ffvelcdmd", "g fm"),
        ("yn", "ne0d", "gm"),
        ("u", "eqid", "", "|- ( metUnif ` C ) = ( metUnif ` C )"),
        ("v", "eqid", "", "|- ( metUnif ` D ) = ( metUnif ` D )"),
        ("gu", "metlipucn", "u v xn yn c d g r l",
         "|- ( ph -> G e. ( ( metUnif ` C ) uCn ( metUnif ` D ) ) )"),
        ("cx0", "metxmet", "", "|- ( C e. ( Met ` X ) -> C e. ( *Met ` X ) )"),
        ("cx", "syl", "c cx0"),
        ("dx0", "metxmet", "", "|- ( D e. ( Met ` Y ) -> D e. ( *Met ` Y ) )"),
        ("dx", "syl", "d dx0"),
        ("qed", "cauucn", "z u v yn cx dx m f h gu"),
    ],
    dvlines=dvs(["x", "y"], ["C", "D", "G", "R", "X", "Y", "ph"]),
)

ALL = [metlipco, caulip]
