"""Compositions of continuous complex functions with special functions."""
AUTHOR = "opus"
EXP = "Mathlib.Analysis.SpecialFunctions.Exp"
RCL = "Mathlib.Analysis.RCLike.Basic"
NRM = "Mathlib.Analysis.Normed.Group.Continuity"
CLOG = "Mathlib.Analysis.SpecialFunctions.Complex.Log"
POW = "Mathlib.Analysis.SpecialFunctions.Pow.Continuity"
GWZ = "Mathlib.Topology.Algebra.GroupWithZero"
TRIG = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"
LOG = "Mathlib.Analysis.SpecialFunctions.Log.Basic"
SQRT = "Mathlib.Analysis.Real.Sqrt"

MA = "( x e. X |-> A )"
MB = "( x e. X |-> B )"
SL = "( CC \\ ( -oo (,] 0 ) )"
HC = ("1", f"|- ( ph -> {MA} e. ( X -cn-> CC ) )")
HR = ("1", f"|- ( ph -> {MA} e. ( X -cn-> RR ) )")
PX = "( ph /\\ x e. X )"
DV = ["$d x X $.", "$d x ph $."]
DVY = ["$d x y X $.", "$d x y ph $.", "$d y A $."]


def pw(cod, hyp="1", name="ac"):
    """Returns steps giving ( ( ph /\\ x e. X ) -> A e. cod ) from hyp."""
    return [
        (name + "0", "cncff", "",
         f"|- ( {MA} e. ( X -cn-> {cod} ) -> {MA} : X --> {cod} )"),
        (name + "1", "syl", f"{hyp} {name}0"),
        (name, "fvmptelcdm", f"{name}1"),
    ]


def simple(label, lean, module, fn, cn, text):
    """Builds ( x e. X |-> ( fn ` A ) ) e. ( X -cn-> CC ) for fn total."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[HC],
        concl=f"|- ( ph -> ( x e. X |-> ( {fn} ` A ) ) e. ( X -cn-> CC ) )",
        steps=[
            ("f", cn, ""),
            ("fa", "a1i", "f", f"|- ( ph -> {fn} e. ( CC -cn-> CC ) )"),
            ("qed", "cncfmpt1f", "fa 1"),
        ],
        dvlines=DV,
    )


def tore(mpt, cc, rl):
    """Returns steps moving mpt from codomain CC (step cc) to RR.

    rl names a step giving ( ( ph /\\ x e. X ) -> term e. RR ).
    """
    return [
        ("rc", "ax-resscn", ""),
        ("rca", "a1i", "rc", "|- ( ph -> RR C_ CC )"),
        ("meq", "eqid", "", f"|- {mpt} = {mpt}"),
        ("mf", "fmptd", f"{rl} meq", f"|- ( ph -> {mpt} : X --> RR )"),
        ("cd0", "cncfcdm", "",
         f"|- ( ( RR C_ CC /\\ {mpt} e. ( X -cn-> CC ) ) -> "
         f"( {mpt} e. ( X -cn-> RR ) <-> {mpt} : X --> RR ) )"),
        ("cd", "syl2anc", f"rca {cc} cd0"),
        ("qed", "mpbird", "mf cd"),
    ]


def real(label, lean, module, fn, cn, cl, text):
    """Builds ( x e. X |-> ( fn ` A ) ) e. ( X -cn-> RR ) for fn into RR."""
    mpt = f"( x e. X |-> ( {fn} ` A ) )"
    steps = [
        ("f", cn, ""),
        ("rc0", "ax-resscn", ""),
        ("sc", "ssid", "", "|- CC C_ CC"),
        ("cs0", "cncfss", "",
         "|- ( ( RR C_ CC /\\ CC C_ CC ) -> "
         "( CC -cn-> RR ) C_ ( CC -cn-> CC ) )"),
        ("cs", "mp2an", "rc0 sc cs0"),
        ("fc", "sselii", "cs f"),
        ("fa", "a1i", "fc", f"|- ( ph -> {fn} e. ( CC -cn-> CC ) )"),
        ("mc", "cncfmpt1f", "fa 1"),
    ] + pw("CC") + [
        ("cl", cl, "", f"|- ( A e. CC -> ( {fn} ` A ) e. RR )"),
        ("rl", "syl", "ac cl"),
    ] + tore(mpt, "mc", "rl")
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[HC],
        concl=f"|- ( ph -> {mpt} e. ( X -cn-> RR ) )",
        steps=steps, dvlines=DV,
    )


def part(fn, dom, cod, cn, cnhyps, hcod, ssc, pts):
    """Returns steps composing ( fn |` dom ) e. ( dom -cn-> cod ) with A.

    hcod is the codomain of hypothesis 1, ssc names a step giving
    ( ph -> dom C_ CC ) and pts a step giving ( ( ph /\\ x e. X ) -> A e. dom ).
    """
    r = f"( {fn} |` {dom} )"
    ym = f"( y e. {dom} |-> ( {fn} ` y ) )"
    return [
        ("cn", cn, cnhyps, f"|- {r} e. ( {dom} -cn-> {cod} )"),
        ("cna", "a1i", "cn", f"|- ( ph -> {r} e. ( {dom} -cn-> {cod} ) )"),
        ("lf1", "cncff", "",
         f"|- ( {r} e. ( {dom} -cn-> {cod} ) -> {r} : {dom} --> {cod} )"),
        ("lf0", "ax-mp", "cn lf1"),
        ("lf", "a1i", "lf0", f"|- ( ph -> {r} : {dom} --> {cod} )"),
        ("le", "feqmptd", "lf",
         f"|- ( ph -> {r} = ( y e. {dom} |-> ( {r} ` y ) ) )"),
        ("lfr", "fvres", "", f"|- ( y e. {dom} -> ( {r} ` y ) = ( {fn} ` y ) )"),
        ("lfr2", "adantl", "lfr",
         f"|- ( ( ph /\\ y e. {dom} ) -> ( {r} ` y ) = ( {fn} ` y ) )"),
        ("lm", "mpteq2dva", "lfr2"),
        ("le2", "eqtrd", "le lm"),
        ("cd", "eqeltrrd", "le2 cna"),
        ("meq", "eqid", "", f"|- {MA} = {MA}"),
        ("mf", "fmptd", f"{pts} meq", f"|- ( ph -> {MA} : X --> {dom} )"),
        ("cd0", "cncfcdm", "",
         f"|- ( ( {dom} C_ CC /\\ {MA} e. ( X -cn-> {hcod} ) ) -> "
         f"( {MA} e. ( X -cn-> {dom} ) <-> {MA} : X --> {dom} ) )"),
        ("cdb", "syl2anc", f"{ssc} 1 cd0"),
        ("ab", "mpbird", "mf cdb"),
        ("nf", "nfv", "", "|- F/ x ph"),
        ("bc", "ssidd", "", f"|- ( ph -> {dom} C_ {dom} )"),
        ("st", "fveq2", "", f"|- ( y = A -> ( {fn} ` y ) = ( {fn} ` A ) )"),
        ("qed", "cncfcompt2", "nf ab cd bc st",
         f"|- ( ph -> ( x e. X |-> ( {fn} ` A ) ) e. ( X -cn-> {cod} ) )"),
    ]


efcncf = simple(
    "efcncf", "ContinuousOn.cexp", EXP, "exp", "efcn",
    "The exponential of a continuous complex function is continuous.  "
    "Compare ~ efcn .")

sincncf = simple(
    "sincncf", None, TRIG, "sin", "sincn",
    "The sine of a continuous complex function is continuous.  Mathlib "
    "proves this with fun_prop from Complex.continuous__sin .  "
    "Compare ~ sincn .")

coscncf = simple(
    "coscncf", None, TRIG, "cos", "coscn",
    "The cosine of a continuous complex function is continuous.  Mathlib "
    "proves this with fun_prop from Complex.continuous__cos .  "
    "Compare ~ coscn .")

cjcncfg = simple(
    "cjcncfg", "ContinuousOn.conj", RCL, "*", "cjcncf",
    "The complex conjugate of a continuous complex function is continuous.  "
    "Compare ~ cjcncf .")

abscncfg = real(
    "abscncfg", "ContinuousOn.norm", NRM, "abs", "abscncf", "abscl",
    "The absolute value of a continuous complex function is a continuous "
    "real function.  Compare ~ abscncf .")

recncfg = real(
    "recncfg", "ContinuousOn.re", RCL, "Re", "recncf", "recl",
    "The real part of a continuous complex function is a continuous real "
    "function.  Compare ~ recncf .")

imcncfg = real(
    "imcncfg", "ContinuousOn.im", RCL, "Im", "imcncf", "imcl",
    "The imaginary part of a continuous complex function is a continuous "
    "real function.  Compare ~ imcncf .")

EMPT = "( x e. X |-> ( exp ` A ) )"
reefcncf = dict(
    label="reefcncf", lean="ContinuousOn.rexp", module=EXP,
    text="The exponential of a continuous real function is a continuous "
    "real function.  Compare ~ efcncf .",
    hyps=[HR],
    concl=f"|- ( ph -> {EMPT} e. ( X -cn-> RR ) )",
    steps=[
        ("rc0", "ax-resscn", ""),
        ("sc", "ssid", "", "|- CC C_ CC"),
        ("cs0", "cncfss", "",
         "|- ( ( RR C_ CC /\\ CC C_ CC ) -> "
         "( X -cn-> RR ) C_ ( X -cn-> CC ) )"),
        ("cs", "mp2an", "rc0 sc cs0"),
        ("hc", "sselid", "cs 1"),
        ("mc", "efcncf", "hc", f"|- ( ph -> {EMPT} e. ( X -cn-> CC ) )"),
    ] + pw("RR") + [
        ("cl", "reefcl", "", "|- ( A e. RR -> ( exp ` A ) e. RR )"),
        ("rl", "syl", "ac cl"),
    ] + tore(EMPT, "mc", "rl"),
    dvlines=DV,
)

SLEQ = ("d", "eqid", "", f"|- {SL} = {SL}")
logcncf = dict(
    label="logcncf", lean="ContinuousOn.clog", module=CLOG,
    text="The logarithm of a continuous complex function with values off "
    "the closed negative real half-line is continuous.  Compare ~ logcn .",
    hyps=[HC, ("2", f"|- ( {PX} -> A e. {SL} )")],
    concl="|- ( ph -> ( x e. X |-> ( log ` A ) ) e. ( X -cn-> CC ) )",
    steps=[
        SLEQ,
        ("ss0", "difss", "", f"|- {SL} C_ CC"),
        ("ss", "a1i", "ss0", f"|- ( ph -> {SL} C_ CC )"),
    ] + part("log", SL, "CC", "logcn", "d", "CC", "ss", "2"),
    dvlines=DVY,
)

relogcncf = dict(
    label="relogcncf", lean=None, module=LOG,
    text="The logarithm of a continuous positive real function is a "
    "continuous real function.  This is ContinuousOn.log for positive "
    "functions.  Compare ~ relogcn .",
    hyps=[HR, ("2", f"|- ( {PX} -> A e. RR+ )")],
    concl="|- ( ph -> ( x e. X |-> ( log ` A ) ) e. ( X -cn-> RR ) )",
    steps=[
        ("rp", "rpssre", ""),
        ("rc", "ax-resscn", ""),
        ("ss0", "sstri", "rp rc", "|- RR+ C_ CC"),
        ("ss", "a1i", "ss0", "|- ( ph -> RR+ C_ CC )"),
    ] + part("log", "RR+", "RR", "relogcn", "", "RR", "ss", "2"),
    dvlines=DVY,
)

RGE = "( 0 [,) +oo )"
resqrtcncf = dict(
    label="resqrtcncf", lean=None, module=SQRT,
    text="The square root of a continuous nonnegative real function is a "
    "continuous real function.  This is ContinuousOn.sqrt for nonnegative "
    "functions.  Compare ~ resqrtcn .",
    hyps=[HR, ("2", f"|- ( {PX} -> 0 <_ A )")],
    concl="|- ( ph -> ( x e. X |-> ( sqrt ` A ) ) e. ( X -cn-> RR ) )",
    steps=[
        ("rp", "rge0ssre", ""),
        ("rc", "ax-resscn", ""),
        ("ss0", "sstri", "rp rc", f"|- {RGE} C_ CC"),
        ("ss", "a1i", "ss0", f"|- ( ph -> {RGE} C_ CC )"),
    ] + pw("RR") + [
        ("pj", "jca", "ac 2", f"|- ( {PX} -> ( A e. RR /\\ 0 <_ A ) )"),
        ("pe", "elrege0", "",
         f"|- ( A e. {RGE} <-> ( A e. RR /\\ 0 <_ A ) )"),
        ("pt", "sylibr", "pj pe"),
    ] + part("sqrt", RGE, "RR", "resqrtcn", "", "RR", "ss", "pt"),
    dvlines=DVY,
)

NZ = "( CC \\ { 0 } )"
reccncf = dict(
    label="reccncf", lean=None, module=GWZ,
    text="The reciprocal of a continuous nonvanishing complex function is "
    "continuous.  This is ContinuousOn.inv0 in Mathlib (with a subscript "
    "zero).  Compare ~ divcncf .",
    hyps=[("1", f"|- ( ph -> {MA} e. ( X -cn-> {NZ} ) )")],
    concl="|- ( ph -> ( x e. X |-> ( 1 / A ) ) e. ( X -cn-> CC ) )",
    steps=[
        ("xs0", "cncfrss", "", f"|- ( {MA} e. ( X -cn-> {NZ} ) -> X C_ CC )"),
        ("xs", "syl", "1 xs0"),
        ("one", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("cc", "ssidd", "", "|- ( ph -> CC C_ CC )"),
        ("c0", "cncfmptc", "",
         "|- ( ( 1 e. CC /\\ X C_ CC /\\ CC C_ CC ) -> "
         "( x e. X |-> 1 ) e. ( X -cn-> CC ) )"),
        ("c1", "syl3anc", "one xs cc c0"),
        ("qed", "divcncf", "c1 1"),
    ],
    dvlines=DV,
)


def xss():
    """Returns steps giving ( ph -> X C_ CC ) from hypothesis 1."""
    return [
        ("xs0", "cncfrss", "", f"|- ( {MA} e. ( X -cn-> CC ) -> X C_ CC )"),
        ("xs", "syl", "1 xs0"),
    ]


HB = ("2", "|- ( ph -> B e. CC )")
HB0 = ("3", "|- ( ph -> B =/= 0 )")
divccncfg = dict(
    label="divccncfg", lean="ContinuousOn.div__const", module=GWZ,
    text="The quotient of a continuous complex function by a nonzero "
    "constant is continuous.  Compare ~ divccncf .",
    hyps=[HC, HB, HB0],
    concl="|- ( ph -> ( x e. X |-> ( A / B ) ) e. ( X -cn-> CC ) )",
    steps=xss() + [
        ("bn", "eldifsnd", "2 3", f"|- ( ph -> B e. {NZ} )"),
        ("ds", "difssd", "", f"|- ( ph -> {NZ} C_ CC )"),
        ("c0", "cncfmptc", "",
         f"|- ( ( B e. {NZ} /\\ X C_ CC /\\ {NZ} C_ CC ) -> "
         f"{MB} e. ( X -cn-> {NZ} ) )"),
        ("c1", "syl3anc", "bn xs ds c0"),
        ("qed", "divcncf", "1 c1"),
    ],
    dvlines=DV + ["$d x B $."],
)

LA = "( log ` A )"
CP = f"( exp ` ( B x. {LA} ) )"
cxpcncf = dict(
    label="cxpcncf", lean="ContinuousOn.cpow", module=POW,
    text="The power ` ( A ^c B ) ` of two continuous complex functions is "
    "continuous when the base avoids the closed negative real half-line.  "
    "Compare ~ cxpcn .",
    hyps=[HC, ("2", f"|- ( ph -> {MB} e. ( X -cn-> CC ) )"),
          ("3", f"|- ( {PX} -> A e. {SL} )")],
    concl="|- ( ph -> ( x e. X |-> ( A ^c B ) ) e. ( X -cn-> CC ) )",
    steps=[
        ("lg", "logcncf", "1 3",
         f"|- ( ph -> ( x e. X |-> {LA} ) e. ( X -cn-> CC ) )"),
        ("ml", "mulcncf", "2 lg"),
        ("ef", "efcncf", "ml",
         f"|- ( ph -> ( x e. X |-> {CP} ) e. ( X -cn-> CC ) )"),
    ] + pw("CC") + [
        ("bf0", "cncff", "", f"|- ( {MB} e. ( X -cn-> CC ) -> {MB} : X --> CC )"),
        ("bf1", "syl", "2 bf0"),
        ("bc", "fvmptelcdm", "bf1"),
        SLEQ,
        ("n0", "logdmn0", "d", f"|- ( A e. {SL} -> A =/= 0 )"),
        ("an", "syl", "3 n0"),
        ("ce0", "cxpef", "",
         f"|- ( ( A e. CC /\\ A =/= 0 /\\ B e. CC ) -> ( A ^c B ) = {CP} )"),
        ("ce", "syl3anc", "ac an bc ce0"),
        ("mq", "mpteq2dva", "ce"),
        ("qed", "eqeltrd", "mq ef"),
    ],
    dvlines=DV,
)

cxpccncf = dict(
    label="cxpccncf", lean="ContinuousOn.cpow__const", module=POW,
    text="A constant complex power of a continuous complex function is "
    "continuous when the base avoids the closed negative real half-line.  "
    "Compare ~ cxpcncf .",
    hyps=[HC, HB, ("3", f"|- ( {PX} -> A e. {SL} )")],
    concl="|- ( ph -> ( x e. X |-> ( A ^c B ) ) e. ( X -cn-> CC ) )",
    steps=xss() + [
        ("cc", "ssidd", "", "|- ( ph -> CC C_ CC )"),
        ("c0", "cncfmptc", "",
         f"|- ( ( B e. CC /\\ X C_ CC /\\ CC C_ CC ) -> "
         f"{MB} e. ( X -cn-> CC ) )"),
        ("c1", "syl3anc", "2 xs cc c0"),
        ("qed", "cxpcncf", "1 c1 3"),
    ],
    dvlines=DV + ["$d x B $."],
)

LB = "( log ` B )"
BP = f"( exp ` ( A x. {LB} ) )"
ccxpcncf = dict(
    label="ccxpcncf", lean="ContinuousOn.const__cpow", module=POW,
    text="A nonzero constant raised to a continuous complex function is "
    "continuous.  This is the case b =/= 0 of the Mathlib statement.  "
    "Compare ~ cxpcncf .",
    hyps=[HC, HB, HB0],
    concl="|- ( ph -> ( x e. X |-> ( B ^c A ) ) e. ( X -cn-> CC ) )",
    steps=xss() + [
        ("lb", "logcld", "2 3"),
        ("cc", "ssidd", "", "|- ( ph -> CC C_ CC )"),
        ("c0", "cncfmptc", "",
         f"|- ( ( {LB} e. CC /\\ X C_ CC /\\ CC C_ CC ) -> "
         f"( x e. X |-> {LB} ) e. ( X -cn-> CC ) )"),
        ("c1", "syl3anc", "lb xs cc c0"),
        ("ml", "mulcncf", "1 c1"),
        ("ef", "efcncf", "ml",
         f"|- ( ph -> ( x e. X |-> {BP} ) e. ( X -cn-> CC ) )"),
    ] + pw("CC") + [
        ("b2", "adantr", "2", f"|- ( {PX} -> B e. CC )"),
        ("b3", "adantr", "3", f"|- ( {PX} -> B =/= 0 )"),
        ("ce0", "cxpef", "",
         f"|- ( ( B e. CC /\\ B =/= 0 /\\ A e. CC ) -> ( B ^c A ) = {BP} )"),
        ("ce", "syl3anc", "b2 b3 ac ce0"),
        ("mq", "mpteq2dva", "ce"),
        ("qed", "eqeltrd", "mq ef"),
    ],
    dvlines=DV + ["$d x B $."],
)

ALL = [efcncf, sincncf, coscncf, cjcncfg, abscncfg, recncfg, imcncfg,
       reefcncf, logcncf, relogcncf, resqrtcncf, reccncf, divccncfg, cxpcncf,
       cxpccncf, ccxpcncf]
