"""Continuous real functions: the sine, cosine and a positive base raised to
a constant real power."""
AUTHOR = "opus"
POW = "Mathlib.Analysis.SpecialFunctions.Pow.Continuity"
TRIG = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"

MA = "( x e. X |-> A )"
SL = "( CC \\ ( -oo (,] 0 ) )"
HR = ("1", f"|- ( ph -> {MA} e. ( X -cn-> RR ) )")
PX = "( ph /\\ x e. X )"
DV = ["$d x X $.", "$d x ph $."]


def tocc():
    """Steps turning hypothesis 1 into continuity into ` CC ` (step hc)."""
    return [
        ("rc0", "ax-resscn", ""),
        ("sc", "ssid", "", "|- CC C_ CC"),
        ("cs0", "cncfss", "",
         "|- ( ( RR C_ CC /\\ CC C_ CC ) -> "
         "( X -cn-> RR ) C_ ( X -cn-> CC ) )"),
        ("cs", "mp2an", "rc0 sc cs0"),
        ("hc", "sselid", "cs 1"),
    ]


def pw():
    """Steps giving ( ( ph /\\ x e. X ) -> A e. RR ) as step ac."""
    return [
        ("ac0", "cncff", "",
         f"|- ( {MA} e. ( X -cn-> RR ) -> {MA} : X --> RR )"),
        ("ac1", "syl", "1 ac0"),
        ("ac", "fvmptelcdm", "ac1"),
    ]


def tore(mpt, cc, rl):
    """Steps moving mpt from codomain CC (step cc) to RR; rl gives the
    real values."""
    return [
        ("rca", "a1i", "rc0", "|- ( ph -> RR C_ CC )"),
        ("meq", "eqid", "", f"|- {mpt} = {mpt}"),
        ("mf", "fmptd", f"{rl} meq", f"|- ( ph -> {mpt} : X --> RR )"),
        ("cd0", "cncfcdm", "",
         f"|- ( ( RR C_ CC /\\ {mpt} e. ( X -cn-> CC ) ) -> "
         f"( {mpt} e. ( X -cn-> RR ) <-> {mpt} : X --> RR ) )"),
        ("cd", "syl2anc", f"rca {cc} cd0"),
        ("qed", "mpbird", "mf cd"),
    ]


def trig(label, fn, cncf, cl, text):
    """( x e. X |-> ( fn ` A ) ) is continuous into RR."""
    mpt = f"( x e. X |-> ( {fn} ` A ) )"
    return dict(
        label=label, lean=None, module=TRIG, text=text, hyps=[HR],
        concl=f"|- ( ph -> {mpt} e. ( X -cn-> RR ) )",
        steps=tocc() + [
            ("mc", cncf, "hc", f"|- ( ph -> {mpt} e. ( X -cn-> CC ) )"),
        ] + pw() + [
            ("cl", cl, "", f"|- ( A e. RR -> ( {fn} ` A ) e. RR )"),
            ("rl", "syl", "ac cl"),
        ] + tore(mpt, "mc", "rl"),
        dvlines=DV,
    )


resincncfg = trig(
    "resincncfg", "sin", "sincncf", "resincl",
    "The sine of a continuous real function is a continuous real function.  "
    "Mathlib proves this with fun__prop from Real.continuous__sin .  "
    "Compare ~ sincncf and ~ resincncf .")
recoscncfg = trig(
    "recoscncfg", "cos", "coscncf", "recoscl",
    "The cosine of a continuous real function is a continuous real "
    "function.  Mathlib proves this with fun__prop from "
    "Real.continuous__cos .  Compare ~ coscncf .")

CMPT = "( x e. X |-> ( A ^c B ) )"
rpcxpcncf = dict(
    label="rpcxpcncf", lean="ContinuousOn.rpow__const", module=POW,
    text="A continuous positive real function raised to a constant real "
    "power is a continuous real function.  Mathlib allows any base when the "
    "exponent is nonnegative; here the base is positive.  Compare "
    "~ cxpccncf .",
    hyps=[HR, ("2", f"|- ( {PX} -> A e. RR+ )"), ("3", "|- ( ph -> B e. RR )")],
    concl=f"|- ( ph -> {CMPT} e. ( X -cn-> RR ) )",
    steps=tocc() + [
        ("bc", "recnd", "3"),
        ("ar", "rpred", "2"),
        ("acc", "recnd", "ar"),
        ("m0", "mnfxr", ""),
        ("z0", "0re", ""),
        ("e0", "elioc2", "",
         "|- ( ( -oo e. RR* /\\ 0 e. RR ) -> ( A e. ( -oo (,] 0 ) <-> "
         "( A e. RR /\\ -oo < A /\\ A <_ 0 ) ) )"),
        ("e1", "mp2an", "m0 z0 e0"),
        ("e2a", "biimpi", "e1"),
        ("e2", "simp3d", "e2a"),
        ("gt", "rpgt0d", "2"),
        ("z", "0red", "", f"|- ( {PX} -> 0 e. RR )"),
        ("nb", "ltnled", "z ar"),
        ("nl", "mpbid", "gt nb"),
        ("nm", "nsyl", "nl e2"),
        ("sl", "eldifd", "acc nm", f"|- ( {PX} -> A e. {SL} )"),
        ("mc", "cxpccncf", "hc bc sl"),
        ("b3", "adantr", "3", f"|- ( {PX} -> B e. RR )"),
        ("rp", "rpcxpcld", "2 b3"),
        ("rl", "rpred", "rp"),
    ] + tore(CMPT, "mc", "rl"),
    dvlines=DV + ["$d x B $."],
)

ALL = [resincncfg, recoscncfg, rpcxpcncf]
