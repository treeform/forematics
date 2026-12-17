"""Derivatives, third pass: powers with a positive real base."""
AUTHOR = "opus"
RPOW = "Mathlib.Analysis.SpecialFunctions.Pow.Deriv"

PX = "( ph /\\ x e. X )"
PY = "( ph /\\ y e. CC )"
LC = "( log ` C )"

CPOW = dict(
    label="dvmptcxpc", lean="deriv__const__rpow", module=RPOW,
    text=("Function-builder for derivative, chain rule for a power with a "
          "positive real base.  Uses ~ dvcxp2 ."),
    hyps=[
        ("s", "|- ( ph -> S e. { RR , CC } )"),
        ("a", "|- ( ( ph /\\ x e. X ) -> A e. CC )"),
        ("b", "|- ( ( ph /\\ x e. X ) -> B e. V )"),
        ("da", "|- ( ph -> ( S _D ( x e. X |-> A ) ) = ( x e. X |-> B ) )"),
        ("c", "|- ( ph -> C e. RR+ )"),
    ],
    concl=("|- ( ph -> ( S _D ( x e. X |-> ( C ^c A ) ) ) = "
           f"( x e. X |-> ( ( {LC} x. B ) x. ( C ^c A ) ) ) )"),
    dvlines=["$d x y ph $.", "$d y A $.", "$d x S $.", "$d x V $.",
             "$d x X $.", "$d x y C $."],
    steps=[
        ("cn", "cnelprrecn", ""),
        ("t", "a1i", "cn", "|- ( ph -> CC e. { RR , CC } )"),
        ("dc0", "dvcxp2", "",
         "|- ( C e. RR+ -> ( CC _D ( y e. CC |-> ( C ^c y ) ) ) = "
         f"( y e. CC |-> ( {LC} x. ( C ^c y ) ) ) )"),
        ("dc", "syl", "c dc0"),
        ("cc", "rpcnd", "c"),
        ("ccy", "adantr", "cc", f"|- ( {PY} -> C e. CC )"),
        ("yc", "simpr", "", f"|- ( {PY} -> y e. CC )"),
        ("cy", "cxpcld", "ccy yc"),
        ("lr", "relogcld", "c"),
        ("lc", "recnd", "lr"),
        ("lcy", "adantr", "lc", f"|- ( {PY} -> {LC} e. CC )"),
        ("dy", "mulcld", "lcy cy"),
        ("e", "oveq2", "", "|- ( y = A -> ( C ^c y ) = ( C ^c A ) )"),
        ("f", "oveq2d", "e",
         f"|- ( y = A -> ( {LC} x. ( C ^c y ) ) = "
         f"( {LC} x. ( C ^c A ) ) )"),
        ("co", "dvmptco", "s t a b cy dy da dc e f"),
        ("bc", "dvmptcl", "s a b da"),
        ("lcx", "adantr", "lc", f"|- ( {PX} -> {LC} e. CC )"),
        ("ccx", "adantr", "cc", f"|- ( {PX} -> C e. CC )"),
        ("px", "cxpcld", "ccx a"),
        ("m", "mul32d", "lcx px bc"),
        ("m2", "mpteq2dva", "m"),
        ("qed", "eqtrd", "co m2"),
    ],
)

PR = "( A e. RR+ /\\ x e. RR )"
RE = dict(
    label="dvrecxp", lean="deriv__const__rpow__id", module=RPOW,
    text=("Derivative of a power with a positive real base, as a function "
          "of the exponent on the reals.  Real version of ~ dvcxp2 ."),
    hyps=[],
    concl=("|- ( A e. RR+ -> ( RR _D ( x e. RR |-> ( A ^c x ) ) ) = "
           "( x e. RR |-> ( ( log ` A ) x. ( A ^c x ) ) ) )"),
    dvlines=["$d x A $."],
    steps=[
        ("r", "reelprrecn", ""),
        ("s", "a1i", "r", "|- ( A e. RR+ -> RR e. { RR , CC } )"),
        ("xr", "simpr", "", f"|- ( {PR} -> x e. RR )"),
        ("xc", "recnd", "xr"),
        ("one", "1cnd", "", f"|- ( {PR} -> 1 e. CC )"),
        ("id", "dvmptid", "s",
         "|- ( A e. RR+ -> ( RR _D ( x e. RR |-> x ) ) = "
         "( x e. RR |-> 1 ) )"),
        ("ap", "id", "", "|- ( A e. RR+ -> A e. RR+ )"),
        ("d", "dvmptcxpc", "s xc one id ap"),
        ("lr", "relogcld", "ap"),
        ("lc0", "recnd", "lr"),
        ("lc", "adantr", "lc0", f"|- ( {PR} -> ( log ` A ) e. CC )"),
        ("m", "mulridd", "lc"),
        ("m1", "oveq1d", "m",
         f"|- ( {PR} -> ( ( ( log ` A ) x. 1 ) x. ( A ^c x ) ) = "
         "( ( log ` A ) x. ( A ^c x ) ) )"),
        ("m2", "mpteq2dva", "m1"),
        ("qed", "eqtrd", "d m2"),
    ],
)

ALL = [CPOW, RE]
