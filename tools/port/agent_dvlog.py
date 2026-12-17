"""Chain rules for the real logarithm, square root and powers, from Mathlib."""
AUTHOR = "opus"
LOG = "Mathlib.Analysis.SpecialFunctions.Log.Deriv"
SQRT = "Mathlib.Analysis.SpecialFunctions.Sqrt"
RPOW = "Mathlib.Analysis.SpecialFunctions.Pow.Deriv"

HS = ("s", "|- ( ph -> S e. { RR , CC } )")
HA = ("a", "|- ( ( ph /\\ x e. X ) -> A e. RR+ )")
HB = ("b", "|- ( ( ph /\\ x e. X ) -> B e. V )")
HDA = ("da", "|- ( ph ->\n      ( S _D ( x e. X |-> A ) ) = ( x e. X |-> B ) )")
HC = ("c", "|- ( ph -> C e. CC )")
BASE = [HS, HA, HB, HDA]
DV = ["$d x y ph $.", "$d y A $.", "$d x S $.", "$d x V $.", "$d x X $."]
DVC = DV + ["$d x y C $."]
PY = "( ph /\\ y e. RR+ )"
PX = "( ph /\\ x e. X )"


def lhs(e):
    """Returns the derivative of the maps-to expression e."""
    return f"( S _D ( x e. X |-> {e} ) )"


def outer():
    """Returns the steps common to every outer function on ` RR+ ` ."""
    return [
        ("t0", "reelprrecn", ""),
        ("t", "a1i", "t0", "|- ( ph -> RR e. { RR , CC } )"),
        ("yr", "simpr", "", f"|- ( {PY} -> y e. RR+ )"),
        ("ac", "rpcnd", "a"),
        ("bc", "dvmptcl", "s ac b da"),
    ]


RELOG = dict(
    label="dvmptrelog", lean="deriv.log", module=LOG,
    text=("Function-builder for derivative, chain rule for the natural "
          "logarithm of a positive function: the derivative of "
          "` ( log o. f ) ` is ` f `` / f ` .  Mathlib allows any nonzero "
          "value of the function, because its real logarithm is even."),
    hyps=BASE,
    concl=(f"|- ( ph -> {lhs('( log ` A )')} = "
           "( x e. X |-> ( B / A ) ) )"),
    dvlines=DV,
    steps=outer() + [
        ("l0", "logf1o", ""),
        ("l1", "f1of", "",
         "|- ( log : ( CC \\ { 0 } ) -1-1-onto-> ran log -> "
         "log : ( CC \\ { 0 } ) --> ran log )"),
        ("l2", "mp1i", "l0 l1",
         "|- ( ph -> log : ( CC \\ { 0 } ) --> ran log )"),
        ("r0", "rpcndif0", "", "|- ( y e. RR+ -> y e. ( CC \\ { 0 } ) )"),
        ("r1", "ssriv", "r0"),
        ("r2", "a1i", "r1", "|- ( ph -> RR+ C_ ( CC \\ { 0 } ) )"),
        ("lm", "feqresmpt", "l2 r2",
         "|- ( ph -> ( log |` RR+ ) = ( y e. RR+ |-> ( log ` y ) ) )"),
        ("ld", "oveq2d", "lm",
         "|- ( ph -> ( RR _D ( log |` RR+ ) ) = "
         "( RR _D ( y e. RR+ |-> ( log ` y ) ) ) )"),
        ("dl", "dvrelog", "",
         "|- ( RR _D ( log |` RR+ ) ) = ( y e. RR+ |-> ( 1 / y ) )"),
        ("dl1", "a1i", "dl",
         "|- ( ph -> ( RR _D ( log |` RR+ ) ) = "
         "( y e. RR+ |-> ( 1 / y ) ) )"),
        ("dout", "eqtr3d", "ld dl1"),
        ("cy0", "relogcld", "yr"),
        ("cy", "recnd", "cy0"),
        ("dy0", "rpreccld", "yr"),
        ("dy", "rpcnd", "dy0"),
        ("e", "fveq2", "", "|- ( y = A -> ( log ` y ) = ( log ` A ) )"),
        ("f", "oveq2", "", "|- ( y = A -> ( 1 / y ) = ( 1 / A ) )"),
        ("co", "dvmptco", "s t a b cy dy da dout e f"),
        ("a0", "rpne0d", "a"),
        ("k1", "divrec2d", "bc ac a0"),
        ("k2", "eqcomd", "k1"),
        ("k3", "mpteq2dva", "k2"),
        ("q", "eqtrd", "co k3"),
    ],
)

SQ = "( 2 x. ( sqrt ` y ) )"
SQA = "( 2 x. ( sqrt ` A ) )"
SQRTC = dict(
    label="dvmptsqrt", lean="deriv__sqrt", module=SQRT,
    text=("Function-builder for derivative, chain rule for the square root "
          "of a positive function.  Mathlib allows any nonzero value of "
          "the function."),
    hyps=BASE,
    concl=(f"|- ( ph -> {lhs('( sqrt ` A )')} = "
           f"( x e. X |-> ( B / {SQA} ) ) )"),
    dvlines=DV,
    steps=outer() + [
        ("d0", "dvsqrt", "",
         "|- ( RR _D ( y e. RR+ |-> ( sqrt ` y ) ) ) = "
         f"( y e. RR+ |-> ( 1 / {SQ} ) )"),
        ("dout", "a1i", "d0",
         "|- ( ph -> ( RR _D ( y e. RR+ |-> ( sqrt ` y ) ) ) = "
         f"( y e. RR+ |-> ( 1 / {SQ} ) ) )"),
        ("sq", "rpsqrtcld", "yr"),
        ("cy", "rpcnd", "sq"),
        ("tw", "2rp", ""),
        ("tw1", "a1i", "tw", f"|- ( {PY} -> 2 e. RR+ )"),
        ("m", "rpmulcld", "tw1 sq"),
        ("rc", "rpreccld", "m"),
        ("dy", "rpcnd", "rc"),
        ("e", "fveq2", "", "|- ( y = A -> ( sqrt ` y ) = ( sqrt ` A ) )"),
        ("f0", "oveq2d", "e", f"|- ( y = A -> {SQ} = {SQA} )"),
        ("f", "oveq2d", "f0",
         f"|- ( y = A -> ( 1 / {SQ} ) = ( 1 / {SQA} ) )"),
        ("co", "dvmptco", "s t a b cy dy da dout e f"),
        ("sqa", "rpsqrtcld", "a"),
        ("tw2", "a1i", "tw", f"|- ( {PX} -> 2 e. RR+ )"),
        ("m2", "rpmulcld", "tw2 sqa"),
        ("mc", "rpcnd", "m2"),
        ("m0", "rpne0d", "m2"),
        ("k1", "divrec2d", "bc mc m0"),
        ("k2", "eqcomd", "k1"),
        ("k3", "mpteq2dva", "k2"),
        ("q", "eqtrd", "co k3"),
    ],
)

PW = "( C x. ( y ^c ( C - 1 ) ) )"
PA = "( A ^c ( C - 1 ) )"
CXP = dict(
    label="dvmptcxp", lean="deriv__rpow__const", module=RPOW,
    text=("Function-builder for derivative, chain rule for a constant "
          "complex power of a positive function.  Mathlib has a real "
          "exponent and allows a nonzero base."),
    hyps=BASE + [HC],
    concl=(f"|- ( ph -> {lhs('( A ^c C )')} = "
           f"( x e. X |-> ( ( B x. C ) x. {PA} ) ) )"),
    dvlines=DVC,
    steps=outer() + [
        ("d0", "dvcxp1", "",
         "|- ( C e. CC -> ( RR _D ( y e. RR+ |-> ( y ^c C ) ) ) = "
         f"( y e. RR+ |-> {PW} ) )"),
        ("dout", "syl", "c d0"),
        ("yc", "rpcnd", "yr"),
        ("cy0", "adantr", "c", f"|- ( {PY} -> C e. CC )"),
        ("cy", "cxpcld", "yc cy0"),
        ("o1", "1cnd", "", f"|- ( {PY} -> 1 e. CC )"),
        ("cm", "subcld", "cy0 o1"),
        ("p1", "cxpcld", "yc cm"),
        ("dy", "mulcld", "cy0 p1"),
        ("e", "oveq1", "", "|- ( y = A -> ( y ^c C ) = ( A ^c C ) )"),
        ("f0", "oveq1", "",
         f"|- ( y = A -> ( y ^c ( C - 1 ) ) = {PA} )"),
        ("f", "oveq2d", "f0", f"|- ( y = A -> {PW} = ( C x. {PA} ) )"),
        ("co", "dvmptco", "s t a b cy dy da dout e f"),
        ("cx", "adantr", "c", f"|- ( {PX} -> C e. CC )"),
        ("o2", "1cnd", "", f"|- ( {PX} -> 1 e. CC )"),
        ("cm2", "subcld", "cx o2"),
        ("pa", "cxpcld", "ac cm2"),
        ("k1", "mul32d", "cx pa bc"),
        ("k2", "mulcomd", "cx bc"),
        ("k3", "oveq1d", "k2",
         f"|- ( {PX} -> ( ( C x. B ) x. {PA} ) = ( ( B x. C ) x. {PA} ) )"),
        ("k4", "eqtrd", "k1 k3"),
        ("k5", "mpteq2dva", "k4"),
        ("q", "eqtrd", "co k5"),
    ],
)

ALL = [RELOG, SQRTC, CXP]
