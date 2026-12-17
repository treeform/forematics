"""Derivatives in maps-to form: constants and chain rules, from Mathlib."""
AUTHOR = "opus"
ADD = "Mathlib.Analysis.Calculus.Deriv.Add"
MUL = "Mathlib.Analysis.Calculus.Deriv.Mul"
POW = "Mathlib.Analysis.Calculus.Deriv.Pow"
EXP = "Mathlib.Analysis.SpecialFunctions.ExpDeriv"
TRIG = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv"

HS = ("s", "|- ( ph -> S e. { RR , CC } )")
HA = ("a", "|- ( ( ph /\\ x e. X ) -> A e. CC )")
HB = ("b", "|- ( ( ph /\\ x e. X ) -> B e. V )")
HDA = ("da", "|- ( ph ->\n      ( S _D ( x e. X |-> A ) ) = ( x e. X |-> B ) )")
HC = ("c", "|- ( ph -> C e. CC )")
HN = ("n", "|- ( ph -> N e. NN )")
BASE = [HS, HA, HB, HDA]
DV = ["$d x y ph $.", "$d y A $.", "$d x S $.", "$d x V $.", "$d x X $."]
DVC = DV + ["$d x y C $."]
DVN = DV + ["$d x y N $."]
PY = "( ph /\\ y e. CC )"
PX = "( ph /\\ x e. X )"


def lhs(e):
    """Returns the derivative of the maps-to expression e."""
    return f"( S _D ( x e. X |-> {e} ) )"


def outer():
    """Returns the steps common to every outer function on ` CC ` ."""
    return [
        ("cc", "cnelprrecn", ""),
        ("t", "a1i", "cc", "|- ( ph -> CC e. { RR , CC } )"),
        ("yc", "simpr", "", f"|- ( {PY} -> y e. CC )"),
    ]


def const(op, first):
    """Returns steps for the outer function y |-> ( y op C ) or ( C op y ).

    The result is step co, the chain rule with the derivative of the outer
    function left as ( 1 op 0 ) or ( 0 op 1 ), and step bc, which says that
    B is a complex number.
    """
    rule = "dvmptadd" if op == "+" else "dvmptsub"
    out = f"( y {op} C )" if first else f"( C {op} y )"
    der = f"( 1 {op} 0 )" if first else f"( 0 {op} 1 )"
    new = f"( A {op} C )" if first else f"( C {op} A )"
    hyps = "t yc o1 did cy0 z0 dc0" if first else "t cy0 z0 dc0 yc o1 did"
    return outer() + [
        ("cy0", "adantr", "c", f"|- ( {PY} -> C e. CC )"),
        ("o1", "1cnd", "", f"|- ( {PY} -> 1 e. CC )"),
        ("z0", "0cnd", "", f"|- ( {PY} -> 0 e. CC )"),
        ("did", "dvmptid", "t",
         "|- ( ph -> ( CC _D ( y e. CC |-> y ) ) = ( y e. CC |-> 1 ) )"),
        ("dc0", "dvmptc", "t c",
         "|- ( ph -> ( CC _D ( y e. CC |-> C ) ) = ( y e. CC |-> 0 ) )"),
        ("dout", rule, hyps,
         f"|- ( ph -> ( CC _D ( y e. CC |-> {out} ) ) = "
         f"( y e. CC |-> {der} ) )"),
        ("cy", "addcld" if op == "+" else "subcld",
         "yc cy0" if first else "cy0 yc"),
        ("dy", "addcld" if op == "+" else "subcld",
         "o1 z0" if first else "z0 o1"),
        ("e", "oveq1" if first else "oveq2", "",
         f"|- ( y = A -> {out} = {new} )"),
        ("f", "eqidd", "", f"|- ( y = A -> {der} = {der} )"),
        ("co", "dvmptco", "s t a b cy dy da dout e f",
         f"|- ( ph -> {lhs(new)} = ( x e. X |-> ( {der} x. B ) ) )"),
        ("bc", "dvmptcl", "s a b da"),
    ]


def unit(label, lean, op, first, text):
    """Builds the theorem for adding or subtracting the constant C."""
    new = f"( A {op} C )" if first else f"( C {op} A )"
    der = f"( 1 {op} 0 )" if first else f"( 0 {op} 1 )"
    one = {"( 1 + 0 )": "1p0e1", "( 0 + 1 )": "0p1e1",
           "( 1 - 0 )": "1m0e1"}[der]
    return dict(
        label=label, lean=lean, module=ADD, text=text,
        hyps=BASE + [HC],
        concl=f"|- ( ph -> {lhs(new)} = ( x e. X |-> B ) )",
        dvlines=DVC,
        steps=const(op, first) + [
            ("k1", one, ""),
            ("k2", "oveq1i", "k1", f"|- ( {der} x. B ) = ( 1 x. B )"),
            ("k3", "mullidd", "bc"),
            ("k4", "eqtrid", "k2 k3"),
            ("k5", "mpteq2dva", "k4"),
            ("q", "eqtrd", "co k5"),
        ],
    )


CSUB = dict(
    label="dvmptcsub", lean="deriv__const__sub", module=ADD,
    text=("Function-builder for derivative: the derivative of a constant "
          "minus a function is the negative of the derivative of the "
          "function.  Compare ~ dvmptneg ."),
    hyps=BASE + [HC],
    concl=f"|- ( ph -> {lhs('( C - A )')} = ( x e. X |-> -u B ) )",
    dvlines=DVC,
    steps=const("-", False) + [
        ("k0", "df-neg", "", "|- -u 1 = ( 0 - 1 )"),
        ("k1", "eqcomi", "k0"),
        ("k2", "oveq1i", "k1", "|- ( ( 0 - 1 ) x. B ) = ( -u 1 x. B )"),
        ("k3", "mulm1d", "bc"),
        ("k4", "eqtrid", "k2 k3"),
        ("k5", "mpteq2dva", "k4"),
        ("q", "eqtrd", "co k5"),
    ],
)

MULC = dict(
    label="dvmptmulc", lean="deriv__mul__const", module=MUL,
    text=("Function-builder for derivative: multiplication by a constant on "
          "the right.  This is ~ dvmptcmul with the factors commuted."),
    hyps=BASE + [HC],
    concl=(f"|- ( ph -> {lhs('( A x. C )')} = "
           "( x e. X |-> ( B x. C ) ) )"),
    dvlines=DVC,
    steps=[
        ("cm", "dvmptcmul", "s a b da c"),
        ("cx", "adantr", "c", f"|- ( {PX} -> C e. CC )"),
        ("m1", "mulcomd", "a cx"),
        ("m2", "mpteq2dva", "m1"),
        ("m3", "oveq2d", "m2",
         f"|- ( ph -> {lhs('( A x. C )')} = {lhs('( C x. A )')} )"),
        ("bc", "dvmptcl", "s a b da"),
        ("m4", "mulcomd", "bc cx"),
        ("m5", "mpteq2dva", "m4"),
        ("q", "3eqtr4d", "cm m3 m5"),
    ],
)


def fn(f, g):
    """Returns steps giving ( CC _D ( y e. CC |-> ( f ` y ) ) ) in mpt form.

    g is a list of steps ending in step dfn, which must prove
    ( ph -> ( CC _D f ) = G ) where G is the derivative in mpt form.
    """
    mf = f"( y e. CC |-> ( {f} ` y ) )"
    return outer() + [
        ("ff", {"exp": "eff", "sin": "sinf", "cos": "cosf"}[f], ""),
        ("ffd", "a1i", "ff", f"|- ( ph -> {f} : CC --> CC )"),
        ("fm", "feqmptd", "ffd", f"|- ( ph -> {f} = {mf} )"),
        ("fd", "oveq2d", "fm",
         f"|- ( ph -> ( CC _D {f} ) = ( CC _D {mf} ) )"),
    ] + g + [
        ("dout", "eqtr3d", "fd dfn"),
    ]


EF = dict(
    label="dvmptef", lean="deriv__cexp", module=EXP,
    text=("Function-builder for derivative, chain rule for the "
          "exponential function."),
    hyps=BASE,
    concl=(f"|- ( ph -> {lhs('( exp ` A )')} = "
           "( x e. X |-> ( ( exp ` A ) x. B ) ) )"),
    dvlines=DV,
    steps=fn("exp", [
        ("d0", "dvef", ""),
        ("d1", "a1i", "d0", "|- ( ph -> ( CC _D exp ) = exp )"),
        ("dfn", "eqtrd", "d1 fm"),
    ]) + [
        ("fc", "efcl", "", "|- ( y e. CC -> ( exp ` y ) e. CC )"),
        ("cy", "syl", "yc fc"),
        ("e", "fveq2", "", "|- ( y = A -> ( exp ` y ) = ( exp ` A ) )"),
        ("co", "dvmptco", "s t a b cy cy da dout e e"),
    ],
)

SIN = dict(
    label="dvmptsin", lean="deriv__csin", module=TRIG,
    text=("Function-builder for derivative, chain rule for the sine "
          "function."),
    hyps=BASE,
    concl=(f"|- ( ph -> {lhs('( sin ` A )')} = "
           "( x e. X |-> ( ( cos ` A ) x. B ) ) )"),
    dvlines=DV,
    steps=fn("sin", [
        ("d0", "dvsincos", "",
         "|- ( ( CC _D sin ) = cos /\\ "
         "( CC _D cos ) = ( y e. CC |-> -u ( sin ` y ) ) )"),
        ("d1", "simpli", "d0"),
        ("d2", "a1i", "d1", "|- ( ph -> ( CC _D sin ) = cos )"),
        ("cf", "cosf", ""),
        ("cfd", "a1i", "cf", "|- ( ph -> cos : CC --> CC )"),
        ("cm", "feqmptd", "cfd",
         "|- ( ph -> cos = ( y e. CC |-> ( cos ` y ) ) )"),
        ("dfn", "eqtrd", "d2 cm"),
    ]) + [
        ("fc", "sincl", "", "|- ( y e. CC -> ( sin ` y ) e. CC )"),
        ("cy", "syl", "yc fc"),
        ("gc", "coscl", "", "|- ( y e. CC -> ( cos ` y ) e. CC )"),
        ("dy", "syl", "yc gc"),
        ("e", "fveq2", "", "|- ( y = A -> ( sin ` y ) = ( sin ` A ) )"),
        ("f", "fveq2", "", "|- ( y = A -> ( cos ` y ) = ( cos ` A ) )"),
        ("co", "dvmptco", "s t a b cy dy da dout e f"),
    ],
)

COS = dict(
    label="dvmptcos", lean="deriv__ccos", module=TRIG,
    text=("Function-builder for derivative, chain rule for the cosine "
          "function."),
    hyps=BASE,
    concl=(f"|- ( ph -> {lhs('( cos ` A )')} = "
           "( x e. X |-> ( -u ( sin ` A ) x. B ) ) )"),
    dvlines=DV,
    steps=fn("cos", [
        ("d0", "dvsincos", "",
         "|- ( ( CC _D sin ) = cos /\\ "
         "( CC _D cos ) = ( y e. CC |-> -u ( sin ` y ) ) )"),
        ("d1", "simpri", "d0"),
        ("dfn", "a1i", "d1",
         "|- ( ph -> ( CC _D cos ) = ( y e. CC |-> -u ( sin ` y ) ) )"),
    ]) + [
        ("fc", "coscl", "", "|- ( y e. CC -> ( cos ` y ) e. CC )"),
        ("cy", "syl", "yc fc"),
        ("gc", "sincl", "", "|- ( y e. CC -> ( sin ` y ) e. CC )"),
        ("g1", "syl", "yc gc"),
        ("dy", "negcld", "g1"),
        ("e", "fveq2", "", "|- ( y = A -> ( cos ` y ) = ( cos ` A ) )"),
        ("f0", "fveq2", "", "|- ( y = A -> ( sin ` y ) = ( sin ` A ) )"),
        ("f", "negeqd", "f0"),
        ("co", "dvmptco", "s t a b cy dy da dout e f"),
    ],
)

POWN = "( N x. ( y ^ ( N - 1 ) ) )"
EXPN = dict(
    label="dvmptexp", lean="deriv__fun__pow", module=POW,
    text=("Function-builder for derivative, chain rule for a positive "
          "integer power.  Compare ~ dvexp ."),
    hyps=BASE + [HN],
    concl=(f"|- ( ph -> {lhs('( A ^ N )')} = "
           "( x e. X |-> ( ( N x. ( A ^ ( N - 1 ) ) ) x. B ) ) )"),
    dvlines=DVN,
    steps=outer() + [
        ("p0", "dvexp", "",
         "|- ( N e. NN -> ( CC _D ( y e. CC |-> ( y ^ N ) ) ) = "
         f"( y e. CC |-> {POWN} ) )"),
        ("dout", "syl", "n p0"),
        ("ny", "adantr", "n", f"|- ( {PY} -> N e. NN )"),
        ("n0", "nnnn0d", "ny"),
        ("cy", "expcld", "yc n0"),
        ("nc", "nncnd", "ny"),
        ("m1", "nnm1nn0", "", "|- ( N e. NN -> ( N - 1 ) e. NN0 )"),
        ("m2", "syl", "ny m1"),
        ("m3", "expcld", "yc m2"),
        ("dy", "mulcld", "nc m3"),
        ("e", "oveq1", "", "|- ( y = A -> ( y ^ N ) = ( A ^ N ) )"),
        ("f0", "oveq1", "",
         "|- ( y = A -> ( y ^ ( N - 1 ) ) = ( A ^ ( N - 1 ) ) )"),
        ("f", "oveq2d", "f0",
         f"|- ( y = A -> {POWN} = ( N x. ( A ^ ( N - 1 ) ) ) )"),
        ("co", "dvmptco", "s t a b cy dy da dout e f"),
    ],
)

ADDC = unit(
    "dvmptaddc", "deriv__add__const", "+", True,
    "Function-builder for derivative: adding a constant does not change "
    "the derivative.",
)
CADD = unit(
    "dvmptcadd", "deriv__const__add", "+", False,
    "Function-builder for derivative: adding a function to a constant has "
    "the derivative of the function.",
)
SUBC = unit(
    "dvmptsubc", "deriv__sub__const", "-", True,
    "Function-builder for derivative: subtracting a constant does not "
    "change the derivative.",
)
ALL = [ADDC, CADD, SUBC, CSUB, MULC, EF, SIN, COS, EXPN]
