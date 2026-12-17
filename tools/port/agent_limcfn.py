"""Limits of complex functions at a point, from Mathlib."""
AUTHOR = "opus"
MONOID = "Mathlib.Topology.Algebra.Monoid.Defs"
MONOID2 = "Mathlib.Topology.Algebra.Monoid"
NCONT = "Mathlib.Analysis.Normed.Group.Continuity"
RCL = "Mathlib.Analysis.RCLike.Basic"
NW = "Mathlib.Topology.NhdsWithin"

P = "( ph /\\ x e. A )"
MB = "( x e. A |-> B )"
H1 = ("1", f"|- ( {P} -> B e. CC )")
H2 = ("2", f"|- ( ph -> C e. ( {MB} limCC D ) )")
PY = "( ph /\\ y e. CC )"
PE = "( ph /\\ ( x e. A /\\ B = C ) )"


def dv(bound, names):
    """Returns distinct variable lines between bound and other variables."""
    out = []
    bs = bound.split()
    for i, b in enumerate(bs):
        for v in bs[i + 1:] + names.split():
            out.append(f"$d {b} {v} $.")
    return out


def comp(f, cn, cl, eq, eqd):
    """Returns the steps composing the limit hypothesis with the continuous
    function y |-> f(y), where cn proves its continuity as step cn, cl
    proves step h2 ( f(y) e. CC ), eq and eqd are the equality lemmas."""
    fy, fb, fc = f("y"), f("B"), f("C")
    return [
        ("ccl", "limccl", "", f"|- ( {MB} limCC D ) C_ CC"),
        ("cc", "sselid", "ccl 2"),
        ("h1", "adantrr", "1",
         "|- ( ( ph /\\ ( x e. A /\\ B =/= C ) ) -> B e. CC )"),
        ("yc", "simpr", "", f"|- ( {PY} -> y e. CC )"),
    ] + cn + cl + [
        ("sc", eq, "", f"|- ( y = C -> {fy} = {fc} )"),
        ("h4", "cnmptlimc", "cn cc sc",
         f"|- ( ph -> {fc} e. ( ( y e. CC |-> {fy} ) limCC C ) )"),
        ("h5", eq, "", f"|- ( y = B -> {fy} = {fb} )"),
        ("eq", "simprr", "", f"|- ( {PE} -> B = C )"),
        ("h6", eqd, "eq", f"|- ( {PE} -> {fb} = {fc} )"),
        ("qed", "limcco", "h1 h2 2 h4 h5 h6"),
    ]


def fncn(fun, fref, cref, cod):
    """Returns steps proving ( ph -> ( y e. CC |-> ( fun ` y ) ) e. cn )
    from fun : CC --> cod and the continuity of fun."""
    m = f"( y e. CC |-> ( {fun} ` y ) )"
    return [
        ("af", fref, ""),
        ("afi", "ffn", "", f"|- ( {fun} : CC --> {cod} -> {fun} Fn CC )"),
        ("afn", "ax-mp", "af afi"),
        ("d5i", "dffn5", "", f"|- ( {fun} Fn CC <-> {fun} = {m} )"),
        ("d5", "mpbi", "afn d5i"),
        ("cn0", cref, ""),
        ("cn1", "eqeltrri", "d5 cn0"),
        ("cn", "a1i", "cn1", f"|- ( ph -> {m} e. ( CC -cn-> {cod} ) )"),
    ]


def fthm(label, lean, module, fun, fref, cref, cld, what):
    """Returns the theorem for the limit of ( fun ` B ) ."""
    def f(t):
        return f"( {fun} ` {t} )"
    return dict(
        label=label, lean=lean, module=module,
        text=f"The {what} of a function has as limit the {what} of its "
        "limit.  Compare ~ limcco .",
        hyps=[H1, H2],
        concl=f"|- ( ph -> {f('C')} e. ( ( x e. A |-> {f('B')} ) "
        "limCC D ) )",
        steps=comp(f, fncn(fun, fref, cref, "RR"), [
            ("h2r", cld, "yc"),
            ("h2", "recnd", "h2r"),
        ], "fveq2", "fveq2d"),
        dvlines=dv("x", "A C D ph") + dv("y", "x A B C D ph"),
    )


limcabs = fthm("limcabs", "Filter.Tendsto.norm", NCONT, "abs", "absf",
               "abscncf", "abscld", "absolute value")
limcre = fthm("limcre", "Filter.Tendsto.re", RCL, "Re", "ref", "recncf",
              "recld", "real part")
limcim = fthm("limcim", "Filter.Tendsto.im", RCL, "Im", "imf", "imcncf",
              "imcld", "imaginary part")


def fpow(t):
    """Returns ( t ^ N ) ."""
    return f"( {t} ^ N )"


PW = "( y e. CC |-> ( y ^ N ) )"
limcexp = dict(
    label="limcexp", lean="Filter.Tendsto.pow", module=MONOID2,
    text="The limit of a power of a function, for a fixed nonnegative "
    "integer exponent ` N ` .  Compare ~ limcco .",
    hyps=[H1, H2, ("3", "|- ( ph -> N e. NN0 )")],
    concl="|- ( ph -> ( C ^ N ) e. ( ( x e. A |-> ( B ^ N ) ) "
    "limCC D ) )",
    steps=comp(fpow, [
        ("cni", "expcncf", "", f"|- ( N e. NN0 -> {PW} e. ( CC -cn-> CC ) )"),
        ("cn", "syl", "3 cni"),
    ], [
        ("n3", "adantr", "3", f"|- ( {PY} -> N e. NN0 )"),
        ("h2", "expcld", "yc n3"),
    ], "oveq1", "oveq1d"),
    dvlines=dv("x", "A C D N ph") + dv("y", "x A B C D N ph"),
)


def fmul(t):
    """Returns ( E x. t ) ."""
    return f"( E x. {t} )"


ML = "( y e. CC |-> ( E x. y ) )"
limcmulc = dict(
    label="limcmulc", lean="Filter.Tendsto.const__mul", module=MONOID,
    text="The limit of a function multiplied on the left by a constant "
    "` E ` .  Compare ~ limcco .",
    hyps=[H1, H2, ("3", "|- ( ph -> E e. CC )")],
    concl="|- ( ph -> ( E x. C ) e. ( ( x e. A |-> ( E x. B ) ) "
    "limCC D ) )",
    steps=comp(fmul, [
        ("mq", "eqid", "", f"|- {ML} = {ML}"),
        ("cni", "mulc1cncf", "mq",
         f"|- ( E e. CC -> {ML} e. ( CC -cn-> CC ) )"),
        ("cn", "syl", "3 cni"),
    ], [
        ("e3", "adantr", "3", f"|- ( {PY} -> E e. CC )"),
        ("h2", "mulcld", "e3 yc"),
    ], "oveq2", "oveq2d"),
    dvlines=dv("x", "A C D E ph") + dv("y", "x A B C D E ph"),
)

MC = "( x e. A |-> C )"
AD = "( A \\ { D } )"
limceq = dict(
    label="limceq", lean="tendsto__nhdsWithin__congr", module=NW,
    text="Two functions which agree outside the point ` D ` have the same "
    "limits at ` D ` .  Compare ~ limcdif and ~ rlimeq .",
    hyps=[("1", f"|- ( {P} -> B e. CC )"), ("2", f"|- ( {P} -> C e. CC )"),
          ("3", f"|- ( ( ph /\\ x e. {AD} ) -> B = C )")],
    concl=f"|- ( ph -> ( {MB} limCC D ) = ( {MC} limCC D ) )",
    steps=[
        ("q1", "eqid", "", f"|- {MB} = {MB}"),
        ("f1", "fmptd", "1 q1", f"|- ( ph -> {MB} : A --> CC )"),
        ("l1", "limcdif", "f1",
         f"|- ( ph -> ( {MB} limCC D ) = "
         f"( ( {MB} |` {AD} ) limCC D ) )"),
        ("q2", "eqid", "", f"|- {MC} = {MC}"),
        ("f2", "fmptd", "2 q2", f"|- ( ph -> {MC} : A --> CC )"),
        ("l2", "limcdif", "f2",
         f"|- ( ph -> ( {MC} limCC D ) = "
         f"( ( {MC} |` {AD} ) limCC D ) )"),
        ("ds", "difss", "", f"|- {AD} C_ A"),
        ("r1i", "resmpt", "",
         f"|- ( {AD} C_ A -> ( {MB} |` {AD} ) = ( x e. {AD} |-> B ) )"),
        ("r1", "ax-mp", "ds r1i"),
        ("r2i", "resmpt", "",
         f"|- ( {AD} C_ A -> ( {MC} |` {AD} ) = ( x e. {AD} |-> C ) )"),
        ("r2", "ax-mp", "ds r2i"),
        ("me", "mpteq2dva", "3"),
        ("re", "3eqtr4g", "me r1 r2"),
        ("le", "oveq1d", "re",
         f"|- ( ph -> ( ( {MB} |` {AD} ) limCC D ) = "
         f"( ( {MC} |` {AD} ) limCC D ) )"),
        ("qed", "3eqtr4d", "le l1 l2"),
    ],
    dvlines=dv("x", "A D ph"),
)

ALL = [limcabs, limcre, limcim, limcexp, limcmulc, limceq]
