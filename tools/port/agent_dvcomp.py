"""Derivatives of a function composed with a shift, a negation or a
scaling of the variable, and the chain rule for the complex logarithm, in
maps-to form, from Mathlib."""
AUTHOR = "opus"
SHIFT = "Mathlib.Analysis.Calculus.Deriv.Shift"
CMUL = "Mathlib.Analysis.Calculus.Deriv.CompMul"
CLOG = "Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv"

HS = ("s", "|- ( ph -> S e. { RR , CC } )")
HA = ("a", "|- ( ( ph /\\ y e. S ) -> A e. CC )")
HB = ("b", "|- ( ( ph /\\ y e. S ) -> B e. V )")
HDA = ("da", "|- ( ph ->\n      ( S _D ( y e. S |-> A ) ) = ( y e. S |-> B ) )")
HC = ("c", "|- ( ph -> C e. S )")
DV = ["$d x y ph $.", "$d x y S $.", "$d x y V $.", "$d x A $.",
      "$d x B $.", "$d y E $.", "$d y F $."]
PX = "( ph /\\ x e. S )"
CLOSE = {"-u": ("renegcl", "negcl"), "+": ("readdcl", "addcl"),
         "-": ("resubcl", "subcl"), "x.": ("remulcl", "mulcl")}


def closure(op, p, q):
    """Returns steps ending in cl, which says the inner value lies in S.

    For negation the inner value is ( -u x ); otherwise it is ( p op q )
    where p and q are x and C in some order.
    """
    if op == "-u":
        e = "-u x"
        pre = {k: f"x e. {k}" for k in ("S", "RR", "CC")}
        eqs = [("ex", "eleq2", "", "|- ( S = {K} -> ( x e. S <-> x e. {K} ) )")]
        pa = "ex"
    else:
        e = f"( {p} {op} {q} )"
        pre = {k: f"( {p} e. {k} /\\ {q} e. {k} )" for k in ("S", "RR", "CC")}
        eqs = [
            ("ep", "eleq2", "", f"|- ( S = {{K}} -> ( {p} e. S <-> {p} e. {{K}} ) )"),
            ("eq", "eleq2", "", f"|- ( S = {{K}} -> ( {q} e. S <-> {q} e. {{K}} ) )"),
            ("ex", "anbi12d", "ep eq"),
        ]
        pa = "ex"
    steps = []
    for k, lem in zip(("RR", "CC"), CLOSE[op]):
        t = k.lower()
        for name, ref, h, *f in eqs:
            hh = " ".join(f"{x}{t}" for x in h.split())
            row = (f"{name}{t}", ref, hh)
            if f:
                row = row + (f[0].replace("{K}", k),)
            steps.append(row)
        steps += [
            (f"ee{t}", "eleq2", "", f"|- ( S = {k} -> ( {e} e. S <-> {e} e. {k} ) )"),
            (f"ei{t}", "imbi12d", f"{pa}{t} ee{t}"),
            (f"r{t}", lem, "", f"|- ( {pre[k]} -> {e} e. {k} )"),
            (f"c{t}", "mpbiri", f"r{t} ei{t}",
             f"|- ( S = {k} -> ( {pre['S']} -> {e} e. S ) )"),
        ]
    steps += [
        ("cj", "jaoi", "crr ccc"),
        ("pr", "elpri", "",
         "|- ( S e. { RR , CC } -> ( S = RR \\/ S = CC ) )"),
        ("cs", "syl", "pr cj"),
        ("cp", "syl", "s cs"),
    ]
    if op == "-u":
        steps.append(("cl", "imp", "cp", f"|- ( {PX} -> {e} e. S )"))
    else:
        steps += [
            ("cpx", "adantr", "cp", f"|- ( {PX} -> ( {pre['S']} -> {e} e. S ) )"),
            ("cx", "adantr", "c", f"|- ( {PX} -> C e. S )"),
            ("xs", "simpr", "", f"|- ( {PX} -> x e. S )"),
            ("cxs", "jca", "xs cx" if p == "x" else "cx xs"),
            ("cl", "mpd", "cxs cpx"),
        ]
    return e, steps


def common():
    """Returns steps that hold for every inner function."""
    return [
        ("ss0", "recnprss", "", "|- ( S e. { RR , CC } -> S C_ CC )"),
        ("ss", "syl", "s ss0"),
        ("xa", "sselda", "ss", f"|- ( {PX} -> x e. CC )"),
        ("one", "1cnd", "", f"|- ( {PX} -> 1 e. CC )"),
        ("id", "dvmptid", "s",
         "|- ( ph -> ( S _D ( x e. S |-> x ) ) = ( x e. S |-> 1 ) )"),
    ]


def comp(label, lean, module, op, p, q, text):
    """Builds the derivative of x |-> f ( inner ), f given on all of S."""
    e, steps = closure(op, p, q)
    steps = common() + steps
    if op != "-u":
        steps += [("cc", "sseldd", "ss c", "|- ( ph -> C e. CC )")]
    if op == "-u":
        k, res = "-u 1", "-u F"
        steps += [("di", "dvmptneg", "s xa one id")]
    elif op == "x.":
        k, res = "( C x. 1 )", "( C x. F )"
        steps += [("di", "dvmptcmul", "s xa one id cc")]
    else:
        ref = {("+", "C"): "dvmptcadd", ("+", "x"): "dvmptaddc",
               ("-", "C"): "dvmptcsub", ("-", "x"): "dvmptsubc"}[(op, p)]
        neg = (op, p) == ("-", "C")
        k, res = ("-u 1", "-u F") if neg else ("1", "F")
        steps += [("di", ref, "s xa one id cc")]
    if k == "1":
        steps += [("kb", "1cnd", "", f"|- ( {PX} -> 1 e. CC )")]
    elif k == "-u 1":
        steps += [("kb0", "neg1cn", ""),
                  ("kb", "a1i", "kb0", f"|- ( {PX} -> -u 1 e. CC )")]
    else:
        steps += [("ccx", "adantr", "cc", f"|- ( {PX} -> C e. CC )"),
                  ("kb", "mulcld", "ccx one")]
    steps += [
        ("co", "dvmptco", "s s cl kb a b di da e f",
         f"|- ( ph -> ( S _D ( x e. S |-> E ) ) = "
         f"( x e. S |-> ( F x. {k} ) ) )"),
        ("bc", "dvmptcl", "s a b da",
         "|- ( ( ph /\\ y e. S ) -> B e. CC )"),
        ("ral", "ralrimiva", "bc"),
        ("ralx", "adantr", "ral",
         f"|- ( {PX} -> A. y e. S B e. CC )"),
        ("fe", "eleq1d", "f", f"|- ( y = {e} -> ( B e. CC <-> F e. CC ) )"),
        ("rs", "rspcv", "fe",
         f"|- ( {e} e. S -> ( A. y e. S B e. CC -> F e. CC ) )"),
        ("rs2", "syl", "cl rs"),
        ("fc", "mpd", "ralx rs2"),
    ]
    if k == "1":
        steps += [("m", "mulridd", "fc")]
    elif k == "-u 1":
        steps += [
            ("kb1", "mulcomd", "fc kb"),
            ("kb2", "mulm1d", "fc"),
            ("m", "eqtrd", "kb1 kb2"),
        ]
    else:
        steps += [
            ("k1", "mulridd", "ccx"),
            ("k2", "oveq2d", "k1",
             f"|- ( {PX} -> ( F x. ( C x. 1 ) ) = ( F x. C ) )"),
            ("k3", "mulcomd", "fc ccx"),
            ("m", "eqtrd", "k2 k3"),
        ]
    steps += [
        ("mm", "mpteq2dva", "m"),
        ("q", "eqtrd", "co mm"),
    ]
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[HS, HA, HB, HDA]
        + ([] if op == "-u" else [HC])
        + [("e", f"|- ( y = {e} -> A = E )"),
           ("f", f"|- ( y = {e} -> B = F )")],
        concl=f"|- ( ph -> ( S _D ( x e. S |-> E ) ) = ( x e. S |-> {res} ) )",
        dvlines=DV + ([] if op == "-u" else ["$d x y C $."]),
        steps=steps,
    )


TAIL = ("  Here ` x e. S |-> E ` is ` f ` composed with the inner function, "
        "and ` f ` is given on all of ` S ` .")

NEG = comp(
    "dvmptnegco", "deriv__comp__neg", SHIFT, "-u", None, None,
    "Function-builder for derivative: the derivative of ` f ( -u x ) ` is "
    "the negative of the derivative of ` f ` at ` -u x ` ." + TAIL,
)
CADD = comp(
    "dvmptcaddco", "deriv__comp__const__add", SHIFT, "+", "C", "x",
    "Function-builder for derivative: translation in the domain does not "
    "change the derivative, for ` f ( C + x ) ` ." + TAIL,
)
ADDC = comp(
    "dvmptaddcco", "deriv__comp__add__const", SHIFT, "+", "x", "C",
    "Function-builder for derivative: translation in the domain does not "
    "change the derivative, for ` f ( x + C ) ` ." + TAIL,
)
CSUB = comp(
    "dvmptcsubco", "deriv__comp__const__sub", SHIFT, "-", "C", "x",
    "Function-builder for derivative: the derivative of ` f ( C - x ) ` is "
    "the negative of the derivative of ` f ` at ` C - x ` ." + TAIL,
)
SUBC = comp(
    "dvmptsubcco", "deriv__comp__sub__const", SHIFT, "-", "x", "C",
    "Function-builder for derivative: translation in the domain does not "
    "change the derivative, for ` f ( x - C ) ` ." + TAIL,
)
CMULC = comp(
    "dvmptcmulco", "deriv__comp__mul__left", CMUL, "x.", "C", "x",
    "Function-builder for derivative: the derivative of ` f ( C x. x ) ` is "
    "` C ` times the derivative of ` f ` at ` C x. x ` ." + TAIL,
)

PY = "( ph /\\ y e. D )"
LOGT = dict(
    label="dvmptlog", lean="HasDerivAt.clog", module=CLOG,
    text=("Function-builder for derivative, chain rule for the complex "
          "logarithm of a function with values off the branch cut: the "
          "derivative of ` ( log o. f ) ` is ` f `` / f ` .  Compare "
          "~ dvmptrelog ."),
    hyps=[
        ("d", "|- D = ( CC \\ ( -oo (,] 0 ) )"),
        ("s", "|- ( ph -> S e. { RR , CC } )"),
        ("a", "|- ( ( ph /\\ x e. X ) -> A e. D )"),
        ("b", "|- ( ( ph /\\ x e. X ) -> B e. V )"),
        ("da", "|- ( ph ->\n      ( S _D ( x e. X |-> A ) ) = "
         "( x e. X |-> B ) )"),
    ],
    concl=("|- ( ph -> ( S _D ( x e. X |-> ( log ` A ) ) ) = "
           "( x e. X |-> ( B / A ) ) )"),
    dvlines=["$d x y ph $.", "$d y A $.", "$d x y D $.", "$d x S $.",
             "$d x V $.", "$d x X $."],
    steps=[
        ("t0", "cnelprrecn", ""),
        ("t", "a1i", "t0", "|- ( ph -> CC e. { RR , CC } )"),
        ("yr", "simpr", "", f"|- ( {PY} -> y e. D )"),
        ("l0", "logf1o", ""),
        ("l1", "f1of", "",
         "|- ( log : ( CC \\ { 0 } ) -1-1-onto-> ran log -> "
         "log : ( CC \\ { 0 } ) --> ran log )"),
        ("l2", "mp1i", "l0 l1",
         "|- ( ph -> log : ( CC \\ { 0 } ) --> ran log )"),
        ("r1", "logdmss", "d"),
        ("r2", "a1i", "r1", "|- ( ph -> D C_ ( CC \\ { 0 } ) )"),
        ("lm", "feqresmpt", "l2 r2",
         "|- ( ph -> ( log |` D ) = ( y e. D |-> ( log ` y ) ) )"),
        ("ld", "oveq2d", "lm",
         "|- ( ph -> ( CC _D ( log |` D ) ) = "
         "( CC _D ( y e. D |-> ( log ` y ) ) ) )"),
        ("dl", "dvlog", "d",
         "|- ( CC _D ( log |` D ) ) = ( y e. D |-> ( 1 / y ) )"),
        ("dl1", "a1i", "dl",
         "|- ( ph -> ( CC _D ( log |` D ) ) = "
         "( y e. D |-> ( 1 / y ) ) )"),
        ("dout", "eqtr3d", "ld dl1"),
        ("eld", "ellogdm", "d",
         "|- ( y e. D <-> ( y e. CC /\\ ( y e. RR -> y e. RR+ ) ) )"),
        ("ycc", "simplbi", "eld"),
        ("yc", "syl", "yr ycc"),
        ("yn0", "logdmn0", "d", "|- ( y e. D -> y =/= 0 )"),
        ("yn", "syl", "yr yn0"),
        ("cy", "logcld", "yc yn"),
        ("dy", "reccld", "yc yn"),
        ("e", "fveq2", "", "|- ( y = A -> ( log ` y ) = ( log ` A ) )"),
        ("f", "oveq2", "", "|- ( y = A -> ( 1 / y ) = ( 1 / A ) )"),
        ("co", "dvmptco", "s t a b cy dy da dout e f"),
        ("ela", "ellogdm", "d",
         "|- ( A e. D <-> ( A e. CC /\\ ( A e. RR -> A e. RR+ ) ) )"),
        ("acc", "simplbi", "ela"),
        ("ac", "syl", "a acc"),
        ("an0", "logdmn0", "d", "|- ( A e. D -> A =/= 0 )"),
        ("a0", "syl", "a an0"),
        ("bc", "dvmptcl", "s ac b da"),
        ("k1", "divrec2d", "bc ac a0"),
        ("k2", "eqcomd", "k1"),
        ("k3", "mpteq2dva", "k2"),
        ("q", "eqtrd", "co k3"),
    ],
)

ALL = [NEG, CADD, ADDC, CSUB, SUBC, CMULC, LOGT]
