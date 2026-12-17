"""Moved points of conjugates and of products of transpositions."""
AUTHOR = "opus"
CARD = "Mathlib.GroupTheory.Perm.Support.Finset.Card"
BASIC = "Mathlib.GroupTheory.Perm.Support.Finset.Basic"
F1O = "-1-1-onto->"
HTT = ("t", "|- T = ( pmTrsp ` D )")


def sub(steps, ph):
    """Replaces the placeholder antecedent ph in step formulas."""
    out = []
    for s in steps:
        if len(s) > 3:
            toks = [ph if t == "ph" else t for t in s[3].split(" ")]
            s = s[:3] + (" ".join(toks),)
        out.append(s)
    return out


C1 = f"( A e. V /\\ F : A --> A /\\ G : A {F1O} A )"
MF = "dom ( F \\ _I )"
CJ = "dom ( ( ( G o. F ) o. `' G ) \\ _I )"
hashmvdconj = dict(
    label="hashmvdconj", lean="Equiv.Perm.card__supportFinset__conj",
    module=CARD,
    text="Conjugation does not change the number of moved points.  "
    "Compare ~ f1omvdconj .",
    hyps=[],
    concl=f"|- ( {C1} -> ( # ` {CJ} ) = ( # ` {MF} ) )",
    steps=sub([
        ("ff", "simp2", "", f"|- ( ph -> F : A --> A )"),
        ("gf", "simp3", "", f"|- ( ph -> G : A {F1O} A )"),
        ("av", "simp1", "", "|- ( ph -> A e. V )"),
        ("mci", "f1omvdconj", "",
         f"|- ( ( F : A --> A /\\ G : A {F1O} A ) -> "
         f"{CJ} = ( G \" {MF} ) )"),
        ("mc", "syl2anc", "ff gf mci"),
        ("h1", "fveq2d", "mc",
         f"|- ( ph -> ( # ` {CJ} ) = ( # ` ( G \" {MF} ) ) )"),
        ("g1i", "f1of1", "", f"|- ( G : A {F1O} A -> G : A -1-1-> A )"),
        ("g1", "syl", "gf g1i"),
        ("dfi", "difss", "", "|- ( F \\ _I ) C_ F"),
        ("dsj", "dmss", "",
         f"|- ( ( F \\ _I ) C_ F -> {MF} C_ dom F )"),
        ("dsi", "ax-mp", "dfi dsj"),
        ("ds", "a1i", "dsi", f"|- ( ph -> {MF} C_ dom F )"),
        ("fdi", "fdm", "", "|- ( F : A --> A -> dom F = A )"),
        ("fd", "syl", "ff fdi"),
        ("ss", "sseqtrd", "ds fd", f"|- ( ph -> {MF} C_ A )"),
        ("ex", "ssexd", "av ss", f"|- ( ph -> {MF} e. _V )"),
        ("eni", "f1imaeng", "",
         f"|- ( ( G : A -1-1-> A /\\ {MF} C_ A /\\ {MF} e. _V ) -> "
         f"( G \" {MF} ) ~~ {MF} )"),
        ("en", "syl3anc", "g1 ss ex eni"),
        ("hei", "hasheni", "",
         f"|- ( ( G \" {MF} ) ~~ {MF} -> "
         f"( # ` ( G \" {MF} ) ) = ( # ` {MF} ) )"),
        ("he", "syl", "en hei"),
        ("qed", "eqtrd", "h1 he"),
    ], C1),
)

P3 = "( D e. V /\\ ( X e. D /\\ Y e. D /\\ Z e. D ) /\\ " \
    "( X =/= Y /\\ X =/= Z /\\ Y =/= Z ) )"
S = "( T ` { X , Y } )"
U = "( T ` { Y , Z } )"
H = f"( {S} o. {U} )"
MH = f"dom ( {H} \\ _I )"
TP = "{ X , Y , Z }"
TRI = "( D e. V /\\ {0} C_ D /\\ {0} ~~ 2o )"


def pair(name, a, b, pa, pb, ne):
    """Returns steps: the pair is in D, has two elements, and T is a map."""
    pr = f"{{ {a} , {b} }}"
    return [
        (name + "s", "prssd", f"{pa} {pb}", f"|- ( ph -> {pr} C_ D )"),
        (name + "nn", "neneqd", ne),
        (name + "e", "enpr2d", f"{pa} {pb} {name}nn",
         f"|- ( ph -> {pr} ~~ 2o )"),
        (name + "fi", "pmtrf", "t",
         f"|- ( {TRI.format(pr)} -> ( T ` {pr} ) : D --> D )"),
        (name + "f", "syl3anc", f"dv {name}s {name}e {name}fi"),
        (name + "mi", "pmtrmvd", "t",
         f"|- ( {TRI.format(pr)} -> dom ( ( T ` {pr} ) \\ _I ) = {pr} )"),
        (name + "m", "syl3anc", f"dv {name}s {name}e {name}mi"),
    ]


def swapfv(name, a, b, pa, pb, ne, flip):
    """Returns steps proving ( T ` { b , a } ) ` a = b, or with the pair
    written { a , b } when flip is false."""
    pr = f"{{ {a} , {b} }}"
    st = [
        (name + "3", "3jca", f"{pa} {pb} {ne}",
         f"|- ( ph -> ( {a} e. D /\\ {b} e. D /\\ {a} =/= {b} ) )"),
        (name + "i", "pmtrprfv", "t",
         f"|- ( ( D e. V /\\ ( {a} e. D /\\ {b} e. D /\\ {a} =/= {b} ) ) "
         f"-> ( ( T ` {pr} ) ` {a} ) = {b} )"),
        (name + ("v" if flip else ""), "syl2anc", f"dv {name}3 {name}i"),
    ]
    if flip:
        rp = f"{{ {b} , {a} }}"
        st += [
            (name + "c", "prcom", "", f"|- {pr} = {rp}"),
            (name + "f", "fveq2i", name + "c",
             f"|- ( T ` {pr} ) = ( T ` {rp} )"),
            (name + "g", "fveq1i", name + "f",
             f"|- ( ( T ` {pr} ) ` {a} ) = ( ( T ` {rp} ) ` {a} )"),
            (name, "eqtr3id", f"{name}g {name}v",
             f"|- ( ph -> ( ( T ` {rp} ) ` {a} ) = {b} )"),
        ]
    return st


pmtrcomvd = dict(
    label="pmtrcomvd", lean="Equiv.Perm.supportFinset__swap__mul__swap",
    module=BASIC,
    text="The product of two transpositions sharing exactly one point moves "
    "the three points involved.  Compare ~ pmtrmvd and ~ pmtr3ncom .",
    hyps=[HTT],
    concl=f"|- ( {P3} -> {MH} = {TP} )",
    steps=sub([
        ("dv", "simp1", "", "|- ( ph -> D e. V )"),
        ("xd", "simp21", "", "|- ( ph -> X e. D )"),
        ("yd", "simp22", "", "|- ( ph -> Y e. D )"),
        ("zd", "simp23", "", "|- ( ph -> Z e. D )"),
        ("nxy", "simp31", "", "|- ( ph -> X =/= Y )"),
        ("nxz", "simp32", "", "|- ( ph -> X =/= Z )"),
        ("nyz", "simp33", "", "|- ( ph -> Y =/= Z )"),
    ] + pair("s", "X", "Y", "xd", "yd", "nxy")
      + pair("u", "Y", "Z", "yd", "zd", "nyz") + [
        ("mci", "mvdco", "",
         f"|- {MH} C_ ( dom ( {S} \\ _I ) u. dom ( {U} \\ _I ) )"),
        ("mc", "a1i", "mci",
         f"|- ( ph -> {MH} C_ ( dom ( {S} \\ _I ) u. dom ( {U} \\ _I ) ) )"),
        ("un", "uneq12d", "sm um",
         f"|- ( ph -> ( dom ( {S} \\ _I ) u. dom ( {U} \\ _I ) ) = "
         "( { X , Y } u. { Y , Z } ) )"),
        ("m1", "sseqtrd", "mc un",
         f"|- ( ph -> {MH} C_ ( {{ X , Y }} u. {{ Y , Z }} ) )"),
        ("xti", "tpid1g", "", f"|- ( X e. D -> X e. {TP} )"),
        ("xt", "syl", "xd xti"),
        ("yti", "tpid2g", "", f"|- ( Y e. D -> Y e. {TP} )"),
        ("yt", "syl", "yd yti"),
        ("zti", "tpid3g", "", f"|- ( Z e. D -> Z e. {TP} )"),
        ("zt", "syl", "zd zti"),
        ("p1", "prssd", "xt yt", f"|- ( ph -> {{ X , Y }} C_ {TP} )"),
        ("p2", "prssd", "yt zt", f"|- ( ph -> {{ Y , Z }} C_ {TP} )"),
        ("pu", "unssd", "p1 p2",
         f"|- ( ph -> ( {{ X , Y }} u. {{ Y , Z }} ) C_ {TP} )"),
        ("le", "sstrd", "m1 pu", f"|- ( ph -> {MH} C_ {TP} )"),
        ("hf", "fcod", "sf uf", f"|- ( ph -> {H} : D --> D )"),
        ("hn", "ffnd", "hf", f"|- ( ph -> {H} Fn D )"),
        ("nyx", "necomd", "nxy", "|- ( ph -> Y =/= X )"),
        ("nzx", "necomd", "nxz", "|- ( ph -> Z =/= X )"),
        ("nzy", "necomd", "nyz", "|- ( ph -> Z =/= Y )"),
        # Value at X: U fixes X, S sends X to Y.
        ("d3", "3jca", "yd zd xd",
         "|- ( ph -> ( Y e. D /\\ Z e. D /\\ X e. D ) )"),
        ("n3", "3jca", "nyz nyx nzx",
         "|- ( ph -> ( Y =/= Z /\\ Y =/= X /\\ Z =/= X ) )"),
        ("uxi", "pmtrprfv3", "t",
         f"|- ( ( D e. V /\\ ( Y e. D /\\ Z e. D /\\ X e. D ) /\\ "
         f"( Y =/= Z /\\ Y =/= X /\\ Z =/= X ) ) -> ( {U} ` X ) = X )"),
        ("ux", "syl3anc", "dv d3 n3 uxi"),
        ("sx1", "fveq2d", "ux",
         f"|- ( ph -> ( {S} ` ( {U} ` X ) ) = ( {S} ` X ) )"),
    ] + swapfv("sx", "X", "Y", "xd", "yd", "nxy", False) + [
        ("axne", "eqnetrd", "sx nyx", f"|- ( ph -> ( {S} ` X ) =/= X )"),
    ] + [
        ("mxci", "fvco3", "",
         f"|- ( ( {U} : D --> D /\\ X e. D ) -> "
         f"( {H} ` X ) = ( {S} ` ( {U} ` X ) ) )"),
        ("mxc", "syl2anc", "uf xd mxci"),
        ("mxe", "eqtrd", "mxc sx1",
         f"|- ( ph -> ( {H} ` X ) = ( {S} ` X ) )"),
        ("mxn", "eqnetrd", "mxe axne", f"|- ( ph -> ( {H} ` X ) =/= X )"),
        ("mxbi", "fnelnfp", "",
         f"|- ( ( {H} Fn D /\\ X e. D ) -> ( X e. {MH} <-> "
         f"( {H} ` X ) =/= X ) )"),
        ("mxb", "syl2anc", "hn xd mxbi"),
        ("mx", "mpbird", "mxn mxb"),
    ]
      # Value at Y: U sends Y to Z, S fixes Z.
      + swapfv("uy", "Y", "Z", "yd", "zd", "nyz", False) + [
        ("dz3", "3jca", "xd yd zd",
         "|- ( ph -> ( X e. D /\\ Y e. D /\\ Z e. D ) )"),
        ("nz3", "3jca", "nxy nxz nyz",
         "|- ( ph -> ( X =/= Y /\\ X =/= Z /\\ Y =/= Z ) )"),
        ("szi", "pmtrprfv3", "t",
         f"|- ( {P3} -> ( {S} ` Z ) = Z )"),
        ("sz", "syl3anc", "dv dz3 nz3 szi"),
        ("sy1", "fveq2d", "uy",
         f"|- ( ph -> ( {S} ` ( {U} ` Y ) ) = ( {S} ` Z ) )"),
        ("myci", "fvco3", "",
         f"|- ( ( {U} : D --> D /\\ Y e. D ) -> "
         f"( {H} ` Y ) = ( {S} ` ( {U} ` Y ) ) )"),
        ("myc", "syl2anc", "uf yd myci"),
        ("mye", "3eqtrd", "myc sy1 sz",
         f"|- ( ph -> ( {H} ` Y ) = Z )"),
        ("myn", "eqnetrd", "mye nzy", f"|- ( ph -> ( {H} ` Y ) =/= Y )"),
        ("mybi", "fnelnfp", "",
         f"|- ( ( {H} Fn D /\\ Y e. D ) -> ( Y e. {MH} <-> "
         f"( {H} ` Y ) =/= Y ) )"),
        ("myb", "syl2anc", "hn yd mybi"),
        ("my", "mpbird", "myn myb"),
    ]
      # Value at Z: U sends Z to Y, S sends Y to X.
      + swapfv("uz", "Z", "Y", "zd", "yd", "nzy", True)
      + swapfv("sy", "Y", "X", "yd", "xd", "nyx", True) + [
        ("sz1", "fveq2d", "uz",
         f"|- ( ph -> ( {S} ` ( {U} ` Z ) ) = ( {S} ` Y ) )"),
        ("mzci", "fvco3", "",
         f"|- ( ( {U} : D --> D /\\ Z e. D ) -> "
         f"( {H} ` Z ) = ( {S} ` ( {U} ` Z ) ) )"),
        ("mzc", "syl2anc", "uf zd mzci"),
        ("mze", "3eqtrd", "mzc sz1 sy",
         f"|- ( ph -> ( {H} ` Z ) = X )"),
        ("mzn", "eqnetrd", "mze nxz", f"|- ( ph -> ( {H} ` Z ) =/= Z )"),
        ("mzbi", "fnelnfp", "",
         f"|- ( ( {H} Fn D /\\ Z e. D ) -> ( Z e. {MH} <-> "
         f"( {H} ` Z ) =/= Z ) )"),
        ("mzb", "syl2anc", "hn zd mzbi"),
        ("mz", "mpbird", "mzn mzb"),
        ("gei", "tpssi", "",
         f"|- ( ( X e. {MH} /\\ Y e. {MH} /\\ Z e. {MH} ) -> {TP} C_ {MH} )"),
        ("ge", "syl3anc", "mx my mz gei"),
        ("qed", "eqssd", "le ge"),
    ], P3),
)

ALL = [hashmvdconj, pmtrcomvd]
