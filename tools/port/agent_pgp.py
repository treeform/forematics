"""p-groups, from Mathlib's GroupTheory.PGroup."""
AUTHOR = "opus"
PG = "Mathlib.GroupTheory.PGroup"
HB = ("b", "|- X = ( Base ` G )")
HY = ("y", "|- Y = ( Base ` H )")
HO = ("o", "|- O = ( od ` G )")
HT = ("t", "|- .x. = ( .g ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
OG, OH = "( od ` G )", "( od ` H )"
FH = "F e. ( G GrpHom H )"
PR = "( P e. Prime /\\ G e. Grp )"
PN = "( P ^ n )"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} {v} $." for v in names]
    if len(bound) > 1:
        lines.append(f"$d {' '.join(bound)} $.")
    return lines


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def regroup(i, s, a1, a2, name="qed"):
    """Turns ( A <-> ( p /\\ g /\\ a1 ) ) and ( ( p /\\ g ) /\\ a1 ) <->
    ( ( p /\\ g ) /\\ a2 ) into ( A <-> ( p /\\ g /\\ a2 ) )."""
    return [
        (name + "d1", "df-3an", "", f"|- ( ( P e. Prime /\\ G e. Grp /\\ "
         f"{a1} ) <-> ( {PR} /\\ {a1} ) )"),
        (name + "i2", "bitri", f"{i} {name}d1"),
        (name + "i3", "bitri", f"{name}i2 {s}"),
        (name + "d2", "df-3an", "", f"|- ( ( P e. Prime /\\ G e. Grp /\\ "
         f"{a2} ) <-> ( {PR} /\\ {a2} ) )"),
        (name, "bitr4i", f"{name}i3 {name}d2"),
    ]


A1 = f"A. x e. X E. n e. NN0 ( {OG} ` x ) = {PN}"
A2 = f"A. x e. X E. n e. NN0 ( {PN} .x. x ) = .0."
CX = f"( {PR} /\\ x e. X )"
pgpmulgb = dict(
    label="pgpmulgb", lean="isPGroup__iff__pow__pow__eq__one", module=PG,
    text="A group is a ` P ` -group iff every element is annihilated by "
    "some power of ` P ` .  Compare ~ ispgp .",
    hyps=[HB, HT, HZ],
    concl=f"|- ( P pGrp G <-> ( P e. Prime /\\ G e. Grp /\\ {A2} ) )",
    dvlines=dvs(("m", "n", "x"), ("G", "P", "X", ".x.", ".0.")),
    steps=[
        eqid("oe", OG),
        ("g", "simplr", "", f"|- ( {CX} -> G e. Grp )"),
        ("m0", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
        ("m", "syl", "g m0"),
        ("x", "simpr", "", f"|- ( {CX} -> x e. X )"),
        ("p", "simpll", "", f"|- ( {CX} -> P e. Prime )"),
        ("e0", "odprmpwb", "b oe t z", "|- ( ( G e. Mnd /\\ x e. X /\\ "
         f"P e. Prime ) -> ( E. n e. NN0 ( {OG} ` x ) = {PN} <-> "
         f"E. m e. NN0 ( ( P ^ m ) .x. x ) = .0. ) )"),
        ("e1", "syl3anc", "m x p e0"),
        ("cv0", "oveq2", "", f"|- ( m = n -> ( P ^ m ) = {PN} )"),
        ("cv1", "oveq1d", "cv0", f"|- ( m = n -> ( ( P ^ m ) .x. x ) = "
         f"( {PN} .x. x ) )"),
        ("cv2", "eqeq1d", "cv1", f"|- ( m = n -> ( ( ( P ^ m ) .x. x ) = "
         f".0. <-> ( {PN} .x. x ) = .0. ) )"),
        ("cv", "cbvrexvw", "cv2", "|- ( E. m e. NN0 ( ( P ^ m ) .x. x ) = "
         f".0. <-> E. n e. NN0 ( {PN} .x. x ) = .0. )"),
        ("e", "bitrdi", "e1 cv"),
        ("r", "ralbidva", "e"),
        ("s", "pm5.32i", "r"),
        ("i", "ispgp", "b oe", f"|- ( P pGrp G <-> ( P e. Prime /\\ "
         f"G e. Grp /\\ {A1} ) )"),
    ] + regroup("i", "s", A1, A2),
)

TG, ZG = "( .g ` G )", "( 0g ` G )"
A2G = f"A. x e. X E. n e. NN0 ( {PN} {TG} x ) = {ZG}"
A3 = f"A. x e. X E. n e. NN0 ( O ` x ) || {PN}"
CN = f"( {CX} /\\ n e. NN0 )"
pgpoddvdsb = dict(
    label="pgpoddvdsb", lean="isPGroup__iff__orderOf__dvd__pow", module=PG,
    text="A group is a ` P ` -group iff the order of every element divides "
    "some power of ` P ` .  Compare ~ ispgp .",
    hyps=[HB, HO],
    concl=f"|- ( P pGrp G <-> ( P e. Prime /\\ G e. Grp /\\ {A3} ) )",
    dvlines=dvs(("n", "x"), ("G", "P", "X", "O")),
    steps=[
        eqid("te", TG),
        eqid("ze", ZG),
        ("i", "pgpmulgb", "b te ze", f"|- ( P pGrp G <-> ( P e. Prime /\\ "
         f"G e. Grp /\\ {A2G} ) )"),
        ("g", "simplr", "", f"|- ( {CX} -> G e. Grp )"),
        ("g2", "adantr", "g", f"|- ( {CN} -> G e. Grp )"),
        ("x", "simpr", "", f"|- ( {CX} -> x e. X )"),
        ("x2", "adantr", "x", f"|- ( {CN} -> x e. X )"),
        ("p", "simpll", "", f"|- ( {CX} -> P e. Prime )"),
        ("p2", "adantr", "p", f"|- ( {CN} -> P e. Prime )"),
        ("pn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p2 pn0"),
        ("nn", "simpr", "", f"|- ( {CN} -> n e. NN0 )"),
        ("en", "nnexpcld", "pn nn", f"|- ( {CN} -> {PN} e. NN )"),
        ("ez", "nnzd", "en"),
        ("d0", "oddvds", "b o te ze", f"|- ( ( G e. Grp /\\ x e. X /\\ "
         f"{PN} e. ZZ ) -> ( ( O ` x ) || {PN} <-> ( {PN} {TG} x ) = "
         f"{ZG} ) )"),
        ("d", "syl3anc", "g2 x2 ez d0"),
        ("dc", "bicomd", "d"),
        ("rx", "rexbidva", "dc"),
        ("r", "ralbidva", "rx"),
        ("s", "pm5.32i", "r"),
    ] + regroup("i", "s", A2G, A3),
)

C3 = f"( P pGrp G /\\ {FH} /\\ F : X -onto-> Y )"
C3Y = f"( {C3} /\\ y e. Y )"
C3X = f"( {C3Y} /\\ x e. X )"
FX = "( F ` x )"
OFX = f"( {OH} ` {FX} )"
OX = f"( {OG} ` x )"
pgpghmfo = dict(
    label="pgpghmfo", lean="IsPGroup.of__surjective", module=PG,
    text="The image of a ` P ` -group under a surjective group "
    "homomorphism is a ` P ` -group.",
    hyps=[HB, HY],
    concl=f"|- ( {C3} -> P pGrp H )",
    dvlines=dvs(("n", "x", "y"), ("F", "G", "H", "P", "X", "Y")),
    steps=[
        eqid("oh", OH),
        eqid("og", OG),
        ("i", "pgpoddvdsb", "y oh", f"|- ( P pGrp H <-> ( P e. Prime /\\ "
         f"H e. Grp /\\ A. y e. Y E. n e. NN0 ( {OH} ` y ) || {PN} ) )"),
        ("pg", "simp1", "", f"|- ( {C3} -> P pGrp G )"),
        ("p0", "pgpprm", "", "|- ( P pGrp G -> P e. Prime )"),
        ("p", "syl", "pg p0"),
        ("f", "simp2", "", f"|- ( {C3} -> {FH} )"),
        ("h0", "ghmgrp2", "", f"|- ( {FH} -> H e. Grp )"),
        ("h", "syl", "f h0"),
        ("o", "simp3", "", f"|- ( {C3} -> F : X -onto-> Y )"),
        ("oy", "adantr", "o", f"|- ( {C3Y} -> F : X -onto-> Y )"),
        ("yy", "simpr", "", f"|- ( {C3Y} -> y e. Y )"),
        ("el0", "foelrn", "", "|- ( ( F : X -onto-> Y /\\ y e. Y ) -> "
         f"E. x e. X y = {FX} )"),
        ("el", "syl2anc", "oy yy el0"),
        ("a0", "ispgp", "b og", f"|- ( P pGrp G <-> ( P e. Prime /\\ "
         f"G e. Grp /\\ {A1} ) )"),
        ("a1", "simp3bi", "a0", f"|- ( P pGrp G -> {A1} )"),
        ("a2", "syl", "pg a1"),
        ("a3", "adantr", "a2", f"|- ( {C3Y} -> {A1} )"),
        ("a4", "adantr", "a3", f"|- ( {C3X} -> {A1} )"),
        ("xx", "simpr", "", f"|- ( {C3X} -> x e. X )"),
        ("rs", "rspa", "", f"|- ( ( {A1} /\\ x e. X ) -> "
         f"E. n e. NN0 {OX} = {PN} )"),
        ("ox", "syl2anc", "a4 xx rs"),
        ("f2", "adantr", "f", f"|- ( {C3Y} -> {FH} )"),
        ("f3", "adantr", "f2", f"|- ( {C3X} -> {FH} )"),
        ("m0", "ghmmhm", "", f"|- ( {FH} -> F e. ( G MndHom H ) )"),
        ("m", "syl", "f3 m0"),
        ("dv0", "odmhmdvds", "b og oh", "|- ( ( F e. ( G MndHom H ) /\\ "
         f"x e. X ) -> {OFX} || {OX} )"),
        ("dv", "syl2anc", "m xx dv0"),
        ("bq", "breq2", "", f"|- ( {OX} = {PN} -> ( {OFX} || {OX} <-> "
         f"{OFX} || {PN} ) )"),
        ("bq2", "biimpcd", "bq"),
        ("bq3", "syl", "dv bq2"),
        ("bq4", "adantr", "bq3", f"|- ( ( {C3X} /\\ n e. NN0 ) -> "
         f"( {OX} = {PN} -> {OFX} || {PN} ) )"),
        ("rx", "reximdva", "bq4"),
        ("ex", "mpd", "ox rx"),
        ("fv", "fveq2", "", f"|- ( y = {FX} -> ( {OH} ` y ) = {OFX} )"),
        ("fv2", "breq1d", "fv", f"|- ( y = {FX} -> ( ( {OH} ` y ) || {PN} "
         f"<-> {OFX} || {PN} ) )"),
        ("fv3", "rexbidv", "fv2", f"|- ( y = {FX} -> ( E. n e. NN0 "
         f"( {OH} ` y ) || {PN} <-> E. n e. NN0 {OFX} || {PN} ) )"),
        ("fv4", "biimprcd", "fv3"),
        ("ry", "syl", "ex fv4"),
        ("rl", "rexlimdva", "ry"),
        ("ra0", "mpd", "el rl"),
        ("ra", "ralrimiva", "ra0"),
        ("qed", "syl3anbrc", "p h ra i"),
    ],
)

C4 = f"( P pGrp H /\\ {FH} /\\ F : X -1-1-> Y )"
C4X = f"( {C4} /\\ x e. X )"
pgpghmf1 = dict(
    label="pgpghmf1", lean="IsPGroup.of__injective", module=PG,
    text="If there is an injective group homomorphism from ` G ` into a "
    "` P ` -group, then ` G ` is a ` P ` -group.",
    hyps=[HB, HY],
    concl=f"|- ( {C4} -> P pGrp G )",
    dvlines=dvs(("n", "x", "y"), ("F", "G", "H", "P", "X", "Y")),
    steps=[
        eqid("oh", OH),
        eqid("og", OG),
        ("i", "ispgp", "b og", f"|- ( P pGrp G <-> ( P e. Prime /\\ "
         f"G e. Grp /\\ {A1} ) )"),
        ("ph", "simp1", "", f"|- ( {C4} -> P pGrp H )"),
        ("p0", "pgpprm", "", "|- ( P pGrp H -> P e. Prime )"),
        ("p", "syl", "ph p0"),
        ("f", "simp2", "", f"|- ( {C4} -> {FH} )"),
        ("g0", "ghmgrp1", "", f"|- ( {FH} -> G e. Grp )"),
        ("g", "syl", "f g0"),
        ("a0", "ispgp", "y oh", f"|- ( P pGrp H <-> ( P e. Prime /\\ "
         f"H e. Grp /\\ A. y e. Y E. n e. NN0 ( {OH} ` y ) = {PN} ) )"),
        ("a1", "simp3bi", "a0", f"|- ( P pGrp H -> A. y e. Y E. n e. NN0 "
         f"( {OH} ` y ) = {PN} )"),
        ("a2", "syl", "ph a1"),
        ("a3", "adantr", "a2", f"|- ( {C4X} -> A. y e. Y E. n e. NN0 "
         f"( {OH} ` y ) = {PN} )"),
        ("fv", "fveq2", "", f"|- ( y = {FX} -> ( {OH} ` y ) = {OFX} )"),
        ("fv2", "eqeq1d", "fv", f"|- ( y = {FX} -> ( ( {OH} ` y ) = {PN} "
         f"<-> {OFX} = {PN} ) )"),
        ("fv3", "rexbidv", "fv2", f"|- ( y = {FX} -> ( E. n e. NN0 "
         f"( {OH} ` y ) = {PN} <-> E. n e. NN0 {OFX} = {PN} ) )"),
        ("i1", "simp3", "", f"|- ( {C4} -> F : X -1-1-> Y )"),
        ("i2", "adantr", "i1", f"|- ( {C4X} -> F : X -1-1-> Y )"),
        ("ff0", "f1f", "", "|- ( F : X -1-1-> Y -> F : X --> Y )"),
        ("ff", "syl", "i2 ff0"),
        ("xx", "simpr", "", f"|- ( {C4X} -> x e. X )"),
        ("fx", "ffvelcdmd", "ff xx"),
        ("e", "rspcdva", "fv3 a3 fx", f"|- ( {C4X} -> E. n e. NN0 "
         f"{OFX} = {PN} )"),
        ("f2", "adantr", "f", f"|- ( {C4X} -> {FH} )"),
        ("m0", "ghmmhm", "", f"|- ( {FH} -> F e. ( G MndHom H ) )"),
        ("m", "syl", "f2 m0"),
        ("q0", "odmhmf1", "b og oh", "|- ( ( F e. ( G MndHom H ) /\\ "
         f"F : X -1-1-> Y /\\ x e. X ) -> {OFX} = {OX} )"),
        ("q", "syl3anc", "m i2 xx q0"),
        ("q2", "eqeq1d", "q", f"|- ( {C4X} -> ( {OFX} = {PN} <-> "
         f"{OX} = {PN} ) )"),
        ("q3", "rexbidv", "q2", f"|- ( {C4X} -> ( E. n e. NN0 {OFX} = {PN} "
         f"<-> E. n e. NN0 {OX} = {PN} ) )"),
        ("r", "mpbid", "e q3"),
        ("ra", "ralrimiva", "r"),
        ("qed", "syl3anbrc", "p g ra i"),
    ],
)

FI = "F e. ( G GrpIso H )"
C5 = f"( P pGrp G /\\ {FI} )"
pgpgim = dict(
    label="pgpgim", lean="IsPGroup.of__equiv", module=PG,
    text="A group isomorphic to a ` P ` -group is a ` P ` -group.",
    hyps=[HB, HY],
    concl=f"|- ( {C5} -> P pGrp H )",
    steps=[
        ("pg", "simpl", "", f"|- ( {C5} -> P pGrp G )"),
        ("fi", "simpr", "", f"|- ( {C5} -> {FI} )"),
        ("m0", "gimghm", "", f"|- ( {FI} -> {FH} )"),
        ("m", "syl", "fi m0"),
        ("o0", "gimf1o", "b y", f"|- ( {FI} -> F : X -1-1-onto-> Y )"),
        ("o", "syl", "fi o0"),
        ("s0", "f1ofo", "", "|- ( F : X -1-1-onto-> Y -> F : X -onto-> Y )"),
        ("s", "syl", "o s0"),
        ("q0", "pgpghmfo", "b y", f"|- ( {C3} -> P pGrp H )"),
        ("qed", "syl3anc", "pg m s q0"),
    ],
)

QR = "( G ~QG Y )"
QF = f"( x e. X |-> [ x ] {QR} )"
NS = "Y e. ( NrmSGrp ` G )"
C6 = f"( P pGrp G /\\ {NS} )"
pgpqus = dict(
    label="pgpqus", lean="IsPGroup.to__quotient", module=PG,
    text="A quotient group of a ` P ` -group is a ` P ` -group.",
    hyps=[HB, ("h", f"|- H = ( G /s {QR} )")],
    concl=f"|- ( {C6} -> P pGrp H )",
    dvlines=dvs(("x",), ("G", "H", "P", "X", "Y")),
    steps=[
        eqid("fe", QF),
        ("ns", "simpr", "", f"|- ( {C6} -> {NS} )"),
        ("gh0", "qusghm", "b h fe",
         f"|- ( {NS} -> {QF} e. ( G GrpHom H ) )"),
        ("gh", "syl", "ns gh0"),
        ("hq", "a1i", "h", f"|- ( {C6} -> H = ( G /s {QR} ) )"),
        ("xb", "a1i", "b", f"|- ( {C6} -> X = ( Base ` G ) )"),
        ("rv", "ovexd", "", f"|- ( {C6} -> {QR} e. _V )"),
        ("pg", "simpl", "", f"|- ( {C6} -> P pGrp G )"),
        ("g0", "pgpgrp", "", "|- ( P pGrp G -> G e. Grp )"),
        ("g", "syl", "pg g0"),
        ("fo", "quslem", "hq xb fe rv g",
         f"|- ( {C6} -> {QF} : X -onto-> ( X /. {QR} ) )"),
        ("qb", "qusbas", "hq xb rv g",
         f"|- ( {C6} -> ( X /. {QR} ) = ( Base ` H ) )"),
        ("fe2", "foeq3", "", f"|- ( ( X /. {QR} ) = ( Base ` H ) -> "
         f"( {QF} : X -onto-> ( X /. {QR} ) <-> "
         f"{QF} : X -onto-> ( Base ` H ) ) )"),
        ("fe3", "syl", "qb fe2"),
        ("fo2", "mpbid", "fo fe3"),
        eqid("hb", "( Base ` H )"),
        ("q0", "pgpghmfo", "b hb", f"|- ( ( P pGrp G /\\ {QF} e. "
         f"( G GrpHom H ) /\\ {QF} : X -onto-> ( Base ` H ) ) -> P pGrp H )"),
        ("qed", "syl3anc", "pg gh fo2 q0"),
    ],
)



def ofeq(name, ctx, a, src, el="el"):
    """Returns steps giving E. n e. NN0 ( O ` a ) = ( P ^ n ) from a
    P-group hypothesis step `src` and an element step `a`."""
    oa = f"( O ` {a} )"
    return [
        (name + "a0", "ispgp", "b o", f"|- ( P pGrp G <-> ( P e. Prime /\\ "
         f"G e. Grp /\\ A. x e. X E. n e. NN0 ( O ` x ) = {PN} ) )"),
        (name + "a1", "simp3bi", name + "a0", "|- ( P pGrp G -> "
         f"A. x e. X E. n e. NN0 ( O ` x ) = {PN} )"),
        (name + "a2", "syl", f"{src} {name}a1"),
        (name + "f0", "fveq2", "", f"|- ( x = {a} -> ( O ` x ) = {oa} )"),
        (name + "f1", "eqeq1d", name + "f0", f"|- ( x = {a} -> "
         f"( ( O ` x ) = {PN} <-> {oa} = {PN} ) )"),
        (name + "f2", "rexbidv", name + "f1", f"|- ( x = {a} -> "
         f"( E. n e. NN0 ( O ` x ) = {PN} <-> E. n e. NN0 {oa} = {PN} ) )"),
        (name, "rspcdva", f"{name}f2 {name}a2 {el}",
         f"|- ( {ctx} -> E. n e. NN0 {oa} = {PN} )"),
    ]


def hashnn(name, g, xf):
    """Returns steps giving ( # ` X ) e. NN from G e. Grp and X e. Fin."""
    return [
        (name + "0", "grpbn0", "b", "|- ( G e. Grp -> X =/= (/) )"),
        (name + "1", "syl", f"{g} {name}0"),
        (name + "2", "hashnncl", "", "|- ( X e. Fin -> ( ( # ` X ) e. NN "
         "<-> X =/= (/) ) )"),
        (name + "3", "syl", f"{xf} {name}2"),
        (name, "mpbird", f"{name}1 {name}3"),
    ]


OA = "( O ` A )"
C7 = "( ( P pGrp G /\\ A e. X /\\ N e. ZZ ) /\\ ( P gcd N ) = 1 )"
C7N = f"( {C7} /\\ n e. NN0 )"
pgpodcoprm = dict(
    label="pgpodcoprm", lean="IsPGroup.orderOf__coprime", module=PG,
    text="In a ` P ` -group, the order of every element is coprime to every "
    "integer coprime to ` P ` .",
    hyps=[HB, HO],
    concl=f"|- ( {C7} -> ( {OA} gcd N ) = 1 )",
    dvlines=dvs(("n", "x"), ("A", "G", "N", "O", "P", "X")),
    steps=[
        ("pg", "simpl1", "", f"|- ( {C7} -> P pGrp G )"),
        ("el", "simpl2", "", f"|- ( {C7} -> A e. X )"),
        ("nz", "simpl3", "", f"|- ( {C7} -> N e. ZZ )"),
        ("g1", "simpr", "", f"|- ( {C7} -> ( P gcd N ) = 1 )"),
        *ofeq("e", C7, "A", "pg"),
        ("p0", "pgpprm", "", "|- ( P pGrp G -> P e. Prime )"),
        ("p1", "syl", "pg p0"),
        ("p2", "adantr", "p1", f"|- ( {C7N} -> P e. Prime )"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p2 pz0"),
        ("nz2", "adantr", "nz", f"|- ( {C7N} -> N e. ZZ )"),
        ("nn", "simpr", "", f"|- ( {C7N} -> n e. NN0 )"),
        ("g2", "adantr", "g1", f"|- ( {C7N} -> ( P gcd N ) = 1 )"),
        ("r0", "rpexp1i", "", "|- ( ( P e. ZZ /\\ N e. ZZ /\\ n e. NN0 ) -> "
         f"( ( P gcd N ) = 1 -> ( {PN} gcd N ) = 1 ) )"),
        ("r1", "syl3anc", "pz nz2 nn r0"),
        ("r", "mpd", "g2 r1"),
        ("o", "oveq1", "", f"|- ( {OA} = {PN} -> ( {OA} gcd N ) = "
         f"( {PN} gcd N ) )"),
        ("o2", "eqeq1d", "o", f"|- ( {OA} = {PN} -> ( ( {OA} gcd N ) = 1 "
         f"<-> ( {PN} gcd N ) = 1 ) )"),
        ("o3", "biimprcd", "o2"),
        ("q", "syl", "r o3"),
        ("rl", "rexlimdva", "q"),
        ("qed", "mpd", "e rl"),
    ],
)

C8 = "( P pGrp G /\\ A e. X /\\ A =/= .0. )"
E8 = f"( ( {C8} /\\ n e. NN0 ) /\\ {OA} = {PN} )"
pgpdvdsod = dict(
    label="pgpdvdsod", lean="IsPGroup.dvd__orderOf", module=PG,
    text="In a ` P ` -group, ` P ` divides the order of every element "
    "other than the identity.",
    hyps=[HB, HO, HZ],
    concl=f"|- ( {C8} -> P || {OA} )",
    dvlines=dvs(("n", "x"), ("A", "G", "O", "P", "X", ".0.")),
    steps=[
        ("pg", "simp1", "", f"|- ( {C8} -> P pGrp G )"),
        ("el", "simp2", "", f"|- ( {C8} -> A e. X )"),
        ("ne", "simp3", "", f"|- ( {C8} -> A =/= .0. )"),
        *ofeq("e", C8, "A", "pg"),
        ("p0", "pgpprm", "", "|- ( P pGrp G -> P e. Prime )"),
        ("p1", "syl", "pg p0"),
        ("p2", "ad2antrr", "p1", f"|- ( {E8} -> P e. Prime )"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p2 pz0"),
        ("nE", "simplr", "", f"|- ( {E8} -> n e. NN0 )"),
        ("eqE", "simpr", "", f"|- ( {E8} -> {OA} = {PN} )"),
        ("en", "elnn0", "", "|- ( n e. NN0 <-> ( n e. NN \\/ n = 0 ) )"),
        ("or", "sylib", "nE en"),
        ("pz1", "adantr", "pz", f"|- ( ( {E8} /\\ n e. NN ) -> P e. ZZ )"),
        ("nn1", "simpr", "", f"|- ( ( {E8} /\\ n e. NN ) -> n e. NN )"),
        ("dd0", "iddvdsexp", "", "|- ( ( P e. ZZ /\\ n e. NN ) -> "
         f"P || {PN} )"),
        ("dd", "syl2anc", "pz1 nn1 dd0"),
        ("eq1", "adantr", "eqE", f"|- ( ( {E8} /\\ n e. NN ) -> "
         f"{OA} = {PN} )"),
        ("c1", "breqtrrd", "dd eq1"),
        ("eq2", "adantr", "eqE", f"|- ( ( {E8} /\\ n = 0 ) -> "
         f"{OA} = {PN} )"),
        ("n0", "simpr", "", f"|- ( ( {E8} /\\ n = 0 ) -> n = 0 )"),
        ("pw", "oveq2d", "n0", f"|- ( ( {E8} /\\ n = 0 ) -> {PN} = "
         "( P ^ 0 ) )"),
        ("pc0", "adantr", "p2", f"|- ( ( {E8} /\\ n = 0 ) -> P e. Prime )"),
        ("pn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "pc0 pn0"),
        ("pc", "nncnd", "pn"),
        ("ex00", "exp0", "", "|- ( P e. CC -> ( P ^ 0 ) = 1 )"),
        ("ex0", "syl", "pc ex00"),
        ("t", "eqtrd", "eq2 pw"),
        ("t2", "eqtrd", "t ex0"),
        ("g0", "pgpgrp", "", "|- ( P pGrp G -> G e. Grp )"),
        ("g1", "syl", "pg g0"),
        ("g", "ad3antrrr", "g1", f"|- ( ( {E8} /\\ n = 0 ) -> G e. Grp )"),
        ("a", "ad3antrrr", "el", f"|- ( ( {E8} /\\ n = 0 ) -> A e. X )"),
        ("od0", "odeq1", "o z b", "|- ( ( G e. Grp /\\ A e. X ) -> "
         f"( {OA} = 1 <-> A = .0. ) )"),
        ("od", "syl2anc", "g a od0"),
        ("az", "mpbid", "t2 od"),
        ("ne2", "ad3antrrr", "ne", f"|- ( ( {E8} /\\ n = 0 ) -> "
         "A =/= .0. )"),
        ("c2", "pm2.21ddne", "az ne2", f"|- ( ( {E8} /\\ n = 0 ) -> "
         f"P || {OA} )"),
        ("c", "mpjaodan", "c1 c2 or"),
        ("rl", "rexlimdva2", "c"),
        ("qed", "mpd", "e rl"),
    ],
)

C9 = "( P pGrp G /\\ X e. Fin )"
HX = "( # ` X )"
KX = f"( P pCnt {HX} )"
pgphash1 = dict(
    label="pgphash1", lean="IsPGroup.card__eq__or__dvd", module=PG,
    text="A finite ` P ` -group is trivial or has order divisible by "
    "` P ` .",
    hyps=[HB],
    concl=f"|- ( {C9} -> ( {HX} = 1 \\/ P || {HX} ) )",
    steps=[
        ("pg", "simpl", "", f"|- ( {C9} -> P pGrp G )"),
        ("xf", "simpr", "", f"|- ( {C9} -> X e. Fin )"),
        ("g0", "pgpgrp", "", "|- ( P pGrp G -> G e. Grp )"),
        ("g", "syl", "pg g0"),
        ("p0", "pgpprm", "", "|- ( P pGrp G -> P e. Prime )"),
        ("p", "syl", "pg p0"),
        ("hx0", "pgphash", "b", f"|- ( {C9} -> {HX} = ( P ^ {KX} ) )"),
        *hashnn("hn", "g", "xf"),
        ("k0", "pccl", "", f"|- ( ( P e. Prime /\\ {HX} e. NN ) -> "
         f"{KX} e. NN0 )"),
        ("k", "syl2anc", "p hn k0"),
        ("en", "elnn0", "", f"|- ( {KX} e. NN0 <-> ( {KX} e. NN \\/ "
         f"{KX} = 0 ) )"),
        ("or", "sylib", "k en"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p pz0"),
        ("pz1", "adantr", "pz", f"|- ( ( {C9} /\\ {KX} e. NN ) -> "
         "P e. ZZ )"),
        ("kk", "simpr", "", f"|- ( ( {C9} /\\ {KX} e. NN ) -> "
         f"{KX} e. NN )"),
        ("dd0", "iddvdsexp", "", f"|- ( ( P e. ZZ /\\ {KX} e. NN ) -> "
         f"P || ( P ^ {KX} ) )"),
        ("dd", "syl2anc", "pz1 kk dd0"),
        ("hx1", "adantr", "hx0", f"|- ( ( {C9} /\\ {KX} e. NN ) -> "
         f"{HX} = ( P ^ {KX} ) )"),
        ("c10", "breqtrrd", "dd hx1"),
        ("c1", "olcd", "c10", f"|- ( ( {C9} /\\ {KX} e. NN ) -> "
         f"( {HX} = 1 \\/ P || {HX} ) )"),
        ("hx2", "adantr", "hx0", f"|- ( ( {C9} /\\ {KX} = 0 ) -> "
         f"{HX} = ( P ^ {KX} ) )"),
        ("k0e", "simpr", "", f"|- ( ( {C9} /\\ {KX} = 0 ) -> {KX} = 0 )"),
        ("pw", "oveq2d", "k0e", f"|- ( ( {C9} /\\ {KX} = 0 ) -> "
         f"( P ^ {KX} ) = ( P ^ 0 ) )"),
        ("pn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn1", "syl", "p pn0"),
        ("pn", "adantr", "pn1", f"|- ( ( {C9} /\\ {KX} = 0 ) -> "
         "P e. NN )"),
        ("pc", "nncnd", "pn"),
        ("ex00", "exp0", "", "|- ( P e. CC -> ( P ^ 0 ) = 1 )"),
        ("ex0", "syl", "pc ex00"),
        ("t", "eqtrd", "hx2 pw"),
        ("t2", "eqtrd", "t ex0"),
        ("c2", "orcd", "t2", f"|- ( ( {C9} /\\ {KX} = 0 ) -> "
         f"( {HX} = 1 \\/ P || {HX} ) )"),
        ("qed", "mpjaodan", "c1 c2 or"),
    ],
)

C10 = "( P pGrp G /\\ Y e. ( SubGrp ` G ) /\\ X e. Fin )"
QS = "( X /. .~ )"
HQ = f"( # ` {QS} )"
pgpidx = dict(
    label="pgpidx", lean="IsPGroup.index", module=PG,
    text="In a finite ` P ` -group, the index of every subgroup is a power of "
    "` P ` .  Mathlib assumes only that the index is finite.",
    hyps=[HB, ("r", "|- .~ = ( G ~QG Y )")],
    concl=f"|- ( {C10} -> E. n e. NN0 {HQ} = {PN} )",
    dvlines=dvs(("n",), ("G", "P", "X", "Y", ".~")),
    steps=[
        ("pg", "simp1", "", f"|- ( {C10} -> P pGrp G )"),
        ("y", "simp2", "", f"|- ( {C10} -> Y e. ( SubGrp ` G ) )"),
        ("xf", "simp3", "", f"|- ( {C10} -> X e. Fin )"),
        ("g0", "pgpgrp", "", "|- ( P pGrp G -> G e. Grp )"),
        ("g", "syl", "pg g0"),
        ("p0", "pgpprm", "", "|- ( P pGrp G -> P e. Prime )"),
        ("p", "syl", "pg p0"),
        ("d0", "lagidxdvds", "b r", "|- ( ( Y e. ( SubGrp ` G ) /\\ "
         f"X e. Fin ) -> {HQ} || {HX} )"),
        ("d", "syl2anc", "y xf d0"),
        *hashnn("hn", "g", "xf"),
        ("hx0", "pgphash", "b", f"|- ( ( P pGrp G /\\ X e. Fin ) -> "
         f"{HX} = ( P ^ {KX} ) )"),
        ("hx", "syl2anc", "pg xf hx0"),
        ("d2", "breqtrd", "d hx"),
        ("z0", "dvdszrcl", "", f"|- ( {HQ} || {HX} -> ( {HQ} e. ZZ /\\ "
         f"{HX} e. ZZ ) )"),
        ("z1", "syl", "d z0"),
        ("z", "simpld", "z1"),
        ("qv0", "qsexg", "", f"|- ( X e. Fin -> {QS} e. _V )"),
        ("qv", "syl", "xf qv0"),
        ("ge0", "hashge0", "", f"|- ( {QS} e. _V -> 0 <_ {HQ} )"),
        ("ge", "syl", "qv ge0"),
        ("n00", "elnn0z", "", f"|- ( {HQ} e. NN0 <-> ( {HQ} e. ZZ /\\ "
         f"0 <_ {HQ} ) )"),
        ("n0", "sylanbrc", "z ge n00"),
        ("b0", "breq1", "", f"|- ( {HQ} = 0 -> ( {HQ} || {HX} <-> "
         f"0 || {HX} ) )"),
        ("b1", "biimpcd", "b0"),
        ("b2", "syl", "d b1"),
        ("hz", "nnzd", "hn"),
        ("zd0", "0dvds", "", f"|- ( {HX} e. ZZ -> ( 0 || {HX} <-> "
         f"{HX} = 0 ) )"),
        ("zd", "syl", "hz zd0"),
        ("b3", "sylibd", "b2 zd"),
        ("b4", "necon3d", "b3"),
        ("hne", "nnne0d", "hn"),
        ("ne", "mpd", "hne b4"),
        ("nn0", "elnnne0", "", f"|- ( {HQ} e. NN <-> ( {HQ} e. NN0 /\\ "
         f"{HQ} =/= 0 ) )"),
        ("nn", "sylanbrc", "n0 ne nn0"),
        ("k0", "pccl", "", f"|- ( ( P e. Prime /\\ {HX} e. NN ) -> "
         f"{KX} e. NN0 )"),
        ("k", "syl2anc", "p hn k0"),
        ("e0", "dvdsprmpweq", "", f"|- ( ( P e. Prime /\\ {HQ} e. NN /\\ "
         f"{KX} e. NN0 ) -> ( {HQ} || ( P ^ {KX} ) -> "
         f"E. n e. NN0 {HQ} = {PN} ) )"),
        ("e1", "syl3anc", "p nn k e0"),
        ("qed", "mpd", "d2 e1"),
    ],
)

GS, GT = "( G |`s S )", "( G |`s T )"
SG, TG2 = "S e. ( SubGrp ` G )", "T e. ( SubGrp ` G )"
C11 = f"( ( P pGrp {GT} /\\ {SG} /\\ {TG2} ) /\\ S C_ T )"
pgpsubgle = dict(
    label="pgpsubgle", lean="IsPGroup.to__le", module=PG,
    text="A subgroup of a ` P ` -subgroup is a ` P ` -subgroup.  Compare "
    "~ subgpgp .",
    hyps=[],
    concl=f"|- ( {C11} -> P pGrp {GS} )",
    steps=[
        ("pt", "simpl1", "", f"|- ( {C11} -> P pGrp {GT} )"),
        ("s", "simpl2", "", f"|- ( {C11} -> {SG} )"),
        ("t", "simpl3", "", f"|- ( {C11} -> {TG2} )"),
        ("st", "simpr", "", f"|- ( {C11} -> S C_ T )"),
        eqid("he", GT),
        ("sb0", "subsubg", "he", f"|- ( {TG2} -> ( S e. ( SubGrp ` {GT} ) "
         f"<-> ( {SG} /\\ S C_ T ) ) )"),
        ("sb1", "syl", "t sb0"),
        ("sb", "mpbir2and", "s st sb1"),
        ("pg0", "subgpgp", "", f"|- ( ( P pGrp {GT} /\\ S e. ( SubGrp ` "
         f"{GT} ) ) -> P pGrp ( {GT} |`s S ) )"),
        ("pg", "syl2anc", "pt sb pg0"),
        ("ra0", "ressabs", "", f"|- ( ( {TG2} /\\ S C_ T ) -> "
         f"( {GT} |`s S ) = {GS} )"),
        ("ra", "syl2anc", "t st ra0"),
        ("qed", "breqtrd", "pg ra"),
    ],
)


def insubg(ctx, s, t):
    """Returns steps giving ( S i^i T ) e. ( SubGrp ` G )."""
    return [
        ("g0", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", f"{s} g0"),
        eqid("be", "( Base ` G )"),
        ("ac0", "subgacs", "be", "|- ( G e. Grp -> ( SubGrp ` G ) e. "
         "( ACS ` ( Base ` G ) ) )"),
        ("ac", "syl", "g ac0"),
        ("mr0", "acsmre", "", "|- ( ( SubGrp ` G ) e. ( ACS ` ( Base ` G ) ) "
         "-> ( SubGrp ` G ) e. ( Moore ` ( Base ` G ) ) )"),
        ("mr", "syl", "ac mr0"),
        ("in0", "mreincl", "", "|- ( ( ( SubGrp ` G ) e. ( Moore ` "
         f"( Base ` G ) ) /\\ {SG} /\\ {TG2} ) -> ( S i^i T ) e. "
         "( SubGrp ` G ) )"),
        ("in", "syl3anc", f"mr {s} {t} in0"),
    ]


C12 = f"( P pGrp {GS} /\\ {SG} /\\ {TG2} )"
GI = "( G |`s ( S i^i T ) )"
pgpin1 = dict(
    label="pgpin1", lean="IsPGroup.to__inf__left", module=PG,
    text="The intersection of a ` P ` -subgroup with a subgroup is a "
    "` P ` -subgroup.",
    hyps=[],
    concl=f"|- ( {C12} -> P pGrp {GI} )",
    steps=[
        ("ps", "simp1", "", f"|- ( {C12} -> P pGrp {GS} )"),
        ("s", "simp2", "", f"|- ( {C12} -> {SG} )"),
        ("t", "simp3", "", f"|- ( {C12} -> {TG2} )"),
        *insubg(C12, "s", "t"),
        ("ss0", "inss1", "", "|- ( S i^i T ) C_ S"),
        ("ss", "a1i", "ss0", f"|- ( {C12} -> ( S i^i T ) C_ S )"),
        ("q0", "pgpsubgle", "", f"|- ( ( ( P pGrp {GS} /\\ ( S i^i T ) e. "
         f"( SubGrp ` G ) /\\ {SG} ) /\\ ( S i^i T ) C_ S ) -> "
         f"P pGrp {GI} )"),
        ("qed", "syl31anc", "ps in s ss q0"),
    ],
)

C13 = f"( P pGrp {GT} /\\ {SG} /\\ {TG2} )"
pgpin2 = dict(
    label="pgpin2", lean="IsPGroup.to__inf__right", module=PG,
    text="The intersection of a subgroup with a ` P ` -subgroup is a "
    "` P ` -subgroup.",
    hyps=[],
    concl=f"|- ( {C13} -> P pGrp {GI} )",
    steps=[
        ("pt", "simp1", "", f"|- ( {C13} -> P pGrp {GT} )"),
        ("s", "simp2", "", f"|- ( {C13} -> {SG} )"),
        ("t", "simp3", "", f"|- ( {C13} -> {TG2} )"),
        *insubg(C13, "s", "t"),
        ("ss0", "inss2", "", "|- ( S i^i T ) C_ T"),
        ("ss", "a1i", "ss0", f"|- ( {C13} -> ( S i^i T ) C_ T )"),
        ("q0", "pgpsubgle", "", f"|- ( ( ( P pGrp {GT} /\\ ( S i^i T ) e. "
         f"( SubGrp ` G ) /\\ {TG2} ) /\\ ( S i^i T ) C_ T ) -> "
         f"P pGrp {GI} )"),
        ("qed", "syl31anc", "pt in t ss q0"),
    ],
)

C14 = ("( ( P pGrp G /\\ Q pGrp H /\\ P =/= Q ) /\\ "
       "( X e. Fin /\\ Y e. Fin ) )")
HYY = "( # ` Y )"
KY = f"( Q pCnt {HYY} )"
pgpcoprm = dict(
    label="pgpcoprm", lean="IsPGroup.coprime__card__of__ne", module=PG,
    text="The orders of a finite ` P ` -group and a finite ` Q ` -group "
    "for distinct primes are coprime.  Mathlib states this for subgroups.",
    hyps=[HB, HY],
    concl=f"|- ( {C14} -> ( {HX} gcd {HYY} ) = 1 )",
    steps=[
        ("pg", "simpl1", "", f"|- ( {C14} -> P pGrp G )"),
        ("qh", "simpl2", "", f"|- ( {C14} -> Q pGrp H )"),
        ("ne", "simpl3", "", f"|- ( {C14} -> P =/= Q )"),
        ("xf", "simprl", "", f"|- ( {C14} -> X e. Fin )"),
        ("yf", "simprr", "", f"|- ( {C14} -> Y e. Fin )"),
        ("p0", "pgpprm", "", "|- ( P pGrp G -> P e. Prime )"),
        ("p", "syl", "pg p0"),
        ("q0", "pgpprm", "", "|- ( Q pGrp H -> Q e. Prime )"),
        ("q", "syl", "qh q0"),
        ("r0", "prmrp", "", "|- ( ( P e. Prime /\\ Q e. Prime ) -> "
         "( ( P gcd Q ) = 1 <-> P =/= Q ) )"),
        ("r1", "syl2anc", "p q r0"),
        ("r", "mpbird", "ne r1"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p pz0"),
        ("qz0", "prmz", "", "|- ( Q e. Prime -> Q e. ZZ )"),
        ("qz", "syl", "q qz0"),
        ("g0", "pgpgrp", "", "|- ( P pGrp G -> G e. Grp )"),
        ("g", "syl", "pg g0"),
        *hashnn("hn", "g", "xf"),
        ("h0", "pgpgrp", "", "|- ( Q pGrp H -> H e. Grp )"),
        ("h", "syl", "qh h0"),
        ("hm0", "grpbn0", "y", "|- ( H e. Grp -> Y =/= (/) )"),
        ("hm1", "syl", "h hm0"),
        ("hm2", "hashnncl", "", f"|- ( Y e. Fin -> ( {HYY} e. NN "
         "<-> Y =/= (/) ) )"),
        ("hm3", "syl", "yf hm2"),
        ("hm", "mpbird", "hm1 hm3"),
        ("k0", "pccl", "", f"|- ( ( P e. Prime /\\ {HX} e. NN ) -> "
         f"{KX} e. NN0 )"),
        ("k", "syl2anc", "p hn k0"),
        ("m0", "pccl", "", f"|- ( ( Q e. Prime /\\ {HYY} e. NN ) -> "
         f"{KY} e. NN0 )"),
        ("m", "syl2anc", "q hm m0"),
        ("e0", "rpexp12i", "", "|- ( ( P e. ZZ /\\ Q e. ZZ /\\ "
         f"( {KX} e. NN0 /\\ {KY} e. NN0 ) ) -> ( ( P gcd Q ) = 1 -> "
         f"( ( P ^ {KX} ) gcd ( Q ^ {KY} ) ) = 1 ) )"),
        ("e1", "syl112anc", "pz qz k m e0"),
        ("e", "mpd", "r e1"),
        ("hx0", "pgphash", "b", f"|- ( ( P pGrp G /\\ X e. Fin ) -> "
         f"{HX} = ( P ^ {KX} ) )"),
        ("hx", "syl2anc", "pg xf hx0"),
        ("hy0", "pgphash", "y", f"|- ( ( Q pGrp H /\\ Y e. Fin ) -> "
         f"{HYY} = ( Q ^ {KY} ) )"),
        ("hy", "syl2anc", "qh yf hy0"),
        ("o", "oveq12d", "hx hy", f"|- ( {C14} -> ( {HX} gcd {HYY} ) = "
         f"( ( P ^ {KX} ) gcd ( Q ^ {KY} ) ) )"),
        ("qed", "eqtrd", "o e"),
    ],
)

C15 = "( ( G e. Grp /\\ P e. Prime /\\ N e. NN0 ) /\\ E || ( P ^ N ) )"
C15X = f"( {C15} /\\ x e. ( Base ` G ) )"
OXG = f"( {OG} ` x )"
pgpgexdvds = dict(
    label="pgpgexdvds", lean="IsPGroup.of__exponent__dvd__pow", module=PG,
    text="A group whose exponent divides a power of a prime ` P ` is a "
    "` P ` -group.",
    hyps=[("e", "|- E = ( gEx ` G )")],
    concl="|- ( ( G e. Grp /\\ P e. Prime /\\ N e. NN0 ) -> "
    "( E || ( P ^ N ) -> P pGrp G ) )",
    dvlines=dvs(("n", "x"), ("E", "G", "N", "P")),
    steps=[
        eqid("be", "( Base ` G )"),
        eqid("oe", OG),
        ("i", "pgpoddvdsb", "be oe", "|- ( P pGrp G <-> ( P e. Prime /\\ "
         "G e. Grp /\\ A. x e. ( Base ` G ) E. n e. NN0 "
         f"{OXG} || {PN} ) )"),
        ("g", "simpl1", "", f"|- ( {C15} -> G e. Grp )"),
        ("p", "simpl2", "", f"|- ( {C15} -> P e. Prime )"),
        ("nn", "simpl3", "", f"|- ( {C15} -> N e. NN0 )"),
        ("dv", "simpr", "", f"|- ( {C15} -> E || ( P ^ N ) )"),
        ("g2", "adantr", "g", f"|- ( {C15X} -> G e. Grp )"),
        ("xx", "simpr", "", f"|- ( {C15X} -> x e. ( Base ` G ) )"),
        ("d10", "gexod", "be e oe", "|- ( ( G e. Grp /\\ x e. ( Base ` G ) ) "
         f"-> {OXG} || E )"),
        ("d1", "syl2anc", "g2 xx d10"),
        ("d2", "adantr", "dv", f"|- ( {C15X} -> E || ( P ^ N ) )"),
        ("oc0", "odcl", "be oe", f"|- ( x e. ( Base ` G ) -> {OXG} e. NN0 )"),
        ("oc", "syl", "xx oc0"),
        ("oz", "nn0zd", "oc"),
        ("ec0", "gexcl", "be e", "|- ( G e. Grp -> E e. NN0 )"),
        ("ec", "syl", "g2 ec0"),
        ("ez", "nn0zd", "ec"),
        ("p2", "adantr", "p", f"|- ( {C15X} -> P e. Prime )"),
        ("pn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p2 pn0"),
        ("n2", "adantr", "nn", f"|- ( {C15X} -> N e. NN0 )"),
        ("en", "nnexpcld", "pn n2"),
        ("enz", "nnzd", "en"),
        ("t", "dvdstrd", "oz ez enz d1 d2"),
        ("bq0", "oveq2", "", f"|- ( n = N -> {PN} = ( P ^ N ) )"),
        ("bq", "breq2d", "bq0", f"|- ( n = N -> ( {OXG} || {PN} <-> "
         f"{OXG} || ( P ^ N ) ) )"),
        ("rv0", "rspcev", "bq", f"|- ( ( N e. NN0 /\\ {OXG} || ( P ^ N ) ) "
         f"-> E. n e. NN0 {OXG} || {PN} )"),
        ("rv", "syl2anc", "n2 t rv0"),
        ("ra", "ralrimiva", "rv"),
        ("r", "syl3anbrc", "p g ra i"),
        ("qed", "ex", "r"),
    ],
)

FS = "( F |` S )"
IM = "( F \" S )"
HI = f"( H |`s {IM} )"
C16 = f"( P pGrp {GS} /\\ {SG} /\\ {FH} )"
BS, BI = f"( Base ` {GS} )", f"( Base ` {HI} )"
pgpghmima = dict(
    label="pgpghmima", lean="IsPGroup.map", module=PG,
    text="The image of a ` P ` -subgroup under a group homomorphism is a "
    "` P ` -subgroup.",
    hyps=[],
    concl=f"|- ( {C16} -> P pGrp {HI} )",
    steps=[
        ("pg", "simp1", "", f"|- ( {C16} -> P pGrp {GS} )"),
        ("s", "simp2", "", f"|- ( {C16} -> {SG} )"),
        ("f", "simp3", "", f"|- ( {C16} -> {FH} )"),
        eqid("ue", GS),
        ("rh0", "resghm", "ue", f"|- ( ( {FH} /\\ {SG} ) -> {FS} e. "
         f"( {GS} GrpHom H ) )"),
        ("rh", "syl2anc", "f s rh0"),
        ("im0", "ghmima", "", f"|- ( ( {FH} /\\ {SG} ) -> {IM} e. "
         "( SubGrp ` H ) )"),
        ("im", "syl2anc", "f s im0"),
        ("di", "df-ima", "", f"|- {IM} = ran {FS}"),
        ("rn0", "eqimss2i", "di", f"|- ran {FS} C_ {IM}"),
        ("rn", "a1i", "rn0", f"|- ( {C16} -> ran {FS} C_ {IM} )"),
        eqid("he", HI),
        ("rb0", "resghm2b", "he", f"|- ( ( {IM} e. ( SubGrp ` H ) /\\ "
         f"ran {FS} C_ {IM} ) -> ( {FS} e. ( {GS} GrpHom H ) <-> "
         f"{FS} e. ( {GS} GrpHom {HI} ) ) )"),
        ("rb", "syl2anc", "im rn rb0"),
        ("rh2", "mpbid", "rh rb"),
        eqid("bg", "( Base ` G )"),
        eqid("bh", "( Base ` H )"),
        ("ff0", "ghmf", "bg bh", f"|- ( {FH} -> F : ( Base ` G ) --> "
         "( Base ` H ) )"),
        ("ff", "syl", "f ff0"),
        ("fu0", "ffun", "", "|- ( F : ( Base ` G ) --> ( Base ` H ) -> "
         "Fun F )"),
        ("fu", "syl", "ff fu0"),
        ("fd0", "fdm", "", "|- ( F : ( Base ` G ) --> ( Base ` H ) -> "
         "dom F = ( Base ` G ) )"),
        ("fd", "syl", "ff fd0"),
        ("sg0", "subgss", "bg", f"|- ( {SG} -> S C_ ( Base ` G ) )"),
        ("sg", "syl", "s sg0"),
        ("sd", "sseqtrrd", "sg fd"),
        ("fo0", "fores", "", f"|- ( ( Fun F /\\ S C_ dom F ) -> "
         f"{FS} : S -onto-> {IM} )"),
        ("fo", "syl2anc", "fu sd fo0"),
        ("sb0", "subgbas", "ue", f"|- ( {SG} -> S = {BS} )"),
        ("sb", "syl", "s sb0"),
        ("ib0", "subgbas", "he", f"|- ( {IM} e. ( SubGrp ` H ) -> "
         f"{IM} = {BI} )"),
        ("ib", "syl", "im ib0"),
        ("fq0", "foeq2", "", f"|- ( S = {BS} -> ( {FS} : S -onto-> {IM} "
         f"<-> {FS} : {BS} -onto-> {IM} ) )"),
        ("fq1", "syl", "sb fq0"),
        ("fo2", "mpbid", "fo fq1"),
        ("fq2", "foeq3", "", f"|- ( {IM} = {BI} -> ( {FS} : {BS} -onto-> "
         f"{IM} <-> {FS} : {BS} -onto-> {BI} ) )"),
        ("fq3", "syl", "ib fq2"),
        ("fo3", "mpbid", "fo2 fq3"),
        eqid("bse", BS),
        eqid("bie", BI),
        ("q0", "pgpghmfo", "bse bie", f"|- ( ( P pGrp {GS} /\\ {FS} e. "
         f"( {GS} GrpHom {HI} ) /\\ {FS} : {BS} -onto-> {BI} ) -> "
         f"P pGrp {HI} )"),
        ("qed", "syl3anc", "pg rh2 fo3 q0"),
    ],
)

ALL = [pgpmulgb, pgpoddvdsb, pgpghmfo, pgpghmf1, pgpgim, pgpqus, pgpodcoprm,
       pgpdvdsod, pgphash1, pgpidx, pgpsubgle, pgpin1, pgpin2, pgpcoprm,
       pgpgexdvds, pgpghmima]
