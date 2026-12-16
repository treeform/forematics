"""Preimages of images under group homomorphisms and normal subgroup sums."""
AUTHOR = "opus"
SLAT = "Mathlib.Algebra.Group.Subgroup.Lattice"
SPW = "Mathlib.Algebra.Group.Subgroup.Pointwise"
KER = "Mathlib.Algebra.Group.Subgroup.Ker"
QDEFS = "Mathlib.GroupTheory.QuotientGroup.Defs"
QBASIC = "Mathlib.GroupTheory.QuotientGroup.Basic"
FH = "F e. ( S GrpHom T )"
BT = "( Base ` T )"
PS = "( +g ` S )"
PT = "( +g ` T )"
IV = "( invg ` S )"
MS = "( -g ` S )"
HB = ("b", "|- B = ( Base ` S )")
HY = ("y", "|- Z = ( 0g ` T )")
HK = ("k", "|- K = ( `' F \" { Z } )")
HS = ("s", "|- .(+) = ( LSSum ` S )")
GDV = ["B", "F", "K", "S", "T", "U", "Z", ".(+)"]


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def dvs(bound, others):
    """Returns ` $d ` lines keeping the bound variables apart."""
    out = [f"$d {' '.join(bound)} $."] if len(bound) > 1 else []
    for v in others:
        out.append(f"$d {' '.join(bound)} {v} $.")
    return out


def pre(a):
    """Returns the preimage under F of the image of a set."""
    return f"( `' F \" ( F \" {a} ) )"


def fx(a):
    """Returns the image of an expression under F."""
    return f"( F ` {a} )"


def kersteps(ctx):
    """Returns steps proving facts about the kernel ` K ` of F."""
    return [
        ("kn0", "ghmker", "y",
         f"|- ( {FH} -> ( `' F \" {{ Z }} ) e. ( NrmSGrp ` S ) )"),
        ("kn1", "syl", "f kn0"),
        ("kn", "eqeltrid", "k kn1", f"|- ( {ctx} -> K e. ( NrmSGrp ` S ) )"),
        ("ks0", "nsgsubg", "",
         "|- ( K e. ( NrmSGrp ` S ) -> K e. ( SubGrp ` S ) )"),
        ("ks", "syl", "kn ks0"),
        ("kb0", "subgss", "b", "|- ( K e. ( SubGrp ` S ) -> K C_ B )"),
        ("kb", "syl", "ks kb0"),
    ]


def preima(left):
    """Returns the steps of ` ghmpreimaima ` , or of its mirror image."""
    ctx = f"( {FH} /\\ U C_ B )"
    p = pre("U")
    q = "( U .(+) K )" if left else "( K .(+) U )"
    cx = f"( {ctx} /\\ x e. {p} )"
    cy = f"( {cx} /\\ ( y e. U /\\ {fx('y')} = {fx('x')} ) )"
    dx = f"( {ctx} /\\ x e. {q} )"
    if left:
        yz, mem = "( y e. U /\\ z e. K )", "( y PS z )"
        ex = f"E. y e. U E. z e. K x = {mem}"
    else:
        yz, mem = "( z e. K /\\ y e. U )", "( z PS y )"
        ex = f"E. z e. K E. y e. U x = {mem}"
    mem = mem.replace("PS", PS)
    ex = ex.replace("PS", PS)
    dy = f"( {dx} /\\ {yz} )"
    dz = f"( {dy} /\\ x = {mem} )"
    st = [
        eqid("c", BT), eqid("p", PS), eqid("q", PT), eqid("iv", IV),
        eqid("ms", MS),
        ("f", "simpl", "", f"|- ( {ctx} -> {FH} )"),
        ("u", "simpr", "", f"|- ( {ctx} -> U C_ B )"),
        ("g10", "ghmgrp1", "", f"|- ( {FH} -> S e. Grp )"),
        ("g1", "syl", "f g10"),
        ("g20", "ghmgrp2", "", f"|- ( {FH} -> T e. Grp )"),
        ("g2", "syl", "f g20"),
        ("ff0", "ghmf", "b c", f"|- ( {FH} -> F : B --> {BT} )"),
        ("ff", "syl", "f ff0"),
        ("fn", "ffnd", "ff"),
        *kersteps(ctx),
        ("fnx", "adantr", "fn", f"|- ( {cx} -> F Fn B )"),
        ("ux", "adantr", "u", f"|- ( {cx} -> U C_ B )"),
        ("x1", "simpr", "", f"|- ( {cx} -> x e. {p} )"),
        ("ep0", "elpreima", "",
         f"|- ( F Fn B -> ( x e. {p} <-> ( x e. B /\\ "
         f"{fx('x')} e. ( F \" U ) ) ) )"),
        ("ep", "syl", "fnx ep0"),
        ("xp", "mpbid", "x1 ep"),
        ("xb", "simpld", "xp"),
        ("xu", "simprd", "xp"),
        ("fv0", "fvelimab", "",
         f"|- ( ( F Fn B /\\ U C_ B ) -> ( {fx('x')} e. ( F \" U ) <-> "
         f"E. y e. U {fx('y')} = {fx('x')} ) )"),
        ("fv", "syl2anc", "fnx ux fv0"),
        ("ex1", "mpbid", "xu fv"),
        ("cf", "ad2antrr", "f", f"|- ( {cy} -> {FH} )"),
        ("cg", "ad2antrr", "g1", f"|- ( {cy} -> S e. Grp )"),
        ("cu", "ad2antrr", "u", f"|- ( {cy} -> U C_ B )"),
        ("ckb", "ad2antrr", "kb", f"|- ( {cy} -> K C_ B )"),
        ("cxb", "adantr", "xb", f"|- ( {cy} -> x e. B )"),
        ("cy", "simprl", "", f"|- ( {cy} -> y e. U )"),
        ("ce", "simprr", "", f"|- ( {cy} -> {fx('y')} = {fx('x')} )"),
        ("cyb", "sseldd", "cu cy"),
        ("cec", "eqcomd", "ce"),
    ]
    if left:
        w = f"( ( {IV} ` y ) {PS} x )"
        st += [
            ("ke0", "ghmeqker2", "b y k p iv",
             f"|- ( ( {FH} /\\ x e. B /\\ y e. B ) -> ( {fx('x')} = "
             f"{fx('y')} <-> {w} e. K ) )"),
            ("ke", "syl3anc", "cf cxb cyb ke0"),
            ("kk", "mpbid", "cec ke"),
            ("ls0", "lsmelvalix", "b p s",
             f"|- ( ( ( S e. Grp /\\ U C_ B /\\ K C_ B ) /\\ ( y e. U /\\ "
             f"{w} e. K ) ) -> ( y {PS} {w} ) e. {q} )"),
            ("ls", "syl32anc", "cg cu ckb cy kk ls0"),
            ("ca0", "grpasscan1", "b p iv",
             f"|- ( ( S e. Grp /\\ y e. B /\\ x e. B ) -> "
             f"( y {PS} {w} ) = x )"),
            ("ca", "syl3anc", "cg cyb cxb ca0"),
        ]
    else:
        w = f"( x {MS} y )"
        st += [
            ("ke0", "ghmeqker", "b y k ms",
             f"|- ( ( {FH} /\\ x e. B /\\ y e. B ) -> ( {fx('x')} = "
             f"{fx('y')} <-> {w} e. K ) )"),
            ("ke", "syl3anc", "cf cxb cyb ke0"),
            ("kk", "mpbid", "cec ke"),
            ("ls0", "lsmelvalix", "b p s",
             f"|- ( ( ( S e. Grp /\\ K C_ B /\\ U C_ B ) /\\ ( {w} e. K /\\ "
             f"y e. U ) ) -> ( {w} {PS} y ) e. {q} )"),
            ("ls", "syl32anc", "cg ckb cu kk cy ls0"),
            ("ca0", "grpnpcan", "b p ms",
             f"|- ( ( S e. Grp /\\ x e. B /\\ y e. B ) -> "
             f"( {w} {PS} y ) = x )"),
            ("ca", "syl3anc", "cg cxb cyb ca0"),
        ]
    st += [
        ("xq", "eqeltrrd", "ca ls"),
        ("r1", "rexlimdvaa", "xq",
         f"|- ( {cx} -> ( E. y e. U {fx('y')} = {fx('x')} -> x e. {q} ) )"),
        ("r2", "mpd", "ex1 r1"),
        ("r3", "ex", "r2"),
        ("le", "ssrdv", "r3"),
        ("dx1", "simpr", "", f"|- ( {dx} -> x e. {q} )"),
        ("dg", "adantr", "g1", f"|- ( {dx} -> S e. Grp )"),
        ("du", "adantr", "u", f"|- ( {dx} -> U C_ B )"),
        ("dkb", "adantr", "kb", f"|- ( {dx} -> K C_ B )"),
    ]
    if left:
        st += [
            ("lv0", "lsmelvalx", "b p s",
             f"|- ( ( S e. Grp /\\ U C_ B /\\ K C_ B ) -> ( x e. {q} <-> "
             f"{ex} ) )"),
            ("lv", "syl3anc", "dg du dkb lv0"),
        ]
    else:
        st += [
            ("lv0", "lsmelvalx", "b p s",
             f"|- ( ( S e. Grp /\\ K C_ B /\\ U C_ B ) -> ( x e. {q} <-> "
             f"{ex} ) )"),
            ("lv", "syl3anc", "dg dkb du lv0"),
        ]
    st += [
        ("ex2", "mpbid", "dx1 lv"),
        ("zf", "ad3antrrr", "f", f"|- ( {dz} -> {FH} )"),
        ("zg", "ad3antrrr", "g1", f"|- ( {dz} -> S e. Grp )"),
        ("zg2", "ad3antrrr", "g2", f"|- ( {dz} -> T e. Grp )"),
        ("zff", "ad3antrrr", "ff", f"|- ( {dz} -> F : B --> {BT} )"),
        ("zfn", "ad3antrrr", "fn", f"|- ( {dz} -> F Fn B )"),
        ("zu", "ad3antrrr", "u", f"|- ( {dz} -> U C_ B )"),
        ("zkb", "ad3antrrr", "kb", f"|- ( {dz} -> K C_ B )"),
    ]
    if left:
        st += [
            ("zy", "simplrl", "", f"|- ( {dz} -> y e. U )"),
            ("zz", "simplrr", "", f"|- ( {dz} -> z e. K )"),
        ]
    else:
        st += [
            ("zz", "simplrl", "", f"|- ( {dz} -> z e. K )"),
            ("zy", "simplrr", "", f"|- ( {dz} -> y e. U )"),
        ]
    st += [
        ("zeq", "simpr", "", f"|- ( {dz} -> x = {mem} )"),
        ("yb", "sseldd", "zu zy"),
        ("zb", "sseldd", "zkb zz"),
        ("zk", "eleqtrdi", "zz k",
         f"|- ( {dz} -> z e. ( `' F \" {{ Z }} ) )"),
        ("epz0", "elpreima", "",
         f"|- ( F Fn B -> ( z e. ( `' F \" {{ Z }} ) <-> ( z e. B /\\ "
         f"{fx('z')} e. {{ Z }} ) ) )"),
        ("epz", "syl", "zfn epz0"),
        ("zp", "mpbid", "zk epz"),
        ("zsn", "simprd", "zp"),
        ("fz0", "elsni", "", f"|- ( {fx('z')} e. {{ Z }} -> {fx('z')} = Z )"),
        ("fz", "syl", "zsn fz0"),
        ("fyc", "ffvelcdmd", "zff yb"),
        ("fxy", "fveq2d", "zeq", f"|- ( {dz} -> {fx('x')} = {fx(mem)} )"),
    ]
    if left:
        st += [
            ("lin0", "ghmlin", "b p q",
             f"|- ( ( {FH} /\\ y e. B /\\ z e. B ) -> {fx(mem)} = "
             f"( {fx('y')} {PT} {fx('z')} ) )"),
            ("lin", "syl3anc", "zf yb zb lin0"),
            ("rw", "oveq2d", "fz",
             f"|- ( {dz} -> ( {fx('y')} {PT} {fx('z')} ) = "
             f"( {fx('y')} {PT} Z ) )"),
            ("rid0", "grprid", "c q y",
             f"|- ( ( T e. Grp /\\ {fx('y')} e. {BT} ) -> "
             f"( {fx('y')} {PT} Z ) = {fx('y')} )"),
            ("rid", "syl2anc", "zg2 fyc rid0"),
            ("xb1", "grpcl", "b p",
             f"|- ( ( S e. Grp /\\ y e. B /\\ z e. B ) -> {mem} e. B )"),
            ("xb2", "syl3anc", "zg yb zb xb1"),
        ]
    else:
        st += [
            ("lin0", "ghmlin", "b p q",
             f"|- ( ( {FH} /\\ z e. B /\\ y e. B ) -> {fx(mem)} = "
             f"( {fx('z')} {PT} {fx('y')} ) )"),
            ("lin", "syl3anc", "zf zb yb lin0"),
            ("rw", "oveq1d", "fz",
             f"|- ( {dz} -> ( {fx('z')} {PT} {fx('y')} ) = "
             f"( Z {PT} {fx('y')} ) )"),
            ("rid0", "grplid", "c q y",
             f"|- ( ( T e. Grp /\\ {fx('y')} e. {BT} ) -> "
             f"( Z {PT} {fx('y')} ) = {fx('y')} )"),
            ("rid", "syl2anc", "zg2 fyc rid0"),
            ("xb1", "grpcl", "b p",
             f"|- ( ( S e. Grp /\\ z e. B /\\ y e. B ) -> {mem} e. B )"),
            ("xb2", "syl3anc", "zg zb yb xb1"),
        ]
    st += [
        ("e1", "eqtrd", "fxy lin"),
        ("e2", "eqtrd", "e1 rw"),
        ("e3", "eqtrd", "e2 rid"),
        ("fyu0", "fnfvima", "",
         f"|- ( ( F Fn B /\\ U C_ B /\\ y e. U ) -> "
         f"{fx('y')} e. ( F \" U ) )"),
        ("fyu", "syl3anc", "zfn zu zy fyu0"),
        ("fxu", "eqeltrd", "e3 fyu"),
        ("xb3", "eqeltrd", "zeq xb2"),
        ("epx0", "elpreima", "",
         f"|- ( F Fn B -> ( x e. {p} <-> ( x e. B /\\ "
         f"{fx('x')} e. ( F \" U ) ) ) )"),
        ("epx", "syl", "zfn epx0"),
        ("xpp", "mpbir2and", "xb3 fxu epx"),
        ("i", "ex", "xpp"),
        ("r", "rexlimdvva", "i", f"|- ( {dx} -> ( {ex} -> x e. {p} ) )"),
        ("rr2", "mpd", "ex2 r"),
        ("rr3", "ex", "rr2"),
        ("ge", "ssrdv", "rr3"),
        ("qed", "eqssd", "le ge"),
    ]
    return st


PU = f"( {FH} /\\ U C_ B )"
ghmpreimaima = dict(
    label="ghmpreimaima", lean="Subgroup.comap__map__eq", module=KER,
    text="The preimage of the image of a set under a group homomorphism is "
    "the subgroup sum of the set with the kernel.  Mathlib states this for "
    "a subgroup and its join with the kernel.",
    hyps=[HB, HY, HK, HS],
    concl=f"|- ( {PU} -> {pre('U')} = ( U .(+) K ) )",
    steps=preima(True),
    dvlines=dvs(["x", "y", "z"], GDV),
)

ghmpreimaima2 = dict(
    label="ghmpreimaima2", lean=None, module=KER,
    text="The preimage of the image of a set under a group homomorphism is "
    "the subgroup sum of the kernel with the set.  This is ~ ghmpreimaima "
    "with the kernel on the left, a form of Subgroup.comap_map_eq in "
    "Lean's Mathlib.",
    hyps=[HB, HY, HK, HS],
    concl=f"|- ( {PU} -> {pre('U')} = ( K .(+) U ) )",
    steps=preima(False),
    dvlines=dvs(["x", "y", "z"], GDV),
)

SU = "U e. ( SubGrp ` S )"
P3 = f"( {FH} /\\ {SU} /\\ K C_ U )"
ghmpreimaimaid = dict(
    label="ghmpreimaimaid", lean="Subgroup.comap__map__eq__self", module=KER,
    text="The preimage of the image of a subgroup containing the kernel of "
    "a group homomorphism is the subgroup.",
    hyps=[HB, HY, HK, HS],
    concl=f"|- ( {P3} -> {pre('U')} = U )",
    steps=[
        ("f", "simp1", "", f"|- ( {P3} -> {FH} )"),
        ("us", "simp2", "", f"|- ( {P3} -> {SU} )"),
        ("ku", "simp3", "", f"|- ( {P3} -> K C_ U )"),
        ("ub0", "subgss", "b", f"|- ( {SU} -> U C_ B )"),
        ("ub", "syl", "us ub0"),
        ("t0", "ghmpreimaima", "b y k s",
         f"|- ( {PU} -> {pre('U')} = ( U .(+) K ) )"),
        ("t", "syl2anc", "f ub t0"),
        *kersteps(P3)[:5],
        ("l0", "lsmss2", "s",
         f"|- ( ( {SU} /\\ K e. ( SubGrp ` S ) /\\ K C_ U ) -> "
         "( U .(+) K ) = U )"),
        ("l", "syl3anc", "us ks ku l0"),
        ("qed", "eqtrd", "t l"),
    ],
)

P3V = f"( {FH} /\\ U C_ B /\\ V C_ B )"


def fsteps(ctx):
    """Returns steps giving F as a function on B with its domain."""
    return [
        eqid("c", BT),
        ("f", "simp1", "", f"|- ( {ctx} -> {FH} )"),
        ("u", "simp2", "", f"|- ( {ctx} -> U C_ B )"),
        ("v", "simp3", "", f"|- ( {ctx} -> V C_ B )"),
        ("ff0", "ghmf", "b c", f"|- ( {FH} -> F : B --> {BT} )"),
        ("ff", "syl", "f ff0"),
        ("fun", "ffund", "ff"),
        ("dm", "fdmd", "ff"),
    ]


ghmimass = dict(
    label="ghmimass", lean="Subgroup.map__le__map__iff", module=KER,
    text="The image of a set under a group homomorphism is contained in the "
    "image of another set iff the first set is contained in the subgroup "
    "sum of the second set with the kernel.",
    hyps=[HB, HY, HK, HS],
    concl=f"|- ( {P3V} -> ( ( F \" U ) C_ ( F \" V ) <-> "
    "U C_ ( V .(+) K ) ) )",
    steps=fsteps(P3V) + [
        ("ud", "sseqtrrd", "u dm"),
        ("e0", "funimass3", "",
         f"|- ( ( Fun F /\\ U C_ dom F ) -> ( ( F \" U ) C_ ( F \" V ) "
         f"<-> U C_ {pre('V')} ) )"),
        ("e", "syl2anc", "fun ud e0"),
        ("t0", "ghmpreimaima", "b y k s",
         f"|- ( ( {FH} /\\ V C_ B ) -> {pre('V')} = ( V .(+) K ) )"),
        ("t", "syl2anc", "f v t0"),
        ("t2", "sseq2d", "t",
         f"|- ( {P3V} -> ( U C_ {pre('V')} <-> U C_ ( V .(+) K ) ) )"),
        ("qed", "bitrd", "e t2"),
    ],
)

FUV = "( F \" U ) = ( F \" V )"
CE = f"( {P3V} /\\ {pre('U')} = {pre('V')} )"


def back(a, n):
    """Returns steps proving that F maps the preimage of an image back."""
    return [
        (f"r{n}0", "funimacnv", "",
         f"|- ( Fun F -> ( F \" {pre(a)} ) = ( ( F \" {a} ) i^i ran F ) )"),
        (f"r{n}1", "syl", f"fun r{n}0"),
        (f"i{n}0", "imassrn", "", f"|- ( F \" {a} ) C_ ran F"),
        (f"d{n}0", "dfss2", "",
         f"|- ( ( F \" {a} ) C_ ran F <-> ( ( F \" {a} ) i^i ran F ) = "
         f"( F \" {a} ) )"),
        (f"d{n}", "mpbi", f"i{n}0 d{n}0"),
        (f"r{n}", "eqtrdi", f"r{n}1 d{n}"),
    ]


ghmimaeq = dict(
    label="ghmimaeq", lean="Subgroup.map__eq__map__iff", module=KER,
    text="Two sets have the same image under a group homomorphism iff their "
    "subgroup sums with the kernel are equal.",
    hyps=[HB, HY, HK, HS],
    concl=f"|- ( {P3V} -> ( {FUV} <-> ( U .(+) K ) = ( V .(+) K ) ) )",
    steps=fsteps(P3V) + back("U", 1) + back("V", 2) + [
        ("i10", "imaeq2", "",
         f"|- ( {FUV} -> {pre('U')} = {pre('V')} )"),
        ("i1", "a1i", "i10",
         f"|- ( {P3V} -> ( {FUV} -> {pre('U')} = {pre('V')} ) )"),
        ("a", "simpr", "", f"|- ( {CE} -> {pre('U')} = {pre('V')} )"),
        ("a2", "imaeq2d", "a",
         f"|- ( {CE} -> ( F \" {pre('U')} ) = ( F \" {pre('V')} ) )"),
        ("a3", "adantr", "r1",
         f"|- ( {CE} -> ( F \" {pre('U')} ) = ( F \" U ) )"),
        ("a4", "adantr", "r2",
         f"|- ( {CE} -> ( F \" {pre('V')} ) = ( F \" V ) )"),
        ("a5", "3eqtr3d", "a2 a3 a4"),
        ("i2", "ex", "a5"),
        ("bi", "impbid", "i1 i2"),
        ("tu0", "ghmpreimaima", "b y k s",
         f"|- ( ( {FH} /\\ U C_ B ) -> {pre('U')} = ( U .(+) K ) )"),
        ("tu", "syl2anc", "f u tu0"),
        ("tv0", "ghmpreimaima", "b y k s",
         f"|- ( ( {FH} /\\ V C_ B ) -> {pre('V')} = ( V .(+) K ) )"),
        ("tv", "syl2anc", "f v tv0"),
        ("e", "eqeq12d", "tu tv"),
        ("qed", "bitrd", "bi e"),
    ],
)

SV = "V e. ( SubGrp ` S )"
CI = f"( ( {FH} /\\ {SU} /\\ {SV} ) /\\ ( K C_ U /\\ K C_ V /\\ {FUV} ) )"
ghmimainj = dict(
    label="ghmimainj", lean="Subgroup.map__injective__of__ker__le",
    module=KER,
    text="Two subgroups containing the kernel of a group homomorphism and "
    "having the same image are equal.",
    hyps=[HB, HY, HK, HS],
    concl=f"|- ( {CI} -> U = V )",
    steps=[
        ("f", "simpl1", "", f"|- ( {CI} -> {FH} )"),
        ("us", "simpl2", "", f"|- ( {CI} -> {SU} )"),
        ("vs", "simpl3", "", f"|- ( {CI} -> {SV} )"),
        ("ku", "simpr1", "", f"|- ( {CI} -> K C_ U )"),
        ("kv", "simpr2", "", f"|- ( {CI} -> K C_ V )"),
        ("e0", "simpr3", "", f"|- ( {CI} -> {FUV} )"),
        ("e", "imaeq2d", "e0", f"|- ( {CI} -> {pre('U')} = {pre('V')} )"),
        ("eu0", "ghmpreimaimaid", "b y k s",
         f"|- ( ( {FH} /\\ {SU} /\\ K C_ U ) -> {pre('U')} = U )"),
        ("eu", "syl3anc", "f us ku eu0"),
        ("ev0", "ghmpreimaimaid", "b y k s",
         f"|- ( ( {FH} /\\ {SV} /\\ K C_ V ) -> {pre('V')} = V )"),
        ("ev", "syl3anc", "f vs kv ev0"),
        ("qed", "3eqtr3d", "e eu ev"),
    ],
)

PVT = "( `' F \" V )"
VT = "V e. ( SubGrp ` T )"
CK = f"( {FH} /\\ {VT} )"
VR = "( V i^i ran F )"
ghmpreimaeqker = dict(
    label="ghmpreimaeqker", lean="Subgroup.comap__eq__ker", module=KER,
    text="The preimage of a subgroup under a group homomorphism is the "
    "kernel iff the subgroup meets the range only in the identity.",
    hyps=[HY, HK],
    concl=f"|- ( {CK} -> ( {PVT} = K <-> {VR} = {{ Z }} ) )",
    steps=[
        eqid("b", "( Base ` S )"), eqid("c", BT),
        ("f", "simpl", "", f"|- ( {CK} -> {FH} )"),
        ("v", "simpr", "", f"|- ( {CK} -> {VT} )"),
        ("ff0", "ghmf", "b c", f"|- ( {FH} -> F : ( Base ` S ) --> {BT} )"),
        ("ff", "syl", "f ff0"),
        ("fun", "ffund", "ff"),
        ("a1", "ghmkerss", "y",
         f"|- ( {CK} -> ( `' F \" {{ Z }} ) C_ {PVT} )"),
        ("a", "eqsstrid", "k a1"),
        ("e1", "eqss", "",
         f"|- ( {PVT} = K <-> ( {PVT} C_ K /\\ K C_ {PVT} ) )"),
        ("e2", "biantrud", "a",
         f"|- ( {CK} -> ( {PVT} C_ K <-> ( {PVT} C_ K /\\ K C_ {PVT} ) ) )"),
        ("e3", "bitr4id", "e1 e2"),
        ("s1", "sseq2i", "k",
         f"|- ( {PVT} C_ K <-> {PVT} C_ ( `' F \" {{ Z }} ) )"),
        ("b2", "bitrdi", "e3 s1"),
        ("cd", "cnvimass", "", f"|- {PVT} C_ dom F"),
        ("cdd", "a1i", "cd", f"|- ( {CK} -> {PVT} C_ dom F )"),
        ("fi0", "funimass3", "",
         f"|- ( ( Fun F /\\ {PVT} C_ dom F ) -> ( ( F \" {PVT} ) C_ "
         f"{{ Z }} <-> {PVT} C_ ( `' F \" {{ Z }} ) ) )"),
        ("fi", "syl2anc", "fun cdd fi0"),
        ("b3", "bitr4d", "b2 fi"),
        ("m0", "funimacnv", "",
         f"|- ( Fun F -> ( F \" {PVT} ) = {VR} )"),
        ("m1", "syl", "fun m0"),
        ("m", "sseq1d", "m1",
         f"|- ( {CK} -> ( ( F \" {PVT} ) C_ {{ Z }} <-> {VR} C_ {{ Z }} ) )"),
        ("b4", "bitrd", "b3 m"),
        ("zv0", "subg0cl", "y", f"|- ( {VT} -> Z e. V )"),
        ("zv", "syl", "v zv0"),
        ("rn0", "ghmrn", "", f"|- ( {FH} -> ran F e. ( SubGrp ` T ) )"),
        ("rn", "syl", "f rn0"),
        ("zr0", "subg0cl", "y", "|- ( ran F e. ( SubGrp ` T ) -> Z e. ran F )"),
        ("zr", "syl", "rn zr0"),
        ("zi", "elind", "zv zr"),
        ("zs", "snssd", "zi"),
        ("z1", "eqss", "",
         f"|- ( {VR} = {{ Z }} <-> ( {VR} C_ {{ Z }} /\\ {{ Z }} C_ {VR} ) )"),
        ("z2", "biantrud", "zs",
         f"|- ( {CK} -> ( {VR} C_ {{ Z }} <-> ( {VR} C_ {{ Z }} /\\ "
         f"{{ Z }} C_ {VR} ) ) )"),
        ("z3", "bitr4id", "z1 z2"),
        ("qed", "bitr4d", "b4 z3"),
    ],
)

ghmimaeqrn = dict(
    label="ghmimaeqrn", lean="Subgroup.map__eq__range__iff", module=KER,
    text="The image of a set under a group homomorphism is the range iff "
    "the subgroup sum of the set with the kernel is the whole group.  "
    "Mathlib states the latter for a subgroup as codisjointness from the "
    "kernel.",
    hyps=[HB, HY, HK, HS],
    concl=f"|- ( {PU} -> ( ( F \" U ) = ran F <-> ( U .(+) K ) = B ) )",
    steps=[
        eqid("c", BT),
        ("f", "simpl", "", f"|- ( {PU} -> {FH} )"),
        ("u", "simpr", "", f"|- ( {PU} -> U C_ B )"),
        ("ff0", "ghmf", "b c", f"|- ( {FH} -> F : B --> {BT} )"),
        ("ff", "syl", "f ff0"),
        ("dm", "fdmd", "ff"),
        ("r0", "imaeq2d", "dm",
         f"|- ( {PU} -> ( F \" dom F ) = ( F \" B ) )"),
        ("r1", "imadmrn", "", "|- ( F \" dom F ) = ran F"),
        ("r", "eqtr3id", "r1 r0"),
        ("e1", "eqeq2d", "r",
         f"|- ( {PU} -> ( ( F \" U ) = ran F <-> "
         "( F \" U ) = ( F \" B ) ) )"),
        ("bs", "ssidd", "", f"|- ( {PU} -> B C_ B )"),
        ("e20", "ghmimaeq", "b y k s",
         f"|- ( ( {FH} /\\ U C_ B /\\ B C_ B ) -> ( ( F \" U ) = "
         "( F \" B ) <-> ( U .(+) K ) = ( B .(+) K ) ) )"),
        ("e2", "syl3anc", "f u bs e20"),
        *kersteps(PU),
        ("g10", "ghmgrp1", "", f"|- ( {FH} -> S e. Grp )"),
        ("g1", "syl", "f g10"),
        ("bg0", "subgid", "b", "|- ( S e. Grp -> B e. ( SubGrp ` S ) )"),
        ("bg", "syl", "g1 bg0"),
        ("l0", "lsmss2", "s",
         "|- ( ( B e. ( SubGrp ` S ) /\\ K e. ( SubGrp ` S ) /\\ K C_ B ) "
         "-> ( B .(+) K ) = B )"),
        ("l", "syl3anc", "bg ks kb l0"),
        ("e3", "eqeq2d", "l",
         f"|- ( {PU} -> ( ( U .(+) K ) = ( B .(+) K ) <-> "
         "( U .(+) K ) = B ) )"),
        ("qed", "3bitrd", "e1 e2 e3"),
    ],
)

NS = "N e. ( NrmSGrp ` G )"
SGN = "( SubGrp ` G )"
R = "( G ~QG N )"
HQ = "( G /s ( G ~QG N ) )"
ZH = "( 0g ` H )"
KQ = f"( `' F \" {{ {ZH} }} )"
QB = ("b", "|- B = ( Base ` G )")
QH = ("h", f"|- H = {HQ}")
QF = ("f", f"|- F = ( x e. B |-> [ x ] {R} )")
QS = ("s", "|- .(+) = ( LSSum ` G )")
QDV = dvs(["x", "y"], ["B", "G", "H", "N", "S", ".(+)"]) + ["$d y F $."]


def qker(ctx):
    """Returns steps proving that the kernel of F is ` N ` ."""
    cy = f"( {ctx} /\\ y e. B )"
    return [
        ("fh0", "qusghm", "b h f", f"|- ( {NS} -> F e. ( G GrpHom H ) )"),
        ("fh", "syl", "ns fh0"),
        eqid("bh", "( Base ` H )"),
        ("ff0", "ghmf", "b bh",
         "|- ( F e. ( G GrpHom H ) -> F : B --> ( Base ` H ) )"),
        ("ff", "syl", "fh ff0"),
        ("fn", "ffnd", "ff"),
        ("ng0", "nsgsubg", "", f"|- ( {NS} -> N e. {SGN} )"),
        ("ng", "syl", "ns ng0"),
        ("nb0", "subgss", "b", f"|- ( N e. {SGN} -> N C_ B )"),
        ("nb", "syl", "ng nb0"),
        ("y1", "simpr", "", f"|- ( {cy} -> y e. B )"),
        ("ve1", "ovex", "", f"|- {R} e. _V"),
        ("ve2", "ecexg", "", f"|- ( {R} e. _V -> [ y ] {R} e. _V )"),
        ("ve", "ax-mp", "ve1 ve2"),
        ("sb", "eceq1", "", f"|- ( x = y -> [ x ] {R} = [ y ] {R} )"),
        ("fv0", "fvmpt", "sb f ve",
         f"|- ( y e. B -> ( F ` y ) = [ y ] {R} )"),
        ("fv", "syl", "y1 fv0"),
        ("fe", "eqeq1d", "fv",
         f"|- ( {cy} -> ( ( F ` y ) = {ZH} <-> [ y ] {R} = {ZH} ) )"),
        ("q0", "quseq0", "h",
         f"|- ( {NS} -> ( [ y ] {R} = {ZH} <-> y e. N ) )"),
        ("cns", "adantr", "ns", f"|- ( {cy} -> {NS} )"),
        ("q", "syl", "cns q0"),
        ("fq", "bitrd", "fe q"),
        ("sn0", "fvex", "", "|- ( F ` y ) e. _V"),
        ("sn1", "elsng", "",
         f"|- ( ( F ` y ) e. _V -> ( ( F ` y ) e. {{ {ZH} }} <-> "
         f"( F ` y ) = {ZH} ) )"),
        ("sn", "ax-mp", "sn0 sn1"),
        ("fq2", "bitrid", "sn fq"),
        ("pm", "pm5.32da", "fq2",
         f"|- ( {ctx} -> ( ( y e. B /\\ ( F ` y ) e. {{ {ZH} }} ) <-> "
         "( y e. B /\\ y e. N ) ) )"),
        ("ep0", "elpreima", "",
         f"|- ( F Fn B -> ( y e. {KQ} <-> ( y e. B /\\ "
         f"( F ` y ) e. {{ {ZH} }} ) ) )"),
        ("ep", "syl", "fn ep0"),
        ("ke2", "bitrd", "ep pm"),
        ("sl", "sseld", "nb", f"|- ( {ctx} -> ( y e. N -> y e. B ) )"),
        ("p71", "pm4.71rd", "sl"),
        ("ke3", "bitr4d", "ke2 p71"),
        ("kq", "eqrdv", "ke3", f"|- ( {ctx} -> {KQ} = N )"),
    ]


PQ = f"( {NS} /\\ S C_ B )"
PREQ = "( `' F \" ( F \" S ) )"


def qpre(left):
    """Returns the steps of the two quotient preimage theorems."""
    t = "ghmpreimaima" if left else "ghmpreimaima2"
    a = f"( S .(+) {KQ} )" if left else f"( {KQ} .(+) S )"
    return [
        ("ns", "simpl", "", f"|- ( {PQ} -> {NS} )"),
        ("ss", "simpr", "", f"|- ( {PQ} -> S C_ B )"),
        *qker(PQ),
        eqid("zh", ZH), eqid("kk", KQ),
        ("t0", t, "b zh kk s",
         f"|- ( ( F e. ( G GrpHom H ) /\\ S C_ B ) -> {PREQ} = {a} )"),
        ("t", "syl2anc", "fh ss t0"),
        ("t2", "oveq2d" if left else "oveq1d", "kq",
         f"|- ( {PQ} -> {a} = "
         f"{'( S .(+) N )' if left else '( N .(+) S )'} )"),
        ("qed", "eqtrd", "t t2"),
    ]


qusimapreima = dict(
    label="qusimapreima", lean="QuotientGroup.preimage__image__coe",
    module=QDEFS,
    text="The preimage under the quotient map of the image of a set is the "
    "subgroup sum of the normal subgroup with the set.",
    hyps=[QB, QH, QF, QS],
    concl=f"|- ( {PQ} -> {PREQ} = ( N .(+) S ) )",
    steps=qpre(False),
    dvlines=QDV,
)

qusimapreima2 = dict(
    label="qusimapreima2", lean=None, module=QDEFS,
    text="The preimage under the quotient map of the image of a set is the "
    "subgroup sum of the set with the normal subgroup.  This is "
    "~ qusimapreima with the normal subgroup on the right.",
    hyps=[QB, QH, QF, QS],
    concl=f"|- ( {PQ} -> {PREQ} = ( S .(+) N ) )",
    steps=qpre(True),
    dvlines=QDV,
)

BG = "( Base ` G )"
FQ = f"( x e. {BG} |-> [ x ] {R} )"
PRE2 = f"( `' {FQ} \" ( {FQ} \" S ) )"
HKG = ("k", "|- K = ( mrCls ` ( SubGrp ` G ) )")


def mrcsteps(ctx, a, b):
    """Returns steps proving that a subgroup sum ` ( a .(+) b ) ` that is
    a subgroup is the subgroup generated by ` ( a u. b ) ` ."""
    ab = f"( {a} .(+) {b} )"
    u = f"( {a} u. {b} )"
    return [
        ("le0", "lsmssmrc", "s k",
         f"|- ( ( {a} e. {SGN} /\\ {b} e. {SGN} ) -> {ab} C_ ( K ` {u} ) )"),
        ("le", "syl2anc", "ag bg le0"),
        ("u10", "lsmub1", "s",
         f"|- ( ( {a} e. {SGN} /\\ {b} e. {SGN} ) -> {a} C_ {ab} )"),
        ("u1", "syl2anc", "ag bg u10"),
        ("u20", "lsmub2", "s",
         f"|- ( ( {a} e. {SGN} /\\ {b} e. {SGN} ) -> {b} C_ {ab} )"),
        ("u2", "syl2anc", "ag bg u20"),
        ("un", "unssd", "u1 u2"),
        ("g0", "subgrcl", "", f"|- ( S e. {SGN} -> G e. Grp )"),
        ("g", "syl", "ss g0"),
        ("mra", "subgacs", "bb",
         f"|- ( G e. Grp -> {SGN} e. ( ACS ` {BG} ) )"),
        ("mrb", "syl", "g mra"),
        ("mr", "acsmred", "mrb"),
        ("ge0", "mrcsscl", "k",
         f"|- ( ( {SGN} e. ( Moore ` {BG} ) /\\ {u} C_ {ab} /\\ "
         f"{ab} e. {SGN} ) -> ( K ` {u} ) C_ {ab} )"),
        ("ge", "syl3anc", "mr un sg ge0"),
        ("qed", "eqssd", "le ge"),
    ]


def nsum(ctx, left):
    """Returns the steps of the two normal subgroup sum theorems."""
    t = "qusimapreima2" if left else "qusimapreima"
    ab = "( S .(+) N )" if left else "( N .(+) S )"
    st = [
        eqid("bb", BG), eqid("hh", HQ), eqid("ff", FQ),
        ("ns", "simpr" if left else "simpl", "", f"|- ( {ctx} -> {NS} )"),
        ("ss", "simpl" if left else "simpr", "",
         f"|- ( {ctx} -> S e. {SGN} )"),
        ("sb0", "subgss", "bb", f"|- ( S e. {SGN} -> S C_ {BG} )"),
        ("sb", "syl", "ss sb0"),
        ("q0", t, "bb hh ff s",
         f"|- ( ( {NS} /\\ S C_ {BG} ) -> {PRE2} = {ab} )"),
        ("q", "syl2anc", "ns sb q0"),
        ("fh0", "qusghm", "bb hh ff",
         f"|- ( {NS} -> {FQ} e. ( G GrpHom {HQ} ) )"),
        ("fh", "syl", "ns fh0"),
        ("im0", "ghmima", "",
         f"|- ( ( {FQ} e. ( G GrpHom {HQ} ) /\\ S e. {SGN} ) -> "
         f"( {FQ} \" S ) e. ( SubGrp ` {HQ} ) )"),
        ("im", "syl2anc", "fh ss im0"),
        ("pr0", "ghmpreima", "",
         f"|- ( ( {FQ} e. ( G GrpHom {HQ} ) /\\ ( {FQ} \" S ) e. "
         f"( SubGrp ` {HQ} ) ) -> {PRE2} e. {SGN} )"),
        ("pr", "syl2anc", "fh im pr0"),
        ("sg", "eqeltrrd", "q pr"),
        ("ng0", "nsgsubg", "", f"|- ( {NS} -> N e. {SGN} )"),
        ("ng", "syl", "ns ng0"),
    ]
    if left:
        st += [
            ("ag", "simpl", "", f"|- ( {ctx} -> S e. {SGN} )"),
            ("bg", "syl", "ns ng0"),
        ]
        return st + mrcsteps(ctx, "S", "N")
    st += [
        ("ag", "syl", "ns ng0"),
        ("bg", "simpr", "", f"|- ( {ctx} -> S e. {SGN} )"),
    ]
    return st + mrcsteps(ctx, "N", "S")


CNS = f"( {NS} /\\ S e. {SGN} )"
CSN = f"( S e. {SGN} /\\ {NS} )"
NDV = dvs(["x"], ["G", "K", "N", "S", ".(+)"])
lsmnsgmrc = dict(
    label="lsmnsgmrc", lean="Subgroup.normal__mul", module=SPW,
    text="The subgroup sum of a normal subgroup with a subgroup is the "
    "subgroup generated by their union.  Compare ~ lsmssmrc .",
    hyps=[QS, HKG],
    concl=f"|- ( {CNS} -> ( N .(+) S ) = ( K ` ( N u. S ) ) )",
    steps=nsum(CNS, False),
    dvlines=NDV,
)

lsmnsgmrc2 = dict(
    label="lsmnsgmrc2", lean="Subgroup.mul__normal", module=SPW,
    text="The subgroup sum of a subgroup with a normal subgroup is the "
    "subgroup generated by their union.  Compare ~ lsmssmrc .",
    hyps=[QS, HKG],
    concl=f"|- ( {CSN} -> ( S .(+) N ) = ( K ` ( S u. N ) ) )",
    steps=nsum(CSN, True),
    dvlines=NDV,
)

SUMR = "E. y e. S E. z e. N X = ( y .+ z )"
SUML = "E. y e. N E. z e. S X = ( y .+ z )"
EDV = ["$d y z $."] + [f"$d {b} {v} $." for b in ("y", "z")
                       for v in ("G", "K", "N", "S", "X", ".+")]
lsmnsgmrcel = dict(
    label="lsmnsgmrcel", lean="Subgroup.mem__sup__of__normal__right",
    module=SLAT,
    text="The elements of the subgroup generated by a subgroup and a normal "
    "subgroup are the sums of an element of each.  Compare ~ lsmmrcabl .",
    hyps=[("p", "|- .+ = ( +g ` G )"), HKG],
    concl=f"|- ( {CSN} -> ( X e. ( K ` ( S u. N ) ) <-> {SUMR} ) )",
    steps=[
        eqid("s", "( LSSum ` G )"),
        ("e", "lsmnsgmrc2", "s k",
         f"|- ( {CSN} -> ( S ( LSSum ` G ) N ) = ( K ` ( S u. N ) ) )"),
        ("e2", "eleq2d", "e",
         f"|- ( {CSN} -> ( X e. ( S ( LSSum ` G ) N ) <-> "
         "X e. ( K ` ( S u. N ) ) ) )"),
        ("ss", "simpl", "", f"|- ( {CSN} -> S e. {SGN} )"),
        ("ns", "simpr", "", f"|- ( {CSN} -> {NS} )"),
        ("ng0", "nsgsubg", "", f"|- ( {NS} -> N e. {SGN} )"),
        ("ng", "syl", "ns ng0"),
        ("l0", "lsmelval", "p s",
         f"|- ( ( S e. {SGN} /\\ N e. {SGN} ) -> ( X e. "
         f"( S ( LSSum ` G ) N ) <-> {SUMR} ) )"),
        ("l", "syl2anc", "ss ng l0"),
        ("qed", "bitr3d", "e2 l"),
    ],
    dvlines=EDV,
)

lsmnsgmrcel2 = dict(
    label="lsmnsgmrcel2", lean="Subgroup.mem__sup__of__normal__left",
    module=SLAT,
    text="The elements of the subgroup generated by a normal subgroup and a "
    "subgroup are the sums of an element of each.  Compare ~ lsmmrcabl .",
    hyps=[("p", "|- .+ = ( +g ` G )"), HKG],
    concl=f"|- ( {CNS} -> ( X e. ( K ` ( N u. S ) ) <-> {SUML} ) )",
    steps=[
        eqid("s", "( LSSum ` G )"),
        ("e", "lsmnsgmrc", "s k",
         f"|- ( {CNS} -> ( N ( LSSum ` G ) S ) = ( K ` ( N u. S ) ) )"),
        ("e2", "eleq2d", "e",
         f"|- ( {CNS} -> ( X e. ( N ( LSSum ` G ) S ) <-> "
         "X e. ( K ` ( N u. S ) ) ) )"),
        ("ns", "simpl", "", f"|- ( {CNS} -> {NS} )"),
        ("ss", "simpr", "", f"|- ( {CNS} -> S e. {SGN} )"),
        ("ng0", "nsgsubg", "", f"|- ( {NS} -> N e. {SGN} )"),
        ("ng", "syl", "ns ng0"),
        ("l0", "lsmelval", "p s",
         f"|- ( ( N e. {SGN} /\\ S e. {SGN} ) -> ( X e. "
         f"( N ( LSSum ` G ) S ) <-> {SUML} ) )"),
        ("l", "syl2anc", "ng ss l0"),
        ("qed", "bitr3d", "e2 l"),
    ],
    dvlines=EDV,
)

qusimapreimamrc = dict(
    label="qusimapreimamrc", lean="QuotientGroup.comap__map__mk'",
    module=QBASIC,
    text="The preimage under the quotient map of the image of a subgroup is "
    "the subgroup generated by the subgroup and the normal subgroup.",
    hyps=[QB, QH, QF, HKG],
    concl=f"|- ( {CNS} -> {PREQ} = ( K ` ( N u. S ) ) )",
    steps=[
        eqid("s", "( LSSum ` G )"),
        ("ns", "simpl", "", f"|- ( {CNS} -> {NS} )"),
        ("ss", "simpr", "", f"|- ( {CNS} -> S e. {SGN} )"),
        ("sb0", "subgss", "b", f"|- ( S e. {SGN} -> S C_ B )"),
        ("sb", "syl", "ss sb0"),
        ("q0", "qusimapreima", "b h f s",
         f"|- ( ( {NS} /\\ S C_ B ) -> {PREQ} = "
         "( N ( LSSum ` G ) S ) )"),
        ("q", "syl2anc", "ns sb q0"),
        ("m", "lsmnsgmrc", "s k",
         f"|- ( {CNS} -> ( N ( LSSum ` G ) S ) = ( K ` ( N u. S ) ) )"),
        ("qed", "eqtrd", "q m"),
    ],
    dvlines=dvs(["x"], ["B", "F", "G", "H", "K", "N", "S"]),
)

ALL = [
    ghmpreimaima, ghmpreimaima2, ghmpreimaimaid, ghmimass, ghmimaeq,
    ghmimainj, ghmpreimaeqker, ghmimaeqrn, qusimapreima, qusimapreima2,
    lsmnsgmrc, lsmnsgmrc2, lsmnsgmrcel, lsmnsgmrcel2, qusimapreimamrc,
]
