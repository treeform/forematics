"""Natural isomorphisms and functor categories, from Mathlib."""
AUTHOR = "opus"
NI = "Mathlib.CategoryTheory.NatIso"
FC = "Mathlib.CategoryTheory.Functor.Category"

BD = "( Base ` D )"
BQ = "( Base ` Q )"
HD = "( Hom ` D )"
ID = "( Id ` D )"


def co(g, x, y, z, f):
    """Returns the composite of ` f : x --> y ` and ` g : y --> z ` ."""
    return f"( {g} ( <. {x} , {y} >. .x. {z} ) {f} )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def ob(fun, x):
    """Returns the object part of the functor ` fun ` at ` x ` ."""
    return f"( ( 1st ` {fun} ) ` {x} )"


def mor(fun, x, y, r):
    """Returns the morphism part of the functor ` fun ` at ` r ` ."""
    return f"( ( {x} ( 2nd ` {fun} ) {y} ) ` {r} )"


F1X, F1Y, G1X, G1Y = ob("F", "X"), ob("F", "Y"), ob("G", "X"), ob("G", "Y")
FR, GR = mor("F", "X", "Y", "R"), mor("G", "X", "Y", "R")
UX, UY, VX, VY = "( U ` X )", "( U ` Y )", "( V ` X )", "( V ` Y )"
AX, AY = "( A ` X )", "( A ` Y )"

HQ = ("q", "|- Q = ( C FuncCat D )")
HB = ("b", "|- B = ( Base ` C )")
HN = ("n", "|- N = ( C Nat D )")
HF = ("f", "|- ( ph -> F e. ( C Func D ) )")
HG = ("g", "|- ( ph -> G e. ( C Func D ) )")
HX = ("x", "|- ( ph -> X e. B )")
HY = ("y", "|- ( ph -> Y e. B )")
HO = ("o", "|- .x. = ( comp ` D )")
VARS = "A B C D F G H I J K L M N P Q R U V X Y Z .x. .1. ph".split()


def dvx(thm, bound="x"):
    """Returns ` thm ` with ` $d ` lines for the bound variables."""
    text = " ".join([h for _, h in thm["hyps"]] + [thm["concl"]]).split()
    names = [v for v in VARS if v in text]
    bvs = bound.split()
    lines = [f"$d {' '.join(bvs)} {v} $." for v in names]
    if len(bvs) > 1:
        lines.insert(0, f"$d {' '.join(bvs)} $.")
    thm["dvlines"] = lines
    return thm


def functor(fun, hyp, objs):
    """Returns steps for the object map of ` fun ` and object values."""
    steps = [
        (f"{fun}r0", "relfunc", "", "|- Rel ( C Func D )"),
        (f"{fun}r1", "1st2ndbr", "",
         f"|- ( ( Rel ( C Func D ) /\\ {fun} e. ( C Func D ) ) -> "
         f"( 1st ` {fun} ) ( C Func D ) ( 2nd ` {fun} ) )"),
        (f"{fun}r", "sylancr", f"{fun}r0 {hyp} {fun}r1"),
        (f"{fun}f", "funcf1", f"b eD {fun}r"),
    ]
    for o in objs:
        steps.append((f"{fun}{o.lower()}", "ffvelcdmd",
                      f"{fun}f {o.lower()}"))
    return steps


def cats(hyp="f"):
    """Returns steps proving ` C e. Cat ` and ` D e. Cat ` ."""
    return [
        ("cc0", "funcrcl", "",
         "|- ( F e. ( C Func D ) -> ( C e. Cat /\\ D e. Cat ) )"),
        ("cc", "syl", f"{hyp} cc0"),
        ("cat", "simpld", "cc"),
        ("dc", "simprd", "cc"),
    ]


def fucinv(f="F", g="G", u="U", v="V", rel="I", j="J"):
    """Returns the statement of ~ fucinv for the given variables."""
    return (
        f"|- ( ph -> ( {u} ( {f} {rel} {g} ) {v} <-> "
        f"( {u} e. ( {f} N {g} ) /\\ {v} e. ( {g} N {f} ) /\\ "
        f"A. x e. B ( {u} ` x ) ( ( ( 1st ` {f} ) ` x ) {j} "
        f"( ( 1st ` {g} ) ` x ) ) ( {v} ` x ) ) ) )"
    )


def compinv(p, u, v, j):
    """Returns steps for ` u ( F1X j G1X ) v ` from ` U ( F I G ) V ` ."""
    rel = "( ( ( 1st ` F ) ` x ) J ( ( 1st ` G ) ` x ) )"
    relx = f"( {F1X} J {G1X} )"
    return [
        (p + "fi", "fucinv", f"q b n f g i {j}", fucinv()),
        (p + "c", "mpbid", f"{u} {p}fi"),
        (p + "al", "simp3d", p + "c"),
        (p + "e1", "fveq2", "", "|- ( x = X -> ( U ` x ) = ( U ` X ) )"),
        (p + "e2", "fveq2", "",
         f"|- ( x = X -> ( ( 1st ` F ) ` x ) = {F1X} )"),
        (p + "e3", "fveq2", "",
         f"|- ( x = X -> ( ( 1st ` G ) ` x ) = {G1X} )"),
        (p + "e4", "oveq12d", f"{p}e2 {p}e3",
         f"|- ( x = X -> {rel} = {relx} )"),
        (p + "e5", "fveq2", "", "|- ( x = X -> ( V ` x ) = ( V ` X ) )"),
        (p + "e6", "breq123d", f"{p}e1 {p}e4 {p}e5"),
        (p + "qed", "rspcdva", f"{p}e6 {p}al x"),
    ]


fucinvi = dict(
    label="fucinvi", lean=None, module=NI,
    text="The components of an isomorphism of functors are isomorphisms, "
    "with the components of the inverse as inverses.  This is "
    "CategoryTheory.Iso.app in Mathlib.CategoryTheory.NatIso, a "
    "construction.  One direction of ~ fucinv .",
    hyps=[HQ, HB, HN, HF, HG, ("i", "|- I = ( Inv ` Q )"),
          ("j", "|- J = ( Inv ` D )"),
          ("u", "|- ( ph -> U ( F I G ) V )"), HX],
    concl=f"|- ( ph -> {UX} ( {F1X} J {G1X} ) {VX} )",
    steps=compinv("", "u", "V", "j"),
)


def sect(p, first):
    """Returns steps for the section identities of the components."""
    a, b, ua, ub = (F1X, G1X, UX, VX) if first else (G1X, F1X, VX, UX)
    return [
        eqid("eD", BD), eqid("eH", HD), eqid("eS", "( Sect ` D )"),
        ("uv", "fucinvi", "q b n f g i j u x"),
    ] + cats() + functor("F", "f", "X") + functor("G", "g", "X") + [
        ("iv", "isinv", "eD j dc Fx Gx eS",
         f"|- ( ph -> ( {UX} ( {F1X} J {G1X} ) {VX} <-> "
         f"( {UX} ( {F1X} ( Sect ` D ) {G1X} ) {VX} /\\ "
         f"{VX} ( {G1X} ( Sect ` D ) {F1X} ) {UX} ) ) )"),
        ("iv1", "mpbid", "uv iv"),
        ("s", "simpld" if first else "simprd", "iv1"),
        ("is", "issect", f"eD eH o 1 eS dc {'Fx Gx' if first else 'Gx Fx'}",
         f"|- ( ph -> ( {ua} ( {a} ( Sect ` D ) {b} ) {ub} <-> "
         f"( {ua} e. ( {a} ( Hom ` D ) {b} ) /\\ "
         f"{ub} e. ( {b} ( Hom ` D ) {a} ) /\\ "
         f"{co(ub, a, b, a, ua)} = ( .1. ` {a} ) ) ) )"),
        ("is1", "mpbid", "s is"),
        ("qed", "simp3d", "is1"),
    ]


INVH = [HQ, HB, HN, HF, HG, ("i", "|- I = ( Inv ` Q )"),
        ("j", "|- J = ( Inv ` D )"), HO, ("1", "|- .1. = ( Id ` D )"),
        ("u", "|- ( ph -> U ( F I G ) V )"), HX]

fucinvcoid1 = dict(
    label="fucinvcoid1", lean="CategoryTheory.Iso.hom__inv__id__app",
    module=NI,
    text="A component of an isomorphism of functors followed by the "
    "corresponding component of its inverse is an identity morphism.",
    hyps=INVH,
    concl=f"|- ( ph -> {co(VX, F1X, G1X, F1X, UX)} = ( .1. ` {F1X} ) )",
    steps=sect("", True),
)

fucinvcoid2 = dict(
    label="fucinvcoid2", lean="CategoryTheory.Iso.inv__hom__id__app",
    module=NI,
    text="A component of the inverse of an isomorphism of functors "
    "followed by the corresponding component of the isomorphism is an "
    "identity morphism.",
    hyps=INVH,
    concl=f"|- ( ph -> {co(UX, G1X, F1X, G1X, VX)} = ( .1. ` {G1X} ) )",
    steps=sect("", False),
)

NATH = [HQ, HB, HN, HF, HG, ("i", "|- I = ( Inv ` Q )"),
        ("j", "|- J = ( Inv ` D )"), ("h", "|- H = ( Hom ` C )"), HO,
        ("u", "|- ( ph -> U ( F I G ) V )"), HX, HY,
        ("r", "|- ( ph -> R e. ( X H Y ) )")]
N1L = co(co(UY, F1X, F1Y, G1Y, FR), G1X, F1X, G1Y, VX)

fucinvnati1 = dict(
    label="fucinvnati1", lean="CategoryTheory.NatIso.naturality__1",
    module=NI,
    text="Naturality property of an isomorphism of functors, with the "
    "inverse component on the right.  Compare ~ nati .",
    hyps=NATH,
    concl=f"|- ( ph -> {N1L} = {GR} )",
    steps=[
        eqid("eD", BD), eqid("eH", HD), eqid("eI", ID),
        ("fi", "fucinv", "q b n f g i j", fucinv()),
        ("c", "mpbid", "u fi"),
        ("un", "simp1d", "c"),
        ("vn", "simp2d", "c"),
        ("un2", "nat1st2nd", "n un"),
        ("vn2", "nat1st2nd", "n vn"),
    ] + cats() + functor("F", "f", "XY") + functor("G", "g", "XY") + [
        ("ux", "natcl", "n un2 b eH x"),
        ("vx", "natcl", "n vn2 b eH x"),
        ("g2", "funcf2", "b h eH Gr x y"),
        ("gr", "ffvelcdmd", "g2 r"),
        ("na", "nati", "n un2 b h o x y r"),
        ("e1", "oveq1d", "na",
         f"|- ( ph -> {N1L} = "
         f"{co(co(GR, F1X, G1X, G1Y, UX), G1X, F1X, G1Y, VX)} )"),
        ("as", "catass", "eD eH o dc Gx Fx Gx vx ux Gy gr"),
        ("id", "fucinvcoid2", "q b n f g i j o eI u x"),
        ("e3", "oveq2d", "id",
         f"|- ( ph -> {co(GR, G1X, G1X, G1Y, co(UX, G1X, F1X, G1X, VX))} = "
         f"{co(GR, G1X, G1X, G1Y, '( ( Id ` D ) ` ' + G1X + ' )')} )"),
        ("e4", "catrid", "eD eH eI dc Gx o Gy gr"),
        ("t1", "eqtrd", "e1 as"),
        ("t2", "eqtrd", "t1 e3"),
        ("qed", "eqtrd", "t2 e4"),
    ],
)

N2L = co(co(VY, G1X, G1Y, F1Y, GR), F1X, G1X, F1Y, UX)

fucinvnati2 = dict(
    label="fucinvnati2", lean="CategoryTheory.NatIso.naturality__2",
    module=NI,
    text="Naturality property of an isomorphism of functors, with the "
    "inverse component on the left.  Compare ~ nati .",
    hyps=NATH,
    concl=f"|- ( ph -> {N2L} = {FR} )",
    steps=cats() + [
        eqid("eB", BQ),
        ("qc", "fuccat", "q cat dc"),
        ("fb", "fucbas", "q"),
        ("fq", "eleqtrdi", "f fb"),
        ("gq", "eleqtrdi", "g fb"),
        ("sy", "invsym", "eB i qc fq gq",
         "|- ( ph -> ( U ( F I G ) V <-> V ( G I F ) U ) )"),
        ("vu", "mpbid", "u sy"),
        ("qed", "fucinvnati1", "q b n g f i j h o vu x y r"),
    ],
)


FX, FY, KX, KY = "( F ` X )", "( F ` Y )", "( K ` X )", "( K ` Y )"
GRn, LR = "( ( X G Y ) ` R )", "( ( X L Y ) ` R )"
IVX = f"( ( {FX} M {KX} ) ` {AX} )"
IVY = f"( ( {FY} M {KY} ) ` {AY} )"
NATS = [("n", "|- N = ( C Nat D )"),
        ("a", "|- ( ph -> A e. ( <. F , G >. N <. K , L >. ) )"),
        HB, ("h", "|- H = ( Hom ` C )"), ("j", "|- J = ( Hom ` D )"), HO,
        ("i", "|- I = ( Iso ` D )"), ("m", "|- M = ( Inv ` D )"),
        HX, HY, ("r", "|- ( ph -> R e. ( X H Y ) )")]
SX = ("s", f"|- ( ph -> {AX} e. ( {FX} I {KX} ) )")
SY = ("t", f"|- ( ph -> {AY} e. ( {FY} I {KY} ) )")


def natpre(rn="r"):
    """Returns the common steps for a natural transformation ` A ` ."""
    return [
        eqid("eD", BD), eqid("eI", ID),
        ("rc", "natrcl", "n",
         "|- ( A e. ( <. F , G >. N <. K , L >. ) -> "
         "( <. F , G >. e. ( C Func D ) /\\ <. K , L >. e. ( C Func D ) ) )"),
        ("rc1", "syl", "a rc"),
        ("fe", "simpld", "rc1"),
        ("ke", "simprd", "rc1"),
        ("fb0", "df-br", "",
         "|- ( F ( C Func D ) G <-> <. F , G >. e. ( C Func D ) )"),
        ("fb", "sylibr", "fe fb0"),
        ("kb0", "df-br", "",
         "|- ( K ( C Func D ) L <-> <. K , L >. e. ( C Func D ) )"),
        ("kb", "sylibr", "ke kb0"),
        ("cc0", "funcrcl", "",
         "|- ( <. F , G >. e. ( C Func D ) -> ( C e. Cat /\\ D e. Cat ) )"),
        ("cc", "syl", "fe cc0"),
        ("cat", "simpld", "cc"),
        ("dc", "simprd", "cc"),
        ("ff", "funcf1", "b eD fb"),
        ("fx", "ffvelcdmd", "ff x"),
        ("fy", "ffvelcdmd", "ff y"),
        ("kf", "funcf1", "b eD kb"),
        ("kx", "ffvelcdmd", "kf x"),
        ("ky", "ffvelcdmd", "kf y"),
        ("gf", "funcf2", "b h j fb x y"),
        ("gr", "ffvelcdmd", f"gf {rn}"),
        ("lf", "funcf2", "b h j kb x y"),
        ("lr", "ffvelcdmd", f"lf {rn}"),
        ("ax", "natcl", "n a b j x"),
        ("ay", "natcl", "n a b j y"),
        ("na", "nati", f"n a b h o x y {rn}"),
    ]


def inverse(p, x, y, hyp):
    """Returns steps for the inverse of an iso ` x --> y ` in ` D ` ."""
    o = "x" if x == FX else "y"
    return [
        (p + "r", "invisoinvr", f"eD i m dc f{o} k{o} {hyp}"),
        (p + "i", "inviso2", f"eD m dc f{o} k{o} i {p}r"),
        (p + "s", "isohom", f"eD j i dc k{o} f{o}"),
        (p + "h", "sseldd", f"{p}s {p}i"),
    ]


def oeq(name, x, y):
    """Returns a step unfolding ` ( <. x , y >. .x. x ) ` ."""
    return (name, "oveqi", "o",
            f"|- ( <. {x} , {y} >. .x. {x} ) = "
            f"( <. {x} , {y} >. ( comp ` D ) {x} )")


I1L = co(co(AY, FX, FY, KY, GRn), KX, FX, KY, IVX)

natisonati1 = dict(
    label="natisonati1", lean="CategoryTheory.NatIso.naturality__1'",
    module=NI,
    text="Naturality property of a natural transformation whose component "
    "at ` X ` is an isomorphism, with the inverse of that component on the "
    "right.  Compare ~ nati .",
    hyps=NATS + [SX],
    concl=f"|- ( ph -> {I1L} = {LR} )",
    steps=natpre() + inverse("v", FX, KX, "s") + [
        ("e1", "oveq1d", "na",
         f"|- ( ph -> {I1L} = "
         f"{co(co(LR, FX, KX, KY, AX), KX, FX, KY, IVX)} )"),
        ("as", "catass", "eD j o dc kx fx kx vh ax ky lr"),
        oeq("oo", KX, FX),
        ("id", "isocoinvid", "eD i m dc fx kx s eI oo"),
        ("e3", "oveq2d", "id",
         f"|- ( ph -> {co(LR, KX, KX, KY, co(AX, KX, FX, KX, IVX))} = "
         f"{co(LR, KX, KX, KY, '( ( Id ` D ) ` ' + KX + ' )')} )"),
        ("e4", "catrid", "eD j eI dc kx o ky lr"),
        ("t1", "eqtrd", "e1 as"),
        ("t2", "eqtrd", "t1 e3"),
        ("qed", "eqtrd", "t2 e4"),
    ],
)

I2L = co(co(IVY, KX, KY, FY, LR), FX, KX, FY, AX)

natisonati2 = dict(
    label="natisonati2", lean="CategoryTheory.NatIso.naturality__2'",
    module=NI,
    text="Naturality property of a natural transformation whose component "
    "at ` Y ` is an isomorphism, with the inverse of that component on the "
    "left.  Compare ~ nati .",
    hyps=NATS + [SY],
    concl=f"|- ( ph -> {I2L} = {GRn} )",
    steps=natpre() + inverse("v", FY, KY, "t") + [
        ("a1", "catass", "eD j o dc fx kx ky ax lr fy vh"),
        ("na2", "eqcomd", "na"),
        ("e2", "oveq2d", "na2",
         f"|- ( ph -> {co(IVY, FX, KY, FY, co(LR, FX, KX, KY, AX))} = "
         f"{co(IVY, FX, KY, FY, co(AY, FX, FY, KY, GRn))} )"),
        ("a2", "catass", "eD j o dc fx fy ky gr ay fy vh"),
        oeq("oo", FY, KY),
        ("id", "invcoisoid", "eD i m dc fy ky t eI oo"),
        ("e4", "oveq1d", "id",
         f"|- ( ph -> {co(co(IVY, FY, KY, FY, AY), FX, FY, FY, GRn)} = "
         f"{co('( ( Id ` D ) ` ' + FY + ' )', FX, FY, FY, GRn)} )"),
        ("e5", "catlid", "eD j eI dc fx o fy gr"),
        ("t1", "eqtrd", "a1 e2"),
        ("t2", "eqtr4d", "t1 a2"),
        ("t3", "eqtrd", "t2 e4"),
        ("qed", "eqtrd", "t3 e5"),
    ],
)

natinv = dict(
    label="natinv", lean="CategoryTheory.NatTrans.naturality__inv",
    module=FC,
    text="Naturality property of a natural transformation whose components "
    "at ` X ` and ` Y ` are isomorphisms, written with the inverses of "
    "those components.  Compare ~ nati .",
    hyps=NATS + [SX, SY],
    concl=f"|- ( ph -> {co(GRn, KX, FX, FY, IVX)} = "
    f"{co(IVY, KX, KY, FY, LR)} )",
    steps=natpre() + inverse("v", FX, KX, "s") + [
        ("n1", "natisonati1", "n a b h j o i m x y r s"),
        ("gv", "catcocl", "eD j o dc kx fx fy vh gr"),
        ("as", "catass", "eD j o dc kx fx fy vh gr ky ay"),
        ("e1", "eqtr3d", "n1 as"),
        ("ic", "isocoinveq", "eD j o i m dc fy ky kx t lr gv"),
        ("e2", "mpbird", "e1 ic"),
        ("qed", "eqcomd", "e2"),
    ],
)

ISOH = [HQ, HB, HN, HF, HG, ("i", "|- I = ( Iso ` Q )"),
        ("j", "|- J = ( Iso ` D )"), ("h", "|- H = ( Hom ` D )"), HO,
        ("a", "|- ( ph -> A e. ( F I G ) )"), HX,
        ("z", f"|- ( ph -> Z e. {BD} )")]


def compiso():
    """Returns steps for ` ( A ` X ) e. ( F1X J G1X ) ` ."""
    rel = "( ( ( 1st ` F ) ` x ) J ( ( 1st ` G ) ` x ) )"
    return [
        ("fi", "fuciso", "q b n f g i j",
         f"|- ( ph -> ( A e. ( F I G ) <-> ( A e. ( F N G ) /\\ "
         f"A. x e. B ( A ` x ) e. {rel} ) ) )"),
        ("c", "mpbid", "a fi"),
        ("al", "simprd", "c"),
        ("e1", "fveq2", "", "|- ( x = X -> ( A ` x ) = ( A ` X ) )"),
        ("e2", "fveq2", "", f"|- ( x = X -> ( ( 1st ` F ) ` x ) = {F1X} )"),
        ("e3", "fveq2", "", f"|- ( x = X -> ( ( 1st ` G ) ` x ) = {G1X} )"),
        ("e4", "oveq12d", "e2 e3",
         f"|- ( x = X -> {rel} = ( {F1X} J {G1X} ) )"),
        ("e5", "eleq12d", "e1 e4"),
        ("ax", "rspcdva", "e5 al x"),
    ] + cats() + [eqid("eD", BD)] + functor("F", "f", "X") \
        + functor("G", "g", "X")


fucisorcan = dict(
    label="fucisorcan",
    lean="CategoryTheory.NatIso.cancel__natIso__hom__left",
    module=NI,
    text="A component of an isomorphism of functors can be cancelled on the "
    "right.  Compare ~ isorcan .",
    hyps=ISOH + [("k", f"|- ( ph -> K e. ( {G1X} H Z ) )"),
                 ("l", f"|- ( ph -> L e. ( {G1X} H Z ) )")],
    concl=f"|- ( ph -> ( {co('K', F1X, G1X, 'Z', AX)} = "
    f"{co('L', F1X, G1X, 'Z', AX)} <-> K = L ) )",
    steps=compiso() + [
        ("qed", "isorcan", "eD h o j dc Fx Gx z ax k l"),
    ],
)

fucisolcan = dict(
    label="fucisolcan",
    lean="CategoryTheory.NatIso.cancel__natIso__hom__right",
    module=NI,
    text="A component of an isomorphism of functors can be cancelled on the "
    "left.  Compare ~ isolcan .",
    hyps=ISOH + [("k", f"|- ( ph -> K e. ( Z H {F1X} ) )"),
                 ("l", f"|- ( ph -> L e. ( Z H {F1X} ) )")],
    concl=f"|- ( ph -> ( {co(AX, 'Z', F1X, G1X, 'K')} = "
    f"{co(AX, 'Z', F1X, G1X, 'L')} <-> K = L ) )",
    steps=compiso() + [
        ("qed", "isolcan", "eD h o j dc z Fx Gx k l ax"),
    ],
)

fucinvfv = dict(
    label="fucinvfv", lean="CategoryTheory.NatIso.isIso__inv__app",
    module=NI,
    text="A component of the inverse of an isomorphism of functors is the "
    "inverse of the corresponding component.  Compare ~ fucinv .",
    hyps=[HQ, HB, HN, HF, HG, ("i", "|- I = ( Iso ` Q )"),
          ("j", "|- J = ( Inv ` D )"), ("k", "|- K = ( Inv ` Q )"),
          ("a", "|- ( ph -> A e. ( F I G ) )"), HX],
    concl=f"|- ( ph -> ( ( ( F K G ) ` A ) ` X ) = "
    f"( ( {F1X} J {G1X} ) ` {AX} ) )",
    steps=cats() + [
        eqid("eD", BD), eqid("eB", BQ),
        ("qc", "fuccat", "q cat dc"),
        ("fb", "fucbas", "q"),
        ("fq", "eleqtrdi", "f fb"),
        ("gq", "eleqtrdi", "g fb"),
        ("ir", "invisoinvr", "eB i k qc fq gq a"),
        ("ci", "fucinvi", "q b n f g k j ir x"),
    ] + functor("F", "f", "X") + functor("G", "g", "X") + [
        ("fn", "invfun", "eD j dc Fx Gx"),
        ("fv0", "funbrfv", "",
         f"|- ( Fun ( {F1X} J {G1X} ) -> ( {AX} ( {F1X} J {G1X} ) "
         f"( ( ( F K G ) ` A ) ` X ) -> ( ( {F1X} J {G1X} ) ` {AX} ) = "
         f"( ( ( F K G ) ` A ) ` X ) ) )"),
        ("fv", "sylc", "fn ci fv0"),
        ("qed", "eqcomd", "fv"),
    ],
)


RI = "( ( X M Y ) ` R )"
GS, LS = f"( ( Y G X ) ` {RI} )", f"( ( Y L X ) ` {RI} )"
NISO = [("n", "|- N = ( C Nat D )"),
        ("a", "|- ( ph -> A e. ( <. F , G >. N <. K , L >. ) )"),
        HB, ("h", "|- H = ( Hom ` C )"), ("j", "|- J = ( Hom ` D )"), HO,
        ("i", "|- I = ( Iso ` C )"), ("m", "|- M = ( Inv ` C )"),
        HX, HY, ("r", "|- ( ph -> R e. ( X I Y ) )")]


def isoc():
    """Returns steps for ` R ` , its inverse and their hom-sets in ` C ` ."""
    return [
        ("rc", "natrcl", "n",
         "|- ( A e. ( <. F , G >. N <. K , L >. ) -> "
         "( <. F , G >. e. ( C Func D ) /\\ <. K , L >. e. ( C Func D ) ) )"),
        ("rc1", "syl", "a rc"),
        ("fe", "simpld", "rc1"),
        ("cc0", "funcrcl", "",
         "|- ( <. F , G >. e. ( C Func D ) -> ( C e. Cat /\\ D e. Cat ) )"),
        ("cc", "syl", "fe cc0"),
        ("cat", "simpld", "cc"),
        ("rr", "invisoinvr", "b i m cat x y r"),
        ("si", "inviso2", "b m cat x y i rr"),
        ("rhs", "isohom", "b h i cat x y"),
        ("rh", "sseldd", "rhs r"),
        ("shs", "isohom", "b h i cat y x"),
        ("sh", "sseldd", "shs si"),
    ]


natiiso1 = dict(
    label="natiiso1", lean="CategoryTheory.NatTrans.naturality__1",
    module=NI,
    text="Naturality property of a natural transformation with respect to "
    "an isomorphism ` R ` and its inverse.  Compare ~ nati .",
    hyps=NISO,
    concl=f"|- ( ph -> {co(co(LR, FX, KX, KY, AX), FY, FX, KY, GS)} = {AY} )",
    steps=isoc() + [s for s in natpre("rh") if s[0] not in
                    ("rc", "rc1", "fe", "cc0", "cc", "cat")] + [
        eqid("eO", "( comp ` C )"), eqid("eIC", "( Id ` C )"),
        ("gs", "funcf2", "b h j fb y x"),
        ("gsv", "ffvelcdmd", "gs sh"),
        ("n1", "eqcomd", "na"),
        ("e1", "oveq1d", "n1",
         f"|- ( ph -> {co(co(LR, FX, KX, KY, AX), FY, FX, KY, GS)} = "
         f"{co(co(AY, FX, FY, KY, GRn), FY, FX, KY, GS)} )"),
        ("as", "catass", "eD j o dc fy fx fy gsv gr ky ay"),
        ("fc", "funcco", "b h eO o fb y x y sh rh"),
        eqid("oo", "( <. Y , X >. ( comp ` C ) Y )"),
        ("ci", "isocoinvid", "b i m cat x y r eIC oo"),
        ("f2", "fveq2d", "ci",
         f"|- ( ph -> ( ( Y G Y ) ` ( R ( <. Y , X >. ( comp ` C ) Y ) "
         f"{RI} ) ) = ( ( Y G Y ) ` ( ( Id ` C ) ` Y ) ) )"),
        ("fid", "funcid", "b eIC eI fb y"),
        ("g1", "eqtr3d", "fc f2"),
        ("g2", "eqtrd", "g1 fid"),
        ("e3", "oveq2d", "g2",
         f"|- ( ph -> {co(AY, FY, FY, KY, co(GRn, FY, FX, FY, GS))} = "
         f"{co(AY, FY, FY, KY, '( ( Id ` D ) ` ' + FY + ' )')} )"),
        ("e4", "catrid", "eD j eI dc fy o ky ay"),
        ("t1", "eqtrd", "e1 as"),
        ("t2", "eqtrd", "t1 e3"),
        ("qed", "eqtrd", "t2 e4"),
    ],
)

LSA = co(LS, FY, KY, KX, AY)
GII = f"( ( X G Y ) ` ( ( Y M X ) ` {RI} ) )"

natiiso2 = dict(
    label="natiiso2", lean="CategoryTheory.NatTrans.naturality__2",
    module=NI,
    text="Naturality property of a natural transformation with respect to "
    "an isomorphism ` R ` and its inverse.  Compare ~ nati .",
    hyps=NISO,
    concl=f"|- ( ph -> {co(co(LS, FY, KY, KX, AY), FX, FY, KX, GRn)} = {AX} )",
    steps=isoc() + [
        ("n1", "natiiso1", "n a b h j o i m y x si"),
        ("ii", "invinv", "b m cat x y i r"),
        ("f1", "fveq2d", "ii",
         f"|- ( ph -> ( ( X G Y ) ` ( ( Y M X ) ` {RI} ) ) = {GRn} )"),
        ("e1", "oveq2d", "f1",
         f"|- ( ph -> {co(LSA, FX, FY, KX, GII)} = "
         f"{co(LSA, FX, FY, KX, GRn)} )"),
        ("qed", "eqtr3d", "e1 n1"),
    ],
)



def monepi(mono):
    """Returns the theorem that componentwise monos (epis) are monos."""
    kind = "Mono" if mono else "Epi"
    lab = "M" if mono else "E"
    hom = "( z N F )" if mono else "( G N z )"
    cq = "( comp ` Q )"
    cd = "( comp ` D )"
    if mono:
        cg = f"( A ( <. z , F >. {cq} G ) g )"
        ch = f"( A ( <. z , F >. {cq} G ) h )"
    else:
        cg = f"( g ( <. F , G >. {cq} z ) A )"
        ch = f"( h ( <. F , G >. {cq} z ) A )"
    eq = f"{cg} = {ch}"
    allz = (f"A. z e. ( C Func D ) A. g e. {hom} A. h e. {hom} "
            f"( {eq} -> g = h )")
    c0 = "( ph /\\ z e. ( C Func D ) )"
    c1 = f"( {c0} /\\ ( g e. {hom} /\\ h e. {hom} ) )"
    c2 = f"( {c1} /\\ {eq} )"
    c3 = f"( {c2} /\\ x e. B )"
    z1, f1, g1 = ob("z", "x"), ob("F", "x"), ob("G", "x")

    def up(name, src, body, ctxs):
        out = []
        prev = src
        for k, c in enumerate(ctxs):
            nm = name if k == len(ctxs) - 1 else f"{name}{k}"
            out.append((nm, "adantr", prev, f"|- ( {c} -> {body} )"))
            prev = nm
        return out

    zfun = "z e. ( C Func D )"
    steps = cats() + [
        eqid("eD", BD), eqid("eH", HD), eqid("eC", cd), eqid("eQ", cq),
        ("qc", "fuccat", "q cat dc"),
        ("fb", "fucbas", "q"),
        ("fh", "fuchom", "q n"),
        ("im", "ismon2" if mono else "isepi2", "fb fh eQ p qc f g",
         f"|- ( ph -> ( A e. ( F P G ) <-> ( A e. ( F N G ) /\\ "
         f"{allz} ) ) )"),
        ("gz", "simprl", "", f"|- ( {c1} -> g e. {hom} )"),
        ("hz", "simprr", "", f"|- ( {c1} -> h e. {hom} )"),
    ]
    steps += up("gz3", "gz", f"g e. {hom}", [c2, c3])
    steps += up("hz3", "hz", f"h e. {hom}", [c2, c3])
    steps += up("gz2", "gz", f"g e. {hom}", [c2])
    steps += up("hz2", "hz", f"h e. {hom}", [c2])
    steps += up("dc3", "dc", "D e. Cat", [c0, c1, c2, c3])
    steps += up("f3", "f", "F e. ( C Func D )", [c0, c1, c2, c3])
    steps += up("g3", "g", "G e. ( C Func D )", [c0, c1, c2, c3])
    steps += up("a3", "a", "A e. ( F N G )", [c0, c1, c2, c3])
    steps += up("ph3", "ph0", "ph", [c0, c1, c2, c3])
    steps.insert(0, ("ph0", "id", "", "|- ( ph -> ph )"))
    steps += [
        ("eq2", "simpr", "", f"|- ( {c2} -> {eq} )"),
        ("eq3", "adantr", "eq2", f"|- ( {c3} -> {eq} )"),
        ("xb", "simpr", "", f"|- ( {c3} -> x e. B )"),
        ("rcz", "natrcl", "n",
         f"|- ( g e. {hom} -> "
         + ("( z e. ( C Func D ) /\\ F e. ( C Func D ) ) )" if mono else
            "( G e. ( C Func D ) /\\ z e. ( C Func D ) ) )")),
        ("rcz1", "syl", "gz3 rcz"),
        ("zf", "simpld" if mono else "simprd", "rcz1"),
        ("zr0", "relfunc", "", "|- Rel ( C Func D )"),
        ("zr1", "1st2ndbr", "",
         "|- ( ( Rel ( C Func D ) /\\ z e. ( C Func D ) ) -> "
         "( 1st ` z ) ( C Func D ) ( 2nd ` z ) )"),
        ("zr", "sylancr", "zr0 zf zr1"),
        ("zff", "funcf1", "b eD zr"),
        ("zx", "ffvelcdmd", "zff xb"),
        ("fr1", "1st2ndbr", "",
         "|- ( ( Rel ( C Func D ) /\\ F e. ( C Func D ) ) -> "
         "( 1st ` F ) ( C Func D ) ( 2nd ` F ) )"),
        ("fr", "sylancr", "zr0 f3 fr1"),
        ("fff", "funcf1", "b eD fr"),
        ("fx", "ffvelcdmd", "fff xb"),
        ("gr1", "1st2ndbr", "",
         "|- ( ( Rel ( C Func D ) /\\ G e. ( C Func D ) ) -> "
         "( 1st ` G ) ( C Func D ) ( 2nd ` G ) )"),
        ("gr", "sylancr", "zr0 g3 gr1"),
        ("gff", "funcf1", "b eD gr"),
        ("gx", "ffvelcdmd", "gff xb"),
        ("gn", "nat1st2nd", "n gz3"),
        ("hn", "nat1st2nd", "n hz3"),
        ("gxh", "natcl", "n gn b eH xb"),
        ("hxh", "natcl", "n hn b eH xb"),
        ("ax", "syl2anc", "ph3 xb c"),
        ("fv", "fveq1d", "eq3",
         f"|- ( {c3} -> ( {cg} ` x ) = ( {ch} ` x ) )"),
    ]
    if mono:
        steps += [
            ("cg", "fuccoval", "q n b eC eQ gz3 a3 xb"),
            ("ch", "fuccoval", "q n b eC eQ hz3 a3 xb"),
        ]
    else:
        steps += [
            ("cg", "fuccoval", "q n b eC eQ a3 gz3 xb"),
            ("ch", "fuccoval", "q n b eC eQ a3 hz3 xb"),
        ]
    steps += [
        ("k1", "eqtr3d", "cg fv"),
        ("k2", "eqtrd", "k1 ch"),
    ]
    if mono:
        steps.append(("mo", "moni", "eD eH eC m dc3 fx gx zx ax gxh hxh"))
    else:
        steps.append(("mo", "epii", "eD eH eC m dc3 fx gx zx ax gxh hxh"))
    steps += [
        ("cx", "mpbid", "k2 mo"),
        ("al", "ralrimiva", "cx"),
        ("gn2", "nat1st2nd", "n gz2"),
        ("hn2", "nat1st2nd", "n hz2"),
        ("gfn", "natfn", "n gn2 b"),
        ("hfn", "natfn", "n hn2 b"),
        ("ef0", "eqfnfv", "",
         "|- ( ( g Fn B /\\ h Fn B ) -> "
         "( g = h <-> A. x e. B ( g ` x ) = ( h ` x ) ) )"),
        ("ef", "syl2anc", "gfn hfn ef0"),
        ("gh", "mpbird", "al ef"),
        ("ex", "ex", "gh"),
        ("r2", "ralrimivva", "ex"),
        ("r1", "ralrimiva", "r2"),
        ("qed", "mpbir2and", "a r1 im"),
    ]
    mname = "mono" if mono else "epi"
    thm = dict(
        label="fucmon" if mono else "fucepi",
        lean=f"CategoryTheory.NatTrans.{mname}__of__{mname}__app",
        module=FC,
        text=f"A natural transformation whose components are all "
        f"{'monomorphisms' if mono else 'epimorphisms'} is "
        f"{'a monomorphism' if mono else 'an epimorphism'} in the functor "
        f"category.",
        hyps=[HQ, HB, HN, HF, HG, ("m", f"|- {lab} = ( {kind} ` D )"),
              ("p", f"|- P = ( {kind} ` Q )"),
              ("a", "|- ( ph -> A e. ( F N G ) )"),
              ("c", f"|- ( ( ph /\\ x e. B ) ->\n      ( A ` x ) e. "
               f"( {f1} {lab} {g1} ) )")],
        concl="|- ( ph -> A e. ( F P G ) )",
        steps=steps,
    )
    text = " ".join([h for _, h in thm["hyps"]] + [thm["concl"]]).split()
    names = [v for v in VARS if v in text]
    thm["dvlines"] = (["$d g h x z $."]
                      + [f"$d g h x z {v} $." for v in names])
    return thm


fucmon = monepi(True)
fucepi = monepi(False)


I1 = "( ( 1st ` I ) ` x )"
CC = "( comp ` C )"
CX = "( ph /\\ x e. ( Base ` C ) )"
RX, SX_ = "( R ` x )", "( S ` x )"
I2R = f"( ( x ( 2nd ` I ) x ) ` {RX} )"


def cco(g, f):
    """Returns the composite of two endomorphisms of ` I1 ` in ` C ` ."""
    return f"( {g} ( <. {I1} , {I1} >. {CC} {I1} ) {f} )"


natidcom = dict(
    label="natidcom", lean="CategoryTheory.NatTrans.id__comm", module=FC,
    text="Two natural transformations from the identity functor to itself "
    "commute.  Compare ~ nati .",
    hyps=[("q", "|- Q = ( C FuncCat C )"), ("n", "|- N = ( C Nat C )"),
          ("i", "|- I = ( idFunc ` C )"), ("o", "|- .xb = ( comp ` Q )"),
          ("r", "|- ( ph -> R e. ( I N I ) )"),
          ("s", "|- ( ph -> S e. ( I N I ) )")],
    concl="|- ( ph -> ( S ( <. I , I >. .xb I ) R ) = "
    "( R ( <. I , I >. .xb I ) S ) )",
    steps=[
        eqid("eB", "( Base ` C )"), eqid("eH", "( Hom ` C )"),
        eqid("eC", CC),
        ("rc0", "natrcl", "n",
         "|- ( R e. ( I N I ) -> "
         "( I e. ( C Func C ) /\\ I e. ( C Func C ) ) )"),
        ("rc", "syl", "r rc0"),
        ("ie", "simpld", "rc"),
        ("cc0", "funcrcl", "",
         "|- ( I e. ( C Func C ) -> ( C e. Cat /\\ C e. Cat ) )"),
        ("cc", "syl", "ie cc0"),
        ("cat", "simpld", "cc"),
        ("r2", "nat1st2nd", "n r"),
        ("s2", "nat1st2nd", "n s"),
        ("sr", "fuccocl", "q n o r s"),
        ("rs", "fuccocl", "q n o s r"),
        ("sr2", "nat1st2nd", "n sr"),
        ("rs2", "nat1st2nd", "n rs"),
        ("srf", "natfn", "n sr2 eB"),
        ("rsf", "natfn", "n rs2 eB"),
        ("xb", "simpr", "", f"|- ( {CX} -> x e. ( Base ` C ) )"),
        ("cat'", "adantr", "cat", f"|- ( {CX} -> C e. Cat )"),
        ("r'", "adantr", "r", f"|- ( {CX} -> R e. ( I N I ) )"),
        ("s'", "adantr", "s", f"|- ( {CX} -> S e. ( I N I ) )"),
        ("r2'", "adantr", "r2",
         f"|- ( {CX} -> R e. ( <. ( 1st ` I ) , ( 2nd ` I ) >. N "
         "<. ( 1st ` I ) , ( 2nd ` I ) >. ) )"),
        ("s2'", "adantr", "s2",
         f"|- ( {CX} -> S e. ( <. ( 1st ` I ) , ( 2nd ` I ) >. N "
         "<. ( 1st ` I ) , ( 2nd ` I ) >. ) )"),
        ("c1", "fuccoval", "q n eB eC o r' s' xb"),
        ("c2", "fuccoval", "q n eB eC o s' r' xb"),
        ("rx", "natcl", "n r2' eB eH xb"),
        ("i1", "idfu1", "i eB cat' xb"),
        ("hh", "oveq12d", "i1 i1",
         f"|- ( {CX} -> ( {I1} ( Hom ` C ) {I1} ) = "
         "( x ( Hom ` C ) x ) )"),
        ("rx2", "eleqtrd", "rx hh"),
        ("na", "nati", "n s2' eB eH eC xb xb rx2"),
        ("i2", "idfu2", "i eB cat' eH xb xb rx2"),
        ("e1", "oveq2d", "i2",
         f"|- ( {CX} -> {cco(SX_, I2R)} = {cco(SX_, RX)} )"),
        ("e2", "oveq1d", "i2",
         f"|- ( {CX} -> {cco(I2R, SX_)} = {cco(RX, SX_)} )"),
        ("e3", "eqtr3d", "e1 na"),
        ("e4", "eqtrd", "e3 e2"),
        ("e5", "eqtrd", "c1 e4"),
        ("e6", "eqtr4d", "e5 c2"),
        ("al", "ralrimiva", "e6"),
        ("ef0", "eqfnfv", "",
         "|- ( ( ( S ( <. I , I >. .xb I ) R ) Fn ( Base ` C ) /\\ "
         "( R ( <. I , I >. .xb I ) S ) Fn ( Base ` C ) ) -> "
         "( ( S ( <. I , I >. .xb I ) R ) = ( R ( <. I , I >. .xb I ) S ) "
         "<-> A. x e. ( Base ` C ) ( ( S ( <. I , I >. .xb I ) R ) ` x ) = "
         "( ( R ( <. I , I >. .xb I ) S ) ` x ) ) )"),
        ("ef", "syl2anc", "srf rsf ef0"),
        ("qed", "mpbird", "al ef"),
    ],
    dvlines=["$d x C $.", "$d x I $.", "$d x N $.", "$d x Q $.",
             "$d x R $.", "$d x S $.", "$d x .xb $.", "$d x ph $."],
)

for t in (fucinvi, fucinvnati1, fucisorcan, fucisolcan):
    dvx(t)

ALL = [fucinvi, fucinvcoid1, fucinvcoid2, fucinvnati1, fucinvnati2,
       natisonati1, natisonati2, natinv, fucisorcan, fucisolcan, fucinvfv,
       natiiso1, natiiso2,
       fucmon, fucepi, natidcom]
