"""Ring homomorphism facts from Mathlib."""
AUTHOR = "opus"
RDEFS = "Mathlib.Algebra.Ring.Hom.Defs"
GZLEM = "Mathlib.Algebra.GroupWithZero.Units.Lemmas"
RH = "F e. ( R RingHom S )"
HO = ("o", "|- .1. = ( 1r ` R )")
HN = ("n", "|- N = ( 1r ` S )")
HZ = ("z", "|- Z = ( 0g ` S )")


def fx(a):
    """Returns the image of an expression under F."""
    return f"( F ` {a} )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


A2 = f"( {RH} /\\ A e. X )"
rhmneg = dict(
    label="rhmneg", lean="RingHom.map__neg", module=RDEFS,
    text="A ring homomorphism maps the negative of an element to the "
    "negative of its image.  Compare ~ ghminv .",
    hyps=[("x", "|- X = ( Base ` R )"), ("m", "|- M = ( invg ` R )"),
          ("n", "|- N = ( invg ` S )")],
    concl=f"|- ( {A2} -> {fx('( M ` A )')} = ( N ` {fx('A')} ) )",
    steps=[
        ("g", "rhmghm", "", f"|- ( {RH} -> F e. ( R GrpHom S ) )"),
        ("i", "ghminv", "x m n",
         f"|- ( ( F e. ( R GrpHom S ) /\\ A e. X ) -> "
         f"{fx('( M ` A )')} = ( N ` {fx('A')} ) )"),
        ("qed", "sylan", "g i"),
    ],
)

E3 = f"( {RH} /\\ N e. NN0 /\\ A e. X )"
MR = "( mulGrp ` R )"
MS = "( mulGrp ` S )"
rhmexp = dict(
    label="rhmexp", lean="RingHom.map__pow", module=RDEFS,
    text="A ring homomorphism maps a power of an element to the same power "
    "of its image.  Compare ~ mhmmulg .",
    hyps=[("x", "|- X = ( Base ` R )"),
          ("e", f"|- .^ = ( .g ` {MR} )"),
          ("f", f"|- E = ( .g ` {MS} )")],
    concl=f"|- ( {E3} -> {fx('( N .^ A )')} = ( N E {fx('A')} ) )",
    steps=[
        eqid("m", MR),
        eqid("n", MS),
        ("h", "rhmmhm", "m n", f"|- ( {RH} -> F e. ( {MR} MndHom {MS} ) )"),
        ("b", "mgpbas", "m x", f"|- X = ( Base ` {MR} )"),
        ("i", "mhmmulg", "b e f",
         f"|- ( ( F e. ( {MR} MndHom {MS} ) /\\ N e. NN0 /\\ A e. X ) -> "
         f"{fx('( N .^ A )')} = ( N E {fx('A')} ) )"),
        ("qed", "syl3an1", "h i"),
    ],
)

NZ = f"( {RH} /\\ S e. NzRing )"
rhm1ne0 = dict(
    label="rhm1ne0", lean="RingHom.map__one__ne__zero", module=RDEFS,
    text="A ring homomorphism into a nonzero ring does not map one to "
    "zero.",
    hyps=[HO, HZ],
    concl=f"|- ( {NZ} -> {fx('.1.')} =/= Z )",
    steps=[
        eqid("n", "( 1r ` S )"),
        ("ai", "rhm1", "o n", f"|- ( {RH} -> {fx('.1.')} = ( 1r ` S ) )"),
        ("a", "adantr", "ai", f"|- ( {NZ} -> {fx('.1.')} = ( 1r ` S ) )"),
        ("bi", "nzrnz", "n z", "|- ( S e. NzRing -> ( 1r ` S ) =/= Z )"),
        ("b", "adantl", "bi", f"|- ( {NZ} -> ( 1r ` S ) =/= Z )"),
        ("qed", "eqnetrd", "a b"),
    ],
)

rhm01eqbi = dict(
    label="rhm01eqbi", lean="RingHom.codomain__trivial__iff__map__one__eq__zero",
    module=RDEFS,
    text="The codomain of a ring homomorphism is the zero ring, that is its "
    "zero equals its one, iff the homomorphism maps one to zero.",
    hyps=[HO, HN, HZ],
    concl=f"|- ( {RH} -> ( Z = N <-> {fx('.1.')} = Z ) )",
    steps=[
        ("a", "rhm1", "o n", f"|- ( {RH} -> {fx('.1.')} = N )"),
        ("b", "eqeq1d", "a",
         f"|- ( {RH} -> ( {fx('.1.')} = Z <-> N = Z ) )"),
        ("c", "eqcom", "", "|- ( Z = N <-> N = Z )"),
        ("qed", "bitr4id", "c b"),
    ],
)

FXZ = f"{fx('x')} = Z"
P2 = f"( {RH} /\\ Z = N )"
C2 = f"( {P2} /\\ x e. B )"
BS = "( Base ` S )"
rhm01eqall = dict(
    label="rhm01eqall", lean="RingHom.codomain__trivial__iff__range__trivial",
    module=RDEFS,
    text="The codomain of a ring homomorphism is the zero ring iff the "
    "homomorphism maps every element to zero.",
    dvlines=[f"$d x {v} $."
             for v in ("B", "F", "N", "R", "S", "Z", ".1.")],
    hyps=[("b", "|- B = ( Base ` R )"), HO, HN, HZ],
    concl=f"|- ( {RH} -> ( Z = N <-> A. x e. B {FXZ} ) )",
    steps=[
        eqid("c", BS),
        ("sr", "rhmrcl2", "", f"|- ( {RH} -> S e. Ring )"),
        ("p1", "adantr", "sr", f"|- ( {P2} -> S e. Ring )"),
        ("p2a", "simpr", "", f"|- ( {P2} -> Z = N )"),
        ("p2", "eqcomd", "p2a"),
        ("p3", "0ring01eqbi2", "c z n",
         f"|- ( S e. Ring -> ( {BS} = {{ Z }} <-> N = Z ) )"),
        ("p4", "syl", "p1 p3"),
        ("p5", "mpbird", "p2 p4"),
        ("q1", "rhmf", "b c", f"|- ( {RH} -> F : B --> {BS} )"),
        ("q1a", "adantr", "q1", f"|- ( {P2} -> F : B --> {BS} )"),
        ("q2", "ffvelcdmda", "q1a", f"|- ( {C2} -> {fx('x')} e. {BS} )"),
        ("q3", "adantr", "p5", f"|- ( {C2} -> {BS} = {{ Z }} )"),
        ("q4", "eleqtrd", "q2 q3"),
        ("q5i", "elsni", "", f"|- ( {fx('x')} e. {{ Z }} -> {FXZ} )"),
        ("q5", "syl", "q4 q5i"),
        ("q6", "ralrimiva", "q5"),
        ("fw", "ex", "q6"),
        ("rr", "rhmrcl1", "", f"|- ( {RH} -> R e. Ring )"),
        ("r1i", "ringidcl", "b o", "|- ( R e. Ring -> .1. e. B )"),
        ("r1", "syl", "rr r1i"),
        ("sbi", "fveqeq2", "",
         f"|- ( x = .1. -> ( {FXZ} <-> {fx('.1.')} = Z ) )"),
        ("r2i", "rspcv", "sbi",
         f"|- ( .1. e. B -> ( A. x e. B {FXZ} -> {fx('.1.')} = Z ) )"),
        ("r2", "syl", "r1 r2i"),
        ("r3i", "rhm01eqbi", "o n z",
         f"|- ( {RH} -> ( Z = N <-> {fx('.1.')} = Z ) )"),
        ("r3", "biimprd", "r3i"),
        ("bw", "syld", "r2 r3"),
        ("qed", "impbid", "fw bw"),
    ],
)

ONE = "( 1r ` R )"
ZER = "( 0g ` R )"
rhmnzr = dict(
    label="rhmnzr", lean="RingHom.domain__nontrivial", module=RDEFS,
    text="The domain of a ring homomorphism into a nonzero ring is a nonzero "
    "ring.  Compare ~ nrhmzr .",
    hyps=[],
    concl=f"|- ( {NZ} -> R e. NzRing )",
    steps=[
        eqid("o", ONE),
        eqid("y", ZER),
        eqid("z", "( 0g ` S )"),
        ("a", "rhm1ne0", "o z", f"|- ( {NZ} -> {fx(ONE)} =/= ( 0g ` S ) )"),
        ("bi", "rhm0", "y z", f"|- ( {RH} -> {fx(ZER)} = ( 0g ` S ) )"),
        ("b", "adantr", "bi", f"|- ( {NZ} -> {fx(ZER)} = ( 0g ` S ) )"),
        ("c", "neeqtrrd", "a b"),
        ("di", "fveq2", "", f"|- ( {ONE} = {ZER} -> {fx(ONE)} = {fx(ZER)} )"),
        ("d", "necon3i", "di"),
        ("e", "syl", "c d"),
        ("fi", "rhmrcl1", "", f"|- ( {RH} -> R e. Ring )"),
        ("f", "adantr", "fi", f"|- ( {NZ} -> R e. Ring )"),
        ("g", "isnzr", "o y",
         f"|- ( R e. NzRing <-> ( R e. Ring /\\ {ONE} =/= {ZER} ) )"),
        ("qed", "sylanbrc", "f e g"),
    ],
)

D3 = f"( {RH} /\\ A e. X /\\ B e. U )"
TR = "( .r ` R )"
TS = "( .r ` S )"
IR = "( invr ` R )"
IS = "( invr ` S )"
IB = f"( {IR} ` B )"
rhmdvr = dict(
    label="rhmdvr", lean="map__div<HTML>&#8320;</HTML>", module=GZLEM,
    text="A ring homomorphism maps a quotient by a unit to the quotient of "
    "the images.  Mathlib states it for groups with zero; here the divisor "
    "is any unit of a ring.  Compare ~ rhmunitinv .",
    hyps=[("x", "|- X = ( Base ` R )"), ("u", "|- U = ( Unit ` R )"),
          ("d", "|- ./ = ( /r ` R )"), ("e", "|- E = ( /r ` S )")],
    concl=f"|- ( {D3} -> {fx('( A ./ B )')} = "
    f"( {fx('A')} E {fx('B')} ) )",
    steps=[
        eqid("t", TR),
        eqid("t2", TS),
        eqid("i", IR),
        eqid("j", IS),
        eqid("c", BS),
        eqid("v", "( Unit ` S )"),
        ("f", "simp1", "", f"|- ( {D3} -> {RH} )"),
        ("a", "simp2", "", f"|- ( {D3} -> A e. X )"),
        ("b", "simp3", "", f"|- ( {D3} -> B e. U )"),
        ("e1i", "dvrval", "x t u i d",
         f"|- ( ( A e. X /\\ B e. U ) -> ( A ./ B ) = ( A {TR} {IB} ) )"),
        ("e1", "syl2anc", "a b e1i"),
        ("f1", "fveq2d", "e1",
         f"|- ( {D3} -> {fx('( A ./ B )')} = {fx(f'( A {TR} {IB} )')} )"),
        ("rri", "rhmrcl1", "", f"|- ( {RH} -> R e. Ring )"),
        ("rr", "syl", "f rri"),
        ("ibi", "ringinvcl", "u i x",
         f"|- ( ( R e. Ring /\\ B e. U ) -> {IB} e. X )"),
        ("ib", "syl2anc", "rr b ibi"),
        ("mi", "rhmmul", "x t t2",
         f"|- ( ( {RH} /\\ A e. X /\\ {IB} e. X ) -> "
         f"{fx(f'( A {TR} {IB} )')} = ( {fx('A')} {TS} {fx(IB)} ) )"),
        ("m", "syl3anc", "f a ib mi"),
        ("bu", "eleqtrdi", "b u", f"|- ( {D3} -> B e. ( Unit ` R ) )"),
        ("uii", "rhmunitinv", "",
         f"|- ( ( {RH} /\\ B e. ( Unit ` R ) ) -> "
         f"{fx(IB)} = ( {IS} ` {fx('B')} ) )"),
        ("ui", "syl2anc", "f bu uii"),
        ("o", "oveq2d", "ui",
         f"|- ( {D3} -> ( {fx('A')} {TS} {fx(IB)} ) = "
         f"( {fx('A')} {TS} ( {IS} ` {fx('B')} ) ) )"),
        ("l", "3eqtrd", "f1 m o"),
        ("ffi", "rhmf", "x c", f"|- ( {RH} -> F : X --> {BS} )"),
        ("ff", "syl", "f ffi"),
        ("fa", "ffvelcdmd", "ff a"),
        ("fbi", "elrhmunit", "",
         f"|- ( ( {RH} /\\ B e. ( Unit ` R ) ) -> "
         f"{fx('B')} e. ( Unit ` S ) )"),
        ("fb", "syl2anc", "f bu fbi"),
        ("r2i", "dvrval", "c t2 v j e",
         f"|- ( ( {fx('A')} e. {BS} /\\ {fx('B')} e. ( Unit ` S ) ) -> "
         f"( {fx('A')} E {fx('B')} ) = "
         f"( {fx('A')} {TS} ( {IS} ` {fx('B')} ) ) )"),
        ("r2", "syl2anc", "fa fb r2i"),
        ("qed", "eqtr4d", "l r2"),
    ],
)

ALL = [rhmneg, rhmexp, rhm1ne0, rhm01eqbi, rhm01eqall, rhmnzr, rhmdvr]
