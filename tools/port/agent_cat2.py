"""Isomorphisms in a category, second pass, from Mathlib."""
AUTHOR = "opus"
ISO = "Mathlib.CategoryTheory.Iso"
EM = "Mathlib.CategoryTheory.EpiMono"

HB = ("b", "|- B = ( Base ` C )")
HH = ("h", "|- H = ( Hom ` C )")
HO = ("o", "|- .x. = ( comp ` C )")
HI = ("i", "|- I = ( Iso ` C )")
HN = ("n", "|- N = ( Inv ` C )")
H1 = ("1", "|- .1. = ( Id ` C )")
HM = ("m", "|- M = ( Mono ` C )")
HE = ("e", "|- E = ( Epi ` C )")
HC = ("c", "|- ( ph -> C e. Cat )")
HW = ("w", "|- ( ph -> W e. B )")
HX = ("x", "|- ( ph -> X e. B )")
HV = ("v", "|- ( ph -> V e. B )")
HY = ("y", "|- ( ph -> Y e. B )")
HZ = ("z", "|- ( ph -> Z e. B )")
HF = ("f", "|- ( ph -> F e. ( X I Y ) )")

FI = "( ( X N Y ) ` F )"


def co(g, x, y, z, f):
    """Returns the composite of ` f : x --> y ` and ` g : y --> z ` ."""
    return f"( {g} ( <. {x} , {y} >. .x. {z} ) {f} )"


GF = co("G", "X", "Y", "Z", "F")


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def lift(ctx, pairs):
    """Returns adantr steps that move hypotheses into a context."""
    return [
        (f"{n}'", "adantr", n, f"|- ( {ctx} -> {body} )")
        for n, body in pairs
    ]


def inverse(n="n"):
    """Returns steps for the inverse ` ( ( X N Y ) `` F ) ` of ` F ` ."""
    return [
        ("fi", "invf", f"b {n} c x y i"),
        ("fiv", "ffvelcdmd", "fi f"),
        ("ihxy", "isohom", "b h i c x y"),
        ("fh", "sseldd", "ihxy f"),
        ("ihyx", "isohom", "b h i c y x"),
        ("fivh", "sseldd", "ihyx fiv"),
    ]


invcoisoass = dict(
    label="invcoisoass", lean="CategoryTheory.IsIso.hom__inv__id__assoc",
    module=ISO,
    text="An isomorphism followed by its inverse cancels in front of "
    "another morphism.  Reassociated form of ~ invcoisoid .",
    hyps=[HB, HH, HO, HI, HN, HC, HX, HY, HZ, HF,
          ("g", "|- ( ph -> G e. ( X H Z ) )")],
    concl=f"|- ( ph -> {co(co('G', 'Y', 'X', 'Z', FI), 'X', 'Y', 'Z', 'F')}"
    " = G )",
    steps=inverse() + [
        eqid("1", "( Id ` C )"),
        ("oxyx", "oveqi", "o",
         "|- ( <. X , Y >. .x. X ) = ( <. X , Y >. ( comp ` C ) X )"),
        ("lid", "invcoisoid", "b i n c x y f 1 oxyx"),
        ("as", "catass", "b h o c x y x fh fivh z g"),
        ("a2", "oveq2d", "lid",
         f"|- ( ph -> ( G ( <. X , X >. .x. Z ) "
         f"{co(FI, 'X', 'Y', 'X', 'F')} ) = "
         f"( G ( <. X , X >. .x. Z ) ( ( Id ` C ) ` X ) ) )"),
        ("a3", "catrid", "b h 1 c x o z g"),
        ("qed", "3eqtrd", "as a2 a3"),
    ],
)

isocoinvass = dict(
    label="isocoinvass", lean="CategoryTheory.IsIso.inv__hom__id__assoc",
    module=ISO,
    text="The inverse of an isomorphism followed by the isomorphism cancels "
    "in front of another morphism.  Reassociated form of ~ isocoinvid .",
    hyps=[HB, HH, HO, HI, HN, HC, HX, HY, HZ, HF,
          ("g", "|- ( ph -> G e. ( Y H Z ) )")],
    concl=f"|- ( ph -> {co(GF, 'Y', 'X', 'Z', FI)} = G )",
    steps=inverse() + [
        eqid("1", "( Id ` C )"),
        ("oyxy", "oveqi", "o",
         "|- ( <. Y , X >. .x. Y ) = ( <. Y , X >. ( comp ` C ) Y )"),
        ("rid", "isocoinvid", "b i n c x y f 1 oyxy"),
        ("as", "catass", "b h o c y x y fivh fh z g"),
        ("a2", "oveq2d", "rid",
         f"|- ( ph -> ( G ( <. Y , Y >. .x. Z ) "
         f"{co('F', 'Y', 'X', 'Y', FI)} ) = "
         f"( G ( <. Y , Y >. .x. Z ) ( ( Id ` C ) ` Y ) ) )"),
        ("a3", "catrid", "b h 1 c y o z g"),
        ("qed", "3eqtrd", "as a2 a3"),
    ],
)

FIC = "( ( X ( Inv ` C ) Y ) ` F )"
isoinviso1 = dict(
    label="isoinviso1", lean="CategoryTheory.isIso__of__hom__comp__eq__id",
    module=ISO,
    text="A morphism ` G ` with ` G o. F ` the identity, for an isomorphism "
    "` F ` , is an isomorphism.  Compare ~ isoinveq1 .",
    hyps=[HB, HH, HO, HI, H1, HC, HX, HY, HF,
          ("g", "|- ( ph -> G e. ( Y H X ) )"),
          ("e", f"|- ( ph -> {co('G', 'X', 'Y', 'X', 'F')} = ( .1. ` X ) )")],
    concl="|- ( ph -> G e. ( Y I X ) )",
    steps=[
        eqid("n", "( Inv ` C )"),
        ("a", "isoinveq1", "b h o i n 1 c x y f g"),
        ("eq", "mpbid", "e a", f"|- ( ph -> G = {FIC} )"),
        ("fi", "invf", "b n c x y i"),
        ("fiv", "ffvelcdmd", "fi f"),
        ("qed", "eqeltrd", "eq fiv"),
    ],
)

isoinviso2 = dict(
    label="isoinviso2", lean="CategoryTheory.isIso__of__comp__hom__eq__id",
    module=ISO,
    text="A morphism ` G ` with ` F o. G ` the identity, for an isomorphism "
    "` F ` , is an isomorphism.  Compare ~ isoinveq2 .",
    hyps=[HB, HH, HO, HI, H1, HC, HX, HY, HF,
          ("g", "|- ( ph -> G e. ( Y H X ) )"),
          ("e", f"|- ( ph -> {co('F', 'Y', 'X', 'Y', 'G')} = ( .1. ` Y ) )")],
    concl="|- ( ph -> G e. ( Y I X ) )",
    steps=[
        eqid("n", "( Inv ` C )"),
        ("a", "isoinveq2", "b h o i n 1 c x y f g"),
        ("eq", "mpbid", "e a", f"|- ( ph -> G = {FIC} )"),
        ("fi", "invf", "b n c x y i"),
        ("fiv", "ffvelcdmd", "fi f"),
        ("qed", "eqeltrd", "eq fiv"),
    ],
)

GI = "( ( Y N X ) ` G )"
isoeqinv = dict(
    label="isoeqinv", lean="CategoryTheory.Iso.hom__eq__inv", module=ISO,
    text="An isomorphism ` F ` is the inverse of the isomorphism ` G ` iff "
    "` G ` is the inverse of ` F ` .",
    hyps=[HB, HI, HN, HC, HX, HY, HF,
          ("g", "|- ( ph -> G e. ( Y I X ) )")],
    concl=f"|- ( ph -> ( F = {GI} <-> G = {FI} ) )",
    steps=[
        ("gi", "invf", "b n c y x i"),
        ("giv", "ffvelcdmd", "gi g"),
        ("a", "invfveq", "b i n c x y f giv"),
        ("ii", "invinv", "b n c y x i g"),
        ("eq", "eqeq2d", "ii",
         f"|- ( ph -> ( {FI} = ( ( X N Y ) ` {GI} ) <-> {FI} = G ) )"),
        ("bi", "bitr3d", "a eq"),
        ("cm", "eqcom", "", f"|- ( {FI} = G <-> G = {FI} )"),
        ("qed", "bitrdi", "bi cm",
         f"|- ( ph -> ( F = {GI} <-> G = {FI} ) )"),
    ],
)

GIC = "( ( Y ( Inv ` C ) Z ) ` G )"
EA = f"( ph /\\ {GF} e. ( X E Z ) )"
EB = "( ph /\\ F e. ( X E Y ) )"
epicoisob = dict(
    label="epicoisob", lean="CategoryTheory.epi__comp__iff__of__isIso",
    module=EM,
    text="If ` G ` is an isomorphism, then ` G o. F ` is an epimorphism iff "
    "` F ` is.  Compare ~ epicob .",
    hyps=[HB, HH, HO, HI, HE, HC, HX, HY, HZ,
          ("f", "|- ( ph -> F e. ( X H Y ) )"),
          ("g", "|- ( ph -> G e. ( Y I Z ) )")],
    concl=f"|- ( ph -> ( {GF} e. ( X E Z ) <-> F e. ( X E Y ) ) )",
    steps=[
        eqid("n", "( Inv ` C )"),
        ("gi", "invf", "b n c y z i"),
        ("giv", "ffvelcdmd", "gi g"),
        ("ihyz", "isohom", "b h i c y z"),
        ("gh", "sseldd", "ihyz g"),
        ("ihzy", "isohom", "b h i c z y"),
        ("givh", "sseldd", "ihzy giv"),
        eqid("1", "( Id ` C )"),
        ("oyzy", "oveqi", "o",
         "|- ( <. Y , Z >. .x. Y ) = ( <. Y , Z >. ( comp ` C ) Y )"),
        ("lid", "invcoisoid", "b i n c y z g 1 oyzy"),
        ("as", "catass", "b h o c x y z f gh y givh"),
        ("a2", "oveq1d", "lid",
         f"|- ( ph -> ( {co(GIC, 'Y', 'Z', 'Y', 'G')} "
         "( <. X , Y >. .x. Y ) F ) = "
         "( ( ( Id ` C ) ` Y ) ( <. X , Y >. .x. Y ) F ) )"),
        ("a3", "catlid", "b h 1 c x o y f"),
        ("a4", "eqtrd", "a2 a3"),
        ("a", "eqtr3d", "as a4"),
        ("gie", "isoepi", "b e i c z y giv"),
        ("a0", "simpr", "", f"|- ( {EA} -> {GF} e. ( X E Z ) )"),
    ] + lift(EA, [("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
                  ("z", "Z e. B"), ("gie", f"{GIC} e. ( Z E Y )"),
                  ("a", f"{co(GIC, 'X', 'Z', 'Y', GF)} = F")]) + [
        ("l", "epico", "b h o e c' x' z' y' a0 gie'"),
        ("l0", "eqeltrrd", "a' l"),
        ("l1", "ex", "l0"),
        ("ge", "isoepi", "b e i c y z g"),
        ("b0", "simpr", "", f"|- ( {EB} -> F e. ( X E Y ) )"),
    ] + [
        (f"{n}\"", "adantr", n, f"|- ( {EB} -> {s} )")
        for n, s in [("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
                     ("z", "Z e. B"), ("ge", "G e. ( Y E Z )")]
    ] + [
        ("r", "epico", "b h o e c\" x\" y\" z\" b0 ge\""),
        ("r1", "ex", "r"),
        ("qed", "impbid", "l1 r1"),
    ],
)

FICC = "( ( X ( Inv ` C ) Y ) ` F )"
MA = f"( ph /\\ {GF} e. ( X M Z ) )"
MB = "( ph /\\ G e. ( Y M Z ) )"
moncoisob = dict(
    label="moncoisob", lean="CategoryTheory.mono__comp__iff__of__isIso",
    module=EM,
    text="If ` F ` is an isomorphism, then ` G o. F ` is a monomorphism iff "
    "` G ` is.  Compare ~ moncob .",
    hyps=[HB, HH, HO, HI, HM, HC, HX, HY, HZ, HF,
          ("g", "|- ( ph -> G e. ( Y H Z ) )")],
    concl=f"|- ( ph -> ( {GF} e. ( X M Z ) <-> G e. ( Y M Z ) ) )",
    steps=[
        eqid("n", "( Inv ` C )"),
        ("fi", "invf", "b n c x y i"),
        ("fiv", "ffvelcdmd", "fi f"),
        ("a", "isocoinvass", "b h o i n c x y z f g"),
        ("fim", "isomon", "b m i c y x fiv"),
        ("a0", "simpr", "", f"|- ( {MA} -> {GF} e. ( X M Z ) )"),
    ] + lift(MA, [("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
                  ("z", "Z e. B"), ("fim", f"{FICC} e. ( Y M X )"),
                  ("a", f"{co(GF, 'Y', 'X', 'Z', FICC)} = G")]) + [
        ("l", "monco", "b h o m c' y' x' z' fim' a0"),
        ("l0", "eqeltrrd", "a' l"),
        ("l1", "ex", "l0"),
        ("fm", "isomon", "b m i c x y f"),
        ("b0", "simpr", "", f"|- ( {MB} -> G e. ( Y M Z ) )"),
    ] + [
        (f"{n}\"", "adantr", n, f"|- ( {MB} -> {s} )")
        for n, s in [("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
                     ("z", "Z e. B"), ("fm", "F e. ( X M Y )")]
    ] + [
        ("r", "monco", "b h o m c\" x\" y\" z\" fm\" b0"),
        ("r1", "ex", "r"),
        ("qed", "impbid", "l1 r1"),
    ],
)

ASSOC_HYPS = [
    HB, HH, HO, HI, HC, HW, HX, HV, HY, HZ,
    ("f", "|- ( ph -> F e. ( W H X ) )"),
    ("g", "|- ( ph -> G e. ( X H Y ) )"),
    ("p", "|- ( ph -> P e. ( W H V ) )"),
    ("q", "|- ( ph -> Q e. ( V H Y ) )"),
]


def canass(k):
    """Returns the statement of cancelling ` k ` from two composites."""
    lhs = co(co(k, "X", "Y", "Z", "G"), "W", "X", "Z", "F")
    rhs = co(co(k, "V", "Y", "Z", "Q"), "W", "V", "Z", "P")
    gf = co("G", "W", "X", "Y", "F")
    qp = co("Q", "W", "V", "Y", "P")
    return f"|- ( ph -> ( {lhs} = {rhs} <-> {gf} = {qp} ) )"


isolcanass = dict(
    label="isolcanass", lean="CategoryTheory.Iso.cancel__iso__hom__right__assoc",
    module=ISO,
    text="An isomorphism can be cancelled on the left of two composites of "
    "three morphisms.  Compare ~ isolcan .",
    hyps=ASSOC_HYPS + [("k", "|- ( ph -> K e. ( Y I Z ) )")],
    concl=canass("K"),
    steps=[
        ("ih", "isohom", "b h i c y z"),
        ("kh", "sseldd", "ih k"),
        ("a1", "catass", "b h o c w x y f g z kh"),
        ("a2", "catass", "b h o c w v y p q z kh"),
        ("eq", "eqeq12d", "a1 a2"),
        ("gf", "catcocl", "b h o c w x y f g"),
        ("qp", "catcocl", "b h o c w v y p q"),
        ("ca", "isolcan", "b h o i c w y z gf qp k"),
        ("qed", "bitrd", "eq ca"),
    ],
)

invlcanass = dict(
    label="invlcanass", lean="CategoryTheory.Iso.cancel__iso__inv__right__assoc",
    module=ISO,
    text="The inverse of an isomorphism can be cancelled on the left of two "
    "composites of three morphisms.  Compare ~ isolcanass .",
    hyps=ASSOC_HYPS[:4] + [HN] + ASSOC_HYPS[4:]
    + [("k", "|- ( ph -> K e. ( Z I Y ) )")],
    concl=canass("( ( Z N Y ) ` K )"),
    steps=[
        ("ki", "invf", "b n c z y i"),
        ("kiv", "ffvelcdmd", "ki k"),
        ("qed", "isolcanass", "b h o i c w x v y z f g p q kiv"),
    ],
)

ALL = [
    invcoisoass, isocoinvass, isoinviso1, isoinviso2, isoeqinv, epicoisob,
    moncoisob, isolcanass, invlcanass,
]
