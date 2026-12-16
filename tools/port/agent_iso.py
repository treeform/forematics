"""Isomorphisms in a category, from Mathlib."""
AUTHOR = "opus"
ISO = "Mathlib.CategoryTheory.Iso"

HB = ("b", "|- B = ( Base ` C )")
HH = ("h", "|- H = ( Hom ` C )")
HO = ("o", "|- .x. = ( comp ` C )")
HI = ("i", "|- I = ( Iso ` C )")
HN = ("n", "|- N = ( Inv ` C )")
H1 = ("1", "|- .1. = ( Id ` C )")
HM = ("m", "|- M = ( Mono ` C )")
HE = ("e", "|- E = ( Epi ` C )")
HC = ("c", "|- ( ph -> C e. Cat )")
HX = ("x", "|- ( ph -> X e. B )")
HY = ("y", "|- ( ph -> Y e. B )")
HZ = ("z", "|- ( ph -> Z e. B )")
HF = ("f", "|- ( ph -> F e. ( X I Y ) )")

FI = "( ( X N Y ) ` F )"
GI = "( ( Y N Z ) ` G )"


def co(g, x, y, z, f):
    """Returns the composite of ` f : x --> y ` and ` g : y --> z ` ."""
    return f"( {g} ( <. {x} , {y} >. .x. {z} ) {f} )"


GF = co("G", "X", "Y", "Z", "F")


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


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


def unit(n="n", one="1"):
    """Returns steps for ` F ` composed with its inverse on both sides."""
    return [
        ("oxyx", "oveqi", "o",
         "|- ( <. X , Y >. .x. X ) = ( <. X , Y >. ( comp ` C ) X )"),
        ("oyxy", "oveqi", "o",
         "|- ( <. Y , X >. .x. Y ) = ( <. Y , X >. ( comp ` C ) Y )"),
        ("lid", "invcoisoid", f"b i {n} c x y f {one} oxyx"),
        ("rid", "isocoinvid", f"b i {n} c x y f {one} oyxy"),
    ]


ISINV = (
    f"|- ( ph -> ( F ( X ( Inv ` C ) Y ) ( ( X ( Inv ` C ) Y ) ` F ) <-> "
    f"( F ( X ( Sect ` C ) Y ) ( ( X ( Inv ` C ) Y ) ` F ) /\\ "
    f"( ( X ( Inv ` C ) Y ) ` F ) ( Y ( Sect ` C ) X ) F ) ) )"
)
SECTS = [
    eqid("n", "( Inv ` C )"),
    eqid("s", "( Sect ` C )"),
    ("r", "invisoinvr", "b i n c x y f"),
    ("si", "isinv", "b n c x y s", ISINV),
    ("both", "mpbid", "r si"),
]

isomon = dict(
    label="isomon", lean="CategoryTheory.IsIso.mono__of__iso", module=ISO,
    text="An isomorphism is a monomorphism.  Compare ~ sectmon .",
    hyps=[HB, HM, HI, HC, HX, HY, HF],
    concl="|- ( ph -> F e. ( X M Y ) )",
    steps=SECTS + [
        ("l", "simpld", "both"),
        ("qed", "sectmon", "b m s c x y l"),
    ],
)

isoepi = dict(
    label="isoepi", lean="CategoryTheory.IsIso.epi__of__iso", module=ISO,
    text="An isomorphism is an epimorphism.  Compare ~ sectepi .",
    hyps=[HB, HE, HI, HC, HX, HY, HF],
    concl="|- ( ph -> F e. ( X E Y ) )",
    steps=SECTS + [
        ("l", "simprd", "both"),
        ("qed", "sectepi", "b e s c y x l"),
    ],
)

isorcan = dict(
    label="isorcan", lean="CategoryTheory.Iso.cancel__iso__hom__left",
    module=ISO,
    text="An isomorphism can be cancelled on the right of a composite.  "
    "Compare ~ rcaninv and ~ epii .",
    hyps=[HB, HH, HO, HI, HC, HX, HY, HZ, HF,
          ("g", "|- ( ph -> G e. ( Y H Z ) )"),
          ("k", "|- ( ph -> K e. ( Y H Z ) )")],
    concl=f"|- ( ph -> ( {GF} = {co('K', 'X', 'Y', 'Z', 'F')} <-> "
    "G = K ) )",
    steps=[
        eqid("e", "( Epi ` C )"),
        ("ep", "isoepi", "b e i c x y f"),
        ("qed", "epii", "b h o e c x y z ep g k"),
    ],
)

isolcan = dict(
    label="isolcan", lean="CategoryTheory.Iso.cancel__iso__hom__right",
    module=ISO,
    text="An isomorphism can be cancelled on the left of a composite.  "
    "Compare ~ moni .",
    hyps=[HB, HH, HO, HI, HC, HX, HY, HZ,
          ("f", "|- ( ph -> F e. ( X H Y ) )"),
          ("k", "|- ( ph -> K e. ( X H Y ) )"),
          ("g", "|- ( ph -> G e. ( Y I Z ) )")],
    concl=f"|- ( ph -> ( {GF} = {co('G', 'X', 'Y', 'Z', 'K')} <-> "
    "F = K ) )",
    steps=[
        eqid("m", "( Mono ` C )"),
        ("mo", "isomon", "b m i c y z g"),
        ("qed", "moni", "b h o m c y z x mo f k"),
    ],
)

isoinveq1 = dict(
    label="isoinveq1", lean="CategoryTheory.hom__comp__eq__id", module=ISO,
    text="A morphism ` G ` with ` G o. F ` the identity is the inverse of "
    "the isomorphism ` F ` .  Compare ~ invcoisoid .",
    hyps=[HB, HH, HO, HI, HN, H1, HC, HX, HY, HF,
          ("g", "|- ( ph -> G e. ( Y H X ) )")],
    concl=f"|- ( ph -> ( {co('G', 'X', 'Y', 'X', 'F')} = ( .1. ` X ) <-> "
    f"G = {FI} ) )",
    steps=inverse() + unit() + [
        ("eq", "eqeq2d", "lid",
         f"|- ( ph -> ( {co('G', 'X', 'Y', 'X', 'F')} = "
         f"{co(FI, 'X', 'Y', 'X', 'F')} <-> "
         f"{co('G', 'X', 'Y', 'X', 'F')} = ( .1. ` X ) ) )"),
        ("ca", "isorcan", "b h o i c x y x f g fivh"),
        ("qed", "bitr3d", "eq ca"),
    ],
)

isoinveq2 = dict(
    label="isoinveq2", lean="CategoryTheory.comp__hom__eq__id", module=ISO,
    text="A morphism ` G ` with ` F o. G ` the identity is the inverse of "
    "the isomorphism ` F ` .  Compare ~ isocoinvid .",
    hyps=[HB, HH, HO, HI, HN, H1, HC, HX, HY, HF,
          ("g", "|- ( ph -> G e. ( Y H X ) )")],
    concl=f"|- ( ph -> ( {co('F', 'Y', 'X', 'Y', 'G')} = ( .1. ` Y ) <-> "
    f"G = {FI} ) )",
    steps=inverse() + unit() + [
        ("eq", "eqeq2d", "rid",
         f"|- ( ph -> ( {co('F', 'Y', 'X', 'Y', 'G')} = "
         f"{co('F', 'Y', 'X', 'Y', FI)} <-> "
         f"{co('F', 'Y', 'X', 'Y', 'G')} = ( .1. ` Y ) ) )"),
        ("ca", "isolcan", "b h o i c y x y g fivh f"),
        ("qed", "bitr3d", "eq ca"),
    ],
)

FII = f"( ( Y N X ) ` {FI} )"
isoinvcoid1 = dict(
    label="isoinvcoid1", lean="CategoryTheory.inv__comp__eq__id", module=ISO,
    text="Composing a morphism ` G ` with the inverse of the isomorphism "
    "` F ` gives the identity iff ` G = F ` .  Compare ~ isoinveq1 .",
    hyps=[HB, HH, HO, HI, HN, H1, HC, HX, HY, HF,
          ("g", "|- ( ph -> G e. ( X H Y ) )")],
    concl=f"|- ( ph -> ( {co('G', 'Y', 'X', 'Y', FI)} = ( .1. ` Y ) <-> "
    "G = F ) )",
    steps=[
        ("fi", "invf", "b n c x y i"),
        ("fiv", "ffvelcdmd", "fi f"),
        ("a", "isoinveq1", "b h o i n 1 c y x fiv g"),
        ("ii", "invinv", "b n c x y i f"),
        ("eq", "eqeq2d", "ii", f"|- ( ph -> ( G = {FII} <-> G = F ) )"),
        ("qed", "bitrd", "a eq"),
    ],
)

isoinvcoid2 = dict(
    label="isoinvcoid2", lean="CategoryTheory.comp__inv__eq__id", module=ISO,
    text="Composing the inverse of the isomorphism ` F ` with a morphism "
    "` G ` gives the identity iff ` G = F ` .  Compare ~ isoinveq2 .",
    hyps=[HB, HH, HO, HI, HN, H1, HC, HX, HY, HF,
          ("g", "|- ( ph -> G e. ( X H Y ) )")],
    concl=f"|- ( ph -> ( {co(FI, 'X', 'Y', 'X', 'G')} = ( .1. ` X ) <-> "
    "G = F ) )",
    steps=[
        ("fi", "invf", "b n c x y i"),
        ("fiv", "ffvelcdmd", "fi f"),
        ("a", "isoinveq2", "b h o i n 1 c y x fiv g"),
        ("ii", "invinv", "b n c x y i f"),
        ("eq", "eqeq2d", "ii", f"|- ( ph -> ( G = {FII} <-> G = F ) )"),
        ("qed", "bitrd", "a eq"),
    ],
)

GFI = co("G", "Y", "X", "Z", FI)
isoinvcoeq = dict(
    label="isoinvcoeq", lean="CategoryTheory.IsIso.inv__comp__eq",
    module=ISO,
    text="Move the inverse of an isomorphism ` F ` across an equation, "
    "where it is composed on the right.",
    hyps=[HB, HH, HO, HI, HN, HC, HX, HY, HZ, HF,
          ("g", "|- ( ph -> G e. ( X H Z ) )"),
          ("k", "|- ( ph -> K e. ( Y H Z ) )")],
    concl=f"|- ( ph -> ( {GFI} = K <-> "
    f"G = {co('K', 'X', 'Y', 'Z', 'F')} ) )",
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
        ("a", "3eqtrd", "as a2 a3"),
        ("gfi", "catcocl", "b h o c y x z fivh g"),
        ("ca", "isorcan", "b h o i c x y z f gfi k"),
        ("eq", "eqeq1d", "a",
         f"|- ( ph -> ( {co(GFI, 'X', 'Y', 'Z', 'F')} = "
         f"{co('K', 'X', 'Y', 'Z', 'F')} <-> "
         f"G = {co('K', 'X', 'Y', 'Z', 'F')} ) )"),
        ("qed", "bitr3d", "ca eq"),
    ],
)

FIG = co(FI, "Z", "Y", "X", "G")
isocoinveq = dict(
    label="isocoinveq", lean="CategoryTheory.IsIso.comp__inv__eq",
    module=ISO,
    text="Move the inverse of an isomorphism ` F ` across an equation, "
    "where it is composed on the left.",
    hyps=[HB, HH, HO, HI, HN, HC, HX, HY, HZ, HF,
          ("g", "|- ( ph -> G e. ( Z H Y ) )"),
          ("k", "|- ( ph -> K e. ( Z H X ) )")],
    concl=f"|- ( ph -> ( {FIG} = K <-> "
    f"G = {co('F', 'Z', 'X', 'Y', 'K')} ) )",
    steps=inverse() + [
        eqid("1", "( Id ` C )"),
        ("oyxy", "oveqi", "o",
         "|- ( <. Y , X >. .x. Y ) = ( <. Y , X >. ( comp ` C ) Y )"),
        ("rid", "isocoinvid", "b i n c x y f 1 oyxy"),
        ("as", "catass", "b h o c z y x g fivh y fh"),
        ("a2", "oveq1d", "rid",
         f"|- ( ph -> ( {co('F', 'Y', 'X', 'Y', FI)} ( <. Z , Y >. .x. Y ) "
         f"G ) = ( ( ( Id ` C ) ` Y ) ( <. Z , Y >. .x. Y ) G ) )"),
        ("a3", "catlid", "b h 1 c z o y g"),
        ("a4", "eqtrd", "a2 a3"),
        ("a", "eqtr3d", "as a4"),
        ("fig", "catcocl", "b h o c z y x g fivh"),
        ("ca", "isolcan", "b h o i c z x y fig k f"),
        ("eq", "eqeq1d", "a",
         f"|- ( ph -> ( {co('F', 'Z', 'X', 'Y', FIG)} = "
         f"{co('F', 'Z', 'X', 'Y', 'K')} <-> "
         f"G = {co('F', 'Z', 'X', 'Y', 'K')} ) )"),
        ("qed", "bitr3d", "ca eq"),
    ],
)

GFFI = co(GF, "Y", "X", "Z", FI)
isocoiso1 = dict(
    label="isocoiso1", lean="CategoryTheory.IsIso.of__isIso__comp__left",
    module=ISO,
    text="If ` F ` and ` G o. F ` are isomorphisms, then so is ` G ` .",
    hyps=[HB, HH, HO, HI, HC, HX, HY, HZ, HF,
          ("g", "|- ( ph -> G e. ( Y H Z ) )"),
          ("gf", f"|- ( ph -> {GF} e. ( X I Z ) )")],
    concl="|- ( ph -> G e. ( Y I Z ) )",
    steps=[eqid("n", "( Inv ` C )")] + inverse() + [
        eqid("1", "( Id ` C )"),
        ("oyxy", "oveqi", "o",
         "|- ( <. Y , X >. .x. Y ) = ( <. Y , X >. ( comp ` C ) Y )"),
        ("rid", "isocoinvid", "b i n c x y f 1 oyxy"),
        ("as", "catass", "b h o c y x y fivh fh z g"),
        ("a2", "oveq2d", "rid",
         "|- ( ph -> ( G ( <. Y , Y >. .x. Z ) "
         f"{co('F', 'Y', 'X', 'Y', '( ( X ( Inv ` C ) Y ) ` F )')} ) = "
         "( G ( <. Y , Y >. .x. Z ) ( ( Id ` C ) ` Y ) ) )"),
        ("a3", "catrid", "b h 1 c y o z g"),
        ("a", "3eqtrd", "as a2 a3"),
        ("cl", "isoco", "b o i c y x z fiv gf"),
        ("qed", "eqeltrrd", "a cl"),
    ],
)

isocoiso2 = dict(
    label="isocoiso2", lean="CategoryTheory.IsIso.of__isIso__comp__right",
    module=ISO,
    text="If ` G ` and ` G o. F ` are isomorphisms, then so is ` F ` .",
    hyps=[HB, HH, HO, HI, HC, HX, HY, HZ,
          ("f", "|- ( ph -> F e. ( X H Y ) )"),
          ("g", "|- ( ph -> G e. ( Y I Z ) )"),
          ("gf", f"|- ( ph -> {GF} e. ( X I Z ) )")],
    concl="|- ( ph -> F e. ( X I Y ) )",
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
         "|- ( ph -> ( ( ( ( Y ( Inv ` C ) Z ) ` G ) ( <. Y , Z >. .x. Y ) "
         "G ) ( <. X , Y >. .x. Y ) F ) = "
         "( ( ( Id ` C ) ` Y ) ( <. X , Y >. .x. Y ) F ) )"),
        ("a3", "catlid", "b h 1 c x o y f"),
        ("a4", "eqtrd", "a2 a3"),
        ("a", "eqtr3d", "as a4"),
        ("cl", "isoco", "b o i c x z y gf giv"),
        ("qed", "eqeltrrd", "a cl"),
    ],
)

CA = f"( ph /\\ {GF} e. ( X I Z ) )"
CB = "( ph /\\ G e. ( Y I Z ) )"
isocoisob1 = dict(
    label="isocoisob1", lean="CategoryTheory.isIso__comp__left__iff",
    module=ISO,
    text="If ` F ` is an isomorphism, then ` G o. F ` is an isomorphism iff "
    "` G ` is.  Compare ~ isoco and ~ isocoiso1 .",
    hyps=[HB, HH, HO, HI, HC, HX, HY, HZ, HF,
          ("g", "|- ( ph -> G e. ( Y H Z ) )")],
    concl=f"|- ( ph -> ( {GF} e. ( X I Z ) <-> G e. ( Y I Z ) ) )",
    steps=[
        ("a0", "simpr", "", f"|- ( {CA} -> {GF} e. ( X I Z ) )"),
    ] + [
        (f"{n}'", "adantr", n, f"|- ( {CA} -> {s} )")
        for n, s in [("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
                     ("z", "Z e. B"), ("f", "F e. ( X I Y )"),
                     ("g", "G e. ( Y H Z )")]
    ] + [
        ("l", "isocoiso1", "b h o i c' x' y' z' f' g' a0"),
        ("l1", "ex", "l"),
        ("b0", "simpr", "", f"|- ( {CB} -> G e. ( Y I Z ) )"),
    ] + [
        (f"{n}\"", "adantr", n, f"|- ( {CB} -> {s} )")
        for n, s in [("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
                     ("z", "Z e. B"), ("f", "F e. ( X I Y )")]
    ] + [
        ("r", "isoco", "b o i c\" x\" y\" z\" f\" b0"),
        ("r1", "ex", "r"),
        ("qed", "impbid", "l1 r1"),
    ],
)

CD = "( ph /\\ F e. ( X I Y ) )"
isocoisob2 = dict(
    label="isocoisob2", lean="CategoryTheory.isIso__comp__right__iff",
    module=ISO,
    text="If ` G ` is an isomorphism, then ` G o. F ` is an isomorphism iff "
    "` F ` is.  Compare ~ isoco and ~ isocoiso2 .",
    hyps=[HB, HH, HO, HI, HC, HX, HY, HZ,
          ("f", "|- ( ph -> F e. ( X H Y ) )"),
          ("g", "|- ( ph -> G e. ( Y I Z ) )")],
    concl=f"|- ( ph -> ( {GF} e. ( X I Z ) <-> F e. ( X I Y ) ) )",
    steps=[
        ("a0", "simpr", "", f"|- ( {CA} -> {GF} e. ( X I Z ) )"),
    ] + [
        (f"{n}'", "adantr", n, f"|- ( {CA} -> {s} )")
        for n, s in [("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
                     ("z", "Z e. B"), ("f", "F e. ( X H Y )"),
                     ("g", "G e. ( Y I Z )")]
    ] + [
        ("l", "isocoiso2", "b h o i c' x' y' z' f' g' a0"),
        ("l1", "ex", "l"),
        ("b0", "simpr", "", f"|- ( {CD} -> F e. ( X I Y ) )"),
    ] + [
        (f"{n}\"", "adantr", n, f"|- ( {CD} -> {s} )")
        for n, s in [("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
                     ("z", "Z e. B"), ("g", "G e. ( Y I Z )")]
    ] + [
        ("r", "isoco", "b o i c\" x\" y\" z\" b0 g\""),
        ("r1", "ex", "r"),
        ("qed", "impbid", "l1 r1"),
    ],
)

invcofv = dict(
    label="invcofv", lean="CategoryTheory.IsIso.inv__comp", module=ISO,
    text="The inverse of a composite of isomorphisms is the composite of the "
    "inverses in the opposite order.  Function value form of ~ invco .",
    hyps=[HB, HO, HI, HN, HC, HX, HY, HZ, HF,
          ("g", "|- ( ph -> G e. ( Y I Z ) )")],
    concl=f"|- ( ph -> ( ( X N Z ) ` {GF} ) = {co(FI, 'Z', 'Y', 'X', GI)} )",
    steps=[
        ("fu", "invfun", "b n c x z"),
        ("r", "invco", "b n c x y i f o z g"),
        ("fv", "funbrfv", "",
         f"|- ( Fun ( X N Z ) -> ( {GF} ( X N Z ) "
         f"{co(FI, 'Z', 'Y', 'X', GI)} -> ( ( X N Z ) ` {GF} ) = "
         f"{co(FI, 'Z', 'Y', 'X', GI)} ) )"),
        ("qed", "sylc", "fu r fv"),
    ],
)

invfveq = dict(
    label="invfveq", lean="CategoryTheory.IsIso.inv__eq__inv", module=ISO,
    text="Two isomorphisms are equal iff their inverses are equal.",
    hyps=[HB, HI, HN, HC, HX, HY, HF,
          ("g", "|- ( ph -> G e. ( X I Y ) )")],
    concl=f"|- ( ph -> ( {FI} = ( ( X N Y ) ` G ) <-> F = G ) )",
    steps=[
        ("fo", "invf1o", "b n c x y i"),
        ("f1", "f1of1", "", "|- ( ( X N Y ) : ( X I Y ) -1-1-onto-> "
         "( Y I X ) -> ( X N Y ) : ( X I Y ) -1-1-> ( Y I X ) )"),
        ("f2", "syl", "fo f1"),
        ("eq", "f1fveq", "",
         "|- ( ( ( X N Y ) : ( X I Y ) -1-1-> ( Y I X ) /\\ "
         "( F e. ( X I Y ) /\\ G e. ( X I Y ) ) ) -> "
         f"( {FI} = ( ( X N Y ) ` G ) <-> F = G ) )"),
        ("qed", "syl12anc", "f2 f g eq"),
    ],
)

ALL = [
    isomon, isoepi, isorcan, isolcan, isoinveq1, isoinveq2, isoinvcoid1,
    isoinvcoid2, isoinvcoeq, isocoinveq, isocoiso1, isocoiso2, isocoisob1,
    isocoisob2, invcofv, invfveq,
]
