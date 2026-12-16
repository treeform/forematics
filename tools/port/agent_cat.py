"""Monomorphisms and epimorphisms in a category, from Mathlib."""
AUTHOR = "opus"
CB = "Mathlib.CategoryTheory.Category.Basic"
EM = "Mathlib.CategoryTheory.EpiMono"

HB = ("b", "|- B = ( Base ` C )")
HH = ("h", "|- H = ( Hom ` C )")
HO = ("o", "|- .x. = ( comp ` C )")
HI = ("i", "|- .1. = ( Id ` C )")
HM = ("m", "|- M = ( Mono ` C )")
HE = ("e", "|- E = ( Epi ` C )")
HC = ("c", "|- ( ph -> C e. Cat )")
HX = ("x", "|- ( ph -> X e. B )")
HY = ("y", "|- ( ph -> Y e. B )")
HZ = ("z", "|- ( ph -> Z e. B )")
HW = ("w", "|- ( ph -> W e. B )")

# Context with the bound variables of ~ ismon2 and ~ isepi2 .
MCTX = "( ph /\\ ( z e. B /\\ g e. ( z H X ) /\\ h e. ( z H X ) ) )"
ECTX = "( ph /\\ ( z e. B /\\ g e. ( Y H z ) /\\ h e. ( Y H z ) ) )"
ECTXZ = "( ph /\\ ( z e. B /\\ g e. ( Z H z ) /\\ h e. ( Z H z ) ) )"


def co(g, x, y, z, f):
    """Returns the composite of ` f : x --> y ` and ` g : y --> z ` ."""
    return f"( {g} ( <. {x} , {y} >. .x. {z} ) {f} )"


def lift(ctx, pairs):
    """Returns adantr steps that move hypotheses into a context."""
    return [
        (f"{n}'", "adantr", n, f"|- ( {ctx} -> {body} )")
        for n, body in pairs
    ]


def bound(ctx, hom):
    """Returns the steps for the three bound variable conditions."""
    return [
        ("zb", "simpr1", "", f"|- ( {ctx} -> z e. B )"),
        ("gb", "simpr2", "", f"|- ( {ctx} -> g e. {hom} )"),
        ("hb", "simpr3", "", f"|- ( {ctx} -> h e. {hom} )"),
    ]


def dvs(*names):
    """Returns distinct variable lines for the bound variables."""
    return [f"$d g h z {v} $." for v in names]


epicanid = dict(
    label="epicanid", lean="CategoryTheory.cancel__epi__id", module=CB,
    text="An epimorphism ` F ` can be cancelled from ` K o. F = F ` , which "
    "forces ` K ` to be an identity.  Compare ~ epii .",
    hyps=[HB, HH, HO, HI, HE, HC, HX, HY,
          ("f", "|- ( ph -> F e. ( X E Y ) )"),
          ("k", "|- ( ph -> K e. ( Y H Y ) )")],
    concl=f"|- ( ph -> ( {co('K', 'X', 'Y', 'Y', 'F')} = F <-> "
    "K = ( .1. ` Y ) ) )",
    steps=[
        ("fh", "epihom", "b h o e c x y"),
        ("fh2", "sseldd", "fh f"),
        ("id", "catidcl", "b h i c y"),
        ("lid", "catlid", "b h i c x o y fh2"),
        ("ep", "epii", "b h o e c x y y f k id"),
        ("eq", "eqeq2d", "lid",
         f"|- ( ph -> ( {co('K', 'X', 'Y', 'Y', 'F')} = "
         f"{co('( .1. ` Y )', 'X', 'Y', 'Y', 'F')} <-> "
         f"{co('K', 'X', 'Y', 'Y', 'F')} = F ) )"),
        ("qed", "bitr3d", "eq ep"),
    ],
)

moncanid = dict(
    label="moncanid", lean="CategoryTheory.cancel__mono__id", module=CB,
    text="A monomorphism ` F ` can be cancelled from ` F o. K = F ` , which "
    "forces ` K ` to be an identity.  Compare ~ moni .",
    hyps=[HB, HH, HO, HI, HM, HC, HX, HY,
          ("f", "|- ( ph -> F e. ( X M Y ) )"),
          ("k", "|- ( ph -> K e. ( X H X ) )")],
    concl=f"|- ( ph -> ( {co('F', 'X', 'X', 'Y', 'K')} = F <-> "
    "K = ( .1. ` X ) ) )",
    steps=[
        ("fh", "monhom", "b h o m c x y"),
        ("fh2", "sseldd", "fh f"),
        ("id", "catidcl", "b h i c x"),
        ("rid", "catrid", "b h i c x o y fh2"),
        ("mo", "moni", "b h o m c x y x f k id"),
        ("eq", "eqeq2d", "rid",
         f"|- ( ph -> ( {co('F', 'X', 'X', 'Y', 'K')} = "
         f"{co('F', 'X', 'X', 'Y', '( .1. ` X )')} <-> "
         f"{co('F', 'X', 'X', 'Y', 'K')} = F ) )"),
        ("qed", "bitr3d", "eq mo"),
    ],
)

EPG = co("P", "Y", "Z", "W", "G")
EQK = co("Q", "Y", "Z", "W", "K")
epicanass = dict(
    label="epicanass", lean="CategoryTheory.cancel__epi__assoc__iff",
    module=CB,
    text="An epimorphism can be cancelled on the right of two composites of "
    "three morphisms.  Compare ~ epii .",
    hyps=[HB, HH, HO, HE, HC, HX, HY, HZ, HW,
          ("f", "|- ( ph -> F e. ( X E Y ) )"),
          ("g", "|- ( ph -> G e. ( Y H Z ) )"),
          ("k", "|- ( ph -> K e. ( Y H Z ) )"),
          ("p", "|- ( ph -> P e. ( Z H W ) )"),
          ("q", "|- ( ph -> Q e. ( Z H W ) )")],
    concl=f"|- ( ph -> ( {co('P', 'X', 'Z', 'W', co('G', 'X', 'Y', 'Z', 'F'))}"
    f" = {co('Q', 'X', 'Z', 'W', co('K', 'X', 'Y', 'Z', 'F'))} <-> "
    f"{EPG} = {EQK} ) )",
    steps=[
        ("fh", "epihom", "b h o e c x y"),
        ("fh2", "sseldd", "fh f"),
        ("a1", "catass", "b h o c x y z fh2 g w p"),
        ("a2", "catass", "b h o c x y z fh2 k w q"),
        ("eq", "eqeq12d", "a1 a2"),
        ("pg", "catcocl", "b h o c y z w g p"),
        ("qk", "catcocl", "b h o c y z w k q"),
        ("ep", "epii", "b h o e c x y w f pg qk"),
        ("qed", "bitr3d", "eq ep"),
    ],
)

MGP = co("G", "W", "Z", "X", "P")
MKQ = co("K", "W", "Z", "X", "Q")
moncanass = dict(
    label="moncanass", lean="CategoryTheory.cancel__mono__assoc__iff",
    module=CB,
    text="A monomorphism can be cancelled on the left of two composites of "
    "three morphisms.  Compare ~ moni .",
    hyps=[HB, HH, HO, HM, HC, HX, HY, HZ, HW,
          ("f", "|- ( ph -> F e. ( X M Y ) )"),
          ("g", "|- ( ph -> G e. ( Z H X ) )"),
          ("k", "|- ( ph -> K e. ( Z H X ) )"),
          ("p", "|- ( ph -> P e. ( W H Z ) )"),
          ("q", "|- ( ph -> Q e. ( W H Z ) )")],
    concl=f"|- ( ph -> ( {co(co('F', 'Z', 'X', 'Y', 'G'), 'W', 'Z', 'Y', 'P')}"
    f" = {co(co('F', 'Z', 'X', 'Y', 'K'), 'W', 'Z', 'Y', 'Q')} <-> "
    f"{MGP} = {MKQ} ) )",
    steps=[
        ("fh", "monhom", "b h o m c x y"),
        ("fh2", "sseldd", "fh f"),
        ("a1", "catass", "b h o c w z x p g y fh2"),
        ("a2", "catass", "b h o c w z x q k y fh2"),
        ("eq", "eqeq12d", "a1 a2"),
        ("gp", "catcocl", "b h o c w z x p g"),
        ("kq", "catcocl", "b h o c w z x q k"),
        ("mo", "moni", "b h o m c x y w f gp kq"),
        ("qed", "bitrd", "eq mo"),
    ],
)

# Composites ` ( G o. F ) o. g ` and ` G o. ( F o. g ) ` for the mono proofs.
GF = co("G", "X", "Y", "Z", "F")
FG1 = co("F", "z", "X", "Y", "g")
FH1 = co("F", "z", "X", "Y", "h")
MONO_X_Z = (
    f"A. z e. B A. g e. ( z H X ) A. h e. ( z H X ) "
    f"( {co(GF, 'z', 'X', 'Z', 'g')} = {co(GF, 'z', 'X', 'Z', 'h')} "
    "-> g = h )"
)
MONO_X_Y = (
    f"A. z e. B A. g e. ( z H X ) A. h e. ( z H X ) "
    f"( {FG1} = {FH1} -> g = h )"
)


monco = dict(
    label="monco", lean="CategoryTheory.mono__comp", module=CB,
    text="The composition of two monomorphisms is a monomorphism.  Compare "
    "~ isoco .",
    dvlines=dvs("B", "C", "F", "G", "H", "M", "X", "Y", "Z", ".x.", "ph"),
    hyps=[HB, HH, HO, HM, HC, HX, HY, HZ,
          ("f", "|- ( ph -> F e. ( X M Y ) )"),
          ("g", "|- ( ph -> G e. ( Y M Z ) )")],
    concl=f"|- ( ph -> {GF} e. ( X M Z ) )",
    steps=[
        ("fh", "monhom", "b h o m c x y"),
        ("fh2", "sseldd", "fh f"),
        ("gh", "monhom", "b h o m c y z"),
        ("gh2", "sseldd", "gh g"),
    ] + lift(MCTX, [
        ("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
        ("z", "Z e. B"), ("f", "F e. ( X M Y )"), ("g", "G e. ( Y M Z )"),
        ("fh2", "F e. ( X H Y )"), ("gh2", "G e. ( Y H Z )"),
    ]) + bound(MCTX, "( z H X )") + [
        ("a1", "catass", "b h o c' zb x' y' gb fh2' z' gh2'"),
        ("a2", "catass", "b h o c' zb x' y' hb fh2' z' gh2'"),
        ("e1", "eqeq12d", "a1 a2"),
        ("fg", "catcocl", "b h o c' zb x' y' gb fh2'"),
        ("fhh", "catcocl", "b h o c' zb x' y' hb fh2'"),
        ("m1", "moni", "b h o m c' y' z' zb g' fg fhh"),
        ("m2", "moni", "b h o m c' x' y' zb f' gb hb"),
        ("t", "3bitrd", "e1 m1 m2"),
        ("t1", "biimpd", "t"),
        ("r", "ralrimivvva", "t1", f"|- ( ph -> {MONO_X_Z} )"),
        ("cl", "catcocl", "b h o c x y z fh2 gh2"),
        ("is", "ismon2", "b h o m c x z",
         f"|- ( ph -> ( {GF} e. ( X M Z ) <-> ( {GF} e. ( X H Z ) /\\ "
         f"{MONO_X_Z} ) ) )"),
        ("qed", "mpbir2and", "cl r is"),
    ],
)

moncomon = dict(
    label="moncomon", lean="CategoryTheory.mono__of__mono", module=CB,
    text="If a composite ` G o. F ` is a monomorphism, then so is its first "
    "factor ` F ` .",
    dvlines=dvs("B", "C", "F", "G", "H", "M", "X", "Y", "Z", ".x.", "ph"),
    hyps=[HB, HH, HO, HM, HC, HX, HY, HZ,
          ("f", "|- ( ph -> F e. ( X H Y ) )"),
          ("g", "|- ( ph -> G e. ( Y H Z ) )"),
          ("gf", f"|- ( ph -> {GF} e. ( X M Z ) )")],
    concl="|- ( ph -> F e. ( X M Y ) )",
    steps=lift(MCTX, [
        ("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
        ("z", "Z e. B"), ("f", "F e. ( X H Y )"), ("g", "G e. ( Y H Z )"),
        ("gf", f"{GF} e. ( X M Z )"),
    ]) + bound(MCTX, "( z H X )") + [
        ("a1", "catass", "b h o c' zb x' y' gb f' z' g'"),
        ("a2", "catass", "b h o c' zb x' y' hb f' z' g'"),
        ("e1", "eqeq12d", "a1 a2"),
        ("m1", "moni", "b h o m c' x' z' zb gf' gb hb"),
        ("t", "bitr3d", "e1 m1"),
        ("t1", "biimpd", "t"),
        ("o2", "oveq2", "",
         f"|- ( {FG1} = {FH1} -> {co('G', 'z', 'Y', 'Z', FG1)} = "
         f"{co('G', 'z', 'Y', 'Z', FH1)} )"),
        ("t2", "syl5", "o2 t1"),
        ("r", "ralrimivvva", "t2", f"|- ( ph -> {MONO_X_Y} )"),
        ("is", "ismon2", "b h o m c x y",
         f"|- ( ph -> ( F e. ( X M Y ) <-> ( F e. ( X H Y ) /\\ "
         f"{MONO_X_Y} ) ) )"),
        ("qed", "mpbir2and", "f r is"),
    ],
)

GG = co("g", "Y", "Z", "z", "G")
HG = co("h", "Y", "Z", "z", "G")
EPI_X_Z = (
    f"A. z e. B A. g e. ( Z H z ) A. h e. ( Z H z ) "
    f"( {co('g', 'X', 'Z', 'z', GF)} = {co('h', 'X', 'Z', 'z', GF)} "
    "-> g = h )"
)
EPI_Y_Z = (
    f"A. z e. B A. g e. ( Z H z ) A. h e. ( Z H z ) "
    f"( {GG} = {HG} -> g = h )"
)

epico = dict(
    label="epico", lean="CategoryTheory.epi__comp", module=CB,
    text="The composition of two epimorphisms is an epimorphism.  Compare "
    "~ monco .",
    dvlines=dvs("B", "C", "E", "F", "G", "H", "X", "Y", "Z", ".x.", "ph"),
    hyps=[HB, HH, HO, HE, HC, HX, HY, HZ,
          ("f", "|- ( ph -> F e. ( X E Y ) )"),
          ("g", "|- ( ph -> G e. ( Y E Z ) )")],
    concl=f"|- ( ph -> {GF} e. ( X E Z ) )",
    steps=[
        ("fh", "epihom", "b h o e c x y"),
        ("fh2", "sseldd", "fh f"),
        ("gh", "epihom", "b h o e c y z"),
        ("gh2", "sseldd", "gh g"),
    ] + lift(ECTXZ, [
        ("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
        ("z", "Z e. B"), ("f", "F e. ( X E Y )"), ("g", "G e. ( Y E Z )"),
        ("fh2", "F e. ( X H Y )"), ("gh2", "G e. ( Y H Z )"),
    ]) + bound(ECTXZ, "( Z H z )") + [
        ("a1", "catass", "b h o c' x' y' z' fh2' gh2' zb gb"),
        ("a2", "catass", "b h o c' x' y' z' fh2' gh2' zb hb"),
        ("e1", "eqeq12d", "a1 a2"),
        ("gg", "catcocl", "b h o c' y' z' zb gh2' gb"),
        ("hg", "catcocl", "b h o c' y' z' zb gh2' hb"),
        ("p1", "epii", "b h o e c' x' y' zb f' gg hg"),
        ("p2", "epii", "b h o e c' y' z' zb g' gb hb"),
        ("t", "bitr3d", "e1 p1"),
        ("t2", "bitrd", "t p2"),
        ("t3", "biimpd", "t2"),
        ("r", "ralrimivvva", "t3", f"|- ( ph -> {EPI_X_Z} )"),
        ("cl", "catcocl", "b h o c x y z fh2 gh2"),
        ("is", "isepi2", "b h o e c x z",
         f"|- ( ph -> ( {GF} e. ( X E Z ) <-> ( {GF} e. ( X H Z ) /\\ "
         f"{EPI_X_Z} ) ) )"),
        ("qed", "mpbir2and", "cl r is"),
    ],
)

epicoepi = dict(
    label="epicoepi", lean="CategoryTheory.epi__of__epi", module=CB,
    text="If a composite ` G o. F ` is an epimorphism, then so is its second "
    "factor ` G ` .",
    dvlines=dvs("B", "C", "E", "F", "G", "H", "X", "Y", "Z", ".x.", "ph"),
    hyps=[HB, HH, HO, HE, HC, HX, HY, HZ,
          ("f", "|- ( ph -> F e. ( X H Y ) )"),
          ("g", "|- ( ph -> G e. ( Y H Z ) )"),
          ("gf", f"|- ( ph -> {GF} e. ( X E Z ) )")],
    concl="|- ( ph -> G e. ( Y E Z ) )",
    steps=lift(ECTXZ, [
        ("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
        ("z", "Z e. B"), ("f", "F e. ( X H Y )"), ("g", "G e. ( Y H Z )"),
        ("gf", f"{GF} e. ( X E Z )"),
    ]) + bound(ECTXZ, "( Z H z )") + [
        ("a1", "catass", "b h o c' x' y' z' f' g' zb gb"),
        ("a2", "catass", "b h o c' x' y' z' f' g' zb hb"),
        ("e1", "eqeq12d", "a1 a2"),
        ("p1", "epii", "b h o e c' x' z' zb gf' gb hb"),
        ("t", "bitrd", "e1 p1"),
        ("t1", "biimpd", "t"),
        ("o1", "oveq1", "",
         f"|- ( {GG} = {HG} -> {co(GG, 'X', 'Y', 'z', 'F')} = "
         f"{co(HG, 'X', 'Y', 'z', 'F')} )"),
        ("t2", "syl5", "o1 t1"),
        ("r", "ralrimivvva", "t2", f"|- ( ph -> {EPI_Y_Z} )"),
        ("is", "isepi2", "b h o e c y z",
         f"|- ( ph -> ( G e. ( Y E Z ) <-> ( G e. ( Y H Z ) /\\ "
         f"{EPI_Y_Z} ) ) )"),
        ("qed", "mpbir2and", "g r is"),
    ],
)

CTXA = f"( ph /\\ {GF} e. ( X E Z ) )"
CTXB = "( ph /\\ G e. ( Y E Z ) )"
epicob = dict(
    label="epicob", lean="CategoryTheory.epi__comp__iff__of__epi",
    module=EM,
    text="If ` F ` is an epimorphism, then ` G o. F ` is an epimorphism iff "
    "` G ` is.  Compare ~ epico and ~ epicoepi .",
    hyps=[HB, HH, HO, HE, HC, HX, HY, HZ,
          ("f", "|- ( ph -> F e. ( X E Y ) )"),
          ("g", "|- ( ph -> G e. ( Y H Z ) )")],
    concl=f"|- ( ph -> ( {GF} e. ( X E Z ) <-> G e. ( Y E Z ) ) )",
    steps=[
        ("fh", "epihom", "b h o e c x y"),
        ("fh2", "sseldd", "fh f"),
        ("a0", "simpr", "", f"|- ( {CTXA} -> {GF} e. ( X E Z ) )"),
    ] + lift(CTXA, [
        ("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
        ("z", "Z e. B"), ("fh2", "F e. ( X H Y )"),
        ("g", "G e. ( Y H Z )"),
    ]) + [
        ("l", "epicoepi", "b h o e c' x' y' z' fh2' g' a0"),
        ("l1", "ex", "l"),
        ("b0", "simpr", "", f"|- ( {CTXB} -> G e. ( Y E Z ) )"),
        ("c\"", "adantr", "c", f"|- ( {CTXB} -> C e. Cat )"),
        ("x\"", "adantr", "x", f"|- ( {CTXB} -> X e. B )"),
        ("y\"", "adantr", "y", f"|- ( {CTXB} -> Y e. B )"),
        ("z\"", "adantr", "z", f"|- ( {CTXB} -> Z e. B )"),
        ("f\"", "adantr", "f", f"|- ( {CTXB} -> F e. ( X E Y ) )"),
        ("r", "epico", "b h o e c\" x\" y\" z\" f\" b0"),
        ("r1", "ex", "r"),
        ("qed", "impbid", "l1 r1"),
    ],
)

CTXC = f"( ph /\\ {GF} e. ( X M Z ) )"
CTXD = "( ph /\\ F e. ( X M Y ) )"
moncob = dict(
    label="moncob", lean="CategoryTheory.mono__comp__iff__of__mono",
    module=EM,
    text="If ` G ` is a monomorphism, then ` G o. F ` is a monomorphism iff "
    "` F ` is.  Compare ~ monco and ~ moncomon .",
    hyps=[HB, HH, HO, HM, HC, HX, HY, HZ,
          ("f", "|- ( ph -> F e. ( X H Y ) )"),
          ("g", "|- ( ph -> G e. ( Y M Z ) )")],
    concl=f"|- ( ph -> ( {GF} e. ( X M Z ) <-> F e. ( X M Y ) ) )",
    steps=[
        ("gh", "monhom", "b h o m c y z"),
        ("gh2", "sseldd", "gh g"),
        ("a0", "simpr", "", f"|- ( {CTXC} -> {GF} e. ( X M Z ) )"),
    ] + lift(CTXC, [
        ("c", "C e. Cat"), ("x", "X e. B"), ("y", "Y e. B"),
        ("z", "Z e. B"), ("f", "F e. ( X H Y )"),
        ("gh2", "G e. ( Y H Z )"),
    ]) + [
        ("l", "moncomon", "b h o m c' x' y' z' f' gh2' a0"),
        ("l1", "ex", "l"),
        ("b0", "simpr", "", f"|- ( {CTXD} -> F e. ( X M Y ) )"),
        ("c\"", "adantr", "c", f"|- ( {CTXD} -> C e. Cat )"),
        ("x\"", "adantr", "x", f"|- ( {CTXD} -> X e. B )"),
        ("y\"", "adantr", "y", f"|- ( {CTXD} -> Y e. B )"),
        ("z\"", "adantr", "z", f"|- ( {CTXD} -> Z e. B )"),
        ("g\"", "adantr", "g", f"|- ( {CTXD} -> G e. ( Y M Z ) )"),
        ("r", "monco", "b h o m c\" x\" y\" z\" b0 g\""),
        ("r1", "ex", "r"),
        ("qed", "impbid", "l1 r1"),
    ],
)

ALL = [
    epicanid, moncanid, epicanass, moncanass, monco, moncomon, epico,
    epicoepi, epicob, moncob,
]
