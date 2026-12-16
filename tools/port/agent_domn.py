"""Domains, integral domains and nonzero rings, from Mathlib."""
AUTHOR = "opus"
GDEFS = "Mathlib.Algebra.GroupWithZero.Defs"
GBASIC = "Mathlib.Algebra.GroupWithZero.Basic"
RCOMM = "Mathlib.Algebra.Ring.Commute"
RBASIC = "Mathlib.Algebra.Ring.Basic"
SUB0 = "<HTML>&#8320;</HTML>"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "0": "|- .0. = ( 0g ` R )",
    "t": "|- .x. = ( .r ` R )",
    "u": "|- .1. = ( 1r ` R )",
    "p": "|- .+ = ( +g ` R )",
    "m": "|- .- = ( -g ` R )",
    "n": "|- N = ( invg ` R )",
    "r": "|- ( ph -> R e. Domn )",
    "ri": "|- ( ph -> R e. IDomn )",
    "rn": "|- ( ph -> R e. NzRing )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "z": "|- ( ph -> Z e. B )",
    "x0": "|- ( ph -> X e. ( B \\ { .0. } ) )",
    "y0": "|- ( ph -> Y e. ( B \\ { .0. } ) )",
    "c": "|- ( ph -> ( X .x. Y ) = ( Y .x. X ) )",
}

# Internal stand-ins for classes that do not occur in a statement.
ZG = "( 0g ` R )"
PG = "( +g ` R )"
NG = "( invg ` R )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem in deduction form."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


# Derives ` R e. Ring ` and ` R e. Grp ` from ` R e. Domn ` .
RING = [
    ("dr", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
    ("rr", "syl", "r dr"),
    ("g", "ringgrpd", "rr"),
]


def eq0(name, a, b, ha, hb):
    """In a domain, ` ( a .x. b ) = .0. ` iff a factor is zero."""
    return [
        (f"{name}c", "domneq0", "b t 0",
         f"|- ( ( R e. Domn /\\ {a} e. B /\\ {b} e. B ) -> "
         f"( ( {a} .x. {b} ) = .0. <-> ( {a} = .0. \\/ {b} = .0. ) ) )"),
        (name, "syl3anc", f"r {ha} {hb} {name}c"),
    ]


def subeq0(name, a, b, ha, hb):
    """In a group, ` ( a .- b ) = .0. ` iff ` a = b ` ."""
    return [
        (f"{name}c", "grpsubeq0", "b 0 m",
         f"|- ( ( R e. Grp /\\ {a} e. B /\\ {b} e. B ) -> "
         f"( ( {a} .- {b} ) = .0. <-> {a} = {b} ) )"),
        (name, "syl3anc", f"g {ha} {hb} {name}c"),
    ]


domnmsq0 = thm(
    "domnmsq0", "mul__self__eq__zero", GDEFS,
    "In a domain, a square is zero iff the element is zero.  Compare "
    "~ msq0d .",
    "b 0 t r x", "( ( X .x. X ) = .0. <-> X = .0. )",
    eq0("a", "X", "X", "x", "x") + [
        ("o", "oridm", "",
         "|- ( ( X = .0. \\/ X = .0. ) <-> X = .0. )"),
        ("qed", "bitrdi", "a o"),
    ],
)

domnmsqne0 = thm(
    "domnmsqne0", "mul__self__ne__zero", GDEFS,
    "In a domain, a square is nonzero iff the element is nonzero.  "
    "Negated form of ~ domnmsq0 .",
    "b 0 t r x", "( ( X .x. X ) =/= .0. <-> X =/= .0. )",
    [
        ("a", "domnmsq0", "b 0 t r x"),
        ("qed", "necon3bid", "a"),
    ],
)

domneq0l = thm(
    "domneq0l", "mul__eq__zero__iff__left", GDEFS,
    "Left multiplication by a nonzero element does not change zeroness in "
    "a domain.  Compare ~ domneq0r .",
    "b 0 t x0 y r", "( ( X .x. Y ) = .0. <-> Y = .0. )",
    RING + [
        ("xb", "eldifad", "x0"),
        ("zb", "grpidcld", "b 0 g"),
        ("lc", "domnlcanb", "b 0 t x0 y zb r",
         "|- ( ph -> ( ( X .x. Y ) = ( X .x. .0. ) <-> Y = .0. ) )"),
        ("rz", "ringrzd", "b t 0 rr xb"),
        ("e", "eqeq2d", "rz",
         "|- ( ph -> ( ( X .x. Y ) = ( X .x. .0. ) <-> "
         "( X .x. Y ) = .0. ) )"),
        ("qed", "bitr3d", "e lc"),
    ],
)

domnmulne0b = thm(
    "domnmulne0b", "mul__ne__zero__iff", GDEFS,
    "In a domain, a product is nonzero iff both factors are nonzero.  "
    "Negated form of ~ domneq0 .",
    "b 0 t r x y",
    "( ( X .x. Y ) =/= .0. <-> ( X =/= .0. /\\ Y =/= .0. ) )",
    eq0("a", "X", "Y", "x", "y") + [
        ("na", "notbid", "a"),
        ("d", "df-ne", "", "|- ( ( X .x. Y ) =/= .0. <-> "
         "-. ( X .x. Y ) = .0. )"),
        ("ne", "neanior", "", "|- ( ( X =/= .0. /\\ Y =/= .0. ) <-> "
         "-. ( X = .0. \\/ Y = .0. ) )"),
        ("qed", "3bitr4g", "na d ne"),
    ],
)

domnmuleq0com = thm(
    "domnmuleq0com", "mul__eq__zero__comm", GDEFS,
    "In a domain, a product is zero iff the product in the other order "
    "is zero.",
    "b 0 t r x y", "( ( X .x. Y ) = .0. <-> ( Y .x. X ) = .0. )",
    eq0("a", "X", "Y", "x", "y") + eq0("b2", "Y", "X", "y", "x") + [
        ("o", "orcom", "", "|- ( ( X = .0. \\/ Y = .0. ) <-> "
         "( Y = .0. \\/ X = .0. ) )"),
        ("a2", "bitrdi", "a o"),
        ("qed", "bitr4d", "a2 b2"),
    ],
)

domnmulcan1 = thm(
    "domnmulcan1", "mul__eq__mul__left__iff", GDEFS,
    "Left cancellation in a domain, without assuming that the common "
    "factor is nonzero.  Compare ~ domnlcanb and ~ mulcan1g .",
    "b 0 t m r x y z",
    "( ( X .x. Y ) = ( X .x. Z ) <-> ( Y = Z \\/ X = .0. ) )",
    RING + [
        ("xy", "ringcld", "b t rr x y"),
        ("xz", "ringcld", "b t rr x z"),
        ("ymz", "grpsubcld", "b m g y z"),
    ] + subeq0("s1", "( X .x. Y )", "( X .x. Z )", "xy", "xz") + [
        ("sd", "ringsubdi", "b t m rr x y z"),
        ("e1", "eqeq1d", "sd",
         "|- ( ph -> ( ( X .x. ( Y .- Z ) ) = .0. <-> "
         "( ( X .x. Y ) .- ( X .x. Z ) ) = .0. ) )"),
        ("c1", "bitrd", "e1 s1"),
    ] + eq0("d", "X", "( Y .- Z )", "x", "ymz") + [
        ("c2", "bitr3d", "c1 d"),
    ] + subeq0("s2", "Y", "Z", "y", "z") + [
        ("o", "orbi2d", "s2",
         "|- ( ph -> ( ( X = .0. \\/ ( Y .- Z ) = .0. ) <-> "
         "( X = .0. \\/ Y = Z ) ) )"),
        ("c3", "bitrd", "c2 o"),
        ("oc", "orcom", "", "|- ( ( X = .0. \\/ Y = Z ) <-> "
         "( Y = Z \\/ X = .0. ) )"),
        ("qed", "bitrdi", "c3 oc"),
    ],
)

domnmulcan2 = thm(
    "domnmulcan2", "mul__eq__mul__right__iff", GDEFS,
    "Right cancellation in a domain, without assuming that the common "
    "factor is nonzero.  Compare ~ domnrcanb and ~ mulcan2g .",
    "b 0 t m r x y z",
    "( ( X .x. Z ) = ( Y .x. Z ) <-> ( X = Y \\/ Z = .0. ) )",
    RING + [
        ("xz", "ringcld", "b t rr x z"),
        ("yz", "ringcld", "b t rr y z"),
        ("xmy", "grpsubcld", "b m g x y"),
    ] + subeq0("s1", "( X .x. Z )", "( Y .x. Z )", "xz", "yz") + [
        ("sd", "ringsubdir", "b t m rr x y z"),
        ("e1", "eqeq1d", "sd",
         "|- ( ph -> ( ( ( X .- Y ) .x. Z ) = .0. <-> "
         "( ( X .x. Z ) .- ( Y .x. Z ) ) = .0. ) )"),
        ("c1", "bitrd", "e1 s1"),
    ] + eq0("d", "( X .- Y )", "Z", "xmy", "z") + [
        ("c2", "bitr3d", "c1 d"),
    ] + subeq0("s2", "X", "Y", "x", "y") + [
        ("o", "orbi1d", "s2",
         "|- ( ph -> ( ( ( X .- Y ) = .0. \\/ Z = .0. ) <-> "
         "( X = Y \\/ Z = .0. ) ) )"),
        ("qed", "bitrd", "c2 o"),
    ],
)

domnmuleql = thm(
    "domnmuleql", "mul__right__eq__self" + SUB0, GBASIC,
    "In a domain, a product equals its left factor iff the right factor "
    "is the unity or the left factor is zero.",
    "b 0 t u r x y", "( ( X .x. Y ) = X <-> ( Y = .1. \\/ X = .0. ) )",
    RING + eqid("eqm", "( -g ` R )") + [
        ("one", "ringidcld", "b u rr"),
        ("a", "domnmulcan1", "b 0 t eqm r x y one",
         "|- ( ph -> ( ( X .x. Y ) = ( X .x. .1. ) <-> "
         "( Y = .1. \\/ X = .0. ) ) )"),
        ("i", "ringridmd", "b t u rr x"),
        ("e", "eqeq2d", "i",
         "|- ( ph -> ( ( X .x. Y ) = ( X .x. .1. ) <-> "
         "( X .x. Y ) = X ) )"),
        ("qed", "bitr3d", "e a"),
    ],
)

domnmuleqr = thm(
    "domnmuleqr", "mul__left__eq__self" + SUB0, GBASIC,
    "In a domain, a product equals its right factor iff the left factor "
    "is the unity or the right factor is zero.",
    "b 0 t u r x y", "( ( X .x. Y ) = Y <-> ( X = .1. \\/ Y = .0. ) )",
    RING + eqid("eqm", "( -g ` R )") + [
        ("one", "ringidcld", "b u rr"),
        ("a", "domnmulcan2", "b 0 t eqm r x one y",
         "|- ( ph -> ( ( X .x. Y ) = ( .1. .x. Y ) <-> "
         "( X = .1. \\/ Y = .0. ) ) )"),
        ("i", "ringlidmd", "b t u rr y"),
        ("e", "eqeq2d", "i",
         "|- ( ph -> ( ( X .x. Y ) = ( .1. .x. Y ) <-> "
         "( X .x. Y ) = Y ) )"),
        ("qed", "bitr3d", "e a"),
    ],
)

domnmuleql1 = thm(
    "domnmuleql1", "mul__eq__left" + SUB0, GBASIC,
    "In a domain, a product equals its nonzero left factor iff the right "
    "factor is the unity.",
    "b 0 t u x0 y r", "( ( X .x. Y ) = X <-> Y = .1. )",
    RING + [
        ("xb", "eldifad", "x0"),
        ("one", "ringidcld", "b u rr"),
        ("a", "domnlcanb", "b 0 t x0 y one r",
         "|- ( ph -> ( ( X .x. Y ) = ( X .x. .1. ) <-> Y = .1. ) )"),
        ("i", "ringridmd", "b t u rr xb"),
        ("e", "eqeq2d", "i",
         "|- ( ph -> ( ( X .x. Y ) = ( X .x. .1. ) <-> "
         "( X .x. Y ) = X ) )"),
        ("qed", "bitr3d", "e a"),
    ],
)

domnmuleqr1 = thm(
    "domnmuleqr1", "mul__eq__right" + SUB0, GBASIC,
    "In a domain, a product equals its nonzero right factor iff the left "
    "factor is the unity.",
    "b 0 t u x y0 r", "( ( X .x. Y ) = Y <-> X = .1. )",
    RING + [
        ("yb", "eldifad", "y0"),
        ("one", "ringidcld", "b u rr"),
        ("a", "domnrcanb", "b 0 t x one y0 r",
         "|- ( ph -> ( ( X .x. Y ) = ( .1. .x. Y ) <-> X = .1. ) )"),
        ("i", "ringlidmd", "b t u rr yb"),
        ("e", "eqeq2d", "i",
         "|- ( ph -> ( ( X .x. Y ) = ( .1. .x. Y ) <-> "
         "( X .x. Y ) = Y ) )"),
        ("qed", "bitr3d", "e a"),
    ],
)

domnmsqeqor = thm(
    "domnmsqeqor", "Commute.mul__self__eq__mul__self__iff", RCOMM,
    "In a domain, two commuting elements have the same square iff they are "
    "equal or opposite.  Compare ~ sqeqor .",
    "b 0 p t m n r x y c",
    "( ( X .x. X ) = ( Y .x. Y ) <-> ( X = Y \\/ X = ( N ` Y ) ) )",
    RING + [
        ("xx", "ringcld", "b t rr x x"),
        ("yy", "ringcld", "b t rr y y"),
        ("xpy", "grpcld", "b p g x y"),
        ("xmy", "grpsubcld", "b m g x y"),
    ] + subeq0("s1", "( X .x. X )", "( Y .x. Y )", "xx", "yy") + [
        ("sq", "ringsqsubcom", "b p t m rr x y c"),
        ("e1", "eqeq1d", "sq",
         "|- ( ph -> ( ( ( X .x. X ) .- ( Y .x. Y ) ) = .0. <-> "
         "( ( X .+ Y ) .x. ( X .- Y ) ) = .0. ) )"),
        ("c1", "bitr3d", "s1 e1"),
    ] + eq0("d", "( X .+ Y )", "( X .- Y )", "xpy", "xmy") + [
        ("c2", "bitrd", "c1 d"),
        ("aic", "grpaddeq0inv", "b p 0 n",
         "|- ( ( R e. Grp /\\ X e. B /\\ Y e. B ) -> "
         "( ( X .+ Y ) = .0. <-> X = ( N ` Y ) ) )"),
        ("ai", "syl3anc", "g x y aic"),
    ] + subeq0("s2", "X", "Y", "x", "y") + [
        ("o", "orbi12d", "ai s2",
         "|- ( ph -> ( ( ( X .+ Y ) = .0. \\/ ( X .- Y ) = .0. ) <-> "
         "( X = ( N ` Y ) \\/ X = Y ) ) )"),
        ("c3", "bitrd", "c2 o"),
        ("oc", "orcom", "", "|- ( ( X = ( N ` Y ) \\/ X = Y ) <-> "
         "( X = Y \\/ X = ( N ` Y ) ) )"),
        ("qed", "bitrdi", "c3 oc"),
    ],
)

idommsqeqor = thm(
    "idommsqeqor", "mul__self__eq__mul__self__iff", RCOMM,
    "In an integral domain, two elements have the same square iff they "
    "are equal or opposite.  Compare ~ sqeqor .",
    "b 0 p t m n ri x y",
    "( ( X .x. X ) = ( Y .x. Y ) <-> ( X = Y \\/ X = ( N ` Y ) ) )",
    [
        ("r", "idomdomd", "ri"),
        ("cr", "idomcringd", "ri"),
        ("c", "crngcomd", "b t cr x y"),
        ("qed", "domnmsqeqor", "b 0 p t m n r x y c"),
    ],
)

domnmsqeq1 = thm(
    "domnmsqeq1", "mul__self__eq__one__iff", RCOMM,
    "In a domain, the square of an element is the unity iff the element "
    "is the unity or its opposite.",
    "b 0 t u n r x",
    "( ( X .x. X ) = .1. <-> ( X = .1. \\/ X = ( N ` .1. ) ) )",
    RING + eqid("eqp", PG) + eqid("eqm", "( -g ` R )") + [
        ("one", "ringidcld", "b u rr"),
        ("rm", "ringridmd", "b t u rr x"),
        ("lm", "ringlidmd", "b t u rr x"),
        ("c", "eqtr4d", "rm lm"),
        ("a", "domnmsqeqor", "b 0 eqp t eqm n r x one c"),
        ("l1", "ringlidmd", "b t u rr one"),
        ("e", "eqeq2d", "l1",
         "|- ( ph -> ( ( X .x. X ) = ( .1. .x. .1. ) <-> "
         "( X .x. X ) = .1. ) )"),
        ("qed", "bitr3d", "e a"),
    ],
)

nzradd1ne = thm(
    "nzradd1ne", "succ__ne__self", RBASIC,
    "In a nonzero ring, adding the unity changes every element.",
    "b p u rn x", "( X .+ .1. ) =/= X",
    eqid("eqz", ZG) + [
        ("nr", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("rr", "syl", "rn nr"),
        ("g", "ringgrpd", "rr"),
        ("one", "ringidcld", "b u rr"),
        ("ic", "grpidrcan", "b p eqz",
         f"|- ( ( R e. Grp /\\ X e. B /\\ .1. e. B ) -> "
         f"( ( X .+ .1. ) = X <-> .1. = {ZG} ) )"),
        ("i", "syl3anc", "g x one ic"),
        ("ne", "necon3bid", "i"),
        ("nz", "nzrnz", "u eqz"),
        ("nzd", "syl", "rn nz"),
        ("qed", "mpbird", "nzd ne"),
    ],
)

nzrsub1ne = thm(
    "nzrsub1ne", "pred__ne__self", RBASIC,
    "In a nonzero ring, subtracting the unity changes every element.",
    "b m u rn x", "( X .- .1. ) =/= X",
    eqid("eqz", ZG) + eqid("eqp", PG) + eqid("eqn", NG) + [
        ("nr", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("rr", "syl", "rn nr"),
        ("g", "ringgrpd", "rr"),
        ("one", "ringidcld", "b u rr"),
        ("ic", "grpsubeqid", "b eqp eqz eqn m",
         f"|- ( ( R e. Grp /\\ X e. B /\\ .1. e. B ) -> "
         f"( ( X .- .1. ) = X <-> .1. = {ZG} ) )"),
        ("i", "syl3anc", "g x one ic"),
        ("ne", "necon3bid", "i"),
        ("nz", "nzrnz", "u eqz"),
        ("nzd", "syl", "rn nz"),
        ("qed", "mpbird", "nzd ne"),
    ],
)

W = "( Y .- X )"
QX = "( ( ( X .x. X ) .- ( Y .x. X ) ) .+ Z )"
QW = f"( ( ( {W} .x. {W} ) .- ( Y .x. {W} ) ) .+ Z )"
QV = "( ( ( w .x. w ) .- ( Y .x. w ) ) .+ Z )"
VIETA = f"( {QV} = .0. /\\ ( X .+ w ) = Y /\\ ( X .x. w ) = Z )"
AX = "( ( X .x. X ) .- ( Y .x. X ) )"
crngvieta = dict(
    label="crngviet", lean="vieta__formula__quadratic", module=RBASIC,
    text="Vieta's formula for a monic quadratic over a commutative ring.  "
    "If ` X ` is a root of the quadratic with linear coefficient "
    "` Y ` and constant term ` Z ` as in the hypothesis, then there is a "
    "second root whose sum with ` X ` is ` Y ` and whose product with "
    "` X ` is ` Z ` .",
    dvlines=[f"$d w {v} $." for v in
             ("ph", "B", "R", "X", "Y", "Z", ".x.", ".+", ".-", ".0.")],
    hyps=[(h, HYPS[h]) for h in "b p t m 0".split()] + [
        ("r", "|- ( ph -> R e. CRing )"), ("x", HYPS["x"]),
        ("y", HYPS["y"]), ("z", HYPS["z"]),
        ("h", f"|- ( ph -> {QX} = .0. )"),
    ],
    concl=f"|- ( ph -> E. w e. B {VIETA} )",
    steps=eqid("eqn", NG) + [
        ("rr", "crngringd", "r"),
        ("g", "ringgrpd", "rr"),
        ("abc", "ringabl", "", "|- ( R e. Ring -> R e. Abel )"),
        ("ab", "syl", "rr abc"),
        ("wcl", "grpsubcld", "b m g y x"),
        ("xx", "ringcld", "b t rr x x"),
        ("yx", "ringcld", "b t rr y x"),
        ("acl", "grpsubcld", "b m g xx yx"),
        ("i1c", "grpinvid1", "b p 0 eqn",
         f"|- ( ( R e. Grp /\\ {AX} e. B /\\ Z e. B ) -> "
         f"( ( {NG} ` {AX} ) = Z <-> ( {AX} .+ Z ) = .0. ) )"),
        ("i1", "syl3anc", "g acl z i1c"),
        ("nz", "mpbird", "h i1"),
        ("isc", "grpinvsub", "b m eqn",
         f"|- ( ( R e. Grp /\\ ( X .x. X ) e. B /\\ ( Y .x. X ) e. B ) "
         f"-> ( {NG} ` {AX} ) = ( ( Y .x. X ) .- ( X .x. X ) ) )"),
        ("is", "syl3anc", "g xx yx isc"),
        ("cm", "crngcomd", "b t r y x"),
        ("o1", "oveq1d", "cm",
         "|- ( ph -> ( ( Y .x. X ) .- ( X .x. X ) ) = "
         "( ( X .x. Y ) .- ( X .x. X ) ) )"),
        ("sd", "ringsubdi", "b t m rr x y x"),
        ("e2a", "eqtr4d", "sd o1"),
        ("e2b", "eqtr4d", "e2a is"),
        ("e2", "eqtrd", "e2b nz"),
        ("e1c", "ablpncan3", "b p m",
         f"|- ( ( R e. Abel /\\ ( X e. B /\\ Y e. B ) ) -> "
         f"( X .+ {W} ) = Y )"),
        ("e1", "syl12anc", "ab x y e1c"),
        ("sdr", "ringsubdir", "b t m rr wcl y wcl"),
        ("ssc", "ablsubsubcan", "b m eqn",
         f"|- ( ( R e. Abel /\\ Y e. B /\\ X e. B ) -> "
         f"( {W} .- Y ) = ( {NG} ` X ) )"),
        ("ss", "syl3anc", "ab y x ssc"),
        ("o3", "oveq1d", "ss",
         f"|- ( ph -> ( ( {W} .- Y ) .x. {W} ) = "
         f"( ( {NG} ` X ) .x. {W} ) )"),
        ("mn", "ringmneg1", "b t eqn rr x wcl"),
        ("f", "fveq2d", "e2",
         f"|- ( ph -> ( {NG} ` ( X .x. {W} ) ) = ( {NG} ` Z ) )"),
        ("c", "eqtr3d", "sdr o3"),
        ("c2", "3eqtrd", "c mn f"),
        ("o4", "oveq1d", "c2",
         f"|- ( ph -> {QW} = ( ( {NG} ` Z ) .+ Z ) )"),
        ("li", "grplinvd", "b p 0 eqn g z"),
        ("e3", "eqtrd", "o4 li"),
        ("all", "3jca", "e3 e1 e2"),
        ("sid", "id", "", f"|- ( w = {W} -> w = {W} )"),
        ("s1", "oveq12d", "sid sid",
         f"|- ( w = {W} -> ( w .x. w ) = ( {W} .x. {W} ) )"),
        ("s2", "oveq2d", "sid",
         f"|- ( w = {W} -> ( Y .x. w ) = ( Y .x. {W} ) )"),
        ("s3", "oveq12d", "s1 s2",
         f"|- ( w = {W} -> ( ( w .x. w ) .- ( Y .x. w ) ) = "
         f"( ( {W} .x. {W} ) .- ( Y .x. {W} ) ) )"),
        ("s4", "oveq1d", "s3", f"|- ( w = {W} -> {QV} = {QW} )"),
        ("s5", "eqeq1d", "s4",
         f"|- ( w = {W} -> ( {QV} = .0. <-> {QW} = .0. ) )"),
        ("s6", "oveq2d", "sid",
         f"|- ( w = {W} -> ( X .+ w ) = ( X .+ {W} ) )"),
        ("s7", "eqeq1d", "s6",
         f"|- ( w = {W} -> ( ( X .+ w ) = Y <-> ( X .+ {W} ) = Y ) )"),
        ("s8", "oveq2d", "sid",
         f"|- ( w = {W} -> ( X .x. w ) = ( X .x. {W} ) )"),
        ("s9", "eqeq1d", "s8",
         f"|- ( w = {W} -> ( ( X .x. w ) = Z <-> ( X .x. {W} ) = Z ) )"),
        ("s10", "3anbi123d", "s5 s7 s9"),
        ("s11", "adantl", "s10",
         f"|- ( ( ph /\\ w = {W} ) -> ( {VIETA} <-> "
         f"( {QW} = .0. /\\ ( X .+ {W} ) = Y /\\ "
         f"( X .x. {W} ) = Z ) ) )"),
        ("qed", "rspcedvd", "wcl s11 all"),
    ],
)

ALL = [
    domnmsq0, domnmsqne0, domneq0l, domnmulne0b, domnmuleq0com,
    domnmulcan1, domnmulcan2, domnmuleql, domnmuleqr, domnmuleql1,
    domnmuleqr1, domnmsqeqor, idommsqeqor, domnmsqeq1, nzradd1ne,
    nzrsub1ne, crngvieta,
]
