"""Divisibility in rings, from Mathlib.

set.mm defines ` X ( ||r `` R ) Y ` as ` E. z e. B ( z .x. X ) = Y ` , so ` X `
divides its left multiples.  This is Mathlib's ` RightDvd ` ( ` a ∣ᵣ b ` means
` b = c * a ` ).  Mathlib's ` a ∣ b ` means ` b = a * c ` .  Lemmas that hold in
any ring are stated for ` R e. Ring ` ; lemmas whose literal statement needs
commutativity of the multiplication are stated for ` R e. CRing ` .
"""
AUTHOR = "opus"
DBASIC = "Mathlib.Algebra.Divisibility.Basic"
DUNITS = "Mathlib.Algebra.Divisibility.Units"
RDVD = "Mathlib.Algebra.Ring.Divisibility.Basic"
GZDVD = "Mathlib.Algebra.GroupWithZero.Divisibility"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "d": "|- .|| = ( ||r ` R )",
    "t": "|- .x. = ( .r ` R )",
    "p": "|- .+ = ( +g ` R )",
    "m": "|- .- = ( -g ` R )",
    "n": "|- N = ( invg ` R )",
    "z": "|- .0. = ( 0g ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "u": "|- U = ( Unit ` R )",
}

# Internal stand-ins for classes that do not occur in a statement.
T = "( .r ` R )"
P = "( +g ` R )"
M = "( -g ` R )"
NG = "( invg ` R )"
ONE = "( 1r ` R )"
INV = "( invr ` R )"


def thm(label, lean, module, text, hyps, ante, concl, steps, dvlines=()):
    """Packs one theorem in closed form ` ( ante -> concl ) ` ."""
    out = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dvlines:
        out["dvlines"] = list(dvlines)
    return out


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


def take(name, ref, ante, wff):
    """Projects one conjunct ` wff ` out of the antecedent with ` ref ` ."""
    return [(name, ref, "", f"|- ( {ante} -> {wff} )")]


def dtr(name, ante, x, y, z, hxy, hyz, r="r"):
    """Derives ` ( ante -> x .|| z ) ` from ` x .|| y ` and ` y .|| z ` ."""
    return [
        (name + "0", "dvdsrtr", "b d",
         f"|- ( ( R e. Ring /\\ {x} .|| {y} /\\ {y} .|| {z} ) -> "
         f"{x} .|| {z} )"),
        (name, "syl3anc", f"{r} {hxy} {hyz} {name}0"),
    ]


def imp_tr(name, ante, x, y, z, known, side):
    """Turns a known divisibility into an implication between two others.

    With ` side == "l" ` and ` known : y .|| z ` this proves
    ` ( ante -> ( x .|| y -> x .|| z ) ) ` ; with ` side == "r" ` and
    ` known : x .|| y ` it proves ` ( ante -> ( y .|| z -> x .|| z ) ) ` .
    """
    hyp = f"{x} .|| {y}" if side == "l" else f"{y} .|| {z}"
    a2 = f"( {ante} /\\ {hyp} )"
    k = "xy" if side == "r" else "yz"
    first, second = (name + "h", name + "k") if side == "l" else \
        (name + "k", name + "h")
    knownf = f"{y} .|| {z}" if side == "l" else f"{x} .|| {y}"
    return [
        (name + "r", "adantr", "r", f"|- ( {a2} -> R e. Ring )"),
        (name + "k", "adantr", known, f"|- ( {a2} -> {knownf} )"),
        (name + "h", "simpr", "", f"|- ( {a2} -> {hyp} )"),
    ] + dtr(name + "t", a2, x, y, z, first, second, r=name + "r") + [
        (name, "ex", name + "t"),
    ]


def ycl(name, ante, x, y, h):
    """Derives ` ( ante -> y e. B ) ` from ` ( ante -> x .|| y ) ` ."""
    return [
        (name + "0", "dvdsrcl2", "b d",
         f"|- ( ( R e. Ring /\\ {x} .|| {y} ) -> {y} e. B )"),
        (name, "syl2anc", f"r {h} {name}0"),
    ]


def xcl(name, x, y, h):
    """Derives ` x e. B ` from ` x .|| y ` under the same antecedent."""
    return [
        (name + "0", "dvdsrcl", "b d", f"|- ( {x} .|| {y} -> {x} e. B )"),
        (name, "syl", f"{h} {name}0"),
    ]


def mul(name, x, y, hx, hy, t="t", op=".x."):
    """Derives ` x .|| ( y op x ) ` from ` x e. B ` and ` y e. B ` ."""
    return [
        (name + "0", "dvdsrmul", f"b d {t}",
         f"|- ( ( {x} e. B /\\ {y} e. B ) -> {x} .|| ( {y} {op} {x} ) )"),
        (name, "syl2anc", f"{hx} {hy} {name}0"),
    ]


def ante3(a, b, ring="R e. Ring"):
    return f"( {ring} /\\ {a} /\\ {b} )"


def proj3(ante):
    """The three projections ` r ` , ` h1 ` , ` h2 ` of a triple antecedent."""
    parts = ante[2:-2].split(" /\\ ")
    if len(parts) != 3:
        raise ValueError(ante)
    return [
        ("r0", "simp1", "", f"|- ( {ante} -> {parts[0]} )"),
        ("h1", "simp2", "", f"|- ( {ante} -> {parts[1]} )"),
        ("h2", "simp3", "", f"|- ( {ante} -> {parts[2]} )"),
    ]


def ring3(ante):
    """Projections of ` ( R e. Ring /\\ a /\\ b ) ` with ` r ` the ring."""
    steps = proj3(ante)
    steps[0] = ("r", "simp1", "", steps[0][3])
    return steps


# RightDvd.mul_left: a ∣ᵣ b -> a ∣ᵣ c * b.
A = ante3("Z e. B", "X .|| Y")
dvdsrmull = thm(
    "dvdsrmull", "RightDvd.mul__left", DBASIC,
    "An element divides every left multiple of an element it divides.  "
    "Compare ~ dvdsrmul and ~ dvdsrmul1 .",
    "b d t", A, "X .|| ( Z .x. Y )",
    ring3(A) + ycl("yb", A, "X", "Y", "h2")
    + mul("m", "Y", "Z", "yb", "h1")
    + dtr("qed", A, "X", "Y", "( Z .x. Y )", "h2", "m"),
)

# RightDvd.of_mul_left: b * a ∣ᵣ c -> a ∣ᵣ c.
A = "( ( R e. Ring /\\ X e. B /\\ Y e. B ) /\\ ( Y .x. X ) .|| Z )"
dvdsrfacr = thm(
    "dvdsrfacr", "RightDvd.of__mul__left", DBASIC,
    "If a product divides an element, so does its right factor.",
    "b d t", A, "X .|| Z",
    [
        ("r", "simpl1", "", f"|- ( {A} -> R e. Ring )"),
        ("x", "simpl2", "", f"|- ( {A} -> X e. B )"),
        ("y", "simpl3", "", f"|- ( {A} -> Y e. B )"),
        ("h", "simpr", "", f"|- ( {A} -> ( Y .x. X ) .|| Z )"),
    ] + mul("m", "X", "Y", "x", "y")
    + dtr("qed", A, "X", "( Y .x. X )", "Z", "m", "h"),
)

# one_dvd.
A = "( R e. Ring /\\ X e. B )"
dvdsr1l = thm(
    "dvdsr1l", "one__dvd", DBASIC,
    "The ring unity divides every element.  Compare ~ 1unit .",
    "b d o", A, ".1. .|| X",
    eqid("t", T) + [
        ("r", "simpl", "", f"|- ( {A} -> R e. Ring )"),
        ("x", "simpr", "", f"|- ( {A} -> X e. B )"),
        ("o0", "ringidcl", "b o", "|- ( R e. Ring -> .1. e. B )"),
        ("o1", "syl", "r o0"),
    ] + mul("m", ".1.", "X", "o1", "x", op=T) + [
        ("e", "ringridm", "b t o",
         f"|- ( {A} -> ( X {T} .1. ) = X )"),
        ("qed", "breqtrd", "m e"),
    ],
)

# IsUnit.dvd.
A = ante3("X e. U", "Y e. B")
unitdvdsr = thm(
    "unitdvdsr", "IsUnit.dvd", DUNITS,
    "A unit divides every element.",
    "b d u", A, "X .|| Y",
    eqid("t", T) + eqid("i", INV) + ring3(A) + [
        ("xb0", "unitcl", "b u", "|- ( X e. U -> X e. B )"),
        ("xb", "syl", "h1 xb0"),
        ("xi0", "ringinvcl", "u i b",
         f"|- ( ( R e. Ring /\\ X e. U ) -> ( {INV} ` X ) e. B )"),
        ("xi", "syl2anc", "r h1 xi0"),
        ("c", "ringcld", "b t r h2 xi",
         f"|- ( {A} -> ( Y {T} ( {INV} ` X ) ) e. B )"),
    ] + mul("m", "X", f"( Y {T} ( {INV} ` X ) )", "xb", "c", op=T) + [
        ("e", "unitasscan2", "b t u i r h1 h2"),
        ("qed", "breqtrd", "m e"),
    ],
)

# dvd_of_eq.
A = ante3("X e. B", "X = Y")
dvdsreq = thm(
    "dvdsreq", "dvd__of__eq", DBASIC,
    "Equal elements divide each other.",
    "b d", A, "X .|| Y",
    ring3(A) + [
        ("a0", "dvdsrid", "b d",
         "|- ( ( R e. Ring /\\ X e. B ) -> X .|| X )"),
        ("a", "syl2anc", "r h1 a0"),
        ("qed", "breqtrd", "a h2"),
    ],
)

# ne_zero_of_dvd_ne_zero.
A = ante3("X .|| Y", "Y =/= .0.")
dvdsrn0 = thm(
    "dvdsrn0", "ne__zero__of__dvd__ne__zero", GZDVD,
    "A divisor of a nonzero element is nonzero.  Compare ~ dvdsr02 .",
    "b d z", A, "X =/= .0.",
    ring3(A) + ycl("yb", A, "X", "Y", "h1") + [
        ("e0", "dvdsr02", "b d z",
         "|- ( ( R e. Ring /\\ Y e. B ) -> ( .0. .|| Y <-> Y = .0. ) )"),
        ("e", "syl2anc", "r yb e0"),
        ("q0", "breq1", "",
         "|- ( X = .0. -> ( X .|| Y <-> .0. .|| Y ) )"),
        ("q1", "biimpcd", "q0"),
        ("q", "syl", "h1 q1"),
        ("s", "sylibd", "q e"),
        ("c", "necon3d", "s"),
        ("qed", "mpd", "h2 c"),
    ],
)


def unit_assoc(ante):
    """For ` ( R e. Ring /\\ X e. U /\\ Y e. B ) ` : ` a : Y .|| ( X .x. Y ) `
    and ` c : ( X .x. Y ) .|| Y ` ."""
    return eqid("i", INV) + ring3(ante) + [
        ("xb0", "unitcl", "b u", "|- ( X e. U -> X e. B )"),
        ("xb", "syl", "h1 xb0"),
        ("xi0", "ringinvcl", "u i b",
         f"|- ( ( R e. Ring /\\ X e. U ) -> ( {INV} ` X ) e. B )"),
        ("xi", "syl2anc", "r h1 xi0"),
        ("xy", "ringcld", "b t r xb h2",
         f"|- ( {ante} -> ( X .x. Y ) e. B )"),
    ] + mul("a", "Y", "X", "h2", "xb") \
        + mul("c1", "( X .x. Y )", f"( {INV} ` X )", "xy", "xi") + [
        ("c2", "unitasscan3", "b t u i r h1 h2"),
        ("c", "breqtrd", "c1 c2"),
    ]


# IsUnit.dvd_mul_left.
A = ante3("X e. U", "Y e. B")
dvdsrmulunit = thm(
    "dvdsrmulunit", "IsUnit.dvd__mul__left", DUNITS,
    "An element divides a left associate of another element iff it divides "
    "that element.  In set.mm's convention this holds in every ring.",
    "b d t u", A, "( Z .|| ( X .x. Y ) <-> Z .|| Y )",
    unit_assoc(A)
    + imp_tr("f", A, "Z", "( X .x. Y )", "Y", "c", "l")
    + imp_tr("g", A, "Z", "Y", "( X .x. Y )", "a", "l") + [
        ("qed", "impbid", "f g"),
    ],
)

# IsUnit.mul_left_dvd.
unitmuldvdsr = thm(
    "unitmuldvdsr", "IsUnit.mul__left__dvd", DUNITS,
    "A left associate of an element divides another element iff that "
    "element does.  In set.mm's convention this holds in every ring.",
    "b d t u", A, "( ( X .x. Y ) .|| Z <-> Y .|| Z )",
    unit_assoc(A)
    + imp_tr("f", A, "Y", "( X .x. Y )", "Z", "a", "r")
    + imp_tr("g", A, "( X .x. Y )", "Y", "Z", "c", "r") + [
        ("qed", "impbid", "f g"),
    ],
)

# dvd_add.
A = ante3("X .|| Y", "X .|| Z")
C = f"( {A} /\\ ( x e. B /\\ y e. B ) )"
E = f"( ( x {T} X ) = Y /\\ ( y {T} X ) = Z )"
D = f"( {C} /\\ {E} )"
DV = ["$d x y B $.", "$d x y R $.", "$d x y X $.", "$d x y Y $.",
      "$d x y Z $.", "$d x y .|| $.", "$d x y .+ $."]
dvdsradd = thm(
    "dvdsradd", "dvd__add", RDVD,
    "An element dividing two elements divides their sum.",
    "b d p", A, "X .|| ( Y .+ Z )",
    eqid("t", T) + ring3(A) + xcl("xb", "X", "Y", "h1") + [
        ("e10", "dvdsr2", "b d t",
         f"|- ( X e. B -> ( X .|| Y <-> E. x e. B ( x {T} X ) = Y ) )"),
        ("e1", "syl", "xb e10"),
        ("w1", "mpbid", "h1 e1"),
        ("e20", "dvdsr2", "b d t",
         f"|- ( X e. B -> ( X .|| Z <-> E. y e. B ( y {T} X ) = Z ) )"),
        ("e2", "syl", "xb e20"),
        ("w2", "mpbid", "h2 e2"),
        ("w", "jca", "w1 w2"),
        ("ree", "reeanv", "",
         f"|- ( E. x e. B E. y e. B {E} <-> "
         f"( E. x e. B ( x {T} X ) = Y /\\ E. y e. B ( y {T} X ) = Z ) )"),
        ("ww", "sylibr", "w ree"),
        ("da", "simpll", "", f"|- ( {D} -> {A} )"),
        ("dr", "syl", "da r"),
        ("dxb", "syl", "da xb"),
        ("dx", "simplrl", "", f"|- ( {D} -> x e. B )"),
        ("dy", "simplrr", "", f"|- ( {D} -> y e. B )"),
        ("d1", "simprl", "", f"|- ( {D} -> ( x {T} X ) = Y )"),
        ("d2", "simprr", "", f"|- ( {D} -> ( y {T} X ) = Z )"),
        ("s0", "ringacl", "b p",
         "|- ( ( R e. Ring /\\ x e. B /\\ y e. B ) -> ( x .+ y ) e. B )"),
        ("s", "syl3anc", "dr dx dy s0"),
    ] + mul("m", "X", "( x .+ y )", "dxb", "s", op=T) + [
        ("di", "ringdird", "b p t dr dx dy dxb"),
        ("de", "oveq12d", "d1 d2",
         f"|- ( {D} -> ( ( x {T} X ) .+ ( y {T} X ) ) = ( Y .+ Z ) )"),
        ("dq", "eqtrd", "di de"),
        ("dm", "breqtrd", "m dq"),
        ("in", "ex", "dm"),
        ("lim", "rexlimdvva", "in"),
        ("qed", "mpd", "ww lim"),
    ],
    DV,
)


def negpair(ante, v, hv):
    """For ` v e. B ` : ` a : v .|| ( N ` v ) ` and
    ` c : ( N ` v ) .|| v ` under ` ante ` ."""
    return [
        ("a0", "dvdsrneg", "b d n",
         f"|- ( ( R e. Ring /\\ {v} e. B ) -> {v} .|| ( N ` {v} ) )"),
        ("a", "syl2anc", f"r {hv} a0"),
        ("g", "ringgrpd", "r"),
        ("nv0", "grpinvcl", "b n",
         f"|- ( ( R e. Grp /\\ {v} e. B ) -> ( N ` {v} ) e. B )"),
        ("nv", "syl2anc", f"g {hv} nv0"),
        ("c0", "dvdsrneg", "b d n",
         f"|- ( ( R e. Ring /\\ ( N ` {v} ) e. B ) -> "
         f"( N ` {v} ) .|| ( N ` ( N ` {v} ) ) )"),
        ("c1", "syl2anc", "r nv c0"),
        ("c20", "grpinvinv", "b n",
         f"|- ( ( R e. Grp /\\ {v} e. B ) -> ( N ` ( N ` {v} ) ) = {v} )"),
        ("c2", "syl2anc", f"g {hv} c20"),
        ("c", "breqtrd", "c1 c2"),
    ]


# dvd_neg.
A = "( R e. Ring /\\ Y e. B )"
PR2 = [
    ("r", "simpl", "", f"|- ( {A} -> R e. Ring )"),
    ("y", "simpr", "", f"|- ( {A} -> Y e. B )"),
]
dvdsrnegb = thm(
    "dvdsrnegb", "dvd__neg", RDVD,
    "An element divides the negative of an element iff it divides that "
    "element.  Compare ~ dvdsrneg .",
    "b d n", A, "( X .|| ( N ` Y ) <-> X .|| Y )",
    PR2 + negpair(A, "Y", "y")
    + imp_tr("f", A, "X", "( N ` Y )", "Y", "c", "l")
    + imp_tr("h", A, "X", "Y", "( N ` Y )", "a", "l") + [
        ("qed", "impbid", "f h"),
    ],
)

# neg_dvd.
A = "( R e. Ring /\\ X e. B )"
dvdsrnegbl = thm(
    "dvdsrnegbl", "neg__dvd", RDVD,
    "The negative of an element divides another element iff the element "
    "does.",
    "b d n", A, "( ( N ` X ) .|| Y <-> X .|| Y )",
    [
        ("r", "simpl", "", f"|- ( {A} -> R e. Ring )"),
        ("x", "simpr", "", f"|- ( {A} -> X e. B )"),
    ] + negpair(A, "X", "x")
    + imp_tr("f", A, "X", "( N ` X )", "Y", "a", "r")
    + imp_tr("h", A, "( N ` X )", "X", "Y", "c", "r") + [
        ("qed", "impbid", "f h"),
    ],
)


def negb(name, ante, x, y, hy, hr="r", n="n"):
    """` ( ante -> ( x .|| ( N ` y ) <-> x .|| y ) ) ` by ~ dvdsrnegb ."""
    return [
        (name + "0", "dvdsrnegb", f"b d {n}",
         f"|- ( ( R e. Ring /\\ {y} e. B ) -> "
         f"( {x} .|| ( {NG} ` {y} ) <-> {x} .|| {y} ) )"),
        (name, "syl2anc", f"{hr} {hy} {name}0"),
    ]


def subval(name, a, b, ha, hb, plus=P, minus=".-"):
    """` ( a .- b ) = ( a .+ ( N ` b ) ) ` ."""
    return [
        (name + "0", "grpsubval", "b p n m",
         f"|- ( ( {a} e. B /\\ {b} e. B ) -> "
         f"( {a} {minus} {b} ) = ( {a} {plus} ( {NG} ` {b} ) ) )"),
        (name, "syl2anc", f"{ha} {hb} {name}0"),
    ]


# dvd_sub.
A = ante3("X .|| Y", "X .|| Z")
dvdsrsub = thm(
    "dvdsrsub", "dvd__sub", RDVD,
    "An element dividing two elements divides their difference.",
    "b d m", A, "X .|| ( Y .- Z )",
    eqid("p", P) + eqid("n", NG) + ring3(A)
    + ycl("yb", A, "X", "Y", "h1") + ycl("zb", A, "X", "Z", "h2")
    + negb("nb", A, "X", "Z", "zb") + [
        ("nz", "mpbird", "h2 nb"),
        ("s0", "dvdsradd", "b d p",
         f"|- ( ( R e. Ring /\\ X .|| Y /\\ X .|| ( {NG} ` Z ) ) -> "
         f"X .|| ( Y {P} ( {NG} ` Z ) ) )"),
        ("s", "syl3anc", "r h1 nz s0"),
    ] + subval("e", "Y", "Z", "yb", "zb") + [
        ("qed", "breqtrrd", "s e"),
    ],
)

# dvd_add_left.
A = ante3("Y e. B", "X .|| Z")
dvdsraddl = thm(
    "dvdsraddl", "dvd__add__left", RDVD,
    "If an element divides ` Z ` , it divides ` ( Y .+ Z ) ` iff it "
    "divides ` Y ` .",
    "b d p", A, "( X .|| ( Y .+ Z ) <-> X .|| Y )",
    eqid("m", M) + ring3(A) + ycl("zb", A, "X", "Z", "h2") + [
        ("g", "ringgrpd", "r"),
        ("f0", "dvdsrsub", "b d m",
         f"|- ( ( R e. Ring /\\ X .|| ( Y .+ Z ) /\\ X .|| Z ) -> "
         f"X .|| ( ( Y .+ Z ) {M} Z ) )"),
        ("f1", "3com23", "f0"),
        ("f2", "3expia", "f1"),
        ("f4", "syl2anc", "r h2 f2"),
        ("e0", "grppncan", "b p m",
         f"|- ( ( R e. Grp /\\ Y e. B /\\ Z e. B ) -> "
         f"( ( Y .+ Z ) {M} Z ) = Y )"),
        ("e", "syl3anc", "g h1 zb e0"),
        ("f5", "breq2d", "e",
         f"|- ( {A} -> ( X .|| ( ( Y .+ Z ) {M} Z ) <-> X .|| Y ) )"),
        ("f", "sylibd", "f4 f5"),
        ("h0", "dvdsradd", "b d p",
         "|- ( ( R e. Ring /\\ X .|| Y /\\ X .|| Z ) -> "
         "X .|| ( Y .+ Z ) )"),
        ("h1x", "3com23", "h0"),
        ("h2x", "3expia", "h1x"),
        ("h", "syl2anc", "r h2 h2x"),
        ("qed", "impbid", "f h"),
    ],
)

# dvd_add_right.
A = ante3("X .|| Y", "Z e. B")
dvdsraddr = thm(
    "dvdsraddr", "dvd__add__right", RDVD,
    "If an element divides ` Y ` , it divides ` ( Y .+ Z ) ` iff it "
    "divides ` Z ` .",
    "b d p", A, "( X .|| ( Y .+ Z ) <-> X .|| Z )",
    ring3(A) + ycl("yb", A, "X", "Y", "h1") + [
        ("c0", "ringcom", "b p",
         "|- ( ( R e. Ring /\\ Y e. B /\\ Z e. B ) -> "
         "( Y .+ Z ) = ( Z .+ Y ) )"),
        ("c", "syl3anc", "r yb h2 c0"),
        ("b1", "breq2d", "c",
         f"|- ( {A} -> ( X .|| ( Y .+ Z ) <-> X .|| ( Z .+ Y ) ) )"),
        ("l0", "dvdsraddl", "b d p",
         "|- ( ( R e. Ring /\\ Z e. B /\\ X .|| Y ) -> "
         "( X .|| ( Z .+ Y ) <-> X .|| Z ) )"),
        ("l", "syl3anc", "r h2 h1 l0"),
        ("qed", "bitrd", "b1 l"),
    ],
)

# dvd_sub_left.
A = ante3("Y e. B", "X .|| Z")
dvdsrsubl = thm(
    "dvdsrsubl", "dvd__sub__left", RDVD,
    "If an element divides ` Z ` , it divides ` ( Y .- Z ) ` iff it "
    "divides ` Y ` .",
    "b d m", A, "( X .|| ( Y .- Z ) <-> X .|| Y )",
    eqid("p", P) + eqid("n", NG) + ring3(A)
    + ycl("zb", A, "X", "Z", "h2") + negb("nb", A, "X", "Z", "zb") + [
        ("nz", "mpbird", "h2 nb"),
    ] + subval("e", "Y", "Z", "h1", "zb") + [
        ("b1", "breq2d", "e",
         f"|- ( {A} -> ( X .|| ( Y .- Z ) <-> "
         f"X .|| ( Y {P} ( {NG} ` Z ) ) ) )"),
        ("l0", "dvdsraddl", "b d p",
         f"|- ( ( R e. Ring /\\ Y e. B /\\ X .|| ( {NG} ` Z ) ) -> "
         f"( X .|| ( Y {P} ( {NG} ` Z ) ) <-> X .|| Y ) )"),
        ("l", "syl3anc", "r h1 nz l0"),
        ("qed", "bitrd", "b1 l"),
    ],
)

# dvd_sub_right.
A = ante3("X .|| Y", "Z e. B")
dvdsrsubr = thm(
    "dvdsrsubr", "dvd__sub__right", RDVD,
    "If an element divides ` Y ` , it divides ` ( Y .- Z ) ` iff it "
    "divides ` Z ` .",
    "b d m", A, "( X .|| ( Y .- Z ) <-> X .|| Z )",
    eqid("p", P) + eqid("n", NG) + ring3(A)
    + ycl("yb", A, "X", "Y", "h1") + [
        ("g", "ringgrpd", "r"),
        ("nzb0", "grpinvcl", "b n",
         f"|- ( ( R e. Grp /\\ Z e. B ) -> ( {NG} ` Z ) e. B )"),
        ("nzb", "syl2anc", "g h2 nzb0"),
    ] + subval("e", "Y", "Z", "yb", "h2") + [
        ("b1", "breq2d", "e",
         f"|- ( {A} -> ( X .|| ( Y .- Z ) <-> "
         f"X .|| ( Y {P} ( {NG} ` Z ) ) ) )"),
        ("l0", "dvdsraddr", "b d p",
         f"|- ( ( R e. Ring /\\ X .|| Y /\\ ( {NG} ` Z ) e. B ) -> "
         f"( X .|| ( Y {P} ( {NG} ` Z ) ) <-> X .|| ( {NG} ` Z ) ) )"),
        ("l", "syl3anc", "r h1 nzb l0"),
    ] + negb("nb", A, "X", "Z", "h2") + [
        ("qed", "3bitrd", "b1 l nb"),
    ],
)

# dvd_sub_comm.
A = ante3("Y e. B", "Z e. B")
dvdsrsubcom = thm(
    "dvdsrsubcom", "dvd__sub__comm", RDVD,
    "An element divides ` ( Y .- Z ) ` iff it divides ` ( Z .- Y ) ` .",
    "b d m", A, "( X .|| ( Y .- Z ) <-> X .|| ( Z .- Y ) )",
    eqid("n", NG) + ring3(A) + [
        ("g", "ringgrpd", "r"),
        ("s", "grpsubcld", "b m g h1 h2"),
        ("i0", "grpinvsub", "b m n",
         f"|- ( ( R e. Grp /\\ Y e. B /\\ Z e. B ) -> "
         f"( {NG} ` ( Y .- Z ) ) = ( Z .- Y ) )"),
        ("i", "syl3anc", "g h1 h2 i0"),
        ("b1", "breq2d", "i",
         f"|- ( {A} -> ( X .|| ( {NG} ` ( Y .- Z ) ) <-> "
         f"X .|| ( Z .- Y ) ) )"),
    ] + negb("b2", A, "X", "( Y .- Z )", "s") + [
        ("qed", "bitr3d", "b2 b1"),
    ],
)


def selfrel(label, lean, text, hyps, op, concl, ref, refhyps, order):
    """Special cases of the add and sub lemmas with ` X .|| X ` ."""
    a = ante3("X e. B", "Y e. B")
    args = {"xx": "X .|| X", "h2": "Y e. B"}
    ante = f"( R e. Ring /\\ {args[order[0]]} /\\ {args[order[1]]} )"
    return thm(
        label, lean, RDVD, text, hyps, a, concl,
        ring3(a) + [
            ("xx0", "dvdsrid", "b d",
             "|- ( ( R e. Ring /\\ X e. B ) -> X .|| X )"),
            ("xx", "syl2anc", "r h1 xx0"),
            ("l0", ref, refhyps, f"|- ( {ante} -> {concl} )"),
            ("qed", "syl3anc", f"r {order[0]} {order[1]} l0"),
        ],
    )


dvdsraddsl = selfrel(
    "dvdsraddsl", "dvd__add__self__left",
    "An element divides its sum with ` Y ` iff it divides ` Y ` .",
    "b d p", ".+", "( X .|| ( X .+ Y ) <-> X .|| Y )",
    "dvdsraddr", "b d p", ("xx", "h2"),
)
dvdsraddsr = selfrel(
    "dvdsraddsr", "dvd__add__self__right",
    "An element divides the sum of ` Y ` with it iff it divides ` Y ` .",
    "b d p", ".+", "( X .|| ( Y .+ X ) <-> X .|| Y )",
    "dvdsraddl", "b d p", ("h2", "xx"),
)
dvdsrsubsl = selfrel(
    "dvdsrsubsl", "dvd__sub__self__left",
    "An element divides its difference with ` Y ` iff it divides ` Y ` .",
    "b d m", ".-", "( X .|| ( X .- Y ) <-> X .|| Y )",
    "dvdsrsubr", "b d m", ("xx", "h2"),
)
dvdsrsubsr = selfrel(
    "dvdsrsubsr", "dvd__sub__self__right",
    "An element divides the difference of ` Y ` and it iff it divides "
    "` Y ` .",
    "b d m", ".-", "( X .|| ( Y .- X ) <-> X .|| Y )",
    "dvdsrsubl", "b d m", ("h2", "xx"),
)

# Dvd.dvd.linear_comb.
A = ("( R e. Ring /\\ ( V e. B /\\ W e. B ) /\\ "
     "( X .|| Y /\\ X .|| Z ) )")
dvdsrlincom = thm(
    "dvdsrlincom", "Dvd.dvd.linear__comb", RDVD,
    "An element dividing two elements divides every combination of them "
    "with coefficients on the left.  In set.mm's convention this holds in "
    "every ring.",
    "b d p t", A, "X .|| ( ( V .x. Y ) .+ ( W .x. Z ) )",
    [
        ("r", "simp1", "", f"|- ( {A} -> R e. Ring )"),
        ("v", "simp2l", "", f"|- ( {A} -> V e. B )"),
        ("w", "simp2r", "", f"|- ( {A} -> W e. B )"),
        ("hy", "simp3l", "", f"|- ( {A} -> X .|| Y )"),
        ("hz", "simp3r", "", f"|- ( {A} -> X .|| Z )"),
        ("a0", "dvdsrmull", "b d t",
         "|- ( ( R e. Ring /\\ V e. B /\\ X .|| Y ) -> "
         "X .|| ( V .x. Y ) )"),
        ("a", "syl3anc", "r v hy a0"),
        ("c0", "dvdsrmull", "b d t",
         "|- ( ( R e. Ring /\\ W e. B /\\ X .|| Z ) -> "
         "X .|| ( W .x. Z ) )"),
        ("c", "syl3anc", "r w hz c0"),
        ("s0", "dvdsradd", "b d p",
         "|- ( ( R e. Ring /\\ X .|| ( V .x. Y ) /\\ X .|| ( W .x. Z ) ) "
         "-> X .|| ( ( V .x. Y ) .+ ( W .x. Z ) ) )"),
        ("qed", "syl3anc", "r a c s0"),
    ],
)

# mul_dvd_mul.
A = ante3("X .|| Y", "Z .|| W", ring="R e. CRing")
dvdsrmul12 = thm(
    "dvdsrmul12", "mul__dvd__mul", DBASIC,
    "In a commutative ring, divisibility is preserved by multiplying both "
    "sides.  Compare ~ dvdsrmul1 .",
    "b d t", A, "( X .x. Z ) .|| ( Y .x. W )",
    [
        ("c", "simp1", "", f"|- ( {A} -> R e. CRing )"),
        ("h1", "simp2", "", f"|- ( {A} -> X .|| Y )"),
        ("h2", "simp3", "", f"|- ( {A} -> Z .|| W )"),
        ("r0", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("r", "syl", "c r0"),
    ] + xcl("zb", "Z", "W", "h2") + ycl("yb", A, "X", "Y", "h1")
    + ycl("wb", A, "Z", "W", "h2") + [
        ("a0", "dvdsrmul1", "b d t",
         "|- ( ( R e. Ring /\\ Z e. B /\\ X .|| Y ) -> "
         "( X .x. Z ) .|| ( Y .x. Z ) )"),
        ("a", "syl3anc", "r zb h1 a0"),
        ("b0", "dvdsrmul1", "b d t",
         "|- ( ( R e. Ring /\\ Y e. B /\\ Z .|| W ) -> "
         "( Z .x. Y ) .|| ( W .x. Y ) )"),
        ("b1", "syl3anc", "r yb h2 b0"),
        ("k10", "crngcom", "b t",
         "|- ( ( R e. CRing /\\ Y e. B /\\ Z e. B ) -> "
         "( Y .x. Z ) = ( Z .x. Y ) )"),
        ("k1", "syl3anc", "c yb zb k10"),
        ("k20", "crngcom", "b t",
         "|- ( ( R e. CRing /\\ Y e. B /\\ W e. B ) -> "
         "( Y .x. W ) = ( W .x. Y ) )"),
        ("k2", "syl3anc", "c yb wb k20"),
        ("b2", "breqtrrd", "b1 k2"),
        ("b3", "breq1d", "k1",
         f"|- ( {A} -> ( ( Y .x. Z ) .|| ( Y .x. W ) <-> "
         f"( Z .x. Y ) .|| ( Y .x. W ) ) )"),
        ("bb", "mpbird", "b2 b3"),
    ] + dtr("qed", A, "( X .x. Z )", "( Y .x. Z )", "( Y .x. W )", "a",
            "bb"),
)

# dvd_mul_sub_mul.
A = ("( R e. CRing /\\ ( ( V e. B /\\ W e. B ) /\\ ( Y e. B /\\ Z e. B ) ) "
     "/\\ ( X .|| ( V .- W ) /\\ X .|| ( Y .- Z ) ) )")
S2 = "( ( V e. B /\\ W e. B ) /\\ ( Y e. B /\\ Z e. B ) )"
VY, VZ, WZ = "( V .x. Y )", "( V .x. Z )", "( W .x. Z )"
dvdsrmulsub = thm(
    "dvdsrmulsub", "dvd__mul__sub__mul", RDVD,
    "In a commutative ring, an element dividing ` ( V .- W ) ` and "
    "` ( Y .- Z ) ` divides ` ( ( V .x. Y ) .- ( W .x. Z ) ) ` .",
    "b d t m", A, f"X .|| ( {VY} .- {WZ} )",
    eqid("p", P) + [
        ("c", "simp1", "", f"|- ( {A} -> R e. CRing )"),
        ("s2", "simp2", "", f"|- ( {A} -> {S2} )"),
        ("v", "simplld", "s2"),
        ("w", "simplrd", "s2"),
        ("y", "simprld", "s2"),
        ("z", "simprrd", "s2"),
        ("h1", "simp3l", "", f"|- ( {A} -> X .|| ( V .- W ) )"),
        ("h2", "simp3r", "", f"|- ( {A} -> X .|| ( Y .- Z ) )"),
        ("r0", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("r", "syl", "c r0"),
        ("g", "ringgrpd", "r"),
        ("vy", "ringcld", "b t r v y"),
        ("vz", "ringcld", "b t r v z"),
        ("wz", "ringcld", "b t r w z"),
        ("vw", "grpsubcld", "b m g v w"),
        ("e10", "grpnpncan", "b p m",
         f"|- ( ( R e. Grp /\\ ( {VY} e. B /\\ {VZ} e. B /\\ {WZ} e. B ) ) "
         f"-> ( ( {VY} .- {VZ} ) {P} ( {VZ} .- {WZ} ) ) = "
         f"( {VY} .- {WZ} ) )"),
        ("e1", "syl13anc", "g vy vz wz e10"),
        ("e2", "ringsubdi", "b t m r v y z"),
        ("e3", "ringsubdir", "b t m r v w z"),
        ("e40", "crngcom", "b t",
         "|- ( ( R e. CRing /\\ ( V .- W ) e. B /\\ Z e. B ) -> "
         "( ( V .- W ) .x. Z ) = ( Z .x. ( V .- W ) ) )"),
        ("e4", "syl3anc", "c vw z e40"),
        ("e5", "eqtr3d", "e4 e3"),
        ("d10", "dvdsrmull", "b d t",
         "|- ( ( R e. Ring /\\ V e. B /\\ X .|| ( Y .- Z ) ) -> "
         "X .|| ( V .x. ( Y .- Z ) ) )"),
        ("d11", "syl3anc", "r v h2 d10"),
        ("d1", "breqtrd", "d11 e2"),
        ("d20", "dvdsrmull", "b d t",
         "|- ( ( R e. Ring /\\ Z e. B /\\ X .|| ( V .- W ) ) -> "
         "X .|| ( Z .x. ( V .- W ) ) )"),
        ("d21", "syl3anc", "r z h1 d20"),
        ("d2", "breqtrd", "d21 e5"),
        ("s0", "dvdsradd", "b d p",
         f"|- ( ( R e. Ring /\\ X .|| ( {VY} .- {VZ} ) /\\ "
         f"X .|| ( {VZ} .- {WZ} ) ) -> "
         f"X .|| ( ( {VY} .- {VZ} ) {P} ( {VZ} .- {WZ} ) ) )"),
        ("s", "syl3anc", "r d1 d2 s0"),
        ("qed", "breqtrd", "s e1"),
    ],
)

# isUnit_iff_forall_dvd.
A2 = "( ( R e. CRing /\\ X e. U ) /\\ y e. B )"
unitdvdsrall = thm(
    "unitdvdsrall", "isUnit__iff__forall__dvd", DUNITS,
    "In a commutative ring, an element is a unit iff it divides every "
    "element.  Compare ~ crngunit .",
    "b d u", "R e. CRing", "( X e. U <-> A. y e. B X .|| y )",
    eqid("o", ONE) + [
        ("r", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("fc", "simpll", "", f"|- ( {A2} -> R e. CRing )"),
        ("fr", "syl", "fc r"),
        ("fx", "simplr", "", f"|- ( {A2} -> X e. U )"),
        ("fy", "simpr", "", f"|- ( {A2} -> y e. B )"),
        ("fd0", "unitdvdsr", "b d u",
         "|- ( ( R e. Ring /\\ X e. U /\\ y e. B ) -> X .|| y )"),
        ("fd", "syl3anc", "fr fx fy fd0"),
        ("fa", "ralrimiva", "fd"),
        ("f", "ex", "fa"),
        ("o0", "ringidcl", "b o", f"|- ( R e. Ring -> {ONE} e. B )"),
        ("o1", "syl", "r o0"),
        ("q", "breq2", "",
         f"|- ( y = {ONE} -> ( X .|| y <-> X .|| {ONE} ) )"),
        ("rs", "rspcv", "q",
         f"|- ( {ONE} e. B -> ( A. y e. B X .|| y -> X .|| {ONE} ) )"),
        ("k", "syl", "o1 rs"),
        ("cu", "crngunit", "u o d",
         f"|- ( R e. CRing -> ( X e. U <-> X .|| {ONE} ) )"),
        ("h", "sylibrd", "k cu"),
        ("qed", "impbid", "f h"),
    ],
    ["$d y B $.", "$d y R $.", "$d y U $.", "$d y X $.", "$d y .|| $."],
)

ALL = [
    dvdsrmull, dvdsrfacr, dvdsr1l, unitdvdsr, dvdsreq, dvdsrn0,
    dvdsrmulunit, unitmuldvdsr, dvdsradd, dvdsrnegb, dvdsrnegbl, dvdsrsub,
    dvdsraddl, dvdsraddr, dvdsrsubl, dvdsrsubr, dvdsrsubcom, dvdsraddsl,
    dvdsraddsr, dvdsrsubsl, dvdsrsubsr, dvdsrlincom, dvdsrmul12,
    dvdsrmulsub, unitdvdsrall,
]
