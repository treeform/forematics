"""Second round of ordered ring facts: two-factor bounds and strict signs."""
AUTHOR = "opus"
MRING = "Mathlib.Algebra.Order.Ring.Unbundled.Basic"
MGWZD = "Mathlib.Algebra.Order.GroupWithZero.Defs"
MGWZ = "Mathlib.Algebra.Order.GroupWithZero.Basic"
MNAT = "Mathlib.Algebra.Order.Monoid.NatCast"

RB = "|- B = ( Base ` R )"
RT = "|- .x. = ( .r ` R )"
RZ = "|- .0. = ( 0g ` R )"
RL = "|- .<_ = ( le ` R )"
RS = "|- .< = ( lt ` R )"
RO = "|- .1. = ( 1r ` R )"
RR = "|- ( ph -> R e. oRing )"
RD = "|- ( ph -> R e. DivRing )"
RX = "|- ( ph -> X e. B )"
RY = "|- ( ph -> Y e. B )"
RW = "|- ( ph -> Z e. B )"
RU = "|- ( ph -> W e. B )"
NV = "( invg ` R )"
MI = "( -g ` R )"
LE = "( le ` R )"
FN = {"X": "x", "Y": "y", "Z": "w", "W": "u", ".1.": "ub", ".0.": "zb"}


def rthm(label, lean, module, text, hyps, concl, steps, one=False):
    """Packs one deduction form ordered ring theorem."""
    base = [("b", RB), ("t", RT), ("z", RZ), ("l", RL)]
    if one:
        base.append(("o", RO))
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=base + [("r", RR)] + hyps, concl=f"|- ( ph -> {concl} )",
        steps=steps,
    )


def rstart():
    """Returns steps giving the ring, the group, zero and the poset."""
    return [
        ("rgi", "orngring", "", "|- ( R e. oRing -> R e. Ring )"),
        ("rg", "syl", "r rgi"),
        ("ogi", "orngogrp", "", "|- ( R e. oRing -> R e. oGrp )"),
        ("og", "syl", "r ogi"),
        ("gri", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("gr", "syl", "rg gri"),
        ("zi", "grpidcl", "b z", "|- ( R e. Grp -> .0. e. B )"),
        ("zb", "syl", "gr zi"),
        ("io", "isogrp", "",
         "|- ( R e. oGrp <-> ( R e. Grp /\\ R e. oMnd ) )"),
        ("om", "simprbi", "io"),
        ("mo", "syl", "og om"),
        ("ot", "omndtos", "", "|- ( R e. oMnd -> R e. Toset )"),
        ("ts", "syl", "mo ot"),
        ("tpi", "tospos", "", "|- ( R e. Toset -> R e. Poset )"),
        ("po", "syl", "ts tpi"),
        ("ni", "eqid", "", f"|- {NV} = {NV}"),
        ("mm", "eqid", "", f"|- {MI} = {MI}"),
    ]


def one():
    """Returns the step giving .1. e. B."""
    return [
        ("ui", "ringidcl", "b o", "|- ( R e. Ring -> .1. e. B )"),
        ("ub", "syl", "rg ui"),
    ]


def mcl(name, a, b, fa, fb):
    """Returns closure steps of a ring product."""
    return [
        (name + "i", "ringcl", "b t", f"|- ( ( R e. Ring /\\ {a} e. B /\\ "
         f"{b} e. B ) -> ( {a} .x. {b} ) e. B )"),
        (name, "syl3anc", f"rg {fa} {fb} {name}i"),
    ]


def ncl(name, a, fa):
    """Returns closure steps of a negation."""
    return [
        (name + "i", "grpinvcl", "b ni", f"|- ( ( R e. Grp /\\ {a} e. B ) "
         f"-> ( {NV} ` {a} ) e. B )"),
        (name, "syl2anc", f"gr {fa} {name}i"),
    ]


def tr(name, a, b, c, fa, fb, fc):
    """Returns a transitivity step in deduction form."""
    return [
        (name + "i", "postr", "b l", f"|- ( ( R e. Poset /\\ ( {a} e. B /\\ "
         f"{b} e. B /\\ {c} e. B ) ) -> ( ( {a} .<_ {b} /\\ {b} .<_ {c} ) "
         f"-> {a} .<_ {c} ) )"),
        (name, "syl13anc", f"po {fa} {fb} {fc} {name}i"),
    ]


def mono(name, kind, mult, lo, hi, hle, hsign):
    """Returns one monotonicity step for multiplication by ` mult ` ."""
    fl, fh, fm = FN[lo], FN[hi], FN[mult]
    if kind == "l":
        return (name, "ornglmulle", f"b t z r {fl} {fh} {fm} l {hle} {hsign}",
                f"|- ( ph -> ( {mult} .x. {lo} ) .<_ ( {mult} .x. {hi} ) )")
    if kind == "r":
        return (name, "orngrmulle", f"b t z r {fl} {fh} {fm} l {hle} {hsign}",
                f"|- ( ph -> ( {lo} .x. {mult} ) .<_ ( {hi} .x. {mult} ) )")
    if kind == "ln":
        return (name, "ornglmullen", f"b t z l r {fl} {fh} {fm} {hle} "
                f"{hsign}",
                f"|- ( ph -> ( {mult} .x. {hi} ) .<_ ( {mult} .x. {lo} ) )")
    return (name, "orngrmullen", f"b t z l r {fl} {fh} {fm} {hle} {hsign}",
            f"|- ( ph -> ( {hi} .x. {mult} ) .<_ ( {lo} .x. {mult} ) )")


def chain(label, lean, module, text, hyps, pa, pb, pc, s1, s2):
    """Builds ( pa ) .<_ ( pc ) through ( pb ) from two monotone steps."""
    prods = [f"( {p} .x. {q} )" for p, q in (pa, pb, pc)]
    cls = []
    for name, (p, q) in zip(("pa", "pb", "pc"), (pa, pb, pc)):
        cls += mcl(name, p, q, FN[p], FN[q])
    return rthm(
        label, lean, module, text,
        [("x", RX), ("y", RY), ("w", RW), ("u", RU)] + hyps,
        f"{prods[0]} .<_ {prods[2]}",
        rstart() + cls + [
            mono("s1", *s1), mono("s2", *s2),
        ] + tr("tt", prods[0], prods[1], prods[2], "pa", "pb", "pc") + [
            ("qed", "mp2and", "s1 s2 tt"),
        ],
    )


def le(a, b):
    """Returns a deduction form comparison hypothesis."""
    return f"|- ( ph -> {a} .<_ {b} )"


orngmulle12a = chain(
    "orngmulle12a", "mul__le__mul__of__nonneg", MGWZD,
    "In an ordered ring, multiply two comparisons when the smaller left "
    "factor and the larger right factor are nonnegative.",
    [("h", le("X", "Y")), ("k", le("Z", "W")), ("m", le(".0.", "X")),
     ("n", le(".0.", "W"))],
    ("X", "Z"), ("X", "W"), ("Y", "W"),
    ("l", "X", "Z", "W", "k", "m"), ("r", "W", "X", "Y", "h", "n"),
)

orngmulle12b = chain(
    "orngmulle12b", "mul__le__mul__of__nonneg'", MGWZD,
    "In an ordered ring, multiply two comparisons when the smaller right "
    "factor and the larger left factor are nonnegative.  Mathlib also "
    "names this form mul__le__mul .",
    [("h", le("X", "Y")), ("k", le("Z", "W")), ("m", le(".0.", "Z")),
     ("n", le(".0.", "Y"))],
    ("X", "Z"), ("Y", "Z"), ("Y", "W"),
    ("r", "Z", "X", "Y", "h", "m"), ("l", "Y", "Z", "W", "k", "n"),
)

orngmulle12c = chain(
    "orngmulle12c", "mul__le__mul__of__nonneg__of__nonpos", MRING,
    "In an ordered ring, bound a product with a nonpositive right factor "
    "when the smaller left factor is nonnegative.",
    [("h", le("Z", "X")), ("k", le("Y", "W")), ("m", le(".0.", "Z")),
     ("n", le("Y", ".0."))],
    ("X", "Y"), ("Z", "Y"), ("Z", "W"),
    ("rn", "Y", "Z", "X", "h", "n"), ("l", "Z", "Y", "W", "k", "m"),
)

orngmulle12d = chain(
    "orngmulle12d", "mul__le__mul__of__nonneg__of__nonpos'", MRING,
    "In an ordered ring, bound a product by one with a nonpositive right "
    "factor when the larger left factor is nonnegative.",
    [("h", le("Z", "X")), ("k", le("Y", "W")), ("m", le(".0.", "X")),
     ("n", le("W", ".0."))],
    ("X", "Y"), ("X", "W"), ("Z", "W"),
    ("l", "X", "Y", "W", "k", "m"), ("rn", "W", "Z", "X", "h", "n"),
)

orngmulle12e = chain(
    "orngmulle12e", "mul__le__mul__of__nonpos__of__nonneg", MRING,
    "In an ordered ring, bound a product with a nonnegative right factor "
    "by one with a nonpositive left factor.",
    [("h", le("X", "Z")), ("k", le("W", "Y")), ("m", le("Z", ".0.")),
     ("n", le(".0.", "Y"))],
    ("X", "Y"), ("Z", "Y"), ("Z", "W"),
    ("r", "Y", "X", "Z", "h", "n"), ("ln", "Z", "W", "Y", "k", "m"),
)

orngmulle12f = chain(
    "orngmulle12f", "mul__le__mul__of__nonpos__of__nonneg''", MRING,
    "In an ordered ring, bound a product with a nonpositive left factor "
    "by one with a nonnegative right factor.",
    [("h", le("X", "Z")), ("k", le("W", "Y")), ("m", le("X", ".0.")),
     ("n", le(".0.", "W"))],
    ("X", "Y"), ("X", "W"), ("Z", "W"),
    ("ln", "X", "W", "Y", "k", "m"), ("r", "W", "X", "Z", "h", "n"),
)

orngmulle12g = chain(
    "orngmulle12g", "mul__le__mul__of__nonpos__of__nonpos", MRING,
    "In an ordered ring, multiplication of nonpositive factors reverses "
    "both comparisons, here with the smaller left factor and the larger "
    "right factor nonpositive.",
    [("h", le("Z", "X")), ("k", le("W", "Y")), ("m", le("Z", ".0.")),
     ("n", le("Y", ".0."))],
    ("X", "Y"), ("Z", "Y"), ("Z", "W"),
    ("rn", "Y", "Z", "X", "h", "n"), ("ln", "Z", "W", "Y", "k", "m"),
)

orngmulle12h = chain(
    "orngmulle12h", "mul__le__mul__of__nonpos__of__nonpos'", MRING,
    "In an ordered ring, multiplication of nonpositive factors reverses "
    "both comparisons, here with the larger left factor and the smaller "
    "right factor nonpositive.",
    [("h", le("Z", "X")), ("k", le("W", "Y")), ("m", le("X", ".0.")),
     ("n", le("W", ".0."))],
    ("X", "Y"), ("X", "W"), ("Z", "W"),
    ("ln", "X", "W", "Y", "k", "m"), ("rn", "W", "Z", "X", "h", "n"),
)


def onemuln(label, lean, text, ge, left):
    """Builds comparisons of a nonpositive X with products by Y against 1."""
    if ge:
        k, lo, hi = le(".1.", "Y"), ".1.", "Y"
    else:
        k, lo, hi = le("Y", ".1."), "Y", ".1."
    if left:
        kind, prod, idm = "rn", "( Y .x. X )", "ringlidm"
        unit = "( .1. .x. X )"
    else:
        kind, prod, idm = "ln", "( X .x. Y )", "ringridm"
        unit = "( X .x. .1. )"
    if ge:
        concl, last = f"{prod} .<_ X", ("breqtrd", "a e")
    else:
        concl, last = f"X .<_ {prod}", ("eqbrtrrd", "e a")
    return rthm(
        label, lean, MRING, text,
        [("x", RX), ("y", RY), ("h", le("X", ".0.")), ("k", k)],
        concl,
        rstart() + one() + [
            mono("a", kind, "X", lo, hi, "k", "h"),
            ("ei", idm, "b t o",
             f"|- ( ( R e. Ring /\\ X e. B ) -> {unit} = X )"),
            ("e", "syl2anc", "rg x ei"),
            ("qed",) + last,
        ],
        one=True,
    )


orngmulle1ln = onemuln(
    "orngmulle1ln", "le__mul__of__le__one__left",
    "In an ordered ring, a nonpositive element is below its product with "
    "an element below the unity on the left.  Compare ~ orngmulle1l .",
    False, True,
)

orngmulge1ln = onemuln(
    "orngmulge1ln", "mul__le__of__one__le__left",
    "In an ordered ring, the product of an element above the unity with "
    "a nonpositive element on the right is below that element.  Compare "
    "~ orngmulge1l .",
    True, True,
)

orngmulle1rn = onemuln(
    "orngmulle1rn", "le__mul__of__le__one__right",
    "In an ordered ring, a nonpositive element is below its product with "
    "an element below the unity on the right.  Compare ~ orngmulle1r .",
    False, False,
)

orngmulge1rn = onemuln(
    "orngmulge1rn", "mul__le__of__one__le__right",
    "In an ordered ring, the product of a nonpositive element with an "
    "element above the unity on the right is below the first element.  "
    "Compare ~ orngmulge1r .",
    True, False,
)

TWO = "( .1. .+ .1. )"
FB = "( Base ` F )"


def two(label, lean, text, ref, concl, args):
    """Builds a closed comparison of two written as the unity plus itself."""
    return dict(
        label=label, lean=lean, module=MNAT, text=text,
        hyps=[("z", "|- .0. = ( 0g ` F )"), ("o", "|- .1. = ( 1r ` F )"),
              ("l", "|- .<_ = ( le ` F )"), ("p", "|- .+ = ( +g ` F )")],
        concl=f"|- ( F e. oRing -> {concl} )",
        steps=[
            ("bb", "eqid", "", f"|- {FB} = {FB}"),
            ("ogi", "orngogrp", "", "|- ( F e. oRing -> F e. oGrp )"),
            ("io", "isogrp", "",
             "|- ( F e. oGrp <-> ( F e. Grp /\\ F e. oMnd ) )"),
            ("om", "simprbi", "io"),
            ("mo", "syl", "ogi om"),
            ("rgi", "orngring", "", "|- ( F e. oRing -> F e. Ring )"),
            ("ui", "ringidcl", "bb o", f"|- ( F e. Ring -> .1. e. {FB} )"),
            ("ub", "syl", "rgi ui"),
            ("p1", "orng0le1", "z o l", "|- ( F e. oRing -> .0. .<_ .1. )"),
            ("qed", ref, args, f"|- ( F e. oRing -> {concl} )"),
        ],
    )


orng0le2 = two(
    "orng0le2", "zero__le__two",
    f"In an ordered ring, two, written as ` {TWO} ` , is nonnegative.",
    "omndaddge0", f".0. .<_ {TWO}", "bb l p z mo ub ub p1 p1",
)

orng1le2 = two(
    "orng1le2", "one__le__two",
    f"In an ordered ring, the unity is below two, written as ` {TWO} ` .",
    "omndleadd", f".1. .<_ {TWO}", "bb l p z mo ub ub p1",
)


def sthm(label, lean, module, text, hyps, concl, steps):
    """Packs one deduction form ordered division ring theorem."""
    base = [("b", RB), ("t", RT), ("z", RZ), ("s", RS), ("r", RR),
            ("d", RD)]
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=base + hyps, concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def lt(a, b):
    """Returns a deduction form strict comparison hypothesis."""
    return f"|- ( ph -> {a} .< {b} )"


def npos(name, a, fa, fh):
    """Returns steps giving .0. .< ( N ` a ) from a .< .0. ."""
    return [
        (name + "i", "ogrpinvgt0", "b s ni z", f"|- ( ( R e. oGrp /\\ {a} "
         f"e. B ) -> ( .0. .< ( {NV} ` {a} ) <-> {a} .< .0. ) )"),
        (name + "b", "syl2anc", f"og {fa} {name}i"),
        (name, "mpbird", f"{fh} {name}b"),
    ]


def sstart():
    """Returns the ring steps of an ordered division ring."""
    return [
        ("rgi", "orngring", "", "|- ( R e. oRing -> R e. Ring )"),
        ("rg", "syl", "r rgi"),
        ("ogi", "orngogrp", "", "|- ( R e. oRing -> R e. oGrp )"),
        ("og", "syl", "r ogi"),
        ("gri", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("gr", "syl", "rg gri"),
        ("ni", "eqid", "", f"|- {NV} = {NV}"),
    ]


NX, NY, NZ = f"( {NV} ` X )", f"( {NV} ` Y )", f"( {NV} ` Z )"
NXY = f"( {NV} ` ( X .x. Y ) )"


def mulneg(label, lean, text, left):
    """Builds ( X .x. Y ) .< .0. from factors of opposite strict sign."""
    if left:
        hyps = [("h", lt(".0.", "X")), ("k", lt("Y", ".0."))]
        neg = ncl("ny", "Y", "y") + npos("py", "Y", "y", "k") + [
            ("m", "orngmullt", "b t z s r d x ny h py",
             f"|- ( ph -> .0. .< ( X .x. {NY} ) )"),
            ("e", "ringmneg2", "b t ni rg x y",
             f"|- ( ph -> ( X .x. {NY} ) = {NXY} )"),
        ]
    else:
        hyps = [("h", lt("X", ".0.")), ("k", lt(".0.", "Y"))]
        neg = ncl("nx", "X", "x") + npos("px", "X", "x", "h") + [
            ("m", "orngmullt", "b t z s r d nx y px k",
             f"|- ( ph -> .0. .< ( {NX} .x. Y ) )"),
            ("e", "ringmneg1", "b t ni rg x y",
             f"|- ( ph -> ( {NX} .x. Y ) = {NXY} )"),
        ]
    return sthm(
        label, lean, MGWZ, text, [("x", RX), ("y", RY)] + hyps,
        "( X .x. Y ) .< .0.",
        sstart() + mcl("xy", "X", "Y", "x", "y") + neg + [
            ("m2", "breqtrd", "m e"),
            ("ci", "ogrpinvgt0", "b s ni z", f"|- ( ( R e. oGrp /\\ "
             f"( X .x. Y ) e. B ) -> ( .0. .< {NXY} <-> ( X .x. Y ) .< "
             f".0. ) )"),
            ("c", "syl2anc", "og xy ci"),
            ("qed", "mpbid", "m2 c"),
        ],
    )


orngmullt0 = mulneg(
    "orngmullt0", "mul__neg__of__pos__of__neg",
    "In an ordered division ring, the product of a positive and a "
    "negative element is negative.  Compare ~ orngmulle0 .",
    True,
)

orngmullt0r = mulneg(
    "orngmullt0r", "mul__neg__of__neg__of__pos",
    "In an ordered division ring, the product of a negative and a "
    "positive element is negative.  Compare ~ orngmulle0r .",
    False,
)

orngmulgt0n = sthm(
    "orngmulgt0n", "mul__pos__of__neg__of__neg", MRING,
    "In an ordered division ring, the product of two negative elements is "
    "positive.  Compare ~ orngmulge0n .",
    [("x", RX), ("y", RY), ("h", lt("X", ".0.")), ("k", lt("Y", ".0."))],
    ".0. .< ( X .x. Y )",
    sstart() + ncl("nx", "X", "x") + ncl("ny", "Y", "y") +
    npos("px", "X", "x", "h") + npos("py", "Y", "y", "k") + [
        ("m", "orngmullt", "b t z s r d nx ny px py",
         f"|- ( ph -> .0. .< ( {NX} .x. {NY} ) )"),
        ("e", "ringm2neg", "b t ni rg x y",
         f"|- ( ph -> ( {NX} .x. {NY} ) = ( X .x. Y ) )"),
        ("qed", "breqtrd", "m e"),
    ],
)


def mulltn(label, lean, text, left):
    """Builds the strict antitone multiplication by a negative element."""
    if left:
        big, small = "( Z .x. X )", "( Z .x. Y )"
        mono_ = ("ornglmullt", "b t z r x y nz s d h pz",
                 f"( {NZ} .x. X )", f"( {NZ} .x. Y )")
        neg = "ringmneg1"
        ex = ("b t ni rg w x", "b t ni rg w y")
        cls = mcl("zx", "Z", "X", "w", "x") + mcl("zy", "Z", "Y", "w", "y")
        concl = "( Z .x. Y ) .< ( Z .x. X )"
    else:
        big, small = "( X .x. Z )", "( Y .x. Z )"
        mono_ = ("orngrmullt", "b t z r x y nz s d h pz",
                 f"( X .x. {NZ} )", f"( Y .x. {NZ} )")
        neg = "ringmneg2"
        ex = ("b t ni rg x w", "b t ni rg y w")
        cls = mcl("zx", "X", "Z", "x", "w") + mcl("zy", "Y", "Z", "y", "w")
        concl = "( Y .x. Z ) .< ( X .x. Z )"
    nb, ns = f"( {NV} ` {big} )", f"( {NV} ` {small} )"
    return sthm(
        label, lean, MRING, text,
        [("x", RX), ("y", RY), ("w", RW), ("h", lt("X", "Y")),
         ("k", lt("Z", ".0."))],
        concl,
        sstart() + [("mm", "eqid", "", f"|- {MI} = {MI}")] +
        ncl("nz", "Z", "w") + npos("pz", "Z", "w", "k") + cls +
        ncl("nb", big, "zx") + ncl("ns", small, "zy") + [
            ("a", mono_[0], mono_[1],
             f"|- ( ph -> {mono_[2]} .< {mono_[3]} )"),
            ("e1", neg, ex[0], f"|- ( ph -> {mono_[2]} = {nb} )"),
            ("e2", neg, ex[1], f"|- ( ph -> {mono_[3]} = {ns} )"),
            ("a2", "3brtr3d", "a e1 e2", f"|- ( ph -> {nb} .< {ns} )"),
            ("c1i", "ogrpsubgt0", "b s z mm", f"|- ( ( R e. oGrp /\\ {ns} "
             f"e. B /\\ {nb} e. B ) -> ( .0. .< ( {ns} {MI} {nb} ) <-> "
             f"{nb} .< {ns} ) )"),
            ("c1", "syl3anc", "og ns nb c1i"),
            ("a3", "mpbird", "a2 c1"),
            ("abi", "ringabl", "", "|- ( R e. Ring -> R e. Abel )"),
            ("ab", "syl", "rg abi"),
            ("e3", "ablsub2inv", "b mm ni ab zy zx",
             f"|- ( ph -> ( {ns} {MI} {nb} ) = ( {big} {MI} {small} ) )"),
            ("a4", "breqtrd", "a3 e3"),
            ("c2i", "ogrpsubgt0", "b s z mm", f"|- ( ( R e. oGrp /\\ {big} "
             f"e. B /\\ {small} e. B ) -> ( .0. .< ( {big} {MI} {small} ) "
             f"<-> {small} .< {big} ) )"),
            ("c2", "syl3anc", "og zx zy c2i"),
            ("qed", "mpbid", "a4 c2"),
        ],
    )


ornglmulltn = mulltn(
    "ornglmulltn", "mul__lt__mul__of__neg__left",
    "In an ordered division ring, multiplication on the left by a "
    "negative element reverses strict comparison.  Compare ~ ornglmullt .",
    True,
)

orngrmulltn = mulltn(
    "orngrmulltn", "mul__lt__mul__of__neg__right",
    "In an ordered division ring, multiplication on the right by a "
    "negative element reverses strict comparison.  Compare ~ orngrmullt .",
    False,
)

XX = "( X .x. X )"

orngsqrgt0 = sthm(
    "orngsqrgt0", "mul__self__pos", MRING,
    "In an ordered division ring, a square is positive iff the element "
    "is nonzero.  Compare ~ orngsqr .",
    [("x", RX)],
    f"( .0. .< {XX} <-> X =/= .0. )",
    sstart() + mcl("xx", "X", "X", "x", "x") + [
        ("ll", "eqid", "", f"|- {LE} = {LE}"),
        ("zi", "grpidcl", "b z", "|- ( R e. Grp -> .0. e. B )"),
        ("zb", "syl", "gr zi"),
        ("qi", "orngsqr", "b ll z t", f"|- ( ( R e. oRing /\\ X e. B ) -> "
         f".0. {LE} {XX} )"),
        ("q", "syl2anc", "r x qi"),
        ("pvi", "pltval", "ll s", f"|- ( ( R e. oRing /\\ .0. e. B /\\ "
         f"{XX} e. B ) -> ( .0. .< {XX} <-> ( .0. {LE} {XX} /\\ .0. =/= "
         f"{XX} ) ) )"),
        ("pv", "syl3anc", "r zb xx pvi"),
        ("bt", "biantrurd", "q", f"|- ( ph -> ( .0. =/= {XX} <-> ( .0. "
         f"{LE} {XX} /\\ .0. =/= {XX} ) ) )"),
        ("s1", "bitr4d", "pv bt"),
        ("nc", "necom", "", f"|- ( .0. =/= {XX} <-> {XX} =/= .0. )"),
        ("s2", "bitrdi", "s1 nc"),
        ("mz", "drngmulne0", "b z t d x x", f"|- ( ph -> ( {XX} =/= .0. "
         "<-> ( X =/= .0. /\\ X =/= .0. ) ) )"),
        ("s3", "bitrd", "s2 mz"),
        ("an", "anidm", "", "|- ( ( X =/= .0. /\\ X =/= .0. ) <-> "
         "X =/= .0. )"),
        ("qed", "bitrdi", "s3 an"),
    ],
)

FT = "( .r ` F )"
FL = "( le ` F )"


def fthm(label, lean, text, hyps, concl, steps, module=MGWZ):
    """Packs one deduction form ordered field theorem."""
    base = [("b", "|- B = ( Base ` F )"), ("z", "|- .0. = ( 0g ` F )"),
            ("s", "|- .< = ( lt ` F )"), ("i", "|- I = ( invr ` F )"),
            ("r", "|- ( ph -> F e. oField )")]
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=base + hyps, concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def fstart():
    """Returns steps giving the ordered ring and the division ring."""
    return [
        ("fi", "ofldfld", "", "|- ( F e. oField -> F e. Field )"),
        ("fl", "syl", "r fi"),
        ("dri", "isfld", "",
         "|- ( F e. Field <-> ( F e. DivRing /\\ F e. CRing ) )"),
        ("dr1", "simplbi", "dri"),
        ("dr", "syl", "fl dr1"),
        ("ori", "isofld", "",
         "|- ( F e. oField <-> ( F e. Field /\\ F e. oRing ) )"),
        ("or1", "simprbi", "ori"),
        ("or", "syl", "r or1"),
        ("rgi", "orngring", "", "|- ( F e. oRing -> F e. Ring )"),
        ("rg", "syl", "or rgi"),
        ("gri", "ringgrp", "", "|- ( F e. Ring -> F e. Grp )"),
        ("gr", "syl", "rg gri"),
        ("zi", "grpidcl", "b z", "|- ( F e. Grp -> .0. e. B )"),
        ("zb", "syl", "gr zi"),
        ("tt", "eqid", "", f"|- {FT} = {FT}"),
        ("ll", "eqid", "", f"|- {FL} = {FL}"),
        ("oo", "eqid", "", "|- ( 1r ` F ) = ( 1r ` F )"),
    ]


def invpos(p, a, ia, fa, fa0, fia, fia0):
    """Returns steps giving ( ph -> ( .0. .< a -> .0. .< ia ) )."""
    ps = f"( ph /\\ .0. .< {a} )"
    one = "( 1r ` F )"
    q = f"( {ia} {FT} {ia} )"
    return [
        (p + "q0", "orngsqr", "b ll z tt", f"|- ( ( F e. oRing /\\ {ia} e. B "
         f") -> .0. {FL} {q} )"),
        (p + "q1", "syl2anc", f"or {fia} {p}q0"),
        (p + "q", "adantr", f"{p}q1", f"|- ( {ps} -> .0. {FL} {q} )"),
        (p + "c0", "ringcl", "b tt", f"|- ( ( F e. Ring /\\ {ia} e. B /\\ "
         f"{ia} e. B ) -> {q} e. B )"),
        (p + "c1", "syl3anc", f"rg {fia} {fia} {p}c0"),
        (p + "c", "adantr", f"{p}c1", f"|- ( {ps} -> {q} e. B )"),
        (p + "ar", "adantr", "or", f"|- ( {ps} -> F e. oRing )"),
        (p + "aa", "adantr", fa, f"|- ( {ps} -> {a} e. B )"),
        (p + "le0", "pltle", "ll s", f"|- ( ( F e. oRing /\\ .0. e. B /\\ "
         f"{a} e. B ) -> ( .0. .< {a} -> .0. {FL} {a} ) )"),
        (p + "le1", "syl3anc", f"or zb {fa} {p}le0"),
        (p + "le", "imp", f"{p}le1"),
        (p + "m0", "orngmul", "b ll z tt", f"|- ( ( F e. oRing /\\ ( {a} e. "
         f"B /\\ .0. {FL} {a} ) /\\ ( {q} e. B /\\ .0. {FL} {q} ) ) -> .0. "
         f"{FL} ( {a} {FT} {q} ) )"),
        (p + "m", "syl122anc", f"{p}ar {p}aa {p}le {p}c {p}q {p}m0"),
        (p + "e0", "ringass", "b tt", f"|- ( ( F e. Ring /\\ ( {a} e. B /\\ "
         f"{ia} e. B /\\ {ia} e. B ) ) -> ( ( {a} {FT} {ia} ) {FT} {ia} ) "
         f"= ( {a} {FT} {q} ) )"),
        (p + "e1", "syl13anc", f"rg {fa} {fia} {fia} {p}e0"),
        (p + "e2", "drnginvrr", "b z tt oo i", f"|- ( ( F e. DivRing /\\ {a} "
         f"e. B /\\ {a} =/= .0. ) -> ( {a} {FT} {ia} ) = {one} )"),
        (p + "e3", "syl3anc", f"dr {fa} {fa0} {p}e2"),
        (p + "e4", "oveq1d", f"{p}e3", f"|- ( ph -> ( ( {a} {FT} {ia} ) "
         f"{FT} {ia} ) = ( {one} {FT} {ia} ) )"),
        (p + "e5", "ringlidm", "b tt oo", f"|- ( ( F e. Ring /\\ {ia} e. B "
         f") -> ( {one} {FT} {ia} ) = {ia} )"),
        (p + "e6", "syl2anc", f"rg {fia} {p}e5"),
        (p + "e8", "eqtrd", f"{p}e4 {p}e6"),
        (p + "e7", "eqtr3d", f"{p}e1 {p}e8",
         f"|- ( ph -> ( {a} {FT} {q} ) = {ia} )"),
        (p + "e", "adantr", f"{p}e7",
         f"|- ( {ps} -> ( {a} {FT} {q} ) = {ia} )"),
        (p + "g", "breqtrd", f"{p}m {p}e"),
        (p + "n0", "necomd", fia0),
        (p + "n", "adantr", f"{p}n0", f"|- ( {ps} -> .0. =/= {ia} )"),
        (p + "v0", "pltval", "ll s", f"|- ( ( F e. oRing /\\ .0. e. B /\\ "
         f"{ia} e. B ) -> ( .0. .< {ia} <-> ( .0. {FL} {ia} /\\ .0. =/= "
         f"{ia} ) ) )"),
        (p + "v1", "syl3anc", f"or zb {fia} {p}v0"),
        (p + "v", "adantr", f"{p}v1", f"|- ( {ps} -> ( .0. .< {ia} <-> "
         f"( .0. {FL} {ia} /\\ .0. =/= {ia} ) ) )"),
        (p + "w", "mpbir2and", f"{p}g {p}n {p}v"),
        (p, "ex", f"{p}w"),
    ]


IX = "( I ` X )"
IIX = "( I ` ( I ` X ) )"
X0 = ("x0", "|- ( ph -> X =/= .0. )")


def invcl():
    """Returns closure and nonzero steps of the inverse of X."""
    return [
        ("ix", "drnginvrcld", "b z i dr x x0", f"|- ( ph -> {IX} e. B )"),
        ("in0", "drnginvrn0", "b z i", f"|- ( ( F e. DivRing /\\ X e. B /\\ "
         f"X =/= .0. ) -> {IX} =/= .0. )"),
        ("ix0", "syl3anc", "dr x x0 in0"),
    ]


ofldinvgt0 = fthm(
    "ofldinvgt0", "inv__pos",
    "In an ordered field, the inverse of a nonzero element is positive "
    "iff the element is positive.",
    [("x", RX.replace("R", "F")), X0],
    f"( .0. .< {IX} <-> .0. .< X )",
    fstart() + invcl() + [
        ("iix", "drnginvrcld", "b z i dr ix ix0", f"|- ( ph -> {IIX} e. B )"),
        ("iin0", "drnginvrn0", "b z i", f"|- ( ( F e. DivRing /\\ {IX} e. "
         f"B /\\ {IX} =/= .0. ) -> {IIX} =/= .0. )"),
        ("iix0", "syl3anc", "dr ix ix0 iin0"),
    ] + invpos("a", "X", IX, "x", "x0", "ix", "ix0") +
    invpos("c", IX, IIX, "ix", "ix0", "iix", "iix0") + [
        ("ii", "drnginvinv", "b z i dr x x0", f"|- ( ph -> {IIX} = X )"),
        ("iib", "breq2d", "ii", f"|- ( ph -> ( .0. .< {IIX} <-> .0. .< X "
         f") )"),
        ("cc", "sylibd", "c iib"),
        ("qed", "impbid", "cc a"),
    ],
)


def ltle(name, a, fa, fa0):
    """Returns ( ph -> ( .0. .<_ a <-> .0. .< a ) ) for a nonzero a."""
    return [
        (name + "v0", "pltval", "ll s", f"|- ( ( F e. oRing /\\ .0. e. B "
         f"/\\ {a} e. B ) -> ( .0. .< {a} <-> ( .0. {FL} {a} /\\ .0. =/= "
         f"{a} ) ) )"),
        (name + "v", "syl3anc", f"or zb {fa} {name}v0"),
        (name + "n", "necomd", fa0, f"|- ( ph -> .0. =/= {a} )"),
        (name + "b", "biantrud", f"{name}n", f"|- ( ph -> ( .0. {FL} {a} "
         f"<-> ( .0. {FL} {a} /\\ .0. =/= {a} ) ) )"),
        (name, "bitr4d", f"{name}b {name}v"),
    ]


def fleq(name, rel):
    """Supplies the comparison definition used in a statement."""
    if rel == ".<_":
        return [(name, "eqid", "", f"|- {FL} = {FL}")]
    return []


ofldinvge0 = fthm(
    "ofldinvge0", "inv__nonneg",
    "In an ordered field, the inverse of a nonzero element is nonnegative "
    "iff the element is nonnegative.",
    [("x", RX.replace("R", "F")), X0, ("l", "|- .<_ = ( le ` F )")],
    f"( .0. .<_ {IX} <-> .0. .<_ X )",
    fstart() + invcl() + ltle("p", IX, "ix", "ix0") +
    ltle("q", "X", "x", "x0") + [
        ("a", "ofldinvgt0", "b z s i r x x0",
         f"|- ( ph -> ( .0. .< {IX} <-> .0. .< X ) )"),
        ("e", "3bitr4d", "a p q",
         f"|- ( ph -> ( .0. {FL} {IX} <-> .0. {FL} X ) )"),
        ("lb", "breqi", "l", f"|- ( .0. .<_ {IX} <-> .0. {FL} {IX} )"),
        ("lx", "breqi", "l", f"|- ( .0. .<_ X <-> .0. {FL} X )"),
        ("qed", "3bitr4g", "e lb lx"),
    ],
)


def tlt(name, a, b, fa, fb):
    """Returns ( ph -> ( a .< b <-> -. b .<_ a ) ) in the ordered field."""
    return [
        (name + "0", "tltnle", "b ll s", f"|- ( ( F e. Toset /\\ {a} e. B "
         f"/\\ {b} e. B ) -> ( {a} .< {b} <-> -. {b} {FL} {a} ) )"),
        (name, "syl3anc", f"to {fa} {fb} {name}0"),
    ]


TOS = [
    ("toi", "ofldtos", "", "|- ( F e. oField -> F e. Toset )"),
    ("to", "syl", "r toi"),
]

ofldinvlt0 = fthm(
    "ofldinvlt0", "inv__neg__iff",
    "In an ordered field, the inverse of a nonzero element is negative "
    "iff the element is negative.  Mathlib also names it inv__lt__zero .",
    [("x", RX.replace("R", "F")), X0],
    f"( {IX} .< .0. <-> X .< .0. )",
    fstart() + TOS + invcl() + [
        ("a", "ofldinvge0", "b z s i r x x0 ll",
         f"|- ( ph -> ( .0. {FL} {IX} <-> .0. {FL} X ) )"),
        ("n", "notbid", "a"),
    ] + tlt("p", IX, ".0.", "ix", "zb") + tlt("q", "X", ".0.", "x", "zb") + [
        ("qed", "3bitr4d", "n p q"),
    ],
)

ofldinvle0 = fthm(
    "ofldinvle0", "inv__nonpos",
    "In an ordered field, the inverse of a nonzero element is nonpositive "
    "iff the element is nonpositive.",
    [("x", RX.replace("R", "F")), X0, ("l", "|- .<_ = ( le ` F )")],
    f"( {IX} .<_ .0. <-> X .<_ .0. )",
    fstart() + TOS + invcl() + [
        ("a", "ofldinvgt0", "b z s i r x x0",
         f"|- ( ph -> ( .0. .< {IX} <-> .0. .< X ) )"),
    ] + tlt("p", ".0.", IX, "zb", "ix") + tlt("q", ".0.", "X", "zb", "x") + [
        ("n", "3bitr3d", "a p q", f"|- ( ph -> ( -. {IX} {FL} .0. <-> -. X "
         f"{FL} .0. ) )"),
        ("e", "con4bid", "n"),
        ("lb", "breqi", "l", f"|- ( {IX} .<_ .0. <-> {IX} {FL} .0. )"),
        ("lx", "breqi", "l", f"|- ( X .<_ .0. <-> X {FL} .0. )"),
        ("qed", "3bitr4g", "e lb lx"),
    ],
)

UF = "( Unit ` F )"


def funit(name, a, fa, fa0):
    """Returns steps giving that the nonzero element a is a unit."""
    return [
        (name + "0", "drngunit", "b uu z", f"|- ( F e. DivRing -> ( {a} e. "
         f"{UF} <-> ( {a} e. B /\\ {a} =/= .0. ) ) )"),
        (name + "1", "syl", f"dr {name}0"),
        (name + "2", "jca", f"{fa} {fa0}"),
        (name, "mpbird", f"{name}2 {name}1"),
    ]


ofld1dvgt0 = fthm(
    "ofld1dvgt0", "one__div__pos",
    "In an ordered field, the reciprocal of a nonzero element is positive "
    "iff the element is positive.  Compare ~ ofldinvgt0 .",
    [("o", "|- .1. = ( 1r ` F )"), ("d", "|- ./ = ( /r ` F )"),
     ("x", RX.replace("R", "F")), X0],
    "( .0. .< ( .1. ./ X ) <-> .0. .< X )",
    fstart() + [("uu", "eqid", "", f"|- {UF} = {UF}")] +
    funit("xu", "X", "x", "x0") + invcl() + [
        ("ui", "ringidcl", "b o", "|- ( F e. Ring -> .1. e. B )"),
        ("ub", "syl", "rg ui"),
        ("e0", "dvrval", "b tt uu i d", f"|- ( ( .1. e. B /\\ X e. {UF} ) "
         f"-> ( .1. ./ X ) = ( .1. {FT} {IX} ) )"),
        ("e1", "syl2anc", "ub xu e0"),
        ("e2", "ringlidm", "b tt o", f"|- ( ( F e. Ring /\\ {IX} e. B ) -> "
         f"( .1. {FT} {IX} ) = {IX} )"),
        ("e3", "syl2anc", "rg ix e2"),
        ("e", "eqtrd", "e1 e3"),
        ("c", "breq2d", "e", f"|- ( ph -> ( .0. .< ( .1. ./ X ) <-> .0. .< "
         f"{IX} ) )"),
        ("a", "ofldinvgt0", "b z s i r x x0",
         f"|- ( ph -> ( .0. .< {IX} <-> .0. .< X ) )"),
        ("qed", "bitrd", "c a"),
    ],
)

IY = "( I ` Y )"
FY = RY.replace("R", "F")


def yinv():
    """Returns closure, unit and quotient steps for the divisor Y."""
    return [
        ("uu", "eqid", "", f"|- {UF} = {UF}"),
        ("iy", "drnginvrcld", "b z i dr y y0", f"|- ( ph -> {IY} e. B )"),
    ] + funit("yu", "Y", "y", "y0") + [
        ("e0", "dvrval", "b tt uu i d", f"|- ( ( X e. B /\\ Y e. {UF} ) -> "
         f"( X ./ Y ) = ( X {FT} {IY} ) )"),
        ("e", "syl2anc", "x yu e0"),
    ]


oflddvgt0 = fthm(
    "oflddvgt0", "div__pos",
    "In an ordered field, the quotient of two positive elements is "
    "positive.",
    [("d", "|- ./ = ( /r ` F )"), ("x", RX.replace("R", "F")), ("y", FY),
     ("h", "|- ( ph -> .0. .< X )"), ("k", "|- ( ph -> .0. .< Y )")],
    ".0. .< ( X ./ Y )",
    fstart() + [
        ("ne0", "pltne", "s", "|- ( ( F e. oField /\\ .0. e. B /\\ Y e. "
         "B ) -> ( .0. .< Y -> .0. =/= Y ) )"),
        ("ne1", "syl3anc", "r zb y ne0"),
        ("ne2", "mpd", "k ne1"),
        ("y0", "necomd", "ne2"),
    ] + yinv() + [
        ("a", "ofldinvgt0", "b z s i r y y0",
         f"|- ( ph -> ( .0. .< {IY} <-> .0. .< Y ) )"),
        ("p", "mpbird", "k a"),
        ("m", "orngmullt", "b tt z s or dr x iy h p",
         f"|- ( ph -> .0. .< ( X {FT} {IY} ) )"),
        ("qed", "breqtrrd", "m e"),
    ],
)

oflddvge0 = fthm(
    "oflddvge0", "div__nonneg",
    "In an ordered field, the quotient of a nonnegative element by a "
    "nonzero nonnegative element is nonnegative.",
    [("l", "|- .<_ = ( le ` F )"), ("d", "|- ./ = ( /r ` F )"),
     ("x", RX.replace("R", "F")), ("y", FY), ("y0", "|- ( ph -> Y =/= .0. )"),
     ("h", "|- ( ph -> .0. .<_ X )"), ("k", "|- ( ph -> .0. .<_ Y )")],
    ".0. .<_ ( X ./ Y )",
    fstart() + yinv() + [
        ("a", "ofldinvge0", "b z s i r y y0 l",
         f"|- ( ph -> ( .0. .<_ {IY} <-> .0. .<_ Y ) )"),
        ("p", "mpbird", "k a"),
        ("m0", "orngmul", "b l z tt", f"|- ( ( F e. oRing /\\ ( X e. B /\\ "
         f".0. .<_ X ) /\\ ( {IY} e. B /\\ .0. .<_ {IY} ) ) -> .0. .<_ "
         f"( X {FT} {IY} ) )"),
        ("m", "syl122anc", "or x h iy p m0"),
        ("qed", "breqtrrd", "m e"),
    ],
)

ALL = [
    orngmulle12a, orngmulle12b, orngmulle12c, orngmulle12d, orngmulle12e,
    orngmulle12f, orngmulle12g, orngmulle12h,
    orngmulle1ln, orngmulge1ln, orngmulle1rn, orngmulge1rn,
    orng0le2, orng1le2,
    orngmullt0, orngmullt0r, orngmulgt0n, ornglmulltn, orngrmulltn,
    orngsqrgt0,
    ofldinvgt0, ofldinvge0, ofldinvlt0, ofldinvle0, ofld1dvgt0,
    oflddvgt0, oflddvge0,
]
