"""Third round of ordered ring and field facts: transitivity and signs."""
AUTHOR = "opus"
MRING = "Mathlib.Algebra.Order.Ring.Unbundled.Basic"
MGWZD = "Mathlib.Algebra.Order.GroupWithZero.Defs"
MGWZ = "Mathlib.Algebra.Order.GroupWithZero.Basic"
MFLD = "Mathlib.Algebra.Order.Field.Basic"
SUB0 = "<HTML>&#8320;</HTML>"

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
LE = "( le ` R )"
FN = {"X": "x", "Y": "y", "Z": "w", "W": "u", ".1.": "ub", ".0.": "zb"}


def rel(a, r, b):
    """Returns a deduction form comparison hypothesis."""
    return f"|- ( ph -> {a} {r} {b} )"


def ad(name, src, ctx, stmt):
    """Returns an adantr step."""
    return (name, "adantr", src, f"|- ( {ctx} -> {stmt} )")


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


def trref(r1, r2):
    """Returns the poset transitivity theorem for two relations."""
    return {(".<_", ".<_"): "postr", (".<", ".<_"): "pltletr",
            (".<_", ".<"): "plelttr", (".<", ".<"): "plttr"}[(r1, r2)]


def tr(name, r1, r2, a, b, c, fa, fb, fc):
    """Returns a transitivity step a r1 b , b r2 c => a r c."""
    r = ".<_" if r1 == r2 == ".<_" else ".<"
    hy = {(".<", ".<"): "b s", (".<_", ".<_"): "b l"}.get((r1, r2), "b l s")
    return [
        (name + "i", trref(r1, r2), hy, f"|- ( ( R e. Poset /\\ ( {a} e. B "
         f"/\\ {b} e. B /\\ {c} e. B ) ) -> ( ( {a} {r1} {b} /\\ {b} {r2} "
         f"{c} ) -> {a} {r} {c} ) )"),
        (name, "syl13anc", f"po {fa} {fb} {fc} {name}i"),
    ]


def multr(label, lean, text, rr, side, inner):
    """Builds one monotone multiplication step followed by transitivity."""
    lt = rr == ".<"
    if side == "l" and not inner:
        h, k, m = f"( X .x. Y ) {rr} Z", "W .<_ Y", ".0. .<_ X"
        concl = f"( X .x. W ) {rr} Z"
        lo, hi, mono = "( X .x. W )", "( X .x. Y )", ("ornglmulle", "u y x")
        cls = mcl("lo", "X", "W", "x", "u") + mcl("hi", "X", "Y", "x", "y")
    elif side == "l":
        h, k, m = f"X {rr} ( Y .x. Z )", "Z .<_ W", ".0. .<_ Y"
        concl = f"X {rr} ( Y .x. W )"
        lo, hi, mono = "( Y .x. Z )", "( Y .x. W )", ("ornglmulle", "w u y")
        cls = mcl("lo", "Y", "Z", "y", "w") + mcl("hi", "Y", "W", "y", "u")
    elif not inner:
        h, k, m = f"( X .x. Y ) {rr} Z", "W .<_ X", ".0. .<_ Y"
        concl = f"( W .x. Y ) {rr} Z"
        lo, hi, mono = "( W .x. Y )", "( X .x. Y )", ("orngrmulle", "u x y")
        cls = mcl("lo", "W", "Y", "u", "y") + mcl("hi", "X", "Y", "x", "y")
    else:
        h, k, m = f"X {rr} ( Y .x. Z )", "Y .<_ W", ".0. .<_ Z"
        concl = f"X {rr} ( W .x. Z )"
        lo, hi, mono = "( Y .x. Z )", "( W .x. Z )", ("orngrmulle", "y u w")
        cls = mcl("lo", "Y", "Z", "y", "w") + mcl("hi", "W", "Z", "u", "w")
    steps = rstart() + cls + [
        ("a", mono[0], f"b t z r {mono[1]} l k m",
         f"|- ( ph -> {lo} .<_ {hi} )"),
    ]
    if inner:
        steps += tr("tt", rr, ".<_", "X", lo, hi, "x", "lo", "hi") + [
            ("qed", "mp2and", "h a tt")]
    else:
        steps += tr("tt", ".<_", rr, lo, hi, "Z", "lo", "hi", "w") + [
            ("qed", "mp2and", "a h tt")]
    base = [("b", RB), ("t", RT), ("z", RZ), ("l", RL)]
    if lt:
        base.append(("s", RS))
    return dict(
        label=label, lean=lean, module=MGWZD, text=text,
        hyps=base + [("r", RR), ("x", RX), ("y", RY), ("w", RW), ("u", RU),
                     ("h", f"|- ( ph -> {h} )"), ("k", f"|- ( ph -> {k} )"),
                     ("m", f"|- ( ph -> {m} )")],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


ornglmulletr = multr(
    "ornglmulletr", "mul__le__of__mul__le__of__nonneg__left",
    "In an ordered ring, if a product with a nonnegative left factor is "
    "below ` Z ` , then so is the product with a smaller right factor.",
    ".<_", "l", False,
)

ornglmullttr = multr(
    "ornglmullttr", "mul__lt__of__mul__lt__of__nonneg__left",
    "In an ordered ring, if a product with a nonnegative left factor is "
    "strictly below ` Z ` , then so is the product with a smaller right "
    "factor.",
    ".<", "l", False,
)

orngllemultr = multr(
    "orngllemultr", "le__mul__of__le__mul__of__nonneg__left",
    "In an ordered ring, if ` X ` is below a product with a nonnegative "
    "left factor, then it is below the product with a larger right "
    "factor.",
    ".<_", "l", True,
)

ornglltmultr = multr(
    "ornglltmultr", "lt__mul__of__lt__mul__of__nonneg__left",
    "In an ordered ring, if ` X ` is strictly below a product with a "
    "nonnegative left factor, then it is strictly below the product with a "
    "larger right factor.",
    ".<", "l", True,
)

orngrmulletr = multr(
    "orngrmulletr", "mul__le__of__mul__le__of__nonneg__right",
    "In an ordered ring, if a product with a nonnegative right factor is "
    "below ` Z ` , then so is the product with a smaller left factor.",
    ".<_", "r", False,
)

orngrmullttr = multr(
    "orngrmullttr", "mul__lt__of__mul__lt__of__nonneg__right",
    "In an ordered ring, if a product with a nonnegative right factor is "
    "strictly below ` Z ` , then so is the product with a smaller left "
    "factor.",
    ".<", "r", False,
)

orngrlemultr = multr(
    "orngrlemultr", "le__mul__of__le__mul__of__nonneg__right",
    "In an ordered ring, if ` X ` is below a product with a nonnegative "
    "right factor, then it is below the product with a larger left "
    "factor.",
    ".<_", "r", True,
)

orngrltmultr = multr(
    "orngrltmultr", "lt__mul__of__lt__mul__of__nonneg__right",
    "In an ordered ring, if ` X ` is strictly below a product with a "
    "nonnegative right factor, then it is strictly below the product with "
    "a larger left factor.",
    ".<", "r", True,
)

TWO = "( .1. .+ .1. )"
orngaddle2mul = dict(
    label="orngaddle2mul", lean="add__one__le__two__mul", module=MRING,
    text="In an ordered ring, an element above the unity plus the unity is "
    f"below two times the element, where two is written as ` {TWO} ` .",
    hyps=[("b", RB), ("t", RT), ("p", "|- .+ = ( +g ` R )"), ("l", RL),
          ("o", RO), ("r", RR), ("x", RX), ("h", rel(".1.", ".<_", "X"))],
    concl=f"|- ( ph -> ( X .+ .1. ) .<_ ( {TWO} .x. X ) )",
    steps=[
        ("rgi", "orngring", "", "|- ( R e. oRing -> R e. Ring )"),
        ("rg", "syl", "r rgi"),
        ("ogi", "orngogrp", "", "|- ( R e. oRing -> R e. oGrp )"),
        ("og", "syl", "r ogi"),
        ("io", "isogrp", "",
         "|- ( R e. oGrp <-> ( R e. Grp /\\ R e. oMnd ) )"),
        ("om", "simprbi", "io"),
        ("mo", "syl", "og om"),
        ("ot", "omndtos", "", "|- ( R e. oMnd -> R e. Toset )"),
        ("ts", "syl", "mo ot"),
        ("tpi", "tospos", "", "|- ( R e. Toset -> R e. Poset )"),
        ("po", "syl", "ts tpi"),
    ] + one() + [
        ("cmi", "ringcmn", "", "|- ( R e. Ring -> R e. CMnd )"),
        ("cm", "syl", "rg cmi"),
        ("xxi", "posref", "b l",
         "|- ( ( R e. Poset /\\ X e. B ) -> X .<_ X )"),
        ("xx", "syl2anc", "po x xxi"),
        ("a", "omndadd2d", "b l p mo x x ub x xx h cm",
         "|- ( ph -> ( X .+ .1. ) .<_ ( X .+ X ) )"),
        ("d0", "ringdir", "b p t", f"|- ( ( R e. Ring /\\ ( .1. e. B /\\ "
         f".1. e. B /\\ X e. B ) ) -> ( {TWO} .x. X ) = ( ( .1. .x. X ) .+ "
         "( .1. .x. X ) ) )"),
        ("d", "syl13anc", "rg ub ub x d0"),
        ("li", "ringlidm", "b t o",
         "|- ( ( R e. Ring /\\ X e. B ) -> ( .1. .x. X ) = X )"),
        ("l1", "syl2anc", "rg x li"),
        ("l2", "oveq12d", "l1 l1", "|- ( ph -> ( ( .1. .x. X ) .+ "
         "( .1. .x. X ) ) = ( X .+ X ) )"),
        ("e", "eqtrd", "d l2"),
        ("qed", "breqtrrd", "a e"),
    ],
)


def sthm(label, lean, module, text, hyps, concl, steps, one_=False):
    """Packs one deduction form ordered division ring theorem."""
    base = [("b", RB), ("t", RT), ("z", RZ), ("s", RS)]
    if one_:
        base.append(("o", RO))
    base += [("r", RR), ("d", RD)]
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=base + hyps, concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def negone(label, lean, text, left, gt):
    """Builds strict comparisons of a negative X with products by Y."""
    k = rel(".1.", ".<", "Y") if gt else rel("Y", ".<", ".1.")
    if left:
        ref, prod, unit, idm = "orngrmulltn", "( Y .x. X )", \
            "( .1. .x. X )", "ringlidm"
    else:
        ref, prod, unit, idm = "ornglmulltn", "( X .x. Y )", \
            "( X .x. .1. )", "ringridm"
    if gt:
        args, a = "ub y x k h", f"{prod} .< {unit}"
        concl, last = f"{prod} .< X", ("breqtrd", "a e")
    else:
        args, a = "y ub x k h", f"{unit} .< {prod}"
        concl, last = f"X .< {prod}", ("eqbrtrrd", "e a")
    return sthm(
        label, lean, MRING, text,
        [("x", RX), ("y", RY), ("h", rel("X", ".<", ".0.")), ("k", k)],
        concl,
        [
            ("rgi", "orngring", "", "|- ( R e. oRing -> R e. Ring )"),
            ("rg", "syl", "r rgi"),
        ] + one() + [
            ("a", ref, f"b t z s r d {args}", f"|- ( ph -> {a} )"),
            ("ei", idm, "b t o",
             f"|- ( ( R e. Ring /\\ X e. B ) -> {unit} = X )"),
            ("e", "syl2anc", "rg x ei"),
            ("qed",) + last,
        ],
        one_=True,
    )


orngmullt1ln = negone(
    "orngmullt1ln", "lt__mul__of__lt__one__left",
    "In an ordered division ring, a negative element is strictly below "
    "its product with an element strictly below the unity on the left.  "
    "Compare ~ orngmulle1ln .",
    True, False,
)

orngmulgt1ln = negone(
    "orngmulgt1ln", "mul__lt__of__one__lt__left",
    "In an ordered division ring, the product of an element strictly above "
    "the unity with a negative element on the right is strictly below "
    "that element.  Compare ~ orngmulge1ln .",
    True, True,
)

orngmullt1rn = negone(
    "orngmullt1rn", "lt__mul__of__lt__one__right",
    "In an ordered division ring, a negative element is strictly below "
    "its product with an element strictly below the unity on the right.  "
    "Compare ~ orngmulle1rn .",
    False, False,
)

orngmulgt1rn = negone(
    "orngmulgt1rn", "mul__lt__of__one__lt__right",
    "In an ordered division ring, the product of a negative element with "
    "an element strictly above the unity on the right is strictly below "
    "the first element.  Compare ~ orngmulge1rn .",
    False, True,
)

XY = "( X .x. Y )"
LL = ("ll", "eqid", "", f"|- {LE} = {LE}")


def mulgt0b(label, lean, text, left):
    """Builds 0 < X Y <-> 0 < other factor, given one positive factor."""
    if left:
        pos, oth, fp, fo = "X", "Y", "x", "y"
        le0 = ("orngmulle0", "b t z ll er ex ey ep ek")
        mlt = "b t z s gr gd gx gy gh gk"
    else:
        pos, oth, fp, fo = "Y", "X", "y", "x"
        le0 = ("orngmulle0r", "b t z ll er ex ey ek ep")
        mlt = "b t z s gr gd gx gy gk gh"
    cle = f"( ph /\\ {oth} {LE} .0. )"
    clt = f"( ph /\\ .0. .< {oth} )"
    return sthm(
        label, lean, MGWZ, text,
        [("x", RX), ("y", RY), ("h", rel(".0.", ".<", pos))],
        f"( .0. .< {XY} <-> .0. .< {oth} )",
        rstart() + [LL] + mcl("xy", "X", "Y", "x", "y") + [
            ("p0", "pltle", "ll s", f"|- ( ( R e. oRing /\\ .0. e. B /\\ "
             f"{pos} e. B ) -> ( .0. .< {pos} -> .0. {LE} {pos} ) )"),
            ("p1", "syl3anc", f"r zb {fp} p0"),
            ("p", "mpd", "h p1"),
            ad("er", "r", cle, "R e. oRing"),
            ad("ex", "x", cle, "X e. B"), ad("ey", "y", cle, "Y e. B"),
            ad("ep", "p", cle, f".0. {LE} {pos}"),
            ("ek", "simpr", "", f"|- ( {cle} -> {oth} {LE} .0. )"),
            ("n0", le0[0], le0[1], f"|- ( {cle} -> {XY} {LE} .0. )"),
            ("n1", "ex", "n0"),
            ("n2", "con3d", "n1"),
            ("n3i", "pltnle", "b ll s", f"|- ( ( ( R e. Poset /\\ .0. e. B "
             f"/\\ {XY} e. B ) /\\ .0. .< {XY} ) -> -. {XY} {LE} .0. )"),
            ("n3e", "ex", "n3i"),
            ("n3", "syl3anc", "po zb xy n3e"),
            ("n4", "syld", "n3 n2"),
            ("t0", "tltnle", "b ll s", f"|- ( ( R e. Toset /\\ .0. e. B /\\ "
             f"{oth} e. B ) -> ( .0. .< {oth} <-> -. {oth} {LE} .0. ) )"),
            ("t1", "syl3anc", f"ts zb {fo} t0"),
            ("fw", "sylibrd", "n4 t1"),
            ad("gr", "r", clt, "R e. oRing"),
            ad("gd", "d", clt, "R e. DivRing"),
            ad("gx", "x", clt, "X e. B"), ad("gy", "y", clt, "Y e. B"),
            ad("gh", "h", clt, f".0. .< {pos}"),
            ("gk", "simpr", "", f"|- ( {clt} -> .0. .< {oth} )"),
            ("b0", "orngmullt", mlt, f"|- ( {clt} -> .0. .< {XY} )"),
            ("bw", "ex", "b0"),
            ("qed", "impbid", "fw bw"),
        ],
    )


orngmulgt0bl = mulgt0b(
    "orngmulgt0bl", "mul__pos__iff__of__pos__left",
    "In an ordered division ring, a product with a positive left factor "
    "is positive iff the right factor is positive.",
    True,
)

orngmulgt0br = mulgt0b(
    "orngmulgt0br", "mul__pos__iff__of__pos__right",
    "In an ordered division ring, a product with a positive right factor "
    "is positive iff the left factor is positive.",
    False,
)

PA = "( .0. .< X /\\ .0. .< Y )"
NA = "( X .< .0. /\\ Y .< .0. )"
C1 = "( ph /\\ .0. .< X )"
C2 = f"( ph /\\ X {LE} .0. )"
C2b = f"( {C2} /\\ .0. {LE} Y )"
CP = f"( ph /\\ {PA} )"
CN = f"( ph /\\ {NA} )"

orngmulgt0bi = sthm(
    "orngmulgt0bi", "mul__pos__iff", MRING,
    "In an ordered division ring, a product is positive iff both factors "
    "are positive or both are negative.",
    [("x", RX), ("y", RY)],
    f"( .0. .< {XY} <-> ( {PA} \\/ {NA} ) )",
    rstart() + [LL] + mcl("xy", "X", "Y", "x", "y") + [
        # Case of a positive left factor.
        ad("ar", "r", C1, "R e. oRing"), ad("ad", "d", C1, "R e. DivRing"),
        ad("ax", "x", C1, "X e. B"), ad("ay", "y", C1, "Y e. B"),
        ("ah", "simpr", "", f"|- ( {C1} -> .0. .< X )"),
        ("a0", "orngmulgt0bl", "b t z s ar ad ax ay ah",
         f"|- ( {C1} -> ( .0. .< {XY} <-> .0. .< Y ) )"),
        ("a1", "biimpd", "a0"),
        ("a2", "jctild", "a1 ah"),
        ("a3o", "orc", "", f"|- ( {PA} -> ( {PA} \\/ {NA} ) )"),
        ("a3", "syl6", "a2 a3o"),
        ("a", "ex", "a3"),
        # Case of a nonpositive left factor.
        ("n0i", "pltnle", "b ll s", f"|- ( ( ( R e. Poset /\\ .0. e. B /\\ "
         f"{XY} e. B ) /\\ .0. .< {XY} ) -> -. {XY} {LE} .0. )"),
        ("n0e", "ex", "n0i"),
        ("n0", "syl3anc", "po zb xy n0e"),
        ad("bn", "n0", C2, f"( .0. .< {XY} -> -. {XY} {LE} .0. )"),
        ad("br1", "r", C2, "R e. oRing"), ad("br0", "br1", C2b, "R e. oRing"),
        ad("bx0", "x", C2, "X e. B"), ad("bx", "bx0", C2b, "X e. B"),
        ad("by0", "y", C2, "Y e. B"), ad("by", "by0", C2b, "Y e. B"),
        ("bh0", "simpr", "", f"|- ( {C2} -> X {LE} .0. )"),
        ad("bh", "bh0", C2b, f"X {LE} .0."),
        ("bk", "simpr", "", f"|- ( {C2b} -> .0. {LE} Y )"),
        ("b0", "orngmulle0r", "b t z ll br0 bx by bh bk",
         f"|- ( {C2b} -> {XY} {LE} .0. )"),
        ("b1", "ex", "b0"),
        ("b2", "con3d", "b1"),
        ("b3", "syld", "bn b2"),
        ("t0", "tltnle", "b ll s", f"|- ( ( R e. Toset /\\ Y e. B /\\ .0. "
         f"e. B ) -> ( Y .< .0. <-> -. .0. {LE} Y ) )"),
        ("t1", "syl3anc", "ts y zb t0"),
        ad("t2", "t1", C2, f"( Y .< .0. <-> -. .0. {LE} Y )"),
        ("by1", "sylibrd", "b3 t2"),
        ("e0", "oveq1", "", f"|- ( X = .0. -> {XY} = ( .0. .x. Y ) )"),
        ("e0a", "a1i", "e0", f"|- ( ph -> ( X = .0. -> {XY} = "
         "( .0. .x. Y ) ) )"),
        ("e1i", "ringlz", "b t z",
         "|- ( ( R e. Ring /\\ Y e. B ) -> ( .0. .x. Y ) = .0. )"),
        ("e1", "syl2anc", "rg y e1i"),
        ("e1b", "eqeq2d", "e1", f"|- ( ph -> ( {XY} = ( .0. .x. Y ) <-> "
         f"{XY} = .0. ) )"),
        ("e2", "sylibd", "e0a e1b"),
        ("e3", "necon3d", "e2"),
        ("e4i", "pltne", "s", f"|- ( ( R e. oRing /\\ .0. e. B /\\ {XY} e. "
         f"B ) -> ( .0. .< {XY} -> .0. =/= {XY} ) )"),
        ("e4", "syl3anc", "r zb xy e4i"),
        ("e5", "necom", "", f"|- ( .0. =/= {XY} <-> {XY} =/= .0. )"),
        ("e6", "biimpi", "e5"),
        ("e7", "syl6", "e4 e6"),
        ("e8", "syld", "e7 e3"),
        ad("e9", "e8", C2, f"( .0. .< {XY} -> X =/= .0. )"),
        ("v0", "pltval", "ll s", f"|- ( ( R e. oRing /\\ X e. B /\\ .0. e. B "
         f") -> ( X .< .0. <-> ( X {LE} .0. /\\ X =/= .0. ) ) )"),
        ("v1", "syl3anc", "r x zb v0"),
        ad("v2", "v1", C2, f"( X .< .0. <-> ( X {LE} .0. /\\ X =/= .0. ) )"),
        ("v3", "biimprd", "v2"),
        ("v4", "mpand", "bh0 v3"),
        ("bx1", "syld", "e9 v4"),
        ("b4", "jcad", "bx1 by1"),
        ("b5o", "olc", "", f"|- ( {NA} -> ( {PA} \\/ {NA} ) )"),
        ("b5", "syl6", "b4 b5o"),
        ("bb", "ex", "b5"),
        ("c0", "jaod", "a bb"),
        ("c1i", "tosleorgt", "b ll s", f"|- ( ( R e. Toset /\\ X e. B /\\ "
         f".0. e. B ) -> ( X {LE} .0. \\/ .0. .< X ) )"),
        ("c1", "syl3anc", "ts x zb c1i"),
        ("c2", "orcomd", "c1"),
        ("fw", "mpd", "c2 c0"),
        # Converse.
        ad("pr", "r", CP, "R e. oRing"), ad("pd", "d", CP, "R e. DivRing"),
        ad("px", "x", CP, "X e. B"), ad("py", "y", CP, "Y e. B"),
        ("ph1", "simprl", "", f"|- ( {CP} -> .0. .< X )"),
        ("ph2", "simprr", "", f"|- ( {CP} -> .0. .< Y )"),
        ("p0", "orngmullt", "b t z s pr pd px py ph1 ph2",
         f"|- ( {CP} -> .0. .< {XY} )"),
        ("p", "ex", "p0"),
        ad("qr", "r", CN, "R e. oRing"), ad("qd", "d", CN, "R e. DivRing"),
        ad("qx", "x", CN, "X e. B"), ad("qy", "y", CN, "Y e. B"),
        ("qh1", "simprl", "", f"|- ( {CN} -> X .< .0. )"),
        ("qh2", "simprr", "", f"|- ( {CN} -> Y .< .0. )"),
        ("q0", "orngmulgt0n", "b t z s qr qd qx qy qh1 qh2",
         f"|- ( {CN} -> .0. .< {XY} )"),
        ("q", "ex", "q0"),
        ("bw", "jaod", "p q"),
        ("qed", "impbid", "fw bw"),
    ],
)

FT = "( .r ` F )"
FL = "( le ` F )"
UF = "( Unit ` F )"
IX, IY = "( I ` X )", "( I ` Y )"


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
        ("cr1", "simprbi", "dri"),
        ("cr", "syl", "fl cr1"),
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
        ("toi", "ofldtos", "", "|- ( F e. oField -> F e. Toset )"),
        ("to", "syl", "r toi"),
        ("tpi", "tospos", "", "|- ( F e. Toset -> F e. Poset )"),
        ("po", "syl", "to tpi"),
    ]


def funit(name, a, fa, fa0):
    """Returns steps giving that the nonzero element a is a unit."""
    return [
        (name + "0", "drngunit", "b uu z", f"|- ( F e. DivRing -> ( {a} e. "
         f"{UF} <-> ( {a} e. B /\\ {a} =/= .0. ) ) )"),
        (name + "1", "syl", f"dr {name}0"),
        (name + "2", "jca", f"{fa} {fa0}"),
        (name, "mpbird", f"{name}2 {name}1"),
    ]


X0 = ("x0", "|- ( ph -> X =/= .0. )")
FX = ("x", "|- ( ph -> X e. B )")
FY = ("y", "|- ( ph -> Y e. B )")
FLH = ("l", "|- .<_ = ( le ` F )")


def onediv(label, lean, text, ref, rr, side, extra):
    """Builds a sign of ( .1. ./ X ) from the sign of the inverse."""
    if side:
        st, rs = f"( .1. ./ X ) {rr} .0.", f"{IX} {rr} .0."
        fin = f"( X {rr} .0. )"
    else:
        st, rs = f".0. {rr} ( .1. ./ X )", f".0. {rr} {IX}"
        fin = f"( .0. {rr} X )"
    bq = "breq1d" if side else "breq2d"
    return fthm(
        label, lean, text,
        [("o", "|- .1. = ( 1r ` F )"), ("d", "|- ./ = ( /r ` F )"), FX, X0] +
        extra,
        f"( {st} <-> {fin[2:-2]} )",
        fstart() + [("uu", "eqid", "", f"|- {UF} = {UF}")] +
        funit("xu", "X", "x", "x0") + [
            ("ix", "drnginvrcld", "b z i dr x x0", f"|- ( ph -> {IX} e. B )"),
            ("ui", "ringidcl", "b o", "|- ( F e. Ring -> .1. e. B )"),
            ("ub", "syl", "rg ui"),
            ("e0", "dvrval", "b tt uu i d", f"|- ( ( .1. e. B /\\ X e. {UF} ) "
             f"-> ( .1. ./ X ) = ( .1. {FT} {IX} ) )"),
            ("e1", "syl2anc", "ub xu e0"),
            ("e2", "ringlidm", "b tt o", f"|- ( ( F e. Ring /\\ {IX} e. B ) "
             f"-> ( .1. {FT} {IX} ) = {IX} )"),
            ("e3", "syl2anc", "rg ix e2"),
            ("e", "eqtrd", "e1 e3"),
            ("c", bq, "e", f"|- ( ph -> ( {st} <-> {rs} ) )"),
            ("a", ref, "b z s i r x x0" + (" l" if extra else ""),
             f"|- ( ph -> ( {rs} <-> {fin[2:-2]} ) )"),
            ("qed", "bitrd", "c a"),
        ],
    )


ofld1dvge0 = onediv(
    "ofld1dvge0", "one__div__nonneg",
    "In an ordered field, the reciprocal of a nonzero element is "
    "nonnegative iff the element is nonnegative.  Compare ~ ofldinvge0 .",
    "ofldinvge0", ".<_", False, [FLH],
)

ofld1dvlt0 = onediv(
    "ofld1dvlt0", "one__div__neg",
    "In an ordered field, the reciprocal of a nonzero element is negative "
    "iff the element is negative.  Compare ~ ofldinvlt0 .",
    "ofldinvlt0", ".<", True, [],
)

ofld1dvle0 = onediv(
    "ofld1dvle0", "one__div__nonpos",
    "In an ordered field, the reciprocal of a nonzero element is "
    "nonpositive iff the element is nonpositive.  Compare ~ ofldinvle0 .",
    "ofldinvle0", ".<_", True, [FLH],
)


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


def yne0(pos):
    """Returns steps giving Y =/= .0. from a strict sign of Y."""
    if pos:
        return [
            ("ne0", "pltne", "s", "|- ( ( F e. oField /\\ .0. e. B /\\ Y e. "
             "B ) -> ( .0. .< Y -> .0. =/= Y ) )"),
            ("ne1", "syl3anc", "r zb y ne0"),
            ("ne2", "mpd", "k ne1"),
            ("y0", "necomd", "ne2"),
        ]
    return [
        ("ne0", "pltne", "s", "|- ( ( F e. oField /\\ Y e. B /\\ .0. e. "
         "B ) -> ( Y .< .0. -> Y =/= .0. ) )"),
        ("ne1", "syl3anc", "r y zb ne0"),
        ("y0", "mpd", "k ne1"),
    ]


def divsign(label, lean, text, hx, hy, concl, inv, mul):
    """Builds a sign of ( X ./ Y ) from strict signs of X and Y."""
    pos = hy.startswith(".0.")
    q = f"( X {FT} {IY} )"
    qc = concl.replace("( X ./ Y )", q)
    iys = f".0. .< {IY}" if pos else f"{IY} .< .0."
    last = ("breqtrrd", "m e") if concl.startswith(".0.") else \
        ("eqbrtrd", "e m")
    return fthm(
        label, lean, text,
        [("d", "|- ./ = ( /r ` F )"), FX, FY, ("h", f"|- ( ph -> {hx} )"),
         ("k", f"|- ( ph -> {hy} )")],
        concl,
        fstart() + yne0(pos) + yinv() + [
            ("a", inv, "b z s i r y y0",
             f"|- ( ph -> ( {iys} <-> {hy} ) )"),
            ("p", "mpbird", "k a"),
            ("m", mul, "b tt z s or dr x iy h p", f"|- ( ph -> {qc} )"),
            ("qed",) + last,
        ],
        module=MFLD,
    )


oflddvgt0n = divsign(
    "oflddvgt0n", "div__pos__of__neg__of__neg",
    "In an ordered field, the quotient of two negative elements is "
    "positive.  Compare ~ oflddvgt0 .",
    "X .< .0.", "Y .< .0.", ".0. .< ( X ./ Y )", "ofldinvlt0", "orngmulgt0n",
)

oflddvlt0 = divsign(
    "oflddvlt0", "div__neg__of__neg__of__pos",
    "In an ordered field, the quotient of a negative element by a "
    "positive element is negative.",
    "X .< .0.", ".0. .< Y", "( X ./ Y ) .< .0.", "ofldinvgt0", "orngmullt0r",
)

oflddvlt0r = divsign(
    "oflddvlt0r", "div__neg__of__pos__of__neg",
    "In an ordered field, the quotient of a positive element by a "
    "negative element is negative.",
    ".0. .< X", "Y .< .0.", "( X ./ Y ) .< .0.", "ofldinvlt0", "orngmullt0",
)

oflddvge0n = fthm(
    "oflddvge0n", "div__nonneg__of__nonpos",
    "In an ordered field, the quotient of a nonpositive element by a "
    "nonzero nonpositive element is nonnegative.  Compare ~ oflddvge0 .",
    [FLH, ("d", "|- ./ = ( /r ` F )"), FX, FY,
     ("y0", "|- ( ph -> Y =/= .0. )"),
     ("h", "|- ( ph -> X .<_ .0. )"), ("k", "|- ( ph -> Y .<_ .0. )")],
    ".0. .<_ ( X ./ Y )",
    fstart() + yinv() + [
        ("a", "ofldinvle0", "b z s i r y y0 l",
         f"|- ( ph -> ( {IY} .<_ .0. <-> Y .<_ .0. ) )"),
        ("p", "mpbird", "k a"),
        ("m", "orngmulge0n", "b tt z l or x iy h p",
         f"|- ( ph -> .0. .<_ ( X {FT} {IY} ) )"),
        ("qed", "breqtrrd", "m e"),
    ],
    module=MFLD,
)


def inverse(name, a, fa, fa0, ga):
    """Returns closure and positivity steps of the inverse of a."""
    ia = f"( I ` {a} )"
    return [
        (name, "drnginvrcld", f"b z i dr {fa} {fa0}",
         f"|- ( ph -> {ia} e. B )"),
        (name + "b", "ofldinvgt0", f"b z s i r {fa} {fa0}",
         f"|- ( ph -> ( .0. .< {ia} <-> .0. .< {a} ) )"),
        (name + "p", "mpbird", f"{ga} {name}b"),
        (name + "q0", "pltle", "l s", f"|- ( ( F e. oField /\\ .0. e. B /\\ "
         f"{ia} e. B ) -> ( .0. .< {ia} -> .0. .<_ {ia} ) )"),
        (name + "q1", "syl3anc", f"r zb {name} {name}q0"),
        (name + "q", "mpd", f"{name}p {name}q1"),
    ]


def nonzero(name, a, fa, ga):
    """Returns steps of a =/= .0. from .0. .< a ."""
    return [
        (name + "0", "pltne", "s", f"|- ( ( F e. oField /\\ .0. e. B /\\ "
         f"{a} e. B ) -> ( .0. .< {a} -> .0. =/= {a} ) )"),
        (name + "1", "syl3anc", f"r zb {fa} {name}0"),
        (name + "2", "mpd", f"{ga} {name}1"),
        (name, "necomd", f"{name}2"),
    ]


P = f"( {IX} {FT} {IY} )"


def cancel(name, a, ia, ib, fa, fa0, fia, fib):
    """Returns ( ph -> ( a .x. ( ia .x. ib ) ) = ib ) with ia = I ` a."""
    return [
        (name + "0", "ringass", "b tt", f"|- ( ( F e. Ring /\\ ( {a} e. B "
         f"/\\ {ia} e. B /\\ {ib} e. B ) ) -> ( ( {a} {FT} {ia} ) {FT} "
         f"{ib} ) = ( {a} {FT} ( {ia} {FT} {ib} ) ) )"),
        (name + "1", "syl13anc", f"rg {fa} {fia} {fib} {name}0"),
        (name + "2", "drnginvrr", "b z tt oo i", f"|- ( ( F e. DivRing /\\ "
         f"{a} e. B /\\ {a} =/= .0. ) -> ( {a} {FT} {ia} ) = ( 1r ` F ) )"),
        (name + "3", "syl3anc", f"dr {fa} {fa0} {name}2"),
        (name + "4", "oveq1d", f"{name}3", f"|- ( ph -> ( ( {a} {FT} {ia} ) "
         f"{FT} {ib} ) = ( ( 1r ` F ) {FT} {ib} ) )"),
        (name + "5", "ringlidm", "b tt oo", f"|- ( ( F e. Ring /\\ {ib} e. B "
         f") -> ( ( 1r ` F ) {FT} {ib} ) = {ib} )"),
        (name + "6", "syl2anc", f"rg {fib} {name}5"),
        (name + "7", "eqtrd", f"{name}4 {name}6"),
        (name, "eqtr3d", f"{name}1 {name}7"),
    ]


ofldinvle = fthm(
    "ofldinvle", "inv__anti" + SUB0,
    "In an ordered field, inversion reverses comparison of positive "
    "elements.",
    [FLH, FX, FY, ("h", "|- ( ph -> .0. .< Y )"),
     ("k", "|- ( ph -> Y .<_ X )")],
    f"{IX} .<_ {IY}",
    fstart() + [
        ("gi", "pltletr", "b l s", "|- ( ( F e. Poset /\\ ( .0. e. B /\\ "
         "Y e. B /\\ X e. B ) ) -> ( ( .0. .< Y /\\ Y .<_ X ) -> .0. .< X "
         ") )"),
        ("gt", "syl13anc", "po zb y x gi"),
        ("gx", "mp2and", "h k gt"),
    ] + nonzero("x0", "X", "x", "gx") + nonzero("y0", "Y", "y", "h") +
    inverse("ix", "X", "x", "x0", "gx") + inverse("iy", "Y", "y", "y0", "h") +
    [
        ("pc0", "ringcl", "b tt", f"|- ( ( F e. Ring /\\ {IX} e. B /\\ "
         f"{IY} e. B ) -> {P} e. B )"),
        ("pc", "syl3anc", "rg ix iy pc0"),
        ("p00", "orngmul", "b l z tt", f"|- ( ( F e. oRing /\\ ( {IX} e. B "
         f"/\\ .0. .<_ {IX} ) /\\ ( {IY} e. B /\\ .0. .<_ {IY} ) ) -> .0. "
         f".<_ {P} )"),
        ("p0", "syl122anc", "or ix ixq iy iyq p00"),
        ("m", "orngrmulle", "b tt z or y x pc l k p0",
         f"|- ( ph -> ( Y {FT} {P} ) .<_ ( X {FT} {P} ) )"),
    ] + cancel("ca", "X", IX, IY, "x", "x0", "ix", "iy") + [
        ("cm0", "crngcom", "b tt", f"|- ( ( F e. CRing /\\ {IX} e. B /\\ "
         f"{IY} e. B ) -> {P} = ( {IY} {FT} {IX} ) )"),
        ("cm1", "syl3anc", "cr ix iy cm0"),
        ("cm2", "oveq2d", "cm1", f"|- ( ph -> ( Y {FT} {P} ) = ( Y {FT} "
         f"( {IY} {FT} {IX} ) ) )"),
    ] + cancel("cb", "Y", IY, IX, "y", "y0", "iy", "ix") + [
        ("cm3", "eqtrd", "cm2 cb"),
        ("qed", "3brtr3d", "m cm3 ca"),
    ],
)

ofldinvlebi = fthm(
    "ofldinvlebi", "inv__le__inv" + SUB0,
    "In an ordered field, the inverse of a positive ` X ` is below the "
    "inverse of a positive ` Y ` iff ` Y ` is below ` X ` .",
    [FLH, FX, FY, ("h", "|- ( ph -> .0. .< X )"),
     ("k", "|- ( ph -> .0. .< Y )")],
    f"( {IX} .<_ {IY} <-> Y .<_ X )",
    fstart() + nonzero("x0", "X", "x", "h") + nonzero("y0", "Y", "y", "k") +
    inverse("ix", "X", "x", "x0", "h") + inverse("iy", "Y", "y", "y0", "k") + [
        ad("ar", "r", f"( ph /\\ {IX} .<_ {IY} )", "F e. oField"),
        ad("aiy", "iy", f"( ph /\\ {IX} .<_ {IY} )", f"{IY} e. B"),
        ad("aix", "ix", f"( ph /\\ {IX} .<_ {IY} )", f"{IX} e. B"),
        ad("ap", "ixp", f"( ph /\\ {IX} .<_ {IY} )", f".0. .< {IX}"),
        ("ak", "simpr", "", f"|- ( ( ph /\\ {IX} .<_ {IY} ) -> {IX} .<_ "
         f"{IY} )"),
        ("a0", "ofldinvle", "b z s i ar l aiy aix ap ak",
         f"|- ( ( ph /\\ {IX} .<_ {IY} ) -> ( I ` {IY} ) .<_ ( I ` {IX} ) )"),
        ("ex0", "drnginvinv", "b z i dr x x0", f"|- ( ph -> ( I ` {IX} ) = "
         "X )"),
        ("ey0", "drnginvinv", "b z i dr y y0", f"|- ( ph -> ( I ` {IY} ) = "
         "Y )"),
        ad("ex", "ex0", f"( ph /\\ {IX} .<_ {IY} )", f"( I ` {IX} ) = X"),
        ad("ey", "ey0", f"( ph /\\ {IX} .<_ {IY} )", f"( I ` {IY} ) = Y"),
        ("a1", "3brtr3d", "a0 ey ex"),
        ("fw", "ex", "a1"),
        ad("br", "r", "( ph /\\ Y .<_ X )", "F e. oField"),
        ad("bx", "x", "( ph /\\ Y .<_ X )", "X e. B"),
        ad("by", "y", "( ph /\\ Y .<_ X )", "Y e. B"),
        ad("bk", "k", "( ph /\\ Y .<_ X )", ".0. .< Y"),
        ("bh", "simpr", "", "|- ( ( ph /\\ Y .<_ X ) -> Y .<_ X )"),
        ("b0", "ofldinvle", "b z s i br l bx by bk bh",
         f"|- ( ( ph /\\ Y .<_ X ) -> {IX} .<_ {IY} )"),
        ("bw", "ex", "b0"),
        ("qed", "impbid", "fw bw"),
    ],
)

ofldinvltbi = fthm(
    "ofldinvltbi", "inv__lt__inv" + SUB0,
    "In an ordered field, the inverse of a positive ` X ` is strictly "
    "below the inverse of a positive ` Y ` iff ` Y ` is strictly below "
    "` X ` .",
    [FX, FY, ("h", "|- ( ph -> .0. .< X )"),
     ("k", "|- ( ph -> .0. .< Y )")],
    f"( {IX} .< {IY} <-> Y .< X )",
    fstart() + nonzero("x0", "X", "x", "h") + nonzero("y0", "Y", "y", "k") +
    [
        ("ix", "drnginvrcld", "b z i dr x x0", f"|- ( ph -> {IX} e. B )"),
        ("iy", "drnginvrcld", "b z i dr y y0", f"|- ( ph -> {IY} e. B )"),
        ("a", "ofldinvlebi", "b z s i r ll y x k h",
         f"|- ( ph -> ( {IY} {FL} {IX} <-> X {FL} Y ) )"),
        ("n", "notbid", "a"),
        ("t0", "tltnle", "b ll s", f"|- ( ( F e. Toset /\\ {IX} e. B /\\ "
         f"{IY} e. B ) -> ( {IX} .< {IY} <-> -. {IY} {FL} {IX} ) )"),
        ("t1", "syl3anc", "to ix iy t0"),
        ("u0", "tltnle", "b ll s", f"|- ( ( F e. Toset /\\ Y e. B /\\ X e. "
         f"B ) -> ( Y .< X <-> -. X {FL} Y ) )"),
        ("u1", "syl3anc", "to y x u0"),
        ("qed", "3bitr4d", "n t1 u1"),
    ],
)

ofldinvlt = fthm(
    "ofldinvlt", "inv__strictAnti" + SUB0,
    "In an ordered field, inversion reverses strict comparison of "
    "positive elements.",
    [FX, FY, ("h", "|- ( ph -> .0. .< Y )"),
     ("k", "|- ( ph -> Y .< X )")],
    f"{IX} .< {IY}",
    fstart() + [
        ("gi", "plttr", "b s", "|- ( ( F e. Poset /\\ ( .0. e. B /\\ "
         "Y e. B /\\ X e. B ) ) -> ( ( .0. .< Y /\\ Y .< X ) -> .0. .< X "
         ") )"),
        ("gt", "syl13anc", "po zb y x gi"),
        ("gx", "mp2and", "h k gt"),
        ("a", "ofldinvltbi", "b z s i r x y gx h",
         f"|- ( ph -> ( {IX} .< {IY} <-> Y .< X ) )"),
        ("qed", "mpbird", "k a"),
    ],
)

ALL = [
    orngmullt1ln, orngmulgt1ln, orngmullt1rn, orngmulgt1rn,
    ornglmulletr, ornglmullttr, orngllemultr, ornglltmultr,
    orngrmulletr, orngrmullttr, orngrlemultr, orngrltmultr,
    orngaddle2mul,
    ofld1dvge0, ofld1dvlt0, ofld1dvle0,
    oflddvgt0n, oflddvlt0, oflddvlt0r, oflddvge0n,
    orngmulgt0bl, orngmulgt0br, orngmulgt0bi,
    ofldinvle, ofldinvlebi, ofldinvltbi, ofldinvlt,
]
