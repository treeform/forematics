"""Sign and monotonicity facts for ordered rings."""
AUTHOR = "opus"
MRING = "Mathlib.Algebra.Order.Ring.Unbundled.Basic"
MGWZ = "Mathlib.Algebra.Order.GroupWithZero.Basic"
MZLO = "Mathlib.Algebra.Order.ZeroLEOne"

RB = "|- B = ( Base ` R )"
RT = "|- .x. = ( .r ` R )"
RZ = "|- .0. = ( 0g ` R )"
RL = "|- .<_ = ( le ` R )"
RO = "|- .1. = ( 1r ` R )"
RR = "|- ( ph -> R e. oRing )"
RX = "|- ( ph -> X e. B )"
RY = "|- ( ph -> Y e. B )"
RW = "|- ( ph -> Z e. B )"
NV = "( invg ` R )"
MI = "( -g ` R )"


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


def nneg(name, a, fa, fh):
    """Returns steps giving .0. .<_ ( N ` a ) from a .<_ .0. ."""
    return [
        (name + "i", "ogrpinvge0", "b l ni z", f"|- ( ( R e. oGrp /\\ {a} "
         f"e. B ) -> ( .0. .<_ ( {NV} ` {a} ) <-> {a} .<_ .0. ) )"),
        (name + "b", "syl2anc", f"og {fa} {name}i"),
        (name, "mpbird", f"{fh} {name}b"),
    ]


def tr(name, a, b, c, fa, fb, fc):
    """Returns a transitivity step in deduction form."""
    return [
        (name + "i", "postr", "b l", f"|- ( ( R e. Poset /\\ ( {a} e. B /\\ "
         f"{b} e. B /\\ {c} e. B ) ) -> ( ( {a} .<_ {b} /\\ {b} .<_ {c} ) "
         f"-> {a} .<_ {c} ) )"),
        (name, "syl13anc", f"po {fa} {fb} {fc} {name}i"),
    ]


orngmulle0 = rthm(
    "orngmulle0", "mul__nonpos__of__nonneg__of__nonpos", MGWZ,
    "In an ordered ring, the product of a nonnegative and a nonpositive "
    "element is nonpositive.",
    [("x", RX), ("y", RY), ("h", "|- ( ph -> .0. .<_ X )"),
     ("k", "|- ( ph -> Y .<_ .0. )")],
    "( X .x. Y ) .<_ .0.",
    rstart() + [
        ("a", "ornglmulle", "b t z r y zb x l k h",
         "|- ( ph -> ( X .x. Y ) .<_ ( X .x. .0. ) )"),
        ("ei", "ringrz", "b t z",
         "|- ( ( R e. Ring /\\ X e. B ) -> ( X .x. .0. ) = .0. )"),
        ("e", "syl2anc", "rg x ei"),
        ("qed", "breqtrd", "a e"),
    ],
)

orngmulle0r = rthm(
    "orngmulle0r", "mul__nonpos__of__nonpos__of__nonneg", MGWZ,
    "In an ordered ring, the product of a nonpositive and a nonnegative "
    "element is nonpositive.",
    [("x", RX), ("y", RY), ("h", "|- ( ph -> X .<_ .0. )"),
     ("k", "|- ( ph -> .0. .<_ Y )")],
    "( X .x. Y ) .<_ .0.",
    rstart() + [
        ("a", "orngrmulle", "b t z r x zb y l h k",
         "|- ( ph -> ( X .x. Y ) .<_ ( .0. .x. Y ) )"),
        ("ei", "ringlz", "b t z",
         "|- ( ( R e. Ring /\\ Y e. B ) -> ( .0. .x. Y ) = .0. )"),
        ("e", "syl2anc", "rg y ei"),
        ("qed", "breqtrd", "a e"),
    ],
)

NX, NY, NZ = f"( {NV} ` X )", f"( {NV} ` Y )", f"( {NV} ` Z )"

orngmulge0n = rthm(
    "orngmulge0n", "mul__nonneg__of__nonpos__of__nonpos", MRING,
    "In an ordered ring, the product of two nonpositive elements is "
    "nonnegative.  Compare ~ orngmul .",
    [("x", RX), ("y", RY), ("h", "|- ( ph -> X .<_ .0. )"),
     ("k", "|- ( ph -> Y .<_ .0. )")],
    ".0. .<_ ( X .x. Y )",
    rstart() + ncl("nx", "X", "x") + ncl("ny", "Y", "y") +
    nneg("px", "X", "x", "h") + nneg("py", "Y", "y", "k") + [
        ("mi", "orngmul", "b l z t", f"|- ( ( R e. oRing /\\ ( {NX} e. B "
         f"/\\ .0. .<_ {NX} ) /\\ ( {NY} e. B /\\ .0. .<_ {NY} ) ) -> .0. "
         f".<_ ( {NX} .x. {NY} ) )"),
        ("m", "syl122anc", "r nx px ny py mi"),
        ("e", "ringm2neg", "b t ni rg x y",
         f"|- ( ph -> ( {NX} .x. {NY} ) = ( X .x. Y ) )"),
        ("qed", "breqtrd", "m e"),
    ],
)


def mulnp(label, lean, text, left):
    """Builds the antitone multiplication by a nonpositive element."""
    if left:
        concl = "( Z .x. Y ) .<_ ( Z .x. X )"
        big, small = "( Z .x. X )", "( Z .x. Y )"
        prod = f"( {NZ} .x. ( Y {MI} X ) )"
        mi = (f"( {NZ} e. B /\\ .0. .<_ {NZ} ) /\\ ( ( Y {MI} X ) e. B /\\ "
              f".0. .<_ ( Y {MI} X ) )", "r nz pz dz d mi")
        dist = ("ringsubdi", "b t mm rg nz y x",
                f"( ( {NZ} .x. Y ) {MI} ( {NZ} .x. X ) )")
        ny = ("ringmneg1", "b t ni rg w y", f"( {NZ} .x. Y )",
              "( Z .x. Y )")
        nx = ("ringmneg1", "b t ni rg w x", f"( {NZ} .x. X )",
              "( Z .x. X )")
        cls = mcl("zx", "Z", "X", "w", "x") + mcl("zy", "Z", "Y", "w", "y")
        fb, fs = "zx", "zy"
    else:
        concl = "( Y .x. Z ) .<_ ( X .x. Z )"
        big, small = "( X .x. Z )", "( Y .x. Z )"
        prod = f"( ( Y {MI} X ) .x. {NZ} )"
        mi = (f"( ( Y {MI} X ) e. B /\\ .0. .<_ ( Y {MI} X ) ) /\\ ( {NZ} "
              f"e. B /\\ .0. .<_ {NZ} )", "r dz d nz pz mi")
        dist = ("ringsubdir", "b t mm rg y x nz",
                f"( ( Y .x. {NZ} ) {MI} ( X .x. {NZ} ) )")
        ny = ("ringmneg2", "b t ni rg y w", f"( Y .x. {NZ} )",
              "( Y .x. Z )")
        nx = ("ringmneg2", "b t ni rg x w", f"( X .x. {NZ} )",
              "( X .x. Z )")
        cls = mcl("zx", "X", "Z", "x", "w") + mcl("zy", "Y", "Z", "y", "w")
        fb, fs = "zx", "zy"
    return rthm(
        label, lean, MRING, text,
        [("x", RX), ("y", RY), ("w", RW), ("h", "|- ( ph -> X .<_ Y )"),
         ("k", "|- ( ph -> Z .<_ .0. )")],
        concl,
        rstart() + ncl("nz", "Z", "w") + nneg("pz", "Z", "w", "k") + cls + [
            ("dzi", "grpsubcl", "b mm", f"|- ( ( R e. Grp /\\ Y e. B /\\ "
             f"X e. B ) -> ( Y {MI} X ) e. B )"),
            ("dz", "syl3anc", "gr y x dzi"),
            ("di", "ogrpsubge0", "b l z mm", f"|- ( ( R e. oGrp /\\ Y e. B "
             f"/\\ X e. B ) -> ( .0. .<_ ( Y {MI} X ) <-> X .<_ Y ) )"),
            ("db", "syl3anc", "og y x di"),
            ("d", "mpbird", "h db"),
            ("mi", "orngmul", "b l z t", f"|- ( ( R e. oRing /\\ {mi[0]} ) "
             f"-> .0. .<_ {prod} )"),
            ("m", "syl122anc", mi[1]),
            ("e1", dist[0], dist[1], f"|- ( ph -> {prod} = {dist[2]} )"),
            ("e2", ny[0], ny[1],
             f"|- ( ph -> {ny[2]} = ( {NV} ` {ny[3]} ) )"),
            ("e3", nx[0], nx[1],
             f"|- ( ph -> {nx[2]} = ( {NV} ` {nx[3]} ) )"),
            ("e4", "oveq12d", "e2 e3", f"|- ( ph -> {dist[2]} = ( ( {NV} ` "
             f"{small} ) {MI} ( {NV} ` {big} ) ) )"),
            ("abi", "ringabl", "", "|- ( R e. Ring -> R e. Abel )"),
            ("ab", "syl", "rg abi"),
            ("e5", "ablsub2inv", f"b mm ni ab {fs} {fb}",
             f"|- ( ph -> ( ( {NV} ` {small} ) {MI} ( {NV} ` {big} ) ) = "
             f"( {big} {MI} {small} ) )"),
            ("e", "3eqtrd", "e1 e4 e5"),
            ("m2", "breqtrd", "m e"),
            ("si", "ogrpsubge0", "b l z mm", f"|- ( ( R e. oGrp /\\ {big} "
             f"e. B /\\ {small} e. B ) -> ( .0. .<_ ( {big} {MI} {small} ) "
             f"<-> {small} .<_ {big} ) )"),
            ("s", "syl3anc", f"og {fb} {fs} si"),
            ("qed", "mpbid", "m2 s"),
        ],
    )


ornglmullen = mulnp(
    "ornglmullen", "mul__le__mul__of__nonpos__left",
    "In an ordered ring, multiplication on the left by a nonpositive "
    "element reverses comparison.  Compare ~ ornglmulle .",
    True,
)

orngrmullen = mulnp(
    "orngrmullen", "mul__le__mul__of__nonpos__right",
    "In an ordered ring, multiplication on the right by a nonpositive "
    "element reverses comparison.  Compare ~ orngrmulle .",
    False,
)

AF = "( F e. oRing /\\ F e. NzRing )"

orng0lt1 = dict(
    label="orng0lt1", lean="zero__lt__one", module=MZLO,
    text="In a nonzero ordered ring, the ring unity is strictly positive.  "
    "Generalization of ~ ofldlt1 .",
    hyps=[("z", "|- .0. = ( 0g ` F )"), ("o", "|- .1. = ( 1r ` F )"),
          ("s", "|- .< = ( lt ` F )")],
    concl=f"|- ( {AF} -> .0. .< .1. )",
    steps=[
        ("a1", "simpl", "", f"|- ( {AF} -> F e. oRing )"),
        ("a2", "simpr", "", f"|- ( {AF} -> F e. NzRing )"),
        ("le", "eqid", "", "|- ( le ` F ) = ( le ` F )"),
        ("lei", "orng0le1", "z o le",
         "|- ( F e. oRing -> .0. ( le ` F ) .1. )"),
        ("l", "syl", "a1 lei"),
        ("nei", "nzrnz", "o z", "|- ( F e. NzRing -> .1. =/= .0. )"),
        ("n1", "syl", "a2 nei"),
        ("n", "necomd", "n1"),
        ("v0", "fvexi", "z", "|- .0. e. _V"),
        ("v1", "fvexi", "o", "|- .1. e. _V"),
        ("w0", "a1i", "v0", f"|- ( {AF} -> .0. e. _V )"),
        ("w1", "a1i", "v1", f"|- ( {AF} -> .1. e. _V )"),
        ("pvi", "pltval", "le s", "|- ( ( F e. oRing /\\ .0. e. _V /\\ .1. "
         "e. _V ) -> ( .0. .< .1. <-> ( .0. ( le ` F ) .1. /\\ .0. =/= .1. "
         ") ) )"),
        ("pv", "syl3anc", "a1 w0 w1 pvi"),
        ("qed", "mpbir2and", "l n pv"),
    ],
)

orngneg1lt0 = dict(
    label="orngneg1lt0", lean="neg__one__lt__zero", module=MRING,
    text="In a nonzero ordered ring, minus the ring unity is strictly "
    "negative.",
    hyps=[("z", "|- .0. = ( 0g ` F )"), ("o", "|- .1. = ( 1r ` F )"),
          ("s", "|- .< = ( lt ` F )"), ("i", "|- I = ( invg ` F )")],
    concl=f"|- ( {AF} -> ( I ` .1. ) .< .0. )",
    steps=[
        ("a", "orng0lt1", "z o s", f"|- ( {AF} -> .0. .< .1. )"),
        ("a1", "simpl", "", f"|- ( {AF} -> F e. oRing )"),
        ("a2", "simpr", "", f"|- ( {AF} -> F e. NzRing )"),
        ("ogi", "orngogrp", "", "|- ( F e. oRing -> F e. oGrp )"),
        ("og", "syl", "a1 ogi"),
        ("bb", "eqid", "", "|- ( Base ` F ) = ( Base ` F )"),
        ("nri", "nzrring", "", "|- ( F e. NzRing -> F e. Ring )"),
        ("nr", "syl", "a2 nri"),
        ("ui", "ringidcl", "bb o", "|- ( F e. Ring -> .1. e. ( Base ` F ) )"),
        ("ub", "syl", "nr ui"),
        ("ci", "ogrpinv0lt", "bb s i z", "|- ( ( F e. oGrp /\\ .1. e. "
         "( Base ` F ) ) -> ( .0. .< .1. <-> ( I ` .1. ) .< .0. ) )"),
        ("c", "syl2anc", "og ub ci"),
        ("qed", "mpbid", "a c"),
    ],
)

orngsqrle = rthm(
    "orngsqrle", "mul__self__le__mul__self", MGWZ,
    "In an ordered ring, squaring is monotone on nonnegative elements.  "
    "Compare ~ orngsqr .",
    [("x", RX), ("y", RY), ("h", "|- ( ph -> .0. .<_ X )"),
     ("k", "|- ( ph -> X .<_ Y )")],
    "( X .x. X ) .<_ ( Y .x. Y )",
    rstart() + mcl("xx", "X", "X", "x", "x") + mcl("xy", "X", "Y", "x", "y") +
    mcl("yy", "Y", "Y", "y", "y") + tr("hyt", ".0.", "X", "Y", "zb", "x",
                                       "y") + [
        ("hy", "mp2and", "h k hyt"),
        ("a", "ornglmulle", "b t z r x y x l k h",
         "|- ( ph -> ( X .x. X ) .<_ ( X .x. Y ) )"),
        ("c", "orngrmulle", "b t z r x y y l k hy",
         "|- ( ph -> ( X .x. Y ) .<_ ( Y .x. Y ) )"),
    ] + tr("tt", "( X .x. X )", "( X .x. Y )", "( Y .x. Y )", "xx", "xy",
           "yy") + [
        ("qed", "mp2and", "a c tt"),
    ],
)


def onemul(label, lean, text, ge, left):
    """Builds comparisons of X with products by an element against 1."""
    if ge:
        k = "|- ( ph -> .1. .<_ Y )"
        lo, hi, fl, fh = ".1.", "Y", "ub", "y"
    else:
        k = "|- ( ph -> Y .<_ .1. )"
        lo, hi, fl, fh = "Y", ".1.", "y", "ub"
    if left:
        base, ref, idm = "orngrmulle", "( {} .x. X )", "ringlidm"
        ident = ("|- ( ( R e. Ring /\\ X e. B ) -> ( .1. .x. X ) = X )")
    else:
        base, ref, idm = "ornglmulle", "( X .x. {} )", "ringridm"
        ident = ("|- ( ( R e. Ring /\\ X e. B ) -> ( X .x. .1. ) = X )")
    a = f"|- ( ph -> {ref.format(lo)} .<_ {ref.format(hi)} )"
    prod = ref.format("Y")
    if ge:
        concl, last = f"X .<_ {prod}", ("eqbrtrrd", "e a")
    else:
        concl, last = f"{prod} .<_ X", ("breqtrd", "a e")
    return rthm(
        label, lean, MGWZ, text,
        [("x", RX), ("y", RY), ("h", "|- ( ph -> .0. .<_ X )"), ("k", k)],
        concl,
        rstart() + one() + [
            ("a", base, f"b t z r {fl} {fh} x l k h", a),
            ("ei", idm, "b t o", ident),
            ("e", "syl2anc", "rg x ei"),
            ("qed",) + last,
        ],
        one=True,
    )


orngmulge1l = onemul(
    "orngmulge1l", "le__mul__of__one__le__left",
    "In an ordered ring, a nonnegative element is below its product with "
    "an element above the unity on the left.",
    True, True,
)

orngmulge1r = onemul(
    "orngmulge1r", "le__mul__of__one__le__right",
    "In an ordered ring, a nonnegative element is below its product with "
    "an element above the unity on the right.",
    True, False,
)

orngmulle1l = onemul(
    "orngmulle1l", "mul__le__of__le__one__left",
    "In an ordered ring, the product of an element below the unity with "
    "a nonnegative element on the right is below that element.",
    False, True,
)

orngmulle1r = onemul(
    "orngmulle1r", "mul__le__of__le__one__right",
    "In an ordered ring, the product of a nonnegative element with an "
    "element below the unity on the right is below the first element.",
    False, False,
)

orng1lemul = rthm(
    "orng1lemul", "one__le__mul__of__one__le__of__one__le", MGWZ,
    "In an ordered ring, the product of two elements above the unity is "
    "above the unity.",
    [("x", RX), ("y", RY), ("h", "|- ( ph -> .1. .<_ X )"),
     ("k", "|- ( ph -> .1. .<_ Y )")],
    ".1. .<_ ( X .x. Y )",
    rstart() + one() + mcl("xy", "X", "Y", "x", "y") + [
        ("p1i", "orng0le1", "z o l", "|- ( R e. oRing -> .0. .<_ .1. )"),
        ("p1", "syl", "r p1i"),
    ] + tr("pxt", ".0.", ".1.", "X", "zb", "ub", "x") + [
        ("px", "mp2and", "p1 h pxt"),
        ("a", "orngmulge1r", "b t z l o r x y px k",
         "|- ( ph -> X .<_ ( X .x. Y ) )"),
    ] + tr("tt", ".1.", "X", "( X .x. Y )", "ub", "x", "xy") + [
        ("qed", "mp2and", "h a tt"),
    ],
    one=True,
)

ALL = [
    orngmulle0, orngmulle0r, orngmulge0n, ornglmullen, orngrmullen,
    orng0lt1, orngneg1lt0, orngsqrle, orngmulge1l, orngmulge1r,
    orngmulle1l, orngmulle1r, orng1lemul,
]
