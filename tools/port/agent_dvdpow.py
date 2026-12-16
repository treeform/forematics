"""Divisibility in domains, commutative rings and with powers, from Mathlib.

set.mm's ` X ( ||r `` R ) Y ` means ` E. z e. B ( z .x. X ) = Y ` , so ` Y `
is a left multiple of ` X ` .  Each Mathlib statement keeps its literal form
with ` .|| ` in place of ` ∣ ` ; it is stated for a ring or a domain when
that literal form holds for left multiples, and for a commutative ring or an
integral domain otherwise.  Powers are group multiples in the multiplicative
monoid, ` .^ = ( .g ` ( mulGrp ` R ) ) ` .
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
    "m": "|- .- = ( -g ` R )",
    "z": "|- .0. = ( 0g ` R )",
    "u": "|- U = ( Unit ` R )",
    "e": "|- .^ = ( .g ` ( mulGrp ` R ) )",
}

# Internal stand-ins for classes that do not occur in a statement.
T = "( .r ` R )"
P = "( +g ` R )"
ONE = "( 1r ` R )"
MG = "( mulGrp ` R )"
NZ = "( B \\ { .0. } )"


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


def proj3(ante, names=("c", "h1", "h2")):
    """The three projections of a triple antecedent."""
    parts = ante[2:-2].split(" /\\ ")
    if len(parts) != 3:
        raise ValueError(ante)
    return [
        (names[0], "simp1", "", f"|- ( {ante} -> {parts[0]} )"),
        (names[1], "simp2", "", f"|- ( {ante} -> {parts[1]} )"),
        (names[2], "simp3", "", f"|- ( {ante} -> {parts[2]} )"),
    ]


def xcl(name, x, y, h):
    """Derives ` x e. B ` from ` x .|| y ` under the same antecedent."""
    return [
        (name + "0", "dvdsrcl", "b d", f"|- ( {x} .|| {y} -> {x} e. B )"),
        (name, "syl", f"{h} {name}0"),
    ]


def ycl(name, x, y, h):
    """Derives ` y e. B ` from ` x .|| y ` , with step ` r ` the ring."""
    return [
        (name + "0", "dvdsrcl2", "b d",
         f"|- ( ( R e. Ring /\\ {x} .|| {y} ) -> {y} e. B )"),
        (name, "syl2anc", f"r {h} {name}0"),
    ]


def mgp(t="t"):
    """Base set and operation of the multiplicative monoid."""
    return eqid("mg", MG) + [
        ("mb", "mgpbas", "mg b"),
        ("mp", "mgpplusg", f"mg {t}"),
    ]


def mnd(name, r="r"):
    """` ( ante -> ( mulGrp ` R ) e. Mnd ) ` from the ring step ` r ` ."""
    return [
        (name + "0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        (name, "syl", f"{r} {name}0"),
    ]


def powcl(name, n, x, hm, hn, hx):
    """` ( ante -> ( n .^ x ) e. B ) ` ."""
    return [
        (name + "0", "mulgnn0cl", "mb e",
         f"|- ( ( {MG} e. Mnd /\\ {n} e. NN0 /\\ {x} e. B ) -> "
         f"( {n} .^ {x} ) e. B )"),
        (name, "syl3anc", f"{hm} {hn} {hx} {name}0"),
    ]


# mul_dvd_mul_iff_right, literal form, true in every domain.
A = f"( R e. Domn /\\ X e. {NZ} /\\ ( Y e. B /\\ Z e. B ) )"
C = f"( {A} /\\ z e. B )"
DVZ = ["$d z B $.", "$d z R $.", "$d z X $.", "$d z Y $.", "$d z Z $.",
       "$d z .0. $.", "$d z .x. $."]
domndvdsrcan = thm(
    "domndvdsrcan", "mul__dvd__mul__iff__right", GZDVD,
    "In a domain, a nonzero right factor can be cancelled from a "
    "divisibility.  Mathlib states it for commutative monoids; with "
    "left multiples it holds in every domain.  Compare ~ domnrcanb .",
    "b d t z", A, "( ( Y .x. X ) .|| ( Z .x. X ) <-> Y .|| Z )",
    [
        ("dm", "simp1", "", f"|- ( {A} -> R e. Domn )"),
        ("x0", "simp2", "", f"|- ( {A} -> X e. {NZ} )"),
        ("y", "simp3l", "", f"|- ( {A} -> Y e. B )"),
        ("zb", "simp3r", "", f"|- ( {A} -> Z e. B )"),
        ("x", "eldifad", "x0"),
        ("rr0", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
        ("rr", "syl", "dm rr0"),
        ("cd", "adantr", "dm", f"|- ( {C} -> R e. Domn )"),
        ("cr", "adantr", "rr", f"|- ( {C} -> R e. Ring )"),
        ("cx0", "adantr", "x0", f"|- ( {C} -> X e. {NZ} )"),
        ("cx", "adantr", "x", f"|- ( {C} -> X e. B )"),
        ("cy", "adantr", "y", f"|- ( {C} -> Y e. B )"),
        ("cz", "adantr", "zb", f"|- ( {C} -> Z e. B )"),
        ("cw", "simpr", "", f"|- ( {C} -> z e. B )"),
        ("wy", "ringcld", "b t cr cw cy"),
        ("as", "ringassd", "b t cr cw cy cx"),
        ("cn", "domnrcanb", "b z t wy cz cx0 cd"),
        ("eq", "eqeq1d", "as",
         f"|- ( {C} -> ( ( ( z .x. Y ) .x. X ) = ( Z .x. X ) <-> "
         f"( z .x. ( Y .x. X ) ) = ( Z .x. X ) ) )"),
        ("in", "bitr3d", "eq cn"),
        ("rx", "rexbidva", "in"),
        ("yx", "ringcld", "b t rr y x"),
        ("e10", "dvdsr2", "b d t",
         "|- ( ( Y .x. X ) e. B -> ( ( Y .x. X ) .|| ( Z .x. X ) <-> "
         "E. z e. B ( z .x. ( Y .x. X ) ) = ( Z .x. X ) ) )"),
        ("e1", "syl", "yx e10"),
        ("e20", "dvdsr2", "b d t",
         "|- ( Y e. B -> ( Y .|| Z <-> E. z e. B ( z .x. Y ) = Z ) )"),
        ("e2", "syl", "y e20"),
        ("qed", "3bitr4d", "rx e1 e2"),
    ],
    DVZ,
)

# mul_dvd_mul_iff_left, literal form, needs commutativity.
A = f"( R e. IDomn /\\ X e. {NZ} /\\ ( Y e. B /\\ Z e. B ) )"
idomdvdsrcan = thm(
    "idomdvdsrcan", "mul__dvd__mul__iff__left", GZDVD,
    "In an integral domain, a nonzero left factor can be cancelled from a "
    "divisibility.  Compare ~ domndvdsrcan .",
    "b d t z", A, "( ( X .x. Y ) .|| ( X .x. Z ) <-> Y .|| Z )",
    [
        ("rd", "simp1", "", f"|- ( {A} -> R e. IDomn )"),
        ("x0", "simp2", "", f"|- ( {A} -> X e. {NZ} )"),
        ("yz", "simp3", "", f"|- ( {A} -> ( Y e. B /\\ Z e. B ) )"),
        ("y", "simp3l", "", f"|- ( {A} -> Y e. B )"),
        ("zb", "simp3r", "", f"|- ( {A} -> Z e. B )"),
        ("c", "idomcringd", "rd"),
        ("dm", "idomdomd", "rd"),
        ("x", "eldifad", "x0"),
        ("c1", "crngcomd", "b t c x y"),
        ("c2", "crngcomd", "b t c x zb"),
        ("b1", "breq12d", "c1 c2",
         f"|- ( {A} -> ( ( X .x. Y ) .|| ( X .x. Z ) <-> "
         f"( Y .x. X ) .|| ( Z .x. X ) ) )"),
        ("k0", "domndvdsrcan", "b d t z",
         f"|- ( ( R e. Domn /\\ X e. {NZ} /\\ ( Y e. B /\\ Z e. B ) ) -> "
         f"( ( Y .x. X ) .|| ( Z .x. X ) <-> Y .|| Z ) )"),
        ("k", "syl3anc", "dm x0 yz k0"),
        ("qed", "bitrd", "b1 k"),
    ],
)

# dvd_iff_dvd_of_dvd_sub.
A = "( R e. Ring /\\ ( Y e. B /\\ Z e. B ) /\\ X .|| ( Y .- Z ) )"
dvdsrsubiff = thm(
    "dvdsrsubiff", "dvd__iff__dvd__of__dvd__sub", RDVD,
    "If an element divides ` ( Y .- Z ) ` , it divides ` Y ` iff it "
    "divides ` Z ` .  Compare ~ dvdsrsubr .",
    "b d m", A, "( X .|| Y <-> X .|| Z )",
    eqid("p", P) + [
        ("r", "simp1", "", f"|- ( {A} -> R e. Ring )"),
        ("y", "simp2l", "", f"|- ( {A} -> Y e. B )"),
        ("zb", "simp2r", "", f"|- ( {A} -> Z e. B )"),
        ("h", "simp3", "", f"|- ( {A} -> X .|| ( Y .- Z ) )"),
        ("g", "ringgrpd", "r"),
        ("np0", "grpnpcan", "b p m",
         f"|- ( ( R e. Grp /\\ Y e. B /\\ Z e. B ) -> "
         f"( ( Y .- Z ) {P} Z ) = Y )"),
        ("np", "syl3anc", "g y zb np0"),
        ("a0", "dvdsraddr", "b d p",
         f"|- ( ( R e. Ring /\\ X .|| ( Y .- Z ) /\\ Z e. B ) -> "
         f"( X .|| ( ( Y .- Z ) {P} Z ) <-> X .|| Z ) )"),
        ("a", "syl3anc", "r h zb a0"),
        ("b1", "breq2d", "np",
         f"|- ( {A} -> ( X .|| ( ( Y .- Z ) {P} Z ) <-> X .|| Y ) )"),
        ("qed", "bitr3d", "b1 a"),
    ],
)

# dvd_mul_right.
A = "( R e. CRing /\\ X e. B /\\ Y e. B )"
dvdsrmulr = thm(
    "dvdsrmulr", "dvd__mul__right", DBASIC,
    "In a commutative ring, an element divides its products with other "
    "elements on the right.  Compare ~ dvdsrmul .",
    "b d t", A, "X .|| ( X .x. Y )",
    proj3(A) + [
        ("m0", "dvdsrmul", "b d t",
         "|- ( ( X e. B /\\ Y e. B ) -> X .|| ( Y .x. X ) )"),
        ("m", "syl2anc", "h1 h2 m0"),
        ("cm", "crngcomd", "b t c h1 h2"),
        ("qed", "breqtrrd", "m cm"),
    ],
)

# dvd_mul_of_dvd_left.
A = "( R e. CRing /\\ Z e. B /\\ X .|| Y )"
dvdsrmulr2 = thm(
    "dvdsrmulr2", "dvd__mul__of__dvd__left", DBASIC,
    "In a commutative ring, an element divides every right multiple of an "
    "element it divides.  Compare ~ dvdsrmull .",
    "b d t", A, "X .|| ( Y .x. Z )",
    proj3(A) + [("r", "crngringd", "c")] + ycl("yb", "X", "Y", "h2") + [
        ("m0", "dvdsrmull", "b d t",
         "|- ( ( R e. Ring /\\ Z e. B /\\ X .|| Y ) -> "
         "X .|| ( Z .x. Y ) )"),
        ("m", "syl3anc", "r h1 h2 m0"),
        ("cm", "crngcomd", "b t c yb h1"),
        ("qed", "breqtrrd", "m cm"),
    ],
)

# dvd_of_mul_right_dvd.
A = "( ( R e. CRing /\\ X e. B /\\ Y e. B ) /\\ ( X .x. Y ) .|| Z )"
dvdsrfacl = thm(
    "dvdsrfacl", "dvd__of__mul__right__dvd", DBASIC,
    "In a commutative ring, if a product divides an element, so does its "
    "left factor.  Compare ~ dvdsrfacr .",
    "b d t", A, "X .|| Z",
    [
        ("c", "simpl1", "", f"|- ( {A} -> R e. CRing )"),
        ("x", "simpl2", "", f"|- ( {A} -> X e. B )"),
        ("y", "simpl3", "", f"|- ( {A} -> Y e. B )"),
        ("h", "simpr", "", f"|- ( {A} -> ( X .x. Y ) .|| Z )"),
        ("r", "crngringd", "c"),
        ("cm", "crngcomd", "b t c x y"),
        ("h2", "breq1d", "cm",
         f"|- ( {A} -> ( ( X .x. Y ) .|| Z <-> ( Y .x. X ) .|| Z ) )"),
        ("h3", "mpbid", "h h2"),
        ("tr", "3jca", "r x y"),
        ("f0", "dvdsrfacr", "b d t",
         "|- ( ( ( R e. Ring /\\ X e. B /\\ Y e. B ) /\\ "
         "( Y .x. X ) .|| Z ) -> X .|| Z )"),
        ("qed", "syl2anc", "tr h3 f0"),
    ],
)

# mul_dvd_mul_left.
A = "( R e. CRing /\\ X e. B /\\ Y .|| Z )"
dvdsrmul2 = thm(
    "dvdsrmul2", "mul__dvd__mul__left", DBASIC,
    "In a commutative ring, divisibility is preserved by multiplying both "
    "sides on the left.  Compare ~ dvdsrmul1 .",
    "b d t", A, "( X .x. Y ) .|| ( X .x. Z )",
    proj3(A) + [("r", "crngringd", "c")] + xcl("yb", "Y", "Z", "h2")
    + ycl("zb", "Y", "Z", "h2") + [
        ("m0", "dvdsrmul1", "b d t",
         "|- ( ( R e. Ring /\\ X e. B /\\ Y .|| Z ) -> "
         "( Y .x. X ) .|| ( Z .x. X ) )"),
        ("m", "syl3anc", "r h1 h2 m0"),
        ("c1", "crngcomd", "b t c h1 yb"),
        ("c2", "crngcomd", "b t c h1 zb"),
        ("b1", "breq12d", "c1 c2",
         f"|- ( {A} -> ( ( X .x. Y ) .|| ( X .x. Z ) <-> "
         f"( Y .x. X ) .|| ( Z .x. X ) ) )"),
        ("qed", "mpbird", "m b1"),
    ],
)


def unitside(label, lean, text, concl, rel, ref, refconcl):
    """A unit factor on the right, from the left-hand form ` ref ` ."""
    a = "( R e. CRing /\\ X e. U /\\ Y e. B )"
    return thm(
        label, lean, DUNITS, text, "b d t u", a, concl,
        proj3(a) + [
            ("r", "crngringd", "c"),
            ("xb0", "unitcl", "b u", "|- ( X e. U -> X e. B )"),
            ("xb", "syl", "h1 xb0"),
            ("cm", "crngcomd", "b t c h2 xb"),
            ("b1", rel, "cm",
             f"|- ( {a} -> ( {concl[2:].split(' <-> ')[0]} <-> "
             f"{refconcl[2:].split(' <-> ')[0]} ) )"),
            ("u0", ref, "b d t u",
             f"|- ( ( R e. Ring /\\ X e. U /\\ Y e. B ) -> {refconcl} )"),
            ("u", "syl3anc", "r h1 h2 u0"),
            ("qed", "bitrd", "b1 u"),
        ],
    )


dvdsrmulunitr = unitside(
    "dvdsrmulunitr", "IsUnit.dvd__mul__right",
    "In a commutative ring, an element divides a right associate of "
    "another element iff it divides that element.  Compare "
    "~ dvdsrmulunit .",
    "( Z .|| ( Y .x. X ) <-> Z .|| Y )", "breq2d", "dvdsrmulunit",
    "( Z .|| ( X .x. Y ) <-> Z .|| Y )",
)

dvdsrunitmulr = unitside(
    "dvdsrunitmulr", "IsUnit.mul__right__dvd",
    "In a commutative ring, a right associate of an element divides "
    "another element iff that element does.  Compare ~ unitmuldvdsr .",
    "( ( Y .x. X ) .|| Z <-> Y .|| Z )", "breq1d", "unitmuldvdsr",
    "( ( X .x. Y ) .|| Z <-> Y .|| Z )",
)

# dvd_pow.
A = "( R e. Ring /\\ X .|| Y /\\ N e. NN )"
NM1 = "( N - 1 )"
dvdsrexp = thm(
    "dvdsrexp", "dvd__pow", DBASIC,
    "An element dividing ` Y ` divides every positive power of ` Y ` .",
    "b d e", A, "X .|| ( N .^ Y )",
    eqid("t", T) + mgp() + proj3(A, ("r", "h1", "h2"))
    + ycl("yb", "X", "Y", "h1") + mnd("mn") + [
        ("k0", "nnm1nn0", "", f"|- ( N e. NN -> {NM1} e. NN0 )"),
        ("k", "syl", "h2 k0"),
    ] + powcl("p", NM1, "Y", "mn", "k", "yb") + [
        ("m0", "dvdsrmull", "b d t",
         f"|- ( ( R e. Ring /\\ ( {NM1} .^ Y ) e. B /\\ X .|| Y ) -> "
         f"X .|| ( ( {NM1} .^ Y ) {T} Y ) )"),
        ("m", "syl3anc", "r p h1 m0"),
        ("s0", "mulgnn0p1", "mb e mp",
         f"|- ( ( {MG} e. Mnd /\\ {NM1} e. NN0 /\\ Y e. B ) -> "
         f"( ( {NM1} + 1 ) .^ Y ) = ( ( {NM1} .^ Y ) {T} Y ) )"),
        ("s", "syl3anc", "mn k yb s0"),
        ("nc", "nncnd", "h2"),
        ("onec", "1cnd", "", f"|- ( {A} -> 1 e. CC )"),
        ("np", "npcand", "nc onec"),
        ("so", "oveq1d", "np",
         f"|- ( {A} -> ( ( {NM1} + 1 ) .^ Y ) = ( N .^ Y ) )"),
        ("se", "eqtr3d", "s so"),
        ("qed", "breqtrd", "m se"),
    ],
)

# dvd_pow_self.
A = "( R e. Ring /\\ X e. B /\\ N e. NN )"
dvdsrexpself = thm(
    "dvdsrexpself", "dvd__pow__self", DBASIC,
    "An element divides each of its positive powers.",
    "b d e", A, "X .|| ( N .^ X )",
    proj3(A, ("r", "h1", "h2")) + [
        ("xx0", "dvdsrid", "b d",
         "|- ( ( R e. Ring /\\ X e. B ) -> X .|| X )"),
        ("xx", "syl2anc", "r h1 xx0"),
        ("p0", "dvdsrexp", "b d e",
         "|- ( ( R e. Ring /\\ X .|| X /\\ N e. NN ) -> X .|| ( N .^ X ) )"),
        ("qed", "syl3anc", "r xx h2 p0"),
    ],
)

# pow_dvd_pow.
A = "( R e. Ring /\\ X e. B /\\ ( M e. NN0 /\\ N e. NN0 /\\ M <_ N ) )"
K = "( N - M )"
dvdsrexple = thm(
    "dvdsrexple", "pow__dvd__pow", DBASIC,
    "A power of an element divides every higher power of it.",
    "b d e", A, "( M .^ X ) .|| ( N .^ X )",
    eqid("t", T) + mgp() + [
        ("r", "simp1", "", f"|- ( {A} -> R e. Ring )"),
        ("x", "simp2", "", f"|- ( {A} -> X e. B )"),
        ("mm", "simp31", "", f"|- ( {A} -> M e. NN0 )"),
        ("nn", "simp32", "", f"|- ( {A} -> N e. NN0 )"),
        ("le", "simp33", "", f"|- ( {A} -> M <_ N )"),
        ("k0", "nn0sub", "",
         f"|- ( ( M e. NN0 /\\ N e. NN0 ) -> ( M <_ N <-> {K} e. NN0 ) )"),
        ("k1", "syl2anc", "mm nn k0"),
        ("k", "mpbid", "le k1"),
    ] + mnd("mn") + powcl("pm", "M", "X", "mn", "mm", "x")
    + powcl("pk", K, "X", "mn", "k", "x") + [
        ("dv0", "dvdsrmul", "b d t",
         f"|- ( ( ( M .^ X ) e. B /\\ ( {K} .^ X ) e. B ) -> "
         f"( M .^ X ) .|| ( ( {K} .^ X ) {T} ( M .^ X ) ) )"),
        ("dv", "syl2anc", "pm pk dv0"),
        ("di0", "mulgnn0dir", "mb e mp",
         f"|- ( ( {MG} e. Mnd /\\ ( {K} e. NN0 /\\ M e. NN0 /\\ X e. B ) ) "
         f"-> ( ( {K} + M ) .^ X ) = ( ( {K} .^ X ) {T} ( M .^ X ) ) )"),
        ("di", "syl13anc", "mn k mm x di0"),
        ("nc", "nn0cnd", "nn"),
        ("mc", "nn0cnd", "mm"),
        ("np", "npcand", "nc mc"),
        ("so", "oveq1d", "np",
         f"|- ( {A} -> ( ( {K} + M ) .^ X ) = ( N .^ X ) )"),
        ("se", "eqtr3d", "di so"),
        ("qed", "breqtrd", "dv se"),
    ],
)

# pow_dvd_pow_of_dvd.
A = "( R e. CRing /\\ X .|| Y /\\ N e. NN0 )"
C = f"( {A} /\\ z e. B )"
PX = "( N .^ X )"
dvdsrexp2 = thm(
    "dvdsrexp2", "pow__dvd__pow__of__dvd", DBASIC,
    "In a commutative ring, divisibility is preserved by taking the same "
    "power of both sides.",
    "b d e", A, f"{PX} .|| ( N .^ Y )",
    eqid("t", T) + mgp() + proj3(A) + [
        ("r0", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("r", "syl", "c r0"),
    ] + xcl("xb", "X", "Y", "h1") + [
        ("e0", "dvdsr2", "b d t",
         f"|- ( X e. B -> ( X .|| Y <-> E. z e. B ( z {T} X ) = Y ) )"),
        ("ee", "syl", "xb e0"),
        ("w", "mpbid", "h1 ee"),
        ("cc", "adantr", "c", f"|- ( {C} -> R e. CRing )"),
        ("cr", "adantr", "r", f"|- ( {C} -> R e. Ring )"),
        ("cn", "adantr", "h2", f"|- ( {C} -> N e. NN0 )"),
        ("cx", "adantr", "xb", f"|- ( {C} -> X e. B )"),
        ("cz", "simpr", "", f"|- ( {C} -> z e. B )"),
        ("cm0", "crngmgp", "mg", f"|- ( R e. CRing -> {MG} e. CMnd )"),
        ("cm", "syl", "cc cm0"),
        ("di0", "mulgnn0di", "mb e mp",
         f"|- ( ( {MG} e. CMnd /\\ ( N e. NN0 /\\ z e. B /\\ X e. B ) ) -> "
         f"( N .^ ( z {T} X ) ) = ( ( N .^ z ) {T} {PX} ) )"),
        ("di", "syl13anc", "cm cn cz cx di0"),
    ] + mnd("mn", "cr") + powcl("pz", "N", "z", "mn", "cn", "cz")
    + powcl("px", "N", "X", "mn", "cn", "cx") + [
        ("dv0", "dvdsrmul", "b d t",
         f"|- ( ( {PX} e. B /\\ ( N .^ z ) e. B ) -> "
         f"{PX} .|| ( ( N .^ z ) {T} {PX} ) )"),
        ("dv", "syl2anc", "px pz dv0"),
        ("dq", "breqtrrd", "dv di"),
        ("bq", "oveq2", "",
         f"|- ( ( z {T} X ) = Y -> ( N .^ ( z {T} X ) ) = ( N .^ Y ) )"),
        ("bq2", "breq2d", "bq",
         f"|- ( ( z {T} X ) = Y -> ( {PX} .|| ( N .^ ( z {T} X ) ) <-> "
         f"{PX} .|| ( N .^ Y ) ) )"),
        ("bq3", "biimpcd", "bq2"),
        ("in", "syl", "dq bq3"),
        ("lim", "rexlimdva", "in"),
        ("qed", "mpd", "w lim"),
    ],
    ["$d z B $.", "$d z R $.", "$d z X $.", "$d z Y $.", "$d z N $.",
     "$d z .|| $.", "$d z .^ $."],
)


def unitcan(label, lean, text, concl, prod, ref, refante, one, idm, lead):
    """` prod .|| X <-> Y e. U ` from a cancellation with ` Z = .1. ` ."""
    a = f"( R e. IDomn /\\ X e. {NZ} /\\ Y e. B )"
    return thm(
        label, lean, GZDVD, text, "b d t z u", a, concl,
        eqid("o", ONE) + [
            ("rd", "simp1", "", f"|- ( {a} -> R e. IDomn )"),
            ("x0", "simp2", "", f"|- ( {a} -> X e. {NZ} )"),
            ("y", "simp3", "", f"|- ( {a} -> Y e. B )"),
            ("x", "eldifad", "x0"),
            ("r", "idomringd", "rd"),
            ("c", "idomcringd", "rd"),
            ("dm", "idomdomd", "rd"),
            ("one", "ringidcld", "b o r"),
            ("yo", "jca", "y one"),
            ("k0", ref, "b d t z",
             f"|- ( ( {refante} /\\ X e. {NZ} /\\ ( Y e. B /\\ {ONE} e. B ) ) "
             f"-> ( {prod} .|| {one} <-> Y .|| {ONE} ) )"),
            ("k", "syl3anc", f"{lead} x0 yo k0"),
            ("ri", idm, "b t o r x"),
            ("b1", "breq2d", "ri",
             f"|- ( {a} -> ( {prod} .|| {one} <-> {prod} .|| X ) )"),
            ("cu0", "crngunit", "u o d",
             f"|- ( R e. CRing -> ( Y e. U <-> Y .|| {ONE} ) )"),
            ("cu", "syl", "c cu0"),
            ("s1", "bitr3d", "b1 k"),
            ("qed", "bitr4d", "s1 cu"),
        ],
    )


idomdvdsrunit = unitcan(
    "idomdvdsrunit", "mul__dvd__left__iff__isUnit",
    "In an integral domain, the product of a nonzero element and ` Y ` "
    "divides that element iff ` Y ` is a unit.",
    "( ( X .x. Y ) .|| X <-> Y e. U )", "( X .x. Y )", "idomdvdsrcan",
    "R e. IDomn", f"( X .x. {ONE} )", "ringridmd", "rd",
)

idomdvdsrunit2 = unitcan(
    "idomdvdsrunit2", "mul__dvd__right__iff__isUnit",
    "In an integral domain, the product of ` Y ` and a nonzero element "
    "divides that element iff ` Y ` is a unit.",
    "( ( Y .x. X ) .|| X <-> Y e. U )", "( Y .x. X )", "domndvdsrcan",
    "R e. Domn", f"( {ONE} .x. X )", "ringlidmd", "dm",
)

ALL = [
    domndvdsrcan, idomdvdsrcan, dvdsrsubiff, dvdsrmulr, dvdsrmulr2,
    dvdsrfacl, dvdsrmul2, dvdsrmulunitr, dvdsrunitmulr, dvdsrexp,
    dvdsrexpself, dvdsrexple, dvdsrexp2, idomdvdsrunit, idomdvdsrunit2,
]
