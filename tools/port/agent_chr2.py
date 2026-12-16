"""Characteristic two and the order of minus one, from Mathlib."""
AUTHOR = "opus"
C2 = "Mathlib.Algebra.CharP.Two"
OE = "Mathlib.GroupTheory.OrderOfElement"
HC = ("c", "|- C = ( chr ` R )")
HZ = ("z", "|- .0. = ( 0g ` R )")
HB = ("b", "|- B = ( Base ` R )")
HU = ("u", "|- .1. = ( 1r ` R )")
HP = ("p", "|- .+ = ( +g ` R )")
HN = ("n", "|- N = ( invg ` R )")
HM = ("m", "|- M = ( mulGrp ` R )")
NU = "( N ` .1. )"
NZ = "R e. NzRing"
IF = "if ( C = 2 , 1 , 2 )"

RCX = "( R e. Ring /\\ C = 2 /\\ X e. B )"
RCXY = "( R e. Ring /\\ C = 2 /\\ ( X e. B /\\ Y e. B ) )"
RCXYZ = "( R e. Ring /\\ C = 2 /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"


def rcxy():
    """Steps splitting the hypotheses of a statement about two elements."""
    return [
        ("r", "simp1", "", f"|- ( {RCXY} -> R e. Ring )"),
        ("c2", "simp2", "", f"|- ( {RCXY} -> C = 2 )"),
        ("xy", "simp3", "", f"|- ( {RCXY} -> ( X e. B /\\ Y e. B ) )"),
        ("x", "simpld", "xy", f"|- ( {RCXY} -> X e. B )"),
        ("y", "simprd", "xy", f"|- ( {RCXY} -> Y e. B )"),
        ("g0", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r g0"),
    ]


chrtwoaddcanl = dict(
    label="chrtwoaddcanl", lean="CharTwo.add__cancel__left", module=C2,
    text="In a ring of characteristic two, adding an element twice on the "
    "left cancels.",
    hyps=[HB, HC, HZ, HP],
    concl=f"|- ( {RCXY} -> ( X .+ ( X .+ Y ) ) = Y )",
    steps=rcxy() + [
        ("as", "grpass", "b p",
         "|- ( ( R e. Grp /\\ ( X e. B /\\ X e. B /\\ Y e. B ) ) -> "
         "( ( X .+ X ) .+ Y ) = ( X .+ ( X .+ Y ) ) )"),
        ("as2", "syl13anc", "g x x y as"),
        ("ad", "chrtwoadd", "b c z p", f"|- ( {RCX} -> ( X .+ X ) = .0. )"),
        ("ad2", "syl3anc", "r c2 x ad"),
        ("ov", "oveq1d", "ad2",
         f"|- ( {RCXY} -> ( ( X .+ X ) .+ Y ) = ( .0. .+ Y ) )"),
        ("li", "grplid", "b p z",
         "|- ( ( R e. Grp /\\ Y e. B ) -> ( .0. .+ Y ) = Y )"),
        ("li2", "syl2anc", "g y li"),
        ("e", "eqtr3d", "as2 ov"),
        ("qed", "eqtrd", "e li2"),
    ],
)

chrtwoaddcanr = dict(
    label="chrtwoaddcanr", lean="CharTwo.add__cancel__right", module=C2,
    text="In a ring of characteristic two, adding an element twice on the "
    "right cancels.",
    hyps=[HB, HC, HZ, HP],
    concl=f"|- ( {RCXY} -> ( ( X .+ Y ) .+ Y ) = X )",
    steps=rcxy() + [
        ("as", "grpass", "b p",
         "|- ( ( R e. Grp /\\ ( X e. B /\\ Y e. B /\\ Y e. B ) ) -> "
         "( ( X .+ Y ) .+ Y ) = ( X .+ ( Y .+ Y ) ) )"),
        ("as2", "syl13anc", "g x y y as"),
        ("ad", "chrtwoadd", "b c z p",
         "|- ( ( R e. Ring /\\ C = 2 /\\ Y e. B ) -> ( Y .+ Y ) = .0. )"),
        ("ad2", "syl3anc", "r c2 y ad"),
        ("ov", "oveq2d", "ad2",
         f"|- ( {RCXY} -> ( X .+ ( Y .+ Y ) ) = ( X .+ .0. ) )"),
        ("ri", "grprid", "b p z",
         "|- ( ( R e. Grp /\\ X e. B ) -> ( X .+ .0. ) = X )"),
        ("ri2", "syl2anc", "g x ri"),
        ("qed", "3eqtrd", "as2 ov ri2"),
    ],
)

IV = "( invg ` R )"
chrtwoadd0b = dict(
    label="chrtwoadd0b", lean="CharTwo.add__eq__zero", module=C2,
    text="In a ring of characteristic two, a sum is zero iff the two terms "
    "are equal.",
    hyps=[HB, HC, HZ, HP],
    concl=f"|- ( {RCXY} -> ( ( X .+ Y ) = .0. <-> X = Y ) )",
    steps=rcxy() + [
        ("ni", "eqid", "", f"|- {IV} = {IV}"),
        ("gi", "grpinvid1", "b p z ni",
         "|- ( ( R e. Grp /\\ X e. B /\\ Y e. B ) -> "
         f"( ( {IV} ` X ) = Y <-> ( X .+ Y ) = .0. ) )"),
        ("gi3", "syl3anc", "g x y gi"),
        ("ng", "chrtwoneg", "b c z p ni",
         f"|- ( {RCX} -> ( {IV} ` X ) = X )"),
        ("ng3", "syl3anc", "r c2 x ng"),
        ("eq", "eqeq1d", "ng3",
         f"|- ( {RCXY} -> ( ( {IV} ` X ) = Y <-> X = Y ) )"),
        ("qed", "bitr3d", "gi3 eq"),
    ],
)

SB = "( -g ` R )"
chrtwoaddeq = dict(
    label="chrtwoaddeq", lean="CharTwo.add__eq__iff__eq__add", module=C2,
    text="In a ring of characteristic two, a term can be moved to the other "
    "side of an equation without changing its sign.",
    hyps=[HB, HC, HP],
    concl=f"|- ( {RCXYZ} -> ( ( X .+ Y ) = Z <-> X = ( Z .+ Y ) ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {RCXYZ} -> R e. Ring )"),
        ("c2", "simp2", "", f"|- ( {RCXYZ} -> C = 2 )"),
        ("xyz", "simp3", "",
         f"|- ( {RCXYZ} -> ( X e. B /\\ Y e. B /\\ Z e. B ) )"),
        ("x", "simp1d", "xyz", f"|- ( {RCXYZ} -> X e. B )"),
        ("y", "simp2d", "xyz", f"|- ( {RCXYZ} -> Y e. B )"),
        ("z", "simp3d", "xyz", f"|- ( {RCXYZ} -> Z e. B )"),
        ("g0", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r g0"),
        ("mi", "eqid", "", f"|- {SB} = {SB}"),
        ("gs", "grpsubadd", "b p mi",
         "|- ( ( R e. Grp /\\ ( Z e. B /\\ Y e. B /\\ X e. B ) ) -> "
         f"( ( Z {SB} Y ) = X <-> ( X .+ Y ) = Z ) )"),
        ("gs2", "syl13anc", "g z y x gs"),
        ("zy", "jca", "z y", f"|- ( {RCXYZ} -> ( Z e. B /\\ Y e. B ) )"),
        ("sb", "chrtwosub", "b c p mi",
         "|- ( ( R e. Ring /\\ C = 2 /\\ ( Z e. B /\\ Y e. B ) ) -> "
         f"( Z {SB} Y ) = ( Z .+ Y ) )"),
        ("sb3", "syl3anc", "r c2 zy sb"),
        ("e1", "eqeq1d", "sb3",
         f"|- ( {RCXYZ} -> ( ( Z {SB} Y ) = X <-> ( Z .+ Y ) = X ) )"),
        ("e2", "bitr3d", "gs2 e1"),
        ("ec", "eqcom", "", "|- ( ( Z .+ Y ) = X <-> X = ( Z .+ Y ) )"),
        ("qed", "bitrdi", "e2 ec"),
    ],
)

chrtwomulg2 = dict(
    label="chrtwomulg2", lean="CharTwo.two__nsmul", module=C2,
    text="In a ring of characteristic two, twice every element is zero.",
    hyps=[HB, HC, HZ, ("t", "|- .x. = ( .g ` R )")],
    concl=f"|- ( {RCX} -> ( 2 .x. X ) = .0. )",
    steps=[
        ("x", "simp3", "", f"|- ( {RCX} -> X e. B )"),
        ("pi", "eqid", "", "|- ( +g ` R ) = ( +g ` R )"),
        ("m2", "mulg2", "b t pi",
         "|- ( X e. B -> ( 2 .x. X ) = ( X ( +g ` R ) X ) )"),
        ("m22", "syl", "x m2"),
        ("ad", "chrtwoadd", "b c z pi",
         f"|- ( {RCX} -> ( X ( +g ` R ) X ) = .0. )"),
        ("qed", "eqtrd", "m22 ad"),
    ],
)

K = f"( {NZ} /\\ -. C = 2 )"
GM = "( .g ` M )"
TR = "( .r ` R )"
mgpodneg1 = dict(
    label="mgpodneg1", lean="orderOf__neg__one", module=OE,
    text="In the multiplicative monoid of a nonzero ring, minus one has "
    "order one if the characteristic is two and order two otherwise.",
    hyps=[HB, HC, HU, HN, HM, ("o", "|- O = ( od ` M )")],
    concl=f"|- ( {NZ} -> ( O ` {NU} ) = {IF} )",
    steps=[
        ("zi", "eqid", "", "|- ( 0g ` R ) = ( 0g ` R )"),
        ("pi", "eqid", "", "|- ( +g ` R ) = ( +g ` R )"),
        ("ti", "eqid", "", f"|- {TR} = {TR}"),
        ("gi", "eqid", "", f"|- {GM} = {GM}"),
        ("nr", "nzrring", "", f"|- ( {NZ} -> R e. Ring )"),
        ("mm", "ringmgp", "m", "|- ( R e. Ring -> M e. Mnd )"),
        ("mn", "syl", "nr mm"),
        ("ui", "ringidval", "m u", "|- .1. = ( 0g ` M )"),
        ("mb", "mgpbas", "m b", "|- B = ( Base ` M )"),
        ("t1", "chrtwoneg1b", "b c zi u pi n",
         f"|- ( {NZ} -> ( C = 2 <-> {NU} = .1. ) )"),
        ("t2", "biimpa", "t1"),
        ("f1", "fveq2d", "t2",
         f"|- ( ( {NZ} /\\ C = 2 ) -> ( O ` {NU} ) = ( O ` .1. ) )"),
        ("o1", "mndod1", "o ui", "|- ( M e. Mnd -> ( O ` .1. ) = 1 )"),
        ("o2", "syl", "mn o1"),
        ("o3", "adantr", "o2",
         f"|- ( ( {NZ} /\\ C = 2 ) -> ( O ` .1. ) = 1 )"),
        ("it", "iftrue", "", f"|- ( C = 2 -> {IF} = 1 )"),
        ("it2", "adantl", "it", f"|- ( ( {NZ} /\\ C = 2 ) -> {IF} = 1 )"),
        ("f2", "eqtrd", "f1 o3"),
        ("ca", "eqtr4d", "f2 it2"),
        ("ra", "adantr", "nr", f"|- ( {K} -> R e. Ring )"),
        ("nk", "simpl", "", f"|- ( {K} -> {NZ} )"),
        ("nq", "simpr", "", f"|- ( {K} -> -. C = 2 )"),
        ("ne", "neqned", "nq", f"|- ( {K} -> C =/= 2 )"),
        ("n1", "chrne2neg1", "b c zi u pi n",
         f"|- ( ( {NZ} /\\ C =/= 2 ) -> {NU} =/= .1. )"),
        ("n2", "syl2anc", "nk ne n1"),
        ("gr", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("gk", "syl", "ra gr"),
        ("uc", "ringidcl", "b u", "|- ( R e. Ring -> .1. e. B )"),
        ("uk", "syl", "ra uc"),
        ("nc", "grpinvcl", "b n",
         f"|- ( ( R e. Grp /\\ .1. e. B ) -> {NU} e. B )"),
        ("nck", "syl2anc", "gk uk nc"),
        ("mk", "syl", "ra mm"),
        ("2p", "2prm", ""),
        ("2pk", "a1i", "2p", f"|- ( {K} -> 2 e. Prime )"),
        ("op", "odeqprm", "mb o gi ui",
         f"|- ( ( M e. Mnd /\\ {NU} e. B /\\ 2 e. Prime ) -> "
         f"( ( O ` {NU} ) = 2 <-> ( ( 2 {GM} {NU} ) = .1. /\\ "
         f"{NU} =/= .1. ) ) )"),
        ("op3", "syl3anc", "mk nck 2pk op"),
        ("tp", "mgpplusg", "m ti", f"|- {TR} = ( +g ` M )"),
        ("m2", "mulg2", "mb gi tp",
         f"|- ( {NU} e. B -> ( 2 {GM} {NU} ) = ( {NU} {TR} {NU} ) )"),
        ("m2k", "syl", "nck m2"),
        ("rm", "ringm2neg", "b ti n ra uk uk",
         f"|- ( {K} -> ( {NU} {TR} {NU} ) = ( .1. {TR} .1. ) )"),
        ("li", "ringlidm", "b ti u",
         f"|- ( ( R e. Ring /\\ .1. e. B ) -> ( .1. {TR} .1. ) = .1. )"),
        ("lik", "syl2anc", "ra uk li"),
        ("sq", "3eqtrd", "m2k rm lik"),
        ("cj", "jca", "sq n2"),
        ("ov", "mpbird", "cj op3"),
        ("if", "iffalse", "", f"|- ( -. C = 2 -> {IF} = 2 )"),
        ("ifk", "syl", "nq if"),
        ("cb", "eqtr4d", "ov ifk"),
        ("qed", "pm2.61dan", "ca cb"),
    ],
)

unitodneg1 = dict(
    label="unitodneg1", lean="Units.orderOf__neg__one", module=OE,
    text="In the unit group of a nonzero ring, minus one has order one if "
    "the characteristic is two and order two otherwise.",
    hyps=[HC, HU, HN, ("e", "|- U = ( Unit ` R )"), HM,
          ("h", "|- H = ( M |`s U )"), ("q", "|- P = ( od ` H )")],
    concl=f"|- ( {NZ} -> ( P ` {NU} ) = {IF} )",
    steps=[
        ("bi", "eqid", "", "|- ( Base ` R ) = ( Base ` R )"),
        ("oi", "eqid", "", "|- ( od ` M ) = ( od ` M )"),
        ("a", "mgpodneg1", "bi c u n m oi",
         f"|- ( {NZ} -> ( ( od ` M ) ` {NU} ) = {IF} )"),
        ("nr", "nzrring", "", f"|- ( {NZ} -> R e. Ring )"),
        ("1u", "1unit", "e u", "|- ( R e. Ring -> .1. e. U )"),
        ("1u2", "syl", "nr 1u"),
        ("nu", "unitnegcl", "e n",
         f"|- ( ( R e. Ring /\\ .1. e. U ) -> {NU} e. U )"),
        ("nu2", "syl2anc", "nr 1u2 nu"),
        ("ud", "unitod", "e m h oi q",
         f"|- ( ( R e. Ring /\\ {NU} e. U ) -> "
         f"( ( od ` M ) ` {NU} ) = ( P ` {NU} ) )"),
        ("ud2", "syl2anc", "nr nu2 ud"),
        ("qed", "eqtr3d", "ud2 a"),
    ],
)

ALL = [chrtwoaddcanl, chrtwoaddcanr, chrtwoadd0b, chrtwoaddeq, chrtwomulg2,
       mgpodneg1, unitodneg1]
