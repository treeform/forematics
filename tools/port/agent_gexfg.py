"""The exponent of a group, from Mathlib's GroupTheory.Exponent."""
AUTHOR = "opus"
EXP = "Mathlib.GroupTheory.Exponent"
HB = ("b", "|- X = ( Base ` G )")
HE = ("e", "|- E = ( gEx ` G )")
HO = ("o", "|- O = ( od ` G )")
HT = ("t", "|- .x. = ( .g ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
HY = ("y", "|- Y = ( Base ` H )")
HN = ("n", "|- N = ( invg ` G )")
OA = "( O ` A )"
FH = "F e. ( G GrpHom H )"
EH = "( gEx ` H )"
OG, OH = "( od ` G )", "( od ` H )"
TG, ZG, PG = "( .g ` G )", "( 0g ` G )", "( +g ` G )"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


C1 = f"( G e. Grp /\\ A e. X /\\ {OA} = 0 )"
gexeq0od = dict(
    label="gexeq0od", lean="Monoid.exponent__eq__zero__of__order__zero",
    module=EXP,
    text="If some element of a group has order zero, the exponent of the "
    "group is zero.  Compare ~ gexod .",
    hyps=[HB, HE, HO],
    concl=f"|- ( {C1} -> E = 0 )",
    steps=[
        ("ga", "3simpa", "", f"|- ( {C1} -> ( G e. Grp /\\ A e. X ) )"),
        ("d0", "gexod", "b e o",
         f"|- ( ( G e. Grp /\\ A e. X ) -> {OA} || E )"),
        ("d", "syl", "ga d0"),
        ("o0", "simp3", "", f"|- ( {C1} -> {OA} = 0 )"),
        ("d2", "eqbrtrrd", "o0 d"),
        ("g", "simp1", "", f"|- ( {C1} -> G e. Grp )"),
        ("ec0", "gexcl", "b e", "|- ( G e. Grp -> E e. NN0 )"),
        ("ec", "syl", "g ec0"),
        ("ez", "nn0zd", "ec"),
        ("z0", "0dvds", "", "|- ( E e. ZZ -> ( 0 || E <-> E = 0 ) )"),
        ("zz", "syl", "ez z0"),
        ("qed", "mpbid", "d2 zz"),
    ],
)

C2 = "( ( G e. Grp /\\ A e. X /\\ N e. ZZ ) /\\ E e. NN )"
gexmod = dict(
    label="gexmod", lean="Monoid.pow__eq__mod__exponent", module=EXP,
    text="Multiples of a group element can be taken modulo a nonzero "
    "exponent of the group.  Compare ~ odmod .",
    hyps=[HB, HE, HT, HZ],
    concl=f"|- ( {C2} -> ( ( N mod E ) .x. A ) = ( N .x. A ) )",
    steps=[
        ("g", "simpl1", "", f"|- ( {C2} -> G e. Grp )"),
        ("a", "simpl2", "", f"|- ( {C2} -> A e. X )"),
        ("nz", "simpl3", "", f"|- ( {C2} -> N e. ZZ )"),
        ("en", "simpr", "", f"|- ( {C2} -> E e. NN )"),
        ("nm", "jca", "nz en", f"|- ( {C2} -> ( N e. ZZ /\\ E e. NN ) )"),
        ("id0", "gexid", "b e t z", "|- ( A e. X -> ( E .x. A ) = .0. )"),
        ("id", "syl", "a id0"),
        ("ai", "jca", "a id",
         f"|- ( {C2} -> ( A e. X /\\ ( E .x. A ) = .0. ) )"),
        ("m0", "mulgmodid", "b z t", "|- ( ( G e. Grp /\\ ( N e. ZZ /\\ "
         "E e. NN ) /\\ ( A e. X /\\ ( E .x. A ) = .0. ) ) -> "
         "( ( N mod E ) .x. A ) = ( N .x. A ) )"),
        ("qed", "syl3anc", "g nm ai m0"),
    ],
)

C3 = "( G e. V /\\ M e. NN /\\ M < E )"
ALLM = "A. x e. X ( M .x. x ) = .0."
gexmin = dict(
    label="gexmin", lean="Monoid.exponent__min", module=EXP,
    text="Any positive integer smaller than the exponent fails to "
    "annihilate some element.  Compare ~ gexlem2 .",
    hyps=[HB, HE, HT, HZ],
    concl=f"|- ( {C3} -> E. x e. X ( M .x. x ) =/= .0. )",
    dvlines=dvs(("x",), ("E", "G", "M", "V", "X", ".x.", ".0.")),
    steps=[
        ("l0", "gexlem2", "b e t z", f"|- ( ( G e. V /\\ M e. NN /\\ "
         f"{ALLM} ) -> E e. ( 1 ... M ) )"),
        ("l1", "3expia", "l0"),
        ("fz", "elfzle2", "", "|- ( E e. ( 1 ... M ) -> E <_ M )"),
        ("l2", "syl6", "l1 fz"),
        ("gm", "3simpa", "", f"|- ( {C3} -> ( G e. V /\\ M e. NN ) )"),
        ("l3", "syl", "gm l2"),
        ("g", "simp1", "", f"|- ( {C3} -> G e. V )"),
        ("ec0", "gexcl", "b e", "|- ( G e. V -> E e. NN0 )"),
        ("ec", "syl", "g ec0"),
        ("er", "nn0red", "ec"),
        ("m", "simp2", "", f"|- ( {C3} -> M e. NN )"),
        ("mr", "nnred", "m"),
        ("lt", "simp3", "", f"|- ( {C3} -> M < E )"),
        ("ln", "ltnled", "mr er", f"|- ( {C3} -> ( M < E <-> -. E <_ M ) )"),
        ("nl", "mpbid", "lt ln"),
        ("na", "mtod", "nl l3"),
        ("rn", "rexnal", "", "|- ( E. x e. X -. ( M .x. x ) = .0. <-> "
         f"-. {ALLM} )"),
        ("r1", "sylibr", "na rn"),
        ("ne", "df-ne", "",
         "|- ( ( M .x. x ) =/= .0. <-> -. ( M .x. x ) = .0. )"),
        ("rb", "rexbii", "ne", "|- ( E. x e. X ( M .x. x ) =/= .0. <-> "
         "E. x e. X -. ( M .x. x ) = .0. )"),
        ("qed", "sylibr", "r1 rb"),
    ],
)

C4 = "( G e. Grp /\\ E e. NN /\\ A e. X )"
gexodle = dict(
    label="gexodle", lean="Monoid.orderOf__le__exponent", module=EXP,
    text="If the exponent of a group is nonzero, it bounds the order of "
    "every element.  Compare ~ gexod .",
    hyps=[HB, HE, HO],
    concl=f"|- ( {C4} -> {OA} <_ E )",
    steps=[
        ("g", "simp1", "", f"|- ( {C4} -> G e. Grp )"),
        ("en", "simp2", "", f"|- ( {C4} -> E e. NN )"),
        ("a", "simp3", "", f"|- ( {C4} -> A e. X )"),
        ("d0", "gexod", "b e o",
         f"|- ( ( G e. Grp /\\ A e. X ) -> {OA} || E )"),
        ("d", "syl2anc", "g a d0"),
        ("c0", "odcl", "b o", f"|- ( A e. X -> {OA} e. NN0 )"),
        ("c", "syl", "a c0"),
        ("cz", "nn0zd", "c"),
        ("le0", "dvdsle", "", f"|- ( ( {OA} e. ZZ /\\ E e. NN ) -> "
         f"( {OA} || E -> {OA} <_ E ) )"),
        ("le", "syl2anc", "cz en le0"),
        ("qed", "mpd", "d le"),
    ],
)

SS = "S e. ( SubGrp ` G )"
BH = "( Base ` H )"
SX = f"( {SS} /\\ x e. {BH} )"
gexsubg = dict(
    label="gexsubg", lean="Monoid.exponent__submonoid__dvd", module=EXP,
    text="The exponent of a subgroup divides the exponent of the group.  "
    "Mathlib states this for submonoids.",
    hyps=[HE, ("h", "|- H = ( G |`s S )")],
    concl=f"|- ( {SS} -> {EH} || E )",
    dvlines=dvs(("x",), ("E", "G", "H", "S")),
    steps=[
        ("hg", "subggrp", "h", f"|- ( {SS} -> H e. Grp )"),
        eqid("eb", "( Base ` G )"),
        ("g", "subgrcl", "", f"|- ( {SS} -> G e. Grp )"),
        ("ec0", "gexcl", "eb e", "|- ( G e. Grp -> E e. NN0 )"),
        ("ec", "syl", "g ec0"),
        ("ez", "nn0zd", "ec"),
        eqid("hb", BH),
        eqid("he", EH),
        eqid("ho", OH),
        eqid("oe", OG),
        ("dv0", "gexdvds2", "hb he ho", f"|- ( ( H e. Grp /\\ E e. ZZ ) -> "
         f"( {EH} || E <-> A. x e. {BH} ( {OH} ` x ) || E ) )"),
        ("dv", "syl2anc", "hg ez dv0"),
        ("s1", "simpl", "", f"|- ( {SX} -> {SS} )"),
        ("xb", "simpr", "", f"|- ( {SX} -> x e. {BH} )"),
        ("bs0", "subgbas", "h", f"|- ( {SS} -> S = {BH} )"),
        ("bs", "syl", "s1 bs0"),
        ("xs", "eleqtrrd", "xb bs"),
        ("od0", "subgod", "h oe ho", f"|- ( ( {SS} /\\ x e. S ) -> "
         f"( {OG} ` x ) = ( {OH} ` x ) )"),
        ("od", "syl2anc", "s1 xs od0"),
        ("ss0", "subgss", "eb", f"|- ( {SS} -> S C_ ( Base ` G ) )"),
        ("ss", "syl", "s1 ss0"),
        ("xg", "sseldd", "ss xs"),
        ("gx", "syl", "s1 g"),
        ("gd0", "gexod", "eb e oe", "|- ( ( G e. Grp /\\ x e. ( Base ` G ) "
         f") -> ( {OG} ` x ) || E )"),
        ("gd", "syl2anc", "gx xg gd0"),
        ("r", "eqbrtrrd", "od gd"),
        ("ra", "ralrimiva", "r"),
        ("qed", "mpbird", "ra dv"),
    ],
)

C5 = f"( {FH} /\\ F : X -1-1-> Y )"
C5X = f"( {C5} /\\ x e. X )"
gexghmf1 = dict(
    label="gexghmf1", lean="Monoid.exponent__dvd__of__monoidHom",
    module=EXP,
    text="If there is an injective group homomorphism from ` G ` to ` H ` , "
    "the exponent of ` G ` divides the exponent of ` H ` .",
    hyps=[HB, HY, HE],
    concl=f"|- ( {C5} -> E || {EH} )",
    dvlines=dvs(("x",), ("E", "F", "G", "H", "X", "Y")),
    steps=[
        ("f", "simpl", "", f"|- ( {C5} -> {FH} )"),
        ("i", "simpr", "", f"|- ( {C5} -> F : X -1-1-> Y )"),
        ("g0", "ghmgrp1", "", f"|- ( {FH} -> G e. Grp )"),
        ("g", "syl", "f g0"),
        ("h0", "ghmgrp2", "", f"|- ( {FH} -> H e. Grp )"),
        ("hh", "syl", "f h0"),
        eqid("he", EH),
        ("hc0", "gexcl", "y he", f"|- ( H e. Grp -> {EH} e. NN0 )"),
        ("hc", "syl", "hh hc0"),
        ("hz", "nn0zd", "hc"),
        eqid("oe", OG),
        eqid("po", OH),
        ("dv0", "gexdvds2", "b e oe", f"|- ( ( G e. Grp /\\ {EH} e. ZZ ) -> "
         f"( E || {EH} <-> A. x e. X ( {OG} ` x ) || {EH} ) )"),
        ("dv", "syl2anc", "g hz dv0"),
        ("m0", "ghmmhm", "", f"|- ( {FH} -> F e. ( G MndHom H ) )"),
        ("fm", "syl", "f m0"),
        ("fmx", "adantr", "fm", f"|- ( {C5X} -> F e. ( G MndHom H ) )"),
        ("ix", "adantr", "i", f"|- ( {C5X} -> F : X -1-1-> Y )"),
        ("xx", "simpr", "", f"|- ( {C5X} -> x e. X )"),
        ("e0", "odmhmf1", "b oe po", "|- ( ( F e. ( G MndHom H ) /\\ "
         f"F : X -1-1-> Y /\\ x e. X ) -> ( {OH} ` ( F ` x ) ) = "
         f"( {OG} ` x ) )"),
        ("e1", "syl3anc", "fmx ix xx e0"),
        ("ff0", "f1f", "", "|- ( F : X -1-1-> Y -> F : X --> Y )"),
        ("ff", "syl", "ix ff0"),
        ("fx", "ffvelcdmd", "ff xx"),
        ("hx", "adantr", "hh", f"|- ( {C5X} -> H e. Grp )"),
        ("gd0", "gexod", "y he po", "|- ( ( H e. Grp /\\ ( F ` x ) e. Y ) "
         f"-> ( {OH} ` ( F ` x ) ) || {EH} )"),
        ("gd", "syl2anc", "hx fx gd0"),
        ("r", "eqbrtrrd", "e1 gd"),
        ("ra", "ralrimiva", "r"),
        ("qed", "mpbird", "ra dv"),
    ],
)

C6 = f"( {FH} /\\ F : X -onto-> Y )"
C6Y = f"( {C6} /\\ y e. Y )"
C6X = f"( {C6Y} /\\ x e. X )"
FX = "( F ` x )"
PFX = f"( {OH} ` {FX} )"
OX = f"( {OG} ` x )"
gexghmfo = dict(
    label="gexghmfo", lean="MonoidHom.exponent__dvd", module=EXP,
    text="If there is a surjective group homomorphism from ` G ` to ` H ` , "
    "the exponent of ` H ` divides the exponent of ` G ` .",
    hyps=[HB, HY, HE],
    concl=f"|- ( {C6} -> {EH} || E )",
    dvlines=dvs(("x", "y"), ("E", "F", "G", "H", "X", "Y")) + ["$d x y $."],
    steps=[
        ("f", "simpl", "", f"|- ( {C6} -> {FH} )"),
        ("o", "simpr", "", f"|- ( {C6} -> F : X -onto-> Y )"),
        ("g0", "ghmgrp1", "", f"|- ( {FH} -> G e. Grp )"),
        ("g", "syl", "f g0"),
        ("h0", "ghmgrp2", "", f"|- ( {FH} -> H e. Grp )"),
        ("hh", "syl", "f h0"),
        ("ec0", "gexcl", "b e", "|- ( G e. Grp -> E e. NN0 )"),
        ("ec", "syl", "g ec0"),
        ("ez", "nn0zd", "ec"),
        eqid("he", EH),
        eqid("oe", OG),
        eqid("po", OH),
        ("dv0", "gexdvds2", "y he po", f"|- ( ( H e. Grp /\\ E e. ZZ ) -> "
         f"( {EH} || E <-> A. y e. Y ( {OH} ` y ) || E ) )"),
        ("dv", "syl2anc", "hh ez dv0"),
        ("oy", "adantr", "o", f"|- ( {C6Y} -> F : X -onto-> Y )"),
        ("yy", "simpr", "", f"|- ( {C6Y} -> y e. Y )"),
        ("el0", "foelrn", "", "|- ( ( F : X -onto-> Y /\\ y e. Y ) -> "
         f"E. x e. X y = {FX} )"),
        ("el", "syl2anc", "oy yy el0"),
        ("fy", "adantr", "f", f"|- ( {C6Y} -> {FH} )"),
        ("f2", "adantr", "fy", f"|- ( {C6X} -> {FH} )"),
        ("o2", "adantr", "oy", f"|- ( {C6X} -> F : X -onto-> Y )"),
        ("xx", "simpr", "", f"|- ( {C6X} -> x e. X )"),
        ("m0", "ghmmhm", "", f"|- ( {FH} -> F e. ( G MndHom H ) )"),
        ("fm", "syl", "f2 m0"),
        ("d10", "odmhmdvds", "b oe po", "|- ( ( F e. ( G MndHom H ) /\\ "
         f"x e. X ) -> {PFX} || {OX} )"),
        ("d1", "syl2anc", "fm xx d10"),
        ("g2", "syl", "f2 g0"),
        ("d20", "gexod", "b e oe",
         f"|- ( ( G e. Grp /\\ x e. X ) -> {OX} || E )"),
        ("d2", "syl2anc", "g2 xx d20"),
        ("ff0", "fof", "", "|- ( F : X -onto-> Y -> F : X --> Y )"),
        ("ff", "syl", "o2 ff0"),
        ("fx", "ffvelcdmd", "ff xx"),
        ("p0", "odcl", "y po", f"|- ( {FX} e. Y -> {PFX} e. NN0 )"),
        ("p1", "syl", "fx p0"),
        ("pz", "nn0zd", "p1"),
        ("q0", "odcl", "b oe", f"|- ( x e. X -> {OX} e. NN0 )"),
        ("q1", "syl", "xx q0"),
        ("qz", "nn0zd", "q1"),
        ("ez2", "syl", "g2 ec0"),
        ("ez3", "nn0zd", "ez2"),
        ("t0", "dvdstr", "", f"|- ( ( {PFX} e. ZZ /\\ {OX} e. ZZ /\\ "
         f"E e. ZZ ) -> ( ( {PFX} || {OX} /\\ {OX} || E ) -> "
         f"{PFX} || E ) )"),
        ("t1", "syl3anc", "pz qz ez3 t0"),
        ("t", "mp2and", "d1 d2 t1"),
        ("fv", "fveq2", "", f"|- ( y = {FX} -> ( {OH} ` y ) = {PFX} )"),
        ("bq", "breq1d", "fv", f"|- ( y = {FX} -> ( ( {OH} ` y ) || E "
         f"<-> {PFX} || E ) )"),
        ("bq2", "biimprcd", "bq"),
        ("r", "syl", "t bq2"),
        ("rx", "rexlimdva", "r"),
        ("ry", "mpd", "el rx"),
        ("ra", "ralrimiva", "ry"),
        ("qed", "mpbird", "ra dv"),
    ],
)

FI = "F e. ( G GrpIso H )"
gexgim = dict(
    label="gexgim", lean="Monoid.exponent__eq__of__mulEquiv", module=EXP,
    text="Isomorphic groups have the same exponent.",
    hyps=[HB, HY, HE],
    concl=f"|- ( {FI} -> E = {EH} )",
    steps=[
        ("m", "gimghm", "", f"|- ( {FI} -> {FH} )"),
        ("o", "gimf1o", "b y", f"|- ( {FI} -> F : X -1-1-onto-> Y )"),
        ("i0", "f1of1", "", "|- ( F : X -1-1-onto-> Y -> F : X -1-1-> Y )"),
        ("i", "syl", "o i0"),
        ("s0", "f1ofo", "", "|- ( F : X -1-1-onto-> Y -> F : X -onto-> Y )"),
        ("s", "syl", "o s0"),
        ("d10", "gexghmf1", "b y e", f"|- ( ( {FH} /\\ F : X -1-1-> Y ) -> "
         f"E || {EH} )"),
        ("d1", "syl2anc", "m i d10"),
        ("d20", "gexghmfo", "b y e", f"|- ( ( {FH} /\\ F : X -onto-> Y ) -> "
         f"{EH} || E )"),
        ("d2", "syl2anc", "m s d20"),
        ("g0", "ghmgrp1", "", f"|- ( {FH} -> G e. Grp )"),
        ("g", "syl", "m g0"),
        ("h0", "ghmgrp2", "", f"|- ( {FH} -> H e. Grp )"),
        ("hh", "syl", "m h0"),
        ("ec0", "gexcl", "b e", "|- ( G e. Grp -> E e. NN0 )"),
        ("ec", "syl", "g ec0"),
        eqid("he", EH),
        ("hc0", "gexcl", "y he", f"|- ( H e. Grp -> {EH} e. NN0 )"),
        ("hc", "syl", "hh hc0"),
        ("q0", "dvdseq", "", f"|- ( ( ( E e. NN0 /\\ {EH} e. NN0 ) /\\ "
         f"( E || {EH} /\\ {EH} || E ) ) -> E = {EH} )"),
        ("qed", "syl22anc", "ec hc d1 d2 q0"),
    ],
)

C7 = "( G e. Grp /\\ M e. ZZ /\\ N e. ZZ )"
C7X = f"( {C7} /\\ x e. X )"
gexsubdvds = dict(
    label="gexsubdvds", lean="Group.exponent__dvd__sub__iff__zpow__eq__zpow",
    module=EXP,
    text="Two multiples agree on every element of a group iff the exponent "
    "divides the difference of the multipliers.  Compare ~ odcong .",
    hyps=[HB, HE, HT],
    concl=f"|- ( {C7} -> ( E || ( M - N ) <-> "
    "A. x e. X ( M .x. x ) = ( N .x. x ) ) )",
    dvlines=dvs(("x",), ("E", "G", "M", "N", "X", ".x.")),
    steps=[
        ("g", "simp1", "", f"|- ( {C7} -> G e. Grp )"),
        ("m", "simp2", "", f"|- ( {C7} -> M e. ZZ )"),
        ("n", "simp3", "", f"|- ( {C7} -> N e. ZZ )"),
        ("mn", "zsubcld", "m n"),
        eqid("oe", OG),
        eqid("zz", ZG),
        ("dv0", "gexdvds2", "b e oe", "|- ( ( G e. Grp /\\ ( M - N ) e. ZZ "
         f") -> ( E || ( M - N ) <-> A. x e. X ( {OG} ` x ) || "
         "( M - N ) ) )"),
        ("dv", "syl2anc", "g mn dv0"),
        ("gx", "adantr", "g", f"|- ( {C7X} -> G e. Grp )"),
        ("xx", "simpr", "", f"|- ( {C7X} -> x e. X )"),
        ("mx", "adantr", "m", f"|- ( {C7X} -> M e. ZZ )"),
        ("nx", "adantr", "n", f"|- ( {C7X} -> N e. ZZ )"),
        ("mnx", "jca", "mx nx",
         f"|- ( {C7X} -> ( M e. ZZ /\\ N e. ZZ ) )"),
        ("c0", "odcong", "b oe t zz", "|- ( ( G e. Grp /\\ x e. X /\\ "
         f"( M e. ZZ /\\ N e. ZZ ) ) -> ( ( {OG} ` x ) || ( M - N ) <-> "
         "( M .x. x ) = ( N .x. x ) ) )"),
        ("c", "syl3anc", "gx xx mnx c0"),
        ("rb", "ralbidva", "c"),
        ("qed", "bitrd", "dv rb"),
    ],
)

RN = "E. x e. X ( n .x. x ) =/= .0."
AN = "A. x e. X ( n .x. x ) = .0."
RE = "E. x e. X ( E .x. x ) =/= .0."
AE = "A. x e. X ( E .x. x ) = .0."
Q = f"( G e. V /\\ A. n e. NN {RN} )"
gexeq0 = dict(
    label="gexeq0", lean="Monoid.exponent__eq__zero__iff__forall",
    module=EXP,
    text="The exponent of a group is zero iff every positive integer fails "
    "to annihilate some element.",
    hyps=[HB, HE, HT, HZ],
    concl=f"|- ( G e. V -> ( E = 0 <-> A. n e. NN {RN} ) )",
    dvlines=dvs(("n", "x"), ("E", "G", "V", "X", ".x.", ".0."))
    + ["$d n x $."],
    steps=[
        ("l0", "gexlem2", "b e t z", f"|- ( ( G e. V /\\ n e. NN /\\ "
         f"{AN} ) -> E e. ( 1 ... n ) )"),
        ("l1", "3expia", "l0"),
        ("fn", "elfznn", "", "|- ( E e. ( 1 ... n ) -> E e. NN )"),
        ("nn0", "nnne0", "", "|- ( E e. NN -> E =/= 0 )"),
        ("f2", "syl", "fn nn0"),
        ("l2", "syl6", "l1 f2"),
        ("l3", "necon2bd", "l2",
         f"|- ( ( G e. V /\\ n e. NN ) -> ( E = 0 -> -. {AN} ) )"),
        ("rn", "rexnal", "",
         f"|- ( E. x e. X -. ( n .x. x ) = .0. <-> -. {AN} )"),
        ("ne", "df-ne", "",
         "|- ( ( n .x. x ) =/= .0. <-> -. ( n .x. x ) = .0. )"),
        ("rb", "rexbii", "ne",
         f"|- ( {RN} <-> E. x e. X -. ( n .x. x ) = .0. )"),
        ("bi", "bitri", "rb rn"),
        ("l5", "imbitrrdi", "l3 bi"),
        ("fw", "ralrimdva", "l5"),
        ("gv", "simpl", "", f"|- ( {Q} -> G e. V )"),
        ("ec0", "gexcl", "b e", "|- ( G e. V -> E e. NN0 )"),
        ("ec", "syl", "gv ec0"),
        ("h", "simpr", "", f"|- ( {Q} -> A. n e. NN {RN} )"),
        ("s1", "oveq1", "", "|- ( n = E -> ( n .x. x ) = ( E .x. x ) )"),
        ("s2", "neeq1d", "s1", "|- ( n = E -> ( ( n .x. x ) =/= .0. <-> "
         "( E .x. x ) =/= .0. ) )"),
        ("s3", "rexbidv", "s2", f"|- ( n = E -> ( {RN} <-> {RE} ) )"),
        ("sp", "rspcv", "s3",
         f"|- ( E e. NN -> ( A. n e. NN {RN} -> {RE} ) )"),
        ("sp2", "com12", "sp"),
        ("sp3", "syl", "h sp2"),
        ("rn2", "rexnal", "",
         f"|- ( E. x e. X -. ( E .x. x ) = .0. <-> -. {AE} )"),
        ("ne2", "df-ne", "",
         "|- ( ( E .x. x ) =/= .0. <-> -. ( E .x. x ) = .0. )"),
        ("rb2", "rexbii", "ne2",
         f"|- ( {RE} <-> E. x e. X -. ( E .x. x ) = .0. )"),
        ("bi2", "bitri", "rb2 rn2"),
        ("sp4", "imbitrdi", "sp3 bi2"),
        ("gi0", "gexid", "b e t z", "|- ( x e. X -> ( E .x. x ) = .0. )"),
        ("gi", "rgen", "gi0"),
        ("gq", "a1i", "gi", f"|- ( {Q} -> {AE} )"),
        ("nn", "mt2d", "gq sp4"),
        ("el", "elnn0", "", "|- ( E e. NN0 <-> ( E e. NN \\/ E = 0 ) )"),
        ("or", "sylib", "ec el"),
        ("or2", "ord", "or"),
        ("e0", "mpd", "nn or2"),
        ("bk", "ex", "e0"),
        ("qed", "impbid", "fw bk"),
    ],
)

C8 = "( G e. Grp /\\ A e. X /\\ E || 2 )"
NA = "( N ` A )"
gex2inv = dict(
    label="gex2inv", lean="inv__eq__self__of__exponent__two", module=EXP,
    text="In a group of exponent dividing ` 2 ` , every element is its own "
    "inverse.  Mathlib states this for exponent ` 2 ` .  Compare ~ gexdvdsi .",
    hyps=[HB, HE, HN],
    concl=f"|- ( {C8} -> {NA} = A )",
    steps=[
        eqid("t", TG),
        eqid("zz", ZG),
        eqid("p", PG),
        ("d", "gexdvdsi", "b e t zz",
         f"|- ( {C8} -> ( 2 {TG} A ) = {ZG} )"),
        ("g", "simp1", "", f"|- ( {C8} -> G e. Grp )"),
        ("a", "simp2", "", f"|- ( {C8} -> A e. X )"),
        ("m0", "mulg2", "b t p",
         f"|- ( A e. X -> ( 2 {TG} A ) = ( A {PG} A ) )"),
        ("m", "syl", "a m0"),
        ("s", "eqtr3d", "m d"),
        ("i0", "grpinvid1", "b p zz n", "|- ( ( G e. Grp /\\ A e. X /\\ "
         f"A e. X ) -> ( {NA} = A <-> ( A {PG} A ) = {ZG} ) )"),
        ("i", "syl3anc", "g a a i0"),
        ("qed", "mpbird", "s i"),
    ],
)

C9 = f"( G e. Grp /\\ A e. X /\\ {OA} = 2 )"
odeq2inv = dict(
    label="odeq2inv", lean="inv__eq__self__of__orderOf__eq__two",
    module=EXP,
    text="An element of order ` 2 ` is its own inverse.",
    hyps=[HB, HO, HN],
    concl=f"|- ( {C9} -> {NA} = A )",
    steps=[
        eqid("t", TG),
        eqid("zz", ZG),
        eqid("p", PG),
        ("g", "simp1", "", f"|- ( {C9} -> G e. Grp )"),
        ("a", "simp2", "", f"|- ( {C9} -> A e. X )"),
        ("d0", "odid", "b o t zz",
         f"|- ( A e. X -> ( {OA} {TG} A ) = {ZG} )"),
        ("d", "syl", "a d0"),
        ("o2", "simp3", "", f"|- ( {C9} -> {OA} = 2 )"),
        ("od", "oveq1d", "o2",
         f"|- ( {C9} -> ( {OA} {TG} A ) = ( 2 {TG} A ) )"),
        ("d2", "eqtr3d", "od d"),
        ("m0", "mulg2", "b t p",
         f"|- ( A e. X -> ( 2 {TG} A ) = ( A {PG} A ) )"),
        ("m", "syl", "a m0"),
        ("s", "eqtr3d", "m d2"),
        ("i0", "grpinvid1", "b p zz n", "|- ( ( G e. Grp /\\ A e. X /\\ "
         f"A e. X ) -> ( {NA} = A <-> ( A {PG} A ) = {ZG} ) )"),
        ("i", "syl3anc", "g a a i0"),
        ("qed", "mpbird", "s i"),
    ],
)

HX = "( # ` X )"
C10 = f"( G e. Grp /\\ X e. Fin /\\ 1 < {HX} )"
gexgt1 = dict(
    label="gexgt1", lean="Monoid.one__lt__exponent", module=EXP,
    text="A finite group with more than one element has an exponent "
    "greater than ` 1 ` .  Compare ~ gex1 .",
    hyps=[HB, HE],
    concl=f"|- ( {C10} -> 1 < E )",
    steps=[
        ("g", "simp1", "", f"|- ( {C10} -> G e. Grp )"),
        ("f", "simp2", "", f"|- ( {C10} -> X e. Fin )"),
        ("lt", "simp3", "", f"|- ( {C10} -> 1 < {HX} )"),
        ("en0", "gexcl2", "b e",
         "|- ( ( G e. Grp /\\ X e. Fin ) -> E e. NN )"),
        ("en", "syl2anc", "g f en0"),
        ("gm", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
        ("g1", "syl", "g gm"),
        ("e10", "gex1", "b e", "|- ( G e. Mnd -> ( E = 1 <-> X ~~ 1o ) )"),
        ("e1", "syl", "g1 e10"),
        ("xv", "fvexi", "b", "|- X e. _V"),
        ("h10", "hashen1", "",
         f"|- ( X e. _V -> ( {HX} = 1 <-> X ~~ 1o ) )"),
        ("h1", "ax-mp", "xv h10"),
        ("b1", "bitr4di", "e1 h1"),
        ("one", "1re", "", "|- 1 e. RR"),
        ("ne0", "ltne", "", f"|- ( ( 1 e. RR /\\ 1 < {HX} ) -> {HX} =/= 1 )"),
        ("ne", "sylancr", "one lt ne0"),
        ("nn", "neneqd", "ne"),
        ("n1", "mtbird", "nn b1"),
        ("n2", "neqned", "n1"),
        ("g10", "nngt1ne1", "", "|- ( E e. NN -> ( 1 < E <-> E =/= 1 ) )"),
        ("g1b", "syl", "en g10"),
        ("qed", "mpbird", "n2 g1b"),
    ],
)

NS = "Y e. ( NrmSGrp ` G )"
QR = "( G ~QG Y )"
QF = f"( x e. X |-> [ x ] {QR} )"
gexqus = dict(
    label="gexqus", lean="Group.exponent__quotient__dvd", module=EXP,
    text="The exponent of a quotient group divides the exponent of the "
    "group.",
    hyps=[HB, HE, ("h", f"|- H = ( G /s {QR} )")],
    concl=f"|- ( {NS} -> {EH} || E )",
    dvlines=dvs(("x",), ("G", "H", "X", "Y")),
    steps=[
        eqid("fe", QF),
        ("gh", "qusghm", "b h fe", f"|- ( {NS} -> {QF} e. ( G GrpHom H ) )"),
        ("hq", "a1i", "h", f"|- ( {NS} -> H = ( G /s {QR} ) )"),
        ("xb", "a1i", "b", f"|- ( {NS} -> X = ( Base ` G ) )"),
        ("rv", "ovexd", "", f"|- ( {NS} -> {QR} e. _V )"),
        ("s0", "nsgsubg", "", f"|- ( {NS} -> Y e. ( SubGrp ` G ) )"),
        ("g0", "subgrcl", "", "|- ( Y e. ( SubGrp ` G ) -> G e. Grp )"),
        ("g", "syl", "s0 g0"),
        ("fo", "quslem", "hq xb fe rv g",
         f"|- ( {NS} -> {QF} : X -onto-> ( X /. {QR} ) )"),
        ("qb", "qusbas", "hq xb rv g",
         f"|- ( {NS} -> ( X /. {QR} ) = ( Base ` H ) )"),
        ("fe2", "foeq3", "", f"|- ( ( X /. {QR} ) = ( Base ` H ) -> "
         f"( {QF} : X -onto-> ( X /. {QR} ) <-> "
         f"{QF} : X -onto-> ( Base ` H ) ) )"),
        ("fe3", "syl", "qb fe2"),
        ("fo2", "mpbid", "fo fe3"),
        eqid("hb", "( Base ` H )"),
        ("d0", "gexghmfo", "b hb e", f"|- ( ( {QF} e. ( G GrpHom H ) /\\ "
         f"{QF} : X -onto-> ( Base ` H ) ) -> {EH} || E )"),
        ("qed", "syl2anc", "gh fo2 d0"),
    ],
)

ALL = [
    gexeq0od, gexmod, gexmin, gexodle, gexsubg, gexghmf1, gexghmfo, gexgim,
    gexsubdvds, gexeq0, gex2inv, odeq2inv, gexgt1, gexqus,
]
