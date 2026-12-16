"""Sizes of subgroups of finite groups and the index, from Mathlib."""
AUTHOR = "opus"
FIN = "Mathlib.Algebra.Group.Subgroup.Finite"
CARD = "Mathlib.GroupTheory.Coset.Card"
IDX = "Mathlib.GroupTheory.Index"
CYS = "Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup"
HB = ("b", "|- X = ( Base ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
HR = ("r", "|- .~ = ( G ~QG Y )")
SY = "Y e. ( SubGrp ` G )"
SS = "S e. ( SubGrp ` G )"
P = f"( {SY} /\\ X e. Fin )"
HY, HX = "( # ` Y )", "( # ` X )"
HS = "( # ` S )"
QS = "( X /. .~ )"
HQ = f"( # ` {QS} )"
Z1 = "{ .0. }"


def subfin(ctx, sy, fx):
    """Returns steps giving that the subgroup is a finite subset of X."""
    return [
        ("ssi", "subgss", "b", f"|- ( {SY} -> Y C_ X )"),
        ("ss", "syl", f"{sy} ssi", f"|- ( {ctx} -> Y C_ X )"),
        ("yfi", "ssfi", "", "|- ( ( X e. Fin /\\ Y C_ X ) -> Y e. Fin )"),
        ("yf", "syl2anc", f"{fx} ss yfi", f"|- ( {ctx} -> Y e. Fin )"),
    ]


lagsubgle = dict(
    label="lagsubgle", lean="Subgroup.card__le__card__group", module=FIN,
    text="A subgroup of a finite group has at most as many elements as the "
    "group.  Compare ~ lagsubg .",
    hyps=[HB],
    concl=f"|- ( {P} -> {HY} <_ {HX} )",
    steps=[
        ("s", "simpl", "", f"|- ( {P} -> {SY} )"),
        ("f", "simpr", "", f"|- ( {P} -> X e. Fin )"),
        ("ssi", "subgss", "b", f"|- ( {SY} -> Y C_ X )"),
        ("ss", "syl", "s ssi"),
        ("hi", "hashss", "",
         f"|- ( ( X e. Fin /\\ Y C_ X ) -> {HY} <_ {HX} )"),
        ("qed", "syl2anc", "f ss hi"),
    ],
)

lagsubgeq = dict(
    label="lagsubgeq", lean="Subgroup.card__eq__iff__eq__top", module=FIN,
    text="A subgroup of a finite group has as many elements as the group "
    "iff it is the whole group.",
    hyps=[HB],
    concl=f"|- ( {P} -> ( {HY} = {HX} <-> Y = X ) )",
    steps=[
        ("s", "simpl", "", f"|- ( {P} -> {SY} )"),
        ("f", "simpr", "", f"|- ( {P} -> X e. Fin )"),
        *subfin(P, "s", "f"),
        ("hei", "hashen", "",
         f"|- ( ( Y e. Fin /\\ X e. Fin ) -> ( {HY} = {HX} <-> Y ~~ X ) )"),
        ("he", "syl2anc", "yf f hei"),
        ("fe0", "fisseneq", "",
         "|- ( ( X e. Fin /\\ Y C_ X /\\ Y ~~ X ) -> Y = X )"),
        ("fe1", "3expia", "fe0"),
        ("fe", "syl2anc", "f ss fe1", f"|- ( {P} -> ( Y ~~ X -> Y = X ) )"),
        ("to", "sylbid", "he fe"),
        ("bk0", "fveq2", "", f"|- ( Y = X -> {HY} = {HX} )"),
        ("bk", "a1i", "bk0", f"|- ( {P} -> ( Y = X -> {HY} = {HX} ) )"),
        ("qed", "impbid", "to bk"),
    ],
)

P3 = f"( {SY} /\\ X e. Fin /\\ {HX} <_ {HY} )"
lagsubgeq2 = dict(
    label="lagsubgeq2", lean="Subgroup.eq__top__of__le__card", module=FIN,
    text="A subgroup of a finite group with at least as many elements as "
    "the group is the whole group.",
    hyps=[HB],
    concl=f"|- ( {P3} -> Y = X )",
    steps=[
        ("s", "simp1", "", f"|- ( {P3} -> {SY} )"),
        ("f", "simp2", "", f"|- ( {P3} -> X e. Fin )"),
        ("le", "simp3", "", f"|- ( {P3} -> {HX} <_ {HY} )"),
        ("p", "jca", "s f", f"|- ( {P3} -> {P} )"),
        ("ge0", "lagsubgle", "b", f"|- ( {P} -> {HY} <_ {HX} )"),
        ("ge", "syl", "p ge0"),
        ("yx0", "hashxrcl", "", f"|- ( {SY} -> {HY} e. RR* )"),
        ("yx", "syl", "s yx0"),
        ("xf0", "hashxrcl", "", f"|- ( X e. Fin -> {HX} e. RR* )"),
        ("xx", "syl", "f xf0"),
        ("tri", "xrletri3", "", f"|- ( ( {HY} e. RR* /\\ {HX} e. RR* ) -> "
         f"( {HY} = {HX} <-> ( {HY} <_ {HX} /\\ {HX} <_ {HY} ) ) )"),
        ("tr", "syl2anc", "yx xx tri"),
        ("eq", "mpbir2and", "ge le tr"),
        ("bi0", "lagsubgeq", "b", f"|- ( {P} -> ( {HY} = {HX} <-> Y = X ) )"),
        ("bi", "syl", "p bi0"),
        ("qed", "mpbid", "eq bi"),
    ],
)

C1 = f"( {SS} /\\ {HS} = 1 )"
subghash1 = dict(
    label="subghash1", lean="Subgroup.card__eq__one", module=IDX,
    text="A subgroup has exactly one element iff it is the trivial "
    "subgroup.  Mathlib also has this as Subgroup.eq__bot__iff__card.",
    hyps=[HZ],
    concl=f"|- ( {SS} -> ( {HS} = 1 <-> S = {Z1} ) )",
    steps=[
        ("h", "simpr", "", f"|- ( {C1} -> {HS} = 1 )"),
        ("s", "simpl", "", f"|- ( {C1} -> {SS} )"),
        ("zi", "subg0cl", "z", f"|- ( {SS} -> .0. e. S )"),
        ("zs", "syl", "s zi"),
        ("e", "hash1elsn", "h zs s", f"|- ( {C1} -> S = {Z1} )"),
        ("to", "ex", "e"),
        ("zv", "fvexi", "z", "|- .0. e. _V"),
        ("h1i", "hashsng", "", f"|- ( .0. e. _V -> ( # ` {Z1} ) = 1 )"),
        ("h1", "ax-mp", "zv h1i"),
        ("f", "fveq2", "", f"|- ( S = {Z1} -> {HS} = ( # ` {Z1} ) )"),
        ("bk0", "eqtrdi", "f h1"),
        ("bk", "a1i", "bk0", f"|- ( {SS} -> ( S = {Z1} -> {HS} = 1 ) )"),
        ("qed", "impbid", "to bk"),
    ],
)

subghashle1 = dict(
    label="subghashle1", lean="Subgroup.card__le__one__iff__eq__bot",
    module=FIN,
    text="A subgroup has at most one element iff it is the trivial "
    "subgroup.  Unlike Mathlib, this does not need the subgroup to be "
    "finite.",
    hyps=[HZ],
    concl=f"|- ( {SS} -> ( {HS} <_ 1 <-> S = {Z1} ) )",
    steps=[
        ("zi", "subg0cl", "z", f"|- ( {SS} -> .0. e. S )"),
        ("n0", "ne0i", "", "|- ( .0. e. S -> S =/= (/) )"),
        ("n", "syl", "zi n0"),
        ("id", "id", "", f"|- ( {SS} -> {SS} )"),
        ("g1i", "hashge1", "",
         f"|- ( ( {SS} /\\ S =/= (/) ) -> 1 <_ {HS} )"),
        ("g1", "syl2anc", "id n g1i"),
        ("sx", "hashxrcl", "", f"|- ( {SS} -> {HS} e. RR* )"),
        ("ox", "1xr", "", "|- 1 e. RR*"),
        ("tri", "xrletri3", "", f"|- ( ( {HS} e. RR* /\\ 1 e. RR* ) -> "
         f"( {HS} = 1 <-> ( {HS} <_ 1 /\\ 1 <_ {HS} ) ) )"),
        ("tr", "sylancl", "sx ox tri"),
        ("ba", "biantrud", "g1",
         f"|- ( {SS} -> ( {HS} <_ 1 <-> ( {HS} <_ 1 /\\ 1 <_ {HS} ) ) )"),
        ("b1", "bitr4d", "ba tr"),
        ("b2", "subghash1", "z", f"|- ( {SS} -> ( {HS} = 1 <-> S = {Z1} ) )"),
        ("qed", "bitrd", "b1 b2"),
    ],
)

subghashgt1 = dict(
    label="subghashgt1", lean="Subgroup.one__lt__card__iff__ne__bot",
    module=FIN,
    text="A subgroup has more than one element iff it is not the trivial "
    "subgroup.",
    hyps=[HZ],
    concl=f"|- ( {SS} -> ( 1 < {HS} <-> S =/= {Z1} ) )",
    steps=[
        ("sx", "hashxrcl", "", f"|- ( {SS} -> {HS} e. RR* )"),
        ("ox", "1xr", "", "|- 1 e. RR*"),
        ("lt0", "xrltnle", "", f"|- ( ( 1 e. RR* /\\ {HS} e. RR* ) -> "
         f"( 1 < {HS} <-> -. {HS} <_ 1 ) )"),
        ("lt", "sylancr", "ox sx lt0"),
        ("b0", "subghashle1", "z",
         f"|- ( {SS} -> ( {HS} <_ 1 <-> S = {Z1} ) )"),
        ("b", "notbid", "b0"),
        ("b2", "bitrd", "lt b"),
        ("ne", "df-ne", "", f"|- ( S =/= {Z1} <-> -. S = {Z1} )"),
        ("qed", "bitr4di", "b2 ne"),
    ],
)

SZ = "Z e. ( SubGrp ` G )"
RZ = "( G |`s Z )"
BZ = f"( Base ` {RZ} )"
C2 = f"( ( {SY} /\\ {SZ} ) /\\ ( Y C_ Z /\\ Z e. Fin ) )"
lagsubgss = dict(
    label="lagsubgss", lean="Subgroup.card__dvd__of__le", module=CARD,
    text="Lagrange's theorem for nested subgroups: the size of a subgroup "
    "divides the size of a finite subgroup containing it.  Compare "
    "~ lagsubg .",
    hyps=[],
    concl=f"|- ( {C2} -> {HY} || ( # ` Z ) )",
    steps=[
        ("y", "simpll", "", f"|- ( {C2} -> {SY} )"),
        ("z", "simplr", "", f"|- ( {C2} -> {SZ} )"),
        ("ss", "simprl", "", f"|- ( {C2} -> Y C_ Z )"),
        ("f", "simprr", "", f"|- ( {C2} -> Z e. Fin )"),
        ("e1", "eqid", "", f"|- {RZ} = {RZ}"),
        ("sb0", "subsubg", "e1", f"|- ( {SZ} -> ( Y e. ( SubGrp ` {RZ} ) "
         f"<-> ( {SY} /\\ Y C_ Z ) ) )"),
        ("sb", "syl", "z sb0"),
        ("yz", "jca", "y ss", f"|- ( {C2} -> ( {SY} /\\ Y C_ Z ) )"),
        ("ys", "mpbird", "yz sb"),
        ("bz0", "subgbas", "e1", f"|- ( {SZ} -> Z = {BZ} )"),
        ("bz", "syl", "z bz0"),
        ("bf", "eqeltrrd", "bz f"),
        ("e2", "eqid", "", f"|- {BZ} = {BZ}"),
        ("l0", "lagsubg", "e2", f"|- ( ( Y e. ( SubGrp ` {RZ} ) /\\ "
         f"{BZ} e. Fin ) -> {HY} || ( # ` {BZ} ) )"),
        ("l", "syl2anc", "ys bf l0"),
        ("h", "fveq2d", "bz", f"|- ( {C2} -> ( # ` Z ) = ( # ` {BZ} ) )"),
        ("qed", "breqtrrd", "l h"),
    ],
)


def qsfin(ctx, sy, fx):
    """Returns steps giving that the set of cosets is finite."""
    return [
        ("eri", "eqger", "b r", f"|- ( {SY} -> .~ Er X )"),
        ("er", "syl", f"{sy} eri", f"|- ( {ctx} -> .~ Er X )"),
        ("qp", "qsss", "er", f"|- ( {ctx} -> {QS} C_ ~P X )"),
        ("pw0", "pwfi", "", "|- ( X e. Fin <-> ~P X e. Fin )"),
        ("pw", "sylib", f"{fx} pw0", f"|- ( {ctx} -> ~P X e. Fin )"),
        ("qfi", "ssfi", "",
         f"|- ( ( ~P X e. Fin /\\ {QS} C_ ~P X ) -> {QS} e. Fin )"),
        ("qf", "syl2anc", "pw qp qfi", f"|- ( {ctx} -> {QS} e. Fin )"),
    ]


lagidxdvds = dict(
    label="lagidxdvds", lean="Subgroup.index__dvd__card", module=IDX,
    text="The index of a subgroup of a finite group, that is the number of "
    "its left cosets, divides the order of the group.  Compare ~ lagsubg .",
    hyps=[HB, HR],
    concl=f"|- ( {P} -> {HQ} || {HX} )",
    steps=[
        ("s", "simpl", "", f"|- ( {P} -> {SY} )"),
        ("f", "simpr", "", f"|- ( {P} -> X e. Fin )"),
        *subfin(P, "s", "f"),
        *qsfin(P, "s", "f"),
        ("qn", "hashcl", "", f"|- ( {QS} e. Fin -> {HQ} e. NN0 )"),
        ("q0", "syl", "qf qn"),
        ("qz", "nn0zd", "q0"),
        ("yn", "hashcl", "", f"|- ( Y e. Fin -> {HY} e. NN0 )"),
        ("y0", "syl", "yf yn"),
        ("yz", "nn0zd", "y0"),
        ("dv0", "dvdsmul1", "", f"|- ( ( {HQ} e. ZZ /\\ {HY} e. ZZ ) -> "
         f"{HQ} || ( {HQ} x. {HY} ) )"),
        ("dv", "syl2anc", "qz yz dv0"),
        ("lg", "lagsubg2", "b r s f",
         f"|- ( {P} -> {HX} = ( {HQ} x. {HY} ) )"),
        ("qed", "breqtrrd", "dv lg"),
    ],
)

QX = "( X /. ( G ~QG X ) )"
lagidxid = dict(
    label="lagidxid", lean="Subgroup.index__top", module=IDX,
    text="The whole group has index ` 1 ` in itself: it has exactly one "
    "left coset.",
    hyps=[HB],
    concl=f"|- ( G e. Grp -> ( # ` {QX} ) = 1 )",
    steps=[
        ("si", "subgid", "b", "|- ( G e. Grp -> X e. ( SubGrp ` G ) )"),
        ("e", "eqid", "", "|- ( G ~QG X ) = ( G ~QG X )"),
        ("xp0", "eqgxpb", "b e", "|- ( X e. ( SubGrp ` G ) -> "
         "( ( G ~QG X ) = ( X X. X ) <-> X = X ) )"),
        ("xp1", "syl", "si xp0"),
        ("xx", "eqidd", "", "|- ( G e. Grp -> X = X )"),
        ("xp", "mpbird", "xx xp1"),
        ("q1", "qseq2d", "xp",
         f"|- ( G e. Grp -> {QX} = ( X /. ( X X. X ) ) )"),
        ("n0", "grpbn0", "b", "|- ( G e. Grp -> X =/= (/) )"),
        ("q2i", "qsxpid", "", "|- ( X =/= (/) -> ( X /. ( X X. X ) ) = "
         "{ X } )"),
        ("q2", "syl", "n0 q2i"),
        ("q", "eqtrd", "q1 q2"),
        ("h", "fveq2d", "q", f"|- ( G e. Grp -> ( # ` {QX} ) = "
         "( # ` { X } ) )"),
        ("xv", "fvexi", "b", "|- X e. _V"),
        ("h1i", "hashsng", "", "|- ( X e. _V -> ( # ` { X } ) = 1 )"),
        ("h1", "ax-mp", "xv h1i"),
        ("qed", "eqtrdi", "h h1"),
    ],
)

Q0 = f"( X /. ( G ~QG {Z1} ) )"
HQ0 = f"( # ` {Q0} )"
P0 = "( G e. Grp /\\ X e. Fin )"
lagidx0 = dict(
    label="lagidx0", lean="Subgroup.index__bot", module=IDX,
    text="The index of the trivial subgroup of a finite group is the order "
    "of the group.  Mathlib does not need the group to be finite.",
    hyps=[HB, HZ],
    concl=f"|- ( {P0} -> {HQ0} = {HX} )",
    steps=[
        ("g", "simpl", "", f"|- ( {P0} -> G e. Grp )"),
        ("f", "simpr", "", f"|- ( {P0} -> X e. Fin )"),
        ("s0", "0subg", "z", f"|- ( G e. Grp -> {Z1} e. ( SubGrp ` G ) )"),
        ("s", "syl", "g s0"),
        ("e", "eqid", "", f"|- ( G ~QG {Z1} ) = ( G ~QG {Z1} )"),
        ("lg", "lagsubg2", "b e s f",
         f"|- ( {P0} -> {HX} = ( {HQ0} x. ( # ` {Z1} ) ) )"),
        ("zv", "fvexi", "z", "|- .0. e. _V"),
        ("h1i", "hashsng", "", f"|- ( .0. e. _V -> ( # ` {Z1} ) = 1 )"),
        ("h1", "ax-mp", "zv h1i"),
        ("m", "oveq2i", "h1", f"|- ( {HQ0} x. ( # ` {Z1} ) ) = "
         f"( {HQ0} x. 1 )"),
        ("lg2", "eqtrdi", "lg m"),
        ("eri", "eqger", "b e", f"|- ( {Z1} e. ( SubGrp ` G ) -> "
         f"( G ~QG {Z1} ) Er X )"),
        ("er", "syl", "s eri"),
        ("qp", "qsss", "er", f"|- ( {P0} -> {Q0} C_ ~P X )"),
        ("pw0", "pwfi", "", "|- ( X e. Fin <-> ~P X e. Fin )"),
        ("pw", "sylib", "f pw0"),
        ("qfi", "ssfi", "",
         f"|- ( ( ~P X e. Fin /\\ {Q0} C_ ~P X ) -> {Q0} e. Fin )"),
        ("qf", "syl2anc", "pw qp qfi"),
        ("qn", "hashcl", "", f"|- ( {Q0} e. Fin -> {HQ0} e. NN0 )"),
        ("q0", "syl", "qf qn"),
        ("qc", "nn0cnd", "q0"),
        ("r", "mulridd", "qc", f"|- ( {P0} -> ( {HQ0} x. 1 ) = {HQ0} )"),
        ("t", "eqtrd", "lg2 r"),
        ("qed", "eqcomd", "t"),
    ],
)

C3 = f"( {SY} /\\ {HQ} = 1 )"
C4 = f"( {C3} /\\ x e. X )"
lagidxeq1 = dict(
    label="lagidxeq1", lean="Subgroup.index__eq__one", module=IDX,
    text="A subgroup has index ` 1 ` , that is exactly one left coset, iff "
    "it is the whole group.",
    hyps=[HB, HR],
    concl=f"|- ( {SY} -> ( {HQ} = 1 <-> Y = X ) )",
    dvlines=["$d x G $.", "$d x X $.", "$d x Y $.", "$d x .~ $."],
    steps=[
        ("e0", "ovexi", "r", "|- .~ e. _V"),
        ("s", "simpl", "", f"|- ( {C3} -> {SY} )"),
        ("h", "simpr", "", f"|- ( {C3} -> {HQ} = 1 )"),
        ("g0", "subgrcl", "", f"|- ( {SY} -> G e. Grp )"),
        ("g", "syl", "s g0"),
        ("z0", "eqid", "", "|- ( 0g ` G ) = ( 0g ` G )"),
        ("zx0", "grpidcl", "b z0", "|- ( G e. Grp -> ( 0g ` G ) e. X )"),
        ("zx", "syl", "g zx0"),
        ("zq0", "ecelqsi", "e0",
         f"|- ( ( 0g ` G ) e. X -> [ ( 0g ` G ) ] .~ e. {QS} )"),
        ("zq", "syl", "zx zq0"),
        ("xv", "fvexi", "b", "|- X e. _V"),
        ("qv", "qsexg", "", f"|- ( X e. _V -> {QS} e. _V )"),
        ("qvv", "ax-mp", "xv qv"),
        ("qvd", "a1i", "qvv", f"|- ( {C3} -> {QS} e. _V )"),
        ("sn", "hash1elsn", "h zq qvd",
         f"|- ( {C3} -> {QS} = {{ [ ( 0g ` G ) ] .~ }} )"),
        ("xq0", "ecelqsi", "e0", f"|- ( x e. X -> [ x ] .~ e. {QS} )"),
        ("xq1", "adantl", "xq0", f"|- ( {C4} -> [ x ] .~ e. {QS} )"),
        ("sn1", "adantr", "sn",
         f"|- ( {C4} -> {QS} = {{ [ ( 0g ` G ) ] .~ }} )"),
        ("xq", "eleqtrd", "xq1 sn1"),
        ("xe", "elsnd", "xq",
         f"|- ( {C4} -> [ x ] .~ = [ ( 0g ` G ) ] .~ )"),
        ("ide0", "eqgid", "b r z0",
         f"|- ( {SY} -> [ ( 0g ` G ) ] .~ = Y )"),
        ("ide", "syl", "s ide0"),
        ("ide1", "adantr", "ide", f"|- ( {C4} -> [ ( 0g ` G ) ] .~ = Y )"),
        ("xy", "eqtrd", "xe ide1"),
        ("el0", "eqg0el", "r", f"|- ( ( G e. Grp /\\ {SY} ) -> "
         "( [ x ] .~ = Y <-> x e. Y ) )"),
        ("el1", "syl2anc", "g s el0"),
        ("el", "adantr", "el1",
         f"|- ( {C4} -> ( [ x ] .~ = Y <-> x e. Y ) )"),
        ("xin", "mpbid", "xy el"),
        ("xin2", "ex", "xin", f"|- ( {C3} -> ( x e. X -> x e. Y ) )"),
        ("xs", "ssrdv", "xin2", f"|- ( {C3} -> X C_ Y )"),
        ("ssi", "subgss", "b", f"|- ( {SY} -> Y C_ X )"),
        ("ys", "syl", "s ssi"),
        ("eq", "eqssd", "ys xs"),
        ("to", "ex", "eq"),
        ("ri", "eqgxpb", "b r",
         f"|- ( {SY} -> ( .~ = ( X X. X ) <-> Y = X ) )"),
        ("r1", "biimpar", "ri", f"|- ( ( {SY} /\\ Y = X ) -> "
         ".~ = ( X X. X ) )"),
        ("q1", "qseq2d", "r1", f"|- ( ( {SY} /\\ Y = X ) -> {QS} = "
         "( X /. ( X X. X ) ) )"),
        ("n0i", "grpbn0", "b", "|- ( G e. Grp -> X =/= (/) )"),
        ("n00", "syl", "g0 n0i"),
        ("n0", "adantr", "n00", f"|- ( ( {SY} /\\ Y = X ) -> X =/= (/) )"),
        ("q2i", "qsxpid", "", "|- ( X =/= (/) -> ( X /. ( X X. X ) ) = "
         "{ X } )"),
        ("q2", "syl", "n0 q2i"),
        ("q", "eqtrd", "q1 q2"),
        ("hq", "fveq2d", "q",
         f"|- ( ( {SY} /\\ Y = X ) -> {HQ} = ( # ` {{ X }} ) )"),
        ("h1i", "hashsng", "", "|- ( X e. _V -> ( # ` { X } ) = 1 )"),
        ("h1", "ax-mp", "xv h1i"),
        ("bk0", "eqtrdi", "hq h1"),
        ("bk", "ex", "bk0"),
        ("qed", "impbid", "to bk"),
    ],
)

C5 = f"( {SY} /\\ {HX} e. Prime )"
lagsubgprm = dict(
    label="lagsubgprm", lean="Subgroup.eq__bot__or__eq__top__of__prime__card",
    module=CYS,
    text="A group of prime order has only the trivial subgroup and the "
    "whole group as subgroups.  Compare ~ lagsubg .",
    hyps=[HB, HZ],
    concl=f"|- ( {C5} -> ( Y = {Z1} \\/ Y = X ) )",
    steps=[
        ("s", "simpl", "", f"|- ( {C5} -> {SY} )"),
        ("p", "simpr", "", f"|- ( {C5} -> {HX} e. Prime )"),
        ("pn0", "prmnn", "", f"|- ( {HX} e. Prime -> {HX} e. NN )"),
        ("pn", "syl", "p pn0"),
        ("p0", "nnnn0d", "pn"),
        ("xv", "fvexi", "b", "|- X e. _V"),
        ("fb0", "hashclb", "",
         f"|- ( X e. _V -> ( X e. Fin <-> {HX} e. NN0 ) )"),
        ("fb", "ax-mp", "xv fb0"),
        ("f", "sylibr", "p0 fb", f"|- ( {C5} -> X e. Fin )"),
        *subfin(C5, "s", "f"),
        ("zi", "subg0cl", "z", f"|- ( {SY} -> .0. e. Y )"),
        ("zs", "syl", "s zi"),
        ("n0", "ne0d", "zs", f"|- ( {C5} -> Y =/= (/) )"),
        ("yn0", "hashnncl", "",
         f"|- ( Y e. Fin -> ( {HY} e. NN <-> Y =/= (/) ) )"),
        ("yn1", "syl", "yf yn0"),
        ("yn", "mpbird", "n0 yn1"),
        ("dp0", "dvdsprime", "", f"|- ( ( {HX} e. Prime /\\ {HY} e. NN ) -> "
         f"( {HY} || {HX} <-> ( {HY} = {HX} \\/ {HY} = 1 ) ) )"),
        ("dp", "syl2anc", "p yn dp0"),
        ("pf", "jca", "s f", f"|- ( {C5} -> {P} )"),
        ("lg0", "lagsubg", "b", f"|- ( {P} -> {HY} || {HX} )"),
        ("lg", "syl", "pf lg0"),
        ("or0", "mpbid", "lg dp"),
        ("or", "orcomd", "or0"),
        ("o10", "subghash1", "z",
         f"|- ( {SY} -> ( {HY} = 1 <-> Y = {Z1} ) )"),
        ("o11", "syl", "s o10"),
        ("o1", "biimpd", "o11"),
        ("o20", "lagsubgeq", "b", f"|- ( {P} -> ( {HY} = {HX} <-> Y = X ) )"),
        ("o21", "syl", "pf o20"),
        ("o2", "biimpd", "o21"),
        ("oo", "orim12d", "o1 o2"),
        ("qed", "mpd", "or oo"),
    ],
)

ALL = [
    lagsubgle, lagsubgeq, lagsubgeq2, subghash1, subghashle1, subghashgt1,
    lagsubgss, lagidxdvds, lagidxid, lagidx0, lagidxeq1, lagsubgprm,
]
