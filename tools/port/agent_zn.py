"""Simple facts about the rings Z/nZ, from Mathlib's ZMod."""
AUTHOR = "opus"
ZB = "Mathlib.Data.ZMod.Basic"
HY = ("y", "|- Y = ( Z/nZ ` N )")
HL = ("l", "|- L = ( ZRHom ` Y )")
HZ = ("z", "|- .0. = ( 0g ` Y )")
HU = ("u", "|- .1. = ( 1r ` Y )")
HB = ("b", "|- B = ( Base ` Y )")
HP = ("p", "|- .+ = ( +g ` Y )")
HI = ("i", "|- I = ( invg ` Y )")
N0 = "N e. NN0"
CY = "( chr ` Y )"
IU = "( I ` .1. )"
T = "( .1. .+ .1. )"
GY = "( .g ` Y )"


def ring():
    """Steps proving that Y is a ring."""
    return [
        ("cr", "zncrng", "y", f"|- ( {N0} -> Y e. CRing )"),
        ("rr", "crngring", "", "|- ( Y e. CRing -> Y e. Ring )"),
        ("r", "syl", "cr rr"),
    ]


znzrhid = dict(
    label="znzrhid", lean="ZMod.natCast__self", module=ZB,
    text="The image of ` N ` in ` Z/nZ ` is zero.  Compare ~ chrid .",
    hyps=[HY, HL, HZ],
    concl=f"|- ( {N0} -> ( L ` N ) = .0. )",
    steps=ring() + [
        ("ci", "eqid", "", f"|- {CY} = {CY}"),
        ("id", "chrid", "ci l z", f"|- ( Y e. Ring -> ( L ` {CY} ) = .0. )"),
        ("id2", "syl", "r id"),
        ("ch", "znchr", "y"),
        ("fv", "fveq2d", "ch", f"|- ( {N0} -> ( L ` {CY} ) = ( L ` N ) )"),
        ("qed", "eqtr3d", "fv id2"),
    ],
)

znnzr = dict(
    label="znnzr", lean="ZMod.nontrivial__iff", module=ZB,
    text="The ring ` Z/nZ ` is nonzero iff ` N ` is not one.  Compare "
    "~ chrnzr .",
    hyps=[HY],
    concl=f"|- ( {N0} -> ( Y e. NzRing <-> N =/= 1 ) )",
    steps=ring() + [
        ("cn", "chrnzr", "",
         f"|- ( Y e. Ring -> ( Y e. NzRing <-> {CY} =/= 1 ) )"),
        ("cn2", "syl", "r cn"),
        ("ch", "znchr", "y"),
        ("ne", "neeq1d", "ch", f"|- ( {N0} -> ( {CY} =/= 1 <-> N =/= 1 ) )"),
        ("qed", "bitrd", "cn2 ne"),
    ],
)

zn1eq0 = dict(
    label="zn1eq0", lean="ZMod.one__eq__zero__iff", module=ZB,
    text="One is zero in ` Z/nZ ` iff ` N ` is one.",
    hyps=[HY, HU, HZ],
    concl=f"|- ( {N0} -> ( .1. = .0. <-> N = 1 ) )",
    steps=ring() + [
        ("ib", "ibar", "",
         "|- ( Y e. Ring -> ( .1. =/= .0. <-> "
         "( Y e. Ring /\\ .1. =/= .0. ) ) )"),
        ("ib2", "syl", "r ib"),
        ("nz", "isnzr", "u z",
         "|- ( Y e. NzRing <-> ( Y e. Ring /\\ .1. =/= .0. ) )"),
        ("e1", "bitr4di", "ib2 nz"),
        ("nn", "znnzr", "y", f"|- ( {N0} -> ( Y e. NzRing <-> N =/= 1 ) )"),
        ("e2", "bitrd", "e1 nn"),
        ("qed", "necon4bid", "e2"),
    ],
)

BY = "( Base ` Y )"
znhash1 = dict(
    label="znhash1", lean="ZMod.subsingleton__iff", module=ZB,
    text="The ring ` Z/nZ ` has exactly one element iff ` N ` is one.",
    hyps=[HY, HB],
    concl=f"|- ( {N0} -> ( ( # ` B ) = 1 <-> N = 1 ) )",
    steps=ring() + [
        ("o", "0ringnnzr", "",
         f"|- ( Y e. Ring -> ( ( # ` {BY} ) = 1 <-> -. Y e. NzRing ) )"),
        ("o2", "syl", "r o"),
        ("bf", "fveq2i", "b", f"|- ( # ` B ) = ( # ` {BY} )"),
        ("be", "eqeq1i", "bf", f"|- ( ( # ` B ) = 1 <-> ( # ` {BY} ) = 1 )"),
        ("e1", "bitrid", "be o2"),
        ("nn", "znnzr", "y", f"|- ( {N0} -> ( Y e. NzRing <-> N =/= 1 ) )"),
        ("nn2", "notbid", "nn",
         f"|- ( {N0} -> ( -. Y e. NzRing <-> -. N =/= 1 ) )"),
        ("e2", "bitrd", "e1 nn2"),
        ("ne", "nne", "", "|- ( -. N =/= 1 <-> N = 1 )"),
        ("qed", "bitrdi", "e2 ne"),
    ],
)

PS = f"( {N0} /\\ N || 2 )"
O12 = "( N = 1 \\/ N = 2 )"
znneg1eq1 = dict(
    label="znneg1eq1", lean="ZMod.neg__one__eq__one__iff", module=ZB,
    text="Minus one equals one in ` Z/nZ ` iff ` N ` is one or two.",
    hyps=[HY, HB, HP, HZ, HU, HI, HL],
    concl=f"|- ( {N0} -> ( {IU} = .1. <-> {O12} ) )",
    steps=ring() + [
        ("g0", "ringgrp", "", "|- ( Y e. Ring -> Y e. Grp )"),
        ("g", "syl", "r g0"),
        ("uc0", "ringidcl", "b u", "|- ( Y e. Ring -> .1. e. B )"),
        ("uc", "syl", "r uc0"),
        ("gi", "grpinvid1", "b p z i",
         f"|- ( ( Y e. Grp /\\ .1. e. B /\\ .1. e. B ) -> "
         f"( {IU} = .1. <-> {T} = .0. ) )"),
        ("e1", "syl3anc", "g uc uc gi"),
        ("gyi", "eqid", "", f"|- {GY} = {GY}"),
        ("2z", "2z", ""),
        ("zm", "zrhmulg", "l gyi u",
         f"|- ( ( Y e. Ring /\\ 2 e. ZZ ) -> ( L ` 2 ) = ( 2 {GY} .1. ) )"),
        ("zm1", "mpan2", "2z zm"),
        ("zm2", "syl", "r zm1"),
        ("m2", "mulg2", "b gyi p", f"|- ( .1. e. B -> ( 2 {GY} .1. ) = {T} )"),
        ("m22", "syl", "uc m2"),
        ("l2", "eqtrd", "zm2 m22"),
        ("e2", "eqeq1d", "l2",
         f"|- ( {N0} -> ( ( L ` 2 ) = .0. <-> {T} = .0. ) )"),
        ("dz", "zndvds0", "y l z",
         f"|- ( ( {N0} /\\ 2 e. ZZ ) -> ( ( L ` 2 ) = .0. <-> N || 2 ) )"),
        ("e3", "mpan2", "2z dz"),
        ("e4", "bitr3d", "e2 e3"),
        ("n0", "simpl", "", f"|- ( {PS} -> {N0} )"),
        ("d", "simpr", "", f"|- ( {PS} -> N || 2 )"),
        ("2n0", "2ne0", ""),
        ("2n0n", "neii", "2n0", "|- -. 2 = 0"),
        ("0d", "0dvds", "", "|- ( 2 e. ZZ -> ( 0 || 2 <-> 2 = 0 ) )"),
        ("0d2", "ax-mp", "2z 0d"),
        ("n02", "mtbir", "2n0n 0d2", "|- -. 0 || 2"),
        ("b0", "breq1", "", "|- ( N = 0 -> ( N || 2 <-> 0 || 2 ) )"),
        ("b1", "mtbiri", "n02 b0", "|- ( N = 0 -> -. N || 2 )"),
        ("b2", "necon2ai", "b1", "|- ( N || 2 -> N =/= 0 )"),
        ("b3", "syl", "d b2"),
        ("nnb", "elnnne0", "", "|- ( N e. NN <-> ( N e. NN0 /\\ N =/= 0 ) )"),
        ("nn", "sylanbrc", "n0 b3 nnb"),
        ("2p", "2prm", ""),
        ("dp", "dvdsprime", "",
         "|- ( ( 2 e. Prime /\\ N e. NN ) -> "
         "( N || 2 <-> ( N = 2 \\/ N = 1 ) ) )"),
        ("dp2", "mpan", "2p dp"),
        ("dp3", "syl", "nn dp2"),
        ("o", "mpbid", "d dp3"),
        ("o2", "orcomd", "o"),
        ("fw", "ex", "o2", f"|- ( {N0} -> ( N || 2 -> {O12} ) )"),
        ("1d", "1dvds", "", "|- ( 2 e. ZZ -> 1 || 2 )"),
        ("1d2", "ax-mp", "2z 1d"),
        ("c1", "breq1", "", "|- ( N = 1 -> ( N || 2 <-> 1 || 2 ) )"),
        ("c2", "mpbiri", "1d2 c1", "|- ( N = 1 -> N || 2 )"),
        ("2d", "iddvds", "", "|- ( 2 e. ZZ -> 2 || 2 )"),
        ("2d2", "ax-mp", "2z 2d"),
        ("c3", "breq1", "", "|- ( N = 2 -> ( N || 2 <-> 2 || 2 ) )"),
        ("c4", "mpbiri", "2d2 c3", "|- ( N = 2 -> N || 2 )"),
        ("c5", "jaoi", "c2 c4", f"|- ( {O12} -> N || 2 )"),
        ("bw", "a1i", "c5", f"|- ( {N0} -> ( {O12} -> N || 2 ) )"),
        ("e5", "impbid", "fw bw"),
        ("e6", "bitrd", "e4 e5"),
        ("qed", "bitrd", "e1 e6"),
    ],
)

G2 = f"( {N0} /\\ 2 < N )"
znneg1ne1 = dict(
    label="znneg1ne1", lean="ZMod.neg__one__ne__one", module=ZB,
    text="Minus one is not one in ` Z/nZ ` when ` N ` is greater than two.",
    hyps=[HY, HB, HP, HZ, HU, HI, HL],
    concl=f"|- ( {G2} -> {IU} =/= .1. )",
    steps=[
        ("n0", "simpl", "", f"|- ( {G2} -> {N0} )"),
        ("lt", "simpr", "", f"|- ( {G2} -> 2 < N )"),
        ("nr", "nn0red", "n0", f"|- ( {G2} -> N e. RR )"),
        ("1r", "1red", "", f"|- ( {G2} -> 1 e. RR )"),
        ("2r", "2re", ""),
        ("2ra", "a1i", "2r", f"|- ( {G2} -> 2 e. RR )"),
        ("12", "1lt2", ""),
        ("12a", "a1i", "12", f"|- ( {G2} -> 1 < 2 )"),
        ("1n", "lttrd", "1r 2ra nr 12a lt"),
        ("n1", "gtned", "1r 1n", f"|- ( {G2} -> N =/= 1 )"),
        ("n2", "gtned", "2ra lt", f"|- ( {G2} -> N =/= 2 )"),
        ("an", "jca", "n1 n2", f"|- ( {G2} -> ( N =/= 1 /\\ N =/= 2 ) )"),
        ("ni", "neanior", "",
         f"|- ( ( N =/= 1 /\\ N =/= 2 ) <-> -. {O12} )"),
        ("no", "sylib", "an ni"),
        ("eq", "znneg1eq1", "y b p z u i l",
         f"|- ( {N0} -> ( {IU} = .1. <-> {O12} ) )"),
        ("eq2", "syl", "n0 eq"),
        ("nq", "mtbird", "no eq2"),
        ("qed", "neqned", "nq"),
    ],
)

NAB = "( N e. NN /\\ A e. ZZ /\\ B e. ZZ )"
zneqmod = dict(
    label="zneqmod", lean="ZMod.intCast__eq__intCast__iff'", module=ZB,
    text="Two integers have the same image in ` Z/nZ ` iff they have the "
    "same remainder modulo ` N ` .  Compare ~ zndvds and ~ moddvds .",
    hyps=[HY, HL],
    concl=f"|- ( {NAB} -> ( ( L ` A ) = ( L ` B ) <-> "
    "( A mod N ) = ( B mod N ) ) )",
    steps=[
        ("nn", "nnnn0", "", "|- ( N e. NN -> N e. NN0 )"),
        ("zd", "zndvds", "y l",
         "|- ( ( N e. NN0 /\\ A e. ZZ /\\ B e. ZZ ) -> "
         "( ( L ` A ) = ( L ` B ) <-> N || ( A - B ) ) )"),
        ("zd2", "syl3an1", "nn zd"),
        ("md", "moddvds", "",
         f"|- ( {NAB} -> ( ( A mod N ) = ( B mod N ) <-> N || ( A - B ) ) )"),
        ("qed", "bitr4d", "zd2 md"),
    ],
)

NA = "( N e. NN /\\ A e. ZZ )"
AM = "( A mod N )"
znzrhmod = dict(
    label="znzrhmod", lean="ZMod.intCast__mod", module=ZB,
    text="An integer and its remainder modulo ` N ` have the same image in "
    "` Z/nZ ` .",
    hyps=[HY, HL],
    concl=f"|- ( {NA} -> ( L ` {AM} ) = ( L ` A ) )",
    steps=[
        ("n", "simpl", "", f"|- ( {NA} -> N e. NN )"),
        ("a", "simpr", "", f"|- ( {NA} -> A e. ZZ )"),
        ("mc", "zmodcl", "", f"|- ( ( A e. ZZ /\\ N e. NN ) -> {AM} e. NN0 )"),
        ("mc2", "syl2anc", "a n mc"),
        ("mz", "nn0zd", "mc2", f"|- ( {NA} -> {AM} e. ZZ )"),
        ("em", "zneqmod", "y l",
         f"|- ( ( N e. NN /\\ {AM} e. ZZ /\\ A e. ZZ ) -> "
         f"( ( L ` {AM} ) = ( L ` A ) <-> ( {AM} mod N ) = {AM} ) )"),
        ("em3", "syl3anc", "n mz a em"),
        ("ar", "zred", "a", f"|- ( {NA} -> A e. RR )"),
        ("np", "nnrpd", "n", f"|- ( {NA} -> N e. RR+ )"),
        ("ma", "modabs2", "",
         f"|- ( ( A e. RR /\\ N e. RR+ ) -> ( {AM} mod N ) = {AM} )"),
        ("ma2", "syl2anc", "ar np ma"),
        ("qed", "mpbird", "ma2 em3"),
    ],
)

ALL = [znzrhid, znnzr, zn1eq0, znhash1, znneg1eq1, znneg1ne1, zneqmod,
       znzrhmod]
