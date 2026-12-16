"""Scalar multiplication identities for left modules and vector spaces."""
AUTHOR = "opus"
MDEFS = "Mathlib.Algebra.Module.Defs"
NATINT = "Mathlib.Algebra.Module.NatInt"
ACT = "Mathlib.Algebra.Group.Action.Defs"
ACT0 = "Mathlib.Algebra.GroupWithZero.Action.Defs"
UNITS = "Mathlib.Algebra.GroupWithZero.Action.Units"
FREE = "Mathlib.Algebra.Module.Torsion.Free"
HYPS = {
    "v": "|- V = ( Base ` W )",
    "p": "|- .+ = ( +g ` W )",
    "t": "|- .x. = ( .s ` W )",
    "f": "|- F = ( Scalar ` W )",
    "k": "|- K = ( Base ` F )",
    "z": "|- .0. = ( 0g ` W )",
    "o": "|- O = ( 0g ` F )",
    "o0": "|- .0. = ( 0g ` F )",
    "u": "|- .1. = ( 1r ` F )",
    "q": "|- .+^ = ( +g ` F )",
    "s": "|- S = ( -g ` F )",
    "n": "|- N = ( invg ` W )",
    "m": "|- M = ( invg ` F )",
    "i": "|- I = ( invr ` F )",
    "g": "|- .^ = ( .g ` W )",
    "e": "|- E = ( .g ` F )",
    "w": "|- ( ph -> W e. LMod )",
    "lw": "|- ( ph -> W e. LVec )",
    "c": "|- ( ph -> F e. CRing )",
    "a": "|- ( ph -> A e. K )",
    "ad": "|- ( ph -> A e. ( K \\ { .0. } ) )",
    "b": "|- ( ph -> B e. K )",
    "x": "|- ( ph -> X e. V )",
    "nn": "|- ( ph -> N e. NN0 )",
    "nz": "|- ( ph -> N e. ZZ )",
    "an": "|- ( ph -> A =/= O )",
    "xn": "|- ( ph -> X =/= .0. )",
    "h": "|- ( ph -> ( A .x. X ) =/= .0. )",
}


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one module theorem in deduction form."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


ONE = [("c1", "lmod1cl", "f k u"), ("one", "syl", "w c1")]
ONEW = [("vs1", "lmodvs1", "v f t u",
         "|- ( ( W e. LMod /\\ X e. V ) -> ( .1. .x. X ) = X )"), ("l1", "syl2anc", "w x vs1")]

lmodvsnegneg = thm(
    "lmodvsnegneg", "neg__smul__neg", MDEFS,
    "A negated scalar times a negated vector is the original scalar "
    "product.  Compare ~ lmodvsneg and ~ lmodvsinv2 .",
    "v t f k n m w a x",
    "( ( M ` A ) .x. ( N ` X ) ) = ( A .x. X )",
    [
        ("ncl", "lmodvnegcl", "v n",
         "|- ( ( W e. LMod /\\ X e. V ) -> ( N ` X ) e. V )"),
        ("nx", "syl2anc", "w x ncl"),
        ("e1", "lmodvsneg", "v f t n k m w nx a"),
        ("i2", "lmodvsinv2", "v f t n k",
         "|- ( ( W e. LMod /\\ A e. K /\\ X e. V ) -> "
         "( A .x. ( N ` X ) ) = ( N ` ( A .x. X ) ) )"),
        ("e2", "syl3anc", "w a x i2"),
        ("e3", "fveq2d", "e2",
         "|- ( ph -> ( N ` ( A .x. ( N ` X ) ) ) = "
         "( N ` ( N ` ( A .x. X ) ) ) )"),
        ("g", "lmodgrp", "", "|- ( W e. LMod -> W e. Grp )"),
        ("gw", "syl", "w g"),
        ("ax", "lmodvscld", "v f t k w a x"),
        ("ii", "grpinvinv", "v n",
         "|- ( ( W e. Grp /\\ ( A .x. X ) e. V ) -> "
         "( N ` ( N ` ( A .x. X ) ) ) = ( A .x. X ) )"),
        ("e4", "syl2anc", "gw ax ii"),
        ("qed", "3eqtr3d", "e3 e1 e4"),
    ],
)

lmodvs2 = thm(
    "lmodvs2", "two__smul", MDEFS,
    "Scalar product with the sum of two unities, which is the scalar two.  "
    "Compare ~ lmodvs1 .",
    "v p t f k q u w x",
    "( ( .1. .+^ .1. ) .x. X ) = ( X .+ X )",
    ONE + ONEW + [
        ("dir", "lmodvsdir", "v p f t k q",
         "|- ( ( W e. LMod /\\ ( .1. e. K /\\ .1. e. K /\\ X e. V ) ) -> "
         "( ( .1. .+^ .1. ) .x. X ) = ( ( .1. .x. X ) .+ ( .1. .x. X ) ) )"),
        ("d", "syl13anc", "w one one x dir"),
        ("o", "oveq12d", "l1 l1",
         "|- ( ph -> ( ( .1. .x. X ) .+ ( .1. .x. X ) ) = ( X .+ X ) )"),
        ("qed", "eqtrd", "d o"),
    ],
)

lmodvsadd1sub = thm(
    "lmodvsadd1sub", "smul__add__one__sub__smul", MDEFS,
    "The scalar products of a vector with a scalar and with one minus that "
    "scalar add up to the vector.",
    "v p t f k q s u w a x",
    "( ( A .x. X ) .+ ( ( .1. S A ) .x. X ) ) = X",
    ONE + ONEW + [
        ("rr", "lmodring", "f"),
        ("fr", "syl", "w rr"),
        ("rg", "ringgrp", "", "|- ( F e. Ring -> F e. Grp )"),
        ("fg", "syl", "fr rg"),
        ("sc", "grpsubcl", "k s",
         "|- ( ( F e. Grp /\\ .1. e. K /\\ A e. K ) -> ( .1. S A ) e. K )"),
        ("sa", "syl3anc", "fg one a sc"),
        ("dir", "lmodvsdir", "v p f t k q",
         "|- ( ( W e. LMod /\\ ( A e. K /\\ ( .1. S A ) e. K /\\ X e. V ) ) "
         "-> ( ( A .+^ ( .1. S A ) ) .x. X ) = "
         "( ( A .x. X ) .+ ( ( .1. S A ) .x. X ) ) )"),
        ("d", "syl13anc", "w a sa x dir"),
        ("ra", "ringabl", "", "|- ( F e. Ring -> F e. Abel )"),
        ("fa", "syl", "fr ra"),
        ("pc", "ablpncan3", "k q s",
         "|- ( ( F e. Abel /\\ ( A e. K /\\ .1. e. K ) ) -> "
         "( A .+^ ( .1. S A ) ) = .1. )"),
        ("pa", "syl12anc", "fa a one pc"),
        ("o", "oveq1d", "pa",
         "|- ( ph -> ( ( A .+^ ( .1. S A ) ) .x. X ) = ( .1. .x. X ) )"),
        ("qed", "3eqtr3d", "o d l1"),
    ],
)

lmodvscom = thm(
    "lmodvscom", "smul__comm", ACT,
    "Scalar products with two scalars commute when the scalar ring is "
    "commutative.  Compare ~ clmvscom .",
    "v t f k w c a b x",
    "( A .x. ( B .x. X ) ) = ( B .x. ( A .x. X ) )",
    [
        ("tr", "eqid", "", "|- ( .r ` F ) = ( .r ` F )"),
        ("cm", "crngcomd", "k tr c a b"),
        ("as1", "lmodvsass", "v f t k tr",
         "|- ( ( W e. LMod /\\ ( A e. K /\\ B e. K /\\ X e. V ) ) -> "
         "( ( A ( .r ` F ) B ) .x. X ) = ( A .x. ( B .x. X ) ) )"),
        ("as2", "lmodvsass", "v f t k tr",
         "|- ( ( W e. LMod /\\ ( B e. K /\\ A e. K /\\ X e. V ) ) -> "
         "( ( B ( .r ` F ) A ) .x. X ) = ( B .x. ( A .x. X ) ) )"),
        ("ab", "syl13anc", "w a b x as1"),
        ("ba", "syl13anc", "w b a x as2"),
        ("o", "oveq1d", "cm",
         "|- ( ph -> ( ( A ( .r ` F ) B ) .x. X ) = "
         "( ( B ( .r ` F ) A ) .x. X ) )"),
        ("qed", "3eqtr3d", "o ab ba"),
    ],
)

lmodmulgvs = thm(
    "lmodmulgvs", "Nat.cast__smul__eq__nsmul", NATINT,
    "A nonnegative integer multiple of the scalar unity acts on a vector as "
    "the same multiple of the vector.  Compare ~ lmodvsmmulgdi .",
    "v t f k u g e w nn x",
    "( ( N E .1. ) .x. X ) = ( N .^ X )",
    ONE + ONEW + [
        ("md", "lmodvsmmulgdi", "v f t k g e",
         "|- ( ( W e. LMod /\\ ( .1. e. K /\\ N e. NN0 /\\ X e. V ) ) -> "
         "( N .^ ( .1. .x. X ) ) = ( ( N E .1. ) .x. X ) )"),
        ("d", "syl13anc", "w one nn x md"),
        ("o", "oveq2d", "l1", "|- ( ph -> ( N .^ ( .1. .x. X ) ) = ( N .^ X ) )"),
        ("qed", "eqtr3d", "d o"),
    ],
)

P1 = "( ph /\\ N e. NN0 )"
P2 = "( ph /\\ -u N e. NN0 )"
L = "( ( N E .1. ) .x. X )"
IF = "( invg ` F )"
IW = "( invg ` W )"
C = "( -u N E .1. )"
lmodmulgvsz = thm(
    "lmodmulgvsz", "Int.cast__smul__eq__zsmul", NATINT,
    "An integer multiple of the scalar unity acts on a vector as the same "
    "multiple of the vector.  Extends ~ lmodmulgvs to all integers.",
    "v t f k u g e w nz x",
    f"{L} = ( N .^ X )",
    [
        ("w1", "adantr", "w", f"|- ( {P1} -> W e. LMod )"),
        ("x1", "adantr", "x", f"|- ( {P1} -> X e. V )"),
        ("n1", "simpr", "", f"|- ( {P1} -> N e. NN0 )"),
        ("c1", "lmodmulgvs", "v t f k u g e w1 n1 x1"),
        ("w2", "adantr", "w", f"|- ( {P2} -> W e. LMod )"),
        ("x2", "adantr", "x", f"|- ( {P2} -> X e. V )"),
        ("z2", "adantr", "nz", f"|- ( {P2} -> N e. ZZ )"),
        ("n2", "simpr", "", f"|- ( {P2} -> -u N e. NN0 )"),
        ("cn", "lmodmulgvs", "v t f k u g e w2 n2 x2"),
        ("u1", "lmod1cl", "f k u"),
        ("one", "syl", "w2 u1"),
        ("fg1", "lmodfgrp", "f"),
        ("fg", "syl", "w2 fg1"),
        ("wg1", "lmodgrp", "", "|- ( W e. LMod -> W e. Grp )"),
        ("wg", "syl", "w2 wg1"),
        ("mz", "znegcld", "z2"),
        ("mi", "eqid", "", f"|- {IF} = {IF}"),
        ("ni", "eqid", "", f"|- {IW} = {IW}"),
        ("mgf", "mulgneg", "k e mi",
         f"|- ( ( F e. Grp /\\ -u N e. ZZ /\\ .1. e. K ) -> "
         f"( -u -u N E .1. ) = ( {IF} ` {C} ) )"),
        ("a", "syl3anc", "fg mz one mgf"),
        ("zc", "zcnd", "z2"),
        ("nn", "negnegd", "zc"),
        ("b", "oveq1d", "nn",
         f"|- ( {P2} -> ( -u -u N E .1. ) = ( N E .1. ) )"),
        ("cc", "eqtr3d", "b a"),
        ("d", "oveq1d", "cc", f"|- ( {P2} -> {L} = ( ( {IF} ` {C} ) .x. X ) )"),
        ("mc", "mulgcl", "k e",
         f"|- ( ( F e. Grp /\\ -u N e. ZZ /\\ .1. e. K ) -> {C} e. K )"),
        ("ck", "syl3anc", "fg mz one mc"),
        ("e5", "lmodvsneg", "v f t ni k mi w2 x2 ck"),
        ("f5", "fveq2d", "cn",
         f"|- ( {P2} -> ( {IW} ` ( {C} .x. X ) ) = ( {IW} ` ( -u N .^ X ) ) )"),
        ("mgw", "mulgneg", "v g ni",
         f"|- ( ( W e. Grp /\\ -u N e. ZZ /\\ X e. V ) -> "
         f"( -u -u N .^ X ) = ( {IW} ` ( -u N .^ X ) ) )"),
        ("gw", "syl3anc", "wg mz x2 mgw"),
        ("h", "oveq1d", "nn", f"|- ( {P2} -> ( -u -u N .^ X ) = ( N .^ X ) )"),
        ("s1", "eqtr4d", "d e5"),
        ("s2", "eqtrd", "s1 f5"),
        ("s3", "eqtr4d", "s2 gw"),
        ("c2", "eqtrd", "s3 h"),
        ("ez", "elznn0", "", "|- ( N e. ZZ <-> ( N e. RR /\\ "
         "( N e. NN0 \\/ -u N e. NN0 ) ) )"),
        ("ez2", "sylib", "nz ez"),
        ("or", "simprd", "ez2"),
        ("qed", "mpjaodan", "c1 c2 or"),
    ],
)

lmodvsne0l = thm(
    "lmodvsne0l", "left__ne__zero__of__smul", ACT0,
    "If a scalar product is not the zero vector, the scalar is not zero.",
    "v t f o z w x h",
    "A =/= O",
    [
        ("zv", "lmod0vs", "v f t o z",
         "|- ( ( W e. LMod /\\ X e. V ) -> ( O .x. X ) = .0. )"),
        ("zx", "syl2anc", "w x zv"),
        ("ne", "neeqtrrd", "h zx"),
        ("ov", "oveq1", "", "|- ( A = O -> ( A .x. X ) = ( O .x. X ) )"),
        ("a1", "a1i", "ov",
         "|- ( ph -> ( A = O -> ( A .x. X ) = ( O .x. X ) ) )"),
        ("nc", "necon3d", "a1"),
        ("qed", "mpd", "ne nc"),
    ],
)

lmodvsne0r = thm(
    "lmodvsne0r", "right__ne__zero__of__smul", ACT0,
    "If a scalar product is not the zero vector, the vector is not zero.",
    "t f k z w a h",
    "X =/= .0.",
    [
        ("zv", "lmodvs0", "f t k z",
         "|- ( ( W e. LMod /\\ A e. K ) -> ( A .x. .0. ) = .0. )"),
        ("zx", "syl2anc", "w a zv"),
        ("ne", "neeqtrrd", "h zx"),
        ("ov", "oveq2", "", "|- ( X = .0. -> ( A .x. X ) = ( A .x. .0. ) )"),
        ("a1", "a1i", "ov",
         "|- ( ph -> ( X = .0. -> ( A .x. X ) = ( A .x. .0. ) ) )"),
        ("nc", "necon3d", "a1"),
        ("qed", "mpd", "ne nc"),
    ],
)

LV = "v t f k o z lw a x"
OR = [("or", "lvecvs0or", LV)]

lvecvs0r = thm(
    "lvecvs0r", "smul__eq__zero__iff__right", FREE,
    "A scalar product with a nonzero scalar is zero exactly when the vector "
    "is zero.  Special case of ~ lvecvs0or .",
    LV + " an",
    "( ( A .x. X ) = .0. <-> X = .0. )",
    OR + [
        ("nn", "neneqd", "an"),
        ("bf", "biorf", "",
         "|- ( -. A = O -> ( X = .0. <-> ( A = O \\/ X = .0. ) ) )"),
        ("b2", "syl", "nn bf"),
        ("qed", "bitr4d", "or b2"),
    ],
)

lvecvs0l = thm(
    "lvecvs0l", "smul__eq__zero__iff__left", FREE,
    "A scalar product with a nonzero vector is zero exactly when the scalar "
    "is zero.  Special case of ~ lvecvs0or .",
    LV + " xn",
    "( ( A .x. X ) = .0. <-> A = O )",
    OR + [
        ("nn", "neneqd", "xn"),
        ("bf", "biorf", "",
         "|- ( -. X = .0. -> ( A = O <-> ( X = .0. \\/ A = O ) ) )"),
        ("b2", "syl", "nn bf"),
        ("oc", "orcom", "",
         "|- ( ( X = .0. \\/ A = O ) <-> ( A = O \\/ X = .0. ) )"),
        ("b3", "bitrdi", "b2 oc"),
        ("qed", "bitr4d", "or b3"),
    ],
)

lvecvsn0r = thm(
    "lvecvsn0r", "smul__ne__zero__iff__right", FREE,
    "A scalar product with a nonzero scalar is nonzero exactly when the "
    "vector is nonzero.  Compare ~ lvecvsn0 .",
    LV + " an",
    "( ( A .x. X ) =/= .0. <-> X =/= .0. )",
    [
        ("e", "lvecvs0r", LV + " an"),
        ("qed", "necon3bid", "e"),
    ],
)

lvecvsn0l = thm(
    "lvecvsn0l", "smul__ne__zero__iff__left", FREE,
    "A scalar product with a nonzero vector is nonzero exactly when the "
    "scalar is nonzero.  Compare ~ lvecvsn0 .",
    LV + " xn",
    "( ( A .x. X ) =/= .0. <-> A =/= O )",
    [
        ("e", "lvecvs0l", LV + " xn"),
        ("qed", "necon3bid", "e"),
    ],
)

INV = "v t f k o0 i lw ad x"
INVS = [
    ("lm", "lveclmodd", "lw"),
    ("ak", "eldifad", "ad"),
]

lvecinvvs1 = thm(
    "lvecinvvs1", "inv__smul__smul&#8320;", UNITS,
    "Multiplying a scalar product by the inverse of its nonzero scalar "
    "gives back the vector.  Compare ~ lvecinv .",
    INV,
    "( ( I ` A ) .x. ( A .x. X ) ) = X",
    INVS + [
        ("ax", "lmodvscld", "v f t k lm ak x"),
        ("li", "lvecinv", "v t f k o0 i lw ad ax x"),
        ("eq", "eqid", "", "|- ( A .x. X ) = ( A .x. X )"),
        ("mp", "mpbii", "eq li"),
        ("qed", "eqcomd", "mp"),
    ],
)

lvecinvvs2 = thm(
    "lvecinvvs2", "smul__inv__smul&#8320;", UNITS,
    "Multiplying by a nonzero scalar undoes a multiplication by its "
    "inverse.  Compare ~ lvecinv .",
    INV,
    "( A .x. ( ( I ` A ) .x. X ) ) = X",
    INVS + [
        ("dr", "lvecdrng", "f"),
        ("fd", "syl", "lw dr"),
        ("es", "eldifsni", "", "|- ( A e. ( K \\ { .0. } ) -> A =/= .0. )"),
        ("an", "syl", "ad es"),
        ("ic", "drnginvrcl", "k o0 i",
         "|- ( ( F e. DivRing /\\ A e. K /\\ A =/= .0. ) -> ( I ` A ) e. K )"),
        ("ik", "syl3anc", "fd ak an ic"),
        ("iax", "lmodvscld", "v f t k lm ik x"),
        ("li", "lvecinv", "v t f k o0 i lw ad x iax"),
        ("eq", "eqid", "", "|- ( ( I ` A ) .x. X ) = ( ( I ` A ) .x. X )"),
        ("mp", "mpbiri", "eq li"),
        ("qed", "eqcomd", "mp"),
    ],
)

ALL = [
    lmodvsnegneg, lmodvs2, lmodvsadd1sub, lmodvscom, lmodmulgvs,
    lmodmulgvsz, lmodvsne0l, lmodvsne0r, lvecvs0r, lvecvs0l, lvecvsn0r,
    lvecvsn0l, lvecinvvs1, lvecinvvs2,
]
