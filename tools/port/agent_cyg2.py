"""Exponent, cyclic groups and orders in finite groups, from Mathlib."""
AUTHOR = "opus"
EXP = "Mathlib.GroupTheory.Exponent"
OOE = "Mathlib.GroupTheory.OrderOfElement"
CS = "Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup"
TG = "( .g ` G )"
ZG = "( 0g ` G )"
HX = ("b", "|- X = ( Base ` G )")
HB = ("b", "|- B = ( Base ` G )")
HE = ("e", "|- E = ( gEx ` G )")
HO = ("o", "|- O = ( od ` G )")
HT = ("t", "|- .x. = ( .g ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
HK = ("k", "|- K = ( mrCls ` ( SubGrp ` G ) )")


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def lift(name, src, ctxs, concl):
    """Returns adantr steps carrying a fact through growing contexts."""
    out, prev = [], src
    for i, ctx in enumerate(ctxs):
        step = name if i == len(ctxs) - 1 else f"{name}{i}"
        out.append((step, "adantr", prev, f"|- ( {ctx} -> {concl} )"))
        prev = step
    return out


ANN = "( G e. V /\\ N e. NN /\\ A. x e. X ( N .x. x ) = .0. )"
gexnn = dict(
    label="gexnn", lean="Monoid.exponent__pos__of__exists", module=EXP,
    text="If a positive multiple of every element is the identity, the "
    "exponent is positive.  Compare ~ gexlem2 .",
    hyps=[HX, HE, HT, HZ],
    concl=f"|- ( {ANN} -> E e. NN )",
    dvlines=dvs(("x",), ("E", "G", "N", "V", "X", ".0.", ".x.")),
    steps=[
        ("l", "gexlem2", "b e t z", f"|- ( {ANN} -> E e. ( 1 ... N ) )"),
        ("n", "elfznn", "", "|- ( E e. ( 1 ... N ) -> E e. NN )"),
        ("qed", "syl", "l n"),
    ],
)

gexle = dict(
    label="gexle", lean="Monoid.exponent__min'", module=EXP,
    text="The exponent is at most any positive integer whose multiples of "
    "all elements are the identity.  Compare ~ gexlem2 .",
    hyps=[HX, HE, HT, HZ],
    concl=f"|- ( {ANN} -> E <_ N )",
    dvlines=dvs(("x",), ("E", "G", "N", "V", "X", ".0.", ".x.")),
    steps=[
        ("l", "gexlem2", "b e t z", f"|- ( {ANN} -> E e. ( 1 ... N ) )"),
        ("n", "elfzle2", "", "|- ( E e. ( 1 ... N ) -> E <_ N )"),
        ("qed", "syl", "l n"),
    ],
)

SM = "( S e. ( SubMnd ` G ) /\\ A e. S )"
submgexid = dict(
    label="submgexid", lean="Submonoid.pow__exponent__eq__one", module=EXP,
    text="The exponent of a submonoid annihilates each of its elements, "
    "computed in the whole monoid.  Compare ~ gexid .",
    hyps=[("h", "|- H = ( G |`s S )"), ("e", "|- E = ( gEx ` H )"), HT, HZ],
    concl=f"|- ( {SM} -> ( E .x. A ) = .0. )",
    steps=[
        ("s", "simpl", "", f"|- ( {SM} -> S e. ( SubMnd ` G ) )"),
        ("a", "simpr", "", f"|- ( {SM} -> A e. S )"),
        ("sb0", "submbas", "h",
         "|- ( S e. ( SubMnd ` G ) -> S = ( Base ` H ) )"),
        ("sb", "syl", "s sb0"),
        ("ab", "eleqtrd", "a sb", f"|- ( {SM} -> A e. ( Base ` H ) )"),
        eqid("bh", "( Base ` H )"),
        eqid("th", "( .g ` H )"),
        eqid("zh", "( 0g ` H )"),
        ("gi0", "gexid", "bh e th zh", "|- ( A e. ( Base ` H ) -> "
         "( E ( .g ` H ) A ) = ( 0g ` H ) )"),
        ("gi", "syl", "ab gi0"),
        ("hv0", "ovex", "", "|- ( G |`s S ) e. _V"),
        ("hv", "eqeltri", "h hv0", "|- H e. _V"),
        ("ec0", "gexcl", "bh e", "|- ( H e. _V -> E e. NN0 )"),
        ("ec1", "ax-mp", "hv ec0"),
        ("ec", "a1i", "ec1", f"|- ( {SM} -> E e. NN0 )"),
        ("mg0", "submmulg", "t h th", "|- ( ( S e. ( SubMnd ` G ) /\\ "
         "E e. NN0 /\\ A e. S ) -> ( E .x. A ) = ( E ( .g ` H ) A ) )"),
        ("mg", "syl3anc", "s ec a mg0"),
        ("z0", "subm0", "h z",
         "|- ( S e. ( SubMnd ` G ) -> .0. = ( 0g ` H ) )"),
        ("zz", "syl", "s z0"),
        ("e1", "eqtrd", "mg gi"),
        ("qed", "eqtr4d", "e1 zz"),
    ],
)

PF = "( G e. Grp /\\ X e. Fin )"
LC = "( _lcm ` ran O )"


def lcmbase():
    """Returns steps that ran O is a finite set of integers."""
    return [
        ("of", "odf", "b o", "|- O : X --> NN0"),
        ("rn00", "frn", "", "|- ( O : X --> NN0 -> ran O C_ NN0 )"),
        ("rn0", "ax-mp", "of rn00"),
        ("nz", "nn0ssz", "", "|- NN0 C_ ZZ"),
        ("rz", "sstri", "rn0 nz", "|- ran O C_ ZZ"),
        ("rz1", "a1i", "rz", f"|- ( {PF} -> ran O C_ ZZ )"),
        ("fn00", "ffn", "", "|- ( O : X --> NN0 -> O Fn X )"),
        ("fn0", "ax-mp", "of fn00"),
        ("fn", "a1i", "fn0", f"|- ( {PF} -> O Fn X )"),
        ("g", "simpl", "", f"|- ( {PF} -> G e. Grp )"),
        ("xf", "simpr", "", f"|- ( {PF} -> X e. Fin )"),
        ("ff0", "fnfi", "", "|- ( ( O Fn X /\\ X e. Fin ) -> O e. Fin )"),
        ("ff", "syl2anc", "fn xf ff0"),
        ("rf0", "rnfi", "", "|- ( O e. Fin -> ran O e. Fin )"),
        ("rf", "syl", "ff rf0"),
        ("en0", "gexcl2", "b e", f"|- ( {PF} -> E e. NN )"),
        ("en", "syl2anc", "g xf en0"),
    ]


gexlcmfdvds = dict(
    label="gexlcmfdvds", lean="Monoid.lcm__orderOf__dvd__exponent",
    module=EXP,
    text="In a finite group, the least common multiple of the orders of "
    "the elements divides the exponent.  See ~ gexlcmf for equality.",
    hyps=[HX, HE, HO],
    concl=f"|- ( {PF} -> {LC} || E )",
    dvlines=dvs(("m", "y"), ("E", "G", "O", "X")) + ["$d m y $."],
    steps=lcmbase() + [
        ("ez", "nnzd", "en"),
        ("db0", "lcmfdvdsb", "", "|- ( ( E e. ZZ /\\ ran O C_ ZZ /\\ "
         f"ran O e. Fin ) -> ( A. m e. ran O m || E <-> {LC} || E ) )"),
        ("db", "syl3anc", "ez rz1 rf db0"),
        ("od0", "gexod", "b e o",
         "|- ( ( G e. Grp /\\ y e. X ) -> ( O ` y ) || E )"),
        ("od1", "sylan", "g od0",
         f"|- ( ( {PF} /\\ y e. X ) -> ( O ` y ) || E )"),
        ("od2", "ralrimiva", "od1",
         f"|- ( {PF} -> A. y e. X ( O ` y ) || E )"),
        ("br", "breq1", "",
         "|- ( m = ( O ` y ) -> ( m || E <-> ( O ` y ) || E ) )"),
        ("rr0", "ralrn", "br", "|- ( O Fn X -> ( A. m e. ran O m || E "
         "<-> A. y e. X ( O ` y ) || E ) )"),
        ("rr", "syl", "fn rr0"),
        ("am", "mpbird", "od2 rr"),
        ("qed", "mpbid", "am db"),
    ],
)

QX = f"( {PF} /\\ x e. X )"
gexlcmf = dict(
    label="gexlcmf", lean="Monoid.lcm__orderOf__eq__exponent", module=EXP,
    text="The exponent of a finite group is the least common multiple of "
    "the orders of its elements.",
    hyps=[HX, HE, HO],
    concl=f"|- ( {PF} -> {LC} = E )",
    dvlines=dvs(("x", "z"), ("E", "G", "O", "X")) + ["$d x z $."],
    steps=lcmbase() + [
        ("d1", "gexlcmfdvds", "b e o", f"|- ( {PF} -> {LC} || E )"),
        ("dl0", "dvdslcmf", "", "|- ( ( ran O C_ ZZ /\\ ran O e. Fin ) -> "
         f"A. z e. ran O z || {LC} )"),
        ("dl", "syl2anc", "rz1 rf dl0"),
        ("dlq", "adantr", "dl", f"|- ( {QX} -> A. z e. ran O z || {LC} )"),
        ("fnq", "adantr", "fn", f"|- ( {QX} -> O Fn X )"),
        ("xq", "simpr", "", f"|- ( {QX} -> x e. X )"),
        ("fv0", "fnfvelrn", "",
         "|- ( ( O Fn X /\\ x e. X ) -> ( O ` x ) e. ran O )"),
        ("fv", "syl2anc", "fnq xq fv0"),
        ("bz", "breq1", "", f"|- ( z = ( O ` x ) -> ( z || {LC} <-> "
         f"( O ` x ) || {LC} ) )"),
        ("ox", "rspcdva", "bz dlq fv"),
        ("ax", "ralrimiva", "ox"),
        ("lc0", "lcmfcl", "",
         f"|- ( ( ran O C_ ZZ /\\ ran O e. Fin ) -> {LC} e. NN0 )"),
        ("lc", "syl2anc", "rz1 rf lc0"),
        ("lz", "nn0zd", "lc"),
        ("g2", "gexdvds2", "b e o", f"|- ( ( G e. Grp /\\ {LC} e. ZZ ) -> "
         f"( E || {LC} <-> A. x e. X ( O ` x ) || {LC} ) )"),
        ("g3", "syl2anc", "g lz g2"),
        ("d2", "mpbird", "ax g3"),
        ("en1", "nnnn0d", "en"),
        ("dv0", "dvdseq", "", f"|- ( ( ( {LC} e. NN0 /\\ E e. NN0 ) /\\ "
         f"( {LC} || E /\\ E || {LC} ) ) -> {LC} = E )"),
        ("qed", "syl22anc", "lc en1 d1 d2 dv0"),
    ],
)

PA = "( G e. Abel /\\ X e. Fin )"
SUP = "sup ( ran O , RR , < )"
QW = f"( {PA} /\\ w e. ran O )"
QY = f"( {PA} /\\ y e. X )"
gexsup = dict(
    label="gexsup", lean="Monoid.exponent__eq__max'__orderOf", module=EXP,
    text="The exponent of a finite abelian group is the largest order of "
    "an element.  Compare ~ gexex .",
    hyps=[HX, HE, HO],
    concl=f"|- ( {PA} -> E = {SUP} )",
    dvlines=dvs(("w", "x", "y"), ("E", "G", "O", "X")) + ["$d w x y $."],
    steps=[
        ("ab", "simpl", "", f"|- ( {PA} -> G e. Abel )"),
        ("g0", "ablgrp", "", "|- ( G e. Abel -> G e. Grp )"),
        ("g", "syl", "ab g0"),
        ("xf", "simpr", "", f"|- ( {PA} -> X e. Fin )"),
        ("en0", "gexcl2", "b e", f"|- ( {PF} -> E e. NN )"),
        ("en", "syl2anc", "g xf en0"),
        ("ex0", "gexex", "b e o", "|- ( ( G e. Abel /\\ E e. NN ) -> "
         "E. x e. X ( O ` x ) = E )"),
        ("ex", "syl2anc", "ab en ex0"),
        ("of", "odf", "b o", "|- O : X --> NN0"),
        ("fn00", "ffn", "", "|- ( O : X --> NN0 -> O Fn X )"),
        ("fn0", "ax-mp", "of fn00"),
        ("fn", "a1i", "fn0", f"|- ( {PA} -> O Fn X )"),
        ("fr0", "fvelrnb", "", "|- ( O Fn X -> ( E e. ran O <-> "
         "E. x e. X ( O ` x ) = E ) )"),
        ("fr", "syl", "fn fr0"),
        ("er", "mpbird", "ex fr"),
        ("lt", "ltso", "", "|- < Or RR"),
        ("so", "a1i", "lt", f"|- ( {PA} -> < Or RR )"),
        ("ere", "nnred", "en"),
        ("le0", "gexodle", "b e o", "|- ( ( G e. Grp /\\ E e. NN /\\ "
         "y e. X ) -> ( O ` y ) <_ E )"),
        ("gq", "adantr", "g", f"|- ( {QY} -> G e. Grp )"),
        ("enq", "adantr", "en", f"|- ( {QY} -> E e. NN )"),
        ("yq", "simpr", "", f"|- ( {QY} -> y e. X )"),
        ("le2", "syl3anc", "gq enq yq le0"),
        ("le3", "ralrimiva", "le2", f"|- ( {PA} -> A. y e. X "
         "( O ` y ) <_ E )"),
        ("bw", "breq1", "",
         "|- ( w = ( O ` y ) -> ( w <_ E <-> ( O ` y ) <_ E ) )"),
        ("rr0", "ralrn", "bw", "|- ( O Fn X -> ( A. w e. ran O w <_ E "
         "<-> A. y e. X ( O ` y ) <_ E ) )"),
        ("rr", "syl", "fn rr0"),
        ("aw", "mpbird", "le3 rr"),
        ("wle", "r19.21bi", "aw", f"|- ( {QW} -> w <_ E )"),
        ("rn00", "frn", "", "|- ( O : X --> NN0 -> ran O C_ NN0 )"),
        ("rn0", "ax-mp", "of rn00"),
        ("nr", "nn0ssre", "", "|- NN0 C_ RR"),
        ("rs", "sstri", "rn0 nr", "|- ran O C_ RR"),
        ("rsq", "a1i", "rs", f"|- ( {QW} -> ran O C_ RR )"),
        ("wq", "simpr", "", f"|- ( {QW} -> w e. ran O )"),
        ("wr", "sseldd", "rsq wq"),
        ("eq", "adantr", "ere", f"|- ( {QW} -> E e. RR )"),
        ("ln0", "lenlt", "",
         "|- ( ( w e. RR /\\ E e. RR ) -> ( w <_ E <-> -. E < w ) )"),
        ("ln", "syl2anc", "wr eq ln0"),
        ("nl", "mpbid", "wle ln"),
        ("sm", "supmax", "so ere er nl", f"|- ( {PA} -> {SUP} = E )"),
        ("qed", "eqcomd", "sm"),
    ],
)

P3 = "( G e. Grp /\\ X e. Fin /\\ A e. X )"
C3 = f"( {P3} /\\ N e. ZZ )"
HX3 = "( # ` X )"
mulgmodhash = dict(
    label="mulgmodhash", lean="zpow__mod__card", module=OOE,
    text="In a finite group, a multiple of an element depends only on the "
    "multiplier modulo the order of the group.  Compare ~ odmod .",
    hyps=[HX, HT],
    concl=f"|- ( {C3} -> ( ( N mod {HX3} ) .x. A ) = ( N .x. A ) )",
    steps=[
        ("g", "simpl1", "", f"|- ( {C3} -> G e. Grp )"),
        ("f", "simpl2", "", f"|- ( {C3} -> X e. Fin )"),
        ("a", "simpl3", "", f"|- ( {C3} -> A e. X )"),
        ("n", "simpr", "", f"|- ( {C3} -> N e. ZZ )"),
        ("ne", "ne0d", "a", f"|- ( {C3} -> X =/= (/) )"),
        ("hn0", "hashnncl", "",
         f"|- ( X e. Fin -> ( {HX3} e. NN <-> X =/= (/) ) )"),
        ("hn1", "syl", "f hn0"),
        ("hn", "mpbird", "ne hn1"),
        eqid("zg", ZG),
        ("id0", "odfiid", "b t zg",
         f"|- ( {P3} -> ( {HX3} .x. A ) = {ZG} )"),
        ("id", "syl3anc", "g f a id0"),
        ("mm0", "mulgmodid", "b zg t", f"|- ( ( G e. Grp /\\ ( N e. ZZ /\\ "
         f"{HX3} e. NN ) /\\ ( A e. X /\\ ( {HX3} .x. A ) = {ZG} ) ) -> "
         f"( ( N mod {HX3} ) .x. A ) = ( N .x. A ) )"),
        ("nh", "jca", "n hn"),
        ("ai", "jca", "a id"),
        ("qed", "syl3anc", "g nh ai mm0"),
    ],
)

HF = ("f", "|- F = ( x e. NN0 |-> ( x .x. A ) )")
HC = ("c", "|- C = ran F")
OA = "( O ` A )"
PO = f"( G e. Grp /\\ A e. B /\\ {OA} e. NN )"
QZ = f"( {PO} /\\ x e. ZZ )"
ZM = "( x e. ZZ |-> ( x .x. A ) )"
KA = "( K ` { A } )"
XM = f"( x mod {OA} )"
odcycsubm = dict(
    label="odcycsubm", lean="IsOfFinOrder.powers__eq__zpowers", module=OOE,
    text="For an element of finite order, the submonoid of its nonnegative "
    "multiples is the subgroup it generates.  Compare ~ cycsubmel and "
    "~ cycsubg2 .",
    hyps=[HB, HT, HF, HC, HO, HK],
    concl=f"|- ( {PO} -> C = {KA} )",
    dvlines=dvs(("i", "x"), ("A", "B", "C", "F", "G", "K", "O", ".x."))
    + ["$d i x $."],
    steps=[
        ("g", "simp1", "", f"|- ( {PO} -> G e. Grp )"),
        ("a", "simp2", "", f"|- ( {PO} -> A e. B )"),
        ("on", "simp3", "", f"|- ( {PO} -> {OA} e. NN )"),
        eqid("zf", ZM),
        ("cs0", "cycsubg2", "b t zf k",
         f"|- ( ( G e. Grp /\\ A e. B ) -> {KA} = ran {ZM} )"),
        ("cs", "syl2anc", "g a cs0"),
        ("nz", "nn0ssz", "", "|- NN0 C_ ZZ"),
        ("ms0", "mptss", "", f"|- ( NN0 C_ ZZ -> "
         f"( x e. NN0 |-> ( x .x. A ) ) C_ {ZM} )"),
        ("ms", "ax-mp", "nz ms0"),
        ("fs", "eqsstri", "f ms", f"|- F C_ {ZM}"),
        ("rs0", "rnss", "", f"|- ( F C_ {ZM} -> ran F C_ ran {ZM} )"),
        ("rs", "ax-mp", "fs rs0"),
        ("cz", "eqsstri", "c rs", f"|- C C_ ran {ZM}"),
        ("cz1", "a1i", "cz", f"|- ( {PO} -> C C_ ran {ZM} )"),
        ("s1", "sseqtrrd", "cz1 cs"),
        ("gq", "adantr", "g", f"|- ( {QZ} -> G e. Grp )"),
        ("aq", "adantr", "a", f"|- ( {QZ} -> A e. B )"),
        ("onq", "adantr", "on", f"|- ( {QZ} -> {OA} e. NN )"),
        ("xq", "simpr", "", f"|- ( {QZ} -> x e. ZZ )"),
        eqid("zg", ZG),
        ("md0", "odmod", "b o t zg", "|- ( ( ( G e. Grp /\\ A e. B /\\ "
         f"x e. ZZ ) /\\ {OA} e. NN ) -> ( {XM} .x. A ) = ( x .x. A ) )"),
        ("g3", "3jca", "gq aq xq",
         f"|- ( {QZ} -> ( G e. Grp /\\ A e. B /\\ x e. ZZ ) )"),
        ("md", "syl2anc", "g3 onq md0"),
        ("mz0", "zmodcl", "",
         f"|- ( ( x e. ZZ /\\ {OA} e. NN ) -> {XM} e. NN0 )"),
        ("mz", "syl2anc", "xq onq mz0"),
        ("me", "eqcomd", "md"),
        ("ri0", "oveq1", "",
         f"|- ( i = {XM} -> ( i .x. A ) = ( {XM} .x. A ) )"),
        ("ri", "eqeq2d", "ri0", f"|- ( i = {XM} -> ( ( x .x. A ) = "
         f"( i .x. A ) <-> ( x .x. A ) = ( {XM} .x. A ) ) )"),
        ("rx0", "rspcev", "ri", f"|- ( ( {XM} e. NN0 /\\ ( x .x. A ) = "
         f"( {XM} .x. A ) ) -> E. i e. NN0 ( x .x. A ) = ( i .x. A ) )"),
        ("rx", "syl2anc", "mz me rx0"),
        ("el0", "cycsubmel", "b t f c", "|- ( ( x .x. A ) e. C <-> "
         "E. i e. NN0 ( x .x. A ) = ( i .x. A ) )"),
        ("el", "sylibr", "rx el0"),
        ("al", "ralrimiva", "el",
         f"|- ( {PO} -> A. x e. ZZ ( x .x. A ) e. C )"),
        ("rm0", "rnmptss", "zf",
         f"|- ( A. x e. ZZ ( x .x. A ) e. C -> ran {ZM} C_ C )"),
        ("rm", "syl", "al rm0"),
        ("s2", "eqsstrd", "cs rm"),
        ("qed", "eqssd", "s1 s2"),
    ],
)

PFA = "( G e. Grp /\\ B e. Fin /\\ A e. B )"
OG = "( od ` G )"
ficycsubm = dict(
    label="ficycsubm", lean="powers__eq__zpowers", module=OOE,
    text="In a finite group, the submonoid of nonnegative multiples of an "
    "element is the subgroup it generates.  Compare ~ odcycsubm .",
    hyps=[HB, HT, HF, HC, HK],
    concl=f"|- ( {PFA} -> C = {KA} )",
    dvlines=dvs(("x",), ("A", "B", "C", "F", "G", "K", ".x.")),
    steps=[
        ("g", "simp1", "", f"|- ( {PFA} -> G e. Grp )"),
        ("a", "simp3", "", f"|- ( {PFA} -> A e. B )"),
        eqid("oo", OG),
        ("n0", "odcl2", "b oo", f"|- ( {PFA} -> ( {OG} ` A ) e. NN )"),
        ("c0", "odcycsubm", "b t f c oo k", "|- ( ( G e. Grp /\\ A e. B /\\ "
         f"( {OG} ` A ) e. NN ) -> C = {KA} )"),
        ("qed", "syl3anc", "g a n0 c0"),
    ],
)

PC = "( G e. CycGrp /\\ B e. Fin )"
Q1 = f"( {PC} /\\ x e. B )"
Q2 = f"( {Q1} /\\ y e. B )"
Q3 = f"( {Q2} /\\ n e. ZZ )"
OX = f"( {OG} ` x )"
NM = f"( n mod {OX} )"
EZ = "E. n e. ZZ y = ( n .x. x )"
EN = "E. i e. NN0 y = ( i .x. x )"
cygmndgen = dict(
    label="cygmndgen", lean="IsCyclic.exists__monoid__generator", module=CS,
    text="A finite cyclic group has an element of which every element is "
    "a nonnegative multiple.  Compare ~ iscyg3 .",
    hyps=[HB, HT],
    concl=f"|- ( {PC} -> E. x e. B A. y e. B {EN} )",
    dvlines=dvs(("i", "n", "x", "y"), ("B", "G", ".x."))
    + ["$d i n x y $."],
    steps=[
        ("c", "simpl", "", f"|- ( {PC} -> G e. CycGrp )"),
        ("g0", "cyggrp", "", "|- ( G e. CycGrp -> G e. Grp )"),
        ("g", "syl", "c g0"),
        ("bf", "simpr", "", f"|- ( {PC} -> B e. Fin )"),
        eqid("oo", OG),
        ("ox0", "odcl2", "b oo",
         f"|- ( ( G e. Grp /\\ B e. Fin /\\ x e. B ) -> {OX} e. NN )"),
        ("g1", "adantr", "g", f"|- ( {Q1} -> G e. Grp )"),
        ("bf1", "adantr", "bf", f"|- ( {Q1} -> B e. Fin )"),
        ("x1", "simpr", "", f"|- ( {Q1} -> x e. B )"),
        ("ox1", "syl3anc", "g1 bf1 x1 ox0"),
        *lift("g3", "g1", [Q2, Q3], "G e. Grp"),
        *lift("x3", "x1", [Q2, Q3], "x e. B"),
        *lift("ox3", "ox1", [Q2, Q3], f"{OX} e. NN"),
        ("n3", "simpr", "", f"|- ( {Q3} -> n e. ZZ )"),
        eqid("zg", ZG),
        ("md0", "odmod", "b oo t zg", "|- ( ( ( G e. Grp /\\ x e. B /\\ "
         f"n e. ZZ ) /\\ {OX} e. NN ) -> ( {NM} .x. x ) = ( n .x. x ) )"),
        ("gx3", "3jca", "g3 x3 n3",
         f"|- ( {Q3} -> ( G e. Grp /\\ x e. B /\\ n e. ZZ ) )"),
        ("md", "syl2anc", "gx3 ox3 md0"),
        ("mz0", "zmodcl", "",
         f"|- ( ( n e. ZZ /\\ {OX} e. NN ) -> {NM} e. NN0 )"),
        ("mz", "syl2anc", "n3 ox3 mz0"),
        ("ye", "eqeq2d", "md", f"|- ( {Q3} -> ( y = ( {NM} .x. x ) <-> "
         "y = ( n .x. x ) ) )"),
        ("yi", "biimprd", "ye"),
        ("ri0", "oveq1", "",
         f"|- ( i = {NM} -> ( i .x. x ) = ( {NM} .x. x ) )"),
        ("ri", "eqeq2d", "ri0", f"|- ( i = {NM} -> ( y = ( i .x. x ) <-> "
         f"y = ( {NM} .x. x ) ) )"),
        ("rx0", "rspcev", "ri", f"|- ( ( {NM} e. NN0 /\\ y = ( {NM} .x. x ) "
         f") -> {EN} )"),
        ("rx1", "ex", "rx0"),
        ("rx2", "syl", "mz rx1"),
        ("rx", "syld", "yi rx2"),
        ("r2", "rexlimdva", "rx", f"|- ( {Q2} -> ( {EZ} -> {EN} ) )"),
        ("r1", "ralimdva", "r2",
         f"|- ( {Q1} -> ( A. y e. B {EZ} -> A. y e. B {EN} ) )"),
        ("r0", "reximdva", "r1", f"|- ( {PC} -> ( E. x e. B A. y e. B {EZ} "
         f"-> E. x e. B A. y e. B {EN} ) )"),
        ("cy", "iscyg3", "b t", "|- ( G e. CycGrp <-> ( G e. Grp /\\ "
         f"E. x e. B A. y e. B {EZ} ) )"),
        ("cy1", "biimpi", "cy"),
        ("cy2", "syl", "c cy1"),
        ("cy3", "simprd", "cy2"),
        ("qed", "mpd", "cy3 r0"),
    ],
)

PX = "( G e. Grp /\\ B e. Fin /\\ X e. B )"
AN0 = "A. y e. B E. n e. NN0 y = ( n .x. X )"
AZ = "A. y e. B E. n e. ZZ y = ( n .x. X )"
CN = f"( {PX} /\\ {AN0} )"
EEX = "{ x e. B | ran ( n e. ZZ |-> ( n .x. x ) ) = B }"
cygnn0genod = dict(
    label="cygnn0genod", lean="orderOf__eq__card__of__forall__mem__powers",
    module=CS,
    text="In a finite group, an element of which every element is a "
    "nonnegative multiple has the order of the group.  Compare "
    "~ cyggenod .",
    hyps=[HB, HT, HO],
    concl=f"|- ( {CN} -> ( O ` X ) = ( # ` B ) )",
    dvlines=dvs(("n", "x", "y"), ("B", "G", "O", "X", ".x."))
    + ["$d n x y $."],
    steps=[
        ("g", "simpl1", "", f"|- ( {CN} -> G e. Grp )"),
        ("bf", "simpl2", "", f"|- ( {CN} -> B e. Fin )"),
        ("x", "simpl3", "", f"|- ( {CN} -> X e. B )"),
        ("al", "simpr", "", f"|- ( {CN} -> {AN0} )"),
        ("nz", "nn0ssz", "", "|- NN0 C_ ZZ"),
        ("sr0", "ssrexv", "", "|- ( NN0 C_ ZZ -> ( E. n e. NN0 y = "
         "( n .x. X ) -> E. n e. ZZ y = ( n .x. X ) ) )"),
        ("sr", "ax-mp", "nz sr0"),
        ("sr1", "ralimi", "sr", f"|- ( {AN0} -> {AZ} )"),
        ("az", "syl", "al sr1"),
        eqid("ee", EEX),
        ("ig0", "iscyggen2", "b t ee", f"|- ( G e. Grp -> ( X e. {EEX} <-> "
         f"( X e. B /\\ {AZ} ) ) )"),
        ("ig", "syl", "g ig0"),
        ("xe", "mpbir2and", "x az ig"),
        ("cg0", "cyggenod", "b t ee o", "|- ( ( G e. Grp /\\ B e. Fin ) -> "
         f"( X e. {EEX} <-> ( X e. B /\\ ( O ` X ) = ( # ` B ) ) ) )"),
        ("cg", "syl2anc", "g bf cg0"),
        ("cg2", "mpbid", "xe cg"),
        ("qed", "simprd", "cg2"),
    ],
)

EEY = f"{{ y e. B | ran ( n e. ZZ |-> ( n {TG} y ) ) = B }}"
IFB = "if ( B e. Fin , ( # ` B ) , 0 )"
cygodex = dict(
    label="cygodex", lean="IsCyclic.exists__ofOrder__eq__natCard", module=CS,
    text="A cyclic group has an element whose order is the order of the "
    "group, or zero if the group is infinite.  Compare ~ cyggenod2 .",
    hyps=[HB, HO],
    concl=f"|- ( G e. CycGrp -> E. x e. B ( O ` x ) = {IFB} )",
    dvlines=dvs(("n", "x", "y"), ("B", "G", "O")) + ["$d n x y $."],
    steps=[
        eqid("t", TG),
        eqid("ee", EEY),
        ("c2", "iscyg2", "b t ee",
         f"|- ( G e. CycGrp <-> ( G e. Grp /\\ {EEY} =/= (/) ) )"),
        ("c3", "biimpi", "c2"),
        ("g", "simpld", "c3"),
        ("ne", "simprd", "c3"),
        ("od0", "cyggenod2", "b t ee o", f"|- ( ( G e. Grp /\\ x e. {EEY} ) "
         f"-> ( O ` x ) = {IFB} )"),
        ("od1", "ralrimiva", "od0",
         f"|- ( G e. Grp -> A. x e. {EEY} ( O ` x ) = {IFB} )"),
        ("od", "syl", "g od1"),
        ("rz0", "r19.2z", "", f"|- ( ( {EEY} =/= (/) /\\ A. x e. {EEY} "
         f"( O ` x ) = {IFB} ) -> E. x e. {EEY} ( O ` x ) = {IFB} )"),
        ("rz", "syl2anc", "ne od rz0"),
        ("ss", "ssrab2", "", f"|- {EEY} C_ B"),
        ("sx0", "ssrexv", "", f"|- ( {EEY} C_ B -> ( E. x e. {EEY} "
         f"( O ` x ) = {IFB} -> E. x e. B ( O ` x ) = {IFB} ) )"),
        ("sx", "ax-mp", "ss sx0"),
        ("qed", "syl", "rz sx"),
    ],
)

CM = f"( {PC} /\\ ( N e. NN /\\ N < ( # ` B ) ) )"
GE = "( gEx ` G )"
cygmulgne0 = dict(
    label="cygmulgne0", lean="exists__pow__ne__one__of__isCyclic", module=CS,
    text="In a finite cyclic group, for every positive integer less than "
    "the order of the group some multiple is not the identity.  Compare "
    "~ gexmin .",
    hyps=[HB, HT, HZ],
    concl=f"|- ( {CM} -> E. x e. B ( N .x. x ) =/= .0. )",
    dvlines=dvs(("x",), ("B", "G", "N", ".0.", ".x.")),
    steps=[
        ("c", "simpll", "", f"|- ( {CM} -> G e. CycGrp )"),
        ("f", "simplr", "", f"|- ( {CM} -> B e. Fin )"),
        ("n", "simprl", "", f"|- ( {CM} -> N e. NN )"),
        ("lt", "simprr", "", f"|- ( {CM} -> N < ( # ` B ) )"),
        eqid("ge", GE),
        ("ce0", "cyggex", "b ge", f"|- ( {PC} -> {GE} = ( # ` B ) )"),
        ("ce", "syl2anc", "c f ce0"),
        ("lt2", "breqtrrd", "lt ce", f"|- ( {CM} -> N < {GE} )"),
        ("gm0", "gexmin", "b ge t z", f"|- ( ( G e. CycGrp /\\ N e. NN /\\ "
         f"N < {GE} ) -> E. x e. B ( N .x. x ) =/= .0. )"),
        ("qed", "syl3anc", "c n lt2 gm0"),
    ],
)

PG = "( G e. Grp /\\ B e. Fin )"
QB = f"( {PG} /\\ x e. B )"
OXB = "( O ` x )"
HBB = "( # ` B )"
iscygodleb = dict(
    label="iscygodleb", lean="isCyclic__iff__exists__natCard__le__orderOf",
    module=CS,
    text="A finite group is cyclic iff some element has order at least the "
    "order of the group.  Compare ~ iscygod and ~ iscygodle .",
    hyps=[HB, HO],
    concl=f"|- ( {PG} -> ( G e. CycGrp <-> E. x e. B {HBB} <_ {OXB} ) )",
    dvlines=dvs(("x",), ("B", "G", "O")),
    steps=[
        ("cy", "iscygod", "b o", f"|- ( {PG} -> ( G e. CycGrp <-> "
         f"E. x e. B {OXB} = {HBB} ) )"),
        ("g", "simpll", "", f"|- ( {QB} -> G e. Grp )"),
        ("f", "simplr", "", f"|- ( {QB} -> B e. Fin )"),
        ("x", "simpr", "", f"|- ( {QB} -> x e. B )"),
        ("le0", "odlehash", "b o", "|- ( ( G e. Grp /\\ B e. Fin /\\ "
         f"x e. B ) -> {OXB} <_ {HBB} )"),
        ("le", "syl3anc", "g f x le0"),
        ("on0", "odcl2", "b o", "|- ( ( G e. Grp /\\ B e. Fin /\\ "
         f"x e. B ) -> {OXB} e. NN )"),
        ("on", "syl3anc", "g f x on0"),
        ("or", "nnred", "on"),
        ("hr0", "hashcl", "", f"|- ( B e. Fin -> {HBB} e. NN0 )"),
        ("hn", "syl", "f hr0"),
        ("hr", "nn0red", "hn"),
        ("tr0", "letri3", "", f"|- ( ( {OXB} e. RR /\\ {HBB} e. RR ) -> "
         f"( {OXB} = {HBB} <-> ( {OXB} <_ {HBB} /\\ {HBB} <_ {OXB} ) ) )"),
        ("tr", "syl2anc", "or hr tr0"),
        ("ba", "biantrurd", "le", f"|- ( {QB} -> ( {HBB} <_ {OXB} <-> "
         f"( {OXB} <_ {HBB} /\\ {HBB} <_ {OXB} ) ) )"),
        ("bb", "bitr4d", "tr ba"),
        ("rb", "rexbidva", "bb"),
        ("qed", "bitrd", "cy rb"),
    ],
)

S0 = "{ .0. }"
zsubgcyg = dict(
    label="0subgcyg", lean="Bot.isCyclic", module=CS,
    text="The trivial subgroup is cyclic.  Compare ~ 0cyg .",
    hyps=[HZ, ("h", "|- H = ( G |`s { .0. } )")],
    concl="|- ( G e. Grp -> H e. CycGrp )",
    steps=[
        ("s0", "0subg", "z", f"|- ( G e. Grp -> {S0} e. ( SubGrp ` G ) )"),
        ("hg0", "subggrp", "h", f"|- ( {S0} e. ( SubGrp ` G ) -> H e. Grp )"),
        ("hg", "syl", "s0 hg0"),
        ("sb0", "subgbas", "h",
         f"|- ( {S0} e. ( SubGrp ` G ) -> {S0} = ( Base ` H ) )"),
        ("sb", "syl", "s0 sb0"),
        ("zv", "fvexi", "z", "|- .0. e. _V"),
        ("en0", "ensn1g", "", f"|- ( .0. e. _V -> {S0} ~~ 1o )"),
        ("en1", "ax-mp", "zv en0"),
        ("en2", "a1i", "en1", f"|- ( G e. Grp -> {S0} ~~ 1o )"),
        ("en", "eqbrtrrd", "sb en2"),
        eqid("bh", "( Base ` H )"),
        ("cy0", "0cyg", "bh",
         "|- ( ( H e. Grp /\\ ( Base ` H ) ~~ 1o ) -> H e. CycGrp )"),
        ("qed", "syl2anc", "hg en cy0"),
    ],
)

CH = "( ( G e. Grp /\\ A e. X ) /\\ ( N e. NN /\\ ( N .x. A ) = .0. ) )"
odhashle = dict(
    label="odhashle", lean="card__zpowers__le", module=OOE,
    text="The subgroup generated by an element has at most as many "
    "elements as any positive integer whose multiple of the element is the "
    "identity.  Compare ~ odhash2 .",
    hyps=[HX, HO, HT, HZ, HK],
    concl=f"|- ( {CH} -> ( # ` {KA} ) <_ N )",
    steps=[
        ("g", "simpll", "", f"|- ( {CH} -> G e. Grp )"),
        ("a", "simplr", "", f"|- ( {CH} -> A e. X )"),
        ("n", "simprl", "", f"|- ( {CH} -> N e. NN )"),
        ("e", "simprr", "", f"|- ( {CH} -> ( N .x. A ) = .0. )"),
        ("nz", "nnzd", "n"),
        ("n0", "nnne0d", "n"),
        ("on0", "odnncl", "b o t z", "|- ( ( ( G e. Grp /\\ A e. X /\\ "
         "N e. ZZ ) /\\ ( N =/= 0 /\\ ( N .x. A ) = .0. ) ) -> "
         f"{OA} e. NN )"),
        ("g3", "3jca", "g a nz"),
        ("ne", "jca", "n0 e"),
        ("on", "syl2anc", "g3 ne on0"),
        ("hs0", "odhash2", "b o k", "|- ( ( G e. Grp /\\ A e. X /\\ "
         f"{OA} e. NN ) -> ( # ` {KA} ) = {OA} )"),
        ("hs", "syl3anc", "g a on hs0"),
        ("le0", "odle", "b o t z", "|- ( ( A e. X /\\ N e. NN /\\ "
         f"( N .x. A ) = .0. ) -> {OA} <_ N )"),
        ("le", "syl3anc", "a n e le0"),
        ("qed", "eqbrtrd", "hs le"),
    ],
)

ALL = [
    gexnn, gexle, submgexid, gexlcmfdvds, gexlcmf, gexsup, mulgmodhash,
    odcycsubm, ficycsubm, cygmndgen, cygnn0genod, cygodex, cygmulgne0,
    iscygodleb, zsubgcyg, odhashle,
]
