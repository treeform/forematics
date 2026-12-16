"""Spans of pairs changed by a multiple of the other element, from Mathlib."""
AUTHOR = "opus"
SPAN = "Mathlib.RingTheory.Ideal.Span"
HYPS = {
    "k": "|- K = ( RSpan ` R )",
    "b": "|- B = ( Base ` R )",
    "p": "|- .+ = ( +g ` R )",
    "t": "|- .x. = ( .r ` R )",
    "m": "|- .- = ( -g ` R )",
    "n": "|- N = ( invg ` R )",
    "r": "|- ( ph -> R e. Ring )",
    "c": "|- ( ph -> R e. CRing )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "z": "|- ( ph -> Z e. B )",
    "g": "|- ( ph -> G C_ B )",
}
LM = "( ringLMod ` R )"
BR = "( Base ` R )"
LI = "( LIdeal ` R )"
MI = "( -g ` R )"


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def kp(a, b):
    """Returns the span of a pair."""
    return f"( K ` {{ {a} , {b} }} )"


A = "( X .+ ( Z .x. Y ) )"
J = kp("X", "Y")
J2 = kp(A, "Y")
rspprmul1 = dict(
    label="rspprmul1", lean="Ideal.span__pair__add__mul__right",
    module=SPAN,
    text="Adding a left multiple of the second element of a pair to the "
    "first does not change the span.  Mathlib states this for commutative "
    "rings; with left ideals it holds in every ring.  Compare ~ rspprabs3 .",
    hyps=hyps("k b p t r x y z"),
    concl=f"|- ( ph -> {J2} = {J} )",
    steps=[
        eqid("ue", LI),
        ("xy", "prssd", "x y", "|- ( ph -> { X , Y } C_ B )"),
        ("sidi", "rspssid", "k b",
         f"|- ( ( R e. Ring /\\ {{ X , Y }} C_ B ) -> {{ X , Y }} C_ {J} )"),
        ("sid", "syl2anc", "r xy sidi"),
        ("xpi", "prid1g", "", "|- ( X e. B -> X e. { X , Y } )"),
        ("xp", "syl", "x xpi"),
        ("xj", "sseldd", "sid xp"),
        ("ypi", "prid2g", "", "|- ( Y e. B -> Y e. { X , Y } )"),
        ("yp", "syl", "y ypi"),
        ("yj", "sseldd", "sid yp"),
        ("jci", "rspcl", "k b ue",
         f"|- ( ( R e. Ring /\\ {{ X , Y }} C_ B ) -> {J} e. {LI} )"),
        ("jc", "syl2anc", "r xy jci"),
        ("zyi", "lidlmcl", "ue b t",
         f"|- ( ( ( R e. Ring /\\ {J} e. {LI} ) /\\ "
         f"( Z e. B /\\ Y e. {J} ) ) -> ( Z .x. Y ) e. {J} )"),
        ("zy", "syl22anc", "r jc z yj zyi"),
        ("aji", "lidlacl", "ue p",
         f"|- ( ( ( R e. Ring /\\ {J} e. {LI} ) /\\ "
         f"( X e. {J} /\\ ( Z .x. Y ) e. {J} ) ) -> {A} e. {J} )"),
        ("aj", "syl22anc", "r jc xj zy aji"),
        ("s1", "prssd", "aj yj"),
        ("l1i", "rspssp", "k ue",
         f"|- ( ( R e. Ring /\\ {J} e. {LI} /\\ {{ {A} , Y }} C_ {J} ) -> "
         f"{J2} C_ {J} )"),
        ("l1", "syl3anc", "r jc s1 l1i"),
        ("zbi", "ringcl", "b t",
         "|- ( ( R e. Ring /\\ Z e. B /\\ Y e. B ) -> ( Z .x. Y ) e. B )"),
        ("zb", "syl3anc", "r z y zbi"),
        ("abi", "ringacl", "b p",
         f"|- ( ( R e. Ring /\\ X e. B /\\ ( Z .x. Y ) e. B ) -> {A} e. B )"),
        ("ab", "syl3anc", "r x zb abi"),
        ("ay", "prssd", "ab y"),
        ("sd2i", "rspssid", "k b",
         f"|- ( ( R e. Ring /\\ {{ {A} , Y }} C_ B ) -> "
         f"{{ {A} , Y }} C_ {J2} )"),
        ("sd2", "syl2anc", "r ay sd2i"),
        ("api", "prid1g", "", f"|- ( {A} e. B -> {A} e. {{ {A} , Y }} )"),
        ("ap", "syl", "ab api"),
        ("aj2", "sseldd", "sd2 ap"),
        ("yp2i", "prid2g", "", f"|- ( Y e. B -> Y e. {{ {A} , Y }} )"),
        ("yp2", "syl", "y yp2i"),
        ("yj2", "sseldd", "sd2 yp2"),
        ("jc2i", "rspcl", "k b ue",
         f"|- ( ( R e. Ring /\\ {{ {A} , Y }} C_ B ) -> {J2} e. {LI} )"),
        ("jc2", "syl2anc", "r ay jc2i"),
        ("zy2i", "lidlmcl", "ue b t",
         f"|- ( ( ( R e. Ring /\\ {J2} e. {LI} ) /\\ "
         f"( Z e. B /\\ Y e. {J2} ) ) -> ( Z .x. Y ) e. {J2} )"),
        ("zy2", "syl22anc", "r jc2 z yj2 zy2i"),
        eqid("me", MI),
        ("sbi", "lidlsubcl", "ue me",
         f"|- ( ( ( R e. Ring /\\ {J2} e. {LI} ) /\\ "
         f"( {A} e. {J2} /\\ ( Z .x. Y ) e. {J2} ) ) -> "
         f"( {A} {MI} ( Z .x. Y ) ) e. {J2} )"),
        ("sb", "syl22anc", "r jc2 aj2 zy2 sbi"),
        ("gri", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("gr", "syl", "r gri"),
        ("pci", "grppncan", "b p me",
         "|- ( ( R e. Grp /\\ X e. B /\\ ( Z .x. Y ) e. B ) -> "
         f"( {A} {MI} ( Z .x. Y ) ) = X )"),
        ("pc", "syl3anc", "gr x zb pci"),
        ("xj2", "eqeltrrd", "pc sb"),
        ("s2", "prssd", "xj2 yj2"),
        ("l2i", "rspssp", "k ue",
         f"|- ( ( R e. Ring /\\ {J2} e. {LI} /\\ {{ X , Y }} C_ {J2} ) -> "
         f"{J} C_ {J2} )"),
        ("l2", "syl3anc", "r jc2 s2 l2i"),
        ("qed", "eqssd", "l1 l2"),
    ],
)


def swap(label, lean, text, base, hs, new):
    """Returns a theorem about ` { X , new } ` from one about ` { new , X } `
    with ` X ` and ` Y ` exchanged."""
    args = " ".join(("y" if h == "x" else "x" if h == "y" else h)
                    for h in hs.split())
    return dict(
        label=label, lean=lean, module=SPAN, text=text, hyps=hyps(hs),
        concl=f"|- ( ph -> {kp('X', new)} = {J} )",
        steps=[
            ("p1", "prcom", "", f"|- {{ X , {new} }} = {{ {new} , X }}"),
            ("f1", "fveq2i", "p1",
             f"|- {kp('X', new)} = {kp(new, 'X')}"),
            ("p2", "prcom", "", "|- { X , Y } = { Y , X }"),
            ("f2", "fveq2i", "p2", f"|- {J} = {kp('Y', 'X')}"),
            ("a", base, args,
             f"|- ( ph -> {kp(new, 'X')} = {kp('Y', 'X')} )"),
            ("qed", "3eqtr4g", "a f1 f2"),
        ],
    )


def rewrite(label, lean, text, base, hs, args, old, new, eqsteps, first):
    """Returns a theorem about a pair with ` new ` in place of ` old ` , from
    steps proving ` ( ph -> new = old ) ` (last step ` e ` )."""
    if first:
        pn, po, pre = f"{{ {new} , Y }}", f"{{ {old} , Y }}", "preq1d"
        kn, ko = kp(new, "Y"), kp(old, "Y")
    else:
        pn, po, pre = f"{{ X , {new} }}", f"{{ X , {old} }}", "preq2d"
        kn, ko = kp("X", new), kp("X", old)
    return dict(
        label=label, lean=lean, module=SPAN, text=text, hyps=hyps(hs),
        concl=f"|- ( ph -> {kn} = {J} )",
        steps=eqsteps + [
            ("pr", pre, "e", f"|- ( ph -> {pn} = {po} )"),
            ("f", "fveq2d", "pr", f"|- ( ph -> {kn} = {ko} )"),
            ("a", base, args, f"|- ( ph -> {ko} = {J} )"),
            ("qed", "eqtrd", "f a"),
        ],
    )


B2 = "( Y .+ ( Z .x. X ) )"
rspprmul2 = swap(
    "rspprmul2", "Ideal.span__pair__add__mul__left",
    "Adding a left multiple of the first element of a pair to the second "
    "does not change the span.  Compare ~ rspprmul1 .",
    "rspprmul1", "k b p t r x y z", B2)

A3 = "( ( Z .x. Y ) .+ X )"
rspprmul3 = rewrite(
    "rspprmul3", "Ideal.span__pair__mul__right__add",
    "Adding a left multiple of the second element of a pair to the first, "
    "on the left, does not change the span.  Compare ~ rspprmul1 .",
    "rspprmul1", "k b p t r x y z", "k b p t r x y z", A, A3, [
        ("zbi", "ringcl", "b t",
         "|- ( ( R e. Ring /\\ Z e. B /\\ Y e. B ) -> ( Z .x. Y ) e. B )"),
        ("zb", "syl3anc", "r z y zbi"),
        ("ci", "ringcom", "b p",
         f"|- ( ( R e. Ring /\\ ( Z .x. Y ) e. B /\\ X e. B ) -> "
         f"{A3} = {A} )"),
        ("e", "syl3anc", "r zb x ci"),
    ], True)

B4 = "( ( Z .x. X ) .+ Y )"
rspprmul4 = swap(
    "rspprmul4", "Ideal.span__pair__mul__left__add",
    "Adding a left multiple of the first element of a pair to the second, "
    "on the left, does not change the span.  Compare ~ rspprmul3 .",
    "rspprmul3", "k b p t r x y z", B4)


def comm(a, b):
    """Returns steps proving ` ( ph -> ( a .x. b ) = ( b .x. a ) ) ` and
    ` ( ph -> R e. Ring ) ` in a commutative ring."""
    return [
        ("ri", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("r", "syl", "c ri"),
        ("cmi", "crngcom", "b t",
         f"|- ( ( R e. CRing /\\ {a} e. B /\\ {b} e. B ) -> "
         f"( {a} .x. {b} ) = ( {b} .x. {a} ) )"),
        ("cm", "syl3anc", f"c {a.lower()} {b.lower()} cmi"),
    ]


rspprmulc1 = rewrite(
    "rspprmulc1", "Ideal.span__pair__add__right__mul",
    "In a commutative ring, adding a multiple of the second element of a "
    "pair to the first does not change the span.",
    "rspprmul1", "k b p t c x y z", "k b p t r x y z", A,
    "( X .+ ( Y .x. Z ) )", comm("Y", "Z") + [
        ("e", "oveq2d", "cm",
         "|- ( ph -> ( X .+ ( Y .x. Z ) ) = ( X .+ ( Z .x. Y ) ) )"),
    ], True)

rspprmulc2 = rewrite(
    "rspprmulc2", "Ideal.span__pair__add__left__mul",
    "In a commutative ring, adding a multiple of the first element of a "
    "pair to the second does not change the span.",
    "rspprmul2", "k b p t c x y z", "k b p t r x y z", B2,
    "( Y .+ ( X .x. Z ) )", comm("X", "Z") + [
        ("e", "oveq2d", "cm",
         "|- ( ph -> ( Y .+ ( X .x. Z ) ) = ( Y .+ ( Z .x. X ) ) )"),
    ], False)

rspprmulc3 = rewrite(
    "rspprmulc3", "Ideal.span__pair__right__mul__add",
    "In a commutative ring, adding a multiple of the second element of a "
    "pair to the first, on the left, does not change the span.",
    "rspprmul3", "k b p t c x y z", "k b p t r x y z", A3,
    "( ( Y .x. Z ) .+ X )", comm("Y", "Z") + [
        ("e", "oveq1d", "cm",
         "|- ( ph -> ( ( Y .x. Z ) .+ X ) = ( ( Z .x. Y ) .+ X ) )"),
    ], True)

rspprmulc4 = rewrite(
    "rspprmulc4", "Ideal.span__pair__left__mul__add",
    "In a commutative ring, adding a multiple of the first element of a "
    "pair to the second, on the left, does not change the span.",
    "rspprmul4", "k b p t c x y z", "k b p t r x y z", B4,
    "( ( X .x. Z ) .+ Y )", comm("X", "Z") + [
        ("e", "oveq1d", "cm",
         "|- ( ph -> ( ( X .x. Z ) .+ Y ) = ( ( Z .x. X ) .+ Y ) )"),
    ], False)


def negmul(u, v):
    """Returns steps proving ` ( ph -> ( u .- ( Z .x. v ) ) = ( u .+ ( ( N `
    Z ) .x. v ) ) ) ` and ` ( ph -> ( N ` Z ) e. B ) ` ."""
    lo, vo = u.lower(), v.lower()
    return [
        ("gri", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("gr", "syl", "r gri"),
        ("nzi", "grpinvcl", "b n",
         "|- ( ( R e. Grp /\\ Z e. B ) -> ( N ` Z ) e. B )"),
        ("nz", "syl2anc", "gr z nzi"),
        ("zvi", "ringcl", "b t",
         f"|- ( ( R e. Ring /\\ Z e. B /\\ {v} e. B ) -> "
         f"( Z .x. {v} ) e. B )"),
        ("zv", "syl3anc", f"r z {vo} zvi"),
        ("svi", "grpsubval", "b p n m",
         f"|- ( ( {u} e. B /\\ ( Z .x. {v} ) e. B ) -> "
         f"( {u} .- ( Z .x. {v} ) ) = ( {u} .+ ( N ` ( Z .x. {v} ) ) ) )"),
        ("sv", "syl2anc", f"{lo} zv svi"),
        ("mn", "ringmneg1", f"b t n r z {vo}",
         f"|- ( ph -> ( ( N ` Z ) .x. {v} ) = ( N ` ( Z .x. {v} ) ) )"),
        ("mn2", "oveq2d", "mn",
         f"|- ( ph -> ( {u} .+ ( ( N ` Z ) .x. {v} ) ) = "
         f"( {u} .+ ( N ` ( Z .x. {v} ) ) ) )"),
        ("e", "eqtr4d", "sv mn2"),
    ]


rspprmsub1 = rewrite(
    "rspprmsub1", "Ideal.span__pair__sub__mul__right",
    "Subtracting a left multiple of the second element of a pair from the "
    "first does not change the span.  Compare ~ rspprmul1 .",
    "rspprmul1", "k b p t m n r x y z", "k b p t r x y nz",
    "( X .+ ( ( N ` Z ) .x. Y ) )", "( X .- ( Z .x. Y ) )",
    negmul("X", "Y"), True)

rspprmsub2 = swap(
    "rspprmsub2", "Ideal.span__pair__sub__mul__left",
    "Subtracting a left multiple of the first element of a pair from the "
    "second does not change the span.  Compare ~ rspprmsub1 .",
    "rspprmsub1", "k b p t m n r x y z", "( Y .- ( Z .x. X ) )")

rspprmsubc1 = rewrite(
    "rspprmsubc1", "Ideal.span__pair__sub__right__mul",
    "In a commutative ring, subtracting a multiple of the second element "
    "of a pair from the first does not change the span.",
    "rspprmsub1", "k b p t m n c x y z", "k b p t m n r x y z",
    "( X .- ( Z .x. Y ) )", "( X .- ( Y .x. Z ) )", comm("Y", "Z") + [
        ("e", "oveq2d", "cm",
         "|- ( ph -> ( X .- ( Y .x. Z ) ) = ( X .- ( Z .x. Y ) ) )"),
    ], True)

rspprmsubc2 = rewrite(
    "rspprmsubc2", "Ideal.span__pair__sub__left__mul",
    "In a commutative ring, subtracting a multiple of the first element "
    "of a pair from the second does not change the span.",
    "rspprmsub2", "k b p t m n c x y z", "k b p t m n r x y z",
    "( Y .- ( Z .x. X ) )", "( Y .- ( X .x. Z ) )", comm("X", "Z") + [
        ("e", "oveq2d", "cm",
         "|- ( ph -> ( Y .- ( X .x. Z ) ) = ( Y .- ( Z .x. X ) ) )"),
    ], False)

NX = "( N ` X )"
KN = f"( K ` ( {{ {NX} }} u. G ) )"
KX = "( K ` ( { X } u. G ) )"
rspunneg = dict(
    label="rspunneg", lean="Ideal.span__insert__neg", module=SPAN,
    text="Negating an element added to a set does not change the span.  "
    "Compare ~ rspsnneg and ~ rspprneg .",
    hyps=hyps("k b n r x g"),
    concl=f"|- ( ph -> {KN} = {KX} )",
    steps=[
        ("rb", "rlmbas", "", f"|- {BR} = ( Base ` {LM} )"),
        ("v", "eqtri", "b rb"),
        ("rv", "rspval", "", f"|- ( RSpan ` R ) = ( LSpan ` {LM} )"),
        ("kk", "eqtri", "k rv"),
        ("lm", "rlmlmod", "", f"|- ( R e. Ring -> {LM} e. LMod )"),
        ("w", "syl", "r lm"),
        ("gri", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("gr", "syl", "r gri"),
        ("nxi", "grpinvcl", "b n",
         f"|- ( ( R e. Grp /\\ X e. B ) -> {NX} e. B )"),
        ("nx", "syl2anc", "gr x nxi"),
        ("snx", "snssd", "nx", f"|- ( ph -> {{ {NX} }} C_ B )"),
        ("sx", "snssd", "x", "|- ( ph -> { X } C_ B )"),
        ("u1i", "lspun", "v kk",
         f"|- ( ( {LM} e. LMod /\\ {{ {NX} }} C_ B /\\ G C_ B ) -> "
         f"{KN} = ( K ` ( ( K ` {{ {NX} }} ) u. ( K ` G ) ) ) )"),
        ("u1", "syl3anc", "w snx g u1i"),
        ("u2i", "lspun", "v kk",
         f"|- ( ( {LM} e. LMod /\\ {{ X }} C_ B /\\ G C_ B ) -> "
         f"{KX} = ( K ` ( ( K ` {{ X }} ) u. ( K ` G ) ) ) )"),
        ("u2", "syl3anc", "w sx g u2i"),
        ("ngi", "rspsnneg", "k b n",
         f"|- ( ( R e. Ring /\\ X e. B ) -> ( K ` {{ {NX} }} ) = "
         "( K ` { X } ) )"),
        ("ng", "syl2anc", "r x ngi"),
        ("e1", "uneq1d", "ng",
         f"|- ( ph -> ( ( K ` {{ {NX} }} ) u. ( K ` G ) ) = "
         "( ( K ` { X } ) u. ( K ` G ) ) )"),
        ("e2", "fveq2d", "e1",
         f"|- ( ph -> ( K ` ( ( K ` {{ {NX} }} ) u. ( K ` G ) ) ) = "
         "( K ` ( ( K ` { X } ) u. ( K ` G ) ) ) )"),
        ("e3", "eqtrd", "u1 e2"),
        ("qed", "eqtr4d", "e3 u2"),
    ],
)

ALL = [rspprmul1, rspprmul2, rspprmul3, rspprmul4, rspprmulc1, rspprmulc2,
       rspprmulc3, rspprmulc4, rspprmsub1, rspprmsub2, rspprmsubc1,
       rspprmsubc2, rspunneg]
