"""Monoid, commutative monoid and semigroup identities from Mathlib."""
AUTHOR = "opus"
GBASIC = "Mathlib.Algebra.Group.Basic"
GMON = "Mathlib.Algebra.Group.Monoid"
HB = "|- B = ( Base ` G )"
HP = "|- .+ = ( +g ` G )"
HZ = "|- .0. = ( 0g ` G )"
HT = "|- .x. = ( .g ` G )"
NAMES = {"b": HB, "p": HP, "o": HZ, "t": HT}

C3 = "( G e. CMnd /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"
C4 = "( G e. CMnd /\\ ( X e. B /\\ Y e. B ) /\\ ( Z e. B /\\ W e. B ) )"
M3 = "( G e. Mnd /\\ X e. B /\\ Y e. B )"
S3 = "( G e. Smgrp /\\ X e. B /\\ Y e. B )"
MN = "( G e. Mnd /\\ N e. NN0 /\\ X e. B )"
MP = "( G e. Mnd /\\ N e. NN /\\ X e. B )"
M2 = "( G e. Mnd /\\ X e. B )"
MQ = "( G e. Mnd /\\ ( M e. NN0 /\\ N e. NN0 /\\ X e. B ) )"
ML = "( G e. Mnd /\\ ( M e. NN0 /\\ N e. NN0 /\\ X e. B ) /\\ M <_ N )"


def add(a, b):
    """Returns the sum of two expressions."""
    return f"( {a} .+ {b} )"


def mul(n, a):
    """Returns a group multiple of an expression."""
    return f"( {n} .x. {a} )"


def thm(label, lean, module, text, hyps, ante, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


C3S = [
    ("c", "simpl", "", f"|- ( {C3} -> G e. CMnd )"),
    ("x", "simpr1", "", f"|- ( {C3} -> X e. B )"),
    ("y", "simpr2", "", f"|- ( {C3} -> Y e. B )"),
    ("z", "simpr3", "", f"|- ( {C3} -> Z e. B )"),
    ("g", "cmnmndd", "c"),
]
YZ = add("Y", "Z")

cmnrot = thm(
    "cmnrot", "mul__rotate", GBASIC,
    "Rotate the terms of a sum of three elements of a commutative monoid.  "
    "Compare ~ cmn32 and ~ cmn12 .",
    "bp", C3, f"{add(add('X', 'Y'), 'Z')} = {add(YZ, 'X')}",
    C3S + [
        ("si", "mndcl", "b p",
         f"|- ( ( G e. Mnd /\\ Y e. B /\\ Z e. B ) -> {YZ} e. B )"),
        ("s", "syl3anc", "g y z si"),
        ("ai", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( X e. B /\\ Y e. B "
         f"/\\ Z e. B ) ) -> {add(add('X', 'Y'), 'Z')} = {add('X', YZ)} )"),
        ("a", "syl13anc", "g x y z ai"),
        ("ci", "cmncom", "b p", f"|- ( ( G e. CMnd /\\ X e. B /\\ {YZ} e. B )"
         f" -> {add('X', YZ)} = {add(YZ, 'X')} )"),
        ("cc", "syl3anc", "c x s ci"),
        ("qed", "eqtrd", "a cc"),
    ],
)

cmnrot2 = thm(
    "cmnrot2", "mul__rotate'", GBASIC,
    "Rotate the terms of a sum of three elements of a commutative monoid, "
    "grouped to the right.  Compare ~ cmnrot .",
    "bp", C3, f"{add('X', YZ)} = {add('Y', add('Z', 'X'))}",
    C3S + [
        ("si", "mndcl", "b p",
         f"|- ( ( G e. Mnd /\\ Y e. B /\\ Z e. B ) -> {YZ} e. B )"),
        ("s", "syl3anc", "g y z si"),
        ("ci", "cmncom", "b p", f"|- ( ( G e. CMnd /\\ X e. B /\\ {YZ} e. B )"
         f" -> {add('X', YZ)} = {add(YZ, 'X')} )"),
        ("cc", "syl3anc", "c x s ci"),
        ("ai", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( Y e. B /\\ Z e. B "
         f"/\\ X e. B ) ) -> {add(YZ, 'X')} = {add('Y', add('Z', 'X'))} )"),
        ("a", "syl13anc", "g y z x ai"),
        ("qed", "eqtrd", "cc a"),
    ],
)

cmn1324 = thm(
    "cmn1324", "mul__mul__mul__comm'", GBASIC,
    "Swap the second and third terms of a sum of four elements of a "
    "commutative monoid, grouped to the left.  Compare ~ cmn4 .",
    "bp", C4, f"{add(add(add('X', 'Y'), 'Z'), 'W')} = "
    f"{add(add(add('X', 'Z'), 'Y'), 'W')}",
    [
        ("c", "simp1", "", f"|- ( {C4} -> G e. CMnd )"),
        ("x", "simp2l", "", f"|- ( {C4} -> X e. B )"),
        ("y", "simp2r", "", f"|- ( {C4} -> Y e. B )"),
        ("z", "simp3l", "", f"|- ( {C4} -> Z e. B )"),
        ("ai", "cmn32", "b p", f"|- ( {C3} -> {add(add('X', 'Y'), 'Z')} = "
         f"{add(add('X', 'Z'), 'Y')} )"),
        ("a", "syl13anc", "c x y z ai"),
        ("qed", "oveq1d", "a", f"|- ( {C4} -> "
         f"{add(add(add('X', 'Y'), 'Z'), 'W')} = "
         f"{add(add(add('X', 'Z'), 'Y'), 'W')} )"),
    ],
)

cmnrinveq = dict(
    label="cmnrinveq", lean="inv__unique", module=GBASIC,
    text="Two right inverses of the same element of a commutative monoid "
    "are equal.  Compare ~ mndlrinv .",
    hyps=[
        ("b", HB), ("p", HP), ("o", HZ),
        ("g", "|- ( ph -> G e. CMnd )"),
        ("x", "|- ( ph -> X e. B )"),
        ("y", "|- ( ph -> Y e. B )"),
        ("z", "|- ( ph -> Z e. B )"),
        ("1", "|- ( ph -> ( X .+ Y ) = .0. )"),
        ("2", "|- ( ph -> ( X .+ Z ) = .0. )"),
    ],
    concl="|- ( ph -> Y = Z )",
    steps=[
        ("m", "cmnmndd", "g"),
        ("lyi", "mndlid", "b p o",
         "|- ( ( G e. Mnd /\\ Y e. B ) -> ( .0. .+ Y ) = Y )"),
        ("ly", "syl2anc", "m y lyi"),
        ("lzi", "mndlid", "b p o",
         "|- ( ( G e. Mnd /\\ Z e. B ) -> ( .0. .+ Z ) = Z )"),
        ("lz", "syl2anc", "m z lzi"),
        ("ci", "cmn32", "b p", "|- ( ( G e. CMnd /\\ ( X e. B /\\ Z e. B "
         "/\\ Y e. B ) ) -> ( ( X .+ Z ) .+ Y ) = ( ( X .+ Y ) .+ Z ) )"),
        ("c", "syl13anc", "g x z y ci"),
        ("e1", "oveq1d", "2",
         "|- ( ph -> ( ( X .+ Z ) .+ Y ) = ( .0. .+ Y ) )"),
        ("e2", "oveq1d", "1",
         "|- ( ph -> ( ( X .+ Y ) .+ Z ) = ( .0. .+ Z ) )"),
        ("t1", "eqtr3d", "e1 c"),
        ("t2", "eqtrd", "t1 e2"),
        ("qed", "3eqtr3d", "t2 ly lz"),
    ],
)

M3S = [
    ("g", "simp1", "", f"|- ( {M3} -> G e. Mnd )"),
    ("x", "simp2", "", f"|- ( {M3} -> X e. B )"),
    ("y", "simp3", "", f"|- ( {M3} -> Y e. B )"),
    ("zi", "mndidcl", "b o", "|- ( G e. Mnd -> .0. e. B )"),
    ("z", "syl", "g zi"),
    ("zzi", "mndlid", "b p o",
     "|- ( ( G e. Mnd /\\ .0. e. B ) -> ( .0. .+ .0. ) = .0. )"),
    ("zz", "syl2anc", "g z zzi"),
]
IX = "if ( ph , X , .0. )"
IY = "if ( ph , Y , .0. )"
JX = "if ( ph , .0. , X )"
JY = "if ( ph , .0. , Y )"

mndifadd = thm(
    "mndifadd", "ite__mul__one", GBASIC,
    "A conditional sum in a monoid, with the identity as the alternative, "
    "is the sum of the conditional terms.",
    "bpo", M3, f"if ( ph , ( X .+ Y ) , .0. ) = {add(IX, IY)}",
    M3S + [
        ("t1", "iftrue", "", f"|- ( ph -> {IX} = X )"),
        ("t2", "iftrue", "", f"|- ( ph -> {IY} = Y )"),
        ("t", "oveq12d", "t1 t2", f"|- ( ph -> {add(IX, IY)} = "
         "( X .+ Y ) )"),
        ("ta", "adantl", "t", f"|- ( ( {M3} /\\ ph ) -> {add(IX, IY)} = "
         "( X .+ Y ) )"),
        ("tb", "eqcomd", "ta"),
        ("f1", "iffalse", "", f"|- ( -. ph -> {IX} = .0. )"),
        ("f2", "iffalse", "", f"|- ( -. ph -> {IY} = .0. )"),
        ("f", "oveq12d", "f1 f2", f"|- ( -. ph -> {add(IX, IY)} = "
         "( .0. .+ .0. ) )"),
        ("fa", "adantl", "f", f"|- ( ( {M3} /\\ -. ph ) -> {add(IX, IY)} = "
         "( .0. .+ .0. ) )"),
        ("zb", "adantr", "zz", f"|- ( ( {M3} /\\ -. ph ) -> "
         "( .0. .+ .0. ) = .0. )"),
        ("fb", "eqtr2d", "fa zb"),
        ("e", "ifeq12da", "tb fb"),
        ("id", "ifid", "", f"|- if ( ph , {add(IX, IY)} , {add(IX, IY)} ) = "
         f"{add(IX, IY)}"),
        ("qed", "eqtrdi", "e id"),
    ],
)

mndifadd2 = thm(
    "mndifadd2", "ite__one__mul", GBASIC,
    "A conditional sum in a monoid, with the identity as the first "
    "alternative, is the sum of the conditional terms.  Compare "
    "~ mndifadd .",
    "bpo", M3, f"if ( ph , .0. , ( X .+ Y ) ) = {add(JX, JY)}",
    M3S + [
        ("t1", "iftrue", "", f"|- ( ph -> {JX} = .0. )"),
        ("t2", "iftrue", "", f"|- ( ph -> {JY} = .0. )"),
        ("t", "oveq12d", "t1 t2", f"|- ( ph -> {add(JX, JY)} = "
         "( .0. .+ .0. ) )"),
        ("ta", "adantl", "t", f"|- ( ( {M3} /\\ ph ) -> {add(JX, JY)} = "
         "( .0. .+ .0. ) )"),
        ("zb", "adantr", "zz", f"|- ( ( {M3} /\\ ph ) -> "
         "( .0. .+ .0. ) = .0. )"),
        ("tb", "eqtr2d", "ta zb"),
        ("f1", "iffalse", "", f"|- ( -. ph -> {JX} = X )"),
        ("f2", "iffalse", "", f"|- ( -. ph -> {JY} = Y )"),
        ("f", "oveq12d", "f1 f2", f"|- ( -. ph -> {add(JX, JY)} = "
         "( X .+ Y ) )"),
        ("fa", "adantl", "f", f"|- ( ( {M3} /\\ -. ph ) -> {add(JX, JY)} = "
         "( X .+ Y ) )"),
        ("fb", "eqcomd", "fa"),
        ("e", "ifeq12da", "tb fb"),
        ("id", "ifid", "", f"|- if ( ph , {add(JX, JY)} , {add(JX, JY)} ) = "
         f"{add(JX, JY)}"),
        ("qed", "eqtrdi", "e id"),
    ],
)

DVX = [f"$d x {v} $." for v in ("B", "G", ".+", ".0.")]

mndlidmpt = thm(
    "mndlidmpt", "one__mul__eq__id", GBASIC,
    "Left addition of the identity of a monoid is the identity function "
    "on its base set.",
    "bpo", "G e. Mnd", "( x e. B |-> ( .0. .+ x ) ) = ( _I |` B )",
    [
        ("li", "mndlid", "b p o",
         "|- ( ( G e. Mnd /\\ x e. B ) -> ( .0. .+ x ) = x )"),
        ("m", "mpteq2dva", "li"),
        ("r", "mptresid", "", "|- ( _I |` B ) = ( x e. B |-> x )"),
        ("qed", "eqtr4di", "m r"),
    ],
    DVX,
)

mndridmpt = thm(
    "mndridmpt", "mul__one__eq__id", GBASIC,
    "Right addition of the identity of a monoid is the identity function "
    "on its base set.",
    "bpo", "G e. Mnd", "( x e. B |-> ( x .+ .0. ) ) = ( _I |` B )",
    [
        ("li", "mndrid", "b p o",
         "|- ( ( G e. Mnd /\\ x e. B ) -> ( x .+ .0. ) = x )"),
        ("m", "mpteq2dva", "li"),
        ("r", "mptresid", "", "|- ( _I |` B ) = ( x e. B |-> x )"),
        ("qed", "eqtr4di", "m r"),
    ],
    DVX,
)

DVXY = ["$d x y $."] + [
    f"$d x y {v} $." for v in ("B", "G", "X", "Y", ".+")
]
S3X = f"( {S3} /\\ x e. B )"
S3S = [
    ("sg", "simpl1", "", f"|- ( {S3X} -> G e. Smgrp )"),
    ("sx", "simpl2", "", f"|- ( {S3X} -> X e. B )"),
    ("sy", "simpl3", "", f"|- ( {S3X} -> Y e. B )"),
    ("sv", "simpr", "", f"|- ( {S3X} -> x e. B )"),
]


def comp(label, lean, text, inner, outer, mid, final, cl, assoc):
    """Builds a composition of two translations in a semigroup."""
    fy = outer.replace(" x ", " y ")
    return thm(
        label, lean, GBASIC, text, "bp", S3,
        f"( ( x e. B |-> {outer} ) o. ( x e. B |-> {inner} ) ) = "
        f"( x e. B |-> {final} )",
        S3S + [
            ("ci", "sgrpcl", "b p", cl),
            ("c", "syl3anc", "sg " + ("sy sv" if inner.startswith("( Y")
                                       else "sv sy") + " ci"),
            ("f", "eqidd", "", f"|- ( {S3} -> ( x e. B |-> {inner} ) = "
             f"( x e. B |-> {inner} ) )"),
            ("cv", "oveq2" if outer.startswith("( X") else "oveq1", "",
             f"|- ( x = y -> {outer} = {fy} )"),
            ("cb", "cbvmptv", "cv", f"|- ( x e. B |-> {outer} ) = "
             f"( y e. B |-> {fy} )"),
            ("g", "a1i", "cb", f"|- ( {S3} -> ( x e. B |-> {outer} ) = "
             f"( y e. B |-> {fy} ) )"),
            ("sb", "oveq2" if outer.startswith("( X") else "oveq1", "",
             f"|- ( y = {inner} -> {fy} = {mid} )"),
            ("co", "fmptco", "c f g sb"),
            ("ai", "sgrpass", "b p", assoc),
            ("a", "syl13anc", "sg " + ("sx sy sv" if outer.startswith("( X")
                                        else "sv sy sx") + " ai"),
            ("e", "mpteq2dva", "a", f"|- ( {S3} -> ( x e. B |-> "
             f"{final if outer.startswith('( X') else mid} ) = ( x e. B |-> "
             f"{mid if outer.startswith('( X') else final} ) )"),
            ("qed", "eqtr4d" if outer.startswith("( X") else "eqtrd",
             "co e"),
        ],
        DVXY,
    )


sgrplactco = comp(
    "sgrplactco", "comp__mul__left",
    "Composing the left translations by ` Y ` and then by ` X ` in a "
    "semigroup gives the left translation by ` ( X .+ Y ) ` .",
    "( Y .+ x )", "( X .+ x )", "( X .+ ( Y .+ x ) )",
    "( ( X .+ Y ) .+ x )",
    "|- ( ( G e. Smgrp /\\ Y e. B /\\ x e. B ) -> ( Y .+ x ) e. B )",
    "|- ( ( G e. Smgrp /\\ ( X e. B /\\ Y e. B /\\ x e. B ) ) -> "
    "( ( X .+ Y ) .+ x ) = ( X .+ ( Y .+ x ) ) )",
)

sgrpractco = comp(
    "sgrpractco", "comp__mul__right",
    "Composing the right translations by ` Y ` and then by ` X ` in a "
    "semigroup gives the right translation by ` ( Y .+ X ) ` .",
    "( x .+ Y )", "( x .+ X )", "( ( x .+ Y ) .+ X )",
    "( x .+ ( Y .+ X ) )",
    "|- ( ( G e. Smgrp /\\ x e. B /\\ Y e. B ) -> ( x .+ Y ) e. B )",
    "|- ( ( G e. Smgrp /\\ ( x e. B /\\ Y e. B /\\ X e. B ) ) -> "
    "( ( x .+ Y ) .+ X ) = ( x .+ ( Y .+ X ) ) )",
)

MNS = [
    ("g", "simp1", "", f"|- ( {MN} -> G e. Mnd )"),
    ("n", "simp2", "", f"|- ( {MN} -> N e. NN0 )"),
    ("x", "simp3", "", f"|- ( {MN} -> X e. B )"),
]
NX = mul("N", "X")

mndmulgp1l = thm(
    "mndmulgp1l", "pow__succ'", GMON,
    "A group multiple of an element of a monoid by a successor, with the "
    "extra term on the left.  Compare ~ mulgnn0p1 .",
    "bpt", MN, f"{mul('( N + 1 )', 'X')} = {add('X', NX)}",
    MNS + [
        ("nci", "nn0cn", "", "|- ( N e. NN0 -> N e. CC )"),
        ("nc", "syl", "n nci"),
        ("1c", "1cnd", "", f"|- ( {MN} -> 1 e. CC )"),
        ("ac", "addcomd", "nc 1c"),
        ("o", "oveq1d", "ac", f"|- ( {MN} -> {mul('( N + 1 )', 'X')} = "
         f"{mul('( 1 + N )', 'X')} )"),
        ("1n0", "1nn0", ""),
        ("1n", "a1i", "1n0", f"|- ( {MN} -> 1 e. NN0 )"),
        ("di", "mulgnn0dir", "b t p", f"|- ( ( G e. Mnd /\\ ( 1 e. NN0 /\\ "
         f"N e. NN0 /\\ X e. B ) ) -> {mul('( 1 + N )', 'X')} = "
         f"{add(mul('1', 'X'), NX)} )"),
        ("d", "syl13anc", "g 1n n x di"),
        ("m1i", "mulg1", "b t", "|- ( X e. B -> ( 1 .x. X ) = X )"),
        ("m1", "syl", "x m1i"),
        ("e", "oveq1d", "m1", f"|- ( {MN} -> {add(mul('1', 'X'), NX)} = "
         f"{add('X', NX)} )"),
        ("qed", "3eqtrd", "o d e"),
    ],
)

mndmulgaddcom = thm(
    "mndmulgaddcom", "pow__mul__comm'", GMON,
    "A group multiple of an element of a monoid commutes with the element.  "
    "Compare ~ mulgaddcom , which is for groups and integer multiples.",
    "bpt", MN, f"{add(NX, 'X')} = {add('X', NX)}",
    [
        ("ai", "mulgnn0p1", "b t p", f"|- ( {MN} -> "
         f"{mul('( N + 1 )', 'X')} = {add(NX, 'X')} )"),
        ("bi", "mndmulgp1l", "b p t", f"|- ( {MN} -> "
         f"{mul('( N + 1 )', 'X')} = {add('X', NX)} )"),
        ("qed", "eqtr3d", "ai bi"),
    ],
)

MQS = [
    ("g", "simpl", "", f"|- ( {MQ} -> G e. Mnd )"),
    ("m", "simpr1", "", f"|- ( {MQ} -> M e. NN0 )"),
    ("n", "simpr2", "", f"|- ( {MQ} -> N e. NN0 )"),
    ("x", "simpr3", "", f"|- ( {MQ} -> X e. B )"),
    ("mci", "nn0cn", "", "|- ( M e. NN0 -> M e. CC )"),
    ("mc", "syl", "m mci"),
    ("nci", "nn0cn", "", "|- ( N e. NN0 -> N e. CC )"),
    ("nc", "syl", "n nci"),
]
MX = mul("M", "X")

mndmulgcom = thm(
    "mndmulgcom", "pow__mul__comm", GMON,
    "Two group multiples of the same element of a monoid commute.",
    "bpt", MQ, f"{add(MX, NX)} = {add(NX, MX)}",
    MQS + [
        ("ac", "addcomd", "mc nc"),
        ("o", "oveq1d", "ac", f"|- ( {MQ} -> {mul('( M + N )', 'X')} = "
         f"{mul('( N + M )', 'X')} )"),
        ("d1i", "mulgnn0dir", "b t p", f"|- ( {MQ} -> "
         f"{mul('( M + N )', 'X')} = {add(MX, NX)} )"),
        ("d2i", "mulgnn0dir", "b t p", f"|- ( ( G e. Mnd /\\ ( N e. NN0 /\\ "
         f"M e. NN0 /\\ X e. B ) ) -> {mul('( N + M )', 'X')} = "
         f"{add(NX, MX)} )"),
        ("d2", "syl13anc", "g n m x d2i"),
        ("qed", "3eqtr3d", "o d1i d2"),
    ],
)

M2S = [
    ("g", "simpl", "", f"|- ( {M2} -> G e. Mnd )"),
    ("x", "simpr", "", f"|- ( {M2} -> X e. B )"),
]
XX = add("X", "X")

mndmulg3 = thm(
    "mndmulg3", "pow__three'", GMON,
    "Three times an element of a monoid, grouped to the left.  Compare "
    "~ mulg2 .",
    "bpt", M2, f"{mul('3', 'X')} = {add(XX, 'X')}",
    M2S + [
        ("2n0", "2nn0", ""),
        ("2n", "a1i", "2n0", f"|- ( {M2} -> 2 e. NN0 )"),
        ("pi", "mulgnn0p1", "b t p", f"|- ( ( G e. Mnd /\\ 2 e. NN0 /\\ "
         f"X e. B ) -> {mul('( 2 + 1 )', 'X')} = {add(mul('2', 'X'), 'X')} )"),
        ("pp", "syl3anc", "g 2n x pi"),
        ("m2i", "mulg2", "b t p", f"|- ( X e. B -> {mul('2', 'X')} = {XX} )"),
        ("m2", "syl", "x m2i"),
        ("o", "oveq1d", "m2", f"|- ( {M2} -> {add(mul('2', 'X'), 'X')} = "
         f"{add(XX, 'X')} )"),
        ("c", "eqtrd", "pp o"),
        ("3", "2p1e3", ""),
        ("s", "oveq1i", "3", f"|- {mul('( 2 + 1 )', 'X')} = {mul('3', 'X')}"),
        ("qed", "eqtr3id", "s c"),
    ],
)

mndmulg3a = thm(
    "mndmulg3a", "pow__three", GMON,
    "Three times an element of a monoid, grouped to the right.  Compare "
    "~ mndmulg3 .",
    "bpt", M2, f"{mul('3', 'X')} = {add('X', XX)}",
    M2S + [
        ("ti", "mndmulg3", "b p t", f"|- ( {M2} -> {mul('3', 'X')} = "
         f"{add(XX, 'X')} )"),
        ("ai", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( X e. B /\\ X e. B "
         f"/\\ X e. B ) ) -> {add(XX, 'X')} = {add('X', XX)} )"),
        ("a", "syl13anc", "g x x x ai"),
        ("qed", "eqtrd", "ti a"),
    ],
)

mndmulgassr = thm(
    "mndmulgassr", "pow__mul", GMON,
    "Reversed associative law for group multiples in a monoid.  Compare "
    "~ mulgassr , which is for groups and integer multiples.",
    "bt", MQ, f"{mul('( M x. N )', 'X')} = {mul('N', MX)}",
    MQS + [
        ("mc2", "mulcomd", "mc nc"),
        ("o", "oveq1d", "mc2", f"|- ( {MQ} -> {mul('( M x. N )', 'X')} = "
         f"{mul('( N x. M )', 'X')} )"),
        ("ai", "mulgnn0ass", "b t", f"|- ( ( G e. Mnd /\\ ( N e. NN0 /\\ "
         f"M e. NN0 /\\ X e. B ) ) -> {mul('( N x. M )', 'X')} = "
         f"{mul('N', MX)} )"),
        ("a", "syl13anc", "g n m x ai"),
        ("qed", "eqtrd", "o a"),
    ],
)

mndmulg12 = thm(
    "mndmulg12", "pow__right__comm", GMON,
    "Group multiples by two nonnegative integers commute in a monoid.",
    "bt", MQ, f"{mul('N', MX)} = {mul('M', NX)}",
    [
        ("ri", "mndmulgassr", "b t", f"|- ( {MQ} -> "
         f"{mul('( M x. N )', 'X')} = {mul('N', MX)} )"),
        ("ai", "mulgnn0ass", "b t", f"|- ( {MQ} -> "
         f"{mul('( M x. N )', 'X')} = {mul('M', NX)} )"),
        ("qed", "eqtr3d", "ri ai"),
    ],
)

MLS = [
    ("g", "simp1", "", f"|- ( {ML} -> G e. Mnd )"),
    ("m", "simp21", "", f"|- ( {ML} -> M e. NN0 )"),
    ("n", "simp22", "", f"|- ( {ML} -> N e. NN0 )"),
    ("x", "simp23", "", f"|- ( {ML} -> X e. B )"),
    ("le", "simp3", "", f"|- ( {ML} -> M <_ N )"),
    ("si", "nn0sub2", "", "|- ( ( M e. NN0 /\\ N e. NN0 /\\ M <_ N ) -> "
     "( N - M ) e. NN0 )"),
    ("s", "syl3anc", "m n le si"),
    ("mci", "nn0cn", "", "|- ( M e. NN0 -> M e. CC )"),
    ("mc", "syl", "m mci"),
    ("nci", "nn0cn", "", "|- ( N e. NN0 -> N e. CC )"),
    ("nc", "syl", "n nci"),
]
DX = mul("( N - M )", "X")

mndmulgaddsub = thm(
    "mndmulgaddsub", "pow__mul__pow__sub", GBASIC,
    "Split a group multiple of an element of a monoid at a smaller "
    "nonnegative integer, with the smaller multiple on the left.",
    "bpt", ML, f"{add(MX, DX)} = {NX}",
    MLS + [
        ("di", "mulgnn0dir", "b t p", f"|- ( ( G e. Mnd /\\ ( M e. NN0 /\\ "
         f"( N - M ) e. NN0 /\\ X e. B ) ) -> "
         f"{mul('( M + ( N - M ) )', 'X')} = {add(MX, DX)} )"),
        ("d", "syl13anc", "g m s x di"),
        ("pi", "pncan3", "", "|- ( ( M e. CC /\\ N e. CC ) -> "
         "( M + ( N - M ) ) = N )"),
        ("pc", "syl2anc", "mc nc pi"),
        ("o", "oveq1d", "pc", f"|- ( {ML} -> "
         f"{mul('( M + ( N - M ) )', 'X')} = {NX} )"),
        ("qed", "eqtr3d", "d o"),
    ],
)

mndmulgsubadd = thm(
    "mndmulgsubadd", "pow__sub__mul__pow", GBASIC,
    "Split a group multiple of an element of a monoid at a smaller "
    "nonnegative integer, with the smaller multiple on the right.",
    "bpt", ML, f"{add(DX, MX)} = {NX}",
    MLS + [
        ("di", "mulgnn0dir", "b t p", f"|- ( ( G e. Mnd /\\ ( ( N - M ) e. "
         f"NN0 /\\ M e. NN0 /\\ X e. B ) ) -> "
         f"{mul('( ( N - M ) + M )', 'X')} = {add(DX, MX)} )"),
        ("d", "syl13anc", "g s m x di"),
        ("pi", "npcan", "", "|- ( ( N e. CC /\\ M e. CC ) -> "
         "( ( N - M ) + M ) = N )"),
        ("pc", "syl2anc", "nc mc pi"),
        ("o", "oveq1d", "pc", f"|- ( {ML} -> "
         f"{mul('( ( N - M ) + M )', 'X')} = {NX} )"),
        ("qed", "eqtr3d", "d o"),
    ],
)

MPS = [
    ("g", "simp1", "", f"|- ( {MP} -> G e. Mnd )"),
    ("n", "simp2", "", f"|- ( {MP} -> N e. NN )"),
    ("x", "simp3", "", f"|- ( {MP} -> X e. B )"),
    ("si", "nnm1nn0", "", "|- ( N e. NN -> ( N - 1 ) e. NN0 )"),
    ("s", "syl", "n si"),
    ("nci", "nncn", "", "|- ( N e. NN -> N e. CC )"),
    ("nc", "syl", "n nci"),
    ("pi", "npcan1", "", "|- ( N e. CC -> ( ( N - 1 ) + 1 ) = N )"),
    ("pc", "syl", "nc pi"),
    ("o", "oveq1d", "pc", f"|- ( {MP} -> {mul('( ( N - 1 ) + 1 )', 'X')} = "
     f"{NX} )"),
]
PX = mul("( N - 1 )", "X")

mndmulgaddm1 = thm(
    "mndmulgaddm1", "mul__pow__sub__one", GBASIC,
    "A positive group multiple of an element of a monoid is the element "
    "plus the multiple by one less.",
    "bpt", MP, f"{add('X', PX)} = {NX}",
    MPS + [
        ("ai", "mndmulgp1l", "b p t", f"|- ( ( G e. Mnd /\\ ( N - 1 ) e. NN0 "
         f"/\\ X e. B ) -> {mul('( ( N - 1 ) + 1 )', 'X')} = "
         f"{add('X', PX)} )"),
        ("a", "syl3anc", "g s x ai"),
        ("qed", "eqtr3d", "a o"),
    ],
)

mndmulgm1add = thm(
    "mndmulgm1add", "pow__sub__one__mul", GBASIC,
    "A positive group multiple of an element of a monoid is the multiple by "
    "one less plus the element.",
    "bpt", MP, f"{add(PX, 'X')} = {NX}",
    MPS + [
        ("ai", "mulgnn0p1", "b t p", f"|- ( ( G e. Mnd /\\ ( N - 1 ) e. NN0 "
         f"/\\ X e. B ) -> {mul('( ( N - 1 ) + 1 )', 'X')} = "
         f"{add(PX, 'X')} )"),
        ("a", "syl3anc", "g s x ai"),
        ("qed", "eqtr3d", "a o"),
    ],
)

mulgif = thm(
    "mulgif", "pow__boole", GBASIC,
    "A group multiple by a conditional one or zero is a conditional "
    "element or identity.  This holds in any structure, in particular in "
    "a monoid.",
    "bot", "X e. B",
    f"{mul('if ( ph , 1 , 0 )', 'X')} = if ( ph , X , .0. )",
    [
        ("v", "ovif", "", f"|- {mul('if ( ph , 1 , 0 )', 'X')} = "
         f"if ( ph , {mul('1', 'X')} , {mul('0', 'X')} )"),
        ("m1", "mulg1", "b t", "|- ( X e. B -> ( 1 .x. X ) = X )"),
        ("m0", "mulg0", "b o t", "|- ( X e. B -> ( 0 .x. X ) = .0. )"),
        ("e", "ifeq12d", "m1 m0", f"|- ( X e. B -> if ( ph , "
         f"{mul('1', 'X')} , {mul('0', 'X')} ) = if ( ph , X , .0. ) )"),
        ("qed", "eqtrid", "v e"),
    ],
)

ALL = [
    cmnrot, cmnrot2, cmn1324, cmnrinveq, mndifadd, mndifadd2, mndlidmpt,
    mndridmpt, sgrplactco, sgrpractco, mndmulgp1l, mndmulgaddcom,
    mndmulgcom, mndmulg3, mndmulg3a, mndmulgassr, mndmulg12, mndmulgaddsub,
    mndmulgsubadd, mndmulgaddm1, mndmulgm1add, mulgif,
]
