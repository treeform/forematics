"""Integer group multiple identities for groups, from Mathlib's zpow lemmas."""
AUTHOR = "opus"
GBASIC = "Mathlib.Algebra.Group.Basic"
HB = "|- B = ( Base ` G )"
HP = "|- .+ = ( +g ` G )"
HT = "|- .x. = ( .g ` G )"
HI = "|- I = ( invg ` G )"
HZ = "|- .0. = ( 0g ` G )"
HD = "|- .- = ( -g ` G )"
NAMES = {"b": HB, "p": HP, "t": HT, "i": HI, "o": HZ, "d": HD}

G3 = "( G e. Grp /\\ N e. ZZ /\\ X e. B )"
G4 = "( G e. Grp /\\ ( M e. ZZ /\\ N e. ZZ /\\ X e. B ) )"
GXY = "( G e. Grp /\\ X e. B /\\ Y e. B )"
NX = "( N .x. X )"
MX = "( M .x. X )"


def add(a, b):
    """Returns the sum of two expressions."""
    return f"( {a} .+ {b} )"


def mul(n, a):
    """Returns a group multiple of an expression."""
    return f"( {n} .x. {a} )"


def thm(label, lean, text, hyps, ante, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=GBASIC, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


G3S = [
    ("g", "simp1", "", f"|- ( {G3} -> G e. Grp )"),
    ("n", "simp2", "", f"|- ( {G3} -> N e. ZZ )"),
    ("x", "simp3", "", f"|- ( {G3} -> X e. B )"),
]
G4S = [
    ("g", "simpl", "", f"|- ( {G4} -> G e. Grp )"),
    ("m", "simpr1", "", f"|- ( {G4} -> M e. ZZ )"),
    ("n", "simpr2", "", f"|- ( {G4} -> N e. ZZ )"),
    ("x", "simpr3", "", f"|- ( {G4} -> X e. B )"),
    ("mci", "zcn", "", "|- ( M e. ZZ -> M e. CC )"),
    ("mc", "syl", "m mci"),
    ("nci", "zcn", "", "|- ( N e. ZZ -> N e. CC )"),
    ("nc", "syl", "n nci"),
]

mulgp1l = thm(
    "mulgp1l", "zpow__one__add",
    "Group multiple by one plus an integer, with the extra term on the "
    "left.  Compare ~ mulgp1 and ~ mndmulgp1l .",
    "btp", G3, f"{mul('( 1 + N )', 'X')} = {add('X', NX)}",
    G3S + [
        ("1z", "1z", ""),
        ("1", "a1i", "1z", f"|- ( {G3} -> 1 e. ZZ )"),
        ("di", "mulgdir", "b t p", f"|- ( ( G e. Grp /\\ ( 1 e. ZZ /\\ "
         f"N e. ZZ /\\ X e. B ) ) -> {mul('( 1 + N )', 'X')} = "
         f"{add(mul('1', 'X'), NX)} )"),
        ("d", "syl13anc", "g 1 n x di"),
        ("m1i", "mulg1", "b t", "|- ( X e. B -> ( 1 .x. X ) = X )"),
        ("m1", "syl", "x m1i"),
        ("e", "oveq1d", "m1", f"|- ( {G3} -> {add(mul('1', 'X'), NX)} = "
         f"{add('X', NX)} )"),
        ("qed", "eqtrd", "d e"),
    ],
)

mulgaddp1 = thm(
    "mulgaddp1", "mul__self__zpow",
    "An element plus a group multiple of it is the multiple by the "
    "successor.  Compare ~ mulgp1 .",
    "btp", G3, f"{add('X', NX)} = {mul('( N + 1 )', 'X')}",
    [
        ("p1", "mulgp1", "b t p", f"|- ( {G3} -> {mul('( N + 1 )', 'X')} = "
         f"{add(NX, 'X')} )"),
        ("ac", "mulgaddcom", "b t p", f"|- ( {G3} -> {add(NX, 'X')} = "
         f"{add('X', NX)} )"),
        ("qed", "eqtr2d", "p1 ac"),
    ],
)

mulgsub1inv = thm(
    "mulgsub1inv", "zpow__sub__one",
    "Group multiple by an integer minus one, expressed with the inverse.  "
    "Compare ~ mulgp1 .",
    "btpi", G3, f"{mul('( N - 1 )', 'X')} = {add(NX, '( I ` X )')}",
    G3S + [
        ("nci", "zcn", "", "|- ( N e. ZZ -> N e. CC )"),
        ("nc", "syl", "n nci"),
        ("1c", "1cnd", "", f"|- ( {G3} -> 1 e. CC )"),
        ("ns", "negsubd", "nc 1c"),
        ("m1zi", "neg1z", ""),
        ("m1z", "a1i", "m1zi", f"|- ( {G3} -> -u 1 e. ZZ )"),
        ("di", "mulgdir", "b t p", f"|- ( ( G e. Grp /\\ ( N e. ZZ /\\ "
         f"-u 1 e. ZZ /\\ X e. B ) ) -> {mul('( N + -u 1 )', 'X')} = "
         f"{add(NX, mul('-u 1', 'X'))} )"),
        ("d", "syl13anc", "g n m1z x di"),
        ("o", "oveq1d", "ns", f"|- ( {G3} -> {mul('( N + -u 1 )', 'X')} = "
         f"{mul('( N - 1 )', 'X')} )"),
        ("mi", "mulgm1", "b t i", "|- ( ( G e. Grp /\\ X e. B ) -> "
         "( -u 1 .x. X ) = ( I ` X ) )"),
        ("mm", "syl2anc", "g x mi"),
        ("e", "oveq2d", "mm", f"|- ( {G3} -> {add(NX, mul('-u 1', 'X'))} = "
         f"{add(NX, '( I ` X )')} )"),
        ("qed", "3eqtr3d", "d o e"),
    ],
)

mulgsub1 = thm(
    "mulgsub1", "zpow__natCast__sub__one",
    "Group multiple by an integer minus one, expressed with group "
    "subtraction.  Mathlib states this for natural numbers only.",
    "btd", G3, f"{mul('( N - 1 )', 'X')} = ( {NX} .- X )",
    G3S + [
        ("1z", "1z", ""),
        ("1", "a1i", "1z", f"|- ( {G3} -> 1 e. ZZ )"),
        ("di", "mulgsubdir", "b t d", f"|- ( ( G e. Grp /\\ ( N e. ZZ /\\ "
         f"1 e. ZZ /\\ X e. B ) ) -> {mul('( N - 1 )', 'X')} = "
         f"( {NX} .- ( 1 .x. X ) ) )"),
        ("d", "syl13anc", "g n 1 x di"),
        ("m1i", "mulg1", "b t", "|- ( X e. B -> ( 1 .x. X ) = X )"),
        ("m1", "syl", "x m1i"),
        ("e", "oveq2d", "m1", f"|- ( {G3} -> ( {NX} .- ( 1 .x. X ) ) = "
         f"( {NX} .- X ) )"),
        ("qed", "eqtrd", "d e"),
    ],
)

mulg1sub = thm(
    "mulg1sub", "zpow__one__sub__natCast",
    "Group multiple by one minus an integer, expressed with group "
    "subtraction.  Mathlib states this for natural numbers only.",
    "btd", G3, f"{mul('( 1 - N )', 'X')} = ( X .- {NX} )",
    G3S + [
        ("1z", "1z", ""),
        ("1", "a1i", "1z", f"|- ( {G3} -> 1 e. ZZ )"),
        ("di", "mulgsubdir", "b t d", f"|- ( ( G e. Grp /\\ ( 1 e. ZZ /\\ "
         f"N e. ZZ /\\ X e. B ) ) -> {mul('( 1 - N )', 'X')} = "
         f"( ( 1 .x. X ) .- {NX} ) )"),
        ("d", "syl13anc", "g 1 n x di"),
        ("m1i", "mulg1", "b t", "|- ( X e. B -> ( 1 .x. X ) = X )"),
        ("m1", "syl", "x m1i"),
        ("e", "oveq1d", "m1", f"|- ( {G3} -> ( ( 1 .x. X ) .- {NX} ) = "
         f"( X .- {NX} ) )"),
        ("qed", "eqtrd", "d e"),
    ],
)

mulgsubdir2 = thm(
    "mulgsubdir2", "zpow__sub",
    "Group multiple by a difference of integers, expressed with the "
    "inverse.  Compare ~ mulgsubdir .",
    "btpi", G4, f"{mul('( M - N )', 'X')} = {add(MX, f'( I ` {NX} )')}",
    G4S + [
        ("ns", "negsubd", "mc nc"),
        ("nzi", "znegcl", "", "|- ( N e. ZZ -> -u N e. ZZ )"),
        ("nz", "syl", "n nzi"),
        ("di", "mulgdir", "b t p", f"|- ( ( G e. Grp /\\ ( M e. ZZ /\\ "
         f"-u N e. ZZ /\\ X e. B ) ) -> {mul('( M + -u N )', 'X')} = "
         f"{add(MX, mul('-u N', 'X'))} )"),
        ("d", "syl13anc", "g m nz x di"),
        ("o", "oveq1d", "ns", f"|- ( {G4} -> {mul('( M + -u N )', 'X')} = "
         f"{mul('( M - N )', 'X')} )"),
        ("gi", "mulgneg", "b t i", f"|- ( {G3} -> {mul('-u N', 'X')} = "
         f"( I ` {NX} ) )"),
        ("gn", "syl3anc", "g n x gi"),
        ("e", "oveq2d", "gn", f"|- ( {G4} -> {add(MX, mul('-u N', 'X'))} = "
         f"{add(MX, f'( I ` {NX} )')} )"),
        ("qed", "3eqtr3d", "d o e"),
    ],
)

mulgcom = thm(
    "mulgcom", "zpow__mul__comm",
    "Two group multiples of the same element commute.  Compare "
    "~ mulgaddcom and ~ mndmulgcom .",
    "btp", G4, f"{add(MX, NX)} = {add(NX, MX)}",
    G4S + [
        ("ac", "addcomd", "mc nc"),
        ("o", "oveq1d", "ac", f"|- ( {G4} -> {mul('( M + N )', 'X')} = "
         f"{mul('( N + M )', 'X')} )"),
        ("d1", "mulgdir", "b t p", f"|- ( {G4} -> "
         f"{mul('( M + N )', 'X')} = {add(MX, NX)} )"),
        ("d2i", "mulgdir", "b t p", f"|- ( ( G e. Grp /\\ ( N e. ZZ /\\ "
         f"M e. ZZ /\\ X e. B ) ) -> {mul('( N + M )', 'X')} = "
         f"{add(NX, MX)} )"),
        ("d2", "syl13anc", "g n m x d2i"),
        ("qed", "3eqtr3d", "o d1 d2"),
    ],
)

mulg12 = thm(
    "mulg12", "zpow__comm",
    "Group multiples by two integers commute.  Compare ~ mulgass and "
    "~ mndmulg12 .",
    "bt", G4, f"{mul('N', MX)} = {mul('M', NX)}",
    G4S + [
        ("ai", "mulgass", "b t", f"|- ( ( G e. Grp /\\ ( N e. ZZ /\\ "
         f"M e. ZZ /\\ X e. B ) ) -> {mul('( N x. M )', 'X')} = "
         f"{mul('N', MX)} )"),
        ("a", "syl13anc", "g n m x ai"),
        ("r", "mulgassr", "b t", f"|- ( {G4} -> "
         f"{mul('( N x. M )', 'X')} = {mul('M', NX)} )"),
        ("qed", "eqtr3d", "a r"),
    ],
)

GXYS = [
    ("g", "simp1", "", f"|- ( {GXY} -> G e. Grp )"),
    ("x", "simp2", "", f"|- ( {GXY} -> X e. B )"),
    ("y", "simp3", "", f"|- ( {GXY} -> Y e. B )"),
]
M1 = "-u 1"

mulgm1add = thm(
    "mulgm1add", "mul__zpow__neg__one",
    "The group multiple by minus one of a sum is the sum of the multiples "
    "in reverse order.  Compare ~ mulgm1 and ~ grpinvadd .",
    "btpi", GXY,
    f"{mul(M1, '( X .+ Y )')} = {add(mul(M1, 'Y'), mul(M1, 'X'))}",
    GXYS + [
        ("c", "grpcl", "b p", f"|- ( {GXY} -> ( X .+ Y ) e. B )"),
        ("mi", "mulgm1", "b t i", "|- ( ( G e. Grp /\\ ( X .+ Y ) e. B ) -> "
         f"{mul(M1, '( X .+ Y )')} = ( I ` ( X .+ Y ) ) )"),
        ("m", "syl2anc", "g c mi"),
        ("iv", "grpinvadd", "b p i", f"|- ( {GXY} -> ( I ` ( X .+ Y ) ) = "
         "( ( I ` Y ) .+ ( I ` X ) ) )"),
        ("mxi", "mulgm1", "b t i", "|- ( ( G e. Grp /\\ X e. B ) -> "
         f"{mul(M1, 'X')} = ( I ` X ) )"),
        ("mx", "syl2anc", "g x mxi"),
        ("myi", "mulgm1", "b t i", "|- ( ( G e. Grp /\\ Y e. B ) -> "
         f"{mul(M1, 'Y')} = ( I ` Y ) )"),
        ("my", "syl2anc", "g y myi"),
        ("s", "oveq12d", "my mx", f"|- ( {GXY} -> "
         f"{add(mul(M1, 'Y'), mul(M1, 'X'))} = "
         "( ( I ` Y ) .+ ( I ` X ) ) )"),
        ("e", "eqtrd", "m iv"),
        ("qed", "eqtr4d", "e s"),
    ],
)

INV = "( invg ` G )"

mulg0sub = thm(
    "mulg0sub", "one__div__zpow",
    "A group multiple of the identity minus an element is the identity "
    "minus the multiple.  Compare ~ mulginvcom .",
    "btod", G3, f"{mul('N', '( .0. .- X )')} = ( .0. .- {NX} )",
    G3S + [
        ("ie", "eqid", "", f"|- {INV} = {INV}"),
        ("vi", "grpinvval2", "b d ie o", f"|- ( ( G e. Grp /\\ X e. B ) -> "
         f"( {INV} ` X ) = ( .0. .- X ) )"),
        ("v", "syl2anc", "g x vi"),
        ("ov", "oveq2d", "v", f"|- ( {G3} -> {mul('N', f'( {INV} ` X )')} = "
         f"{mul('N', '( .0. .- X )')} )"),
        ("ci", "mulginvcom", "b t ie", f"|- ( {G3} -> "
         f"{mul('N', f'( {INV} ` X )')} = ( {INV} ` {NX} ) )"),
        ("cl", "mulgcl", "b t", f"|- ( {G3} -> {NX} e. B )"),
        ("wi", "grpinvval2", "b d ie o", f"|- ( ( G e. Grp /\\ {NX} e. B ) "
         f"-> ( {INV} ` {NX} ) = ( .0. .- {NX} ) )"),
        ("w", "syl2anc", "g cl wi"),
        ("e", "eqtrd", "ci w"),
        ("qed", "eqtr3d", "ov e"),
    ],
)

GA = f"( {G3} /\\ N <_ 0 )"

mulgabsinv = thm(
    "mulgabsinv", "zpow__eq__inv__pow__natAbs",
    "A group multiple by a nonpositive integer is the multiple of the "
    "inverse by its absolute value.  Compare ~ mulgneg2 .",
    "bti", GA, f"{NX} = {mul('( abs ` N )', '( I ` X )')}",
    [
        ("g", "simpl1", "", f"|- ( {GA} -> G e. Grp )"),
        ("n", "simpl2", "", f"|- ( {GA} -> N e. ZZ )"),
        ("x", "simpl3", "", f"|- ( {GA} -> X e. B )"),
        ("le", "simpr", "", f"|- ( {GA} -> N <_ 0 )"),
        ("nri", "zre", "", "|- ( N e. ZZ -> N e. RR )"),
        ("nr", "syl", "n nri"),
        ("ai", "absnid", "", "|- ( ( N e. RR /\\ N <_ 0 ) -> "
         "( abs ` N ) = -u N )"),
        ("a", "syl2anc", "nr le ai"),
        ("o1", "oveq1d", "a", f"|- ( {GA} -> "
         f"{mul('( abs ` N )', '( I ` X )')} = "
         f"{mul('-u N', '( I ` X )')} )"),
        ("nci", "zcn", "", "|- ( N e. ZZ -> N e. CC )"),
        ("nc", "syl", "n nci"),
        ("nni", "negneg", "", "|- ( N e. CC -> -u -u N = N )"),
        ("nn", "syl", "nc nni"),
        ("o2", "oveq1d", "nn", f"|- ( {GA} -> {mul('-u -u N', 'X')} = "
         f"{NX} )"),
        ("nzi", "znegcl", "", "|- ( N e. ZZ -> -u N e. ZZ )"),
        ("nz", "syl", "n nzi"),
        ("mgi", "mulgneg2", "b t i", "|- ( ( G e. Grp /\\ -u N e. ZZ /\\ "
         f"X e. B ) -> {mul('-u -u N', 'X')} = "
         f"{mul('-u N', '( I ` X )')} )"),
        ("mg", "syl3anc", "g nz x mgi"),
        ("e", "eqtr3d", "o2 mg"),
        ("qed", "eqtr4d", "e o1"),
    ],
)

G4Y = "( G e. Grp /\\ ( N e. ZZ /\\ X e. B /\\ Y e. B ) )"
SUB = "( -g ` G )"
FUN = f"( x e. B |-> ( ( X .+ x ) {SUB} X ) )"
YX = "( Y .+ X )"
XY = "( X .+ Y )"
K = mul("N", YX)
NXY = mul("N", XY)


def conj(a):
    """Returns the conjugate of an expression by ` X ` ."""
    return f"( ( X .+ {a} ) {SUB} X )"


def value(tag, a):
    """Returns steps that evaluate the conjugation map at a point."""
    return [
        (f"{tag}s1", "oveq2", "", f"|- ( x = {a} -> ( X .+ x ) = "
         f"( X .+ {a} ) )"),
        (f"{tag}s2", "oveq1d", f"{tag}s1", f"|- ( x = {a} -> "
         f"( ( X .+ x ) {SUB} X ) = {conj(a)} )"),
        (f"{tag}s3", "adantl", f"{tag}s2", f"|- ( ( {G4Y} /\\ x = {a} ) -> "
         f"( ( X .+ x ) {SUB} X ) = {conj(a)} )"),
        (f"{tag}ai", "grpcl", "b p", f"|- ( ( G e. Grp /\\ X e. B /\\ "
         f"{a} e. B ) -> ( X .+ {a} ) e. B )"),
        (f"{tag}a", "syl3anc", f"g x {tag} {tag}ai"),
        (f"{tag}ci", "grpsubcl", "b se", f"|- ( ( G e. Grp /\\ "
         f"( X .+ {a} ) e. B /\\ X e. B ) -> {conj(a)} e. B )"),
        (f"{tag}c", "syl3anc", f"g {tag}a x {tag}ci"),
        (f"{tag}v", "fvmptd2", f"fe {tag}s3 {tag} {tag}c",
         f"|- ( {G4Y} -> ( F ` {a} ) = {conj(a)} )".replace(
             "F", FUN, 1)),
    ]


mulgaddmul = thm(
    "mulgaddmul", "mul__zpow__mul",
    "A group multiple of a sum, followed by the first term, equals the "
    "first term followed by the multiple of the reversed sum.  The proof "
    "uses that conjugation is a group homomorphism, see ~ conjghm .",
    "btp", G4Y, f"{add(NXY, 'X')} = {add('X', K)}",
    [
        ("g", "simpl", "", f"|- ( {G4Y} -> G e. Grp )"),
        ("n", "simpr1", "", f"|- ( {G4Y} -> N e. ZZ )"),
        ("x", "simpr2", "", f"|- ( {G4Y} -> X e. B )"),
        ("y", "simpr3", "", f"|- ( {G4Y} -> Y e. B )"),
        ("se", "eqid", "", f"|- {SUB} = {SUB}"),
        ("fe", "eqid", "", f"|- {FUN} = {FUN}"),
        ("yxi", "grpcl", "b p", f"|- ( ( G e. Grp /\\ Y e. B /\\ X e. B ) "
         f"-> {YX} e. B )"),
        ("yx", "syl3anc", "g y x yxi"),
        ("xyi", "grpcl", "b p", f"|- ( {GXY} -> {XY} e. B )"),
        ("xy", "syl3anc", "g x y xyi"),
        ("ki", "mulgcl", "b t", f"|- ( ( G e. Grp /\\ N e. ZZ /\\ {YX} e. B )"
         f" -> {K} e. B )"),
        ("k", "syl3anc", "g n yx ki"),
        ("nxyi", "mulgcl", "b t", f"|- ( ( G e. Grp /\\ N e. ZZ /\\ "
         f"{XY} e. B ) -> {NXY} e. B )"),
        ("nxy", "syl3anc", "g n xy nxyi"),
        ("ci", "conjghm", "b p se fe", f"|- ( ( G e. Grp /\\ X e. B ) -> "
         f"( {FUN} e. ( G GrpHom G ) /\\ {FUN} : B -1-1-onto-> B ) )"),
        ("c", "syl2anc", "g x ci"),
        ("ch", "simpld", "c"),
        ("hi", "ghmmulg", "b t t", f"|- ( ( {FUN} e. ( G GrpHom G ) /\\ "
         f"N e. ZZ /\\ {YX} e. B ) -> ( {FUN} ` {K} ) = "
         f"( N .x. ( {FUN} ` {YX} ) ) )"),
        ("h", "syl3anc", "ch n yx hi"),
    ] + value("k", K) + value("yx", YX) + [
        ("asi", "grpass", "b p", f"|- ( ( G e. Grp /\\ ( X e. B /\\ Y e. B "
         f"/\\ X e. B ) ) -> ( {XY} .+ X ) = ( X .+ {YX} ) )"),
        ("as", "syl13anc", "g x y x asi"),
        ("asc", "eqcomd", "as"),
        ("aso", "oveq1d", "asc", f"|- ( {G4Y} -> {conj(YX)} = "
         f"( ( {XY} .+ X ) {SUB} X ) )"),
        ("pci", "grppncan", "b p se", f"|- ( ( G e. Grp /\\ {XY} e. B /\\ "
         f"X e. B ) -> ( ( {XY} .+ X ) {SUB} X ) = {XY} )"),
        ("pc", "syl3anc", "g xy x pci"),
        ("fv", "3eqtrd", "yxv aso pc"),
        ("fo", "oveq2d", "fv", f"|- ( {G4Y} -> "
         f"( N .x. ( {FUN} ` {YX} ) ) = {NXY} )"),
        ("r1", "eqtr3d", "kv h"),
        ("r", "eqtrd", "r1 fo"),
        ("sai", "grpsubadd", "b p se", f"|- ( ( G e. Grp /\\ ( ( X .+ {K} ) "
         f"e. B /\\ X e. B /\\ {NXY} e. B ) ) -> ( {conj(K)} = {NXY} <-> "
         f"( {NXY} .+ X ) = ( X .+ {K} ) ) )"),
        ("sa", "syl13anc", "g ka x nxy sai"),
        ("qed", "mpbid", "r sa"),
    ],
    [f"$d x {v} $." for v in ("B", "G", "N", "X", "Y", ".+", ".x.")],
)

ALL = [
    mulgp1l, mulgaddp1, mulgsub1inv, mulgsub1, mulg1sub, mulgsubdir2,
    mulgcom, mulg12, mulgm1add, mulg0sub, mulgabsinv, mulgaddmul,
]
