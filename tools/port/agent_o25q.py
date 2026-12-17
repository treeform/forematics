"""Numerators and denominators of rationals (Mathlib Rat num and den),
round 25.

The nonzero numerator, the strict comparison with one, the denominator of a
difference, of a sum or difference with an integer, of the reciprocal of a
positive integer and of a reciprocal in general, and injectivity of
quotients in lowest terms, next to ~ qnumeq0 and ~ dendivcoprm ."""
from agent_qnum import nd, signthm, ONE, D, N, Q

AUTHOR = "opus"
MDEF = "Mathlib.Data.Rat.Defs"
MLEM = "Mathlib.Data.Rat.Lemmas"


def thm(label, lean, module, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


qnumne0 = thm(
    "qnumne0", "Rat.num__ne__zero", MDEF,
    "The canonical numerator of a rational number is nonzero iff the number "
    "is.  Compare ~ qnumeq0 .",
    f"|- ( {Q} -> ( {N} =/= 0 <-> A =/= 0 ) )",
    [
        ("e", "qnumeq0", "", f"|- ( {Q} -> ( A = 0 <-> {N} = 0 ) )"),
        ("n", "necon3bid", "e"),
        ("qed", "bicomd", "n"),
    ],
)

qnumltden = signthm(
    "qnumltden", "Rat.num__lt__denom__iff",
    "A rational number is less than one iff its canonical numerator is less "
    "than its canonical denominator.  Compare ~ qnumleden .",
    "<", "1", ONE, D,
)

QQ2 = "( A e. QQ /\\ B e. QQ )"
NA = "( numer ` A )"
DA = "( denom ` A )"
NB = "( numer ` B )"
DB = "( denom ` B )"
DD = f"( {DA} x. {DB} )"
NUM = f"( ( {NA} x. {DB} ) - ( {NB} x. {DA} ) )"

qsubdendvds = thm(
    "qsubdendvds", "Rat.sub__den__dvd", MLEM,
    "The canonical denominator of a difference of rationals divides the "
    "product of their canonical denominators.  Compare ~ qadddendvds .",
    f"|- ( {QQ2} -> ( denom ` ( A - B ) ) || {DD} )",
    [
        ("q", "simpl", "", f"|- ( {QQ2} -> A e. QQ )"),
        ("qb", "simpr", "", f"|- ( {QQ2} -> B e. QQ )"),
    ] + nd(QQ2) + nd(QQ2, "B", "b") + [
        ("r1", "oveq12d", "e eb",
         f"|- ( {QQ2} -> ( A - B ) = "
         f"( ( {NA} / {DA} ) - ( {NB} / {DB} ) ) )"),
        ("r2", "divsubdivd", "nc dc ncb dcb dn dnb"),
        ("r3", "eqtrd", "r1 r2"),
        ("r4", "fveq2d", "r3",
         f"|- ( {QQ2} -> ( denom ` ( A - B ) ) = "
         f"( denom ` ( {NUM} / {DD} ) ) )"),
        ("x1", "zmulcld", "z dzb"),
        ("x2", "zmulcld", "zb dz"),
        ("xz", "zsubcld", "x1 x2"),
        ("pn", "nnmulcld", "d db"),
        ("r5i", "divdendvds", "",
         f"|- ( ( {NUM} e. ZZ /\\ {DD} e. NN ) -> "
         f"( denom ` ( {NUM} / {DD} ) ) || {DD} )"),
        ("r5", "syl2anc", "xz pn r5i"),
        ("qed", "eqbrtrd", "r4 r5"),
    ],
)

QZ = "( A e. QQ /\\ N e. ZZ )"
S = "( A + N )"
DS = f"( denom ` {S} )"
DN = "( denom ` N )"
DM = "( denom ` -u N )"

qaddzden = thm(
    "qaddzden", "Rat.add__intCast__den", MLEM,
    "Adding an integer to a rational number does not change its canonical "
    "denominator.  Compare ~ qadddendvds .",
    f"|- ( {QZ} -> {DS} = {DA} )",
    [
        ("q", "simpl", "", f"|- ( {QZ} -> A e. QQ )"),
        ("z", "simpr", "", f"|- ( {QZ} -> N e. ZZ )"),
        ("zq0", "zq", "", "|- ( N e. ZZ -> N e. QQ )"),
        ("nq", "syl", "z zq0"),
        ("mz", "znegcld", "z"),
        ("mq0", "zq", "", "|- ( -u N e. ZZ -> -u N e. QQ )"),
        ("mq", "syl", "mz mq0"),
        ("s0", "qaddcl", "", f"|- ( ( A e. QQ /\\ N e. QQ ) -> {S} e. QQ )"),
        ("s", "syl2anc", "q nq s0"),
        ("da0", "qdencl", "", f"|- ( A e. QQ -> {DA} e. NN )"),
        ("da", "syl", "q da0"),
        ("dac", "nncnd", "da"),
        ("ds0", "qdencl", "", f"|- ( {S} e. QQ -> {DS} e. NN )"),
        ("ds", "syl", "s ds0"),
        ("dsc", "nncnd", "ds"),
        ("o10", "qden1elz", "",
         f"|- ( N e. QQ -> ( {DN} = 1 <-> N e. ZZ ) )"),
        ("o1i", "syl", "nq o10"),
        ("o1", "mpbird", "z o1i"),
        ("o20", "qden1elz", "",
         f"|- ( -u N e. QQ -> ( {DM} = 1 <-> -u N e. ZZ ) )"),
        ("o2i", "syl", "mq o20"),
        ("o2", "mpbird", "mz o2i"),
        ("f10", "qadddendvds", "",
         f"|- ( ( A e. QQ /\\ N e. QQ ) -> {DS} || ( {DA} x. {DN} ) )"),
        ("f1", "syl2anc", "q nq f10"),
        ("g1", "oveq2d", "o1",
         f"|- ( {QZ} -> ( {DA} x. {DN} ) = ( {DA} x. 1 ) )"),
        ("g2", "mulridd", "dac"),
        ("g3", "eqtrd", "g1 g2"),
        ("h1", "breqtrd", "f1 g3"),
        ("f20", "qadddendvds", "",
         f"|- ( ( {S} e. QQ /\\ -u N e. QQ ) -> "
         f"( denom ` ( {S} + -u N ) ) || ( {DS} x. {DM} ) )"),
        ("f2", "syl2anc", "s mq f20"),
        ("ac0", "qcn", "", "|- ( A e. QQ -> A e. CC )"),
        ("ac", "syl", "q ac0"),
        ("nc", "zcnd", "z"),
        ("sc", "addcld", "ac nc"),
        ("e1", "negsubd", "sc nc"),
        ("e2", "pncand", "ac nc"),
        ("e3", "eqtrd", "e1 e2"),
        ("e4", "fveq2d", "e3",
         f"|- ( {QZ} -> ( denom ` ( {S} + -u N ) ) = {DA} )"),
        ("h2a", "eqbrtrrd", "e4 f2"),
        ("g4", "oveq2d", "o2",
         f"|- ( {QZ} -> ( {DS} x. {DM} ) = ( {DS} x. 1 ) )"),
        ("g5", "mulridd", "dsc"),
        ("g6", "eqtrd", "g4 g5"),
        ("h2", "breqtrd", "h2a g6"),
        ("ds1", "nnnn0d", "ds"),
        ("da1", "nnnn0d", "da"),
        ("j1", "jca", "ds1 da1"),
        ("j2", "jca", "h1 h2"),
        ("x0", "dvdseq", "",
         f"|- ( ( ( {DS} e. NN0 /\\ {DA} e. NN0 ) /\\ "
         f"( {DS} || {DA} /\\ {DA} || {DS} ) ) -> {DS} = {DA} )"),
        ("qed", "syl2anc", "j1 j2 x0"),
    ],
)

qsubzden = thm(
    "qsubzden", "Rat.sub__intCast__den", MLEM,
    "Subtracting an integer from a rational number does not change its "
    "canonical denominator.  Compare ~ qaddzden .",
    f"|- ( {QZ} -> ( denom ` ( A - N ) ) = {DA} )",
    [
        ("q", "simpl", "", f"|- ( {QZ} -> A e. QQ )"),
        ("z", "simpr", "", f"|- ( {QZ} -> N e. ZZ )"),
        ("mz", "znegcld", "z"),
        ("ac0", "qcn", "", "|- ( A e. QQ -> A e. CC )"),
        ("ac", "syl", "q ac0"),
        ("nc", "zcnd", "z"),
        ("e1", "negsubd", "ac nc"),
        ("e2", "fveq2d", "e1",
         f"|- ( {QZ} -> ( denom ` ( A + -u N ) ) = "
         f"( denom ` ( A - N ) ) )"),
        ("r0", "qaddzden", "",
         f"|- ( ( A e. QQ /\\ -u N e. ZZ ) -> "
         f"( denom ` ( A + -u N ) ) = {DA} )"),
        ("r", "syl2anc", "q mz r0"),
        ("qed", "eqtr3d", "e2 r"),
    ],
)

zaddqden = thm(
    "zaddqden", "Rat.intCast__add__den", MLEM,
    "Adding a rational number to an integer gives the canonical denominator "
    "of the rational number.  Compare ~ qaddzden .",
    f"|- ( {QZ} -> ( denom ` ( N + A ) ) = {DA} )",
    [
        ("q", "simpl", "", f"|- ( {QZ} -> A e. QQ )"),
        ("z", "simpr", "", f"|- ( {QZ} -> N e. ZZ )"),
        ("ac0", "qcn", "", "|- ( A e. QQ -> A e. CC )"),
        ("ac", "syl", "q ac0"),
        ("nc", "zcnd", "z"),
        ("e1", "addcomd", "nc ac"),
        ("e2", "fveq2d", "e1",
         f"|- ( {QZ} -> ( denom ` ( N + A ) ) = {DS} )"),
        ("r", "qaddzden", "", f"|- ( {QZ} -> {DS} = {DA} )"),
        ("qed", "eqtrd", "e2 r"),
    ],
)

NNH = "N e. NN"
CNC = "( ( 1 e. ZZ /\\ N e. NN /\\ ( 1 gcd N ) = 1 )"


def recnn(label, lean, text, fn, rhs, ref):
    """Numerator or denominator of the reciprocal of a positive integer."""
    return thm(
        label, lean, MLEM, text,
        f"|- ( {NNH} -> ( {fn} ` ( 1 / N ) ) = {rhs} )",
        [
            ("o", "1zzd", "", f"|- ( {NNH} -> 1 e. ZZ )"),
            ("n", "id", "", f"|- ( {NNH} -> {NNH} )"),
            ("nz", "nnzd", "n"),
            ("g0", "1gcd", "", "|- ( N e. ZZ -> ( 1 gcd N ) = 1 )"),
            ("g", "syl", "nz g0"),
            ("r0", ref, "",
             f"|- {CNC} -> ( {fn} ` ( 1 / N ) ) = {rhs} )"),
            ("qed", "syl3anc", "o n g r0"),
        ],
    )


numrecnn = recnn(
    "numrecnn", "Rat.inv__natCast__num__of__pos",
    "The canonical numerator of the reciprocal of a positive integer is one.  "
    "Compare ~ numdivcoprm .",
    "numer", "1", "numdivcoprm",
)

denrecnn = recnn(
    "denrecnn", "Rat.inv__natCast__den__of__pos",
    "The canonical denominator of the reciprocal of a positive integer is the "
    "integer.  Compare ~ dendivcoprm .",
    "denom", "N", "dendivcoprm",
)

Q0 = "( A e. QQ /\\ A =/= 0 )"
AN = f"( abs ` {NA} )"
R = "( 1 / A )"

qrecden = thm(
    "qrecden", "Rat.den__inv__of__ne__zero", MLEM,
    "The canonical denominator of the reciprocal of a nonzero rational number "
    "is the absolute value of its canonical numerator.  Compare ~ denabs .",
    f"|- ( {Q0} -> ( denom ` {R} ) = {AN} )",
    [
        ("q", "simpl", "", f"|- ( {Q0} -> A e. QQ )"),
        ("a0", "simpr", "", f"|- ( {Q0} -> A =/= 0 )"),
    ] + nd(Q0) + [
        ("n0i", "qnumne0", "", f"|- ( A e. QQ -> ( {NA} =/= 0 <-> A =/= 0 ) )"),
        ("n0b", "syl", "q n0i"),
        ("n0", "mpbird", "a0 n0b"),
        ("an0", "nnabscl", "",
         f"|- ( ( {NA} e. ZZ /\\ {NA} =/= 0 ) -> {AN} e. NN )"),
        ("an", "syl2anc", "z n0 an0"),
        ("anz", "nnzd", "an"),
        ("rq0", "qreccl", "", f"|- ( {Q0} -> {R} e. QQ )"),
        ("r1", "oveq2d", "e", f"|- ( {Q0} -> {R} = ( 1 / ( {NA} / {DA} ) ) )"),
        ("r2", "recdivd", "nc dc n0 dn"),
        ("r3", "eqtrd", "r1 r2"),
        ("a1", "fveq2d", "r3",
         f"|- ( {Q0} -> ( abs ` {R} ) = ( abs ` ( {DA} / {NA} ) ) )"),
        ("a2", "absdivd", "dc nc n0"),
        ("dr", "nnred", "d"),
        ("d1", "nnnn0d", "d"),
        ("dg", "nn0ge0d", "d1"),
        ("a3", "absidd", "dr dg"),
        ("a4", "oveq1d", "a3",
         f"|- ( {Q0} -> ( ( abs ` {DA} ) / {AN} ) = ( {DA} / {AN} ) )"),
        ("a5", "3eqtrd", "a1 a2 a4"),
        ("b10", "denabs", "",
         f"|- ( {R} e. QQ -> ( denom ` ( abs ` {R} ) ) = ( denom ` {R} ) )"),
        ("b1", "syl", "rq0 b10"),
        ("b2", "fveq2d", "a5",
         f"|- ( {Q0} -> ( denom ` ( abs ` {R} ) ) = "
         f"( denom ` ( {DA} / {AN} ) ) )"),
        ("b3", "eqtr3d", "b1 b2"),
        ("c10", "gcdcom", "",
         f"|- ( ( {DA} e. ZZ /\\ {AN} e. ZZ ) -> "
         f"( {DA} gcd {AN} ) = ( {AN} gcd {DA} ) )"),
        ("c1", "syl2anc", "dz anz c10"),
        ("c20", "gcdabs1", "",
         f"|- ( ( {NA} e. ZZ /\\ {DA} e. ZZ ) -> "
         f"( {AN} gcd {DA} ) = ( {NA} gcd {DA} ) )"),
        ("c2", "syl2anc", "z dz c20"),
        ("c30", "qnumdencoprm", "",
         f"|- ( A e. QQ -> ( {NA} gcd {DA} ) = 1 )"),
        ("c3", "syl", "q c30"),
        ("c", "3eqtrd", "c1 c2 c3"),
        ("x0", "dendivcoprm", "",
         f"|- ( ( {DA} e. ZZ /\\ {AN} e. NN /\\ ( {DA} gcd {AN} ) = 1 ) -> "
         f"( denom ` ( {DA} / {AN} ) ) = {AN} )"),
        ("x", "syl3anc", "dz an c x0"),
        ("qed", "eqtrd", "b3 x"),
    ],
)

Z1 = "( A e. ZZ /\\ B e. NN /\\ ( A gcd B ) = 1 )"
Z2 = "( C e. ZZ /\\ D e. NN /\\ ( C gcd D ) = 1 )"
ZH = f"( ( {Z1} /\\ {Z2} ) /\\ ( A / B ) = ( C / D ) )"


def inj(fn, ref, x, y, s):
    """Steps proving ` ( ZH -> x = y ) ` from numerators or denominators."""
    return [
        (f"n1{s}", ref, "", f"|- ( {Z1} -> ( {fn} ` ( A / B ) ) = {x} )"),
        (f"m1{s}", "syl", f"h1 n1{s}"),
        (f"n2{s}", ref, "", f"|- ( {Z2} -> ( {fn} ` ( C / D ) ) = {y} )"),
        (f"m2{s}", "syl", f"h2 n2{s}"),
        (f"f{s}", "fveq2d", "e",
         f"|- ( {ZH} -> ( {fn} ` ( A / B ) ) = ( {fn} ` ( C / D ) ) )"),
        (f"g{s}", "eqtr3d", f"m1{s} f{s}"),
        (f"k{s}", "eqtrd", f"g{s} m2{s}"),
    ]


divnumdeninj = thm(
    "divnumdeninj", "Rat.div__int__inj", MLEM,
    "Two quotients in lowest terms with positive divisors are equal only if "
    "their dividends and their divisors are equal.  Compare ~ qnumdenbi .",
    f"|- ( {ZH} -> ( A = C /\\ B = D ) )",
    [
        ("h1", "simpll", "", f"|- ( {ZH} -> {Z1} )"),
        ("h2", "simplr", "", f"|- ( {ZH} -> {Z2} )"),
        ("e", "simpr", "", f"|- ( {ZH} -> ( A / B ) = ( C / D ) )"),
    ] + inj("numer", "numdivcoprm", "A", "C", "a")
      + inj("denom", "dendivcoprm", "B", "D", "b") + [
        ("qed", "jca", "ka kb"),
    ],
)

ALL = [
    qnumne0, qnumltden, qsubdendvds, qaddzden, qsubzden, zaddqden, numrecnn,
    denrecnn, qrecden, divnumdeninj,
]
