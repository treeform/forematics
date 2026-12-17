"""Numerators and denominators of rationals (Mathlib Rat num and den).

Ports sign facts of the numerator, the absolute value in lowest terms,
divisibility facts for denominators of sums and products, and the reduced
form of a coprime quotient, in the style of ~ qnumgt0 and ~ divnumden ."""
AUTHOR = "opus"
MDEF = "Mathlib.Data.Rat.Defs"
MLEM = "Mathlib.Data.Rat.Lemmas"
MORD = "Mathlib.Algebra.Order.Ring.Unbundled.Rat"

Q = "A e. QQ"
N = "( numer ` A )"
D = "( denom ` A )"
AN = "( abs ` ( numer ` A ) )"


def thm(label, lean, module, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


def nd(ctx, a="A", suffix=""):
    """Steps giving the numerator and denominator facts of ` a ` from
    ` ( ctx -> a e. QQ ) ` named q + suffix."""
    n = f"( numer ` {a} )"
    d = f"( denom ` {a} )"
    s = suffix
    return [
        (f"z{s}0", "qnumcl", "", f"|- ( {a} e. QQ -> {n} e. ZZ )"),
        (f"z{s}", "syl", f"q{s} z{s}0"),
        (f"d{s}0", "qdencl", "", f"|- ( {a} e. QQ -> {d} e. NN )"),
        (f"d{s}", "syl", f"q{s} d{s}0"),
        (f"nc{s}", "zcnd", f"z{s}"),
        (f"dc{s}", "nncnd", f"d{s}"),
        (f"dz{s}", "nnzd", f"d{s}"),
        (f"dn{s}", "nnne0d", f"d{s}"),
        (f"e{s}0", "qeqnumdivden", "", f"|- ( {a} e. QQ -> {a} = ( {n} / {d} ) )"),
        (f"e{s}", "syl", f"q{s} e{s}0"),
    ]


QID = [("q", "id", "", f"|- ( {Q} -> {Q} )")]

qnumeq0 = thm(
    "qnumeq0", "Rat.zero__iff__num__zero", MDEF,
    "A rational number is zero iff its canonical numerator is zero.  Compare "
    "~ qnumgt0 .",
    f"|- ( {Q} -> ( A = 0 <-> {N} = 0 ) )",
    QID + nd(Q) + [
        ("r1", "eqeq1d", "e", f"|- ( {Q} -> ( A = 0 <-> ( {N} / {D} ) = 0 ) )"),
        ("r2i", "diveq0", "",
         f"|- ( ( {N} e. CC /\\ {D} e. CC /\\ {D} =/= 0 ) -> "
         f"( ( {N} / {D} ) = 0 <-> {N} = 0 ) )"),
        ("r2", "syl3anc", "nc dc dn r2i"),
        ("qed", "bitrd", "r1 r2"),
    ],
)


def signthm(label, lean, text, rel, rhs, steps2, rhsn):
    """A comparison of a rational with ` rhs ` transferred to its numerator,
    by multiplying with the positive denominator."""
    return thm(
        label, lean, MORD, text,
        f"|- ( {Q} -> ( A {rel} {rhs} <-> {N} {rel} {rhsn} ) )",
        QID + nd(Q) + [
            ("a", "qre", "", f"|- ( {Q} -> A e. RR )"),
            ("dp", "nnrpd", "d"),
        ] + steps2 + [
            ("r1", "lemul1d" if rel == "<_" else "ltmul1d", "a b dp"),
            ("r2", "qmuldeneqnum", "", f"|- ( {Q} -> ( A x. {D} ) = {N} )"),
            ("r4", "breq12d", "r2 r3",
             f"|- ( {Q} -> ( ( A x. {D} ) {rel} ( {rhs} x. {D} ) <-> "
             f"{N} {rel} {rhsn} ) )"),
            ("qed", "bitrd", "r1 r4"),
        ],
    )


ZERO = [
    ("b", "0red", "", f"|- ( {Q} -> 0 e. RR )"),
    ("r3", "mul02d", "dc"),
]
ONE = [
    ("b", "1red", "", f"|- ( {Q} -> 1 e. RR )"),
    ("r3", "mullidd", "dc"),
]

qnumle0 = signthm(
    "qnumle0", "Rat.num__nonpos",
    "A rational number is nonpositive iff its canonical numerator is.  "
    "Compare ~ qnumgt0 .",
    "<_", "0", ZERO, "0",
)

qnumlt0 = signthm(
    "qnumlt0", "Rat.num__neg",
    "A rational number is negative iff its canonical numerator is.  Compare "
    "~ qnumgt0 .",
    "<", "0", ZERO, "0",
)

qnumleden = signthm(
    "qnumleden", "Rat.num__le__denom__iff",
    "A rational number is at most one iff its canonical numerator is at most "
    "its canonical denominator.  Compare ~ qnumgt0 .",
    "<_", "1", ONE, D,
)

qabsnumden = thm(
    "qabsnumden", "Rat.abs__def", MORD,
    "The absolute value of a rational number is the absolute value of its "
    "canonical numerator over its canonical denominator.  Compare "
    "~ qeqnumdivden .",
    f"|- ( {Q} -> ( abs ` A ) = ( {AN} / {D} ) )",
    QID + nd(Q) + [
        ("r1", "fveq2d", "e",
         f"|- ( {Q} -> ( abs ` A ) = ( abs ` ( {N} / {D} ) ) )"),
        ("r2", "absdivd", "nc dc dn"),
        ("dr", "nnred", "d"),
        ("dnn", "nnnn0d", "d"),
        ("dge", "nn0ge0d", "dnn"),
        ("r3", "absidd", "dr dge"),
        ("r4", "oveq2d", "r3",
         f"|- ( {Q} -> ( {AN} / ( abs ` {D} ) ) = ( {AN} / {D} ) )"),
        ("qed", "3eqtrd", "r1 r2 r4"),
    ],
)

qabscl = thm(
    "qabscl", None, MORD,
    "Closure of absolute value for rational numbers.  Compare ~ qnegcl .",
    f"|- ( {Q} -> ( abs ` A ) e. QQ )",
    QID + nd(Q) + [
        ("r1", "qabsnumden", "", f"|- ( {Q} -> ( abs ` A ) = ( {AN} / {D} ) )"),
        ("za0", "zabscl", "", f"|- ( {N} e. ZZ -> {AN} e. ZZ )"),
        ("za", "syl", "z za0"),
        ("r2i", "znq", "",
         f"|- ( ( {AN} e. ZZ /\\ {D} e. NN ) -> ( {AN} / {D} ) e. QQ )"),
        ("r2", "syl2anc", "za d r2i"),
        ("qed", "eqeltrd", "r1 r2"),
    ],
)

AA = "( abs ` A )"
NDABS = (f"( ( numer ` {AA} ) = {AN} /\\ ( denom ` {AA} ) = {D} )")


def absthm(label, lean, text, concl, last):
    """Numerator or denominator of the absolute value, from ~ qnumdenbi ."""
    return thm(
        label, lean, MORD, text, f"|- ( {Q} -> {concl} )",
        QID + nd(Q) + [
            ("aq", "qabscl", "", f"|- ( {Q} -> {AA} e. QQ )"),
            ("za0", "zabscl", "", f"|- ( {N} e. ZZ -> {AN} e. ZZ )"),
            ("za", "syl", "z za0"),
            ("g1i", "gcdabs1", "",
             f"|- ( ( {N} e. ZZ /\\ {D} e. ZZ ) -> "
             f"( {AN} gcd {D} ) = ( {N} gcd {D} ) )"),
            ("g1", "syl2anc", "z dz g1i"),
            ("g2", "qnumdencoprm", "",
             f"|- ( {Q} -> ( {N} gcd {D} ) = 1 )"),
            ("g3", "eqtrd", "g1 g2"),
            ("r1", "qabsnumden", "",
             f"|- ( {Q} -> {AA} = ( {AN} / {D} ) )"),
            ("c", "jca", "g3 r1"),
            ("bi0", "qnumdenbi", "",
             f"|- ( ( {AA} e. QQ /\\ {AN} e. ZZ /\\ {D} e. NN ) -> "
             f"( ( ( {AN} gcd {D} ) = 1 /\\ {AA} = ( {AN} / {D} ) ) "
             f"<-> {NDABS} ) )"),
            ("bi", "syl3anc", "aq za d bi0"),
            ("r", "mpbid", "c bi"),
            ("qed", last, "r"),
        ],
    )


numabs = absthm(
    "numabs", "Rat.num__abs__eq__abs__num",
    "The canonical numerator of the absolute value of a rational number is "
    "the absolute value of its canonical numerator.  Compare ~ numsq .",
    f"( numer ` {AA} ) = {AN}", "simpld",
)

denabs = absthm(
    "denabs", "Rat.den__abs__eq__den",
    "The canonical denominator of the absolute value of a rational number is "
    "its canonical denominator.  Compare ~ densq .",
    f"( denom ` {AA} ) = {D}", "simprd",
)

ZN = "( A e. ZZ /\\ B e. NN )"
G = "( A gcd B )"

divnumdvds = thm(
    "divnumdvds", "Rat.num__dvd", MLEM,
    "The canonical numerator of a quotient of integers divides the "
    "dividend.  Compare ~ divnumden .",
    f"|- ( {ZN} -> ( numer ` ( A / B ) ) || A )",
    [
        ("a", "simpl", "", f"|- ( {ZN} -> A e. ZZ )"),
        ("b", "simpr", "", f"|- ( {ZN} -> B e. NN )"),
        ("bz", "nnzd", "b"),
        ("b0", "nnne0d", "b"),
        ("gi", "gcd2n0cl", "",
         f"|- ( ( A e. ZZ /\\ B e. ZZ /\\ B =/= 0 ) -> {G} e. NN )"),
        ("g", "syl3anc", "a bz b0 gi"),
        ("qi", "divgcdz", "",
         f"|- ( ( A e. ZZ /\\ B e. ZZ /\\ B =/= 0 ) -> ( A / {G} ) e. ZZ )"),
        ("qz", "syl3anc", "a bz b0 qi"),
        ("gz", "nnzd", "g"),
        ("mi", "dvdsmul1", "",
         f"|- ( ( ( A / {G} ) e. ZZ /\\ {G} e. ZZ ) -> "
         f"( A / {G} ) || ( ( A / {G} ) x. {G} ) )"),
        ("m", "syl2anc", "qz gz mi"),
        ("ac", "zcnd", "a"),
        ("gc", "nncnd", "g"),
        ("g0", "nnne0d", "g"),
        ("e", "divcan1d", "ac gc g0"),
        ("m2", "breqtrd", "m e"),
        ("n0", "divnumden", "",
         f"|- ( {ZN} -> ( ( numer ` ( A / B ) ) = ( A / {G} ) /\\ "
         f"( denom ` ( A / B ) ) = ( B / {G} ) ) )"),
        ("n1", "simpld", "n0"),
        ("qed", "eqbrtrd", "n1 m2"),
    ],
)

divdendvds = thm(
    "divdendvds", "Rat.den__dvd", MLEM,
    "The canonical denominator of a quotient of integers divides the "
    "divisor.  Compare ~ divdenle .",
    f"|- ( {ZN} -> ( denom ` ( A / B ) ) || B )",
    [
        ("a", "simpl", "", f"|- ( {ZN} -> A e. ZZ )"),
        ("b", "simpr", "", f"|- ( {ZN} -> B e. NN )"),
        ("bz", "nnzd", "b"),
        ("b0", "nnne0d", "b"),
        ("gi", "gcd2n0cl", "",
         f"|- ( ( A e. ZZ /\\ B e. ZZ /\\ B =/= 0 ) -> {G} e. NN )"),
        ("g", "syl3anc", "a bz b0 gi"),
        ("qi", "divgcdnnr", "",
         f"|- ( ( B e. NN /\\ A e. ZZ ) -> ( B / {G} ) e. NN )"),
        ("qn", "syl2anc", "b a qi"),
        ("qz", "nnzd", "qn"),
        ("gz", "nnzd", "g"),
        ("mi", "dvdsmul1", "",
         f"|- ( ( ( B / {G} ) e. ZZ /\\ {G} e. ZZ ) -> "
         f"( B / {G} ) || ( ( B / {G} ) x. {G} ) )"),
        ("m", "syl2anc", "qz gz mi"),
        ("bc", "nncnd", "b"),
        ("gc", "nncnd", "g"),
        ("g0", "nnne0d", "g"),
        ("e", "divcan1d", "bc gc g0"),
        ("m2", "breqtrd", "m e"),
        ("n0", "divnumden", "",
         f"|- ( {ZN} -> ( ( numer ` ( A / B ) ) = ( A / {G} ) /\\ "
         f"( denom ` ( A / B ) ) = ( B / {G} ) ) )"),
        ("n1", "simprd", "n0"),
        ("qed", "eqbrtrd", "n1 m2"),
    ],
)

QQ2 = "( A e. QQ /\\ B e. QQ )"
NA, DA = "( numer ` A )", "( denom ` A )"
NB, DB = "( numer ` B )", "( denom ` B )"
DD = f"( {DA} x. {DB} )"


def twoq():
    """Numerator and denominator facts of ` A ` and ` B ` under ~ QQ2 ."""
    return [
        ("q", "simpl", "", f"|- ( {QQ2} -> A e. QQ )"),
        ("qb", "simpr", "", f"|- ( {QQ2} -> B e. QQ )"),
    ] + nd(QQ2) + nd(QQ2, "B", "b")


def denop(label, lean, text, op, ref, num):
    """The denominator of ` ( A op B ) ` divides the product of the
    denominators; ` num ` is the numerator that ` ref ` produces."""
    return thm(
        label, lean, MLEM, text,
        f"|- ( {QQ2} -> ( denom ` ( A {op} B ) ) || {DD} )",
        twoq() + [
            ("r1", "oveq12d", "e eb",
             f"|- ( {QQ2} -> ( A {op} B ) = "
             f"( ( {NA} / {DA} ) {op} ( {NB} / {DB} ) ) )"),
            ("r2", ref, "nc dc ncb dcb dn dnb"),
            ("r3", "eqtrd", "r1 r2"),
            ("r4", "fveq2d", "r3",
             f"|- ( {QQ2} -> ( denom ` ( A {op} B ) ) = "
             f"( denom ` ( {num} / {DD} ) ) )"),
        ] + numz(op) + [
            ("pn", "nnmulcld", "d db"),
            ("r5i", "divdendvds", "",
             f"|- ( ( {num} e. ZZ /\\ {DD} e. NN ) -> "
             f"( denom ` ( {num} / {DD} ) ) || {DD} )"),
            ("r5", "syl2anc", "xz pn r5i"),
            ("qed", "eqbrtrd", "r4 r5"),
        ],
    )


def numz(op):
    """Integrality of the numerator built by ~ divadddivd or ~ divmuldivd ."""
    if op == "x.":
        return [("xz", "zmulcld", "z zb")]
    return [
        ("x1", "zmulcld", "z dzb"),
        ("x2", "zmulcld", "zb dz"),
        ("xz", "zaddcld", "x1 x2"),
    ]


qadddendvds = denop(
    "qadddendvds", "Rat.add__den__dvd",
    "The canonical denominator of a sum of rationals divides the product of "
    "their canonical denominators.  Compare ~ divdenle .",
    "+", "divadddivd", f"( ( {NA} x. {DB} ) + ( {NB} x. {DA} ) )",
)

qmuldendvds = denop(
    "qmuldendvds", "Rat.mul__den__dvd",
    "The canonical denominator of a product of rationals divides the product "
    "of their canonical denominators.  Compare ~ divdenle .",
    "x.", "divmuldivd", f"( {NA} x. {NB} )",
)

ZZN = "( M e. ZZ /\\ N e. ZZ /\\ N =/= 0 )"

divden1b = thm(
    "divden1b", "Rat.den__div__intCast__eq__one__iff", MLEM,
    "The canonical denominator of a quotient of integers is one iff the "
    "divisor divides the dividend.  Compare ~ qden1elz and ~ dvdsval2 .",
    f"|- ( {ZZN} -> ( ( denom ` ( M / N ) ) = 1 <-> N || M ) )",
    [
        ("m", "simp1", "", f"|- ( {ZZN} -> M e. ZZ )"),
        ("n", "simp2", "", f"|- ( {ZZN} -> N e. ZZ )"),
        ("n0", "simp3", "", f"|- ( {ZZN} -> N =/= 0 )"),
        ("mq0", "zq", "", "|- ( M e. ZZ -> M e. QQ )"),
        ("mq", "syl", "m mq0"),
        ("nq0", "zq", "", "|- ( N e. ZZ -> N e. QQ )"),
        ("nq", "syl", "n nq0"),
        ("di", "qdivcl", "",
         "|- ( ( M e. QQ /\\ N e. QQ /\\ N =/= 0 ) -> ( M / N ) e. QQ )"),
        ("dq", "syl3anc", "mq nq n0 di"),
        ("r1i", "qden1elz", "",
         "|- ( ( M / N ) e. QQ -> "
         "( ( denom ` ( M / N ) ) = 1 <-> ( M / N ) e. ZZ ) )"),
        ("r1", "syl", "dq r1i"),
        ("r2i", "dvdsval2", "",
         "|- ( ( N e. ZZ /\\ N =/= 0 /\\ M e. ZZ ) -> "
         "( N || M <-> ( M / N ) e. ZZ ) )"),
        ("r2", "syl3anc", "n n0 m r2i"),
        ("qed", "bitr4d", "r1 r2"),
    ],
)

ZNC = "( A e. ZZ /\\ B e. NN /\\ ( A gcd B ) = 1 )"
NDQ = "( ( numer ` ( A / B ) ) = A /\\ ( denom ` ( A / B ) ) = B )"


def copthm(label, lean, text, concl, last):
    """Numerator or denominator of a quotient in lowest terms."""
    return thm(
        label, lean, MLEM, text, f"|- ( {ZNC} -> {concl} )",
        [
            ("a", "simp1", "", f"|- ( {ZNC} -> A e. ZZ )"),
            ("b", "simp2", "", f"|- ( {ZNC} -> B e. NN )"),
            ("g", "simp3", "", f"|- ( {ZNC} -> ( A gcd B ) = 1 )"),
            ("qi", "znq", "", "|- ( ( A e. ZZ /\\ B e. NN ) -> "
             "( A / B ) e. QQ )"),
            ("q", "syl2anc", "a b qi"),
            ("e", "eqidd", "", f"|- ( {ZNC} -> ( A / B ) = ( A / B ) )"),
            ("c", "jca", "g e"),
            ("bi0", "qnumdenbi", "",
             f"|- ( ( ( A / B ) e. QQ /\\ A e. ZZ /\\ B e. NN ) -> "
             f"( ( ( A gcd B ) = 1 /\\ ( A / B ) = ( A / B ) ) <-> {NDQ} ) )"),
            ("bi", "syl3anc", "q a b bi0"),
            ("r", "mpbid", "c bi"),
            ("qed", last, "r"),
        ],
    )


numdivcoprm = copthm(
    "numdivcoprm", "Rat.num__div__eq__of__coprime",
    "The canonical numerator of a quotient in lowest terms is the dividend.  "
    "Compare ~ qnumdenbi and ~ divnumden .",
    "( numer ` ( A / B ) ) = A", "simpld",
)

dendivcoprm = copthm(
    "dendivcoprm", "Rat.den__div__eq__of__coprime",
    "The canonical denominator of a quotient in lowest terms is the divisor.  "
    "Compare ~ qnumdenbi and ~ divnumden .",
    "( denom ` ( A / B ) ) = B", "simprd",
)

ALL = [
    qnumeq0, qnumle0, qnumlt0, qnumleden, qabsnumden, qabscl, numabs, denabs,
    divnumdvds, divdendvds, qadddendvds, qmuldendvds, divden1b, numdivcoprm,
    dendivcoprm,
]
