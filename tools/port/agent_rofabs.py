"""Squares, absolute values, maximum and minimum of real numbers."""
AUTHOR = "opus"
MRING = "Mathlib.Algebra.Order.Ring.Unbundled.Basic"
MRABS = "Mathlib.Algebra.Order.Ring.Abs"
MMON = "Mathlib.Algebra.Order.Monoid.Unbundled.MinMax"
MGRP = "Mathlib.Algebra.Order.Group.MinMax"
MGABS = "Mathlib.Algebra.Order.Group.Unbundled.Abs"

MAX = "if ( A <_ B , B , A )"
MIN = "if ( A <_ B , A , B )"
T = "( 2 x. ( A x. B ) )"
S = "( ( A ^ 2 ) + ( B ^ 2 ) )"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


AB = [("a", h("A")), ("b", h("B"))]
ABC = AB + [("c", h("C"))]


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


def two(name):
    """Returns steps giving ` 2 e. RR ` in deduction form."""
    return [
        (name + "i", "2re", "", "|- 2 e. RR"),
        (name, "a1i", name + "i", "|- ( ph -> 2 e. RR )"),
    ]


def squares():
    """Returns steps for the squares of A and B and the product term."""
    return two("t") + [
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("a2", "resqcld", "a"),
        ("b2", "resqcld", "b"),
        ("a2c", "recnd", "a2"),
        ("b2c", "recnd", "b2"),
        ("ab", "remulcld", "a b"),
        ("tab", "remulcld", "t ab"),
        ("tabc", "recnd", "tab"),
        ("s", "readdcld", "a2 b2"),
    ]


sqaddge2muld = thm(
    "sqaddge2muld", "two__mul__le__add__sq", MRING,
    "Twice a product of two reals is at most the sum of their squares, the "
    "squared form of the arithmetic mean-geometric mean inequality.  "
    "Compare ~ amgm2 .",
    AB,
    f"|- ( ph -> {T} <_ {S} )",
    squares() + [
        ("d", "resubcld", "a b"),
        ("g", "sqge0d", "d"),
        ("bi", "binom2sub", "", "|- ( ( A e. CC /\\ B e. CC ) -> "
         "( ( A - B ) ^ 2 ) = ( ( ( A ^ 2 ) - ( 2 x. ( A x. B ) ) ) + "
         "( B ^ 2 ) ) )"),
        ("e1", "syl2anc", "ac bc bi"),
        ("e2", "addsubd", "a2c b2c tabc"),
        ("e3", "eqtr4d", "e1 e2"),
        ("g2", "breqtrd", "g e3"),
        ("g3", "subge0d", "s tab"),
        ("g4", "mpbid", "g2 g3"),
    ],
)

addsqge4muld = thm(
    "addsqge4muld", "four__mul__le__sq__add", MRING,
    "Four times a product of two reals is at most the square of their sum.",
    AB,
    "|- ( ph -> ( 4 x. ( A x. B ) ) <_ ( ( A + B ) ^ 2 ) )",
    squares() + [
        ("s1", "sqaddge2muld", "a b"),
        ("s2", "leadd1d", "tab s tab"),
        ("s3", "mpbid", "s1 s2"),
        ("e1", "add32d", "a2c b2c tabc"),
        ("e2", "binom2d", "ac bc"),
        ("e3", "eqtr4d", "e2 e1"),
        ("abc", "mulcld", "ac bc"),
        ("tc", "2cnd", "", "|- ( ph -> 2 e. CC )"),
        ("f1", "2timesd", "tabc"),
        ("f2", "mulassd", "tc tc abc"),
        ("f3", "2t2e4", "", "|- ( 2 x. 2 ) = 4"),
        ("f4", "oveq1i", "f3",
         "|- ( ( 2 x. 2 ) x. ( A x. B ) ) = ( 4 x. ( A x. B ) )"),
        ("f5", "a1i", "f4", "|- ( ph -> ( ( 2 x. 2 ) x. ( A x. B ) ) = "
         "( 4 x. ( A x. B ) ) )"),
        ("f6", "eqtr3d", "f5 f2"),
        ("f7", "eqtrd", "f6 f1"),
        ("f8", "3brtr4d", "s3 f7 e3"),
    ],
)


def sqabs(rel, label, lean, base, text):
    """Returns the comparison of squares through absolute values."""
    return thm(
        label, lean, MRABS, text, AB,
        f"|- ( ph -> ( ( A ^ 2 ) {rel} ( B ^ 2 ) <-> "
        f"( abs ` A ) {rel} ( abs ` B ) ) )",
        [
            ("ac", "recnd", "a"),
            ("bc", "recnd", "b"),
            ("aa", "abscld", "ac"),
            ("ba", "abscld", "bc"),
            ("a0", "absge0d", "ac"),
            ("b0", "absge0d", "bc"),
            ("s1", base, "aa ba a0 b0"),
            ("q1", "absresq", "",
             "|- ( A e. RR -> ( ( abs ` A ) ^ 2 ) = ( A ^ 2 ) )"),
            ("e1", "syl", "a q1"),
            ("q2", "absresq", "",
             "|- ( B e. RR -> ( ( abs ` B ) ^ 2 ) = ( B ^ 2 ) )"),
            ("e2", "syl", "b q2"),
            ("s2", "breq12d", "e1 e2",
             f"|- ( ph -> ( ( ( abs ` A ) ^ 2 ) {rel} ( ( abs ` B ) ^ 2 ) "
             f"<-> ( A ^ 2 ) {rel} ( B ^ 2 ) ) )"),
            ("s3", "bitrd", "s1 s2"),
            ("s4", "bicomd", "s3"),
        ],
    )


sqabsled = sqabs(
    "<_", "sqabsled", "sq__le__sq", "le2sqd",
    "Compare squares of reals through their absolute values.  Compare "
    "~ sqabs and ~ le2sqd .",
)
sqabsltd = sqabs(
    "<", "sqabsltd", "sq__lt__sq", "lt2sqd",
    "Compare squares of reals strictly through their absolute values.  "
    "This strengthens ~ abslt2sqd , which is in a mathbox, to an "
    "equivalence.  Compare ~ lt2sqd .",
)

sqabsle1d = thm(
    "sqabsle1d", "sq__le__one__iff__abs__le__one", MRABS,
    "The square of a real is at most one exactly when its absolute value "
    "is at most one.",
    [("a", h("A"))],
    "|- ( ph -> ( ( A ^ 2 ) <_ 1 <-> ( abs ` A ) <_ 1 ) )",
    [
        ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
        ("s1", "sqabsled", "a o"),
        ("q1", "sq1", "", "|- ( 1 ^ 2 ) = 1"),
        ("e1", "a1i", "q1", "|- ( ph -> ( 1 ^ 2 ) = 1 )"),
        ("q2", "abs1", "", "|- ( abs ` 1 ) = 1"),
        ("e2", "a1i", "q2", "|- ( ph -> ( abs ` 1 ) = 1 )"),
        ("s2", "breq2d", "e1",
         "|- ( ph -> ( ( A ^ 2 ) <_ ( 1 ^ 2 ) <-> ( A ^ 2 ) <_ 1 ) )"),
        ("s3", "breq2d", "e2", "|- ( ph -> ( ( abs ` A ) <_ ( abs ` 1 ) "
         "<-> ( abs ` A ) <_ 1 ) )"),
        ("s4", "3bitr3d", "s1 s2 s3"),
    ],
)


def maxadd(label, lean, keep, text):
    """Returns the theorem moving an added constant out of max or min."""
    big, small = ("B", "A") if keep == "max" else ("A", "B")
    inner = f"if ( A <_ B , {big} , {small} )"
    return thm(
        label, lean, MMON, text, ABC,
        f"|- ( ph -> if ( ( A + C ) <_ ( B + C ) , ( {big} + C ) , "
        f"( {small} + C ) ) = ( {inner} + C ) )",
        [
            ("s1", "leadd1d", "a b c"),
            ("s2", "ifbid", "s1",
             f"|- ( ph -> if ( A <_ B , ( {big} + C ) , ( {small} + C ) ) "
             f"= if ( ( A + C ) <_ ( B + C ) , ( {big} + C ) , "
             f"( {small} + C ) ) )"),
            ("s3", "ovif", "",
             f"|- ( {inner} + C ) = if ( A <_ B , ( {big} + C ) , "
             f"( {small} + C ) )"),
            ("s4", "a1i", "s3",
             f"|- ( ph -> ( {inner} + C ) = if ( A <_ B , ( {big} + C ) , "
             f"( {small} + C ) ) )"),
            ("s5", "eqtr2d", "s4 s2"),
        ],
    )


maxadd1d = maxadd(
    "maxadd1d", "max__add__add__right", "max",
    "Adding the same real to two reals adds it to their maximum.  Compare "
    "~ leadd1d .",
)
minadd1d = maxadd(
    "minadd1d", "min__add__add__right", "min",
    "Adding the same real to two reals adds it to their minimum.  Compare "
    "~ leadd1d .",
)


def ctx(cond, name, hyp, stmt):
    """Returns an ` adantr ` step in the context of a case split."""
    return (name, "adantr", hyp, f"|- ( ( ph /\\ {cond} ) -> {stmt} )")


NC = "-u A <_ -u B"
maxnegd = thm(
    "maxnegd", "max__neg__neg", MGRP,
    "The maximum of the negatives of two reals is the negative of their "
    "minimum.",
    AB,
    f"|- ( ph -> if ( {NC} , -u B , -u A ) = -u {MIN} )",
    [
        ("t1", "simpr", "", f"|- ( ( ph /\\ {NC} ) -> {NC} )"),
        ctx(NC, "at", "a", "A e. RR"),
        ctx(NC, "bt", "b", "B e. RR"),
        ("t2", "lenegd", "bt at"),
        ("t3", "mpbird", "t1 t2"),
        ("ax", "rexrd", "at"),
        ("bx", "rexrd", "bt"),
        ("t4", "xrmineq", "", "|- ( ( A e. RR* /\\ B e. RR* /\\ B <_ A ) "
         f"-> {MIN} = B )"),
        ("t5", "syl3anc", "ax bx t3 t4"),
        ("t6", "negeqd", "t5"),
        ("t7", "eqcomd", "t6"),
        ("f1", "simpr", "", f"|- ( ( ph /\\ -. {NC} ) -> -. {NC} )"),
        ctx("-. " + NC, "af", "a", "A e. RR"),
        ctx("-. " + NC, "bf", "b", "B e. RR"),
        ("am", "renegcld", "af"),
        ("bm", "renegcld", "bf"),
        ("f2", "ltnled", "bm am"),
        ("f3", "mpbird", "f1 f2"),
        ("f4", "ltnegd", "af bf"),
        ("f5", "mpbird", "f3 f4"),
        ("f6", "ltled", "af bf f5"),
        ("f7", "iftrued", "f6",
         f"|- ( ( ph /\\ -. {NC} ) -> {MIN} = A )"),
        ("f8", "negeqd", "f7"),
        ("f9", "eqcomd", "f8"),
        ("s", "ifeqda", "t7 f9"),
    ],
)

minaddmaxd = thm(
    "minaddmaxd", "min__add__max", MMON,
    "The sum of the minimum and the maximum of two reals is their sum.",
    AB,
    f"|- ( ph -> ( {MIN} + {MAX} ) = ( A + B ) )",
    [
        ("s1", "ovif12", "", f"|- ( {MIN} + {MAX} ) = "
         "if ( A <_ B , ( A + B ) , ( B + A ) )"),
        ("s2", "a1i", "s1", f"|- ( ph -> ( {MIN} + {MAX} ) = "
         "if ( A <_ B , ( A + B ) , ( B + A ) ) )"),
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("s3", "addcomd", "bc ac"),
        ("s4", "ifeq2d", "s3",
         "|- ( ph -> if ( A <_ B , ( A + B ) , ( B + A ) ) = "
         "if ( A <_ B , ( A + B ) , ( A + B ) ) )"),
        ("s5", "ifid", "",
         "|- if ( A <_ B , ( A + B ) , ( A + B ) ) = ( A + B )"),
        ("s6", "a1i", "s5",
         "|- ( ph -> if ( A <_ B , ( A + B ) , ( A + B ) ) = ( A + B ) )"),
        ("s7", "3eqtrd", "s2 s4 s6"),
    ],
)

LE = "A <_ B"
maxsubmind = thm(
    "maxsubmind", "max__sub__min__eq__abs'", MGABS,
    "The maximum minus the minimum of two reals is the absolute value of "
    "their difference.  Compare ~ absmax .",
    AB,
    f"|- ( ph -> ( {MAX} - {MIN} ) = ( abs ` ( A - B ) ) )",
    [
        ("s1", "ovif12", "", f"|- ( {MAX} - {MIN} ) = "
         "if ( A <_ B , ( B - A ) , ( A - B ) )"),
        ("s2", "a1i", "s1", f"|- ( ph -> ( {MAX} - {MIN} ) = "
         "if ( A <_ B , ( B - A ) , ( A - B ) ) )"),
        ("t1", "simpr", "", f"|- ( ( ph /\\ {LE} ) -> {LE} )"),
        ctx(LE, "at", "a", "A e. RR"),
        ctx(LE, "bt", "b", "B e. RR"),
        ("t2", "abssuble0d", "at bt t1"),
        ("t3", "eqcomd", "t2"),
        ("f1", "simpr", "", f"|- ( ( ph /\\ -. {LE} ) -> -. {LE} )"),
        ctx("-. " + LE, "af", "a", "A e. RR"),
        ctx("-. " + LE, "bf", "b", "B e. RR"),
        ("f2", "ltnled", "bf af"),
        ("f3", "mpbird", "f1 f2"),
        ("f4", "ltled", "bf af f3"),
        ("f5", "abssubge0d", "bf af f4"),
        ("f6", "eqcomd", "f5"),
        ("s3", "ifeqda", "t3 f6"),
        ("s4", "eqtrd", "s2 s3"),
    ],
)

MC = "if ( ( A x. C ) <_ ( B x. C ) , ( B x. C ) , ( A x. C ) )"
maxmul1d = thm(
    "maxmul1d", "max__mul__of__nonneg", MRING,
    "Multiplying the maximum of two reals by a nonnegative real gives the "
    "maximum of the products.  Compare ~ lemul1ad .",
    ABC + [("p", "|- ( ph -> 0 <_ C )")],
    f"|- ( ph -> ( {MAX} x. C ) = {MC} )",
    [
        ("s1", "ovif", "", f"|- ( {MAX} x. C ) = "
         "if ( A <_ B , ( B x. C ) , ( A x. C ) )"),
        ("s2", "a1i", "s1", f"|- ( ph -> ( {MAX} x. C ) = "
         "if ( A <_ B , ( B x. C ) , ( A x. C ) ) )"),
        ("t1", "simpr", "", f"|- ( ( ph /\\ {LE} ) -> {LE} )"),
        ctx(LE, "at", "a", "A e. RR"),
        ctx(LE, "bt", "b", "B e. RR"),
        ctx(LE, "ct", "c", "C e. RR"),
        ctx(LE, "pt", "p", "0 <_ C"),
        ("t2", "lemul1ad", "at bt ct pt t1"),
        ("t3", "iftrued", "t2", f"|- ( ( ph /\\ {LE} ) -> {MC} = "
         "( B x. C ) )"),
        ("t4", "eqcomd", "t3"),
        ("f1", "simpr", "", f"|- ( ( ph /\\ -. {LE} ) -> -. {LE} )"),
        ctx("-. " + LE, "af", "a", "A e. RR"),
        ctx("-. " + LE, "bf", "b", "B e. RR"),
        ctx("-. " + LE, "cf", "c", "C e. RR"),
        ctx("-. " + LE, "pf", "p", "0 <_ C"),
        ("f2", "ltnled", "bf af"),
        ("f3", "mpbird", "f1 f2"),
        ("f4", "ltled", "bf af f3"),
        ("f5", "lemul1ad", "bf af cf pf f4"),
        ("acr", "remulcld", "af cf"),
        ("bcr", "remulcld", "bf cf"),
        ("acx", "rexrd", "acr"),
        ("bcx", "rexrd", "bcr"),
        ("f6", "xrmaxeq", "", "|- ( ( ( A x. C ) e. RR* /\\ "
         "( B x. C ) e. RR* /\\ ( B x. C ) <_ ( A x. C ) ) -> "
         f"{MC} = ( A x. C ) )"),
        ("f7", "syl3anc", "acx bcx f5 f6"),
        ("f8", "eqcomd", "f7"),
        ("s3", "ifeqda", "t4 f8"),
        ("s4", "eqtrd", "s2 s3"),
    ],
)


def maxbound(n, p, q, hp, hq):
    """Returns steps proving ` max ( p , C ) <_ ( max ( q , C ) + D ) `.

    Here D is ` ( abs ` ( p - q ) ) `; the last step is named n + "17".
    """
    mp = f"if ( {p} <_ C , C , {p} )"
    mq = f"if ( {q} <_ C , C , {q} )"
    d = f"( abs ` ( {p} - {q} ) )"
    z = f"( {mq} + {d} )"
    return [
        (n + "pq", "resubcld", f"{hp} {hq}"),
        (n + "pqc", "recnd", n + "pq"),
        (n + "d", "abscld", n + "pqc"),
        (n + "1", "leabsd", n + "pq"),
        (n + "2", "lesubadd2d", f"{hp} {hq} {n}d"),
        (n + "3", "mpbid", f"{n}1 {n}2"),
        (n + "mq", "ifcld", f"c {hq}", f"|- ( ph -> {mq} e. RR )"),
        (n + "4", "max1", "", f"|- ( ( {q} e. RR /\\ C e. RR ) -> "
         f"{q} <_ {mq} )"),
        (n + "5", "syl2anc", f"{hq} c {n}4"),
        (n + "6", "leadd1d", f"{hq} {n}mq {n}d"),
        (n + "7", "mpbid", f"{n}5 {n}6"),
        (n + "qd", "readdcld", f"{hq} {n}d"),
        (n + "z", "readdcld", f"{n}mq {n}d"),
        (n + "8", "letrd", f"{hp} {n}qd {n}z {n}3 {n}7"),
        (n + "9", "max2", "", f"|- ( ( {q} e. RR /\\ C e. RR ) -> "
         f"C <_ {mq} )"),
        (n + "10", "syl2anc", f"{hq} c {n}9"),
        (n + "11", "absge0d", n + "pqc"),
        (n + "12", "addge01d", f"{n}mq {n}d"),
        (n + "13", "mpbid", f"{n}11 {n}12"),
        (n + "14", "letrd", f"c {n}mq {n}z {n}10 {n}13"),
        (n + "15", "maxle", "", f"|- ( ( {p} e. RR /\\ C e. RR /\\ "
         f"{z} e. RR ) -> ( {mp} <_ {z} <-> ( {p} <_ {z} /\\ "
         f"C <_ {z} ) ) )"),
        (n + "16", "syl3anc", f"{hp} c {n}z {n}15"),
        (n + "17", "mpbir2and", f"{n}8 {n}14 {n}16"),
    ]


X = "if ( A <_ C , C , A )"
Y = "if ( B <_ C , C , B )"
absmaxdifled = thm(
    "absmaxdifled", "abs__max__sub__max__le__abs", MGRP,
    "Taking the maximum with a fixed real does not increase distances.",
    ABC,
    f"|- ( ph -> ( abs ` ( {X} - {Y} ) ) <_ ( abs ` ( A - B ) ) )",
    maxbound("u", "A", "B", "a", "b")
    + maxbound("v", "B", "A", "b", "a")
    + [
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("e1", "abssubd", "bc ac"),
        ("e2", "oveq2d", "e1",
         f"|- ( ph -> ( {X} + ( abs ` ( B - A ) ) ) = "
         f"( {X} + ( abs ` ( A - B ) ) ) )"),
        ("w", "breqtrd", "v17 e2"),
        ("x", "ifcld", "c a", f"|- ( ph -> {X} e. RR )"),
        ("y", "ifcld", "c b", f"|- ( ph -> {Y} e. RR )"),
        ("w2", "lesubaddd", "y ud x"),
        ("w3", "mpbird", "w w2"),
        ("w4", "absdifled", "x y ud"),
        ("w5", "mpbir2and", "w3 u17 w4"),
    ],
)

ALL = [
    sqaddge2muld, addsqge4muld, sqabsled, sqabsltd, sqabsle1d, maxadd1d,
    minadd1d, maxnegd, minaddmaxd, maxsubmind, maxmul1d, absmaxdifled,
]
