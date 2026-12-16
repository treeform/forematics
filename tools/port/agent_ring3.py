"""Powers of negatives and squares in rings, from Mathlib.

Powers in a ring are group multiples in its multiplicative monoid,
` .^ = ( .g ` ( mulGrp ` R ) ) `, so ` ( 2 .^ X ) ` is Lean's ` a ^ 2 `.
"""
AUTHOR = "opus"
RCOMM = "Mathlib.Algebra.Ring.Commute"
MG = "( mulGrp ` R )"
POW = f"( .g ` {MG} )"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "t": "|- .x. = ( .r ` R )",
    "p": "|- .+ = ( +g ` R )",
    "m": "|- .- = ( -g ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "0": "|- .0. = ( 0g ` R )",
    "n": "|- N = ( invg ` R )",
    "e": f"|- .^ = {POW}",
    "r": "|- ( ph -> R e. Ring )",
    "c": "|- ( ph -> R e. CRing )",
    "dm": "|- ( ph -> R e. Domn )",
    "id": "|- ( ph -> R e. IDomn )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "k": "|- ( ph -> K e. NN0 )",
    "xy": "|- ( ph -> ( X .x. Y ) = ( Y .x. X ) )",
}

# Internal stand-ins for symbols that do not occur in a statement.
BS = "( Base ` R )"
T = "( .r ` R )"
PL = "( +g ` R )"
MI = "( -g ` R )"
ZR = "( 0g ` R )"
NG = "( invg ` R )"
UN = "( Unit ` R )"
N1 = "( N ` .1. )"


def thm(label, lean, text, hyps, concl, steps):
    """Packs one theorem in deduction form."""
    return dict(
        label=label, lean=lean, module=RCOMM, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


def mgp(mul=".x.", b="b", t="t"):
    """Supplies the base set and operation of the multiplicative monoid."""
    return eqid("mg", MG) + [
        ("mb", "mgpbas", f"mg {b}"),
        ("mp", "mgpplusg", f"mg {t}"),
    ]


def sq(n, v, hv, mul=".x.", base="B"):
    """Proves ` ( 2 .^ v ) = ( v .x. v ) ` as step ` n `."""
    return [
        (n + "0", "mulg2", "mb e mp",
         f"|- ( {v} e. {base} -> ( 2 .^ {v} ) = ( {v} {mul} {v} ) )"),
        (n, "syl", f"{hv} {n}0"),
    ]


def neg1(mul=".x."):
    """Supplies that ` N ` of the ring unity is in the base set and
    commutes with ` X `, and that the multiplicative monoid is a monoid."""
    return [
        ("mnd0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("mnd", "syl", "r mnd0"),
        ("g", "ringgrpd", "r"),
        ("one", "ringidcld", "b o r"),
        ("n1", "grpinvcld", "b n g one"),
        ("nl", "ringnegl", "b t o n r x"),
        ("nr", "ringnegr", "b t o n r x"),
        ("cl", "eqtr4d", "nl nr"),
        ("cr", "eqtr4d", "nr nl"),
    ]


ringnegsq = thm(
    "ringnegsq", "neg__sq",
    "The square of the negative of an element of a ring is the square of "
    "the element.  Compare ~ ringm2neg .",
    "b n e r x", "( 2 .^ ( N ` X ) ) = ( 2 .^ X )",
    eqid("t", T) + mgp() + [
        ("g", "ringgrpd", "r"),
        ("nx", "grpinvcld", "b n g x"),
    ] + sq("a", "( N ` X )", "nx", mul=T) + [
        ("c", "ringm2neg", "b t n r x x"),
    ] + sq("d", "X", "x", mul=T) + [
        ("s", "eqtrd", "a c"),
        ("qed", "eqtr4d", "s d"),
    ],
)

ringneg1sq = thm(
    "ringneg1sq", "neg__one__sq",
    "The square of the negative of the ring unity is the ring unity.  "
    "Compare ~ ringnegsq .",
    "o n e r", f"( 2 .^ {N1} ) = .1.",
    eqid("b", BS) + eqid("t", T) + mgp() + [
        ("one", "ringidcld", "b o r"),
        ("a", "ringnegsq", "b n e r one"),
    ] + sq("d", ".1.", "one", mul=T, base=BS) + [
        ("l", "ringlidmd", "b t o r one"),
        ("qed", "3eqtrd", "a d l"),
    ],
)


def negexp(label, lean, text, concl, first, second, com):
    """The power of a negative as a product with the power of ` N ` of the
    ring unity, through ` mndmulgdi ` for commuting factors."""
    prod = f"( {first} .x. {second} )"
    return thm(label, lean, text, "b t o n e r x k", concl, mgp() + neg1() + [
        ("di0", "mndmulgdi", "mb e mp",
         f"|- ( ( {MG} e. Mnd /\\ ( K e. NN0 /\\ {first} e. B /\\ "
         f"{second} e. B ) /\\ {prod} = ( {second} .x. {first} ) ) -> "
         f"( K .^ {prod} ) = ( ( K .^ {first} ) .x. ( K .^ {second} ) ) )"),
        ("di", "syl131anc", "mnd k " + com + " di0"),
        ("f", "oveq2d", "nl" if first == N1 else "nr",
         f"|- ( ph -> ( K .^ {prod} ) = ( K .^ ( N ` X ) ) )"),
        ("qed", "eqtr3d", "f di"),
    ])


ringnegexp = negexp(
    "ringnegexp", "neg__pow",
    "A power of the negative of an element of a ring is the same power of "
    "the negative of the ring unity times the power of the element.",
    f"( K .^ ( N ` X ) ) = ( ( K .^ {N1} ) .x. ( K .^ X ) )",
    N1, "X", "n1 x cl",
)

ringnegexp2 = negexp(
    "ringnegexp2", "neg__pow'",
    "A power of the negative of an element of a ring is the power of the "
    "element times the same power of the negative of the ring unity.  "
    "Compare ~ ringnegexp .",
    f"( K .^ ( N ` X ) ) = ( ( K .^ X ) .x. ( K .^ {N1} ) )",
    "X", N1, "x n1 cr",
)

ringneg1expmod = thm(
    "ringneg1expmod", "neg__one__pow__eq__pow__mod__two",
    "A power of the negative of the ring unity depends only on the parity "
    "of the exponent.  Compare ~ mndmulgmodid .",
    "o n e r k", f"( K .^ {N1} ) = ( ( K mod 2 ) .^ {N1} )",
    eqid("b", BS) + eqid("t", T) + mgp() + [
        ("mnd0", "ringmgp", "mg", f"|- ( R e. Ring -> {MG} e. Mnd )"),
        ("mnd", "syl", "r mnd0"),
        ("g", "ringgrpd", "r"),
        ("one", "ringidcld", "b o r"),
        ("n1", "grpinvcld", "b n g one"),
        ("id", "ringidval", "mg o"),
        ("sq1", "ringneg1sq", "o n e r"),
        ("two0", "2nn", ""),
        ("two", "a1i", "two0", "|- ( ph -> 2 e. NN )"),
        ("md0", "mndmulgmodid", "mb id e mp",
         f"|- ( ( {MG} e. Mnd /\\ ( K e. NN0 /\\ 2 e. NN ) /\\ "
         f"( {N1} e. {BS} /\\ ( 2 .^ {N1} ) = .1. ) ) -> "
         f"( ( K mod 2 ) .^ {N1} ) = ( K .^ {N1} ) )"),
        ("md", "syl122anc", "mnd k two n1 sq1 md0"),
        ("qed", "eqcomd", "md"),
    ],
)


def case(n, v, val, lemma, md):
    """Proves ` ( ph -> ( ( K mod 2 ) = v -> ( K .^ N1 ) = val ) ) `."""
    ctx = f"( ph /\\ ( K mod 2 ) = {v} )"
    return [
        (n + "a", "oveq1", "",
         f"|- ( ( K mod 2 ) = {v} -> "
         f"( ( K mod 2 ) .^ {N1} ) = ( {v} .^ {N1} ) )"),
        (n + "b", "adantl", n + "a",
         f"|- ( {ctx} -> ( ( K mod 2 ) .^ {N1} ) = ( {v} .^ {N1} ) )"),
        (n + "c", "adantr", md,
         f"|- ( {ctx} -> ( K .^ {N1} ) = ( ( K mod 2 ) .^ {N1} ) )"),
        (n + "d0", lemma[0], lemma[1],
         f"|- ( {N1} e. {BS} -> ( {v} .^ {N1} ) = {val} )"),
        (n + "d1", "syl", f"n1 {n}d0"),
        (n + "d", "adantr", n + "d1",
         f"|- ( {ctx} -> ( {v} .^ {N1} ) = {val} )"),
        (n + "e", "3eqtrd", f"{n}c {n}b {n}d"),
        (n, "ex", n + "e"),
    ]


ringneg1expor = thm(
    "ringneg1expor", "neg__one__pow__eq__or",
    "A power of the negative of the ring unity is either the ring unity or "
    "its negative.  Compare ~ ringneg1expmod .",
    "o n e r k",
    f"( ( K .^ {N1} ) = .1. \\/ ( K .^ {N1} ) = {N1} )",
    eqid("b", BS) + eqid("t", T) + mgp() + [
        ("g", "ringgrpd", "r"),
        ("one", "ringidcld", "b o r"),
        ("n1", "grpinvcld", "b n g one"),
        ("id", "ringidval", "mg o"),
        ("kz", "nn0zd", "k"),
        ("z30", "zeo3", "", "|- ( K e. ZZ -> ( 2 || K \\/ -. 2 || K ) )"),
        ("z3", "syl", "kz z30"),
        ("e00", "mod2eq0even", "",
         "|- ( K e. ZZ -> ( ( K mod 2 ) = 0 <-> 2 || K ) )"),
        ("e0", "syl", "kz e00"),
        ("e10", "mod2eq1n2dvds", "",
         "|- ( K e. ZZ -> ( ( K mod 2 ) = 1 <-> -. 2 || K ) )"),
        ("e1", "syl", "kz e10"),
        ("ob", "orbi12d", "e0 e1"),
        ("od", "mpbird", "z3 ob"),
        ("md", "ringneg1expmod", "o n e r k"),
    ] + case("ca", "0", ".1.", ("mulg0", "mb id e"), "md")
    + case("cb", "1", N1, ("mulg1", "mb e"), "md") + [
        ("oi", "orim12d", "ca cb"),
        ("qed", "mpd", "od oi"),
    ],
)


def unitpow():
    """Proves that ` ( K .^ ( N ` .1. ) ) ` is a unit, as step ` pu `."""
    return eqid("u", UN) + [
        ("sm0", "unitsubm", "u mg",
         f"|- ( R e. Ring -> {UN} e. ( SubMnd ` {MG} ) )"),
        ("sm", "syl", "r sm0"),
        ("o10", "1unit", "u o", f"|- ( R e. Ring -> .1. e. {UN} )"),
        ("o1", "syl", "r o10"),
        ("nu0", "unitnegcl", "u n",
         f"|- ( ( R e. Ring /\\ .1. e. {UN} ) -> {N1} e. {UN} )"),
        ("nu", "syl2anc", "r o1 nu0"),
        ("pu0", "submmulgcl", "e",
         f"|- ( ( {UN} e. ( SubMnd ` {MG} ) /\\ K e. NN0 /\\ "
         f"{N1} e. {UN} ) -> ( K .^ {N1} ) e. {UN} )"),
        ("pu", "syl3anc", "sm k nu pu0"),
    ]


ringneg1expeq0 = thm(
    "ringneg1expeq0", "neg__one__pow__mul__eq__zero__iff",
    "A power of the negative of the ring unity times an element of a ring "
    "is zero iff the element is zero.  Compare ~ ringunitnzdiv .",
    "b 0 t o n e r x k",
    f"( ( ( K .^ {N1} ) .x. X ) = .0. <-> X = .0. )",
    mgp() + unitpow() + [
        ("qed", "ringunitnzdiv", "b 0 t r x pu"),
    ],
)

ringneg1expeq0r = thm(
    "ringneg1expeq0r", "mul__neg__one__pow__eq__zero__iff",
    "An element of a ring times a power of the negative of the ring unity "
    "is zero iff the element is zero.  Compare ~ ringneg1expeq0 .",
    "b 0 t o n e r x k",
    f"( ( X .x. ( K .^ {N1} ) ) = .0. <-> X = .0. )",
    mgp() + neg1() + [
        ("cm0", "mndmulgcomr", "mb e mp",
         f"|- ( ( {MG} e. Mnd /\\ ( K e. NN0 /\\ X e. B /\\ {N1} e. B ) "
         f"/\\ ( X .x. {N1} ) = ( {N1} .x. X ) ) -> "
         f"( X .x. ( K .^ {N1} ) ) = ( ( K .^ {N1} ) .x. X ) )"),
        ("cm", "syl131anc", "mnd k x n1 cr cm0"),
        ("eq", "eqeq1d", "cm",
         f"|- ( ph -> ( ( X .x. ( K .^ {N1} ) ) = .0. <-> "
         f"( ( K .^ {N1} ) .x. X ) = .0. ) )"),
        ("a", "ringneg1expeq0", "b 0 t o n e r x k"),
        ("qed", "bitrd", "eq a"),
    ],
)


def sqsub(label, lean, text, hyps, ring, ref, refhyps, pre):
    """A difference of squares as a product, from a ` X .x. X ` form."""
    return thm(
        label, lean, text, hyps,
        "( ( 2 .^ X ) .- ( 2 .^ Y ) ) = ( ( X .+ Y ) .x. ( X .- Y ) )",
        pre + mgp() + sq("a", "X", "x") + sq("d", "Y", "y") + [
            ("eq", "oveq12d", "a d",
             "|- ( ph -> ( ( 2 .^ X ) .- ( 2 .^ Y ) ) = "
             "( ( X .x. X ) .- ( Y .x. Y ) ) )"),
            ("c1", ref, refhyps),
            ("qed", "eqtrd", "eq c1"),
        ],
    )


ringsqsubsqcom = sqsub(
    "ringsqsubsqcom", "Commute.sq__sub__sq",
    "The difference of the squares of two commuting elements of a ring is "
    "the product of their sum and their difference.  Compare "
    "~ ringsqsubcom .",
    "b p t m e r x y xy", "r", "ringsqsubcom", "b p t m r x y xy", [],
)

crngsqsubsq = sqsub(
    "crngsqsubsq", "sq__sub__sq",
    "The difference of the squares of two elements of a commutative ring "
    "is the product of their sum and their difference.  Compare "
    "~ cringsqsub .",
    "b p t m e c x y", "c", "cringsqsub", "b p t m c x y", [],
)

ringsubsqrev = thm(
    "ringsubsqrev", "sub__sq__comm",
    "The square of a difference of two elements of a ring does not change "
    "when the difference is reversed.  Mathlib states it for commutative "
    "rings.  Compare ~ ringnegsq .",
    "b m e r x y", "( 2 .^ ( X .- Y ) ) = ( 2 .^ ( Y .- X ) )",
    eqid("n", NG) + [
        ("g", "ringgrpd", "r"),
        ("yx", "grpsubcld", "b m g y x"),
        ("a", "ringnegsq", "b n e r yx"),
        ("v0", "grpinvsub", "b m n",
         f"|- ( ( R e. Grp /\\ Y e. B /\\ X e. B ) -> "
         f"( {NG} ` ( Y .- X ) ) = ( X .- Y ) )"),
        ("v", "syl3anc", "g y x v0"),
        ("f", "oveq2d", "v",
         f"|- ( ph -> ( 2 .^ ( {NG} ` ( Y .- X ) ) ) = "
         "( 2 .^ ( X .- Y ) ) )"),
        ("qed", "eqtr3d", "f a"),
    ],
)


def sqeq(label, lean, text, hyps, concl, pre, mul, ref, refhyps, rhs):
    """Square forms of the ` X .x. X ` statements for domains."""
    return thm(label, lean, text, hyps, concl, pre + mgp() + sq(
        "a", "X", "x", mul=mul) + rhs + [
        ("eq", "eqeq12d", "a d"),
        ("c1", ref, refhyps),
        ("qed", "bitrd", "eq c1"),
    ])


domnsqeqsqor = sqeq(
    "domnsqeqsqor", "Commute.sq__eq__sq__iff__eq__or__eq__neg",
    "Two commuting elements of a domain have the same square iff they are "
    "equal or negatives of each other.  Mathlib states it for rings "
    "without zero divisors.  Compare ~ domnmsqeqor .",
    "b t n e dm x y xy",
    "( ( 2 .^ X ) = ( 2 .^ Y ) <-> ( X = Y \\/ X = ( N ` Y ) ) )",
    eqid("0", ZR) + eqid("p", PL) + eqid("m", MI) + [
        ("r0", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
        ("r", "syl", "dm r0"),
    ], ".x.", "domnmsqeqor", "b 0 p t m n dm x y xy", sq("d", "Y", "y"),
)

idomsqeqsqor = sqeq(
    "idomsqeqsqor", "sq__eq__sq__iff__eq__or__eq__neg",
    "Two elements of an integral domain have the same square iff they are "
    "equal or negatives of each other.  Compare ~ idommsqeqor .",
    "b n e id x y",
    "( ( 2 .^ X ) = ( 2 .^ Y ) <-> ( X = Y \\/ X = ( N ` Y ) ) )",
    eqid("t", T) + eqid("0", ZR) + eqid("p", PL) + eqid("m", MI) + [
        ("r", "idomringd", "id"),
    ], T, "idommsqeqor", "b 0 p t m n id x y", sq("d", "Y", "y", mul=T),
)

domnsqeq1 = sqeq(
    "domnsqeq1", "sq__eq__one__iff",
    "An element of a domain has square the ring unity iff it is the ring "
    "unity or its negative.  Mathlib states it for rings without zero "
    "divisors.  Compare ~ domnmsqeq1 .",
    "b o n e dm x",
    "( ( 2 .^ X ) = .1. <-> ( X = .1. \\/ X = ( N ` .1. ) ) )",
    eqid("t", T) + eqid("0", ZR) + [
        ("r0", "domnring", "", "|- ( R e. Domn -> R e. Ring )"),
        ("r", "syl", "dm r0"),
    ], T, "domnmsqeq1", "b 0 t o n dm x",
    [("d", "eqidd", "", "|- ( ph -> .1. = .1. )")],
)

ALL = [
    ringnegsq, ringneg1sq, ringnegexp, ringnegexp2, ringneg1expmod,
    ringneg1expor, ringneg1expeq0, ringneg1expeq0r, ringsqsubsqcom,
    crngsqsubsq, ringsubsqrev, domnsqeqsqor, idomsqeqsqor, domnsqeq1,
]
