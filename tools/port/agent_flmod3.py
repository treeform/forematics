"""Congruences of integers: divisors of the modulus and coprime moduli."""
AUTHOR = "opus"
MMOD = "Mathlib.Data.Int.ModEq"


def h(stmt):
    """Returns a deduction form hypothesis statement."""
    return f"|- ( ph -> {stmt} )"


def mdv(n, name):
    """Returns steps turning a congruence modulo ` n ` into divisibility."""
    return [
        (name + "i", "moddvds", "", f"|- ( ( {n} e. NN /\\ A e. ZZ /\\ "
         f"B e. ZZ ) -> ( ( A mod {n} ) = ( B mod {n} ) <-> "
         f"{n} || ( A - B ) ) )"),
    ]


modeqdvds = dict(
    label="modeqdvds", lean="Int.ModEq.of__dvd", module=MMOD,
    text="Two integers congruent modulo a positive integer are congruent "
    "modulo every positive divisor of it.  Compare ~ moddvds .",
    hyps=[
        ("a", h("A e. ZZ")), ("b", h("B e. ZZ")), ("m", h("M e. NN")),
        ("n", h("N e. NN")), ("d", h("M || N")),
        ("e", h("( A mod N ) = ( B mod N )")),
    ],
    concl=h("( A mod M ) = ( B mod M )"),
    steps=[
        *mdv("N", "t1"),
        ("t1", "syl3anc", "n a b t1i"),
        ("t2", "mpbid", "e t1"),
        ("ab", "zsubcld", "a b"),
        ("mz", "nnzd", "m"),
        ("nz", "nnzd", "n"),
        ("t3", "dvdstrd", "mz nz ab d t2"),
        *mdv("M", "t4"),
        ("t4", "syl3anc", "m a b t4i"),
        ("q", "mpbird", "t3 t4"),
    ],
)

MN = "( M x. N )"
D = "( A - B )"
coprmmodeq = dict(
    label="coprmmodeq", lean="Int.modEq__and__modEq__iff__modEq__mul",
    module=MMOD,
    text="Two integers are congruent modulo each of two coprime positive "
    "integers iff they are congruent modulo their product.  Compare "
    "~ coprmdvds2 .",
    hyps=[
        ("a", h("A e. ZZ")), ("b", h("B e. ZZ")), ("m", h("M e. NN")),
        ("n", h("N e. NN")), ("g", h("( M gcd N ) = 1")),
    ],
    concl=h("( ( ( A mod M ) = ( B mod M ) /\\ ( A mod N ) = ( B mod N ) ) "
            f"<-> ( A mod {MN} ) = ( B mod {MN} ) )"),
    steps=[
        *mdv("M", "tm"),
        ("tm", "syl3anc", "m a b tmi"),
        *mdv("N", "tn"),
        ("tn", "syl3anc", "n a b tni"),
        ("tmn", "anbi12d", "tm tn"),
        ("mn", "nnmulcld", "m n"),
        *mdv(MN, "tp"),
        ("tp", "syl3anc", "mn a b tpi"),
        ("mz", "nnzd", "m"),
        ("nz", "nnzd", "n"),
        ("ab", "zsubcld", "a b"),
        ("ci", "coprmdvds2", "", f"|- ( ( ( M e. ZZ /\\ N e. ZZ /\\ {D} e. ZZ ) "
         f"/\\ ( M gcd N ) = 1 ) -> ( ( M || {D} /\\ N || {D} ) -> "
         f"{MN} || {D} ) )"),
        ("c3", "3jca", "mz nz ab",
         f"|- ( ph -> ( M e. ZZ /\\ N e. ZZ /\\ {D} e. ZZ ) )"),
        ("fw", "syl2anc", "c3 g ci"),
        ("pz", "zmulcld", "mz nz"),
        ("hp", "simpr", "",
         f"|- ( ( ph /\\ {MN} || {D} ) -> {MN} || {D} )"),
        ("hmz", "adantr", "mz", f"|- ( ( ph /\\ {MN} || {D} ) -> M e. ZZ )"),
        ("hnz", "adantr", "nz", f"|- ( ( ph /\\ {MN} || {D} ) -> N e. ZZ )"),
        ("hpz", "adantr", "pz",
         f"|- ( ( ph /\\ {MN} || {D} ) -> {MN} e. ZZ )"),
        ("hab", "adantr", "ab", f"|- ( ( ph /\\ {MN} || {D} ) -> {D} e. ZZ )"),
        ("d1i", "dvdsmul1", "",
         f"|- ( ( M e. ZZ /\\ N e. ZZ ) -> M || {MN} )"),
        ("d1", "syl2anc", "hmz hnz d1i"),
        ("d2i", "dvdsmul2", "",
         f"|- ( ( M e. ZZ /\\ N e. ZZ ) -> N || {MN} )"),
        ("d2", "syl2anc", "hmz hnz d2i"),
        ("x1", "dvdstrd", "hmz hpz hab d1 hp"),
        ("x2", "dvdstrd", "hnz hpz hab d2 hp"),
        ("x3", "jca", "x1 x2"),
        ("bw", "ex", "x3"),
        ("dv", "impbid", "fw bw"),
        ("t1", "bitrd", "tmn dv"),
        ("q", "bitr4d", "t1 tp"),
    ],
)

ALL = [modeqdvds, coprmmodeq]
