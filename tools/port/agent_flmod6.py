"""Congruences of integers: divisibility and the least common multiple."""
AUTHOR = "opus"
MMOD = "Mathlib.Data.Int.ModEq"


def h(stmt):
    """Returns a deduction form hypothesis statement."""
    return f"|- ( ph -> {stmt} )"


def mdv(n, name, hyp):
    """Returns steps turning a congruence modulo ` n ` into divisibility."""
    return [
        (name + "i", "moddvds", "", f"|- ( ( {n} e. NN /\\ A e. ZZ /\\ "
         f"B e. ZZ ) -> ( ( A mod {n} ) = ( B mod {n} ) <-> "
         f"{n} || ( A - B ) ) )"),
        (name, "syl3anc", f"{hyp} a b {name}i"),
    ]


def dv0(v, name):
    """Returns steps turning ` N || v ` into ` ( v mod N ) = 0 `."""
    return [
        (name + "i", "dvdsval3", "", f"|- ( ( N e. NN /\\ {v} e. ZZ ) -> "
         f"( N || {v} <-> ( {v} mod N ) = 0 ) )"),
        (name, "syl2anc", f"n {v.lower()} {name}i"),
    ]


modeqdvdsb = dict(
    label="modeqdvdsb", lean="Int.ModEq.dvd__iff", module=MMOD,
    text="If two integers are congruent modulo a positive integer, then "
    "one is divisible by it iff the other is.  Congruence form of "
    "~ dvdssub2 .",
    hyps=[
        ("a", h("A e. ZZ")), ("b", h("B e. ZZ")), ("n", h("N e. NN")),
        ("e", h("( A mod N ) = ( B mod N )")),
    ],
    concl=h("( N || A <-> N || B )"),
    steps=[
        *dv0("A", "t1"),
        *dv0("B", "t2"),
        ("t3", "eqeq1d", "e",
         h("( ( A mod N ) = 0 <-> ( B mod N ) = 0 )")),
        ("q", "3bitr4d", "t3 t1 t2"),
    ],
)

L = "( M lcm N )"
D = "( A - B )"
modeqlcm = dict(
    label="modeqlcm", lean="Int.modEq__and__modEq__iff__modEq__lcm",
    module=MMOD,
    text="Two integers are congruent modulo each of two positive integers "
    "iff they are congruent modulo their least common multiple.  Compare "
    "~ coprmmodeq .",
    hyps=[
        ("a", h("A e. ZZ")), ("b", h("B e. ZZ")), ("m", h("M e. NN")),
        ("n", h("N e. NN")),
    ],
    concl=h("( ( ( A mod M ) = ( B mod M ) /\\ ( A mod N ) = ( B mod N ) ) "
            f"<-> ( A mod {L} ) = ( B mod {L} ) )"),
    steps=[
        *mdv("M", "tm", "m"),
        *mdv("N", "tn", "n"),
        ("tmn", "anbi12d", "tm tn"),
        ("mz", "nnzd", "m"),
        ("nz", "nnzd", "n"),
        ("ab", "zsubcld", "a b"),
        ("li", "lcmdvdsb", "", f"|- ( ( {D} e. ZZ /\\ M e. ZZ /\\ N e. ZZ ) "
         f"-> ( ( M || {D} /\\ N || {D} ) <-> {L} || {D} ) )"),
        ("l", "syl3anc", "ab mz nz li"),
        ("m0", "nnne0d", "m"),
        ("n0", "nnne0d", "n"),
        ("mn", "jca", "m0 n0"),
        ("ni", "neanior", "",
         "|- ( ( M =/= 0 /\\ N =/= 0 ) <-> -. ( M = 0 \\/ N = 0 ) )"),
        ("nor", "sylib", "mn ni"),
        ("zz", "jca", "mz nz"),
        ("lci", "lcmn0cl", "", "|- ( ( ( M e. ZZ /\\ N e. ZZ ) /\\ "
         f"-. ( M = 0 \\/ N = 0 ) ) -> {L} e. NN )"),
        ("lc", "syl2anc", "zz nor lci"),
        *mdv(L, "tp", "lc"),
        ("t1", "bitrd", "tmn l"),
        ("q", "bitr4d", "t1 tp"),
    ],
)

ALL = [modeqdvdsb, modeqlcm]
