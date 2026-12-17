"""Sizes of finite integer ranges, second pass: ranges open at the left
end, from Mathlib.Data.Int.Interval and Mathlib.Order.Interval.Finset.Basic."""
AUTHOR = "opus"
DI = "Mathlib.Data.Int.Interval"
FB = "Mathlib.Order.Interval.Finset.Basic"


def H(x):
    """Returns the size of a class."""
    return f"( # ` {x} )"


def U(x):
    """Returns the upper set of integers starting at ` x `."""
    return f"( ZZ>= ` {x} )"


def thm(label, lean, module, text, ante, concl, steps):
    """Packs one closed theorem ` ( ante -> concl ) `."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def uz(tag, m, n, zm, zn, le):
    """Returns a step ` ( ante -> n e. ( ZZ>= ` m ) ) ` from steps giving
    ` m e. ZZ `, ` n e. ZZ ` and ` m <_ n `."""
    return [
        (tag + "e", "eluz2", "", f"|- ( {n} e. {U(m)} <-> ( {m} e. ZZ /\\ "
         f"{n} e. ZZ /\\ {m} <_ {n} ) )"),
        (tag, "syl3anbrc", f"{zm} {zn} {le} {tag}e"),
    ]


def prime(steps):
    """Renames steps and their references with a trailing quote."""
    return [(s[0] + "'", s[1], " ".join(r + "'" for r in s[2].split()))
            + s[3:] for s in steps]


def base(c):
    """Returns steps for ` M e. ZZ `, ` N e. ZZ `, ` ( M + 1 ) e. ZZ ` and
    reals under a context ` ( ( M e. ZZ /\\ N e. ZZ ) /\\ ph ) `."""
    return [
        ("m", "simpll", "", f"|- ( {c} -> M e. ZZ )"),
        ("n", "simplr", "", f"|- ( {c} -> N e. ZZ )"),
        ("mr", "zred", "m"), ("nr", "zred", "n"),
        ("m1", "peano2zd", "m"),
    ]


A = "( M e. ZZ /\\ N e. ZZ )"
A3 = "( M e. ZZ /\\ N e. ZZ /\\ M < N )"

# Int.card_Ioc
IC = "( ( M + 1 ) ... N )"
CC = "if ( M <_ N , ( N - M ) , 0 )"
D1 = f"( {A} /\\ M <_ N )"
D2 = f"( {A} /\\ -. M <_ N )"
hashfzp1if = thm(
    "hashfzp1if", "Int.card__Ioc", DI,
    "The size of a finite set of sequential integers without its lower "
    "endpoint, for arbitrary integer endpoints.  Compare ~ hashfzp1 and "
    "~ hashfzif .",
    A, f"{H(IC)} = {CC}",
    base(D1) + [
        ("le", "simpr", "", f"|- ( {D1} -> M <_ N )"),
    ] + uz("u", "M", "N", "m", "n", "le") + [
        ("a0", "hashfzp1", "", f"|- ( N e. {U('M')} -> {H(IC)} = "
         "( N - M ) )"),
        ("a1", "syl", "u a0"),
        ("a2", "iftrued", "le", f"|- ( {D1} -> {CC} = ( N - M ) )"),
        ("lt", "eqtr4d", "a1 a2"),
    ] + prime(base(D2)) + [
        ("nle", "simpr", "", f"|- ( {D2} -> -. M <_ N )"),
        ("nm1", "ltnled", "nr' mr'", f"|- ( {D2} -> ( N < M <-> "
         "-. M <_ N ) )"),
        ("nm", "mpbird", "nle nm1"),
        ("mp", "ltp1d", "mr'", f"|- ( {D2} -> M < ( M + 1 ) )"),
        ("pr", "zred", "m1'"),
        ("nmp", "lttrd", "nr' mr' pr nm mp"),
        ("e0", "fzn", "", f"|- ( ( ( M + 1 ) e. ZZ /\\ N e. ZZ ) -> "
         f"( N < ( M + 1 ) <-> {IC} = (/) ) )"),
        ("e1", "syl2anc", "m1' n' e0"),
        ("e2", "mpbid", "nmp e1"),
        ("e3", "fveq2d", "e2", f"|- ( {D2} -> {H(IC)} = {H('(/)')} )"),
        ("e4", "hash0", "", f"|- {H('(/)')} = 0"),
        ("e5", "eqtrdi", "e3 e4"),
        ("e6", "iffalsed", "nle", f"|- ( {D2} -> {CC} = 0 )"),
        ("ge", "eqtr4d", "e5 e6"),
        ("qed", "pm2.61dan", "lt ge"),
    ],
)

# Int.card_Ioo
IO = "( ( M + 1 ) ..^ N )"
CO = "if ( M < N , ( ( N - M ) - 1 ) , 0 )"
E1 = f"( {A} /\\ M < N )"
E2 = f"( {A} /\\ -. M < N )"
hashfzop1if = thm(
    "hashfzop1if", "Int.card__Ioo", DI,
    "The size of the integers strictly between two arbitrary integers.  "
    "Compare ~ hashfzop1 and ~ hashfzoif .",
    A, f"{H(IO)} = {CO}",
    base(E1) + [
        ("lt0", "simpr", "", f"|- ( {E1} -> M < N )"),
        ("a0", "hashfzop1", "", f"|- ( {A3} -> {H(IO)} = "
         "( ( N - M ) - 1 ) )"),
        ("a1", "syl3anc", "m n lt0 a0"),
        ("a2", "iftrued", "lt0", f"|- ( {E1} -> {CO} = ( ( N - M ) - 1 ) )"),
        ("lt", "eqtr4d", "a1 a2"),
    ] + prime(base(E2)) + [
        ("nlt", "simpr", "", f"|- ( {E2} -> -. M < N )"),
        ("nm1", "lenltd", "nr' mr'", f"|- ( {E2} -> ( N <_ M <-> "
         "-. M < N ) )"),
        ("nm", "mpbird", "nlt nm1"),
        ("mp", "lep1d", "mr'", f"|- ( {E2} -> M <_ ( M + 1 ) )"),
        ("pr", "zred", "m1'"),
        ("nmp", "letrd", "nr' mr' pr nm mp"),
        ("e0", "fzon", "", f"|- ( ( ( M + 1 ) e. ZZ /\\ N e. ZZ ) -> "
         f"( N <_ ( M + 1 ) <-> {IO} = (/) ) )"),
        ("e1", "syl2anc", "m1' n' e0"),
        ("e2", "mpbid", "nmp e1"),
        ("e3", "fveq2d", "e2", f"|- ( {E2} -> {H(IO)} = {H('(/)')} )"),
        ("e4", "hash0", "", f"|- {H('(/)')} = 0"),
        ("e5", "eqtrdi", "e3 e4"),
        ("e6", "iffalsed", "nlt", f"|- ( {E2} -> {CO} = 0 )"),
        ("ge", "eqtr4d", "e5 e6"),
        ("qed", "pm2.61dan", "lt ge"),
    ],
)

# Finset.card_Ioo_eq_card_Ico_sub_one
hashfzop1fzo = thm(
    "hashfzop1fzo", "Finset.card__Ioo__eq__card__Ico__sub__one", FB,
    "The integers strictly between two integers are one fewer than the "
    "half-open range with the same endpoints.  Compare ~ hashfzofz .",
    A3, f"{H(IO)} = ( {H('( M ..^ N )')} - 1 )",
    [
        ("m", "simp1", "", f"|- ( {A3} -> M e. ZZ )"),
        ("n", "simp2", "", f"|- ( {A3} -> N e. ZZ )"),
        ("mn", "simp3", "", f"|- ( {A3} -> M < N )"),
        ("mr", "zred", "m"), ("nr", "zred", "n"),
        ("le", "ltled", "mr nr mn"),
    ] + uz("u", "M", "N", "m", "n", "le") + [
        ("a0", "hashfzo", "", f"|- ( N e. {U('M')} -> {H('( M ..^ N )')} = "
         "( N - M ) )"),
        ("a1", "syl", "u a0"),
        ("a2", "oveq1d", "a1", f"|- ( {A3} -> ( {H('( M ..^ N )')} - 1 ) = "
         "( ( N - M ) - 1 ) )"),
        ("b", "hashfzop1", "", f"|- ( {A3} -> {H(IO)} = "
         "( ( N - M ) - 1 ) )"),
        ("qed", "eqtr4d", "b a2"),
    ],
)

# Finset.card_Ioo_eq_card_Icc_sub_two
HF = H("( M ... N )")
hashfzop1fz = thm(
    "hashfzop1fz", "Finset.card__Ioo__eq__card__Icc__sub__two", FB,
    "The integers strictly between two integers are two fewer than the "
    "finite set of sequential integers with the same endpoints.  Compare "
    "~ hashfzop1fzo and ~ hashfzofz .",
    A3, f"{H(IO)} = ( {HF} - 2 )",
    [
        ("a", "hashfzop1fzo", "", f"|- ( {A3} -> {H(IO)} = "
         f"( {H('( M ..^ N )')} - 1 ) )"),
        ("m", "simp1", "", f"|- ( {A3} -> M e. ZZ )"),
        ("n", "simp2", "", f"|- ( {A3} -> N e. ZZ )"),
        ("mn", "simp3", "", f"|- ( {A3} -> M < N )"),
        ("mr", "zred", "m"), ("nr", "zred", "n"),
        ("le", "ltled", "mr nr mn"),
    ] + uz("u", "M", "N", "m", "n", "le") + [
        ("b0", "hashfzofz", "", f"|- ( N e. {U('M')} -> "
         f"{H('( M ..^ N )')} = ( {HF} - 1 ) )"),
        ("b1", "syl", "u b0"),
        ("b2", "oveq1d", "b1", f"|- ( {A3} -> ( {H('( M ..^ N )')} - 1 ) "
         f"= ( ( {HF} - 1 ) - 1 ) )"),
        ("b", "eqtrd", "a b2"),
        ("c0", "fzfi", "", "|- ( M ... N ) e. Fin"),
        ("c1a", "hashcl", "", f"|- ( ( M ... N ) e. Fin -> {HF} e. NN0 )"),
        ("c1", "ax-mp", "c0 c1a"),
        ("c2", "nn0cni", "c1"),
        ("one", "ax-1cn", "", "|- 1 e. CC"),
        ("c3", "subsub4", "", f"|- ( ( {HF} e. CC /\\ 1 e. CC /\\ 1 e. CC ) "
         f"-> ( ( {HF} - 1 ) - 1 ) = ( {HF} - ( 1 + 1 ) ) )"),
        ("c4", "mp3an", "c2 one one c3"),
        ("c5", "1p1e2", "", "|- ( 1 + 1 ) = 2"),
        ("c6", "oveq2i", "c5", f"|- ( {HF} - ( 1 + 1 ) ) = ( {HF} - 2 )"),
        ("c", "eqtri", "c4 c6"),
        ("qed", "eqtrdi", "b c"),
    ],
)

ALL = [hashfzp1if, hashfzop1if, hashfzop1fzo, hashfzop1fz]
