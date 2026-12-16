"""Sizes of finite integer ranges, from Mathlib.Data.Int.Interval and
Mathlib.Order.Interval.Finset.Basic."""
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


def uz(tag, ante, m, n, zm, zn, le):
    """Returns a step ` ( ante -> n e. ( ZZ>= ` m ) ) ` from steps giving
    ` m e. ZZ `, ` n e. ZZ ` and ` m <_ n `."""
    return [
        (tag + "e", "eluz2", "", f"|- ( {n} e. {U(m)} <-> ( {m} e. ZZ /\\ "
         f"{n} e. ZZ /\\ {m} <_ {n} ) )"),
        (tag, "syl3anbrc", f"{zm} {zn} {le} {tag}e"),
    ]


A = "( M e. ZZ /\\ N e. ZZ )"
D1 = f"( {A} /\\ M <_ N )"
D2 = f"( {A} /\\ -. M <_ N )"


def base(c):
    """Returns steps for ` M e. ZZ `, ` N e. ZZ ` and their reals under the
    context ` c ` of the form ` ( ( M e. ZZ /\\ N e. ZZ ) /\\ ph ) `."""
    return [
        ("m", "simpll", "", f"|- ( {c} -> M e. ZZ )"),
        ("n", "simplr", "", f"|- ( {c} -> N e. ZZ )"),
        ("mr", "zred", "m"), ("nr", "zred", "n"),
    ]


def general(label, lean, text, op, val, size, empty, strict):
    """Returns the size of ` ( M op N ) ` for arbitrary integer endpoints."""
    iv = f"( M {op} N )"
    cond = f"if ( M <_ N , {val} , 0 )"
    if strict:
        rel = [("nm", "ltled", "nr mr nm0")]
        erel = "N <_ M"
    else:
        rel = []
        erel = "N < M"
    nmname = "nm" if strict else "nm0"
    return thm(
        label, lean, DI, text, A, f"{H(iv)} = {cond}",
        base(D1) + [
            ("le", "simpr", "", f"|- ( {D1} -> M <_ N )"),
        ] + uz("u", D1, "M", "N", "m", "n", "le") + [
            ("a0", size, "", f"|- ( N e. {U('M')} -> {H(iv)} = {val} )"),
            ("a1", "syl", "u a0"),
            ("a2", "iftrued", "le", f"|- ( {D1} -> {cond} = {val} )"),
            ("lt", "eqtr4d", "a1 a2"),
        ] + base(D2) + [
            ("nle", "simpr", "", f"|- ( {D2} -> -. M <_ N )"),
            ("nm1", "ltnled", "nr mr", f"|- ( {D2} -> ( N < M <-> "
             "-. M <_ N ) )"),
            ("nm0", "mpbird", "nle nm1"),
        ] + rel + [
            ("e0", empty, "", f"|- ( {A} -> ( {erel} <-> {iv} = (/) ) )"),
            ("e1", "syl2anc", "m n e0"),
            ("e2", "mpbid", f"{nmname} e1"),
            ("e3", "fveq2d", "e2", f"|- ( {D2} -> {H(iv)} = {H('(/)')} )"),
            ("e4", "hash0", "", f"|- {H('(/)')} = 0"),
            ("e5", "eqtrdi", "e3 e4"),
            ("e6", "iffalsed", "nle", f"|- ( {D2} -> {cond} = 0 )"),
            ("ge", "eqtr4d", "e5 e6"),
            ("qed", "pm2.61dan", "lt ge"),
        ],
    )


hashfzif = general(
    "hashfzif", "Int.card__Icc",
    "The size of a finite set of sequential integers with arbitrary integer "
    "endpoints.  Compare ~ hashfz , which needs the endpoints in order.",
    "...", "( ( N - M ) + 1 )", "hashfz", "fzn", False)
hashfzoif = general(
    "hashfzoif", "Int.card__Ico",
    "The size of a half-open range of integers with arbitrary integer "
    "endpoints.  Compare ~ hashfzo , which needs the endpoints in order.",
    "..^", "( N - M )", "hashfzo", "fzon", True)

# Int.card_Ioo_of_lt
A3 = "( M e. ZZ /\\ N e. ZZ /\\ M < N )"
O1 = "( ( M + 1 ) ..^ N )"
hashfzop1 = thm(
    "hashfzop1", "Int.card__Ioo__of__lt", DI,
    "The size of the integers strictly between two integers.  Compare "
    "~ hashfzp1 and ~ hashfzo .",
    A3, f"{H(O1)} = ( ( N - M ) - 1 )",
    [
        ("m", "simp1", "", f"|- ( {A3} -> M e. ZZ )"),
        ("n", "simp2", "", f"|- ( {A3} -> N e. ZZ )"),
        ("mn", "simp3", "", f"|- ( {A3} -> M < N )"),
        ("m1", "peano2zd", "m"),
        ("z0", "zltp1le", "", f"|- ( {A} -> ( M < N <-> ( M + 1 ) <_ N ) )"),
        ("z1", "syl2anc", "m n z0"),
        ("z", "mpbid", "mn z1"),
    ] + uz("u", A3, "( M + 1 )", "N", "m1", "n", "z") + [
        ("a0", "hashfzo", "", f"|- ( N e. {U('( M + 1 )')} -> {H(O1)} = "
         "( N - ( M + 1 ) ) )"),
        ("a1", "syl", "u a0"),
        ("nc", "zcnd", "n"), ("mc", "zcnd", "m"),
        ("one", "1cnd", "", f"|- ( {A3} -> 1 e. CC )"),
        ("b0", "subsub4", "", "|- ( ( N e. CC /\\ M e. CC /\\ 1 e. CC ) -> "
         "( ( N - M ) - 1 ) = ( N - ( M + 1 ) ) )"),
        ("b1", "syl3anc", "nc mc one b0"),
        ("qed", "eqtr4d", "a1 b1"),
    ],
)

# card_Ico_eq_card_Icc_sub_one
H5 = f"N e. {U('M')}"
hashfzofz = thm(
    "hashfzofz", "Finset.card__Ico__eq__card__Icc__sub__one", FB,
    "A nonempty finite set of sequential integers has one element more than "
    "the half-open range with the same endpoints.  Compare ~ hashfz and "
    "~ hashfzo .",
    H5, f"{H('( M ..^ N )')} = ( {H('( M ... N )')} - 1 )",
    [
        ("a", "hashfzo", "", f"|- ( {H5} -> {H('( M ..^ N )')} = "
         "( N - M ) )"),
        ("b", "hashfz", "", f"|- ( {H5} -> {H('( M ... N )')} = "
         "( ( N - M ) + 1 ) )"),
        ("c", "oveq1d", "b", f"|- ( {H5} -> ( {H('( M ... N )')} - 1 ) = "
         "( ( ( N - M ) + 1 ) - 1 ) )"),
        ("n", "eluzelz", "", f"|- ( {H5} -> N e. ZZ )"),
        ("m", "eluzel2", "", f"|- ( {H5} -> M e. ZZ )"),
        ("d", "zsubcld", "n m"),
        ("e", "zcnd", "d"),
        ("f0", "pncan1", "", "|- ( ( N - M ) e. CC -> ( ( ( N - M ) + 1 ) - "
         "1 ) = ( N - M ) )"),
        ("f", "syl", "e f0"),
        ("g", "eqtrd", "c f"),
        ("qed", "eqtr4d", "a g"),
    ],
)

ALL = [hashfzif, hashfzoif, hashfzop1, hashfzofz]
