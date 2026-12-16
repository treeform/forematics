"""Multiples of an element killed by an odd multiple (Mathlib OrderOfElement)."""
AUTHOR = "opus"
OOE = "Mathlib.GroupTheory.OrderOfElement"
NAMES = {
    "b": "|- X = ( Base ` G )",
    "t": "|- .x. = ( .g ` G )",
    "z": "|- .0. = ( 0g ` G )",
}
PL = "( +g ` G )"
A0 = ("( ( G e. Mnd /\\ A e. X /\\ N e. NN0 ) /\\ "
      "( P e. NN0 /\\ -. 2 || P /\\ ( P .x. A ) = .0. ) )")
E = f"( ( {A0} /\\ r e. NN0 ) /\\ ( ( 2 x. r ) + 1 ) = P )"
W = "( N x. ( r + 1 ) )"
CON = "E. m e. NN0 ( N .x. A ) = ( ( 2 x. m ) .x. A )"


def lift(names, forms):
    """Weakens antecedent facts to the inner context."""
    return [(n + "e", "ad2antrr", n, f"|- ( {E} -> {f} )")
            for n, f in zip(names, forms)]


mndmulg2mul = dict(
    label="mndmulg2mul", lean="exists__pow__eq__pow__two__mul", module=OOE,
    text="If an odd multiple of an element of a monoid is the identity, "
    "every multiple of it is an even multiple of it.  Mathlib writes the "
    "monoid multiplicatively, with powers.",
    hyps=[(c, NAMES[c]) for c in "btz"],
    concl=f"|- ( {A0} -> {CON} )",
    dvlines=["$d m r $."] + [f"$d m r {v} $." for v in
                             "A G N P X .x. .0.".split()],
    steps=[
        ("pl", "eqid", "", f"|- {PL} = {PL}"),
        ("g", "simpl1", "", f"|- ( {A0} -> G e. Mnd )"),
        ("a", "simpl2", "", f"|- ( {A0} -> A e. X )"),
        ("n", "simpl3", "", f"|- ( {A0} -> N e. NN0 )"),
        ("p", "simpr1", "", f"|- ( {A0} -> P e. NN0 )"),
        ("od", "simpr2", "", f"|- ( {A0} -> -. 2 || P )"),
        ("pz", "simpr3", "", f"|- ( {A0} -> ( P .x. A ) = .0. )"),
        ("o0", "oddnn02np1", "", "|- ( P e. NN0 -> ( -. 2 || P <-> "
         "E. r e. NN0 ( ( 2 x. r ) + 1 ) = P ) )"),
        ("o1", "syl", "p o0"),
        ("o2", "mpbid", "od o1"),
    ] + lift(["g", "a", "n", "p", "pz"],
             ["G e. Mnd", "A e. X", "N e. NN0", "P e. NN0",
              "( P .x. A ) = .0."]) + [
        ("er", "simplr", "", f"|- ( {E} -> r e. NN0 )"),
        ("eh", "simpr", "", f"|- ( {E} -> ( ( 2 x. r ) + 1 ) = P )"),
        ("r10", "peano2nn0", "", "|- ( r e. NN0 -> ( r + 1 ) e. NN0 )"),
        ("r1", "syl", "er r10"),
        ("w", "nn0mulcld", "ne r1"),
        ("rc", "nn0cnd", "er"),
        ("tc", "2cnd", "", f"|- ( {E} -> 2 e. CC )"),
        ("oc", "1cnd", "", f"|- ( {E} -> 1 e. CC )"),
        ("nc", "nn0cnd", "ne"),
        ("r1c", "nn0cnd", "r1"),
        ("s1", "adddid", "tc rc oc"),
        ("tt", "2t1e2", "", "|- ( 2 x. 1 ) = 2"),
        ("d2", "df-2", "", "|- 2 = ( 1 + 1 )"),
        ("s2", "eqtri", "tt d2", "|- ( 2 x. 1 ) = ( 1 + 1 )"),
        ("s3", "oveq2i", "s2", "|- ( ( 2 x. r ) + ( 2 x. 1 ) ) = "
         "( ( 2 x. r ) + ( 1 + 1 ) )"),
        ("s4", "eqtrdi", "s1 s3"),
        ("trc", "mulcld", "tc rc"),
        ("s5", "addassd", "trc oc oc"),
        ("s6", "eqtr4d", "s4 s5"),
        ("s7", "oveq1d", "eh", f"|- ( {E} -> ( ( ( 2 x. r ) + 1 ) + 1 ) = "
         "( P + 1 ) )"),
        ("s8", "eqtrd", "s6 s7"),
        ("s9", "mul12d", "tc nc r1c"),
        ("s10", "oveq2d", "s8", f"|- ( {E} -> ( N x. ( 2 x. ( r + 1 ) ) ) "
         "= ( N x. ( P + 1 ) ) )"),
        ("s11", "eqtrd", "s9 s10"),
        ("s12", "oveq1d", "s11", f"|- ( {E} -> ( ( 2 x. {W} ) .x. A ) = "
         "( ( N x. ( P + 1 ) ) .x. A ) )"),
        ("p1", "peano2nn0", "", "|- ( P e. NN0 -> ( P + 1 ) e. NN0 )"),
        ("p1e", "syl", "pe p1"),
        ("s13i", "mulgnn0ass", "b t", "|- ( ( G e. Mnd /\\ ( N e. NN0 /\\ "
         "( P + 1 ) e. NN0 /\\ A e. X ) ) -> ( ( N x. ( P + 1 ) ) .x. A ) "
         "= ( N .x. ( ( P + 1 ) .x. A ) ) )"),
        ("s13", "syl13anc", "ge ne p1e ae s13i"),
        ("s14i", "mulgnn0p1", "b t pl", "|- ( ( G e. Mnd /\\ P e. NN0 /\\ "
         f"A e. X ) -> ( ( P + 1 ) .x. A ) = ( ( P .x. A ) {PL} A ) )"),
        ("s14", "syl3anc", "ge pe ae s14i"),
        ("s15", "oveq1d", "pze", f"|- ( {E} -> ( ( P .x. A ) {PL} A ) = "
         f"( .0. {PL} A ) )"),
        ("s16i", "mndlid", "b pl z", "|- ( ( G e. Mnd /\\ A e. X ) -> "
         f"( .0. {PL} A ) = A )"),
        ("s16", "syl2anc", "ge ae s16i"),
        ("s17", "3eqtrd", "s14 s15 s16"),
        ("s18", "oveq2d", "s17", f"|- ( {E} -> ( N .x. ( ( P + 1 ) .x. A ) "
         ") = ( N .x. A ) )"),
        ("s19", "3eqtrd", "s12 s13 s18"),
        ("s20", "eqcomd", "s19"),
        ("q0", "oveq2", "", f"|- ( m = {W} -> ( 2 x. m ) = ( 2 x. {W} ) )"),
        ("q1", "oveq1d", "q0", f"|- ( m = {W} -> ( ( 2 x. m ) .x. A ) = "
         f"( ( 2 x. {W} ) .x. A ) )"),
        ("q2", "eqeq2d", "q1", f"|- ( m = {W} -> ( ( N .x. A ) = "
         f"( ( 2 x. m ) .x. A ) <-> ( N .x. A ) = ( ( 2 x. {W} ) .x. A ) ) )"),
        ("q3", "rspcev", "q2", f"|- ( ( {W} e. NN0 /\\ ( N .x. A ) = "
         f"( ( 2 x. {W} ) .x. A ) ) -> {CON} )"),
        ("ex0", "syl2anc", "w s20 q3"),
        ("ex", "ex", "ex0"),
        ("lim", "rexlimdva", "ex"),
        ("qed", "mpd", "o2 lim"),
    ],
)

ALL = [mndmulg2mul]
