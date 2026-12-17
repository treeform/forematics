"""Squarefree positive integers, written as ` ( mmu ` A ) =/= 0 ` : products
of coprime factors, coprimality of the factors and powers (Mathlib
Squarefree on the naturals)."""
AUTHOR = "opus"
MSQF = "Mathlib.Data.Nat.Squarefree"


def thm(label, lean, text, concl, steps, dvlines=()):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=MSQF, text=text, hyps=[],
        concl=concl, steps=steps, dvlines=list(dvlines),
    )


AB = "( A x. B )"
MAB = f"( mmu ` {AB} )"
NA = "( mmu ` A ) =/= 0"
NB = "( mmu ` B ) =/= 0"
G = "( A gcd B ) = 1"
T2 = "( A e. NN /\\ B e. NN )"
T3 = f"( A e. NN /\\ B e. NN /\\ {G} )"

sqfmul = thm(
    "sqfmul", "Nat.squarefree__mul",
    "The product of two coprime positive integers is squarefree iff both "
    "are.  Compare ~ mumul .",
    f"|- ( {T3} -> ( {MAB} =/= 0 <-> ( {NA} /\\ {NB} ) ) )",
    [
        ("m", "mumul", "",
         f"|- ( {T3} -> {MAB} = ( ( mmu ` A ) x. ( mmu ` B ) ) )"),
        ("a", "simp1", "", f"|- ( {T3} -> A e. NN )"),
        ("b", "simp2", "", f"|- ( {T3} -> B e. NN )"),
        ("ma0", "mucl", "", "|- ( A e. NN -> ( mmu ` A ) e. ZZ )"),
        ("ma", "syl", "a ma0"),
        ("mac", "zcnd", "ma"),
        ("mb0", "mucl", "", "|- ( B e. NN -> ( mmu ` B ) e. ZZ )"),
        ("mb", "syl", "b mb0"),
        ("mbc", "zcnd", "mb"),
        ("e", "mulne0bd", "mac mbc"),
        ("n", "neeq1d", "m",
         f"|- ( {T3} -> ( {MAB} =/= 0 <-> "
         "( ( mmu ` A ) x. ( mmu ` B ) ) =/= 0 ) )"),
        ("qed", "bitr4d", "n e"),
    ],
)

C = f"( ( {T2} /\\ i e. ( ZZ>= ` 2 ) ) /\\ ( i || A /\\ i || B ) )"
sqfmulgcd = thm(
    "sqfmulgcd", "Nat.coprime__of__squarefree__mul",
    "The factors of a squarefree product of positive integers are coprime.",
    f"|- ( {T2} -> ( {MAB} =/= 0 -> {G} ) )",
    [
        ("a", "simplll", "", f"|- ( {C} -> A e. NN )"),
        ("b", "simpllr", "", f"|- ( {C} -> B e. NN )"),
        ("iu", "simplr", "", f"|- ( {C} -> i e. ( ZZ>= ` 2 ) )"),
        ("ia", "simprl", "", f"|- ( {C} -> i || A )"),
        ("ib", "simprr", "", f"|- ( {C} -> i || B )"),
        ("iz0", "eluzelz", "", "|- ( i e. ( ZZ>= ` 2 ) -> i e. ZZ )"),
        ("iz", "syl", "iu iz0"),
        ("az", "nnzd", "a"),
        ("bz", "nnzd", "b"),
        ("d10", "dvdsmulc", "",
         "|- ( ( i e. ZZ /\\ A e. ZZ /\\ i e. ZZ ) -> "
         "( i || A -> ( i x. i ) || ( A x. i ) ) )"),
        ("d11", "syl3anc", "iz az iz d10"),
        ("d1", "mpd", "ia d11"),
        ("d20", "dvdscmul", "",
         "|- ( ( i e. ZZ /\\ B e. ZZ /\\ A e. ZZ ) -> "
         f"( i || B -> ( A x. i ) || {AB} ) )"),
        ("d21", "syl3anc", "iz bz az d20"),
        ("d2", "mpd", "ib d21"),
        ("ii", "zmulcld", "iz iz"),
        ("ai", "zmulcld", "az iz"),
        ("abz", "zmulcld", "az bz"),
        ("d3", "dvdstrd", "ii ai abz d1 d2"),
        ("ic", "zcnd", "iz"),
        ("sq", "sqvald", "ic"),
        ("d4", "eqbrtrd", "sq d3"),
        ("abn", "nnmulcld", "a b"),
        ("mv0", "muval1", "",
         f"|- ( ( {AB} e. NN /\\ i e. ( ZZ>= ` 2 ) /\\ ( i ^ 2 ) || {AB} ) "
         f"-> {MAB} = 0 )"),
        ("mv", "syl3anc", "abn iu d4 mv0"),
        ("r", "rexlimdva2", "mv",
         f"|- ( {T2} -> ( E. i e. ( ZZ>= ` 2 ) ( i || A /\\ i || B ) -> "
         f"{MAB} = 0 ) )"),
        ("nc", "ncoprmgcdne1b", "",
         f"|- ( {T2} -> ( E. i e. ( ZZ>= ` 2 ) ( i || A /\\ i || B ) <-> "
         "( A gcd B ) =/= 1 ) )"),
        ("s", "sylbird", "nc r"),
        ("qed", "necon1d", "s"),
    ],
    dvlines=["$d i A $.", "$d i B $."],
)

M = f"{MAB} =/= 0"
F = f"( {T2} /\\ {M} )"
K = f"( {T2} /\\ ( {G} /\\ {NA} /\\ {NB} ) )"
E0 = (f"|- ( ( A e. NN /\\ B e. NN /\\ {G} ) -> ( {M} <-> "
      f"( {NA} /\\ {NB} ) ) )")
sqfmulb = thm(
    "sqfmulb", "Nat.squarefree__mul__iff",
    "A product of two positive integers is squarefree iff the factors are "
    "coprime and squarefree.",
    f"|- ( {T2} -> ( {M} <-> ( {G} /\\ {NA} /\\ {NB} ) ) )",
    [
        ("g0", "sqfmulgcd", "", f"|- ( {T2} -> ( {M} -> {G} ) )"),
        ("g", "imp", "g0"),
        ("a", "simpll", "", f"|- ( {F} -> A e. NN )"),
        ("b", "simplr", "", f"|- ( {F} -> B e. NN )"),
        ("m", "simpr", "", f"|- ( {F} -> {M} )"),
        ("e0", "sqfmul", "", E0),
        ("e", "syl3anc", "a b g e0"),
        ("p", "mpbid", "m e"),
        ("pa", "simpld", "p"),
        ("pb", "simprd", "p"),
        ("fw", "3jca", "g pa pb"),
        ("ka", "simpll", "", f"|- ( {K} -> A e. NN )"),
        ("kb", "simplr", "", f"|- ( {K} -> B e. NN )"),
        ("kg", "simpr1", "", f"|- ( {K} -> {G} )"),
        ("kna", "simpr2", "", f"|- ( {K} -> {NA} )"),
        ("knb", "simpr3", "", f"|- ( {K} -> {NB} )"),
        ("ke", "syl3anc", "ka kb kg e0"),
        ("kj", "jca", "kna knb"),
        ("bw", "mpbird", "kj ke"),
        ("qed", "impbida", "fw bw"),
    ],
)

AK = "( A ^ K )"
MK = f"( mmu ` {AK} ) =/= 0"
TP = "( A e. ( ZZ>= ` 2 ) /\\ K e. NN )"
FP = f"( {TP} /\\ {MK} )"
GP = f"( {TP} /\\ K =/= 1 )"
BP = f"( {TP} /\\ ( {NA} /\\ K = 1 ) )"
sqfexp = thm(
    "sqfexp", "Nat.squarefree__pow__iff",
    "A positive power of an integer greater than 1 is squarefree iff the "
    "integer is squarefree and the exponent is 1.",
    f"|- ( {TP} -> ( {MK} <-> ( {NA} /\\ K = 1 ) ) )",
    [
        ("tu", "simpl", "", f"|- ( {TP} -> A e. ( ZZ>= ` 2 ) )"),
        ("tk", "simpr", "", f"|- ( {TP} -> K e. NN )"),
        ("tn0", "eluz2nn", "", "|- ( A e. ( ZZ>= ` 2 ) -> A e. NN )"),
        ("tn", "syl", "tu tn0"),
        ("tz", "nnzd", "tn"),
        ("tk0", "nnnn0d", "tk"),
        ("tak", "nnexpcld", "tn tk0"),
        ("dv0", "iddvdsexp", "",
         f"|- ( ( A e. ZZ /\\ K e. NN ) -> A || {AK} )"),
        ("dv", "syl2anc", "tz tk dv0"),
        ("sq0", "dvdssqf", "",
         f"|- ( ( {AK} e. NN /\\ A e. NN /\\ A || {AK} ) -> "
         f"( {MK} -> {NA} ) )"),
        ("sq1", "syl3anc", "tak tn dv sq0"),
        ("fa", "imp", "sq1"),
        ("gk", "simplr", "", f"|- ( {GP} -> K e. NN )"),
        ("gn", "simpr", "", f"|- ( {GP} -> K =/= 1 )"),
        ("gj", "jca", "gk gn"),
        ("k20", "eluz2b3", "",
         "|- ( K e. ( ZZ>= ` 2 ) <-> ( K e. NN /\\ K =/= 1 ) )"),
        ("k21", "biimpri", "k20",
         "|- ( ( K e. NN /\\ K =/= 1 ) -> K e. ( ZZ>= ` 2 ) )"),
        ("k2", "syl", "gj k21"),
        ("gu", "simpl", "", f"|- ( {GP} -> {TP} )"),
        ("gz", "syl", "gu tz"),
        ("gu2", "syl", "gu tu"),
        ("gak", "syl", "gu tak"),
        ("k2nn0", "2nn0", ""),
        ("g2", "a1i", "k2nn0", f"|- ( {GP} -> 2 e. NN0 )"),
        ("dx0", "dvdsexp", "",
         "|- ( ( A e. ZZ /\\ 2 e. NN0 /\\ K e. ( ZZ>= ` 2 ) ) -> "
         f"( A ^ 2 ) || {AK} )"),
        ("dx", "syl3anc", "gz g2 k2 dx0"),
        ("mv0", "muval1", "",
         f"|- ( ( {AK} e. NN /\\ A e. ( ZZ>= ` 2 ) /\\ ( A ^ 2 ) || {AK} ) "
         f"-> ( mmu ` {AK} ) = 0 )"),
        ("mv", "syl3anc", "gak gu2 dx mv0"),
        ("ex", "ex", "mv"),
        ("nc", "necon1d", "ex"),
        ("fk", "imp", "nc"),
        ("fw", "jca", "fa fk"),
        ("b1", "simprr", "", f"|- ( {BP} -> K = 1 )"),
        ("bu", "simpl", "", f"|- ( {BP} -> {TP} )"),
        ("be", "oveq2d", "b1", f"|- ( {BP} -> {AK} = ( A ^ 1 ) )"),
        ("bn", "syl", "bu tn"),
        ("bc", "nncnd", "bn"),
        ("be1", "exp1d", "bc"),
        ("be2", "eqtrd", "be be1"),
        ("bf", "fveq2d", "be2",
         f"|- ( {BP} -> ( mmu ` {AK} ) = ( mmu ` A ) )"),
        ("bne", "neeq1d", "bf",
         f"|- ( {BP} -> ( {MK} <-> {NA} ) )"),
        ("ba", "simprl", "", f"|- ( {BP} -> {NA} )"),
        ("bw", "mpbird", "ba bne"),
        ("qed", "impbida", "fw bw"),
    ],
)

ALL = [sqfmul, sqfmulgcd, sqfmulb, sqfexp]
