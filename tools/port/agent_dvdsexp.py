"""Divisibility between powers of one integer (Mathlib pow_dvd_pow_iff)."""
AUTHOR = "opus"

P = "( A e. ZZ /\\ 1 < ( abs ` A ) /\\ ( M e. NN0 /\\ N e. NN0 ) )"
AM = "( A ^ M )"
AN = "( A ^ N )"
BM = "( ( abs ` A ) ^ M )"
BN = "( ( abs ` A ) ^ N )"

expdvdsb = dict(
    label="expdvdsb", lean="pow__dvd__pow__iff",
    module="Mathlib.Algebra.GroupWithZero.Divisibility",
    text="A power of an integer of absolute value greater than one divides "
    "another power exactly when its exponent is not greater.  Mathlib "
    "states it for a nonzero nonunit; this is the integer case.  Compare "
    "~ dvdsexp .",
    hyps=[],
    concl=f"|- ( {P} -> ( {AM} || {AN} <-> M <_ N ) )",
    steps=[
        ("a", "simp1", "", f"|- ( {P} -> A e. ZZ )"),
        ("g", "simp2", "", f"|- ( {P} -> 1 < ( abs ` A ) )"),
        ("mn", "simp3", "", f"|- ( {P} -> ( M e. NN0 /\\ N e. NN0 ) )"),
        ("m", "simpld", "mn"),
        ("n", "simprd", "mn"),
        ("mz", "nn0zd", "m"),
        ("nz", "nn0zd", "n"),
        ("ac", "zcnd", "a"),
        ("ar", "abscld", "ac"),
        ("z", "0red", "", f"|- ( {P} -> 0 e. RR )"),
        ("o", "1red", "", f"|- ( {P} -> 1 e. RR )"),
        ("zo", "0lt1", "", "|- 0 < 1"),
        ("zo2", "a1i", "zo", f"|- ( {P} -> 0 < 1 )"),
        ("ap", "lttrd", "z o ar zo2 g"),
        ("ab", "absgt0", "",
         "|- ( A e. CC -> ( A =/= 0 <-> 0 < ( abs ` A ) ) )"),
        ("ab2", "syl", "ac ab"),
        ("a0", "mpbird", "ap ab2"),
        ("amz", "zexpcld", "a m"),
        ("anz", "zexpcld", "a n"),
        ("an0", "expne0d", "ac a0 nz", f"|- ( {P} -> {AN} =/= 0 )"),
        ("le1", "dvdsleabs2", "",
         f"|- ( ( {AM} e. ZZ /\\ {AN} e. ZZ /\\ {AN} =/= 0 ) -> "
         f"( {AM} || {AN} -> ( abs ` {AM} ) <_ ( abs ` {AN} ) ) )"),
        ("le2", "syl3anc", "amz anz an0 le1"),
        ("em", "absexpd", "ac m", f"|- ( {P} -> ( abs ` {AM} ) = {BM} )"),
        ("en", "absexpd", "ac n", f"|- ( {P} -> ( abs ` {AN} ) = {BN} )"),
        ("eb", "breq12d", "em en",
         f"|- ( {P} -> ( ( abs ` {AM} ) <_ ( abs ` {AN} ) <-> "
         f"{BM} <_ {BN} ) )"),
        ("lx", "leexp2d", "ar mz nz g",
         f"|- ( {P} -> ( M <_ N <-> {BM} <_ {BN} ) )"),
        ("eb2", "bitr4d", "eb lx",
         f"|- ( {P} -> ( ( abs ` {AM} ) <_ ( abs ` {AN} ) <-> "
         "M <_ N ) )"),
        ("fw", "sylibd", "le2 eb2",
         f"|- ( {P} -> ( {AM} || {AN} -> M <_ N ) )"),
        ("uz", "eluz", "",
         "|- ( ( M e. ZZ /\\ N e. ZZ ) -> "
         "( N e. ( ZZ>= ` M ) <-> M <_ N ) )"),
        ("uz2", "syl2anc", "mz nz uz"),
        ("de", "dvdsexp", "",
         "|- ( ( A e. ZZ /\\ M e. NN0 /\\ N e. ( ZZ>= ` M ) ) -> "
         f"{AM} || {AN} )"),
        ("de2", "3expia", "de",
         "|- ( ( A e. ZZ /\\ M e. NN0 ) -> "
         f"( N e. ( ZZ>= ` M ) -> {AM} || {AN} ) )"),
        ("de3", "syl2anc", "a m de2"),
        ("bw", "sylbird", "uz2 de3",
         f"|- ( {P} -> ( M <_ N -> {AM} || {AN} ) )"),
        ("r", "impbid", "fw bw"),
    ],
)

ALL = [expdvdsb]
