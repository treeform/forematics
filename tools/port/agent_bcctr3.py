"""Every binomial coefficient in a row is at most the one at the floor of
half the row number, for odd rows as well as even ones."""
AUTHOR = "opus"
CB = "Mathlib.Data.Nat.Choose.Basic"

T = "( N e. NN0 /\\ K e. ZZ )"
H2 = "( N / 2 )"
M = f"( |_ ` {H2} )"
M1 = f"( {M} + 1 )"
CA = f"( {T} /\\ K <_ {M} )"
CB2 = f"( {T} /\\ {M} < K )"
NK = "( N - K )"


def bm0(j):
    """Returns the instance of bcmono with lower index j."""
    return (f"|- ( ( N e. NN0 /\\ {M} e. ( ZZ>= ` {j} ) /\\ {M} <_ {H2} ) "
            f"-> ( N _C {j} ) <_ ( N _C {M} ) )")


def eu(j):
    """Returns the instance of eluz with lower bound j."""
    return (f"|- ( ( {j} e. ZZ /\\ {M} e. ZZ ) -> "
            f"( {M} e. ( ZZ>= ` {j} ) <-> {j} <_ {M} ) )")


bcmaxfl = dict(
    label="bcmaxfl", lean="Nat.choose__le__middle", module=CB,
    text="The binomial coefficient at the floor of half the row number is "
    "the largest in its row.  This extends ~ bcmax to odd rows.",
    hyps=[],
    concl=f"|- ( {T} -> ( N _C K ) <_ ( N _C {M} ) )",
    steps=[
        ("n", "simpl", "", f"|- ( {T} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {T} -> K e. ZZ )"),
        ("nr", "nn0red", "n"),
        ("nz", "nn0zd", "n"),
        ("kr", "zred", "k"),
        ("h", "rehalfcld", "nr"),
        ("mz", "flcld", "h"),
        ("mr", "zred", "mz"),
        ("ml0", "flle", "", f"|- ( {H2} e. RR -> {M} <_ {H2} )"),
        ("ml", "syl", "h ml0"),
        # K <_ M.
        ("an", "adantr", "n", f"|- ( {CA} -> N e. NN0 )"),
        ("ak", "adantr", "k", f"|- ( {CA} -> K e. ZZ )"),
        ("amz", "adantr", "mz", f"|- ( {CA} -> {M} e. ZZ )"),
        ("aml", "adantr", "ml", f"|- ( {CA} -> {M} <_ {H2} )"),
        ("al", "simpr", "", f"|- ( {CA} -> K <_ {M} )"),
        ("ae0", "eluz", "", eu("K")),
        ("ae1", "syl2anc", "ak amz ae0"),
        ("ae", "mpbird", "al ae1"),
        ("ab0", "bcmono", "", bm0("K")),
        ("ca", "syl3anc", "an ae aml ab0"),
        # M < K.
        ("bn", "adantr", "n", f"|- ( {CB2} -> N e. NN0 )"),
        ("bk", "adantr", "k", f"|- ( {CB2} -> K e. ZZ )"),
        ("bnz", "adantr", "nz", f"|- ( {CB2} -> N e. ZZ )"),
        ("bnr", "adantr", "nr", f"|- ( {CB2} -> N e. RR )"),
        ("bkr", "adantr", "kr", f"|- ( {CB2} -> K e. RR )"),
        ("bh", "adantr", "h", f"|- ( {CB2} -> {H2} e. RR )"),
        ("bmz", "adantr", "mz", f"|- ( {CB2} -> {M} e. ZZ )"),
        ("bml", "adantr", "ml", f"|- ( {CB2} -> {M} <_ {H2} )"),
        ("b1", "simpr", "", f"|- ( {CB2} -> {M} < K )"),
        ("b2a", "zltp1led", "bmz bk"),
        ("b2", "mpbid", "b1 b2a"),
        ("m1z", "peano2zd", "bmz"),
        ("m1r", "zred", "m1z"),
        ("m1c", "recnd", "m1r"),
        ("b30", "flltp1", "", f"|- ( {H2} e. RR -> {H2} < {M1} )"),
        ("b3", "syl", "bh b30"),
        ("two", "2rp", ""),
        ("btwo", "a1i", "two", f"|- ( {CB2} -> 2 e. RR+ )"),
        ("b4a", "ltdivmuld", "bnr m1r btwo"),
        ("b4", "mpbid", "b3 b4a"),
        ("b5", "2timesd", "m1c"),
        ("b6", "breqtrd", "b4 b5"),
        ("b7a", "ltsubaddd", "bnr m1r m1r"),
        ("b7", "mpbird", "b6 b7a"),
        ("b8a", "lesub2d", "m1r bkr bnr"),
        ("b8", "mpbid", "b2 b8a"),
        ("nkz", "zsubcld", "bnz bk"),
        ("nkr", "zred", "nkz"),
        ("nm1r", "resubcld", "bnr m1r"),
        ("b9", "lelttrd", "nkr nm1r m1r b8 b7"),
        ("b10a", "zleltp1", "",
         f"|- ( ( {NK} e. ZZ /\\ {M} e. ZZ ) -> "
         f"( {NK} <_ {M} <-> {NK} < {M1} ) )"),
        ("b10b", "syl2anc", "nkz bmz b10a"),
        ("b10", "mpbird", "b9 b10b"),
        ("be0", "eluz", "", eu(NK)),
        ("be1", "syl2anc", "nkz bmz be0"),
        ("be", "mpbird", "b10 be1"),
        ("bb0", "bcmono", "", bm0(NK)),
        ("bb", "syl3anc", "bn be bml bb0"),
        ("cm0", "bccmpl", "", f"|- ( {T} -> ( N _C K ) = ( N _C {NK} ) )"),
        ("cm", "adantr", "cm0",
         f"|- ( {CB2} -> ( N _C K ) = ( N _C {NK} ) )"),
        ("cb", "eqbrtrd", "cm bb"),
        ("qed", "ltlecasei", "cb ca mr kr"),
    ],
)

CBD = "Mathlib.Data.Nat.Choose.Bounds"
TK = "( N e. NN0 /\\ K e. NN0 )"
PK = "( N ^ K )"
FK = "( ! ` K )"
Q = f"( {PK} / {FK} )"
CL = f"( {TK} /\\ N < K )"
CE = f"( {TK} /\\ K <_ N )"
FF = "( N FallFac K )"

bcleexpfac = dict(
    label="bcleexpfac", lean="Nat.choose__le__pow__div", module=CBD,
    text="A binomial coefficient is at most the power of the row number "
    "divided by the factorial of the column.  Compare ~ fallfacleexp .",
    hyps=[],
    concl=f"|- ( {TK} -> ( N _C K ) <_ {Q} )",
    steps=[
        ("n", "simpl", "", f"|- ( {TK} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {TK} -> K e. NN0 )"),
        ("nr", "nn0red", "n"),
        ("kr", "nn0red", "k"),
        ("kz", "nn0zd", "k"),
        ("p", "nn0expcld", "n k"),
        ("pr", "nn0red", "p"),
        ("f", "faccld", "k"),
        ("fp", "nnrpd", "f"),
        # N < K: the coefficient is zero.
        ("ln", "adantr", "n", f"|- ( {CL} -> N e. NN0 )"),
        ("lk", "adantr", "kz", f"|- ( {CL} -> K e. ZZ )"),
        ("ll", "simpr", "", f"|- ( {CL} -> N < K )"),
        ("lo", "olcd", "ll", f"|- ( {CL} -> ( K < 0 \\/ N < K ) )"),
        ("lz0", "bcval4", "",
         "|- ( ( N e. NN0 /\\ K e. ZZ /\\ ( K < 0 \\/ N < K ) ) -> "
         "( N _C K ) = 0 )"),
        ("lz", "syl3anc", "ln lk lo lz0"),
        ("g0", "nn0ge0d", "p"),
        ("g1", "divge0d", "pr fp g0"),
        ("lg", "adantr", "g1", f"|- ( {CL} -> 0 <_ {Q} )"),
        ("cl", "eqbrtrd", "lz lg"),
        # K <_ N: through the falling factorial.
        ("ek", "adantr", "k", f"|- ( {CE} -> K e. NN0 )"),
        ("en", "adantr", "n", f"|- ( {CE} -> N e. NN0 )"),
        ("el", "simpr", "", f"|- ( {CE} -> K <_ N )"),
        ("ej", "3jca", "ek en el"),
        ("ez0", "elfz2nn0", "",
         "|- ( K e. ( 0 ... N ) <-> ( K e. NN0 /\\ N e. NN0 /\\ K <_ N ) )"),
        ("ez1", "biimpri", "ez0"),
        ("ez", "syl", "ej ez1"),
        ("eb0", "bcfallfac", "",
         f"|- ( K e. ( 0 ... N ) -> ( N _C K ) = ( {FF} / {FK} ) )"),
        ("eb", "syl", "ez eb0"),
        ("ff0", "fallfacleexp", "", f"|- ( {TK} -> {FF} <_ {PK} )"),
        ("fr0", "refallfaccl", "",
         f"|- ( ( N e. RR /\\ K e. NN0 ) -> {FF} e. RR )"),
        ("fr", "syl2anc", "nr k fr0"),
        ("dl", "lediv1dd", "fr pr fp ff0"),
        ("edl", "adantr", "dl",
         f"|- ( {CE} -> ( {FF} / {FK} ) <_ {Q} )"),
        ("ce", "eqbrtrd", "eb edl"),
        ("qed", "ltlecasei", "cl ce nr kr"),
    ],
)

bcleexp = dict(
    label="bcleexp", lean="Nat.choose__le__pow", module=CBD,
    text="A binomial coefficient is at most the power of the row number "
    "with the column as exponent.",
    hyps=[],
    concl=f"|- ( {TK} -> ( N _C K ) <_ {PK} )",
    steps=[
        ("n", "simpl", "", f"|- ( {TK} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {TK} -> K e. NN0 )"),
        ("kz", "nn0zd", "k"),
        ("p", "nn0expcld", "n k"),
        ("pr", "nn0red", "p"),
        ("f", "faccld", "k"),
        ("fp", "nnrpd", "f"),
        ("qr", "rerpdivcld", "pr fp"),
        ("c0", "bccl", "",
         "|- ( ( N e. NN0 /\\ K e. ZZ ) -> ( N _C K ) e. NN0 )"),
        ("c", "syl2anc", "n kz c0"),
        ("cr", "nn0red", "c"),
        ("a", "bcleexpfac", "", f"|- ( {TK} -> ( N _C K ) <_ {Q} )"),
        ("b0", "nn0ledivnn", "",
         f"|- ( ( {PK} e. NN0 /\\ {FK} e. NN ) -> {Q} <_ {PK} )"),
        ("b", "syl2anc", "p f b0"),
        ("qed", "letrd", "cr qr pr a b"),
    ],
)

ALL = [bcmaxfl, bcleexpfac, bcleexp]
