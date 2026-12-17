"""Upper bounds for a rising factorial and for the factorial of twice a
number, from the falling factorial bound ~ fallfacleexp ."""
AUTHOR = "opus"
FB = "Mathlib.Data.Nat.Factorial.Basic"

C2 = "( N e. NN0 /\\ K e. NN0 )"
risefacleexp = dict(
    label="risefacleexp", lean="ascFactorial__le__pow__add", module=FB,
    text="A rising factorial starting at a positive integer is at most the "
    "power of its last factor.  Compare ~ fallfacleexp .",
    hyps=[],
    concl=f"|- ( {C2} -> ( ( N + 1 ) RiseFac K ) <_ ( ( N + K ) ^ K ) )",
    steps=[
        ("n", "simpl", "", f"|- ( {C2} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {C2} -> K e. NN0 )"),
        ("nk", "nn0addcld", "n k"),
        ("le0", "fallfacleexp", "",
         "|- ( ( ( N + K ) e. NN0 /\\ K e. NN0 ) -> "
         "( ( N + K ) FallFac K ) <_ ( ( N + K ) ^ K ) )"),
        ("le", "syl2anc", "nk k le0"),
        ("nc", "nn0cnd", "n"),
        ("eq0", "fallfacrisefac", "",
         "|- ( ( N e. CC /\\ K e. NN0 ) -> ( ( N + K ) FallFac K ) = "
         "( ( N + 1 ) RiseFac K ) )"),
        ("eq", "syl2anc", "nc k eq0"),
        ("qed", "eqbrtrrd", "eq le"),
    ],
)

FN = "( ! ` N )"
RN = "( ( N + 1 ) RiseFac N )"
PN = "( ( N + N ) ^ N )"
TN = "( ( 2 x. N ) ^ N )"
fac2mulle = dict(
    label="fac2mulle", lean="factorial__two__mul__le", module=FB,
    text="The factorial of twice a number is at most the product of a "
    "power of twice that number and the factorial of the number.  "
    "Compare ~ faclbnd8 .",
    hyps=[],
    concl=f"|- ( N e. NN0 -> ( ! ` ( 2 x. N ) ) <_ ( {TN} x. {FN} ) )",
    steps=[
        ("n", "id", "", "|- ( N e. NN0 -> N e. NN0 )"),
        ("le0", "risefacleexp", "",
         f"|- ( ( N e. NN0 /\\ N e. NN0 ) -> {RN} <_ {PN} )"),
        ("le", "syl2anc", "n n le0"),
        ("f", "faccld", "n"),
        ("fr", "nnred", "f"),
        ("fn0", "nnnn0d", "f"),
        ("fge", "nn0ge0d", "fn0"),
        ("n1", "peano2nn0", "", "|- ( N e. NN0 -> ( N + 1 ) e. NN0 )"),
        ("rc0", "nn0risefaccl", "",
         f"|- ( ( ( N + 1 ) e. NN0 /\\ N e. NN0 ) -> {RN} e. NN0 )"),
        ("rc", "syl2anc", "n1 n rc0"),
        ("rr", "nn0red", "rc"),
        ("nn", "nn0addcld", "n n"),
        ("pc", "nn0expcld", "nn n"),
        ("pr", "nn0red", "pc"),
        ("m", "lemul2ad", "rr pr fr fge le"),
        ("fr0", "facrisefac", "",
         f"|- ( ( N e. NN0 /\\ N e. NN0 ) -> ( {FN} x. {RN} ) = "
         "( ! ` ( N + N ) ) )"),
        ("fr2", "syl2anc", "n n fr0"),
        ("m2", "eqbrtrrd", "fr2 m"),
        ("nc", "nn0cnd", "n"),
        ("t", "2timesd", "nc"),
        ("tf", "fveq2d", "t",
         "|- ( N e. NN0 -> ( ! ` ( 2 x. N ) ) = ( ! ` ( N + N ) ) )"),
        ("tp", "oveq1d", "t", f"|- ( N e. NN0 -> {TN} = {PN} )"),
        ("tm", "oveq1d", "tp",
         f"|- ( N e. NN0 -> ( {TN} x. {FN} ) = ( {PN} x. {FN} ) )"),
        ("pcc", "nn0cnd", "pc"),
        ("fc", "nncnd", "f"),
        ("cm", "mulcomd", "pcc fc"),
        ("rhs", "eqtrd", "tm cm"),
        ("qed", "3brtr4d", "m2 tf rhs"),
    ],
)

ALL = [risefacleexp, fac2mulle]
