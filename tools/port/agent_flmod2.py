"""Fractional part and the modulo operation on the reals."""
AUTHOR = "opus"
MRING = "Mathlib.Algebra.Order.Floor.Ring"
MMOD = "Mathlib.Data.Int.ModEq"


def thm(label, lean, module, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


mod1eq0b = thm(
    "mod1eq0b", "Int.fract__eq__zero__iff", MRING,
    "The fractional part of a real number is zero iff the number is an "
    "integer.  Biconditional form of ~ zmod10 .",
    "|- ( A e. RR -> ( ( A mod 1 ) = 0 <-> A e. ZZ ) )",
    [
        ("o", "1rp", ""),
        ("t", "mod0", "", "|- ( ( A e. RR /\\ 1 e. RR+ ) -> "
         "( ( A mod 1 ) = 0 <-> ( A / 1 ) e. ZZ ) )"),
        ("t2", "mpan2", "o t"),
        ("a", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("ca", "recnd", "a"),
        ("d", "div1d", "ca"),
        ("e", "eleq1d", "d",
         "|- ( A e. RR -> ( ( A / 1 ) e. ZZ <-> A e. ZZ ) )"),
        ("q", "bitrd", "t2 e"),
    ],
)

flmod10 = thm(
    "flmod10", "Int.floor__fract", MRING,
    "The floor of the fractional part of a real number is zero.  Compare "
    "~ modfrac .",
    "|- ( A e. RR -> ( |_ ` ( A mod 1 ) ) = 0 )",
    [
        ("o", "1rp", ""),
        ("t", "modelico", "", "|- ( ( A e. RR /\\ 1 e. RR+ ) -> "
         "( A mod 1 ) e. ( 0 [,) 1 ) )"),
        ("t2", "mpan2", "o t"),
        ("f", "ico01fl0", "", "|- ( ( A mod 1 ) e. ( 0 [,) 1 ) -> "
         "( |_ ` ( A mod 1 ) ) = 0 )"),
        ("q", "syl", "t2 f"),
    ],
)

P3 = "( A e. RR /\\ B e. RR+ /\\ C e. NN )"
K = "( |_ ` ( A / ( B x. C ) ) )"
modmodmul = thm(
    "modmodmul", "Int.mod__mul__right__mod", MMOD,
    "Reducing modulo a multiple of a positive real and then modulo the "
    "real itself is the same as reducing modulo the real.  Compare "
    "~ modabs2 .",
    f"|- ( {P3} -> ( ( A mod ( B x. C ) ) mod B ) = ( A mod B ) )",
    [
        ("a", "simp1", "", f"|- ( {P3} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {P3} -> B e. RR+ )"),
        ("c", "simp3", "", f"|- ( {P3} -> C e. NN )"),
        ("crp", "nnrpd", "c"),
        ("d", "rpmulcld", "b crp"),
        ("mvi", "modval", "", "|- ( ( A e. RR /\\ ( B x. C ) e. RR+ ) -> "
         f"( A mod ( B x. C ) ) = ( A - ( ( B x. C ) x. {K} ) ) )"),
        ("mv", "syl2anc", "a d mvi"),
        ("dv", "rerpdivcld", "a d"),
        ("k", "flcld", "dv"),
        ("ck", "zcnd", "k"),
        ("cb", "rpcnd", "b"),
        ("cc", "nncnd", "c"),
        ("as", "mulassd", "cb cc ck"),
        ("e1", "oveq2d", "as", f"|- ( {P3} -> ( A - ( ( B x. C ) x. {K} ) ) "
         f"= ( A - ( B x. ( C x. {K} ) ) ) )"),
        ("e2", "eqtrd", "mv e1"),
        ("e3", "oveq1d", "e2", f"|- ( {P3} -> ( ( A mod ( B x. C ) ) mod B ) "
         f"= ( ( A - ( B x. ( C x. {K} ) ) ) mod B ) )"),
        ("zc", "nnzd", "c"),
        ("n", "zmulcld", "zc k"),
        ("cy", "modcyc2", "", "|- ( ( A e. RR /\\ B e. RR+ /\\ "
         f"( C x. {K} ) e. ZZ ) -> ( ( A - ( B x. ( C x. {K} ) ) ) mod B ) "
         "= ( A mod B ) )"),
        ("cy2", "syl3anc", "a b n cy"),
        ("q", "eqtrd", "e3 cy2"),
    ],
)

H = "( A mod ( M x. N ) ) = ( B mod ( M x. N ) )"
PM = f"( ( A e. RR /\\ B e. RR ) /\\ ( M e. NN /\\ N e. RR+ ) /\\ {H} )"


def red(v, hyp):
    """Returns steps reducing ` v ` modulo ` ( M x. N ) ` and then ` N `."""
    return [
        (f"m{v}i", "modmodmul", "", f"|- ( ( {v} e. RR /\\ N e. RR+ /\\ "
         f"M e. NN ) -> ( ( {v} mod ( N x. M ) ) mod N ) = ( {v} mod N ) )"),
        (f"m{v}", "syl3anc", f"{hyp} n m m{v}i"),
        (f"r{v}", "oveq2d", "mc", f"|- ( {PM} -> ( {v} mod ( M x. N ) ) = "
         f"( {v} mod ( N x. M ) ) )"),
        (f"s{v}", "oveq1d", f"r{v}", f"|- ( {PM} -> ( ( {v} mod ( M x. N ) ) "
         f"mod N ) = ( ( {v} mod ( N x. M ) ) mod N ) )"),
        (f"e{v}", "eqtrd", f"s{v} m{v}"),
    ]


modeqmull = thm(
    "modeqmull", "Int.ModEq.of__mul__left", MMOD,
    "Two reals congruent modulo a positive integer multiple of a positive "
    "real are congruent modulo that real.  Compare ~ modabs .",
    f"|- ( {PM} -> ( A mod N ) = ( B mod N ) )",
    [
        ("a", "simp1l", "", f"|- ( {PM} -> A e. RR )"),
        ("b", "simp1r", "", f"|- ( {PM} -> B e. RR )"),
        ("m", "simp2l", "", f"|- ( {PM} -> M e. NN )"),
        ("n", "simp2r", "", f"|- ( {PM} -> N e. RR+ )"),
        ("h", "simp3", "", f"|- ( {PM} -> {H} )"),
        ("cm", "nncnd", "m"),
        ("cn", "rpcnd", "n"),
        ("mc", "mulcomd", "cm cn"),
        *red("A", "a"),
        *red("B", "b"),
        ("h2", "oveq1d", "h", f"|- ( {PM} -> ( ( A mod ( M x. N ) ) mod N ) "
         "= ( ( B mod ( M x. N ) ) mod N ) )"),
        ("q", "3eqtr3d", "h2 eA eB"),
    ],
)

PN = "( A e. RR /\\ B e. RR /\\ C e. RR+ )"
NEG = "( -u A mod C ) = ( -u B mod C )"
POS = "( A mod C ) = ( B mod C )"
modnegb = thm(
    "modnegb", "Int.neg__modEq__neg", MMOD,
    "The negatives of two reals are congruent modulo a positive real iff "
    "the reals are.  Biconditional form of ~ modnegd .",
    f"|- ( {PN} -> ( {NEG} <-> {POS} ) )",
    [
        ("fa", "simpl1", "", f"|- ( ( {PN} /\\ {NEG} ) -> A e. RR )"),
        ("fb", "simpl2", "", f"|- ( ( {PN} /\\ {NEG} ) -> B e. RR )"),
        ("fc", "simpl3", "", f"|- ( ( {PN} /\\ {NEG} ) -> C e. RR+ )"),
        ("fh", "simpr", "", f"|- ( ( {PN} /\\ {NEG} ) -> {NEG} )"),
        ("fma", "renegcld", "fa"),
        ("fmb", "renegcld", "fb"),
        ("f1", "modnegd", "fma fmb fc fh"),
        ("fca", "recnd", "fa"),
        ("fcb", "recnd", "fb"),
        ("na", "negnegd", "fca"),
        ("nb", "negnegd", "fcb"),
        ("f2", "oveq1d", "na", f"|- ( ( {PN} /\\ {NEG} ) -> "
         "( -u -u A mod C ) = ( A mod C ) )"),
        ("f3", "oveq1d", "nb", f"|- ( ( {PN} /\\ {NEG} ) -> "
         "( -u -u B mod C ) = ( B mod C ) )"),
        ("f4", "3eqtr3d", "f1 f2 f3"),
        ("fw", "ex", "f4"),
        ("ga", "simpl1", "", f"|- ( ( {PN} /\\ {POS} ) -> A e. RR )"),
        ("gb", "simpl2", "", f"|- ( ( {PN} /\\ {POS} ) -> B e. RR )"),
        ("gc", "simpl3", "", f"|- ( ( {PN} /\\ {POS} ) -> C e. RR+ )"),
        ("gh", "simpr", "", f"|- ( ( {PN} /\\ {POS} ) -> {POS} )"),
        ("g1", "modnegd", "ga gb gc gh"),
        ("bw", "ex", "g1"),
        ("q", "impbid", "fw bw"),
    ],
)

ALL = [mod1eq0b, flmod10, modmodmul, modeqmull, modnegb]
