"""Binomial coefficients: vanishing, products with factorials, symmetry and
the multiplicative recurrences without division, in closed form."""
AUTHOR = "opus"
CB = "Mathlib.Data.Nat.Choose.Basic"


def thm(label, lean, text, ante, concl, steps):
    """Packs one closed theorem."""
    return dict(
        label=label, lean=lean, module=CB, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def ad(name, src, ctx, body):
    """Weakens ` ( A -> body ) ` to ` ( ctx -> body ) ` with ` adantr ` ."""
    return (name, "adantr", src, f"|- ( {ctx} -> {body} )")


A = "( N e. NN0 /\\ K e. NN0 )"
C = "( N _C K )"
LE = f"( {A} /\\ K <_ N )"
GT = f"( {A} /\\ -. K <_ N )"
B4 = ("|- ( ( N e. NN0 /\\ K e. ZZ /\\ ( K < 0 \\/ N < K ) ) -> "
      f"{C} = 0 )")
EF = ("|- ( K e. ( 0 ... N ) <-> ( K e. NN0 /\\ N e. NN0 /\\ "
      "K <_ N ) )")

BASE = [
    ("n", "simpl", "", f"|- ( {A} -> N e. NN0 )"),
    ("k", "simpr", "", f"|- ( {A} -> K e. NN0 )"),
    ("kz", "nn0zd", "k"),
    ("nr", "nn0red", "n"),
    ("kr", "nn0red", "k"),
]

LECASE = [
    ad("an", "n", LE, "N e. NN0"),
    ad("ak", "k", LE, "K e. NN0"),
    ("al", "simpr", "", f"|- ( {LE} -> K <_ N )"),
    ("aj", "3jca", "ak an al"),
    ("ef", "elfz2nn0", "", EF),
    ("kf", "sylibr", "aj ef"),
]

GTCASE = [
    ("bl", "lenltd", "kr nr"),
    ("bl2", "ltnled", "nr kr"),
    ("bn", "simpr", "", f"|- ( {GT} -> -. K <_ N )"),
    ad("bl3", "bl2", GT, "( N < K <-> -. K <_ N )"),
    ("blt", "mpbird", "bn bl3"),
    ad("bnn", "n", GT, "N e. NN0"),
    ad("bkz", "kz", GT, "K e. ZZ"),
    ("bo", "olcd", "blt", f"|- ( {GT} -> ( K < 0 \\/ N < K ) )"),
    ("b4", "bcval4", "", B4),
    ("bc0", "syl3anc", "bnn bkz bo b4"),
    ("bor", "1red", "", f"|- ( {GT} -> 1 e. RR )"),
    ("boc", "1cnd", "", f"|- ( {GT} -> 1 e. CC )"),
]

bceq0 = thm(
    "bceq0", "choose__eq__zero__iff",
    "A binomial coefficient with nonnegative arguments vanishes exactly "
    "when the lower argument exceeds the upper one.  Compare ~ bcval4 and "
    "~ bccl2 .",
    A, f"( {C} = 0 <-> N < K )",
    BASE + LECASE + [
        ("b2", "bccl2", "", f"|- ( K e. ( 0 ... N ) -> {C} e. NN )"),
        ("b3", "syl", "kf b2"),
        ("b5", "nnne0d", "b3"),
        ("b6", "ex", "b5"),
        ("l", "lenltd", "kr nr"),
        ("b7", "sylbird", "l b6"),
        ("fwd", "necon4bd", "b7"),
        ("c1", "simpr", "", f"|- ( ( {A} /\\ N < K ) -> N < K )"),
        ("c2", "olcd", "c1", f"|- ( ( {A} /\\ N < K ) -> "
         "( K < 0 \\/ N < K ) )"),
        ad("c3", "n", f"( {A} /\\ N < K )", "N e. NN0"),
        ad("c4", "kz", f"( {A} /\\ N < K )", "K e. ZZ"),
        ("c4i", "bcval4", "", B4),
        ("c5", "syl3anc", "c3 c4 c2 c4i"),
        ("bwd", "ex", "c5"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

FK = "( ! ` K )"
FS = "( ! ` ( N - K ) )"
FN = "( ! ` N )"
AF = "K e. ( 0 ... N )"
D = f"( {FS} x. {FK} )"

bcfacmul = thm(
    "bcfacmul", "choose__mul__factorial__mul__factorial",
    "A binomial coefficient times the factorials of the lower argument and "
    "of the difference is the factorial of the upper argument.  This is "
    "~ bcval2 without division.",
    AF, f"( ( {C} x. {FK} ) x. {FS} ) = {FN}",
    [
        ("v", "bcval2", "", f"|- ( {AF} -> {C} = ( {FN} / {D} ) )"),
        ("k", "elfznn0", "", f"|- ( {AF} -> K e. NN0 )"),
        ("n", "elfz3nn0", "", f"|- ( {AF} -> N e. NN0 )"),
        ("s", "fznn0sub", "", f"|- ( {AF} -> ( N - K ) e. NN0 )"),
        ("fk", "faccld", "k"),
        ("fs", "faccld", "s"),
        ("fn", "faccld", "n"),
        ("fkc", "nncnd", "fk"),
        ("fsc", "nncnd", "fs"),
        ("fnc", "nncnd", "fn"),
        ("dn", "nnmulcld", "fs fk"),
        ("dc", "nncnd", "dn"),
        ("dne", "nnne0d", "dn"),
        ("ci", "bccl2", "", f"|- ( {AF} -> {C} e. NN )"),
        ("cc", "nncnd", "ci"),
        ("e1", "divcan1d", "fnc dc dne"),
        ("e2", "oveq1d", "v", f"|- ( {AF} -> ( {C} x. {D} ) = "
         f"( ( {FN} / {D} ) x. {D} ) )"),
        ("e3", "eqtrd", "e2 e1"),
        ("e4", "mulassd", "cc fkc fsc"),
        ("e5", "mulcomd", "fkc fsc"),
        ("e6", "oveq2d", "e5", f"|- ( {AF} -> ( {C} x. ( {FK} x. {FS} ) ) "
         f"= ( {C} x. {D} ) )"),
        ("e7", "eqtrd", "e4 e6"),
        ("qed", "eqtrd", "e7 e3"),
    ],
)

AM = "( M e. NN0 /\\ N e. NN0 )"
MN = "( M + N )"
CMN = f"( {MN} _C N )"
FMM = "( ! ` M )"

bcaddfac = thm(
    "bcaddfac", "add__choose__mul__factorial__mul__factorial",
    "The binomial coefficient of a sum times the factorials of the "
    "summands is the factorial of the sum.  Compare ~ bcfacmul .",
    AM, f"( ( {CMN} x. {FMM} ) x. {FN} ) = ( ! ` {MN} )",
    [
        ("m", "simpl", "", f"|- ( {AM} -> M e. NN0 )"),
        ("n", "simpr", "", f"|- ( {AM} -> N e. NN0 )"),
        ("mn", "nn0addcld", "m n"),
        ("nr", "nn0red", "n"),
        ("gi", "nn0addge2", "", f"|- ( ( N e. RR /\\ M e. NN0 ) -> "
         f"N <_ {MN} )"),
        ("g", "syl2anc", "nr m gi"),
        ("j", "3jca", "n mn g"),
        ("ef", "elfz2nn0", "", f"|- ( N e. ( 0 ... {MN} ) <-> ( N e. NN0 /\\ "
         f"{MN} e. NN0 /\\ N <_ {MN} ) )"),
        ("f", "sylibr", "j ef"),
        ("bi", "bcfacmul", "", f"|- ( N e. ( 0 ... {MN} ) -> ( ( {CMN} x. "
         f"{FN} ) x. ( ! ` ( {MN} - N ) ) ) = ( ! ` {MN} ) )"),
        ("b", "syl", "f bi"),
        ("mc", "nn0cnd", "m"),
        ("nc", "nn0cnd", "n"),
        ("e", "pncand", "mc nc"),
        ("e2", "fveq2d", "e", f"|- ( {AM} -> ( ! ` ( {MN} - N ) ) = "
         f"{FMM} )"),
        ("x1", "oveq2d", "e2", f"|- ( {AM} -> ( ( {CMN} x. {FN} ) x. "
         f"( ! ` ( {MN} - N ) ) ) = ( ( {CMN} x. {FN} ) x. {FMM} ) )"),
        ("x2", "eqtr3d", "x1 b"),
        ("nz", "nn0zd", "n"),
        ("ci", "bccl", "", f"|- ( ( {MN} e. NN0 /\\ N e. ZZ ) -> "
         f"{CMN} e. NN0 )"),
        ("c", "syl2anc", "mn nz ci"),
        ("cc", "nn0cnd", "c"),
        ("fn", "faccld", "n"),
        ("fm", "faccld", "m"),
        ("fnc", "nncnd", "fn"),
        ("fmc", "nncnd", "fm"),
        ("x3", "mul32d", "cc fnc fmc"),
        ("qed", "eqtr3d", "x3 x2"),
    ],
)

bccmpladd = thm(
    "bccmpladd", "choose__symm__add",
    "Symmetry of binomial coefficients of a sum.  Compare ~ bccmpl .",
    AM, f"( {MN} _C M ) = {CMN}",
    [
        ("m", "simpl", "", f"|- ( {AM} -> M e. NN0 )"),
        ("n", "simpr", "", f"|- ( {AM} -> N e. NN0 )"),
        ("mn", "nn0addcld", "m n"),
        ("mz", "nn0zd", "m"),
        ("bi", "bccmpl", "", f"|- ( ( {MN} e. NN0 /\\ M e. ZZ ) -> "
         f"( {MN} _C M ) = ( {MN} _C ( {MN} - M ) ) )"),
        ("b", "syl2anc", "mn mz bi"),
        ("mc", "nn0cnd", "m"),
        ("nc", "nn0cnd", "n"),
        ("e", "pncan2d", "mc nc"),
        ("e2", "oveq2d", "e", f"|- ( {AM} -> ( {MN} _C ( {MN} - M ) ) = "
         f"{CMN} )"),
        ("qed", "eqtrd", "b e2"),
    ],
)

P = "( ( 2 x. M ) + 1 )"
Q = "( ( M + 1 ) + M )"

bccmplhalf = thm(
    "bccmplhalf", "choose__symm__half",
    "The two middle binomial coefficients of an odd row are equal.  "
    "Compare ~ bccmpladd .",
    "M e. NN0", f"( {P} _C ( M + 1 ) ) = ( {P} _C M )",
    [
        ("i", "id", "", "|- ( M e. NN0 -> M e. NN0 )"),
        ("m1i", "peano2nn0", "", "|- ( M e. NN0 -> ( M + 1 ) e. NN0 )"),
        ("ai", "bccmpladd", "", "|- ( ( ( M + 1 ) e. NN0 /\\ M e. NN0 ) -> "
         f"( {Q} _C ( M + 1 ) ) = ( {Q} _C M ) )"),
        ("a", "syl2anc", "m1i i ai"),
        ("mc", "nn0cnd", "i"),
        ("oc", "1cnd", "", "|- ( M e. NN0 -> 1 e. CC )"),
        ("s1", "add32d", "mc oc mc"),
        ("s2", "2timesd", "mc"),
        ("s3", "oveq1d", "s2", f"|- ( M e. NN0 -> {P} = "
         "( ( M + M ) + 1 ) )"),
        ("s4", "eqtr4d", "s1 s3"),
        ("t1", "oveq1d", "s4", f"|- ( M e. NN0 -> ( {Q} _C ( M + 1 ) ) = "
         f"( {P} _C ( M + 1 ) ) )"),
        ("t2", "oveq1d", "s4", f"|- ( M e. NN0 -> ( {Q} _C M ) = "
         f"( {P} _C M ) )"),
        ("qed", "3eqtr3d", "a t1 t2"),
    ],
)

K1 = "( K + 1 )"
N1 = "( N + 1 )"
DD = f"( N _C {K1} )"
E = f"( {N1} _C {K1} )"
QQ = f"( {N1} / {K1} )"


def common(ctx):
    """Membership facts in a case context, from the base facts."""
    return [
        ad("xn", "n", ctx, "N e. NN0"),
        ad("xk", "k", ctx, "K e. NN0"),
        ("xnc", "nn0cnd", "xn"),
        ("xkc", "nn0cnd", "xk"),
        ("xoc", "1cnd", "", f"|- ( {ctx} -> 1 e. CC )"),
        ("xk1c", "addcld", "xkc xoc"),
        ("xn1c", "addcld", "xnc xoc"),
        ("xk1i", "nn0p1nn", "", f"|- ( K e. NN0 -> {K1} e. NN )"),
        ("xk1", "syl", "xk xk1i"),
        ("xk1ne", "nnne0d", "xk1"),
        ("xkz", "nn0zd", "xk"),
        ("xci", "bccl", "", f"|- ( ( N e. NN0 /\\ K e. ZZ ) -> {C} e. NN0 )"),
        ("xc", "syl2anc", "xn xkz xci"),
        ("xcc", "nn0cnd", "xc"),
    ]


def ecalc(ctx):
    """Steps proving ` ( E x. ( K + 1 ) ) = ( C x. ( N + 1 ) ) ` ."""
    return [
        ("q", "bcp1nk", "", f"|- ( K e. ( 0 ... N ) -> {E} = "
         f"( {C} x. {QQ} ) )"),
        ("q1", "syl", "kf q"),
        ("qc", "divcld", "xn1c xk1c xk1ne"),
        ("r3", "oveq1d", "q1", f"|- ( {ctx} -> ( {E} x. {K1} ) = "
         f"( ( {C} x. {QQ} ) x. {K1} ) )"),
        ("r4", "mulassd", "xcc qc xk1c"),
        ("r5", "divcan1d", "xn1c xk1c xk1ne"),
        ("r6", "oveq2d", "r5", f"|- ( {ctx} -> ( {C} x. ( {QQ} x. {K1} ) ) "
         f"= ( {C} x. {N1} ) )"),
        ("r7", "eqtrd", "r3 r4"),
        ("r8", "eqtrd", "r7 r6"),
    ]


bcp1kmul = thm(
    "bcp1kmul", "choose__succ__right__eq",
    "Multiplicative recurrence of binomial coefficients in the lower "
    "argument, without division and with no bound on ` K ` .  Compare "
    "~ bcm1k .",
    A, f"( {DD} x. {K1} ) = ( {C} x. ( N - K ) )",
    BASE + LECASE + common(LE) + [
        ("xk1z", "nnzd", "xk1"),
        ("pi", "bcpasc", "", f"|- ( ( N e. NN0 /\\ {K1} e. ZZ ) -> ( {DD} + "
         f"( N _C ( {K1} - 1 ) ) ) = {E} )"),
        ("p", "syl2anc", "xn xk1z pi"),
        ("p1", "pncand", "xkc xoc"),
        ("p2", "oveq2d", "p1", f"|- ( {LE} -> ( N _C ( {K1} - 1 ) ) = "
         f"{C} )"),
        ("p3", "oveq2d", "p2", f"|- ( {LE} -> ( {DD} + ( N _C ( {K1} - 1 ) "
         f") ) = ( {DD} + {C} ) )"),
        ("p4", "eqtr3d", "p3 p"),
        ("di", "bccl", "", f"|- ( ( N e. NN0 /\\ {K1} e. ZZ ) -> "
         f"{DD} e. NN0 )"),
        ("dn", "syl2anc", "xn xk1z di"),
        ("dc", "nn0cnd", "dn"),
    ] + ecalc(LE) + [
        ("r1", "adddird", "dc xcc xk1c"),
        ("r2", "oveq1d", "p4", f"|- ( {LE} -> ( ( {DD} + {C} ) x. {K1} ) = "
         f"( {E} x. {K1} ) )"),
        ("r9", "eqtrd", "r2 r8"),
        ("r10", "eqtr3d", "r1 r9"),
        ("u1", "mulcld", "xcc xn1c"),
        ("u2", "mulcld", "xcc xk1c"),
        ("u3", "mulcld", "dc xk1c"),
        ("r11", "subadd2d", "u1 u2 u3"),
        ("r12", "mpbird", "r10 r11"),
        ("r13", "subdid", "xcc xn1c xk1c"),
        ("r14", "pnpcan2d", "xnc xkc xoc"),
        ("r15", "oveq2d", "r14", f"|- ( {LE} -> ( {C} x. ( {N1} - {K1} ) ) "
         f"= ( {C} x. ( N - K ) ) )"),
        ("r16", "eqtr3d", "r13 r15"),
        ("r17", "eqtr3d", "r12 r16"),
        ("cle", "ex", "r17"),
    ] + GTCASE + [
        ad("bkr", "kr", GT, "K e. RR"),
        ad("bnr", "nr", GT, "N e. RR"),
        ("bk1r", "readdcld", "bkr bor"),
        ("bk1", "ltp1d", "bkr"),
        ("blt2", "lttrd", "bnr bkr bk1r blt bk1"),
        ("bk1z", "peano2zd", "bkz"),
        ("bo2", "olcd", "blt2", f"|- ( {GT} -> ( {K1} < 0 \\/ N < {K1} ) )"),
        ("b5", "bcval4", "", "|- ( ( N e. NN0 /\\ ( K + 1 ) e. ZZ /\\ "
         f"( {K1} < 0 \\/ N < {K1} ) ) -> {DD} = 0 )"),
        ("bd0", "syl3anc", "bnn bk1z bo2 b5"),
        ("g1", "oveq1d", "bd0", f"|- ( {GT} -> ( {DD} x. {K1} ) = "
         f"( 0 x. {K1} ) )"),
        ad("bkc", "k", GT, "K e. NN0"),
        ("bkcc", "nn0cnd", "bkc"),
        ("bnc", "nn0cnd", "bnn"),
        ("bk1c", "addcld", "bkcc boc"),
        ("g2", "mul02d", "bk1c"),
        ("g3", "eqtrd", "g1 g2"),
        ("g4", "oveq1d", "bc0", f"|- ( {GT} -> ( {C} x. ( N - K ) ) = "
         "( 0 x. ( N - K ) ) )"),
        ("bsc", "subcld", "bnc bkcc"),
        ("g5", "mul02d", "bsc"),
        ("g6", "eqtrd", "g4 g5"),
        ("g7", "eqtr4d", "g3 g6"),
        ("cgt", "ex", "g7"),
        ("qed", "pm2.61d", "cle cgt"),
    ],
)

bcp1nkmul = thm(
    "bcp1nkmul", "add__one__mul__choose__eq",
    "Multiplicative recurrence of binomial coefficients in both arguments, "
    "without division and with no bound on ` K ` .  Compare ~ bcp1nk .",
    A, f"( {N1} x. {C} ) = ( {E} x. {K1} )",
    BASE + LECASE + common(LE) + ecalc(LE) + [
        ("r9", "mulcomd", "xcc xn1c"),
        ("r10", "eqtrd", "r8 r9"),
        ("cle0", "eqcomd", "r10"),
        ("cle", "ex", "cle0"),
    ] + GTCASE + [
        ad("bkr", "kr", GT, "K e. RR"),
        ad("bnr", "nr", GT, "N e. RR"),
        ("bl4", "ltadd1d", "bnr bkr bor"),
        ("blt2", "mpbid", "blt bl4"),
        ("bn1i", "peano2nn0", "", "|- ( N e. NN0 -> ( N + 1 ) e. NN0 )"),
        ("bn1", "syl", "bnn bn1i"),
        ("bk1z", "peano2zd", "bkz"),
        ("bo2", "olcd", "blt2", f"|- ( {GT} -> ( {K1} < 0 \\/ {N1} < {K1} ) )"),
        ("b5", "bcval4", "", f"|- ( ( {N1} e. NN0 /\\ {K1} e. ZZ /\\ "
         f"( {K1} < 0 \\/ {N1} < {K1} ) ) -> {E} = 0 )"),
        ("be0", "syl3anc", "bn1 bk1z bo2 b5"),
        ("g1", "oveq1d", "be0", f"|- ( {GT} -> ( {E} x. {K1} ) = "
         f"( 0 x. {K1} ) )"),
        ad("bkc", "k", GT, "K e. NN0"),
        ("bkcc", "nn0cnd", "bkc"),
        ("bnc", "nn0cnd", "bnn"),
        ("bk1c", "addcld", "bkcc boc"),
        ("g2", "mul02d", "bk1c"),
        ("g3", "eqtrd", "g1 g2"),
        ("g4", "oveq2d", "bc0", f"|- ( {GT} -> ( {N1} x. {C} ) = "
         f"( {N1} x. 0 ) )"),
        ("bn1c", "addcld", "bnc boc"),
        ("g5", "mul01d", "bn1c"),
        ("g6", "eqtrd", "g4 g5"),
        ("g7", "eqtr4d", "g6 g3"),
        ("cgt", "ex", "g7"),
        ("qed", "pm2.61d", "cle cgt"),
    ],
)

ALL = [bceq0, bcfacmul, bcaddfac, bccmpladd, bccmplhalf, bcp1kmul, bcp1nkmul]
