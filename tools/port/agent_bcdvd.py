"""Divisibility of factorials and falling factorials by factorials, and a
falling factorial as a factorial times a binomial coefficient, in closed
form."""
AUTHOR = "opus"
CB = "Mathlib.Data.Nat.Choose.Basic"


def thm(label, lean, text, ante, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=CB, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def ad(name, src, ctx, body):
    """Weakens ` ( A -> body ) ` to ` ( ctx -> body ) ` with ` adantr ` ."""
    return (name, "adantr", src, f"|- ( {ctx} -> {body} )")


C = "( N _C K )"
FK = "( ! ` K )"
FS = "( ! ` ( N - K ) )"
FN = "( ! ` N )"
AF = "K e. ( 0 ... N )"
D = f"( {FS} x. {FK} )"
P = f"( {FK} x. {FS} )"

facmuldvds = thm(
    "facmuldvds", "factorial__mul__factorial__dvd__factorial",
    "The product of the factorials of ` K ` and of ` N - K ` divides the "
    "factorial of ` N ` .  Compare ~ bcval2 and ~ bccl2 .",
    AF, f"{P} || {FN}",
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
        ("e1", "divcan1d", "fnc dc dne"),
        ("e2", "oveq1d", "v", f"|- ( {AF} -> ( {C} x. {D} ) = "
         f"( ( {FN} / {D} ) x. {D} ) )"),
        ("e3", "eqtrd", "e2 e1"),
        ("e4", "mulcomd", "fsc fkc"),
        ("e5", "oveq2d", "e4", f"|- ( {AF} -> ( {C} x. {D} ) = "
         f"( {C} x. {P} ) )"),
        ("e6", "eqtr3d", "e5 e3"),
        ("cz", "nnzd", "ci"),
        ("pn", "nnmulcld", "fk fs"),
        ("pz", "nnzd", "pn"),
        ("fnz", "nnzd", "fn"),
        ("z", "3jca", "cz pz fnz"),
        ("w", "jca", "z e6"),
        ("dl", "dvds0lem", "", f"|- ( ( ( {C} e. ZZ /\\ {P} e. ZZ /\\ {FN} "
         f"e. ZZ ) /\\ ( {C} x. {P} ) = {FN} ) -> {P} || {FN} )"),
        ("qed", "syl", "w dl"),
    ],
)

AM = "( M e. NN0 /\\ N e. NN0 )"
MN = "( M + N )"
FMM = "( ! ` M )"

facmuldvdsadd = thm(
    "facmuldvdsadd", "factorial__mul__factorial__dvd__factorial__add",
    "The product of the factorials of two nonnegative integers divides the "
    "factorial of their sum.  Compare ~ facmuldvds .",
    AM, f"( {FMM} x. {FN} ) || ( ! ` {MN} )",
    [
        ("m", "simpl", "", f"|- ( {AM} -> M e. NN0 )"),
        ("n", "simpr", "", f"|- ( {AM} -> N e. NN0 )"),
        ("mn", "nn0addcld", "m n"),
        ("mr", "nn0red", "m"),
        ("gi", "nn0addge1", "", f"|- ( ( M e. RR /\\ N e. NN0 ) -> "
         f"M <_ {MN} )"),
        ("g", "syl2anc", "mr n gi"),
        ("j", "3jca", "m mn g"),
        ("ef", "elfz2nn0", "", f"|- ( M e. ( 0 ... {MN} ) <-> ( M e. NN0 /\\ "
         f"{MN} e. NN0 /\\ M <_ {MN} ) )"),
        ("f", "sylibr", "j ef"),
        ("bi", "facmuldvds", "", f"|- ( M e. ( 0 ... {MN} ) -> ( {FMM} x. "
         f"( ! ` ( {MN} - M ) ) ) || ( ! ` {MN} ) )"),
        ("b", "syl", "f bi"),
        ("mc", "nn0cnd", "m"),
        ("nc", "nn0cnd", "n"),
        ("e", "pncan2d", "mc nc"),
        ("e2", "fveq2d", "e", f"|- ( {AM} -> ( ! ` ( {MN} - M ) ) = {FN} )"),
        ("e3", "oveq2d", "e2", f"|- ( {AM} -> ( {FMM} x. "
         f"( ! ` ( {MN} - M ) ) ) = ( {FMM} x. {FN} ) )"),
        ("e4", "breq1d", "e3", f"|- ( {AM} -> ( ( {FMM} x. "
         f"( ! ` ( {MN} - M ) ) ) || ( ! ` {MN} ) <-> ( {FMM} x. {FN} ) || "
         f"( ! ` {MN} ) ) )"),
        ("qed", "mpbid", "b e4"),
    ],
)

A = "( N e. NN0 /\\ K e. NN0 )"
LE = f"( {A} /\\ K <_ N )"
GT = f"( {A} /\\ -. K <_ N )"
FF = "( N FallFac K )"
R = f"( {FK} x. {C} )"
IV = "( 0 ... ( K - 1 ) )"
KIN = f"( {GT} /\\ k e. {IV} )"

fallfacbc = thm(
    "fallfacbc", "descFactorial__eq__factorial__mul__choose",
    "A falling factorial of a nonnegative integer is a factorial times a "
    "binomial coefficient, also when the length exceeds the base.  Compare "
    "~ bcfallfac .",
    A, f"{FF} = {R}",
    [
        ("n", "simpl", "", f"|- ( {A} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {A} -> K e. NN0 )"),
        ("kz", "nn0zd", "k"),
        ("nr", "nn0red", "n"),
        ("kr", "nn0red", "k"),
        ("nc", "nn0cnd", "n"),
        ("fk", "faccld", "k"),
        ("fkc", "nncnd", "fk"),
        ("fkn", "nnne0d", "fk"),
        ("ffi", "fallfaccl", "", f"|- ( ( N e. CC /\\ K e. NN0 ) -> {FF} "
         "e. CC )"),
        ("ffc", "syl2anc", "nc k ffi"),
        ad("an", "n", LE, "N e. NN0"),
        ad("ak", "k", LE, "K e. NN0"),
        ("al", "simpr", "", f"|- ( {LE} -> K <_ N )"),
        ("aj", "3jca", "ak an al"),
        ("ef", "elfz2nn0", "", "|- ( K e. ( 0 ... N ) <-> ( K e. NN0 /\\ "
         "N e. NN0 /\\ K <_ N ) )"),
        ("kf", "sylibr", "aj ef"),
        ("vi", "bcfallfac", "", f"|- ( K e. ( 0 ... N ) -> {C} = "
         f"( {FF} / {FK} ) )"),
        ("v", "syl", "kf vi"),
        ("v2", "oveq2d", "v", f"|- ( {LE} -> {R} = ( {FK} x. ( {FF} / {FK} "
         ") ) )"),
        ad("affc", "ffc", LE, f"{FF} e. CC"),
        ad("afkc", "fkc", LE, f"{FK} e. CC"),
        ad("afkn", "fkn", LE, f"{FK} =/= 0"),
        ("v3", "divcan2d", "affc afkc afkn"),
        ("v4", "eqtrd", "v2 v3"),
        ("v5", "eqcomd", "v4"),
        ("cle", "ex", "v5"),
        ("bl2", "ltnled", "nr kr"),
        ("bn", "simpr", "", f"|- ( {GT} -> -. K <_ N )"),
        ad("bl3", "bl2", GT, "( N < K <-> -. K <_ N )"),
        ("blt", "mpbird", "bn bl3"),
        ad("bnn", "n", GT, "N e. NN0"),
        ad("bk", "k", GT, "K e. NN0"),
        ad("bkz", "kz", GT, "K e. ZZ"),
        ("bo", "olcd", "blt", f"|- ( {GT} -> ( K < 0 \\/ N < K ) )"),
        ("b4", "bcval4", "", "|- ( ( N e. NN0 /\\ K e. ZZ /\\ ( K < 0 \\/ "
         f"N < K ) ) -> {C} = 0 )"),
        ("bc0", "syl3anc", "bnn bkz bo b4"),
        ad("bnc", "nc", GT, "N e. CC"),
        ("fvi", "fallfacval", "", f"|- ( ( N e. CC /\\ K e. NN0 ) -> {FF} = "
         f"prod_ k e. {IV} ( N - k ) )"),
        ("fv", "syl2anc", "bnc bk fvi"),
        ("nf", "nfv", "", f"|- F/ k {GT}"),
        ("fz", "fzfid", "", f"|- ( {GT} -> {IV} e. Fin )"),
        ad("pb1", "bnc", KIN, "N e. CC"),
        ("pb2", "elfzelz", "", f"|- ( k e. {IV} -> k e. ZZ )"),
        ("pb3", "adantl", "pb2", f"|- ( {KIN} -> k e. ZZ )"),
        ("pb4", "zcnd", "pb3"),
        ("pb", "subcld", "pb1 pb4"),
        ("bnz", "nn0zd", "bnn"),
        ("z0", "0zd", "", f"|- ( {GT} -> 0 e. ZZ )"),
        ("km", "peano2zm", "", "|- ( K e. ZZ -> ( K - 1 ) e. ZZ )"),
        ("km1", "syl", "bkz km"),
        ("c1i", "elfz", "", f"|- ( ( N e. ZZ /\\ 0 e. ZZ /\\ ( K - 1 ) e. ZZ "
         f") -> ( N e. {IV} <-> ( 0 <_ N /\\ N <_ ( K - 1 ) ) ) )"),
        ("c1", "syl3anc", "bnz z0 km1 c1i"),
        ("c2", "nn0ge0d", "bnn"),
        ("c3i", "zltlem1", "", "|- ( ( N e. ZZ /\\ K e. ZZ ) -> ( N < K <-> "
         "N <_ ( K - 1 ) ) )"),
        ("c3", "syl2anc", "bnz bkz c3i"),
        ("c4", "mpbid", "blt c3"),
        ("c5", "jca", "c2 c4"),
        ("c", "mpbird", "c5 c1"),
        ("q1", "simpr", "", f"|- ( ( {GT} /\\ k = N ) -> k = N )"),
        ("q2", "oveq2d", "q1", f"|- ( ( {GT} /\\ k = N ) -> ( N - k ) = "
         "( N - N ) )"),
        ("q3", "subidd", "bnc"),
        ad("q4", "q3", f"( {GT} /\\ k = N )", "( N - N ) = 0"),
        ("q5", "eqtrd", "q2 q4"),
        ("pz", "fprodeq0g", "nf fz pb c q5"),
        ("ff0", "eqtrd", "fv pz"),
        ("g1", "oveq2d", "bc0", f"|- ( {GT} -> {R} = ( {FK} x. 0 ) )"),
        ad("bfkc", "fkc", GT, f"{FK} e. CC"),
        ("g2", "mul01d", "bfkc"),
        ("g3", "eqtrd", "g1 g2"),
        ("g4", "eqtr4d", "ff0 g3"),
        ("cgt", "ex", "g4"),
        ("qed", "pm2.61d", "cle cgt"),
    ],
    ["$d k K $.", "$d k N $."],
)

facdvdsfallfac = thm(
    "facdvdsfallfac", "factorial__dvd__descFactorial",
    "The factorial of ` K ` divides every falling factorial of length ` K ` "
    "of a nonnegative integer.  Compare ~ fallfacbc .",
    A, f"{FK} || {FF}",
    [
        ("n", "simpl", "", f"|- ( {A} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {A} -> K e. NN0 )"),
        ("kz", "nn0zd", "k"),
        ("fk", "faccld", "k"),
        ("fkz", "nnzd", "fk"),
        ("ci", "bccl", "", f"|- ( ( N e. NN0 /\\ K e. ZZ ) -> {C} e. NN0 )"),
        ("c", "syl2anc", "n kz ci"),
        ("cz", "nn0zd", "c"),
        ("di", "dvdsmul1", "", f"|- ( ( {FK} e. ZZ /\\ {C} e. ZZ ) -> "
         f"{FK} || {R} )"),
        ("d", "syl2anc", "fkz cz di"),
        ("e", "fallfacbc", "", f"|- ( {A} -> {FF} = {R} )"),
        ("qed", "breqtrrd", "d e"),
    ],
)

ALL = [facmuldvds, facmuldvdsadd, fallfacbc, facdvdsfallfac]
