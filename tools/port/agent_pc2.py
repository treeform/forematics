"""The p-adic valuation ` pCnt `, second pass: the prime power part
` ( P ^ ( P pCnt N ) ) ` and the part ` ( N / ( P ^ ( P pCnt N ) ) ) `
prime to ` P ` (Mathlib ordProj and ordCompl), and a few more valuation
facts (Mathlib Nat.factorization, padicValRat, padicValInt)."""
AUTHOR = "opus"
MFB = "Mathlib.Data.Nat.Factorization.Basic"
MPV = "Mathlib.NumberTheory.Padics.PadicVal.Basic"


def thm(label, lean, module, text, concl, steps, hyps=()):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=steps,
    )


T2 = "( P e. Prime /\\ N e. NN )"
VN = "( P pCnt N )"
Q = f"( P ^ {VN} )"
M = f"( N / {Q} )"


def base2(t):
    """Prime, number, valuation and prime power part from antecedent t."""
    return [
        ("p", "simpl", "", f"|- ( {t} -> P e. Prime )"),
        ("n", "simpr", "", f"|- ( {t} -> N e. NN )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("v", "pccld", "p n"),
        ("q", "nnexpcld", "pn v"),
    ]


pcge1b = thm(
    "pcge1b", "Nat.Prime.dvd__iff__one__le__factorization", MFB,
    "A prime divides an integer iff its valuation there is at least ` 1 ` .  "
    "Unlike in Mathlib, ` N = 0 ` is allowed.  Compare ~ pcelnn .",
    "|- ( ( P e. Prime /\\ N e. ZZ ) -> ( P || N <-> 1 <_ ( P pCnt N ) ) )",
    [
        ("o", "1nn0", ""),
        ("a", "pcdvdsb", "", "|- ( ( P e. Prime /\\ N e. ZZ /\\ 1 e. NN0 ) "
         "-> ( 1 <_ ( P pCnt N ) <-> ( P ^ 1 ) || N ) )"),
        ("b", "mp3an3", "o a"),
        ("p", "simpl", "", "|- ( ( P e. Prime /\\ N e. ZZ ) -> P e. Prime )"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p pz0"),
        ("pc", "zcnd", "pz"),
        ("e", "exp1d", "pc"),
        ("f", "breq1d", "e", "|- ( ( P e. Prime /\\ N e. ZZ ) -> "
         "( ( P ^ 1 ) || N <-> P || N ) )"),
        ("qed", "bitr2d", "b f"),
    ],
)

T3 = "( P e. Prime /\\ N e. ZZ /\\ -. P || N )"
pczeq0 = thm(
    "pczeq0", "padicValInt.eq__zero__of__not__dvd", MPV,
    "The valuation at a prime not dividing an integer is ` 0 ` .  This "
    "extends ~ pceq0 to integers.",
    f"|- ( {T3} -> {VN} = 0 )",
    [
        ("p", "simp1", "", f"|- ( {T3} -> P e. Prime )"),
        ("n", "simp2", "", f"|- ( {T3} -> N e. ZZ )"),
        ("d", "simp3", "", f"|- ( {T3} -> -. P || N )"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p pz0"),
        ("z0", "dvds0", "", "|- ( P e. ZZ -> P || 0 )"),
        ("z1", "syl", "pz z0"),
        ("z2", "breq2", "", "|- ( N = 0 -> ( P || N <-> P || 0 ) )"),
        ("z3", "biimprcd", "z2"),
        ("z4", "syl", "z1 z3"),
        ("z5", "necon3bd", "z4"),
        ("n0", "mpd", "d z5"),
        ("nn", "jca", "n n0"),
        ("v0", "pczcl", "", f"|- ( ( P e. Prime /\\ ( N e. ZZ /\\ N =/= 0 ) ) "
         f"-> {VN} e. NN0 )"),
        ("v", "syl2anc", "p nn v0"),
        ("g0", "pcge1b", "", f"|- ( ( P e. Prime /\\ N e. ZZ ) -> "
         f"( P || N <-> 1 <_ {VN} ) )"),
        ("g1", "syl2anc", "p n g0"),
        ("g2", "mtbid", "d g1"),
        ("vr", "nn0red", "v"),
        ("one", "1red", "", f"|- ( {T3} -> 1 e. RR )"),
        ("l0", "ltnled", "vr one"),
        ("l1", "mpbird", "g2 l0"),
        ("e0", "nn0lt10b", "", f"|- ( {VN} e. NN0 -> ( {VN} < 1 <-> "
         f"{VN} = 0 ) )"),
        ("e1", "syl", "v e0"),
        ("qed", "mpbid", "l1 e1"),
    ],
)

pcexple = thm(
    "pcexple", "Nat.ordProj__le", MFB,
    "The largest power of ` P ` dividing a positive integer is at most the "
    "integer.",
    f"|- ( {T2} -> {Q} <_ N )",
    base2(T2) + [
        ("qd", "pcdvds", "", f"|- ( {T2} -> {Q} || N )"),
        ("qz", "nnzd", "q"),
        ("l0", "dvdsle", "", f"|- ( ( {Q} e. ZZ /\\ N e. NN ) -> "
         f"( {Q} || N -> {Q} <_ N ) )"),
        ("l1", "syl2anc", "qz n l0"),
        ("qed", "mpd", "qd l1"),
    ],
)

T4 = "( ( P e. Prime /\\ N e. NN /\\ B e. NN0 ) /\\ N <_ ( P ^ B ) )"
pcleexp = thm(
    "pcleexp", "Nat.factorization__le__of__le__pow", MFB,
    "If a positive integer is at most ` ( P ^ B ) ` , its valuation at "
    "` P ` is at most ` B ` .",
    f"|- ( {T4} -> {VN} <_ B )",
    [
        ("p", "simpl1", "", f"|- ( {T4} -> P e. Prime )"),
        ("n", "simpl2", "", f"|- ( {T4} -> N e. NN )"),
        ("b", "simpl3", "", f"|- ( {T4} -> B e. NN0 )"),
        ("h", "simpr", "", f"|- ( {T4} -> N <_ ( P ^ B ) )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("v", "pccld", "p n"),
        ("q", "nnexpcld", "pn v"),
        ("pb", "nnexpcld", "pn b"),
        ("l0", "pcexple", "", f"|- ( {T2} -> {Q} <_ N )"),
        ("l1", "syl2anc", "p n l0"),
        ("qr", "nnred", "q"),
        ("nr", "nnred", "n"),
        ("pbr", "nnred", "pb"),
        ("l2", "letrd", "qr nr pbr l1 h"),
        ("pr", "nnred", "pn"),
        ("vz", "nn0zd", "v"),
        ("bz", "nn0zd", "b"),
        ("g0", "prmgt1", "", "|- ( P e. Prime -> 1 < P )"),
        ("g", "syl", "p g0"),
        ("e0", "leexp2", "", f"|- ( ( ( P e. RR /\\ {VN} e. ZZ /\\ B e. ZZ ) "
         f"/\\ 1 < P ) -> ( {VN} <_ B <-> {Q} <_ ( P ^ B ) ) )"),
        ("e1", "syl31anc", "pr vz bz g e0"),
        ("qed", "mpbird", "l2 e1"),
    ],
)

pcdivnn = thm(
    "pcdivnn", "Nat.ordCompl__pos", MFB,
    "The part of a positive integer prime to ` P ` is a positive integer.",
    f"|- ( {T2} -> {M} e. NN )",
    base2(T2) + [
        ("qd", "pcdvds", "", f"|- ( {T2} -> {Q} || N )"),
        ("m0", "nndivdvds", "", f"|- ( ( N e. NN /\\ {Q} e. NN ) -> "
         f"( {Q} || N <-> {M} e. NN ) )"),
        ("m1", "syl2anc", "n q m0"),
        ("qed", "mpbid", "qd m1"),
    ],
)

pcmuldiv = thm(
    "pcmuldiv", "Nat.ordProj__mul__ordCompl__eq__self", MFB,
    "A positive integer is the product of its largest power of ` P ` and "
    "the remaining part.",
    f"|- ( {T2} -> ( {Q} x. {M} ) = N )",
    base2(T2) + [
        ("nc", "nncnd", "n"),
        ("qc", "nncnd", "q"),
        ("q0", "nnne0d", "q"),
        ("qed", "divcan2d", "nc qc q0"),
    ],
)

pcdivdvds = thm(
    "pcdivdvds", "Nat.ordCompl__dvd", MFB,
    "The part of a positive integer prime to ` P ` divides the integer.",
    f"|- ( {T2} -> {M} || N )",
    base2(T2) + [
        ("m", "pcdivnn", "", f"|- ( {T2} -> {M} e. NN )"),
        ("mz", "nnzd", "m"),
        ("qz", "nnzd", "q"),
        ("e0", "dvdsmul2", "", f"|- ( ( {Q} e. ZZ /\\ {M} e. ZZ ) -> "
         f"{M} || ( {Q} x. {M} ) )"),
        ("e1", "syl2anc", "qz mz e0"),
        ("e2", "pcmuldiv", "", f"|- ( {T2} -> ( {Q} x. {M} ) = N )"),
        ("e3", "breq2d", "e2", f"|- ( {T2} -> ( {M} || ( {Q} x. {M} ) "
         f"<-> {M} || N ) )"),
        ("qed", "mpbid", "e1 e3"),
    ],
)

pcdivrp = thm(
    "pcdivrp", "Nat.coprime__ordCompl", MFB,
    "A prime is coprime to the part of a positive integer prime to it.  "
    "Compare ~ pcndvds2 .",
    f"|- ( {T2} -> ( P gcd {M} ) = 1 )",
    base2(T2) + [
        ("m", "pcdivnn", "", f"|- ( {T2} -> {M} e. NN )"),
        ("mz", "nnzd", "m"),
        ("nd", "pcndvds2", "", f"|- ( {T2} -> -. P || {M} )"),
        ("c0", "coprm", "", f"|- ( ( P e. Prime /\\ {M} e. ZZ ) -> "
         f"( -. P || {M} <-> ( P gcd {M} ) = 1 ) )"),
        ("c1", "syl2anc", "p mz c0"),
        ("qed", "mpbid", "nd c1"),
    ],
)

pcdiveq = thm(
    "pcdiveq", "Nat.ordCompl__eq__self__iff__zero__or__not__dvd", MFB,
    "A positive integer equals its part prime to ` P ` iff ` P ` does not "
    "divide it.",
    f"|- ( {T2} -> ( {M} = N <-> -. P || N ) )",
    base2(T2) + [
        ("nd", "pcndvds2", "", f"|- ( {T2} -> -. P || {M} )"),
        ("f0", "breq2", "", f"|- ( {M} = N -> ( P || {M} <-> P || N ) )"),
        ("f1", "notbid", "f0"),
        ("f2", "biimpcd", "f1"),
        ("f3", "syl", "nd f2"),
        ("z0", "pceq0", "", f"|- ( {T2} -> ( {VN} = 0 <-> -. P || N ) )"),
        ("b0", "oveq2", "", f"|- ( {VN} = 0 -> {Q} = ( P ^ 0 ) )"),
        ("b1", "oveq2d", "b0", f"|- ( {VN} = 0 -> {M} = "
         "( N / ( P ^ 0 ) ) )"),
        ("b2", "adantl", "b1", f"|- ( ( {T2} /\\ {VN} = 0 ) -> {M} = "
         "( N / ( P ^ 0 ) ) )"),
        ("pc", "nncnd", "pn"),
        ("nc", "nncnd", "n"),
        ("c0", "exp0d", "pc"),
        ("c1", "oveq2d", "c0", f"|- ( {T2} -> ( N / ( P ^ 0 ) ) = "
         "( N / 1 ) )"),
        ("c2", "div1d", "nc"),
        ("c3", "eqtrd", "c1 c2"),
        ("c4", "adantr", "c3", f"|- ( ( {T2} /\\ {VN} = 0 ) -> "
         "( N / ( P ^ 0 ) ) = N )"),
        ("b3", "eqtrd", "b2 c4"),
        ("b4", "ex", "b3"),
        ("b5", "sylbird", "z0 b4"),
        ("qed", "impbid", "f3 b5"),
    ],
)

T5 = "( P e. Prime /\\ A e. NN /\\ B e. NN )"
VA = "( P pCnt A )"
VB = "( P pCnt B )"
VAB = "( P pCnt ( A x. B ) )"
QA = f"( P ^ {VA} )"
QB = f"( P ^ {VB} )"
QAB = f"( P ^ {VAB} )"


def base5(t):
    """Prime and the two positive integers from antecedent t."""
    return [
        ("p", "simp1", "", f"|- ( {t} -> P e. Prime )"),
        ("a", "simp2", "", f"|- ( {t} -> A e. NN )"),
        ("b", "simp3", "", f"|- ( {t} -> B e. NN )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("pc", "nncnd", "pn"),
        ("va", "pccld", "p a"),
        ("vb", "pccld", "p b"),
    ]


pcexpmul = thm(
    "pcexpmul", "Nat.ordProj__mul", MFB,
    "The largest power of ` P ` dividing a product is the product of the "
    "largest powers dividing the factors.",
    f"|- ( {T5} -> {QAB} = ( {QA} x. {QB} ) )",
    base5(T5) + [
        ("az", "nnzd", "a"),
        ("a0", "nnne0d", "a"),
        ("bz", "nnzd", "b"),
        ("b0", "nnne0d", "b"),
        ("aa", "jca", "az a0"),
        ("bb", "jca", "bz b0"),
        ("m0", "pcmul", "", "|- ( ( P e. Prime /\\ ( A e. ZZ /\\ A =/= 0 ) "
         "/\\ ( B e. ZZ /\\ B =/= 0 ) ) -> "
         f"{VAB} = ( {VA} + {VB} ) )"),
        ("m1", "syl3anc", "p aa bb m0"),
        ("e1", "oveq2d", "m1",
         f"|- ( {T5} -> {QAB} = ( P ^ ( {VA} + {VB} ) ) )"),
        ("e2", "expaddd", "pc vb va"),
        ("qed", "eqtrd", "e1 e2"),
    ],
)

pcdivmul = thm(
    "pcdivmul", "Nat.ordCompl__mul", MFB,
    "The part of a product prime to ` P ` is the product of the parts of "
    "the factors prime to ` P ` .",
    f"|- ( {T5} -> ( ( A x. B ) / {QAB} ) = "
    f"( ( A / {QA} ) x. ( B / {QB} ) ) )",
    base5(T5) + [
        ("e0", "pcexpmul", "", f"|- ( {T5} -> {QAB} = ( {QA} x. {QB} ) )"),
        ("ac", "nncnd", "a"),
        ("bc", "nncnd", "b"),
        ("qa", "nnexpcld", "pn va"),
        ("qb", "nnexpcld", "pn vb"),
        ("qac", "nncnd", "qa"),
        ("qbc", "nncnd", "qb"),
        ("qa0", "nnne0d", "qa"),
        ("qb0", "nnne0d", "qb"),
        ("e1", "divmuldivd", "ac qac bc qbc qa0 qb0"),
        ("e2", "oveq2d", "e0", f"|- ( {T5} -> ( ( A x. B ) / {QAB} ) = "
         f"( ( A x. B ) / ( {QA} x. {QB} ) ) )"),
        ("qed", "eqtr4d", "e2 e1"),
    ],
)

T6 = "( P e. Prime /\\ N e. NN /\\ P || N )"
pcexpdvds = thm(
    "pcexpdvds", "Nat.dvd__ordProj__of__dvd", MFB,
    "A prime dividing a positive integer divides the largest power of "
    "itself dividing the integer.",
    f"|- ( {T6} -> P || {Q} )",
    [
        ("p", "simp1", "", f"|- ( {T6} -> P e. Prime )"),
        ("n", "simp2", "", f"|- ( {T6} -> N e. NN )"),
        ("d", "simp3", "", f"|- ( {T6} -> P || N )"),
        ("e0", "pcelnn", "", f"|- ( {T2} -> ( {VN} e. NN <-> P || N ) )"),
        ("e1", "syl2anc", "p n e0"),
        ("vn", "mpbird", "d e1"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p pz0"),
        ("e2", "iddvdsexp", "", f"|- ( ( P e. ZZ /\\ {VN} e. NN ) -> "
         f"P || {Q} )"),
        ("qed", "syl2anc", "pz vn e2"),
    ],
)

T7 = "( P e. Prime /\\ ( A e. NN /\\ B e. NN /\\ A || B ) )"
pcexpdvdsexp = thm(
    "pcexpdvdsexp", "Nat.ordProj__dvd__ordProj__of__dvd", MFB,
    "If ` A ` divides ` B ` , the largest power of ` P ` dividing ` A ` "
    "divides the one dividing ` B ` .",
    f"|- ( {T7} -> {QA} || {QB} )",
    [
        ("p", "simpl", "", f"|- ( {T7} -> P e. Prime )"),
        ("a", "simpr1", "", f"|- ( {T7} -> A e. NN )"),
        ("b", "simpr2", "", f"|- ( {T7} -> B e. NN )"),
        ("d", "simpr3", "", f"|- ( {T7} -> A || B )"),
        ("az", "nnzd", "a"),
        ("bz", "nnzd", "b"),
        ("c", "3jca", "az bz d"),
        ("l0", "pcdvdstr", "", "|- ( ( P e. Prime /\\ ( A e. ZZ /\\ "
         f"B e. ZZ /\\ A || B ) ) -> {VA} <_ {VB} )"),
        ("l1", "syl2anc", "p c l0"),
        ("va", "pccld", "p a"),
        ("vb", "pccld", "p b"),
        ("vaz", "nn0zd", "va"),
        ("vbz", "nn0zd", "vb"),
        ("u0", "eluz", "", f"|- ( ( {VA} e. ZZ /\\ {VB} e. ZZ ) -> "
         f"( {VB} e. ( ZZ>= ` {VA} ) <-> {VA} <_ {VB} ) )"),
        ("u1", "syl2anc", "vaz vbz u0"),
        ("u", "mpbird", "l1 u1"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p pz0"),
        ("e0", "dvdsexp", "", f"|- ( ( P e. ZZ /\\ {VA} e. NN0 /\\ "
         f"{VB} e. ( ZZ>= ` {VA} ) ) -> {QA} || {QB} )"),
        ("qed", "syl3anc", "pz va u e0"),
    ],
)

T8 = "( P e. Prime /\\ N e. NN /\\ K e. NN0 )"
PK = "( P ^ K )"
pcdvdsexpb = thm(
    "pcdvdsexpb", "Nat.Prime.pow__dvd__iff__dvd__ordProj", MFB,
    "A power of ` P ` divides a positive integer iff it divides the largest "
    "power of ` P ` dividing the integer.",
    f"|- ( {T8} -> ( {PK} || N <-> {PK} || {Q} ) )",
    [
        ("p", "simp1", "", f"|- ( {T8} -> P e. Prime )"),
        ("n", "simp2", "", f"|- ( {T8} -> N e. NN )"),
        ("k", "simp3", "", f"|- ( {T8} -> K e. NN0 )"),
        ("nz", "nnzd", "n"),
        ("e0", "pcdvdsb", "", f"|- ( ( P e. Prime /\\ N e. ZZ /\\ K e. NN0 ) "
         f"-> ( K <_ {VN} <-> {PK} || N ) )"),
        ("e1", "syl3anc", "p nz k e0"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("pz", "nnzd", "pn"),
        ("pr", "nnred", "pn"),
        ("pn0", "nnnn0d", "pn"),
        ("pge", "nn0ge0d", "pn0"),
        ("ab", "absidd", "pr pge"),
        ("g0", "prmgt1", "", "|- ( P e. Prime -> 1 < P )"),
        ("g", "syl", "p g0"),
        ("g1", "breq2d", "ab", f"|- ( {T8} -> ( 1 < ( abs ` P ) <-> "
         "1 < P ) )"),
        ("g2", "mpbird", "g g1"),
        ("v", "pccld", "p n"),
        ("kv", "jca", "k v"),
        ("e2", "expdvdsb", "", f"|- ( ( P e. ZZ /\\ 1 < ( abs ` P ) /\\ "
         f"( K e. NN0 /\\ {VN} e. NN0 ) ) -> ( {PK} || {Q} <-> "
         f"K <_ {VN} ) )"),
        ("e3", "syl3anc", "pz g2 kv e2"),
        ("qed", "bitr2d", "e3 e1"),
    ],
)

T9 = "( P e. Prime /\\ A e. ZZ /\\ B e. ZZ )"


def mulle(label, lean, which, text):
    """The valuation of a factor is at most that of the product."""
    vx = VA if which == "A" else VB
    ref = "dvdsmul1" if which == "A" else "dvdsmul2"
    return thm(
        label, lean, MFB, text,
        f"|- ( {T9} -> {vx} <_ {VAB} )",
        [
            ("p", "simp1", "", f"|- ( {T9} -> P e. Prime )"),
            ("a", "simp2", "", f"|- ( {T9} -> A e. ZZ )"),
            ("b", "simp3", "", f"|- ( {T9} -> B e. ZZ )"),
            ("ab", "zmulcld", "a b"),
            ("d0", ref, "", "|- ( ( A e. ZZ /\\ B e. ZZ ) -> "
             f"{which} || ( A x. B ) )"),
            ("d", "syl2anc", "a b d0"),
            ("c", "3jca", f"{which.lower()} ab d"),
            ("e0", "pcdvdstr", "", f"|- ( ( P e. Prime /\\ ( {which} e. ZZ "
             f"/\\ ( A x. B ) e. ZZ /\\ {which} || ( A x. B ) ) ) -> "
             f"{vx} <_ {VAB} )"),
            ("qed", "syl2anc", "p c e0"),
        ],
    )


pcmulle1 = mulle(
    "pcmulle1", "Nat.factorization__le__factorization__mul__left", "A",
    "The valuation of a factor is at most that of the product.  This is the "
    "Mathlib statement at one prime; ` B = 0 ` is allowed here.",
)
T10 = f"( {T5} /\\ ( ( A gcd B ) = 1 /\\ P || A ) )"
pcmulrp1 = thm(
    "pcmulrp1", "Nat.factorization__eq__of__coprime__left", MFB,
    "If a prime divides ` A ` and ` A ` is coprime to ` B ` , then the "
    "valuations at that prime of ` ( A x. B ) ` and ` A ` agree.",
    f"|- ( {T10} -> {VAB} = {VA} )",
    [
        ("p", "simpl1", "", f"|- ( {T10} -> P e. Prime )"),
        ("a", "simpl2", "", f"|- ( {T10} -> A e. NN )"),
        ("b", "simpl3", "", f"|- ( {T10} -> B e. NN )"),
        ("g", "simprl", "", f"|- ( {T10} -> ( A gcd B ) = 1 )"),
        ("d", "simprr", "", f"|- ( {T10} -> P || A )"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p pz0"),
        ("az", "nnzd", "a"),
        ("bz", "nnzd", "b"),
        ("g0", "dvdsgcd", "", "|- ( ( P e. ZZ /\\ A e. ZZ /\\ B e. ZZ ) -> "
         "( ( P || A /\\ P || B ) -> P || ( A gcd B ) ) )"),
        ("g1", "syl3anc", "pz az bz g0"),
        ("g2", "mpand", "d g1"),
        ("g3", "breq2d", "g", f"|- ( {T10} -> ( P || ( A gcd B ) <-> "
         "P || 1 ) )"),
        ("g4", "sylibd", "g2 g3"),
        ("n1", "nprmdvds1", "", "|- ( P e. Prime -> -. P || 1 )"),
        ("n2", "syl", "p n1"),
        ("nb", "mtod", "n2 g4"),
        ("z0", "pceq0", "", "|- ( ( P e. Prime /\\ B e. NN ) -> "
         f"( {VB} = 0 <-> -. P || B ) )"),
        ("z1", "syl2anc", "p b z0"),
        ("z", "mpbird", "nb z1"),
        ("a0", "nnne0d", "a"),
        ("b0", "nnne0d", "b"),
        ("aa", "jca", "az a0"),
        ("bb", "jca", "bz b0"),
        ("m0", "pcmul", "", "|- ( ( P e. Prime /\\ ( A e. ZZ /\\ A =/= 0 ) "
         "/\\ ( B e. ZZ /\\ B =/= 0 ) ) -> "
         f"{VAB} = ( {VA} + {VB} ) )"),
        ("m1", "syl3anc", "p aa bb m0"),
        ("m2", "oveq2d", "z", f"|- ( {T10} -> ( {VA} + {VB} ) = "
         f"( {VA} + 0 ) )"),
        ("va", "pccld", "p a"),
        ("vac", "nn0cnd", "va"),
        ("m3", "addridd", "vac"),
        ("m4", "eqtrd", "m1 m2"),
        ("qed", "eqtrd", "m4 m3"),
    ],
)

T12 = "( P e. Prime /\\ R e. ZZ )"
pcrecexp = thm(
    "pcrecexp", "padicValRat.self__pow__inv", MPV,
    "The valuation at ` P ` of the reciprocal of a power of ` P ` .  Here "
    "the exponent may be any integer.  Compare ~ pcrec and ~ pcid .",
    f"|- ( {T12} -> ( P pCnt ( 1 / ( P ^ R ) ) ) = -u R )",
    [
        ("p", "simpl", "", f"|- ( {T12} -> P e. Prime )"),
        ("r", "simpr", "", f"|- ( {T12} -> R e. ZZ )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("pz", "nnzd", "pn"),
        ("pc", "nncnd", "pn"),
        ("pne", "nnne0d", "pn"),
        ("pq0", "zq", "", "|- ( P e. ZZ -> P e. QQ )"),
        ("pq", "syl", "pz pq0"),
        ("e0", "qexpclz", "", "|- ( ( P e. QQ /\\ P =/= 0 /\\ R e. ZZ ) -> "
         "( P ^ R ) e. QQ )"),
        ("e1", "syl3anc", "pq pne r e0"),
        ("f0", "expne0i", "", "|- ( ( P e. CC /\\ P =/= 0 /\\ R e. ZZ ) -> "
         "( P ^ R ) =/= 0 )"),
        ("f1", "syl3anc", "pc pne r f0"),
        ("ef", "jca", "e1 f1"),
        ("r0", "pcrec", "", "|- ( ( P e. Prime /\\ ( ( P ^ R ) e. QQ /\\ "
         "( P ^ R ) =/= 0 ) ) -> ( P pCnt ( 1 / ( P ^ R ) ) ) = "
         "-u ( P pCnt ( P ^ R ) ) )"),
        ("r1", "syl2anc", "p ef r0"),
        ("i0", "pcid", "", f"|- ( {T12} -> ( P pCnt ( P ^ R ) ) = R )"),
        ("i1", "negeqd", "i0"),
        ("qed", "eqtrd", "r1 i1"),
    ],
)

VC = "( P pCnt C )"
VBC = "( P pCnt ( B + C ) )"
LTH = [
    ("1", "|- ( ph -> P e. Prime )"),
    ("2", "|- ( ph -> A e. QQ )"),
    ("3", "|- ( ph -> B e. QQ )"),
    ("4", "|- ( ph -> C e. QQ )"),
    ("5", f"|- ( ph -> {VA} < {VB} )"),
    ("6", f"|- ( ph -> {VA} < {VC} )"),
]
C1 = f"( ph /\\ {VB} <_ {VC} )"
C2 = f"( ph /\\ {VC} <_ {VB} )"
X0 = "|- ( ( P e. Prime /\\ {0} e. QQ ) -> ( P pCnt {0} ) e. RR* )"
pcaddlt = thm(
    "pcaddlt", "padicValRat.lt__add__of__lt", MPV,
    "If the valuation of ` A ` is less than those of ` B ` and ` C ` , it is "
    "less than that of ` ( B + C ) ` .  No hypothesis ` ( B + C ) =/= 0 ` "
    "is needed, since ` ( P pCnt 0 ) = +oo ` .  Compare ~ pcadd .",
    f"|- ( ph -> {VA} < {VBC} )",
    [
        ("xa0", "pcxcl", "", X0.format("A")),
        ("xa", "syl2anc", "1 2 xa0"),
        ("xb0", "pcxcl", "", X0.format("B")),
        ("xb", "syl2anc", "1 3 xb0"),
        ("xc0", "pcxcl", "", X0.format("C")),
        ("xc", "syl2anc", "1 4 xc0"),
        ("bc0", "qaddcl", "", "|- ( ( B e. QQ /\\ C e. QQ ) -> "
         "( B + C ) e. QQ )"),
        ("bc", "syl2anc", "3 4 bc0"),
        ("xbc0", "pcxcl", "", X0.format("( B + C )")),
        ("xbc", "syl2anc", "1 bc xbc0"),
        ("t0", "xrletri", "", f"|- ( ( {VB} e. RR* /\\ {VC} e. RR* ) -> "
         f"( {VB} <_ {VC} \\/ {VC} <_ {VB} ) )"),
        ("t1", "syl2anc", "xb xc t0"),
        ("a1p", "adantr", "1", f"|- ( {C1} -> P e. Prime )"),
        ("a1b", "adantr", "3", f"|- ( {C1} -> B e. QQ )"),
        ("a1c", "adantr", "4", f"|- ( {C1} -> C e. QQ )"),
        ("a1h", "simpr", "", f"|- ( {C1} -> {VB} <_ {VC} )"),
        ("a1", "pcadd", "a1p a1b a1c a1h"),
        ("a1xa", "adantr", "xa", f"|- ( {C1} -> {VA} e. RR* )"),
        ("a1xb", "adantr", "xb", f"|- ( {C1} -> {VB} e. RR* )"),
        ("a1xbc", "adantr", "xbc", f"|- ( {C1} -> {VBC} e. RR* )"),
        ("a1l", "adantr", "5", f"|- ( {C1} -> {VA} < {VB} )"),
        ("k1", "xrltletrd", "a1xa a1xb a1xbc a1l a1"),
        ("a2p", "adantr", "1", f"|- ( {C2} -> P e. Prime )"),
        ("a2b", "adantr", "3", f"|- ( {C2} -> B e. QQ )"),
        ("a2c", "adantr", "4", f"|- ( {C2} -> C e. QQ )"),
        ("a2h", "simpr", "", f"|- ( {C2} -> {VC} <_ {VB} )"),
        ("a2", "pcadd", "a2p a2c a2b a2h"),
        ("bq", "qcn", "", "|- ( B e. QQ -> B e. CC )"),
        ("bcc", "syl", "3 bq"),
        ("cq", "qcn", "", "|- ( C e. QQ -> C e. CC )"),
        ("ccc", "syl", "4 cq"),
        ("cm0", "addcomd", "ccc bcc"),
        ("cm1", "oveq2d", "cm0", "|- ( ph -> ( P pCnt ( C + B ) ) = "
         f"{VBC} )"),
        ("cm2", "adantr", "cm1", f"|- ( {C2} -> ( P pCnt ( C + B ) ) = "
         f"{VBC} )"),
        ("a2e", "breqtrd", "a2 cm2"),
        ("a2xa", "adantr", "xa", f"|- ( {C2} -> {VA} e. RR* )"),
        ("a2xc", "adantr", "xc", f"|- ( {C2} -> {VC} e. RR* )"),
        ("a2xbc", "adantr", "xbc", f"|- ( {C2} -> {VBC} e. RR* )"),
        ("a2l", "adantr", "6", f"|- ( {C2} -> {VA} < {VC} )"),
        ("k2", "xrltletrd", "a2xa a2xc a2xbc a2l a2e"),
        ("k", "jaodan", "k1 k2"),
        ("qed", "mpdan", "t1 k"),
    ],
    LTH,
)

VAB2 = "( P pCnt ( A + B ) )"
MIN = f"if ( {VA} <_ {VB} , {VA} , {VB} )"
MH = [
    ("1", "|- ( ph -> P e. Prime )"),
    ("2", "|- ( ph -> A e. QQ )"),
    ("3", "|- ( ph -> B e. QQ )"),
    ("4", f"|- ( ph -> {VA} =/= {VB} )"),
]
D1 = f"( ph /\\ {VA} <_ {VB} )"
D2 = f"( ph /\\ -. {VA} <_ {VB} )"
pcaddmin = thm(
    "pcaddmin", "padicValRat.add__eq__min", MPV,
    "If the valuations of ` A ` and ` B ` differ, the valuation of their "
    "sum is the smaller one.  Compare ~ pcadd2 .",
    f"|- ( ph -> {VAB2} = {MIN} )",
    [
        ("xa0", "pcxcl", "", X0.format("A")),
        ("xa", "syl2anc", "1 2 xa0"),
        ("xb0", "pcxcl", "", X0.format("B")),
        ("xb", "syl2anc", "1 3 xb0"),
        ("d1p", "adantr", "1", f"|- ( {D1} -> P e. Prime )"),
        ("d1a", "adantr", "2", f"|- ( {D1} -> A e. QQ )"),
        ("d1b", "adantr", "3", f"|- ( {D1} -> B e. QQ )"),
        ("d1h", "simpr", "", f"|- ( {D1} -> {VA} <_ {VB} )"),
        ("ne", "necomd", "4"),
        ("d1n", "adantr", "ne", f"|- ( {D1} -> {VB} =/= {VA} )"),
        ("d1c", "jca", "d1h d1n"),
        ("l0", "xrltlen", "", f"|- ( ( {VA} e. RR* /\\ {VB} e. RR* ) -> "
         f"( {VA} < {VB} <-> ( {VA} <_ {VB} /\\ {VB} =/= {VA} ) ) )"),
        ("l1", "syl2anc", "xa xb l0"),
        ("l2", "adantr", "l1", f"|- ( {D1} -> ( {VA} < {VB} <-> "
         f"( {VA} <_ {VB} /\\ {VB} =/= {VA} ) ) )"),
        ("d1l", "mpbird", "d1c l2"),
        ("d1e", "pcadd2", "d1p d1a d1b d1l"),
        ("i1", "iftrue", "", f"|- ( {VA} <_ {VB} -> {MIN} = {VA} )"),
        ("i1a", "adantl", "i1", f"|- ( {D1} -> {MIN} = {VA} )"),
        ("k1", "eqtr2d", "i1a d1e"),
        ("d2p", "adantr", "1", f"|- ( {D2} -> P e. Prime )"),
        ("d2a", "adantr", "2", f"|- ( {D2} -> A e. QQ )"),
        ("d2b", "adantr", "3", f"|- ( {D2} -> B e. QQ )"),
        ("m0", "xrltnle", "", f"|- ( ( {VB} e. RR* /\\ {VA} e. RR* ) -> "
         f"( {VB} < {VA} <-> -. {VA} <_ {VB} ) )"),
        ("m1", "syl2anc", "xb xa m0"),
        ("m2", "biimpar", "m1"),
        ("d2e", "pcadd2", "d2p d2b d2a m2"),
        ("aq", "qcn", "", "|- ( A e. QQ -> A e. CC )"),
        ("acc", "syl", "2 aq"),
        ("bq", "qcn", "", "|- ( B e. QQ -> B e. CC )"),
        ("bcc", "syl", "3 bq"),
        ("cm0", "addcomd", "bcc acc"),
        ("cm1", "oveq2d", "cm0", "|- ( ph -> ( P pCnt ( B + A ) ) = "
         f"{VAB2} )"),
        ("cm2", "adantr", "cm1", f"|- ( {D2} -> ( P pCnt ( B + A ) ) = "
         f"{VAB2} )"),
        ("d2f", "eqtrd", "d2e cm2"),
        ("i2", "iffalse", "", f"|- ( -. {VA} <_ {VB} -> {MIN} = {VB} )"),
        ("i2a", "adantl", "i2", f"|- ( {D2} -> {MIN} = {VB} )"),
        ("k2", "eqtr2d", "i2a d2f"),
        ("qed", "pm2.61dan", "k1 k2"),
    ],
    MH,
)

T13 = ("( ( P e. Prime /\\ K e. NN0 /\\ M e. NN ) /\\ "
       "( ( P x. K ) < M /\\ M < ( P x. ( K + 1 ) ) ) )")
pcioo = thm(
    "pcioo", "multiplicity__eq__zero__of__mem__Ioo", MPV,
    "A positive integer strictly between two consecutive multiples of a "
    "prime has valuation ` 0 ` there.",
    f"|- ( {T13} -> ( P pCnt M ) = 0 )",
    [
        ("p", "simpl1", "", f"|- ( {T13} -> P e. Prime )"),
        ("k", "simpl2", "", f"|- ( {T13} -> K e. NN0 )"),
        ("m", "simpl3", "", f"|- ( {T13} -> M e. NN )"),
        ("l1", "simprl", "", f"|- ( {T13} -> ( P x. K ) < M )"),
        ("l2", "simprr", "", f"|- ( {T13} -> M < ( P x. ( K + 1 ) ) )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("pz", "nnzd", "pn"),
        ("pne", "nnne0d", "pn"),
        ("prp", "nnrpd", "pn"),
        ("kz", "nn0zd", "k"),
        ("kr", "zred", "kz"),
        ("k1z", "peano2zd", "kz"),
        ("k1r", "zred", "k1z"),
        ("mz", "nnzd", "m"),
        ("mr", "nnred", "m"),
        ("a0", "ltmuldiv2d", "kr mr prp"),
        ("a1", "mpbid", "l1 a0"),
        ("b0", "ltdivmuld", "mr k1r prp"),
        ("b1", "mpbird", "l2 b0"),
        ("c0", "btwnnz", "", "|- ( ( K e. ZZ /\\ K < ( M / P ) /\\ "
         "( M / P ) < ( K + 1 ) ) -> -. ( M / P ) e. ZZ )"),
        ("c1", "syl3anc", "kz a1 b1 c0"),
        ("d0", "dvdsval2", "", "|- ( ( P e. ZZ /\\ P =/= 0 /\\ M e. ZZ ) -> "
         "( P || M <-> ( M / P ) e. ZZ ) )"),
        ("d1", "syl3anc", "pz pne mz d0"),
        ("d", "mtbird", "c1 d1"),
        ("e0", "pceq0", "", "|- ( ( P e. Prime /\\ M e. NN ) -> "
         "( ( P pCnt M ) = 0 <-> -. P || M ) )"),
        ("e1", "syl2anc", "p m e0"),
        ("qed", "mpbird", "d e1"),
    ],
)

ALL = [
    pcge1b, pczeq0, pcexple, pcleexp, pcdivnn, pcmuldiv, pcdivdvds,
    pcdivrp, pcdiveq, pcexpmul, pcdivmul, pcexpdvds, pcexpdvdsexp,
    pcdvdsexpb, pcmulle1, pcmulrp1, pcrecexp, pcaddlt, pcaddmin, pcioo,
]
