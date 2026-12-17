"""The p-adic valuation of prime powers, products of powers of two distinct
primes and multiples of the prime (Mathlib multiplicity on naturals)."""
AUTHOR = "opus"
MPV = "Mathlib.NumberTheory.Padics.PadicVal.Basic"
MPN = "Mathlib.Data.Nat.PadicValNat"


def thm(label, lean, module, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


H3 = "( P e. Prime /\\ Q e. Prime /\\ P =/= Q )"
T = f"( {H3} /\\ N e. NN0 )"
QN = "( Q ^ N )"

pcprmexp0 = thm(
    "pcprmexp0", "multiplicity__prime__prime__pow", MPV,
    "A prime power is not divisible by another prime.  Compare ~ pcprmne "
    "and ~ pcexp .",
    f"|- ( {T} -> ( P pCnt {QN} ) = 0 )",
    [
        ("p", "simpl1", "", f"|- ( {T} -> P e. Prime )"),
        ("q", "simpl2", "", f"|- ( {T} -> Q e. Prime )"),
        ("n", "simpr", "", f"|- ( {T} -> N e. NN0 )"),
        ("qni", "prmnn", "", "|- ( Q e. Prime -> Q e. NN )"),
        ("qn", "syl", "q qni"),
        ("qqi", "nnq", "", "|- ( Q e. NN -> Q e. QQ )"),
        ("qq", "syl", "qn qqi"),
        ("q0", "nnne0d", "qn"),
        ("nz", "nn0zd", "n"),
        ("e1i", "pcexp", "",
         f"|- ( ( P e. Prime /\\ ( Q e. QQ /\\ Q =/= 0 ) /\\ N e. ZZ ) -> "
         f"( P pCnt {QN} ) = ( N x. ( P pCnt Q ) ) )"),
        ("e1", "syl121anc", "p qq q0 nz e1i"),
        ("e2i", "pcprmne", "", f"|- ( {H3} -> ( P pCnt Q ) = 0 )"),
        ("e2", "adantr", "e2i", f"|- ( {T} -> ( P pCnt Q ) = 0 )"),
        ("e3", "oveq2d", "e2",
         f"|- ( {T} -> ( N x. ( P pCnt Q ) ) = ( N x. 0 ) )"),
        ("nc", "nn0cnd", "n"),
        ("e4", "mul01d", "nc"),
        ("qed", "3eqtrd", "e1 e3 e4"),
    ],
)

NM = "( N e. NN0 /\\ M e. NN0 )"
T2 = f"( {H3} /\\ {NM} )"
PN = "( P ^ N )"
QM = "( Q ^ M )"
PROD = f"( {PN} x. {QM} )"

pcmulexpl = thm(
    "pcmulexpl", "multiplicity__mul__pow__left", MPV,
    "The valuation at ` P ` of a product of a power of ` P ` and a power of "
    "another prime ` Q ` .  Compare ~ pcid .",
    f"|- ( {T2} -> ( P pCnt {PROD} ) = N )",
    [
        ("h", "simpl", "", f"|- ( {T2} -> {H3} )"),
        ("p", "simpl1", "", f"|- ( {T2} -> P e. Prime )"),
        ("q", "simpl2", "", f"|- ( {T2} -> Q e. Prime )"),
        ("n", "simprl", "", f"|- ( {T2} -> N e. NN0 )"),
        ("m", "simprr", "", f"|- ( {T2} -> M e. NN0 )"),
        ("pni", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p pni"),
        ("qni", "prmnn", "", "|- ( Q e. Prime -> Q e. NN )"),
        ("qn", "syl", "q qni"),
        ("an", "nnexpcld", "pn n", f"|- ( {T2} -> {PN} e. NN )"),
        ("bn", "nnexpcld", "qn m", f"|- ( {T2} -> {QM} e. NN )"),
        ("az", "nnzd", "an"),
        ("a0", "nnne0d", "an"),
        ("bz", "nnzd", "bn"),
        ("b0", "nnne0d", "bn"),
        ("e1i", "pcmul", "",
         f"|- ( ( P e. Prime /\\ ( {PN} e. ZZ /\\ {PN} =/= 0 ) /\\ "
         f"( {QM} e. ZZ /\\ {QM} =/= 0 ) ) -> ( P pCnt {PROD} ) = "
         f"( ( P pCnt {PN} ) + ( P pCnt {QM} ) ) )"),
        ("e1", "syl122anc", "p az a0 bz b0 e1i"),
        ("nz", "nn0zd", "n"),
        ("e2i", "pcid", "",
         f"|- ( ( P e. Prime /\\ N e. ZZ ) -> ( P pCnt {PN} ) = N )"),
        ("e2", "syl2anc", "p nz e2i"),
        ("e3i", "pcprmexp0", "",
         f"|- ( ( {H3} /\\ M e. NN0 ) -> ( P pCnt {QM} ) = 0 )"),
        ("e3", "syl2anc", "h m e3i"),
        ("e4", "oveq12d", "e2 e3",
         f"|- ( {T2} -> ( ( P pCnt {PN} ) + ( P pCnt {QM} ) ) = "
         "( N + 0 ) )"),
        ("nc", "nn0cnd", "n"),
        ("e5", "addridd", "nc"),
        ("qed", "3eqtrd", "e1 e4 e5"),
    ],
)

H3R = "( Q e. Prime /\\ P e. Prime /\\ Q =/= P )"
pcmulexpr = thm(
    "pcmulexpr", "multiplicity__mul__pow__right", MPV,
    "The valuation at ` Q ` of a product of a power of another prime ` P ` "
    "and a power of ` Q ` .  Compare ~ pcmulexpl .",
    f"|- ( {T2} -> ( Q pCnt {PROD} ) = M )",
    [
        ("p", "simpl1", "", f"|- ( {T2} -> P e. Prime )"),
        ("q", "simpl2", "", f"|- ( {T2} -> Q e. Prime )"),
        ("ne", "simpl3", "", f"|- ( {T2} -> P =/= Q )"),
        ("en", "necomd", "ne", f"|- ( {T2} -> Q =/= P )"),
        ("h", "3jca", "q p en", f"|- ( {T2} -> {H3R} )"),
        ("n", "simprl", "", f"|- ( {T2} -> N e. NN0 )"),
        ("m", "simprr", "", f"|- ( {T2} -> M e. NN0 )"),
        ("mn", "jca", "m n", f"|- ( {T2} -> ( M e. NN0 /\\ N e. NN0 ) )"),
        ("pni", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p pni"),
        ("qni", "prmnn", "", "|- ( Q e. Prime -> Q e. NN )"),
        ("qn", "syl", "q qni"),
        ("an", "nnexpcld", "pn n", f"|- ( {T2} -> {PN} e. NN )"),
        ("bn", "nnexpcld", "qn m", f"|- ( {T2} -> {QM} e. NN )"),
        ("ac", "nncnd", "an"),
        ("bc", "nncnd", "bn"),
        ("c", "mulcomd", "ac bc",
         f"|- ( {T2} -> {PROD} = ( {QM} x. {PN} ) )"),
        ("e1", "oveq2d", "c",
         f"|- ( {T2} -> ( Q pCnt {PROD} ) = "
         f"( Q pCnt ( {QM} x. {PN} ) ) )"),
        ("e2i", "pcmulexpl", "",
         f"|- ( ( {H3R} /\\ ( M e. NN0 /\\ N e. NN0 ) ) -> "
         f"( Q pCnt ( {QM} x. {PN} ) ) = M )"),
        ("e2", "syl2anc", "h mn e2i"),
        ("qed", "eqtrd", "e1 e2"),
    ],
)

T3 = "( P e. Prime /\\ N e. NN )"
pcmulprm = thm(
    "pcmulprm", "multiplicity__base__mul", MPN,
    "Multiplying by the prime raises the valuation by one.  Mathlib asks "
    "only ` 1 < P ` .  Compare ~ pcprm and ~ pcmul .",
    f"|- ( {T3} -> ( P pCnt ( P x. N ) ) = ( ( P pCnt N ) + 1 ) )",
    [
        ("p", "simpl", "", f"|- ( {T3} -> P e. Prime )"),
        ("n", "simpr", "", f"|- ( {T3} -> N e. NN )"),
        ("pni", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p pni"),
        ("pz", "nnzd", "pn"),
        ("p0", "nnne0d", "pn"),
        ("nz", "nnzd", "n"),
        ("n0", "nnne0d", "n"),
        ("e1i", "pcmul", "",
         "|- ( ( P e. Prime /\\ ( P e. ZZ /\\ P =/= 0 ) /\\ "
         "( N e. ZZ /\\ N =/= 0 ) ) -> ( P pCnt ( P x. N ) ) = "
         "( ( P pCnt P ) + ( P pCnt N ) ) )"),
        ("e1", "syl122anc", "p pz p0 nz n0 e1i"),
        ("e2i", "pcprm", "", "|- ( P e. Prime -> ( P pCnt P ) = 1 )"),
        ("e2", "syl", "p e2i"),
        ("e3", "oveq1d", "e2",
         f"|- ( {T3} -> ( ( P pCnt P ) + ( P pCnt N ) ) = "
         "( 1 + ( P pCnt N ) ) )"),
        ("ci", "pccl", "", f"|- ( {T3} -> ( P pCnt N ) e. NN0 )"),
        ("cc", "nn0cnd", "ci"),
        ("c1", "1cnd", "", f"|- ( {T3} -> 1 e. CC )"),
        ("e4", "addcomd", "c1 cc"),
        ("qed", "3eqtrd", "e1 e3 e4"),
    ],
)

ALL = [pcprmexp0, pcmulexpl, pcmulexpr, pcmulprm]
