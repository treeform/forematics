"""Divisor function sigma: values at one, as a plain divisor sum, and at prime
powers for the sum of divisors (Mathlib ArithmeticFunction.sigma)."""
AUTHOR = "opus"
MAF = "Mathlib.NumberTheory.ArithmeticFunction.Misc"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


TA = "( 2 ^c A )"
SUM0 = f"sum_ k e. ( 0 ... 0 ) ( {TA} ^ k )"

sgm1 = thm(
    "sgm1", "ArithmeticFunction.sigma__one", MAF,
    "The divisor function at ` 1 ` is ` 1 ` .  Compare ~ sgmppw .",
    "|- ( A e. CC -> ( A sigma 1 ) = 1 )",
    [
        ("a", "id", "", "|- ( A e. CC -> A e. CC )"),
        ("p0", "2prm", ""),
        ("p", "a1i", "p0", "|- ( A e. CC -> 2 e. Prime )"),
        ("n0", "0nn0", ""),
        ("n", "a1i", "n0", "|- ( A e. CC -> 0 e. NN0 )"),
        ("si", "sgmppw", "", "|- ( ( A e. CC /\\ 2 e. Prime /\\ 0 e. NN0 ) "
         f"-> ( A sigma ( 2 ^ 0 ) ) = {SUM0} )"),
        ("s", "syl3anc", "a p n si"),
        ("t0", "2cn", ""),
        ("t1", "exp0", "", "|- ( 2 e. CC -> ( 2 ^ 0 ) = 1 )"),
        ("t2", "ax-mp", "t0 t1"),
        ("t3", "oveq2i", "t2", "|- ( A sigma ( 2 ^ 0 ) ) = ( A sigma 1 )"),
        ("t4", "a1i", "t3", "|- ( A e. CC -> ( A sigma ( 2 ^ 0 ) ) = "
         "( A sigma 1 ) )"),
        ("t5", "2cnd", "", "|- ( A e. CC -> 2 e. CC )"),
        ("ci", "cxpcl", "", f"|- ( ( 2 e. CC /\\ A e. CC ) -> {TA} e. CC )"),
        ("c", "syl2anc", "t5 a ci"),
        ("ei", "expcl", "", f"|- ( ( {TA} e. CC /\\ 0 e. NN0 ) -> "
         f"( {TA} ^ 0 ) e. CC )"),
        ("e", "syl2anc", "c n ei"),
        ("z0", "0z", ""),
        ("z", "a1i", "z0", "|- ( A e. CC -> 0 e. ZZ )"),
        ("fh", "oveq2", "", f"|- ( k = 0 -> ( {TA} ^ k ) = ( {TA} ^ 0 ) )"),
        ("fi", "fsum1", "fh", f"|- ( ( 0 e. ZZ /\\ ( {TA} ^ 0 ) e. CC ) -> "
         f"{SUM0} = ( {TA} ^ 0 ) )"),
        ("f", "syl2anc", "z e fi"),
        ("gi", "exp0", "", f"|- ( {TA} e. CC -> ( {TA} ^ 0 ) = 1 )"),
        ("g", "syl", "c gi"),
        ("h", "eqtr3d", "t4 s"),
        ("qed", "3eqtrd", "h f g"),
    ],
    ["$d k A $."],
)

DV = "{ p e. NN | p || N }"
C1 = f"( N e. NN /\\ k e. {DV} )"

sgm1sum = thm(
    "1sgm", "ArithmeticFunction.sigma__one__apply", MAF,
    "The divisor function ` ( 1 sigma N ) ` is the sum of the positive "
    "divisors of ` N ` .  Compare ~ sgmval2 and ~ 0sgm .",
    f"|- ( N e. NN -> ( 1 sigma N ) = sum_ k e. {DV} k )",
    [
        ("o0", "1z", ""),
        ("o", "a1i", "o0", "|- ( N e. NN -> 1 e. ZZ )"),
        ("n", "id", "", "|- ( N e. NN -> N e. NN )"),
        ("si", "sgmval2", "", "|- ( ( 1 e. ZZ /\\ N e. NN ) -> "
         f"( 1 sigma N ) = sum_ k e. {DV} ( k ^ 1 ) )"),
        ("s", "syl2anc", "o n si"),
        ("c1", "simpr", "", f"|- ( {C1} -> k e. {DV} )"),
        ("c2", "elrabi", "", f"|- ( k e. {DV} -> k e. NN )"),
        ("c3", "syl", "c1 c2"),
        ("c4", "nncnd", "c3"),
        ("c5", "exp1d", "c4"),
        ("e", "sumeq2dv", "c5", f"|- ( N e. NN -> sum_ k e. {DV} ( k ^ 1 ) "
         f"= sum_ k e. {DV} k )"),
        ("qed", "eqtrd", "s e"),
    ],
    ["$d k p N $."],
)

G = "( P e. Prime /\\ N e. NN0 )"

sgm1ppw = thm(
    "1sgmppw", "ArithmeticFunction.sigma__one__apply__prime__pow", MAF,
    "The sum of the divisors of a prime power ` ( P ^ N ) ` is the sum of "
    "the powers ` ( P ^ k ) ` for ` k ` from ` 0 ` to ` N ` .  Compare "
    "~ sgmppw and ~ 1sgmprm .",
    f"|- ( {G} -> ( 1 sigma ( P ^ N ) ) = sum_ k e. ( 0 ... N ) "
    "( P ^ k ) )",
    [
        ("o0", "ax-1cn", ""),
        ("o", "a1i", "o0", f"|- ( {G} -> 1 e. CC )"),
        ("p", "simpl", "", f"|- ( {G} -> P e. Prime )"),
        ("n", "simpr", "", f"|- ( {G} -> N e. NN0 )"),
        ("si", "sgmppw", "", "|- ( ( 1 e. CC /\\ P e. Prime /\\ N e. NN0 ) "
         "-> ( 1 sigma ( P ^ N ) ) = sum_ k e. ( 0 ... N ) "
         "( ( P ^c 1 ) ^ k ) )"),
        ("s", "syl3anc", "o p n si"),
        ("pni", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p pni"),
        ("pc", "nncnd", "pn"),
        ("ci", "cxp1", "", "|- ( P e. CC -> ( P ^c 1 ) = P )"),
        ("c", "syl", "pc ci"),
        ("c1", "oveq1d", "c", f"|- ( {G} -> ( ( P ^c 1 ) ^ k ) = "
         "( P ^ k ) )"),
        ("e", "sumeq2sdv", "c1", f"|- ( {G} -> sum_ k e. ( 0 ... N ) "
         "( ( P ^c 1 ) ^ k ) = sum_ k e. ( 0 ... N ) ( P ^ k ) )"),
        ("qed", "eqtrd", "s e"),
    ],
    ["$d k P $.", "$d k N $."],
)

ALL = [sgm1, sgm1sum, sgm1ppw]
