"""Euler's totient of twice an odd or an even number (Mathlib
Nat.totient)."""
AUTHOR = "opus"
MTOT = "Mathlib.Data.Nat.Totient"


def thm(label, lean, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=MTOT, text=text, hyps=[],
        concl=concl, steps=steps,
    )


O = "( N e. NN /\\ -. 2 || N )"
PHI = "( phi ` N )"
P2N = "( phi ` ( 2 x. N ) )"

phimul2odd = thm(
    "phimul2odd", "Nat.totient__two__mul__of__odd",
    "The Euler ` phi ` function does not change when an odd number is "
    "doubled.  Compare ~ phimulprm .",
    f"|- ( {O} -> {P2N} = {PHI} )",
    [
        ("t0", "2prm", ""),
        ("t", "a1i", "t0", f"|- ( {O} -> 2 e. Prime )"),
        ("n", "simpl", "", f"|- ( {O} -> N e. NN )"),
        ("d", "simpr", "", f"|- ( {O} -> -. 2 || N )"),
        ("e1i", "phimulprm", "",
         f"|- ( ( 2 e. Prime /\\ N e. NN /\\ -. 2 || N ) -> "
         f"{P2N} = ( ( 2 - 1 ) x. {PHI} ) )"),
        ("e1", "syl3anc", "t n d e1i"),
        ("m", "2m1e1", ""),
        ("e2", "oveq1i", "m",
         f"|- ( ( 2 - 1 ) x. {PHI} ) = ( 1 x. {PHI} )"),
        ("e3", "eqtrdi", "e1 e2", f"|- ( {O} -> {P2N} = ( 1 x. {PHI} ) )"),
        ("pi", "phicl", "", f"|- ( N e. NN -> {PHI} e. NN )"),
        ("p", "syl", "n pi"),
        ("pc", "nncnd", "p"),
        ("e4", "mullidd", "pc"),
        ("qed", "eqtrd", "e3 e4"),
    ],
)

E = "( N e. NN /\\ 2 || N )"
phimul2even = thm(
    "phimul2even", "Nat.totient__two__mul__of__even",
    "The Euler ` phi ` function doubles when an even number is doubled.  "
    "Compare ~ phimulprmdvds .",
    f"|- ( {E} -> {P2N} = ( 2 x. {PHI} ) )",
    [
        ("t0", "2prm", ""),
        ("t", "a1i", "t0", f"|- ( {E} -> 2 e. Prime )"),
        ("n", "simpl", "", f"|- ( {E} -> N e. NN )"),
        ("d", "simpr", "", f"|- ( {E} -> 2 || N )"),
        ("e1i", "phimulprmdvds", "",
         f"|- ( ( 2 e. Prime /\\ N e. NN /\\ 2 || N ) -> "
         f"{P2N} = ( 2 x. {PHI} ) )"),
        ("qed", "syl3anc", "t n d e1i"),
    ],
)

ALL = [phimul2odd, phimul2even]
