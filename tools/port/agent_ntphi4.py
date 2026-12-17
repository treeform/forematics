"""Squarefree positive integers, written as ` ( mmu ` A ) =/= 0 ` : primes and
one are squarefree (Mathlib Squarefree)."""
AUTHOR = "opus"
MSQB = "Mathlib.Algebra.Squarefree.Basic"

C = "( P e. Prime /\\ p e. Prime )"
PP = "( p pCnt P )"

sqfprm = dict(
    label="sqfprm", lean="Prime.squarefree", module=MSQB,
    text="A prime is squarefree.  Compare ~ issqf and ~ pcprm .",
    hyps=[],
    concl="|- ( P e. Prime -> ( mmu ` P ) =/= 0 )",
    steps=[
        ("e1", "oveq1", "", f"|- ( p = P -> {PP} = ( P pCnt P ) )"),
        ("e", "breq1d", "e1", f"|- ( p = P -> ( {PP} <_ 1 <-> "
         "( P pCnt P ) <_ 1 ) )"),
        ("np", "simplr", "", f"|- ( ( {C} /\\ p =/= P ) -> p e. Prime )"),
        ("nP", "simpll", "", f"|- ( ( {C} /\\ p =/= P ) -> P e. Prime )"),
        ("nn", "simpr", "", f"|- ( ( {C} /\\ p =/= P ) -> p =/= P )"),
        ("n0i", "pcprmne", "", "|- ( ( p e. Prime /\\ P e. Prime /\\ "
         f"p =/= P ) -> {PP} = 0 )"),
        ("n0", "syl3anc", "np nP nn n0i"),
        ("z", "0le1", ""),
        ("z1", "a1i", "z", f"|- ( ( {C} /\\ p =/= P ) -> 0 <_ 1 )"),
        ("n", "eqbrtrd", "n0 z1"),
        ("bp", "simpl", "", f"|- ( {C} -> P e. Prime )"),
        ("b1i", "pcprm", "", "|- ( P e. Prime -> ( P pCnt P ) = 1 )"),
        ("b1", "syl", "bp b1i"),
        ("o", "1le1", ""),
        ("o1", "a1i", "o", f"|- ( {C} -> 1 <_ 1 )"),
        ("b", "eqbrtrd", "b1 o1"),
        ("c", "pm2.61ne", "e n b", f"|- ( {C} -> {PP} <_ 1 )"),
        ("r", "ralrimiva", "c", "|- ( P e. Prime -> A. p e. Prime "
         f"{PP} <_ 1 )"),
        ("pn", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("si", "issqf", "", "|- ( P e. NN -> ( ( mmu ` P ) =/= 0 <-> "
         f"A. p e. Prime {PP} <_ 1 ) )"),
        ("s", "syl", "pn si"),
        ("qed", "mpbird", "r s"),
    ],
    dvlines=["$d p P $."],
)

sqf1 = dict(
    label="sqf1", lean="squarefree__one", module=MSQB,
    text="The number ` 1 ` is squarefree.  Compare ~ sqfprm and ~ dvdssqf .",
    hyps=[],
    concl="|- ( mmu ` 1 ) =/= 0",
    steps=[
        ("t", "2prm", ""),
        ("si", "sqfprm", "", "|- ( 2 e. Prime -> ( mmu ` 2 ) =/= 0 )"),
        ("s", "ax-mp", "t si"),
        ("a", "2nn", ""),
        ("b", "1nn", ""),
        ("z", "2z", ""),
        ("di", "1dvds", "", "|- ( 2 e. ZZ -> 1 || 2 )"),
        ("d", "ax-mp", "z di"),
        ("vi", "dvdssqf", "", "|- ( ( 2 e. NN /\\ 1 e. NN /\\ 1 || 2 ) -> "
         "( ( mmu ` 2 ) =/= 0 -> ( mmu ` 1 ) =/= 0 ) )"),
        ("v", "mp3an", "a b d vi"),
        ("qed", "ax-mp", "s v"),
    ],
)

ALL = [sqfprm, sqf1]
