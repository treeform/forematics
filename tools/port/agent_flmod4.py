"""Floor and ceiling: signs, shifts by one and a sum bound."""
AUTHOR = "opus"
MRING = "Mathlib.Algebra.Order.Floor.Ring"
MDEFS = "Mathlib.Algebra.Order.Floor.Defs"

FA = "( |_ ` A )"
CA = "( |^ ` A )"
RZ = "( A e. RR /\\ N e. ZZ )"
RR2 = "( A e. RR /\\ B e. RR )"


def thm(label, lean, module, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


fllt0 = thm(
    "fllt0", "Int.floor__lt__zero", MDEFS,
    "The floor of a real number is negative iff the number is negative.  "
    "Compare ~ flge0 .",
    f"|- ( A e. RR -> ( {FA} < 0 <-> A < 0 ) )",
    [
        ("z", "0z", ""),
        ("t", "fllt", "", "|- ( ( A e. RR /\\ 0 e. ZZ ) -> "
         f"( A < 0 <-> {FA} < 0 ) )"),
        ("t2", "mpan2", "z t"),
        ("q", "bicomd", "t2"),
    ],
)

flleneg1 = thm(
    "flleneg1", "Int.floor__le__neg__one__iff", MRING,
    "The floor of a real number is at most minus one iff the number is "
    "negative.",
    f"|- ( A e. RR -> ( {FA} <_ -u 1 <-> A < 0 ) )",
    [
        ("z", "neg1z", ""),
        ("t", "flleltp1", "", "|- ( ( A e. RR /\\ -u 1 e. ZZ ) -> "
         f"( {FA} <_ -u 1 <-> A < ( -u 1 + 1 ) ) )"),
        ("t2", "mpan2", "z t"),
        ("n1", "neg1cn", ""),
        ("c1", "ax-1cn", ""),
        ("e", "addcomi", "n1 c1"),
        ("e1", "1pneg1e0", ""),
        ("e2", "eqtri", "e e1"),
        ("e3", "breq2i", "e2", "|- ( A < ( -u 1 + 1 ) <-> A < 0 )"),
        ("q", "bitrdi", "t2 e3"),
    ],
)

P0 = "( A e. RR /\\ A <_ 0 )"
flle0 = thm(
    "flle0", "Int.floor__nonpos", MDEFS,
    "The floor of a nonpositive real number is nonpositive.",
    f"|- ( {P0} -> {FA} <_ 0 )",
    [
        ("a", "simpl", "", f"|- ( {P0} -> A e. RR )"),
        ("h", "simpr", "", f"|- ( {P0} -> A <_ 0 )"),
        ("fa", "flcld", "a"),
        ("far", "zred", "fa"),
        ("fi", "flle", "", f"|- ( A e. RR -> {FA} <_ A )"),
        ("f", "syl", "a fi"),
        ("z", "0red", "", f"|- ( {P0} -> 0 e. RR )"),
        ("q", "letrd", "far a z f h"),
    ],
)

flp1 = thm(
    "flp1", "Int.floor__add__one", MRING,
    "The floor of a real number plus one is the floor plus one.  Special "
    "case of ~ fladdz .",
    f"|- ( A e. RR -> ( |_ ` ( A + 1 ) ) = ( {FA} + 1 ) )",
    [
        ("o", "1z", ""),
        ("t", "fladdz", "", "|- ( ( A e. RR /\\ 1 e. ZZ ) -> "
         f"( |_ ` ( A + 1 ) ) = ( {FA} + 1 ) )"),
        ("q", "mpan2", "o t"),
    ],
)

m1ltfl = thm(
    "m1ltfl", "Int.sub__one__lt__floor", MRING,
    "A real number minus one is less than its floor.  Compare ~ flltp1 .",
    f"|- ( A e. RR -> ( A - 1 ) < {FA} )",
    [
        ("a", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("o", "1red", "", "|- ( A e. RR -> 1 e. RR )"),
        ("fa", "flcld", "a"),
        ("far", "zred", "fa"),
        ("t", "ltsubaddd", "a o far"),
        ("f", "flltp1", "", f"|- ( A e. RR -> A < ( {FA} + 1 ) )"),
        ("q", "mpbird", "f t"),
    ],
)

ceilgt0 = thm(
    "ceilgt0", "Int.ceil__pos", MDEFS,
    "The ceiling of a real number is positive iff the number is positive.",
    f"|- ( A e. RR -> ( 0 < {CA} <-> 0 < A ) )",
    [
        ("z", "0z", ""),
        ("t", "ltceil", "", "|- ( ( A e. RR /\\ 0 e. ZZ ) -> "
         f"( 0 < {CA} <-> 0 < A ) )"),
        ("q", "mpan2", "z t"),
    ],
)

ceille0 = thm(
    "ceille0", "Int.ceil__nonpos", MDEFS,
    "The ceiling of a real number is nonpositive iff the number is "
    "nonpositive.",
    f"|- ( A e. RR -> ( {CA} <_ 0 <-> A <_ 0 ) )",
    [
        ("z", "0z", ""),
        ("t", "ceilleb", "", "|- ( ( A e. RR /\\ 0 e. ZZ ) -> "
         f"( {CA} <_ 0 <-> A <_ 0 ) )"),
        ("q", "mpan2", "z t"),
    ],
)

G0 = "( A e. RR /\\ 0 <_ A )"
ceilge0 = thm(
    "ceilge0", "Int.ceil__nonneg", MDEFS,
    "The ceiling of a nonnegative real number is nonnegative.",
    f"|- ( {G0} -> 0 <_ {CA} )",
    [
        ("a", "simpl", "", f"|- ( {G0} -> A e. RR )"),
        ("h", "simpr", "", f"|- ( {G0} -> 0 <_ A )"),
        ("z", "0red", "", f"|- ( {G0} -> 0 e. RR )"),
        ("c", "ceilcld", "a"),
        ("cr", "zred", "c"),
        ("g", "ceilged", "a"),
        ("q", "letrd", "z a cr h g"),
    ],
)

ceilp1 = thm(
    "ceilp1", "Int.ceil__add__one", MRING,
    "The ceiling of a real number plus one is the ceiling plus one.  "
    "Special case of ~ ceiladdz .",
    f"|- ( A e. RR -> ( |^ ` ( A + 1 ) ) = ( {CA} + 1 ) )",
    [
        ("o", "1z", ""),
        ("t", "ceiladdz", "", "|- ( ( A e. RR /\\ 1 e. ZZ ) -> "
         f"( |^ ` ( A + 1 ) ) = ( {CA} + 1 ) )"),
        ("q", "mpan2", "o t"),
    ],
)

CS = "( |^ ` ( A - N ) )"
ceilsubz = thm(
    "ceilsubz", "Int.ceil__sub__intCast", MRING,
    "Subtracting an integer commutes with the ceiling.  Compare "
    "~ ceiladdz .",
    f"|- ( {RZ} -> {CS} = ( {CA} - N ) )",
    [
        ("a", "simpl", "", f"|- ( {RZ} -> A e. RR )"),
        ("n", "simpr", "", f"|- ( {RZ} -> N e. ZZ )"),
        ("nr", "zred", "n"),
        ("s", "resubcld", "a nr"),
        ("ti", "ceiladdz", "", "|- ( ( ( A - N ) e. RR /\\ N e. ZZ ) -> "
         f"( |^ ` ( ( A - N ) + N ) ) = ( {CS} + N ) )"),
        ("t", "syl2anc", "s n ti"),
        ("ca", "recnd", "a"),
        ("cn", "zcnd", "n"),
        ("e", "npcand", "ca cn"),
        ("e2", "fveq2d", "e",
         f"|- ( {RZ} -> ( |^ ` ( ( A - N ) + N ) ) = {CA} )"),
        ("t3", "eqtr3d", "e2 t"),
        ("t4", "eqcomd", "t3"),
        ("za", "ceilcld", "a"),
        ("cca", "zcnd", "za"),
        ("zs", "ceilcld", "s"),
        ("ccs", "zcnd", "zs"),
        ("b", "subadd2d", "cca cn ccs"),
        ("t5", "mpbird", "t4 b"),
        ("q", "eqcomd", "t5"),
    ],
)

CB = "( |^ ` B )"
CAB = "( |^ ` ( A + B ) )"
S = f"( {CA} + {CB} )"
K = f"( ( {CA} - 1 ) + ( {CB} - 1 ) )"
M2 = f"( ( {S} - 1 ) - 1 )"
ceiladdlep1 = thm(
    "ceiladdlep1", "Int.ceil__add__ceil__le", MRING,
    "The sum of the ceilings of two real numbers is at most the ceiling "
    "of their sum plus one.  Compare ~ ceiladdle and ~ fladdm1le .",
    f"|- ( {RR2} -> {S} <_ ( {CAB} + 1 ) )",
    [
        ("a", "simpl", "", f"|- ( {RR2} -> A e. RR )"),
        ("b", "simpr", "", f"|- ( {RR2} -> B e. RR )"),
        ("za", "ceilcld", "a"),
        ("zb", "ceilcld", "b"),
        ("ra", "zred", "za"),
        ("rb", "zred", "zb"),
        ("o", "1red", "", f"|- ( {RR2} -> 1 e. RR )"),
        ("ra1", "resubcld", "ra o"),
        ("rb1", "resubcld", "rb o"),
        ("lai", "ceilm1lt", "", f"|- ( A e. RR -> ( {CA} - 1 ) < A )"),
        ("la", "syl", "a lai"),
        ("lbi", "ceilm1lt", "", f"|- ( B e. RR -> ( {CB} - 1 ) < B )"),
        ("lb", "syl", "b lbi"),
        ("l3", "lt2addd", "ra1 rb1 a b la lb"),
        ("zs", "zaddcld", "za zb"),
        ("cs", "zcnd", "zs"),
        ("c1", "1cnd", "", f"|- ( {RR2} -> 1 e. CC )"),
        ("e1", "subsub4d", "cs c1 c1"),
        ("cca", "zcnd", "za"),
        ("ccb", "zcnd", "zb"),
        ("e2", "addsub4d", "cca ccb c1 c1"),
        ("e3", "eqtrd", "e1 e2"),
        ("l4", "eqbrtrd", "e3 l3"),
        ("ab", "readdcld", "a b"),
        ("zs1i", "peano2zm", "", f"|- ( {S} e. ZZ -> ( {S} - 1 ) e. ZZ )"),
        ("zs1", "syl", "zs zs1i"),
        ("zs2i", "peano2zm", "",
         f"|- ( ( {S} - 1 ) e. ZZ -> {M2} e. ZZ )"),
        ("zs2", "syl", "zs1 zs2i"),
        ("t1i", "ltceil", "", f"|- ( ( ( A + B ) e. RR /\\ {M2} e. ZZ ) -> "
         f"( {M2} < {CAB} <-> {M2} < ( A + B ) ) )"),
        ("t1", "syl2anc", "ab zs2 t1i"),
        ("l5", "mpbird", "l4 t1"),
        ("zc", "ceilcld", "ab"),
        ("t2i", "zlem1lt", "", f"|- ( ( ( {S} - 1 ) e. ZZ /\\ {CAB} e. ZZ ) "
         f"-> ( ( {S} - 1 ) <_ {CAB} <-> {M2} < {CAB} ) )"),
        ("t2", "syl2anc", "zs1 zc t2i"),
        ("l6", "mpbird", "l5 t2"),
        ("rs", "zred", "zs"),
        ("rc", "zred", "zc"),
        ("t3", "lesubaddd", "rs o rc"),
        ("q", "mpbid", "l6 t3"),
    ],
)

ALL = [
    fllt0, flleneg1, flle0, flp1, m1ltfl, ceilgt0, ceille0, ceilge0, ceilp1,
    ceilsubz, ceiladdlep1,
]
