"""More lower bounds for the real exponential: ` ( 2 x. A ) ` , a rescaled
form of ~ efge1p and the exponential of an absolute value."""
AUTHOR = "opus"
MEXP = "Mathlib.Analysis.Complex.Exponential"
MLOG = "Mathlib.Analysis.SpecialFunctions.Log.Basic"


def thm(label, lean, text, hyps, concl, steps, module=MEXP):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


P = "( A e. RR /\\ 0 <_ A )"
N = "( A e. RR /\\ A < 0 )"
T = "( 2 x. A ) <_ ( exp ` A )"

twomulleef = thm(
    "2mulleef", "Real.two__mul__le__exp",
    "The exponential of a real is at least twice the real.  For a "
    "nonnegative real this is ~ emulleef , with ` 2 <_ _e ` from ~ efge1p at 1.",
    [],
    f"|- ( A e. RR -> {T} )",
    [
        # Case 0 <_ A : ( 2 x. A ) <_ ( _e x. A ) <_ ( exp ` A ) .
        ("p1", "simpl", "", f"|- ( {P} -> A e. RR )"),
        ("p2", "simpr", "", f"|- ( {P} -> 0 <_ A )"),
        ("p3", "2re", ""),
        ("p4", "a1i", "p3", f"|- ( {P} -> 2 e. RR )"),
        ("p5", "ere", ""),
        ("p6", "a1i", "p5", f"|- ( {P} -> _e e. RR )"),
        ("p7a", "1re", ""),
        ("p7b", "efge1p", "",
         "|- ( 1 e. RR -> ( 1 + 1 ) <_ ( exp ` 1 ) )"),
        ("p7c", "ax-mp", "p7a p7b"),
        ("p7d", "1p1e2", ""),
        ("p7e", "df-e", ""),
        ("p7f", "eqcomi", "p7e"),
        ("p7g", "breq12i", "p7d p7f",
         "|- ( ( 1 + 1 ) <_ ( exp ` 1 ) <-> 2 <_ _e )"),
        ("p8", "mpbi", "p7c p7g"),
        ("p9", "a1i", "p8", f"|- ( {P} -> 2 <_ _e )"),
        ("p10", "lemul1ad", "p4 p6 p1 p2 p9"),
        ("pe", "emulleef", "",
         "|- ( A e. RR -> ( _e x. A ) <_ ( exp ` A ) )"),
        ("p11", "syl", "p1 pe"),
        ("p12", "remulcld", "p4 p1"),
        ("p13", "remulcld", "p6 p1"),
        ("p14", "reefcld", "p1"),
        ("p15", "letrd", "p12 p13 p14 p10 p11"),
        # Case A < 0 : ( 2 x. A ) < 0 < ( exp ` A ) .
        ("n1", "simpl", "", f"|- ( {N} -> A e. RR )"),
        ("n2", "simpr", "", f"|- ( {N} -> A < 0 )"),
        ("n3", "0red", "", f"|- ( {N} -> 0 e. RR )"),
        ("n4", "2rp", ""),
        ("n5", "a1i", "n4", f"|- ( {N} -> 2 e. RR+ )"),
        ("n6", "ltmul2d", "n1 n3 n5"),
        ("n7", "mpbid", "n2 n6"),
        ("n8", "2t0e0", ""),
        ("n9", "breqtrdi", "n7 n8"),
        ("ne", "efgt0", "", "|- ( A e. RR -> 0 < ( exp ` A ) )"),
        ("n10", "syl", "n1 ne"),
        ("n11", "2re", ""),
        ("n12", "a1i", "n11", f"|- ( {N} -> 2 e. RR )"),
        ("n13", "remulcld", "n12 n1"),
        ("n14", "reefcld", "n1"),
        ("n15", "lttrd", "n13 n3 n14 n9 n10"),
        ("n16", "ltled", "n13 n14 n15"),
        # Join the cases.
        ("t1", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("t2", "0red", "", "|- ( A e. RR -> 0 e. RR )"),
        ("tt", "lelttric", "", "|- ( ( 0 e. RR /\\ A e. RR ) -> "
         "( 0 <_ A \\/ A < 0 ) )"),
        ("t3", "syl2anc", "t2 t1 tt"),
        ("r", "mpjaodan", "p15 n16 t3"),
    ],
    module=MLOG,
)

C = "( A e. RR /\\ C e. RR+ )"
leefdiv = thm(
    "leefdiv", "Real.le__inv__mul__exp",
    "A real is at most the exponential of ` ( C x. A ) ` divided by ` C ` "
    "for any positive ` C ` .  This is ~ efge1p at ` ( C x. A ) ` .  "
    "Mathlib writes the quotient as a product with the inverse.",
    [],
    f"|- ( {C} -> A <_ ( ( exp ` ( C x. A ) ) / C ) )",
    [
        ("a", "simpl", "", f"|- ( {C} -> A e. RR )"),
        ("c", "simpr", "", f"|- ( {C} -> C e. RR+ )"),
        ("cr", "rpred", "c"),
        ("ca", "remulcld", "cr a"),
        ("e", "efge1p", "", "|- ( ( C x. A ) e. RR -> "
         "( 1 + ( C x. A ) ) <_ ( exp ` ( C x. A ) ) )"),
        ("s1", "syl", "ca e"),
        ("o", "1red", "", f"|- ( {C} -> 1 e. RR )"),
        ("s2", "readdcld", "o ca"),
        ("s3", "reefcld", "ca"),
        ("s4", "0le1", ""),
        ("s5", "a1i", "s4", f"|- ( {C} -> 0 <_ 1 )"),
        ("s6", "addge02d", "ca o"),
        ("s7", "mpbid", "s5 s6"),
        ("s8", "letrd", "ca s2 s3 s7 s1"),
        ("s9", "lemuldiv2d", "a s3 c"),
        ("r", "mpbid", "s8 s9"),
    ],
)

E1 = "( exp ` A )"
E2 = "( exp ` -u A )"
S = f"( {E1} + {E2} )"
CA = "( A e. RR /\\ ( abs ` A ) = A )"
CB = "( A e. RR /\\ ( abs ` A ) = -u A )"
efabsle = thm(
    "efabsle", "Real.exp__abs__le",
    "The exponential of the absolute value of a real is at most the sum of "
    "the exponentials of the real and of its negative.",
    [],
    f"|- ( A e. RR -> ( exp ` ( abs ` A ) ) <_ {S} )",
    [
        ("a", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("na", "renegcld", "a"),
        ("ea", "reefcld", "a"),
        ("ena", "reefcld", "na"),
        ("z", "0red", "", "|- ( A e. RR -> 0 e. RR )"),
        ("g", "efgt0", "", f"|- ( A e. RR -> 0 < {E1} )"),
        ("g1", "ltled", "z ea g"),
        ("gn", "efgt0", "", f"|- ( -u A e. RR -> 0 < {E2} )"),
        ("gn1", "syl", "na gn"),
        ("gn2", "ltled", "z ena gn1"),
        ("s1", "addge01d", "ea ena"),
        ("s2", "mpbid", "gn2 s1"),
        ("s3", "addge02d", "ena ea"),
        ("s4", "mpbid", "g1 s3"),
        # Case ( abs ` A ) = A .
        ("c1", "simpr", "", f"|- ( {CA} -> ( abs ` A ) = A )"),
        ("c2", "fveq2d", "c1",
         f"|- ( {CA} -> ( exp ` ( abs ` A ) ) = {E1} )"),
        ("c3", "adantr", "s2", f"|- ( {CA} -> {E1} <_ {S} )"),
        ("c4", "eqbrtrd", "c2 c3"),
        # Case ( abs ` A ) = -u A .
        ("d1", "simpr", "", f"|- ( {CB} -> ( abs ` A ) = -u A )"),
        ("d2", "fveq2d", "d1",
         f"|- ( {CB} -> ( exp ` ( abs ` A ) ) = {E2} )"),
        ("d3", "adantr", "s4", f"|- ( {CB} -> {E2} <_ {S} )"),
        ("d4", "eqbrtrd", "d2 d3"),
        ("o", "absor", "", "|- ( A e. RR -> ( ( abs ` A ) = A \\/ "
         "( abs ` A ) = -u A ) )"),
        ("r", "mpjaodan", "c4 d4 o"),
    ],
)

ALL = [twomulleef, leefdiv, efabsle]
