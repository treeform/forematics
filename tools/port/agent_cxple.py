"""Real powers ` ( A ^c B ) ` of a nonnegative real compared with 1."""
AUTHOR = "opus"
MPOW = "Mathlib.Analysis.SpecialFunctions.Pow.Real"


def thm(label, lean, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=MPOW, text=text, hyps=[],
        concl=concl, steps=steps,
    )


def zero(ctx):
    """Steps rewriting ` ( A ^c 0 ) ` to 1 in context ` ctx ` ."""
    return [
        ("a", "simpll", "", f"|- ( {ctx} -> A e. RR )"),
        ("ac", "recnd", "a"),
        ("e", "cxp0", "", "|- ( A e. CC -> ( A ^c 0 ) = 1 )"),
        ("s10", "syl", "ac e"),
    ]


def one(bstep):
    """Steps rewriting ` ( 1 ^c B ) ` to 1, given ` B e. RR ` in ` bstep ` ."""
    return [
        ("bc", "recnd", bstep),
        ("e", "1cxp", "", "|- ( B e. CC -> ( 1 ^c B ) = 1 )"),
        ("s10", "syl", "bc e"),
    ]


C1 = "( ( A e. RR /\\ 1 < A ) /\\ B e. RR+ )"
cxpgt1 = thm(
    "cxpgt1", "Real.one__lt__rpow",
    "A real greater than 1 raised to a positive real power is greater than "
    "1.  Compare ~ cxplt .",
    f"|- ( {C1} -> 1 < ( A ^c B ) )",
    [
        ("s1", "simpl", "", f"|- ( {C1} -> ( A e. RR /\\ 1 < A ) )"),
        ("s2", "simpr", "", f"|- ( {C1} -> B e. RR+ )"),
        ("s3", "rpred", "s2"),
        ("s4", "0red", "", f"|- ( {C1} -> 0 e. RR )"),
        ("s5", "jca", "s4 s3"),
        ("s6", "cxplt", "", "|- ( ( ( A e. RR /\\ 1 < A ) /\\ "
         "( 0 e. RR /\\ B e. RR ) ) -> "
         "( 0 < B <-> ( A ^c 0 ) < ( A ^c B ) ) )"),
        ("s7", "syl2anc", "s1 s5 s6"),
        ("s8", "rpgt0d", "s2"),
        ("s9", "mpbid", "s8 s7"),
    ] + zero(C1) + [
        ("r", "eqbrtrrd", "s10 s9"),
    ],
)

C2 = "( ( A e. RR /\\ 1 <_ A ) /\\ ( B e. RR /\\ 0 <_ B ) )"
cxpge1 = thm(
    "cxpge1", "Real.one__le__rpow",
    "A real at least 1 raised to a nonnegative real power is at least 1.  "
    "Compare ~ cxplea .",
    f"|- ( {C2} -> 1 <_ ( A ^c B ) )",
    [
        ("s1", "simpl", "", f"|- ( {C2} -> ( A e. RR /\\ 1 <_ A ) )"),
        ("b", "simprl", "", f"|- ( {C2} -> B e. RR )"),
        ("b0", "simprr", "", f"|- ( {C2} -> 0 <_ B )"),
        ("z", "0red", "", f"|- ( {C2} -> 0 e. RR )"),
        ("s5", "jca", "z b"),
        ("s6", "cxplea", "", "|- ( ( ( A e. RR /\\ 1 <_ A ) /\\ "
         "( 0 e. RR /\\ B e. RR ) /\\ 0 <_ B ) -> "
         "( A ^c 0 ) <_ ( A ^c B ) )"),
        ("s9", "syl3anc", "s1 s5 b0 s6"),
    ] + zero(C2) + [
        ("r", "eqbrtrrd", "s10 s9"),
    ],
)

C3 = "( ( A e. RR /\\ 0 <_ A /\\ A < 1 ) /\\ B e. RR+ )"
cxplt1 = thm(
    "cxplt1", "Real.rpow__lt__one",
    "A nonnegative real less than 1 raised to a positive real power is less "
    "than 1.  Compare ~ cxplt2 .",
    f"|- ( {C3} -> ( A ^c B ) < 1 )",
    [
        ("a", "simpl1", "", f"|- ( {C3} -> A e. RR )"),
        ("a0", "simpl2", "", f"|- ( {C3} -> 0 <_ A )"),
        ("a1", "simpl3", "", f"|- ( {C3} -> A < 1 )"),
        ("b", "simpr", "", f"|- ( {C3} -> B e. RR+ )"),
        ("s1", "jca", "a a0"),
        ("o", "1red", "", f"|- ( {C3} -> 1 e. RR )"),
        ("p", "0le1", ""),
        ("o0", "a1i", "p", f"|- ( {C3} -> 0 <_ 1 )"),
        ("s2", "jca", "o o0"),
        ("s3", "cxplt2", "", "|- ( ( ( A e. RR /\\ 0 <_ A ) /\\ "
         "( 1 e. RR /\\ 0 <_ 1 ) /\\ B e. RR+ ) -> "
         "( A < 1 <-> ( A ^c B ) < ( 1 ^c B ) ) )"),
        ("s4", "syl3anc", "s1 s2 b s3"),
        ("s5", "mpbid", "a1 s4"),
        ("br", "rpred", "b"),
    ] + one("br") + [
        ("r", "breqtrd", "s5 s10"),
    ],
)

C4 = "( ( A e. RR /\\ 0 <_ A /\\ A <_ 1 ) /\\ ( B e. RR /\\ 0 <_ B ) )"
cxple1 = thm(
    "cxple1", "Real.rpow__le__one",
    "A nonnegative real at most 1 raised to a nonnegative real power is at "
    "most 1.  Compare ~ cxple2a .",
    f"|- ( {C4} -> ( A ^c B ) <_ 1 )",
    [
        ("a", "simpl1", "", f"|- ( {C4} -> A e. RR )"),
        ("a0", "simpl2", "", f"|- ( {C4} -> 0 <_ A )"),
        ("a1", "simpl3", "", f"|- ( {C4} -> A <_ 1 )"),
        ("b", "simprl", "", f"|- ( {C4} -> B e. RR )"),
        ("b0", "simprr", "", f"|- ( {C4} -> 0 <_ B )"),
        ("o", "1red", "", f"|- ( {C4} -> 1 e. RR )"),
        ("s1", "3jca", "a o b"),
        ("s2", "jca", "a0 b0"),
        ("s3", "cxple2a", "", "|- ( ( ( A e. RR /\\ 1 e. RR /\\ B e. RR ) "
         "/\\ ( 0 <_ A /\\ 0 <_ B ) /\\ A <_ 1 ) -> "
         "( A ^c B ) <_ ( 1 ^c B ) )"),
        ("s5", "syl3anc", "s1 s2 a1 s3"),
    ] + one("b") + [
        ("r", "breqtrd", "s5 s10"),
    ],
)

ALL = [cxpgt1, cxpge1, cxplt1, cxple1]
