"""The squared absolute value ` ( ( abs ` A ) ^ 2 ) ` (Mathlib's normSq)
compared with 0 and 1, the conjugate of ` -u _i ` , and distances
` ( abs ` ( A - B ) ) ` between numbers sharing a real or imaginary part."""
AUTHOR = "opus"
MB = "Mathlib.Basic.Complex.Basic"
MN = "Mathlib.Analysis.Complex.Norm"
CA = "|- ( A e. CC -> A e. CC )"
S = "( ( abs ` A ) ^ 2 )"


def thm(label, lean, module, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


abssqeq0 = thm(
    "abssqeq0", "Complex.normSq__eq__zero", MB,
    "The squared absolute value of a complex number is 0 iff the number is "
    "0.  Compare ~ abs00 .",
    f"|- ( A e. CC -> ( {S} = 0 <-> A = 0 ) )",
    [
        ("a", "id", "", CA),
        ("b", "abscld", "a"),
        ("bc", "recnd", "b"),
        ("s1", "sqeq0", "", "|- ( ( abs ` A ) e. CC -> "
         f"( {S} = 0 <-> ( abs ` A ) = 0 ) )"),
        ("s2", "syl", "bc s1"),
        ("s3", "abs00", "", "|- ( A e. CC -> ( ( abs ` A ) = 0 <-> "
         "A = 0 ) )"),
        ("r", "bitrd", "s2 s3"),
    ],
)


def cmpsq(label, lean, text, num, rel, lem, sqv):
    """Compares ` ( ( abs ` A ) ^ 2 ) ` with ` num ` through ` lem ` ."""
    rhs = "A =/= 0" if num == "0" else f"{num} {rel} ( abs ` A )"
    steps = [
        ("a", "id", "", CA),
        ("b", "abscld", "a"),
        ("b0", "absge0d", "a"),
        ("n", f"{num}red", "", f"|- ( A e. CC -> {num} e. RR )"),
        ("n0p", f"0le{num}", ""),
        ("n0", "a1i", "n0p", f"|- ( A e. CC -> 0 <_ {num} )"),
        ("s1", lem, "n b n0 b0"),
        ("q", sqv, ""),
        ("s2", "breq1i", "q", f"|- ( ( {num} ^ 2 ) {rel} {S} <-> "
         f"{num} {rel} {S} )"),
        ("s3", "bitrdi", "s1 s2"),
    ]
    if num == "0":
        steps += [
            ("g", "absgt0", "", "|- ( A e. CC -> ( A =/= 0 <-> "
             "0 < ( abs ` A ) ) )"),
            ("r", "bitr2d", "g s3"),
        ]
    else:
        steps += [("r", "bicomd", "s3")]
    return thm(label, lean, MB if num == "0" else MN, text,
               f"|- ( A e. CC -> ( {num} {rel} {S} <-> {rhs} ) )", steps)


abssqgt0 = cmpsq(
    "abssqgt0", "Complex.normSq__pos",
    "The squared absolute value of a complex number is positive iff the "
    "number is nonzero.  Compare ~ absgt0 .",
    "0", "<", "lt2sqd", "sq0",
)

abssqgt1 = cmpsq(
    "abssqgt1", "Complex.one__lt__normSq__iff",
    "The squared absolute value of a complex number is greater than 1 iff "
    "the absolute value is.  Compare ~ sqabsgt1d .",
    "1", "<", "lt2sqd", "sq1",
)

abssqge1 = cmpsq(
    "abssqge1", "Complex.one__le__normSq__iff",
    "The squared absolute value of a complex number is at least 1 iff the "
    "absolute value is.  Compare ~ sqabsge1d .",
    "1", "<_", "le2sqd", "sq1",
)

regt1ne0 = thm(
    "regt1ne0", "Complex.ne__zero__of__one__lt__re", MN,
    "A complex number whose real part is greater than 1 is nonzero.  "
    "Compare ~ regt0ne0 .",
    "|- ( 1 < ( Re ` A ) -> A =/= 0 )",
    [
        ("e1", "fveq2", "", "|- ( A = 0 -> ( Re ` A ) = ( Re ` 0 ) )"),
        ("e2", "re0", ""),
        ("e3", "eqtrdi", "e1 e2"),
        ("e4", "breq2d", "e3",
         "|- ( A = 0 -> ( 1 < ( Re ` A ) <-> 1 < 0 ) )"),
        ("z", "0re", ""),
        ("o", "1re", ""),
        ("n1", "ltnsymi", "z o", "|- ( 0 < 1 -> -. 1 < 0 )"),
        ("p", "0lt1", ""),
        ("n2", "ax-mp", "p n1"),
        ("e5", "mtbiri", "n2 e4"),
        ("r", "necon2ai", "e5"),
    ],
)

cjmi = thm(
    "cjmi", "Complex.conj__neg__I", MB,
    "The complex conjugate of ` -u _i ` is ` _i ` .  Compare ~ cji .",
    "|- ( * ` -u _i ) = _i",
    [
        ("i", "ax-icn", ""),
        ("s1", "cjnegi", "i"),
        ("s2", "cji", ""),
        ("s3", "negeqi", "s2"),
        ("s4", "negnegi", "i"),
        ("r", "3eqtri", "s1 s3 s4"),
    ],
)

C1 = "( A e. CC /\\ ( abs ` A ) = 1 )"
abssub1sq = thm(
    "abssub1sq", "Complex.norm__sub__one__sq__eq__of__norm__eq__one", MN,
    "For a complex number of absolute value 1, the squared distance to 1 is "
    "twice 1 minus its real part.  Compare ~ sqabssub .",
    f"|- ( {C1} -> ( ( abs ` ( A - 1 ) ) ^ 2 ) = "
    "( 2 x. ( 1 - ( Re ` A ) ) ) )",
    [
        ("a", "simpl", "", f"|- ( {C1} -> A e. CC )"),
        ("h", "simpr", "", f"|- ( {C1} -> ( abs ` A ) = 1 )"),
        ("o", "1cnd", "", f"|- ( {C1} -> 1 e. CC )"),
        ("s0", "sqabssub", "", "|- ( ( A e. CC /\\ 1 e. CC ) -> "
         "( ( abs ` ( A - 1 ) ) ^ 2 ) = ( ( ( ( abs ` A ) ^ 2 ) + "
         "( ( abs ` 1 ) ^ 2 ) ) - ( 2 x. ( Re ` ( A x. ( * ` 1 ) ) ) ) ) )"),
        ("s1", "syl2anc", "a o s0"),
        ("e1", "oveq1d", "h", f"|- ( {C1} -> {S} = ( 1 ^ 2 ) )"),
        ("q", "sq1", ""),
        ("e2", "eqtrdi", "e1 q"),
        ("f1", "abs1", ""),
        ("f2", "oveq1i", "f1",
         "|- ( ( abs ` 1 ) ^ 2 ) = ( 1 ^ 2 )"),
        ("f3", "eqtri", "f2 q"),
        ("f4", "a1i", "f3", f"|- ( {C1} -> ( ( abs ` 1 ) ^ 2 ) = 1 )"),
        ("e3", "oveq12d", "e2 f4", f"|- ( {C1} -> ( {S} + "
         "( ( abs ` 1 ) ^ 2 ) ) = ( 1 + 1 ) )"),
        ("t", "1p1e2", ""),
        ("e4", "eqtrdi", "e3 t"),
        ("g1", "1re", ""),
        ("g2", "cjre", "", "|- ( 1 e. RR -> ( * ` 1 ) = 1 )"),
        ("g3", "ax-mp", "g1 g2"),
        ("g4", "oveq2i", "g3",
         "|- ( A x. ( * ` 1 ) ) = ( A x. 1 )"),
        ("g5", "a1i", "g4",
         f"|- ( {C1} -> ( A x. ( * ` 1 ) ) = ( A x. 1 ) )"),
        ("g6", "mulridd", "a"),
        ("g7", "eqtrd", "g5 g6"),
        ("g8", "fveq2d", "g7", f"|- ( {C1} -> ( Re ` ( A x. ( * ` 1 ) ) ) "
         "= ( Re ` A ) )"),
        ("g9", "oveq2d", "g8", f"|- ( {C1} -> ( 2 x. ( Re ` ( A x. "
         "( * ` 1 ) ) ) ) = ( 2 x. ( Re ` A ) ) )"),
        ("e5", "oveq12d", "e4 g9", f"|- ( {C1} -> ( ( {S} + "
         "( ( abs ` 1 ) ^ 2 ) ) - ( 2 x. ( Re ` ( A x. ( * ` 1 ) ) ) ) ) = "
         "( 2 - ( 2 x. ( Re ` A ) ) ) )"),
        ("e6", "eqtrd", "s1 e5"),
        ("w", "2cnd", "", f"|- ( {C1} -> 2 e. CC )"),
        ("ra", "recld", "a"),
        ("rc", "recnd", "ra"),
        ("d1", "subdid", "w o rc"),
        ("d2", "mulridd", "w"),
        ("d3", "oveq1d", "d2", f"|- ( {C1} -> ( ( 2 x. 1 ) - "
         "( 2 x. ( Re ` A ) ) ) = ( 2 - ( 2 x. ( Re ` A ) ) ) )"),
        ("d4", "eqtrd", "d1 d3"),
        ("r", "eqtr4d", "e6 d4"),
    ],
)


abscjsub = thm(
    "abscjsub", "Complex.dist__conj__self", MN,
    "The distance between a complex number and its conjugate is twice the "
    "absolute value of its imaginary part.  Compare ~ subcj .",
    "|- ( A e. CC -> ( abs ` ( ( * ` A ) - A ) ) = "
    "( 2 x. ( abs ` ( Im ` A ) ) ) )",
    [
        ("a", "id", "", CA),
        ("c", "cjcld", "a"),
        ("s2", "abssubd", "c a"),
        ("s3", "subcj", "", "|- ( A e. CC -> ( A - ( * ` A ) ) = "
         "( ( 2 x. ( Im ` A ) ) x. _i ) )"),
        ("s4", "fveq2d", "s3", "|- ( A e. CC -> ( abs ` ( A - ( * ` A ) ) )"
         " = ( abs ` ( ( 2 x. ( Im ` A ) ) x. _i ) ) )"),
        ("w", "2cnd", "", "|- ( A e. CC -> 2 e. CC )"),
        ("im", "imcld", "a"),
        ("ic", "recnd", "im"),
        ("p", "mulcld", "w ic"),
        ("ip", "ax-icn", ""),
        ("i", "a1i", "ip", "|- ( A e. CC -> _i e. CC )"),
        ("s5", "absmuld", "p i"),
        ("t1", "absi", ""),
        ("t2", "a1i", "t1", "|- ( A e. CC -> ( abs ` _i ) = 1 )"),
        ("s6", "oveq2d", "t2", "|- ( A e. CC -> ( ( abs ` ( 2 x. "
         "( Im ` A ) ) ) x. ( abs ` _i ) ) = ( ( abs ` ( 2 x. ( Im ` A ) ) )"
         " x. 1 ) )"),
        ("pa", "abscld", "p"),
        ("pac", "recnd", "pa"),
        ("s7", "mulridd", "pac"),
        ("s8", "absmuld", "w ic"),
        ("u1", "2re", ""),
        ("u2", "0le2", ""),
        ("u3", "absidi", "u1", "|- ( 0 <_ 2 -> ( abs ` 2 ) = 2 )"),
        ("u4", "ax-mp", "u2 u3"),
        ("u5", "a1i", "u4", "|- ( A e. CC -> ( abs ` 2 ) = 2 )"),
        ("s9", "oveq1d", "u5", "|- ( A e. CC -> ( ( abs ` 2 ) x. "
         "( abs ` ( Im ` A ) ) ) = ( 2 x. ( abs ` ( Im ` A ) ) ) )"),
        ("f1", "eqtrd", "s2 s4"),
        ("f2", "3eqtrd", "f1 s5 s6"),
        ("f3", "3eqtrd", "f2 s7 s8"),
        ("r", "eqtrd", "f3 s9"),
    ],
)


def sameparts(label, lean, p, text):
    """Distance of two numbers with the same ` p ` part is the distance of
    their other parts."""
    q = "Im" if p == "Re" else "Re"
    ctx = f"( A e. CC /\\ B e. CC /\\ ( {p} ` A ) = ( {p} ` B ) )"
    eqlem = "absimeq" if p == "Re" else "absreeq"
    pc, qc = ("recld", "imcld") if p == "Re" else ("imcld", "recld")
    psub, qsub = ("resubd", "imsubd") if p == "Re" else ("imsubd", "resubd")
    return thm(
        label, lean, MN, text,
        f"|- ( {ctx} -> ( abs ` ( A - B ) ) = "
        f"( abs ` ( ( {q} ` A ) - ( {q} ` B ) ) ) )",
        [
            ("a", "simp1", "", f"|- ( {ctx} -> A e. CC )"),
            ("b", "simp2", "", f"|- ( {ctx} -> B e. CC )"),
            ("h", "simp3", "", f"|- ( {ctx} -> ( {p} ` A ) = ( {p} ` B ) )"),
            ("d", "subcld", "a b"),
            ("pa", pc, "a"),
            ("pac", "recnd", "pa"),
            ("e1", psub, "a b"),
            ("e2", "subeq0bd", "pac h"),
            ("e3", "eqtrd", "e1 e2"),
            ("l", eqlem, "", f"|- ( ( A - B ) e. CC -> ( ( abs ` ( {q} ` "
             f"( A - B ) ) ) = ( abs ` ( A - B ) ) <-> ( {p} ` ( A - B ) ) "
             "= 0 ) )"),
            ("l2", "syl", "d l"),
            ("l3", "mpbird", "e3 l2"),
            ("e4", qsub, "a b"),
            ("e5", "fveq2d", "e4", f"|- ( {ctx} -> ( abs ` ( {q} ` ( A - B )"
             f" ) ) = ( abs ` ( ( {q} ` A ) - ( {q} ` B ) ) ) )"),
            ("r", "eqtr3d", "l3 e5"),
        ],
    )


abssubreeq = sameparts(
    "abssubreeq", "Complex.dist__of__re__eq", "Re",
    "The distance between two complex numbers with the same real part is "
    "the distance between their imaginary parts.  Compare ~ absimeq .",
)

abssubimeq = sameparts(
    "abssubimeq", "Complex.dist__of__im__eq", "Im",
    "The distance between two complex numbers with the same imaginary part "
    "is the distance between their real parts.  Compare ~ abssubreeq .",
)

ALL = [abssqeq0, abssqgt0, abssqgt1, abssqge1, regt1ne0, cjmi, abssub1sq,
       abscjsub, abssubreeq, abssubimeq]
