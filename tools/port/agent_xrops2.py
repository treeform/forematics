"""Extended reals: more sums with infinity, moving a real term across a
strict inequality, and products with infinity of negative factors."""
AUTHOR = "opus"
MOPS = "Mathlib.Data.EReal.Operations"

P3 = "( A e. RR* /\\ B e. RR /\\ C e. RR* )"
MN = "( A e. RR* /\\ A < 0 )"


def thm(label, lean, text, concl, steps):
    """Packs one closed theorem."""
    return dict(
        label=label, lean=lean, module=MOPS, text=text, hyps=[],
        concl=concl, steps=steps,
    )


def mem3():
    """Returns the membership steps of the antecedent ` P3 `."""
    return [
        ("a", "simp1", "", f"|- ( {P3} -> A e. RR* )"),
        ("b", "simp2", "", f"|- ( {P3} -> B e. RR )"),
        ("c", "simp3", "", f"|- ( {P3} -> C e. RR* )"),
        ("bx", "rexrd", "b"),
        ("nb", "xnegcld", "bx"),
        ("cb", "xaddcld", "c nb"),
    ]


xaddpnf2b = thm(
    "xaddpnf2b", "EReal.top__add__iff__ne__bot",
    "Adding an extended real to plus infinity gives plus infinity iff the "
    "extended real is not minus infinity.  Biconditional form of "
    "~ xaddpnf2 .  Compare ~ xaddpnf1b .",
    "|- ( A e. RR* -> ( ( +oo +e A ) = +oo <-> A =/= -oo ) )",
    [
        ("a", "id", "", "|- ( A e. RR* -> A e. RR* )"),
        ("p0", "pnfxr", ""),
        ("p", "a1i", "p0", "|- ( A e. RR* -> +oo e. RR* )"),
        ("c0", "xaddcom", "",
         "|- ( ( +oo e. RR* /\\ A e. RR* ) -> "
         "( +oo +e A ) = ( A +e +oo ) )"),
        ("c", "syl2anc", "p a c0"),
        ("e", "eqeq1d", "c",
         "|- ( A e. RR* -> ( ( +oo +e A ) = +oo <-> "
         "( A +e +oo ) = +oo ) )"),
        ("f", "xaddpnf1b", "",
         "|- ( A e. RR* -> ( ( A +e +oo ) = +oo <-> A =/= -oo ) )"),
        ("r", "bitrd", "e f"),
    ],
)

xltaddsub = thm(
    "xltaddsub", "EReal.lt__sub__iff__add__lt",
    "Move a real term across a strict inequality of extended reals.  "
    "Mathlib also allows some infinite terms, but since "
    "` ( -oo +e +oo ) = 0 ` here the term is required to be real.  Compare "
    "~ xleaddsub and ~ ltaddsub .",
    f"|- ( {P3} -> ( A < ( C +e -e B ) <-> ( A +e B ) < C ) )",
    mem3() + [
        ("t1", "xltadd1", "",
         "|- ( ( A e. RR* /\\ ( C +e -e B ) e. RR* /\\ B e. RR ) -> "
         "( A < ( C +e -e B ) <-> ( A +e B ) < "
         "( ( C +e -e B ) +e B ) ) )"),
        ("t2", "syl3anc", "a cb b t1"),
        ("t3", "xnpcan", "",
         "|- ( ( C e. RR* /\\ B e. RR ) -> ( ( C +e -e B ) +e B ) = C )"),
        ("t4", "syl2anc", "c b t3"),
        ("t5", "breq2d", "t4",
         f"|- ( {P3} -> ( ( A +e B ) < ( ( C +e -e B ) +e B ) <-> "
         "( A +e B ) < C ) )"),
        ("t6", "bitrd", "t2 t5"),
    ],
)

xsubltadd = thm(
    "xsubltadd", "EReal.sub__lt__iff",
    "Move a real term across a strict inequality of extended reals.  "
    "Mathlib also allows some infinite terms, but since "
    "` ( -oo +e +oo ) = 0 ` here the term is required to be real.  Compare "
    "~ xltaddsub .",
    f"|- ( {P3} -> ( ( C +e -e B ) < A <-> C < ( A +e B ) ) )",
    mem3() + [
        ("t1", "xltadd1", "",
         "|- ( ( ( C +e -e B ) e. RR* /\\ A e. RR* /\\ B e. RR ) -> "
         "( ( C +e -e B ) < A <-> ( ( C +e -e B ) +e B ) < "
         "( A +e B ) ) )"),
        ("t2", "syl3anc", "cb a b t1"),
        ("t3", "xnpcan", "",
         "|- ( ( C e. RR* /\\ B e. RR ) -> ( ( C +e -e B ) +e B ) = C )"),
        ("t4", "syl2anc", "c b t3"),
        ("t5", "breq1d", "t4",
         f"|- ( {P3} -> ( ( ( C +e -e B ) +e B ) < ( A +e B ) <-> "
         "C < ( A +e B ) ) )"),
        ("t6", "bitrd", "t2 t5"),
    ],
)

XB = "( A e. RR* /\\ B e. RR )"
xpncan2 = thm(
    "xpncan2", "EReal.add__sub__cancel__left",
    "Extended real addition of a real followed by its subtraction.  "
    "Compare ~ xpncan and ~ pncan2 .",
    f"|- ( {XB} -> ( ( B +e A ) +e -e B ) = A )",
    [
        ("a", "simpl", "", f"|- ( {XB} -> A e. RR* )"),
        ("b", "simpr", "", f"|- ( {XB} -> B e. RR )"),
        ("bx", "rexrd", "b"),
        ("c0", "xaddcom", "",
         "|- ( ( B e. RR* /\\ A e. RR* ) -> ( B +e A ) = ( A +e B ) )"),
        ("c", "syl2anc", "bx a c0"),
        ("d", "oveq1d", "c",
         f"|- ( {XB} -> ( ( B +e A ) +e -e B ) = "
         "( ( A +e B ) +e -e B ) )"),
        ("e0", "xpncan", "",
         f"|- ( {XB} -> ( ( A +e B ) +e -e B ) = A )"),
        ("r", "eqtrd", "d e0"),
    ],
)


def mulneg(label, lean, text, inf, val, ref):
    """Returns ` ( inf *e A ) = val ` for a negative ` A ` from ` ref `."""
    return thm(
        label, lean, text,
        f"|- ( {MN} -> ( {inf} *e A ) = {val} )",
        [
            ("a", "simpl", "", f"|- ( {MN} -> A e. RR* )"),
            ("p0", "pnfxr" if inf == "+oo" else "mnfxr", ""),
            ("p", "a1i", "p0", f"|- ( {MN} -> {inf} e. RR* )"),
            ("c0", "xmulcom", "",
             f"|- ( ( {inf} e. RR* /\\ A e. RR* ) -> "
             f"( {inf} *e A ) = ( A *e {inf} ) )"),
            ("c", "syl2anc", "p a c0"),
            ("e", ref, "", f"|- ( {MN} -> ( A *e {inf} ) = {val} )"),
            ("r", "eqtrd", "c e"),
        ],
    )


xmulpnf2n = mulneg(
    "xmulpnf2n", "EReal.top__mul__of__neg",
    "Multiplication of plus infinity by a negative extended real.  Compare "
    "~ xmulpnf1n and ~ xmulpnf2 .",
    "+oo", "-oo", "xmulpnf1n",
)

xmulmnf2n = mulneg(
    "xmulmnf2n", "EReal.bot__mul__of__neg",
    "Multiplication of minus infinity by a negative extended real.  Compare "
    "~ xmulmnf1n and ~ xmulmnf2 .",
    "-oo", "+oo", "xmulmnf1n",
)

ALL = [xaddpnf2b, xltaddsub, xsubltadd, xpncan2, xmulpnf2n, xmulmnf2n]
