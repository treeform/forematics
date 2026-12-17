"""Real powers ` ( A ^c B ) ` for a base at most 1, and comparisons of a
power with 1 as biconditionals."""
AUTHOR = "opus"
MPOW = "Mathlib.Analysis.SpecialFunctions.Pow.Real"


def thm(label, lean, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=MPOW, text=text, hyps=[],
        concl=concl, steps=steps,
    )


X = ("( ( A e. RR+ /\\ A <_ 1 ) /\\ ( B e. RR /\\ C e. RR ) /\\ "
     "B <_ C )")
G = "( A ^c C ) <_ ( A ^c B )"
cxple3a = thm(
    "cxple3a", "Real.rpow__le__rpow__of__exponent__ge",
    "A positive real at most 1 raised to a larger exponent is at most its "
    "power to a smaller exponent.  Compare ~ cxplea and ~ cxple3 .",
    f"|- ( {X} -> {G} )",
    [
        # Case A < 1.
        ("a1", "simpl1l", "", f"|- ( ( {X} /\\ A < 1 ) -> A e. RR+ )"),
        ("a2", "simpr", "", f"|- ( ( {X} /\\ A < 1 ) -> A < 1 )"),
        ("a3", "jca", "a1 a2"),
        ("a4", "simpl2", "",
         f"|- ( ( {X} /\\ A < 1 ) -> ( B e. RR /\\ C e. RR ) )"),
        ("a5", "cxple3", "",
         "|- ( ( ( A e. RR+ /\\ A < 1 ) /\\ ( B e. RR /\\ C e. RR ) ) -> "
         f"( B <_ C <-> {G} ) )"),
        ("a6", "syl2anc", "a3 a4 a5"),
        ("a7", "simpl3", "", f"|- ( ( {X} /\\ A < 1 ) -> B <_ C )"),
        ("a8", "mpbid", "a7 a6"),
        # Case A = 1.
        ("b1", "simpr", "", f"|- ( ( {X} /\\ A = 1 ) -> A = 1 )"),
        ("b2", "oveq1d", "b1",
         f"|- ( ( {X} /\\ A = 1 ) -> ( A ^c C ) = ( 1 ^c C ) )"),
        ("b3", "oveq1d", "b1",
         f"|- ( ( {X} /\\ A = 1 ) -> ( A ^c B ) = ( 1 ^c B ) )"),
        ("b4", "simpl2", "",
         f"|- ( ( {X} /\\ A = 1 ) -> ( B e. RR /\\ C e. RR ) )"),
        ("b5", "simprd", "b4"),
        ("b6", "recnd", "b5"),
        ("b7", "1cxp", "", "|- ( C e. CC -> ( 1 ^c C ) = 1 )"),
        ("b8", "syl", "b6 b7"),
        ("b9", "eqtrd", "b2 b8"),
        ("c1", "simpld", "b4"),
        ("c2", "recnd", "c1"),
        ("c3", "1cxp", "", "|- ( B e. CC -> ( 1 ^c B ) = 1 )"),
        ("c4", "syl", "c2 c3"),
        ("c5", "eqtrd", "b3 c4"),
        ("c6", "1le1", "", "|- 1 <_ 1"),
        ("c7", "a1i", "c6", f"|- ( ( {X} /\\ A = 1 ) -> 1 <_ 1 )"),
        ("c8", "eqbrtrd", "b9 c7"),
        ("c9", "breqtrrd", "c8 c5"),
        # Split A <_ 1.
        ("d1", "simp1l", "", f"|- ( {X} -> A e. RR+ )"),
        ("d2", "rpred", "d1"),
        ("d3", "1red", "", f"|- ( {X} -> 1 e. RR )"),
        ("d4", "leloe", "",
         "|- ( ( A e. RR /\\ 1 e. RR ) -> "
         "( A <_ 1 <-> ( A < 1 \\/ A = 1 ) ) )"),
        ("d5", "syl2anc", "d2 d3 d4"),
        ("d6", "simp1r", "", f"|- ( {X} -> A <_ 1 )"),
        ("d7", "mpbid", "d6 d5"),
        ("s", "mpjaodan", "a8 c9 d7"),
    ],
)

P1 = "( ( A e. RR+ /\\ A <_ 1 ) /\\ ( B e. RR /\\ B <_ 0 ) )"
cxpge1neg = thm(
    "cxpge1neg", "Real.one__le__rpow__of__pos__of__le__one__of__nonpos",
    "A positive real at most 1 raised to a nonpositive real power is at "
    "least 1.  Compare ~ cxple1neg .",
    f"|- ( {P1} -> 1 <_ ( A ^c B ) )",
    [
        ("a", "simpl", "", f"|- ( {P1} -> ( A e. RR+ /\\ A <_ 1 ) )"),
        ("b", "simprl", "", f"|- ( {P1} -> B e. RR )"),
        ("z", "0red", "", f"|- ( {P1} -> 0 e. RR )"),
        ("j", "jca", "b z"),
        ("h", "simprr", "", f"|- ( {P1} -> B <_ 0 )"),
        ("l", "cxple3a", "",
         "|- ( ( ( A e. RR+ /\\ A <_ 1 ) /\\ ( B e. RR /\\ 0 e. RR ) /\\ "
         "B <_ 0 ) -> ( A ^c 0 ) <_ ( A ^c B ) )"),
        ("m", "syl3anc", "a j h l"),
        ("r", "simpll", "", f"|- ( {P1} -> A e. RR+ )"),
        ("rc", "rpcnd", "r"),
        ("e", "cxp0d", "rc"),
        ("s", "eqbrtrrd", "e m"),
    ],
)


def selfcmp(label, lean, text, hyp, concl, lo, hi, zero):
    """Compares ` ( A ^c B ) ` with ` A ` for ` A ` in ` ( 0 [,] 1 ) ` by
    cases on ` A = 0 ` ."""
    p = f"( ( A e. RR /\\ 0 <_ A /\\ A <_ 1 ) /\\ ( B e. RR /\\ {hyp} ) )"
    q = f"( {p} /\\ 0 < A )"
    z = f"( {p} /\\ 0 = A )"
    pl, ph = f"( A ^c {lo} )", f"( A ^c {hi} )"
    steps = [
        ("a1", "simpll1", "", f"|- ( {q} -> A e. RR )"),
        ("a2", "simpr", "", f"|- ( {q} -> 0 < A )"),
        ("a3", "elrpd", "a1 a2"),
        ("a4", "simpll3", "", f"|- ( {q} -> A <_ 1 )"),
        ("a5", "jca", "a3 a4"),
        ("a6", "simprl", "", f"|- ( {p} -> B e. RR )"),
        ("a7", "adantr", "a6", f"|- ( {q} -> B e. RR )"),
        ("a8", "1red", "", f"|- ( {q} -> 1 e. RR )"),
        ("a9", "jca", "a8 a7" if lo == "1" else "a7 a8"),
        ("b1", "simprr", "", f"|- ( {p} -> {hyp} )"),
        ("b2", "adantr", "b1", f"|- ( {q} -> {hyp} )"),
        ("b3", "cxple3a", "",
         f"|- ( ( ( A e. RR+ /\\ A <_ 1 ) /\\ ( {lo} e. RR /\\ {hi} e. RR ) "
         f"/\\ {lo} <_ {hi} ) -> {ph} <_ {pl} )"),
        ("b4", "syl3anc", "a5 a9 b2 b3"),
        ("b5", "rpcnd", "a3"),
        ("b6", "cxp1d", "b5"),
        ("b7", "breqtrd" if lo == "1" else "eqbrtrrd",
         "b4 b6" if lo == "1" else "b6 b4"),
        ("c1", "simpr", "", f"|- ( {z} -> 0 = A )"),
    ] + zero(p, z) + [
        ("d2", "simpl2", "", f"|- ( {p} -> 0 <_ A )"),
        ("d3", "0red", "", f"|- ( {p} -> 0 e. RR )"),
        ("d4", "simpl1", "", f"|- ( {p} -> A e. RR )"),
        ("d5", "leloe", "",
         "|- ( ( 0 e. RR /\\ A e. RR ) -> "
         "( 0 <_ A <-> ( 0 < A \\/ 0 = A ) ) )"),
        ("d6", "syl2anc", "d3 d4 d5"),
        ("d7", "mpbid", "d2 d6"),
        ("s", "mpjaodan", "b7 c9 d7"),
    ]
    return thm(label, lean, text, f"|- ( {p} -> {concl} )", steps)


def zle(p, z):
    """Case ` 0 = A ` for ` A <_ ( A ^c B ) ` ."""
    return [
        ("c2", "simpll1", "", f"|- ( {z} -> A e. RR )"),
        ("c3", "simpll2", "", f"|- ( {z} -> 0 <_ A )"),
        ("c4", "simprl", "", f"|- ( {p} -> B e. RR )"),
        ("c5", "adantr", "c4", f"|- ( {z} -> B e. RR )"),
        ("c6", "cxpge0", "",
         "|- ( ( A e. RR /\\ 0 <_ A /\\ B e. RR ) -> 0 <_ ( A ^c B ) )"),
        ("c7", "syl3anc", "c2 c3 c5 c6"),
        ("c9", "eqbrtrrd", "c1 c7"),
    ]


def zge(p, z):
    """Case ` 0 = A ` for ` ( A ^c B ) <_ A ` ."""
    return [
        ("c2", "eqcomd", "c1"),
        ("c3", "oveq1d", "c2",
         f"|- ( {z} -> ( A ^c B ) = ( 0 ^c B ) )"),
        ("c4", "simprl", "", f"|- ( {p} -> B e. RR )"),
        ("c5", "adantr", "c4", f"|- ( {z} -> B e. RR )"),
        ("c6", "0lt1", "", "|- 0 < 1"),
        ("c7", "a1i", "c6", f"|- ( {z} -> 0 < 1 )"),
        ("c8", "simprr", "", f"|- ( {p} -> 1 <_ B )"),
        ("e1", "adantr", "c8", f"|- ( {z} -> 1 <_ B )"),
        ("e2", "0red", "", f"|- ( {z} -> 0 e. RR )"),
        ("e3", "1red", "", f"|- ( {z} -> 1 e. RR )"),
        ("e4", "ltletrd", "e2 e3 c5 c7 e1"),
        ("e5", "gt0ne0d", "e4"),
        ("e6", "recnd", "c5"),
        ("e7", "0cxp", "",
         "|- ( ( B e. CC /\\ B =/= 0 ) -> ( 0 ^c B ) = 0 )"),
        ("e8", "syl2anc", "e6 e5 e7"),
        ("e9", "eqtrd", "c3 e8"),
        ("f1", "eqtrd", "e9 c1"),
        ("f6", "eqcomd", "f1"),
        ("f7", "simpll1", "", f"|- ( {z} -> A e. RR )"),
        ("f8", "eleq1d", "f6",
         f"|- ( {z} -> ( A e. RR <-> ( A ^c B ) e. RR ) )"),
        ("f9", "mpbid", "f7 f8"),
        ("c9", "eqled", "f9 f1"),
    ]


lecxpid2 = selfcmp(
    "lecxpid2", "Real.self__le__rpow__of__le__one",
    "A real in ` ( 0 [,] 1 ) ` is at most its power to an exponent at most "
    "1.  Compare ~ lecxpid .",
    "B <_ 1", "A <_ ( A ^c B )", "B", "1", zle,
)

cxpleid2 = selfcmp(
    "cxpleid2", "Real.rpow__le__self__of__le__one",
    "A real in ` ( 0 [,] 1 ) ` is at least its power to an exponent at "
    "least 1.  Compare ~ cxpleid .",
    "1 <_ B", "( A ^c B ) <_ A", "1", "B", zge,
)


def onecmp(label, lean, text, rel, eft, mulb, parts):
    """Compares ` ( A ^c B ) ` with 1 through the exponential and the
    signs of ` B ` and ` ( log ` A ) ` ."""
    p = "( A e. RR+ /\\ B e. RR )"
    pw = "( A ^c B )"
    ex = "( exp ` ( B x. ( log ` A ) ) )"
    m = "( B x. ( log ` A ) )"
    if rel == "lt":
        left, eleft = f"{pw} < 1", f"{ex} < 1"
        brd = "breq1d"
        mid = f"{m} < 0"
    else:
        left, eleft = f"1 < {pw}", f"1 < {ex}"
        brd = "breq2d"
        mid = f"0 < {m}"
    (u1, u2, u3, v1, v2, v3) = parts
    r1 = f"( {u3} /\\ {u2} )"
    r2 = f"( {v3} /\\ {v2} )"
    concl = f"|- ( {p} -> ( {left} <-> ( {r1} \\/ {r2} ) ) )"
    lg = "( log ` A )"
    return thm(label, lean, text, concl, [
        ("a", "simpl", "", f"|- ( {p} -> A e. RR+ )"),
        ("b", "simpr", "", f"|- ( {p} -> B e. RR )"),
        ("ac", "rpcnd", "a"),
        ("an", "rpne0d", "a"),
        ("bc", "recnd", "b"),
        ("e", "cxpefd", "ac an bc"),
        ("g", brd, "e", f"|- ( {p} -> ( {left} <-> {eleft} ) )"),
        ("l", "relogcld", "a"),
        ("m", "remulcld", "b l"),
        ("f", eft, "", f"|- ( {m} e. RR -> ( {eleft} <-> {mid} ) )"),
        ("f1", "syl", "m f"),
        ("h", mulb, "b l"),
        ("i", "loggt0b", "", f"|- ( A e. RR+ -> ( 0 < {lg} <-> 1 < A ) )"),
        ("i1", "syl", "a i"),
        ("j", "loglt0b", "", f"|- ( A e. RR+ -> ( {lg} < 0 <-> A < 1 ) )"),
        ("j1", "syl", "a j"),
        ("k1", "anbi2d", u1, f"|- ( {p} -> ( ( {parts_l(u2)} /\\ "
         f"{parts_l(u3)} ) <-> ( {u2} /\\ {u3} ) ) )"),
        ("k2", "ancom", "", f"|- ( ( {u2} /\\ {u3} ) <-> {r1} )"),
        ("k3", "bitrdi", "k1 k2"),
        ("n1", "anbi2d", v1, f"|- ( {p} -> ( ( {parts_l(v2)} /\\ "
         f"{parts_l(v3)} ) <-> ( {v2} /\\ {v3} ) ) )"),
        ("n2", "ancom", "", f"|- ( ( {v2} /\\ {v3} ) <-> {r2} )"),
        ("n3", "bitrdi", "n1 n2"),
        ("o", "orbi12d", "k3 n3"),
        ("s", "3bitrd", "g f1 h"),
        ("t", "bitrd", "s o"),
    ])


def parts_l(x):
    """Returns the log form of a sign condition on ` A ` ; others stay."""
    return {
        "1 < A": "0 < ( log ` A )",
        "A < 1": "( log ` A ) < 0",
    }.get(x, x)


cxplt1b = onecmp(
    "cxplt1b", "Real.rpow__lt__one__iff__of__pos",
    "A real power of a positive real is less than 1 iff the base is "
    "greater than 1 and the exponent negative, or the base is less than 1 "
    "and the exponent positive.",
    "lt", "eflt1b", "mul2lt0bi",
    ("i1", "B < 0", "1 < A", "j1", "0 < B", "A < 1"),
)

cxpgt1b = onecmp(
    "cxpgt1b", "Real.one__lt__rpow__iff__of__pos",
    "A real power of a positive real is greater than 1 iff the base is "
    "greater than 1 and the exponent positive, or the base is less than 1 "
    "and the exponent negative.",
    "gt", "efgt1b", "mul2gt0bid",
    ("i1", "0 < B", "1 < A", "j1", "B < 0", "A < 1"),
)

ALL = [cxple3a, cxpge1neg, lecxpid2, cxpleid2, cxplt1b, cxpgt1b]
