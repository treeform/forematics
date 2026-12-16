"""Square roots of nonnegative reals compared with 0, 1 and the real
itself, and the square root of a reciprocal, in deduction form."""
AUTHOR = "opus"
MSQ = "Mathlib.Analysis.Real.Sqrt"
SA = "( sqrt ` A )"
A2 = "( A ^ 2 )"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def thm(label, lean, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=MSQ, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


A0 = [("a", h("A")), ("a0", "|- ( ph -> 0 <_ A )")]
ONE = [
    ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
    ("o0i", "0le1", ""),
    ("o0", "a1i", "o0i", "|- ( ph -> 0 <_ 1 )"),
]
TWO = [
    ("n2i", "2nn", ""),
    ("n2", "a1i", "n2i", "|- ( ph -> 2 e. NN )"),
]

sqrtge1d = thm(
    "sqrtge1d", "Real.one__le__sqrt",
    "The square root of a nonnegative real is at least 1 iff the real is.  "
    "Compare ~ sqrtle1d .",
    A0,
    f"|- ( ph -> ( 1 <_ {SA} <-> 1 <_ A ) )",
    [
        *ONE,
        ("t", "sqrtled", "o o0 a a0"),
        ("e", "sqrt1", ""),
        ("e2", "breq1i", "e",
         f"|- ( ( sqrt ` 1 ) <_ {SA} <-> 1 <_ {SA} )"),
        ("t2", "bitrdi", "t e2"),
        ("r", "bicomd", "t2"),
    ],
)

sqrteq1d = thm(
    "sqrteq1d", "Real.sqrt__eq__one",
    "The square root of a nonnegative real is 1 iff the real is 1.  "
    "Compare ~ sqrt1 .",
    A0,
    f"|- ( ph -> ( {SA} = 1 <-> A = 1 ) )",
    [
        *ONE,
        ("ti", "sqrt11", "", "|- ( ( ( A e. RR /\\ 0 <_ A ) /\\ "
         f"( 1 e. RR /\\ 0 <_ 1 ) ) -> ( {SA} = ( sqrt ` 1 ) <-> A = 1 ) )"),
        ("t", "syl22anc", "a a0 o o0 ti"),
        ("e", "sqrt1", ""),
        ("e2", "eqeq2i", "e", f"|- ( {SA} = ( sqrt ` 1 ) <-> {SA} = 1 )"),
        ("r", "bitr3id", "e2 t"),
    ],
)

sqrtgt0bd = thm(
    "sqrtgt0bd", "Real.sqrt__pos",
    "The square root of a nonnegative real is positive iff the real is.  "
    "Biconditional form of ~ sqrtgt0 .",
    A0,
    f"|- ( ph -> ( 0 < {SA} <-> 0 < A ) )",
    [
        ("z", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("z0", "leidd", "z"),
        ("t", "sqrtltd", "z z0 a a0"),
        ("e", "sqrt0", ""),
        ("e2", "breq1i", "e", f"|- ( ( sqrt ` 0 ) < {SA} <-> 0 < {SA} )"),
        ("t2", "bitrdi", "t e2"),
        ("r", "bicomd", "t2"),
    ],
)

sqrtrecd = thm(
    "sqrtrecd", "Real.sqrt__inv",
    "The square root of the reciprocal of a positive real is the "
    "reciprocal of its square root.  Compare ~ sqrtdivd .",
    [("a", h("A", "RR+"))],
    f"|- ( ph -> ( sqrt ` ( 1 / A ) ) = ( 1 / {SA} ) )",
    [
        *ONE,
        ("t", "sqrtdivd", "o o0 a"),
        ("e", "sqrt1", ""),
        ("e2", "oveq1i", "e",
         f"|- ( ( sqrt ` 1 ) / {SA} ) = ( 1 / {SA} )"),
        ("r", "eqtrdi", "t e2"),
    ],
)

LT1 = "( ( ph /\\ 1 < A ) -> "
LE1 = "( ( ph /\\ A <_ 1 ) -> "
lesqrtidd = thm(
    "lesqrtidd", "Real.le__sqrt__self__iff",
    "A nonnegative real is at most its square root iff it is at most 1.  "
    "Compare ~ lesqrtd .",
    A0,
    f"|- ( ph -> ( A <_ {SA} <-> A <_ 1 ) )",
    [
        *ONE,
        *TWO,
        ("t", "lesqrtd", "a a0 a a0"),
        ("fa", "adantr", "a", f"|- {LT1}A e. RR )"),
        ("f2i", "2z", ""),
        ("f2", "a1i", "f2i", f"|- {LT1}2 e. ZZ )"),
        ("f1", "simpr", "", f"|- {LT1}1 < A )"),
        ("f12i", "1lt2", ""),
        ("f12", "a1i", "f12i", f"|- {LT1}1 < 2 )"),
        ("f3", "expgtidd", "fa f2 f1 f12"),
        ("f4", "ex", "f3"),
        ("f5", "con3d", "f4"),
        ("a2", "resqcld", "a"),
        ("l1", "lenltd", "a2 a"),
        ("l2", "lenltd", "a o"),
        ("fw", "3imtr4d", "f5 l1 l2"),
        ("ga", "adantr", "a", f"|- {LE1}A e. RR )"),
        ("gn", "adantr", "n2", f"|- {LE1}2 e. NN )"),
        ("ga0", "adantr", "a0", f"|- {LE1}0 <_ A )"),
        ("g1", "simpr", "", f"|- {LE1}A <_ 1 )"),
        ("g2", "expleidd", "ga gn ga0 g1"),
        ("bw", "ex", "g2"),
        ("b", "impbid", "fw bw"),
        ("r", "bitrd", "t b"),
    ],
)

sqrtltidd = thm(
    "sqrtltidd", "Real.sqrt__lt__self__iff",
    "The square root of a nonnegative real is less than the real iff the "
    "real is greater than 1.  Compare ~ lesqrtidd .",
    A0,
    f"|- ( ph -> ( {SA} < A <-> 1 < A ) )",
    [
        *ONE,
        ("t", "lesqrtidd", "a a0"),
        ("t2", "notbid", "t"),
        ("s", "resqrtcld", "a a0"),
        ("l1", "ltnled", "s a"),
        ("l2", "ltnled", "o a"),
        ("r", "3bitr4d", "t2 l1 l2"),
    ],
)

OR = "( A = 0 \\/ 1 <_ A )"
NOR = "( -. A = 0 /\\ -. 1 <_ A )"
C = f"( ( ph /\\ {NOR} ) -> "
sqrtleidd = thm(
    "sqrtleidd", "Real.sqrt__le__self__iff",
    "The square root of a nonnegative real is at most the real iff the real "
    "is 0 or at least 1.  Compare ~ sqrtltidd .",
    A0,
    f"|- ( ph -> ( {SA} <_ A <-> {OR} ) )",
    [
        *ONE,
        *TWO,
        ("t", "sqrtlesq2d", "a a0 a a0"),
        ("a2", "resqcld", "a"),
        ("ca", "adantr", "a", f"|- {C}A e. RR )"),
        ("ca0", "adantr", "a0", f"|- {C}0 <_ A )"),
        ("c1", "simprl", "", f"|- {C}-. A = 0 )"),
        ("c2", "neqned", "c1"),
        ("cz", "0red", "", f"|- {C}0 e. RR )"),
        ("c3", "leltned", "cz ca ca0"),
        ("c4", "mpbird", "c2 c3"),
        ("crp", "elrpd", "ca c4"),
        ("c5", "simprr", "", f"|- {C}-. 1 <_ A )"),
        ("co", "1red", "", f"|- {C}1 e. RR )"),
        ("c6", "ltnled", "ca co"),
        ("c7", "mpbird", "c5 c6"),
        ("c2zi", "2z", ""),
        ("c2z", "a1i", "c2zi", f"|- {C}2 e. ZZ )"),
        ("c12i", "1lt2", ""),
        ("c12", "a1i", "c12i", f"|- {C}1 < 2 )"),
        ("c8", "expltidd", "crp c2z c7 c12"),
        ("ca2", "resqcld", "ca"),
        ("c9", "ltnled", "ca2 ca"),
        ("c10", "mpbid", "c8 c9"),
        ("c11", "ex", "c10"),
        ("io", "ioran", "", f"|- ( -. {OR} <-> {NOR} )"),
        ("c12b", "biimtrid", "io c11"),
        ("fw", "con4d", "c12b"),
        ("d1", "simpr", "", "|- ( ( ph /\\ A = 0 ) -> A = 0 )"),
        ("da", "adantr", "a", "|- ( ( ph /\\ A = 0 ) -> A e. RR )"),
        ("d2", "sqge0d", "da"),
        ("d3", "eqbrtrd", "d1 d2"),
        ("d4", "ex", "d3"),
        ("ea", "adantr", "a", "|- ( ( ph /\\ 1 <_ A ) -> A e. RR )"),
        ("en", "adantr", "n2", "|- ( ( ph /\\ 1 <_ A ) -> 2 e. NN )"),
        ("e1", "simpr", "", "|- ( ( ph /\\ 1 <_ A ) -> 1 <_ A )"),
        ("e2", "expgeidd", "ea en e1"),
        ("e3", "ex", "e2"),
        ("bw", "jaod", "d4 e3"),
        ("b", "impbid", "fw bw"),
        ("r", "bitrd", "t b"),
    ],
)

S1 = "( 1 + A )"
H1 = "( 1 + ( A / 2 ) )"
sqrt1addled = thm(
    "sqrt1addled", "Real.sqrt__one__add__le",
    "The square root of one plus a real at least ` -u 1 ` is at most one "
    "plus half the real.  Compare ~ amgm2 .",
    [("a", h("A")), ("h", "|- ( ph -> -u 1 <_ A )")],
    f"|- ( ph -> ( sqrt ` {S1} ) <_ {H1} )",
    [
        *ONE,
        ("n1i", "neg1rr", ""),
        ("n1", "a1i", "n1i", "|- ( ph -> -u 1 e. RR )"),
        ("g", "subge0d", "a n1"),
        ("g2", "mpbird", "h g"),
        ("ca", "recnd", "a"),
        ("c1", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("e1", "subnegd", "ca c1"),
        ("e2", "addcomd", "ca c1"),
        ("e3", "eqtrd", "e1 e2"),
        ("s0", "breqtrd", "g2 e3"),
        ("s", "readdcld", "o a"),
        ("ti", "amgm2", "", "|- ( ( ( 1 e. RR /\\ 0 <_ 1 ) /\\ "
         f"( {S1} e. RR /\\ 0 <_ {S1} ) ) -> ( sqrt ` ( 1 x. {S1} ) ) <_ "
         f"( ( 1 + {S1} ) / 2 ) )"),
        ("t", "syl22anc", "o o0 s s0 ti"),
        ("cs", "recnd", "s"),
        ("e4", "mullidd", "cs"),
        ("e5", "fveq2d", "e4",
         f"|- ( ph -> ( sqrt ` ( 1 x. {S1} ) ) = ( sqrt ` {S1} ) )"),
        ("e6", "addassd", "c1 c1 ca"),
        ("e7i", "1p1e2", ""),
        ("e7j", "oveq1i", "e7i", "|- ( ( 1 + 1 ) + A ) = ( 2 + A )"),
        ("e7", "a1i", "e7j", "|- ( ph -> ( ( 1 + 1 ) + A ) = ( 2 + A ) )"),
        ("e8", "eqtr3d", "e6 e7"),
        ("e9", "oveq1d", "e8", f"|- ( ph -> ( ( 1 + {S1} ) / 2 ) = "
         "( ( 2 + A ) / 2 ) )"),
        ("c2", "2cnd", "", "|- ( ph -> 2 e. CC )"),
        ("n20i", "2ne0", ""),
        ("n20", "a1i", "n20i", "|- ( ph -> 2 =/= 0 )"),
        ("e10", "divdird", "c2 ca c2 n20"),
        ("e11i", "2div2e1", ""),
        ("e11", "oveq1i", "e11i",
         f"|- ( ( 2 / 2 ) + ( A / 2 ) ) = {H1}"),
        ("e12", "eqtrdi", "e10 e11"),
        ("e13", "eqtrd", "e9 e12"),
        ("r", "3brtr3d", "t e5 e13"),
    ],
)

ALL = [
    sqrtge1d, sqrteq1d, sqrtgt0bd, sqrtrecd, lesqrtidd, sqrtltidd, sqrtleidd,
    sqrt1addled,
]
