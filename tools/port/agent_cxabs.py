"""Absolute value of a complex number against its real and imaginary
parts, and real and imaginary parts of reciprocals and quotients."""
AUTHOR = "opus"
MB = "Mathlib.Basic.Complex.Basic"
MN = "Mathlib.Analysis.Complex.Norm"
CA = "|- ( A e. CC -> A e. CC )"
S = "( ( abs ` A ) ^ 2 )"
SB = "( ( abs ` B ) ^ 2 )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


def parts(ph="A e. CC"):
    """Returns steps for the real and imaginary parts of ` A ` ."""
    return [
        ("re", "recld", "a"),
        ("im", "imcld", "a"),
        ("rec", "recnd", "re"),
        ("imc", "recnd", "im"),
        ("r2", "resqcld", "re"),
        ("i2", "resqcld", "im"),
        ("r2c", "recnd", "r2"),
        ("i2c", "recnd", "i2"),
    ]


def other(p):
    """Returns the other part name."""
    return "Im" if p == "Re" else "Re"


imleabs = thm(
    "imleabs", "Complex.im__le__norm", MN,
    "The imaginary part of a complex number is at most its absolute value.  "
    "Compare ~ releabs .",
    [],
    "|- ( A e. CC -> ( Im ` A ) <_ ( abs ` A ) )",
    [("a", "id", "", CA)] + parts() + [
        ("ia", "abscld", "imc"),
        ("aa", "abscld", "a"),
        ("s1", "leabsd", "im"),
        ("s2", "absimle", "",
         "|- ( A e. CC -> ( abs ` ( Im ` A ) ) <_ ( abs ` A ) )"),
        ("s3", "letrd", "im ia aa s1 s2"),
    ],
)


def abslt(label, lean, p, add, text):
    """Returns: the absolute value of one part is below that of the number
    iff the other part is nonzero."""
    q = other(p)
    pc, qs = ("rec", "i2") if p == "Re" else ("imc", "r2")
    ps = "r2" if p == "Re" else "i2"
    qv = "im" if p == "Re" else "re"
    qc = "imc" if p == "Re" else "rec"
    pv = "re" if p == "Re" else "im"
    sumf = "( ( ( Re ` A ) ^ 2 ) + ( ( Im ` A ) ^ 2 ) )"
    return thm(
        label, lean, MN, text, [],
        f"|- ( A e. CC -> ( ( abs ` ( {p} ` A ) ) < ( abs ` A ) <-> "
        f"( {q} ` A ) =/= 0 ) )",
        [("a", "id", "", CA)] + parts() + [
            ("pa", "abscld", pc),
            ("aa", "abscld", "a"),
            ("pa0", "absge0d", pc),
            ("aa0", "absge0d", "a"),
            ("s1", "lt2sqd", "pa aa pa0 aa0"),
            ("q1", "absresq", "",
             f"|- ( ( {p} ` A ) e. RR -> ( ( abs ` ( {p} ` A ) ) ^ 2 ) = "
             f"( ( {p} ` A ) ^ 2 ) )"),
            ("e1", "syl", f"{pv} q1"),
            ("e2", "absvalsq2d", "a"),
            ("s2", "breq12d", "e1 e2",
             f"|- ( A e. CC -> ( ( ( abs ` ( {p} ` A ) ) ^ 2 ) < {S} <-> "
             f"( ( {p} ` A ) ^ 2 ) < {sumf} ) )"),
            ("s3", add, f"{qs} {ps}"),
            ("z", "0red", "", "|- ( A e. CC -> 0 e. RR )"),
            ("q20", "sqge0d", qv),
            ("s4", "leltned", f"z {qs} q20"),
            ("q5", "sqne0", "",
             f"|- ( ( {q} ` A ) e. CC -> ( ( ( {q} ` A ) ^ 2 ) =/= 0 <-> "
             f"( {q} ` A ) =/= 0 ) )"),
            ("s5", "syl", f"{qc} q5"),
            ("c1", "bitrd", "s1 s2"),
            ("c2", "bitr3d", "s3 s4"),
            ("c3", "3bitrd", "c1 c2 s5"),
        ],
    )


absrelt = abslt(
    "absrelt", "Complex.abs__re__lt__norm", "Re", "ltaddposd",
    "The absolute value of the real part of a complex number is less than "
    "its absolute value iff the imaginary part is nonzero.  Compare "
    "~ absrele .",
)

absimlt = abslt(
    "absimlt", "Complex.abs__im__lt__norm", "Im", "ltaddpos2d",
    "The absolute value of the imaginary part of a complex number is less "
    "than its absolute value iff the real part is nonzero.  Compare "
    "~ absimle .",
)


def abseq(label, lean, p, le, lt, text):
    """Returns: the absolute value of one part equals that of the number
    iff the other part is zero."""
    q = other(p)
    pc = "rec" if p == "Re" else "imc"
    pa = f"( abs ` ( {p} ` A ) )"
    return thm(
        label, lean, MN, text, [],
        f"|- ( A e. CC -> ( {pa} = ( abs ` A ) <-> ( {q} ` A ) = 0 ) )",
        [("a", "id", "", CA)] + parts() + [
            ("pa", "abscld", pc),
            ("aa", "abscld", "a"),
            ("l", le, "", f"|- ( A e. CC -> {pa} <_ ( abs ` A ) )"),
            ("s1", "leltned", "pa aa l"),
            ("s2", lt, "",
             f"|- ( A e. CC -> ( {pa} < ( abs ` A ) <-> "
             f"( {q} ` A ) =/= 0 ) )"),
            ("s3", "bitr3d", "s1 s2"),
            ("s4", "necon4bid", "s3"),
            ("e", "eqcom", "",
             f"|- ( {pa} = ( abs ` A ) <-> ( abs ` A ) = {pa} )"),
            ("s5", "bitrid", "e s4"),
        ],
    )


absreeq = abseq(
    "absreeq", "Complex.abs__re__eq__norm", "Re", "absrele", "absrelt",
    "The absolute value of the real part of a complex number equals its "
    "absolute value iff the imaginary part is zero.  Compare ~ reim0b .",
)

absimeq = abseq(
    "absimeq", "Complex.abs__im__eq__norm", "Im", "absimle", "absimlt",
    "The absolute value of the imaginary part of a complex number equals its "
    "absolute value iff the real part is zero.",
)

absleabsreim = thm(
    "absleabsreim", "Complex.norm__le__abs__re__add__abs__im", MN,
    "The absolute value of a complex number is at most the sum of the "
    "absolute values of its real and imaginary parts.  Compare ~ absrele "
    "and ~ abstri .",
    [],
    "|- ( A e. CC -> ( abs ` A ) <_ "
    "( ( abs ` ( Re ` A ) ) + ( abs ` ( Im ` A ) ) ) )",
    [("a", "id", "", CA)] + parts() + [
        ("i0", "ax-icn", "", "|- _i e. CC"),
        ("ic", "a1i", "i0", "|- ( A e. CC -> _i e. CC )"),
        ("iim", "mulcld", "ic imc"),
        ("e", "replimd", "a"),
        ("f", "fveq2d", "e",
         "|- ( A e. CC -> ( abs ` A ) = "
         "( abs ` ( ( Re ` A ) + ( _i x. ( Im ` A ) ) ) ) )"),
        ("t", "abstrid", "rec iim"),
        ("m", "absmuld", "ic imc"),
        ("ai0", "absi", "", "|- ( abs ` _i ) = 1"),
        ("ai", "a1i", "ai0", "|- ( A e. CC -> ( abs ` _i ) = 1 )"),
        ("m2", "oveq1d", "ai",
         "|- ( A e. CC -> ( ( abs ` _i ) x. ( abs ` ( Im ` A ) ) ) = "
         "( 1 x. ( abs ` ( Im ` A ) ) ) )"),
        ("ia", "abscld", "imc"),
        ("iac", "recnd", "ia"),
        ("m3", "mullidd", "iac"),
        ("m4", "3eqtrd", "m m2 m3"),
        ("m5", "oveq2d", "m4",
         "|- ( A e. CC -> ( ( abs ` ( Re ` A ) ) + "
         "( abs ` ( _i x. ( Im ` A ) ) ) ) = "
         "( ( abs ` ( Re ` A ) ) + ( abs ` ( Im ` A ) ) ) )"),
        ("t2", "breqtrd", "t m5"),
        ("t3", "eqbrtrd", "f t2"),
    ],
)


def sqsub(label, lean, p, can, text):
    """Returns: the squared absolute value minus the square of one part is
    the square of the other part."""
    q = other(p)
    return thm(
        label, lean, MN, text, [],
        f"|- ( A e. CC -> ( {S} - ( ( {p} ` A ) ^ 2 ) ) = "
        f"( ( {q} ` A ) ^ 2 ) )",
        [("a", "id", "", CA)] + parts() + [
            ("e", "absvalsq2d", "a"),
            ("s1", "oveq1d", "e",
             f"|- ( A e. CC -> ( {S} - ( ( {p} ` A ) ^ 2 ) ) = "
             f"( ( ( ( Re ` A ) ^ 2 ) + ( ( Im ` A ) ^ 2 ) ) - "
             f"( ( {p} ` A ) ^ 2 ) ) )"),
            ("s2", can, "r2c i2c"),
            ("s3", "eqtrd", "s1 s2"),
        ],
    )


abssqsubre = sqsub(
    "abssqsubre", "Complex.sq__norm__sub__sq__re", "Re", "pncan2d",
    "The square of the absolute value of a complex number minus the square "
    "of its real part is the square of its imaginary part.  Compare "
    "~ absvalsq2 .",
)

abssqsubim = sqsub(
    "abssqsubim", "Complex.sq__norm__sub__sq__im", "Im", "pncand",
    "The square of the absolute value of a complex number minus the square "
    "of its imaginary part is the square of its real part.  Compare "
    "~ absvalsq2 .",
)


def sqle(label, lean, p, add, text):
    """Returns: the square of one part is at most the squared absolute
    value."""
    hyp = "r2 i2" if p == "Re" else "i2 r2"
    nn = "im" if p == "Re" else "re"
    return thm(
        label, lean, MB, text, [],
        f"|- ( A e. CC -> ( ( {p} ` A ) ^ 2 ) <_ {S} )",
        [("a", "id", "", CA)] + parts() + [
            ("s1", add, hyp),
            ("q0", "sqge0d", nn),
            ("s2", "mpbid", "q0 s1"),
            ("e", "absvalsq2d", "a"),
            ("s3", "breqtrrd", "s2 e"),
        ],
    )


resqleabs = sqle(
    "resqleabs", "Complex.re__sq__le__normSq", "Re", "addge01d",
    "The square of the real part of a complex number is at most the square "
    "of its absolute value.  Mathlib states it with ` x. ` instead of a "
    "square.  Compare ~ absrele .",
)

imsqleabs = sqle(
    "imsqleabs", "Complex.im__sq__le__normSq", "Im", "addge02d",
    "The square of the imaginary part of a complex number is at most the "
    "square of its absolute value.  Mathlib states it with ` x. ` instead "
    "of a square.  Compare ~ absimle .",
)

NZ = "( A e. CC /\\ A =/= 0 )"
NZA = [
    ("a", "simpl", "", f"|- ( {NZ} -> A e. CC )"),
    ("n", "simpr", "", f"|- ( {NZ} -> A =/= 0 )"),
]


def divle1(label, lean, p, le, text):
    """Returns: a part divided by the absolute value has absolute value at
    most one."""
    pc = "rec" if p == "Re" else "imc"
    pa = f"( abs ` ( {p} ` A ) )"
    return thm(
        label, lean, MN, text, [],
        f"|- ( {NZ} -> ( abs ` ( ( {p} ` A ) / ( abs ` A ) ) ) <_ 1 )",
        NZA + parts() + [
            ("pa", "abscld", pc),
            ("arp", "absrpcld", "a n"),
            ("aa", "rpred", "arp"),
            ("ac", "recnd", "aa"),
            ("an", "rpne0d", "arp"),
            ("s1", "absdivd", f"{pc} ac an"),
            ("q", "absidm", "",
             "|- ( A e. CC -> ( abs ` ( abs ` A ) ) = ( abs ` A ) )"),
            ("s2", "syl", "a q"),
            ("s3", "oveq2d", "s2",
             f"|- ( {NZ} -> ( {pa} / ( abs ` ( abs ` A ) ) ) = "
             f"( {pa} / ( abs ` A ) ) )"),
            ("s4", "eqtrd", "s1 s3"),
            ("l", le, "", f"|- ( A e. CC -> {pa} <_ ( abs ` A ) )"),
            ("l1", "syl", "a l"),
            ("d", "divle1le", "",
             f"|- ( ( {pa} e. RR /\\ ( abs ` A ) e. RR+ ) -> "
             f"( ( {pa} / ( abs ` A ) ) <_ 1 <-> {pa} <_ ( abs ` A ) ) )"),
            ("d1", "syl2anc", "pa arp d"),
            ("d2", "mpbird", "l1 d1"),
            ("d3", "eqbrtrd", "s4 d2"),
        ],
    )


absredivle1 = divle1(
    "absredivle1", "Complex.abs__re__div__norm__le__one", "Re", "absrele",
    "The real part of a nonzero complex number divided by its absolute "
    "value has absolute value at most one.  Mathlib allows zero, since "
    "there division by zero gives zero.",
)

absimdivle1 = divle1(
    "absimdivle1", "Complex.abs__im__div__norm__le__one", "Im", "absimle",
    "The imaginary part of a nonzero complex number divided by its "
    "absolute value has absolute value at most one.  Mathlib allows zero, "
    "since there division by zero gives zero.",
)


def sqrp(var, ab):
    """Returns steps for ` ( ( abs ` var ) ^ 2 ) ` being a nonzero real."""
    return [
        ("brp", "absrpcld", ab),
        ("tz0", "2z", "", "|- 2 e. ZZ"),
        ("tz", "a1i", "tz0", None),
        ("srp", "rpexpcld", "brp tz"),
        ("sr", "rpred", "srp"),
        ("sc", "rpcnd", "srp"),
        ("sn", "rpne0d", "srp"),
    ]


def fix(steps, ph):
    """Fills the ` 2 e. ZZ ` formula for the antecedent ` ph ` ."""
    out = []
    for s in steps:
        if s[0] == "tz":
            s = (s[0], s[1], s[2], f"|- ( {ph} -> 2 e. ZZ )")
        out.append(s)
    return out


def rec(label, lean, p, divd, cjd, rhs, text):
    """Returns the real or imaginary part of a reciprocal."""
    return thm(
        label, lean, MB, text, [],
        f"|- ( {NZ} -> ( {p} ` ( 1 / A ) ) = ( {rhs} / {S} ) )",
        fix(NZA + sqrp("A", "a n") + [
            ("s1", "recval", "",
             f"|- ( {NZ} -> ( 1 / A ) = ( ( * ` A ) / {S} ) )"),
            ("s2", "fveq2d", "s1",
             f"|- ( {NZ} -> ( {p} ` ( 1 / A ) ) = "
             f"( {p} ` ( ( * ` A ) / {S} ) ) )"),
            ("cj", "cjcld", "a"),
            ("s3", divd, "sr cj sn"),
            ("s4", cjd, "a"),
            ("s5", "oveq1d", "s4",
             f"|- ( {NZ} -> ( ( {p} ` ( * ` A ) ) / {S} ) = "
             f"( {rhs} / {S} ) )"),
            ("s6", "3eqtrd", "s2 s3 s5"),
        ], NZ),
    )


rerec = rec(
    "rerec", "Complex.inv__re", "Re", "redivd", "recjd", "( Re ` A )",
    "The real part of a reciprocal.  Compare ~ recval .",
)

imrec = rec(
    "imrec", "Complex.inv__im", "Im", "imdivd", "imcjd", "-u ( Im ` A )",
    "The imaginary part of a reciprocal.  Compare ~ recval .",
)

AB = "( A e. CC /\\ B e. CC /\\ B =/= 0 )"
RA, RB, IA, IB = "( Re ` A )", "( Re ` B )", "( Im ` A )", "( Im ` B )"
ACB = "( A x. ( * ` B ) )"


def quot():
    """Returns steps writing ` A / B ` as ` ( A x. * B ) / ( abs B ) ^ 2 `
    and taking its real or imaginary part (step ` s6 ` gives the quotient
    rewritten, ` s7 ` is left to the caller)."""
    return fix([
        ("a", "simp1", "", f"|- ( {AB} -> A e. CC )"),
        ("b", "simp2", "", f"|- ( {AB} -> B e. CC )"),
        ("n", "simp3", "", f"|- ( {AB} -> B =/= 0 )"),
    ] + sqrp("B", "b n") + [
        ("s1", "divrecd", "a b n"),
        ("q", "recval", "",
         f"|- ( ( B e. CC /\\ B =/= 0 ) -> ( 1 / B ) = "
         f"( ( * ` B ) / {SB} ) )"),
        ("s2", "syl2anc", "b n q"),
        ("s3", "oveq2d", "s2",
         f"|- ( {AB} -> ( A x. ( 1 / B ) ) = "
         f"( A x. ( ( * ` B ) / {SB} ) ) )"),
        ("cj", "cjcld", "b"),
        ("s4", "divassd", "a cj sc sn"),
        ("e1", "eqtrd", "s1 s3"),
        ("e2", "eqtr4d", "e1 s4"),
        ("acj", "mulcld", "a cj"),
        ("ra", "recld", "a"),
        ("rb", "recld", "b"),
        ("ia", "imcld", "a"),
        ("ib", "imcld", "b"),
    ], AB)


P1 = f"( {RA} x. {RB} )"
P2 = f"( {IA} x. {IB} )"
redivreim = thm(
    "redivreim", "Complex.div__re", MB,
    "The real part of a quotient in terms of the real and imaginary parts.  "
    "Compare ~ rediv and ~ recval .",
    [],
    f"|- ( {AB} -> ( Re ` ( A / B ) ) = "
    f"( ( {P1} / {SB} ) + ( {P2} / {SB} ) ) )",
    quot() + [
        ("s6", "fveq2d", "e2",
         f"|- ( {AB} -> ( Re ` ( A / B ) ) = ( Re ` ( {ACB} / {SB} ) ) )"),
        ("s7", "redivd", "sr acj sn"),
        ("s8", "ipcnd", "a b"),
        ("s9", "oveq1d", "s8",
         f"|- ( {AB} -> ( ( Re ` {ACB} ) / {SB} ) = "
         f"( ( {P1} + {P2} ) / {SB} ) )"),
        ("p1", "remulcld", "ra rb"),
        ("p2", "remulcld", "ia ib"),
        ("p1c", "recnd", "p1"),
        ("p2c", "recnd", "p2"),
        ("s10", "divdird", "p1c p2c sc sn"),
        ("f1", "3eqtrd", "s6 s7 s9"),
        ("f2", "eqtrd", "f1 s10"),
    ],
)

Q1 = f"( {IA} x. {RB} )"
Q2 = f"( {RA} x. {IB} )"
imdivreim = thm(
    "imdivreim", "Complex.div__im", MB,
    "The imaginary part of a quotient in terms of the real and imaginary "
    "parts.  Compare ~ imdiv and ~ recval .",
    [],
    f"|- ( {AB} -> ( Im ` ( A / B ) ) = "
    f"( ( {Q1} / {SB} ) - ( {Q2} / {SB} ) ) )",
    quot() + [
        ("s6", "fveq2d", "e2",
         f"|- ( {AB} -> ( Im ` ( A / B ) ) = ( Im ` ( {ACB} / {SB} ) ) )"),
        ("s7", "imdivd", "sr acj sn"),
        ("s8", "immuld", "a cj"),
        ("g1", "imcjd", "b"),
        ("g2", "recjd", "b"),
        ("g3", "oveq2d", "g1",
         f"|- ( {AB} -> ( {RA} x. ( Im ` ( * ` B ) ) ) = "
         f"( {RA} x. -u {IB} ) )"),
        ("g4", "oveq2d", "g2",
         f"|- ( {AB} -> ( {IA} x. ( Re ` ( * ` B ) ) ) = {Q1} )"),
        ("g5", "oveq12d", "g3 g4",
         f"|- ( {AB} -> ( ( {RA} x. ( Im ` ( * ` B ) ) ) + "
         f"( {IA} x. ( Re ` ( * ` B ) ) ) ) = "
         f"( ( {RA} x. -u {IB} ) + {Q1} ) )"),
        ("rac", "recnd", "ra"),
        ("ibc", "recnd", "ib"),
        ("g6", "mulneg2d", "rac ibc"),
        ("g7", "oveq1d", "g6",
         f"|- ( {AB} -> ( ( {RA} x. -u {IB} ) + {Q1} ) = "
         f"( -u {Q2} + {Q1} ) )"),
        ("p1", "remulcld", "ia rb"),
        ("p2", "remulcld", "ra ib"),
        ("p1c", "recnd", "p1"),
        ("p2c", "recnd", "p2"),
        ("g8", "negcld", "p2c"),
        ("g9", "addcomd", "g8 p1c"),
        ("g10", "negsubd", "p1c p2c"),
        ("h1", "eqtrd", "s8 g5"),
        ("h2", "3eqtrd", "h1 g7 g9"),
        ("h3", "eqtrd", "h2 g10"),
        ("s9", "oveq1d", "h3",
         f"|- ( {AB} -> ( ( Im ` {ACB} ) / {SB} ) = "
         f"( ( {Q1} - {Q2} ) / {SB} ) )"),
        ("s10", "divsubdird", "p1c p2c sc sn"),
        ("f1", "3eqtrd", "s6 s7 s9"),
        ("f2", "eqtrd", "f1 s10"),
    ],
)

ALL = [imleabs, absrelt, absimlt, absreeq, absimeq, absleabsreim,
       abssqsubre, abssqsubim, resqleabs, imsqleabs, absredivle1,
       absimdivle1, rerec, imrec, redivreim, imdivreim]
