"""Extended reals: negation, subtraction, addition and multiplication."""
AUTHOR = "opus"
MOPS = "Mathlib.Data.EReal.Operations"

XX = "( A e. RR* /\\ B e. RR* )"


def thm(label, lean, text, concl, steps, hyps=None):
    """Packs one closed theorem."""
    return dict(
        label=label, lean=lean, module=MOPS, text=text, hyps=hyps or [],
        concl=concl, steps=steps,
    )


def two(p):
    """Returns the two membership steps of the antecedent ` p `."""
    return [
        ("a", "simpl", "", f"|- ( {p} -> A e. RR* )"),
        ("b", "simpr", "", f"|- ( {p} -> B e. RR* )"),
    ]


def negcon(label, lean, text, left, right, swap):
    """Returns a contraposition law for negation and strict order.

    ` swap ` says which variable gets negated twice.
    """
    v = "A" if swap == "A" else "B"
    w = "B" if v == "A" else "A"
    return thm(
        label, lean, text,
        f"|- ( {XX} -> ( {left} <-> {right} ) )",
        two(XX) + [
            ("nv", "xnegcld", "a" if v == "A" else "b"),
            ("t1", "xltneg", "",
             f"|- ( ( -e A e. RR* /\\ B e. RR* ) -> ( -e A < B <-> "
             f"-e B < -e -e A ) )" if v == "A" else
             f"|- ( ( A e. RR* /\\ -e B e. RR* ) -> ( A < -e B <-> "
             f"-e -e B < -e A ) )"),
            ("t2", "syl2anc", "nv b t1" if v == "A" else "a nv t1"),
            ("t3", "xnegneg", "", f"|- ( {v} e. RR* -> -e -e {v} = {v} )"),
            ("t4", "syl", ("a" if v == "A" else "b") + " t3"),
            ("t5", "breq2d" if v == "A" else "breq1d", "t4",
             f"|- ( {XX} -> ( -e B < -e -e A <-> -e B < A ) )"
             if v == "A" else
             f"|- ( {XX} -> ( -e -e B < -e A <-> B < -e A ) )"),
            ("t6", "bitrd", "t2 t5"),
        ],
    )


xltnegcon1 = negcon(
    "xltnegcon1", "EReal.neg__lt__comm",
    "Contraposition law for extended real negation and strict order.  "
    "Compare ~ xlenegcon1 .",
    "-e A < B", "-e B < A", "A",
)

xltnegcon2 = negcon(
    "xltnegcon2", "EReal.lt__neg__comm",
    "Contraposition law for extended real negation and strict order.  "
    "Compare ~ xlenegcon2 .",
    "A < -e B", "B < -e A", "B",
)


def negeq(label, lean, text, val, neg, valxr, negthm):
    """Returns ` ( -e A = val <-> A = neg ) `."""
    return thm(
        label, lean, text,
        f"|- ( A e. RR* -> ( -e A = {val} <-> A = {neg} ) )",
        [
            ("s1", "xneg11", "",
             f"|- ( ( A e. RR* /\\ {neg} e. RR* ) -> "
             f"( -e A = -e {neg} <-> A = {neg} ) )"),
            ("s2", valxr, ""),
            ("s3", "mpan2", "s2 s1"),
            ("s4", negthm, ""),
            ("s5", "eqeq2i", "s4",
             f"|- ( -e A = -e {neg} <-> -e A = {val} )"),
            ("s6", "bitr3id", "s5 s3"),
        ],
    )


xnegeq0 = negeq(
    "xnegeq0", "EReal.neg__eq__zero__iff",
    "The negative of an extended real is zero iff the extended real is "
    "zero.",
    "0", "0", "0xr", "xneg0",
)

xnegeqpnf = negeq(
    "xnegeqpnf", "EReal.neg__eq__top__iff",
    "The negative of an extended real is plus infinity iff the extended "
    "real is minus infinity.",
    "+oo", "-oo", "mnfxr", "xnegmnf",
)

xnegeqmnf = negeq(
    "xnegeqmnf", "EReal.neg__eq__bot__iff",
    "The negative of an extended real is minus infinity iff the extended "
    "real is plus infinity.",
    "-oo", "+oo", "pnfxr", "xnegpnf",
)


def addpnf(label, lean, text, left):
    """Returns ` ( sum = +oo <-> A =/= -oo ) ` for a sum with ` +oo `."""
    s = "( A +e +oo )" if left else "( +oo +e A )"
    m = "( -oo +e +oo )" if left else "( +oo +e -oo )"
    return thm(
        label, lean, text,
        f"|- ( A e. RR* -> ( {s} = +oo <-> A =/= -oo ) )",
        [
            ("e1", "oveq1" if left else "oveq2", "",
             f"|- ( A = -oo -> {s} = {m} )"),
            ("e2", "mnfaddpnf" if left else "pnfaddmnf", ""),
            ("e3", "eqtrdi", "e1 e2"),
            ("z1", "0re", ""),
            ("z2", "renepnf", "", "|- ( 0 e. RR -> 0 =/= +oo )"),
            ("z3", "ax-mp", "z1 z2"),
            ("e4", "neeq1d", "e3",
             f"|- ( A = -oo -> ( {s} =/= +oo <-> 0 =/= +oo ) )"),
            ("e5", "mpbiri", "z3 e4"),
            ("e6", "necon2i", "e5"),
            ("e7", "a1i", "e6",
             f"|- ( A e. RR* -> ( {s} = +oo -> A =/= -oo ) )"),
            ("e8", "xaddpnf1" if left else "xaddpnf2", "",
             f"|- ( ( A e. RR* /\\ A =/= -oo ) -> {s} = +oo )"),
            ("e9", "ex", "e8"),
            ("e10", "impbid", "e7 e9"),
        ],
    )


xaddpnf1b = addpnf(
    "xaddpnf1b", "EReal.add__top__iff__ne__bot",
    "Adding plus infinity to an extended real gives plus infinity iff the "
    "extended real is not minus infinity.  Biconditional form of "
    "~ xaddpnf1 .",
    True,
)

SUB = "( A +e -e B )"
xnegsubdi = thm(
    "xnegsubdi", "EReal.neg__sub",
    "Distribution of extended real negation over subtraction.  Unlike "
    "Mathlib, no finiteness hypotheses are needed, because "
    "` ( +oo +e -oo ) = 0 ` here.  Compare ~ xnegdi .",
    f"|- ( {XX} -> -e {SUB} = ( -e A +e B ) )",
    two(XX) + [
        ("nb", "xnegcld", "b"),
        ("s1", "xnegdi", "",
         f"|- ( ( A e. RR* /\\ -e B e. RR* ) -> -e {SUB} = "
         "( -e A +e -e -e B ) )"),
        ("s2", "syl2anc", "a nb s1"),
        ("s3", "xnegneg", "", "|- ( B e. RR* -> -e -e B = B )"),
        ("s4", "syl", "b s3"),
        ("s5", "oveq2d", "s4",
         f"|- ( {XX} -> ( -e A +e -e -e B ) = ( -e A +e B ) )"),
        ("s6", "eqtrd", "s2 s5"),
    ],
)


def subsign(label, lean, text, rel, neg0, last):
    """Returns ` ( ( A +e -e B ) rel 0 <-> A rel B ) `."""
    return thm(
        label, lean, text,
        f"|- ( {XX} -> ( {SUB} {rel} 0 <-> A {rel} B ) )",
        two(XX) + [
            ("na", "xnegcld", "a"),
            ("nb", "xnegcld", "b"),
            ("x", "xaddcld", "a nb"),
            ("t1", neg0, "",
             f"|- ( {SUB} e. RR* -> ( {SUB} {rel} 0 <-> "
             f"0 {rel} -e {SUB} ) )"),
            ("t2", "syl", "x t1"),
            ("t3", "xnegsubdi", "",
             f"|- ( {XX} -> -e {SUB} = ( -e A +e B ) )"),
            ("t4", "xaddcom", "",
             "|- ( ( -e A e. RR* /\\ B e. RR* ) -> ( -e A +e B ) = "
             "( B +e -e A ) )"),
            ("t5", "syl2anc", "na b t4"),
            ("t6", "eqtrd", "t3 t5"),
            ("t7", "breq2d", "t6",
             f"|- ( {XX} -> ( 0 {rel} -e {SUB} <-> "
             f"0 {rel} ( B +e -e A ) ) )"),
            ("t8", "bitrd", "t2 t7"),
        ] + last,
    )


xsuble0 = subsign(
    "xsuble0", "EReal.sub__nonpos",
    "An extended real difference is nonpositive iff the first term is "
    "less than or equal to the second.  Compare ~ xsubge0 .",
    "<_", "xle0neg1",
    [
        ("t9", "xsubge0", "",
         "|- ( ( B e. RR* /\\ A e. RR* ) -> ( 0 <_ ( B +e -e A ) <-> "
         "A <_ B ) )"),
        ("t10", "syl2anc", "b a t9"),
        ("t11", "bitrd", "t8 t10"),
    ],
)

xsublt0 = subsign(
    "xsublt0", "EReal.sub__neg",
    "An extended real difference is negative iff the first term is "
    "less than the second.  Unlike Mathlib, no finiteness hypotheses are "
    "needed.  Compare ~ xposdif .",
    "<", "xlt0neg1",
    [
        ("t9", "xposdif", "",
         f"|- ( {XX} -> ( A < B <-> 0 < ( B +e -e A ) ) )"),
        ("t11", "bitr4d", "t8 t9"),
    ],
)

P4 = "( ( A e. RR* /\\ B e. RR* ) /\\ ( C e. RR* /\\ D e. RR* ) )"
xle2sub = thm(
    "xle2sub", "EReal.sub__le__sub",
    "Subtraction of extended reals is monotone in the first argument and "
    "antitone in the second.  Compare ~ le2sub and ~ xle2add .",
    f"|- ( {P4} -> ( ( A <_ C /\\ D <_ B ) -> "
    "( A +e -e B ) <_ ( C +e -e D ) ) )",
    [
        ("a", "simpll", "", f"|- ( {P4} -> A e. RR* )"),
        ("b", "simplr", "", f"|- ( {P4} -> B e. RR* )"),
        ("c", "simprl", "", f"|- ( {P4} -> C e. RR* )"),
        ("d", "simprr", "", f"|- ( {P4} -> D e. RR* )"),
        ("nb", "xnegcld", "b"),
        ("nd", "xnegcld", "d"),
        ("t1", "xleneg", "",
         "|- ( ( D e. RR* /\\ B e. RR* ) -> ( D <_ B <-> -e B <_ -e D ) )"),
        ("t2", "syl2anc", "d b t1"),
        ("t3", "anbi2d", "t2",
         f"|- ( {P4} -> ( ( A <_ C /\\ D <_ B ) <-> "
         "( A <_ C /\\ -e B <_ -e D ) ) )"),
        ("t4", "xle2add", "",
         "|- ( ( ( A e. RR* /\\ -e B e. RR* ) /\\ ( C e. RR* /\\ "
         "-e D e. RR* ) ) -> ( ( A <_ C /\\ -e B <_ -e D ) -> "
         "( A +e -e B ) <_ ( C +e -e D ) ) )"),
        ("t5", "syl22anc", "a nb c nd t4"),
        ("t6", "sylbid", "t3 t5"),
    ],
)

PL = ("( ( A e. RR* /\\ B e. RR* ) /\\ ( C e. RR* /\\ D e. RR* ) /\\ "
      "( B =/= -oo /\\ D =/= +oo ) )")
Q = f"( {PL} /\\ ( A < C /\\ B <_ D ) )"
QSTEPS = [
    ("a", "simpl1l", "", f"|- ( {Q} -> A e. RR* )"),
    ("b", "simpl1r", "", f"|- ( {Q} -> B e. RR* )"),
    ("c", "simpl2l", "", f"|- ( {Q} -> C e. RR* )"),
    ("d", "simpl2r", "", f"|- ( {Q} -> D e. RR* )"),
    ("bn", "simpl3l", "", f"|- ( {Q} -> B =/= -oo )"),
    ("dn", "simpl3r", "", f"|- ( {Q} -> D =/= +oo )"),
    ("ac", "simprl", "", f"|- ( {Q} -> A < C )"),
    ("bd", "simprr", "", f"|- ( {Q} -> B <_ D )"),
]
xltleadd = thm(
    "xltleadd", "EReal.add__lt__add__of__lt__of__le",
    "Adding a strict and a weak inequality of extended reals gives a strict "
    "inequality, if the weakly compared terms are not minus infinity and "
    "not plus infinity respectively.  Compare ~ xlt2add .",
    f"|- ( {PL} -> ( ( A < C /\\ B <_ D ) -> "
    "( A +e B ) < ( C +e D ) ) )",
    QSTEPS + [
        ("m1", "ngtmnft", "", "|- ( B e. RR* -> ( B = -oo <-> -. -oo < B ) )"),
        ("m2", "necon2abid", "m1"),
        ("m3", "syl", "b m2"),
        ("m4", "mpbird", "bn m3"),
        ("p1", "nltpnft", "", "|- ( D e. RR* -> ( D = +oo <-> -. D < +oo ) )"),
        ("p2", "necon2abid", "p1"),
        ("p3", "syl", "d p2"),
        ("p4", "mpbird", "dn p3"),
        ("mx0", "mnfxr", ""),
        ("mx", "a1i", "mx0", f"|- ( {Q} -> -oo e. RR* )"),
        ("md", "xrltletrd", "mx b d m4 bd"),
        ("r1", "xrrebnd", "",
         "|- ( D e. RR* -> ( D e. RR <-> ( -oo < D /\\ D < +oo ) ) )"),
        ("r2", "syl", "d r1"),
        ("r3", "jca", "md p4"),
        ("dr", "mpbird", "r3 r2"),
        ("r4", "xrre", "",
         "|- ( ( ( B e. RR* /\\ D e. RR ) /\\ ( -oo < B /\\ B <_ D ) ) "
         "-> B e. RR )"),
        ("br", "syl22anc", "b dr m4 bd r4"),
        ("l1", "xltadd1", "",
         "|- ( ( A e. RR* /\\ C e. RR* /\\ B e. RR ) -> ( A < C <-> "
         "( A +e B ) < ( C +e B ) ) )"),
        ("l2", "syl3anc", "a c br l1"),
        ("l3", "mpbid", "ac l2"),
        ("l4", "xleadd2a", "",
         "|- ( ( ( B e. RR* /\\ D e. RR* /\\ C e. RR* ) /\\ B <_ D ) -> "
         "( C +e B ) <_ ( C +e D ) )"),
        ("l5", "syl31anc", "b d c bd l4"),
        ("s1", "xaddcld", "a b"),
        ("s2", "xaddcld", "c b"),
        ("s3", "xaddcld", "c d"),
        ("l6", "xrltletrd", "s1 s2 s3 l3 l5"),
        ("l7", "ex", "l6"),
    ],
)

xltlesub = thm(
    "xltlesub", "EReal.sub__lt__sub__of__lt__of__le",
    "Subtracting a weak inequality of extended reals from a strict one gives "
    "a strict inequality, if the weakly compared terms are not minus "
    "infinity and not plus infinity respectively.  Compare ~ xle2sub .",
    f"|- ( {PL} -> ( ( A < C /\\ B <_ D ) -> "
    "( A +e -e D ) < ( C +e -e B ) ) )",
    QSTEPS + [
        ("nb", "xnegcld", "b"),
        ("nd", "xnegcld", "d"),
        ("q1", "xnegeqmnf", "",
         "|- ( D e. RR* -> ( -e D = -oo <-> D = +oo ) )"),
        ("q2", "necon3bid", "q1"),
        ("q3", "syl", "d q2"),
        ("q4", "mpbird", "dn q3"),
        ("q5", "xnegeqpnf", "",
         "|- ( B e. RR* -> ( -e B = +oo <-> B = -oo ) )"),
        ("q6", "necon3bid", "q5"),
        ("q7", "syl", "b q6"),
        ("q8", "mpbird", "bn q7"),
        ("q9", "xleneg", "",
         "|- ( ( B e. RR* /\\ D e. RR* ) -> ( B <_ D <-> -e D <_ -e B ) )"),
        ("q10", "syl2anc", "b d q9"),
        ("q11", "mpbid", "bd q10"),
        ("j1", "jca", "a nd"),
        ("j2", "jca", "c nb"),
        ("j3", "jca", "q4 q8"),
        ("j4", "xltleadd", "",
         "|- ( ( ( A e. RR* /\\ -e D e. RR* ) /\\ ( C e. RR* /\\ "
         "-e B e. RR* ) /\\ ( -e D =/= -oo /\\ -e B =/= +oo ) ) -> "
         "( ( A < C /\\ -e D <_ -e B ) -> "
         "( A +e -e D ) < ( C +e -e B ) ) )"),
        ("j5", "syl3anc", "j1 j2 j3 j4"),
        ("j6", "jca", "ac q11"),
        ("j7", "mpd", "j6 j5"),
        ("j8", "ex", "j7"),
    ],
)

P3 = "( A e. RR* /\\ B e. RR /\\ C e. RR* )"


def addsub(label, lean, text, rel):
    """Returns ` ( A rel ( C +e -e B ) <-> ( A +e B ) rel C ) `."""
    lem = "xleadd1" if rel == "<_" else "xltadd1"
    return thm(
        label, lean, text,
        f"|- ( {P3} -> ( A {rel} ( C +e -e B ) <-> ( A +e B ) {rel} C ) )",
        [
            ("a", "simp1", "", f"|- ( {P3} -> A e. RR* )"),
            ("b", "simp2", "", f"|- ( {P3} -> B e. RR )"),
            ("c", "simp3", "", f"|- ( {P3} -> C e. RR* )"),
            ("bx", "rexrd", "b"),
            ("nb", "xnegcld", "bx"),
            ("cb", "xaddcld", "c nb"),
            ("t1", lem, "",
             f"|- ( ( A e. RR* /\\ ( C +e -e B ) e. RR* /\\ B e. RR ) -> "
             f"( A {rel} ( C +e -e B ) <-> ( A +e B ) {rel} "
             "( ( C +e -e B ) +e B ) ) )"),
            ("t2", "syl3anc", "a cb b t1"),
            ("t3", "xnpcan", "",
             "|- ( ( C e. RR* /\\ B e. RR ) -> ( ( C +e -e B ) +e B ) = C )"),
            ("t4", "syl2anc", "c b t3"),
            ("t5", "breq2d", "t4",
             f"|- ( {P3} -> ( ( A +e B ) {rel} ( ( C +e -e B ) +e B ) <-> "
             f"( A +e B ) {rel} C ) )"),
            ("t6", "bitrd", "t2 t5"),
        ],
    )


xleaddsub = addsub(
    "xleaddsub", "EReal.le__sub__iff__add__le",
    "Move a real term across an inequality of extended reals.  Mathlib "
    "also allows some infinite terms, but since ` ( -oo +e +oo ) = 0 ` here "
    "the term is required to be real.  Compare ~ leaddsub .",
    "<_",
)

MN = "( A e. RR* /\\ A < 0 )"
xmulmnf1n = thm(
    "xmulmnf1n", "EReal.mul__bot__of__neg",
    "Multiplication of a negative extended real by minus infinity.  Compare "
    "~ xmulpnf1n .",
    f"|- ( {MN} -> ( A *e -oo ) = +oo )",
    [
        ("a", "simpl", "", f"|- ( {MN} -> A e. RR* )"),
        ("p0", "pnfxr", ""),
        ("p", "a1i", "p0", f"|- ( {MN} -> +oo e. RR* )"),
        ("n1", "xnegpnf", ""),
        ("n2", "oveq2i", "n1", "|- ( A *e -e +oo ) = ( A *e -oo )"),
        ("m1", "xmulneg2", "",
         "|- ( ( A e. RR* /\\ +oo e. RR* ) -> ( A *e -e +oo ) = "
         "-e ( A *e +oo ) )"),
        ("m2", "syl2anc", "a p m1"),
        ("m3", "eqtr3id", "n2 m2"),
        ("m4", "xmulpnf1n", "", f"|- ( {MN} -> ( A *e +oo ) = -oo )"),
        ("m5", "xnegeq", "",
         "|- ( ( A *e +oo ) = -oo -> -e ( A *e +oo ) = -e -oo )"),
        ("m6", "syl", "m4 m5"),
        ("m7", "xnegmnf", ""),
        ("m8", "eqtrdi", "m6 m7"),
        ("m9", "eqtrd", "m3 m8"),
    ],
)

ALL = [
    xltnegcon1, xltnegcon2, xnegeq0, xnegeqpnf, xnegeqmnf, xaddpnf1b,
    xnegsubdi, xsuble0, xsublt0, xle2sub, xltleadd, xltlesub, xleaddsub,
    xmulmnf1n,
]
