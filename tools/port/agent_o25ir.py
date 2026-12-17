"""Irrational numbers ` ( RR \\ QQ ) ` (Mathlib Irrational), round 25.

Inequality with rationals, integers and one, the negation, reciprocal and
rational shift equivalences, the division case split, the reciprocal of an
irrational times a rational, and roots of integer powers, next to
~ irrrec and ~ irrofexp ."""
AUTHOR = "opus"
MIRR = "Mathlib.NumberTheory.Real.Irrational"
I = "( RR \\ QQ )"


def thm(label, lean, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=MIRR, text=text, hyps=[],
        concl=concl, steps=steps,
    )


T1 = f"A e. {I}"
TQ = f"( {T1} /\\ B e. QQ )"

irrneq = thm(
    "irrneq", "Irrational.ne__rat",
    "An irrational number is different from every rational number.  "
    "Compare ~ irrne0 .",
    f"|- ( {TQ} -> A =/= B )",
    [
        ("a", "simpl", "", f"|- ( {TQ} -> {T1} )"),
        ("na0", "eldifn", "", f"|- ( {T1} -> -. A e. QQ )"),
        ("na", "syl", "a na0"),
        ("b", "simpr", "", f"|- ( {TQ} -> B e. QQ )"),
        ("n0", "nelne2", "", "|- ( ( B e. QQ /\\ -. A e. QQ ) -> B =/= A )"),
        ("n", "syl2anc", "b na n0"),
        ("qed", "necomd", "n"),
    ],
)

TZ = f"( {T1} /\\ N e. ZZ )"

irrnez = thm(
    "irrnez", "Irrational.ne__int",
    "An irrational number is different from every integer.",
    f"|- ( {TZ} -> A =/= N )",
    [
        ("a", "simpl", "", f"|- ( {TZ} -> {T1} )"),
        ("z", "simpr", "", f"|- ( {TZ} -> N e. ZZ )"),
        ("zq0", "zq", "", "|- ( N e. ZZ -> N e. QQ )"),
        ("q", "syl", "z zq0"),
        ("r0", "irrneq", "", f"|- ( ( {T1} /\\ N e. QQ ) -> A =/= N )"),
        ("qed", "syl2anc", "a q r0"),
    ],
)

TN = f"( {T1} /\\ N e. NN0 )"

irrnenn0 = thm(
    "irrnenn0", "Irrational.ne__nat",
    "An irrational number is different from every nonnegative integer.",
    f"|- ( {TN} -> A =/= N )",
    [
        ("a", "simpl", "", f"|- ( {TN} -> {T1} )"),
        ("n", "simpr", "", f"|- ( {TN} -> N e. NN0 )"),
        ("z", "nn0zd", "n"),
        ("r0", "irrnez", "", f"|- ( {TZ} -> A =/= N )"),
        ("qed", "syl2anc", "a z r0"),
    ],
)

irrne1 = thm(
    "irrne1", "Irrational.ne__one",
    "An irrational number is not one.  Compare ~ irrne0 .",
    f"|- ( {T1} -> A =/= 1 )",
    [
        ("a", "id", "", f"|- ( {T1} -> {T1} )"),
        ("z", "1zzd", "", f"|- ( {T1} -> 1 e. ZZ )"),
        ("r0", "irrnez", "", f"|- ( ( {T1} /\\ 1 e. ZZ ) -> A =/= 1 )"),
        ("qed", "syl2anc", "a z r0"),
    ],
)


def iff(ph, x, ac, inner, outer, eq):
    """Steps proving ` ( ph -> ( x e. I <-> A e. I ) ) ` from ` inner `
    (sending x to the term ` eq ` rewrites to ` A ` ) and ` outer `
    (sending ` A ` to ` x ` ), both closed forms without context."""
    return [
        ("e", eq[0], ac),
        ("e2", "eleq1d", "e",
         f"|- ( {ph} -> ( {eq[1]} e. {I} <-> A e. {I} ) )"),
        ("i1", inner, "", f"|- ( {x} e. {I} -> {eq[1]} e. {I} )"),
        ("i1a", "a1i", "i1",
         f"|- ( {ph} -> ( {x} e. {I} -> {eq[1]} e. {I} ) )"),
        ("f", "sylibd", "i1a e2"),
        ("i2", outer, "", f"|- ( {T1} -> {x} e. {I} )"),
        ("i2a", "a1i", "i2", f"|- ( {ph} -> ( {T1} -> {x} e. {I} ) )"),
        ("qed", "impbid", "f i2a"),
    ]


irrnegb = thm(
    "irrnegb", "irrational__neg__iff",
    "A real number is irrational if and only if its negative is.  "
    "Compare ~ irrneg .",
    f"|- ( A e. RR -> ( -u A e. {I} <-> {T1} ) )",
    [
        ("ac", "recn", "", "|- ( A e. RR -> A e. CC )"),
    ] + iff("A e. RR", "-u A", "ac", "irrneg", "irrneg",
            ("negnegd", "-u -u A")),
)

H0 = "( A e. RR /\\ A =/= 0 )"

irrrecb = thm(
    "irrrecb", "irrational__inv__iff",
    "A nonzero real number is irrational if and only if its reciprocal "
    "is.  Compare ~ irrrec .",
    f"|- ( {H0} -> ( ( 1 / A ) e. {I} <-> {T1} ) )",
    [
        ("ar", "simpl", "", f"|- ( {H0} -> A e. RR )"),
        ("ac", "recnd", "ar"),
        ("a0", "simpr", "", f"|- ( {H0} -> A =/= 0 )"),
    ] + iff(H0, "( 1 / A )", "ac a0", "irrrec", "irrrec",
            ("recrecd", "( 1 / ( 1 / A ) )")),
)

HQ = "( A e. RR /\\ B e. QQ )"


def shift(label, lean, text, op, inner, outer, cancel):
    """Irrationality of ` ( A op B ) ` for a rational ` B ` ."""
    x = f"( A {op} B )"
    back = "+" if op == "-" else "-"
    y = f"( {x} {back} B )"
    u1 = f"( {HQ} /\\ {x} e. {I} )"
    u2 = f"( {HQ} /\\ {T1} )"
    return thm(
        label, lean, text,
        f"|- ( {HQ} -> ( {x} e. {I} <-> {T1} ) )",
        [
            ("ar", "simpl", "", f"|- ( {HQ} -> A e. RR )"),
            ("ac", "recnd", "ar"),
            ("b", "simpr", "", f"|- ( {HQ} -> B e. QQ )"),
            ("bc0", "qcn", "", "|- ( B e. QQ -> B e. CC )"),
            ("bc", "syl", "b bc0"),
            ("x", "simpr", "", f"|- ( {u1} -> {x} e. {I} )"),
            ("bu", "simplr", "", f"|- ( {u1} -> B e. QQ )"),
            ("s0", inner, "",
             f"|- ( ( {x} e. {I} /\\ B e. QQ ) -> {y} e. {I} )"),
            ("s", "syl2anc", "x bu s0"),
            ("acu", "adantr", "ac", f"|- ( {u1} -> A e. CC )"),
            ("bcu", "adantr", "bc", f"|- ( {u1} -> B e. CC )"),
            ("e", cancel, "acu bcu"),
            ("f0", "eqeltrrd", "e s", f"|- ( {u1} -> {T1} )"),
            ("f", "ex", "f0"),
            ("y", "simpr", "", f"|- ( {u2} -> {T1} )"),
            ("bv", "simplr", "", f"|- ( {u2} -> B e. QQ )"),
            ("t0", outer, "", f"|- ( {TQ} -> {x} e. {I} )"),
            ("t", "syl2anc", "y bv t0"),
            ("g", "ex", "t"),
            ("qed", "impbid", "f g"),
        ],
    )


irraddqb = shift(
    "irraddqb", "irrational__add__ratCast__iff",
    "A real number plus a rational number is irrational if and only if the "
    "real number is.  Compare ~ irradd .",
    "+", "irrsub", "irradd", "pncand",
)

irrsubqb = shift(
    "irrsubqb", "irrational__sub__ratCast__iff",
    "A real number minus a rational number is irrational if and only if the "
    "real number is.  Compare ~ irrsub .",
    "-", "irradd", "irrsub", "npcand",
)

H3 = "( A e. RR /\\ B e. RR /\\ B =/= 0 )"
TD = f"( {H3} /\\ ( A / B ) e. {I} )"
DISJ = f"( {T1} \\/ B e. {I} )"

irrdivcases = thm(
    "irrdivcases", "Irrational.div__cases",
    "If a quotient of real numbers is irrational, then the dividend or the "
    "divisor is irrational.  Compare ~ irrmulcases .",
    f"|- ( {TD} -> {DISJ} )",
    [
        ("ar", "simpl1", "", f"|- ( {TD} -> A e. RR )"),
        ("br", "simpl2", "", f"|- ( {TD} -> B e. RR )"),
        ("b0", "simpl3", "", f"|- ( {TD} -> B =/= 0 )"),
        ("ac", "recnd", "ar"),
        ("bc", "recnd", "br"),
        ("rr", "rereccld", "br b0"),
        ("d", "simpr", "", f"|- ( {TD} -> ( A / B ) e. {I} )"),
        ("e", "divrecd", "ac bc b0"),
        ("m", "eqeltrrd", "e d"),
        ("c0", "irrmulcases", "",
         f"|- ( ( A e. RR /\\ ( 1 / B ) e. RR /\\ "
         f"( A x. ( 1 / B ) ) e. {I} ) -> "
         f"( {T1} \\/ ( 1 / B ) e. {I} ) )"),
        ("c", "syl3anc", "ar rr m c0"),
        ("rb0", "irrrecb", "",
         f"|- ( ( B e. RR /\\ B =/= 0 ) -> "
         f"( ( 1 / B ) e. {I} <-> B e. {I} ) )"),
        ("rb", "syl2anc", "br b0 rb0"),
        ("o", "orbi2d", "rb",
         f"|- ( {TD} -> ( ( {T1} \\/ ( 1 / B ) e. {I} ) <-> {DISJ} ) )"),
        ("qed", "mpbid", "c o"),
    ],
)

T3 = f"( {T1} /\\ B e. QQ /\\ B =/= 0 )"

qdivirr = thm(
    "qdivirr", "Irrational.ratCast__div",
    "A nonzero rational number divided by an irrational number is "
    "irrational.  Compare ~ irrdiv .",
    f"|- ( {T3} -> ( B / A ) e. {I} )",
    [
        ("h", "simp1", "", f"|- ( {T3} -> {T1} )"),
        ("ar0", "eldifi", "", f"|- ( {T1} -> A e. RR )"),
        ("ar", "syl", "h ar0"),
        ("ac", "recnd", "ar"),
        ("a00", "irrne0", "", f"|- ( {T1} -> A =/= 0 )"),
        ("a0", "syl", "h a00"),
        ("b", "simp2", "", f"|- ( {T3} -> B e. QQ )"),
        ("b0", "simp3", "", f"|- ( {T3} -> B =/= 0 )"),
        ("bc0", "qcn", "", "|- ( B e. QQ -> B e. CC )"),
        ("bc", "syl", "b bc0"),
        ("r", "irrrec", "", f"|- ( {T1} -> ( 1 / A ) e. {I} )"),
        ("rh", "syl", "h r"),
        ("m0", "irrmul", "",
         f"|- ( ( ( 1 / A ) e. {I} /\\ B e. QQ /\\ B =/= 0 ) -> "
         f"( ( 1 / A ) x. B ) e. {I} )"),
        ("m", "syl3anc", "rh b b0 m0"),
        ("rc", "reccld", "ac a0"),
        ("e1", "divrecd", "bc ac a0"),
        ("e2", "mulcomd", "bc rc"),
        ("e", "eqtrd", "e1 e2"),
        ("qed", "eqeltrd", "e m"),
    ],
)

H4 = "( B e. QQ /\\ A e. RR /\\ A =/= 0 )"
TR = f"( {H4} /\\ ( B / A ) e. {I} )"

irrofqdiv = thm(
    "irrofqdiv", "Irrational.of__ratCast__div",
    "If a rational number divided by a nonzero real number is irrational, "
    "then the real number is irrational.  Compare ~ irrdivcases .",
    f"|- ( {TR} -> {T1} )",
    [
        ("bq", "simpl1", "", f"|- ( {TR} -> B e. QQ )"),
        ("ar", "simpl2", "", f"|- ( {TR} -> A e. RR )"),
        ("a0", "simpl3", "", f"|- ( {TR} -> A =/= 0 )"),
        ("bq0", "qre", "", "|- ( B e. QQ -> B e. RR )"),
        ("br", "syl", "bq bq0"),
        ("h3", "3jca", "br ar a0",
         f"|- ( {TR} -> ( B e. RR /\\ A e. RR /\\ A =/= 0 ) )"),
        ("d", "simpr", "", f"|- ( {TR} -> ( B / A ) e. {I} )"),
        ("c0", "irrdivcases", "",
         f"|- ( ( ( B e. RR /\\ A e. RR /\\ A =/= 0 ) /\\ "
         f"( B / A ) e. {I} ) -> ( B e. {I} \\/ {T1} ) )"),
        ("c", "syl2anc", "h3 d c0"),
        ("nb0", "elndif", "", f"|- ( B e. QQ -> -. B e. {I} )"),
        ("nb", "syl", "bq nb0"),
        ("o", "ord", "c"),
        ("qed", "mpd", "nb o"),
    ],
)

H5 = "( A e. RR /\\ A =/= 0 /\\ N e. ZZ )"
TP = f"( {H5} /\\ ( A ^ N ) e. {I} )"
UP = f"( {TP} /\\ A e. QQ )"

irrofexpz = thm(
    "irrofexpz", "Irrational.of__zpow",
    "If an integer power of a nonzero real number is irrational, then the "
    "number is irrational.  Compare ~ irrofexp .",
    f"|- ( {TP} -> {T1} )",
    [
        ("ar", "simpl1", "", f"|- ( {TP} -> A e. RR )"),
        ("a0", "simpl2", "", f"|- ( {TP} -> A =/= 0 )"),
        ("n", "simpl3", "", f"|- ( {TP} -> N e. ZZ )"),
        ("d", "simpr", "", f"|- ( {TP} -> ( A ^ N ) e. {I} )"),
        ("nd0", "eldifn", "",
         f"|- ( ( A ^ N ) e. {I} -> -. ( A ^ N ) e. QQ )"),
        ("nd", "syl", "d nd0"),
        ("x", "simpr", "", f"|- ( {UP} -> A e. QQ )"),
        ("a0u", "adantr", "a0", f"|- ( {UP} -> A =/= 0 )"),
        ("nu", "adantr", "n", f"|- ( {UP} -> N e. ZZ )"),
        ("q0", "qexpclz", "",
         "|- ( ( A e. QQ /\\ A =/= 0 /\\ N e. ZZ ) -> ( A ^ N ) e. QQ )"),
        ("q", "syl3anc", "x a0u nu q0"),
        ("imp", "ex", "q"),
        ("na", "mtod", "nd imp", f"|- ( {TP} -> -. A e. QQ )"),
        ("qed", "eldifd", "ar na"),
    ],
)

ALL = [
    irrneq, irrnez, irrnenn0, irrne1, irrnegb, irrrecb, irraddqb, irrsubqb,
    irrdivcases, qdivirr, irrofqdiv, irrofexpz,
]
