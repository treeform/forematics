"""Irrational numbers ` ( RR \\ QQ ) ` (Mathlib Irrational).

Closure of the irrationals under negation, reciprocal and rational shifts
and scalings, the case splits for sums and products, roots of irrational
powers, and density of the irrationals, next to ~ irradd and ~ irrmul ."""
AUTHOR = "opus"
MIRR = "Mathlib.NumberTheory.Real.Irrational"
I = "( RR \\ QQ )"


def thm(label, lean, text, concl, steps, dvlines=None):
    """Packs one closed form theorem."""
    d = dict(
        label=label, lean=lean, module=MIRR, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dvlines:
        d["dvlines"] = dvlines
    return d


def finish(ctx, x, a="A"):
    """Closes ` ( ctx -> x e. ( RR \\ QQ ) ) ` from the steps ` re ` (x is
    real), ` na ` ( ` a ` is not rational) and ` imp ` (rationality of x
    gives rationality of ` a ` )."""
    return [
        ("nx", "mtod", "na imp", f"|- ( {ctx} -> -. {x} e. QQ )"),
        ("qed", "eldifd", "re nx"),
    ]


def irrarg(ctx, src):
    """Steps giving ` A e. RR ` , ` A e. CC ` and ` -. A e. QQ ` from the
    step ` src ` stating ` ( ctx -> A e. ( RR \\ QQ ) ) ` ."""
    return [
        ("a0", "eldifi", "", f"|- ( A e. {I} -> A e. RR )"),
        ("a", "syl", f"{src} a0"),
        ("ac", "recnd", "a"),
        ("na0", "eldifn", "", f"|- ( A e. {I} -> -. A e. QQ )"),
        ("na", "syl", f"{src} na0"),
    ]


T1 = f"A e. {I}"

irrne0 = thm(
    "irrne0", "Irrational.ne__zero",
    "An irrational number is not zero.  Compare ~ irradd .",
    f"|- ( {T1} -> A =/= 0 )",
    [
        ("h", "id", "", f"|- ( {T1} -> {T1} )"),
    ] + irrarg(T1, "h") + [
        ("zz", "0zd", "", f"|- ( {T1} -> 0 e. ZZ )"),
        ("zq0", "zq", "", "|- ( 0 e. ZZ -> 0 e. QQ )"),
        ("zq", "syl", "zz zq0"),
        ("n0", "nelne2", "", "|- ( ( 0 e. QQ /\\ -. A e. QQ ) -> 0 =/= A )"),
        ("n", "syl2anc", "zq na n0"),
        ("qed", "necomd", "n"),
    ],
)

U1 = f"( {T1} /\\ -u A e. QQ )"

irrneg = thm(
    "irrneg", "Irrational.neg",
    "The negative of an irrational number is irrational.  Compare ~ irradd "
    "and ~ qnegcl .",
    f"|- ( {T1} -> -u A e. {I} )",
    [
        ("h", "id", "", f"|- ( {T1} -> {T1} )"),
    ] + irrarg(T1, "h") + [
        ("re", "renegcld", "a"),
        ("x", "simpr", "", f"|- ( {U1} -> -u A e. QQ )"),
        ("s0", "qnegcl", "", "|- ( -u A e. QQ -> -u -u A e. QQ )"),
        ("s", "syl", "x s0"),
        ("acu", "adantr", "ac", f"|- ( {U1} -> A e. CC )"),
        ("e", "negnegd", "acu"),
        ("u", "eqeltrrd", "e s"),
        ("imp", "ex", "u"),
    ] + finish(T1, "-u A"),
)

T2 = f"( {T1} /\\ B e. QQ )"


def two(x, ustep):
    """The common part of ~ irrsub and ~ qsubirr ."""
    u = f"( {T2} /\\ {x} e. QQ )"
    return [
        ("h", "simpl", "", f"|- ( {T2} -> {T1} )"),
    ] + irrarg(T2, "h") + [
        ("b", "simpr", "", f"|- ( {T2} -> B e. QQ )"),
        ("br0", "qre", "", "|- ( B e. QQ -> B e. RR )"),
        ("br", "syl", "b br0"),
        ("bc", "recnd", "br"),
        ("x", "simpr", "", f"|- ( {u} -> {x} e. QQ )"),
        ("bu", "adantr", "b", f"|- ( {u} -> B e. QQ )"),
        ("acu", "adantr", "ac", f"|- ( {u} -> A e. CC )"),
        ("bcu", "adantr", "bc", f"|- ( {u} -> B e. CC )"),
    ] + ustep + [
        ("u", "eqeltrrd", "e s"),
        ("imp", "ex", "u"),
    ] + finish(T2, x)


irrsub = thm(
    "irrsub", "Irrational.sub__ratCast",
    "An irrational number minus a rational number is irrational.  Compare "
    "~ irradd .",
    f"|- ( {T2} -> ( A - B ) e. {I} )",
    two("( A - B )", [
        ("re", "resubcld", "a br"),
        ("s0", "qaddcl", "",
         "|- ( ( ( A - B ) e. QQ /\\ B e. QQ ) -> "
         "( ( A - B ) + B ) e. QQ )"),
        ("s", "syl2anc", "x bu s0"),
        ("e", "npcand", "acu bcu"),
    ]),
)

qsubirr = thm(
    "qsubirr", "Irrational.ratCast__sub",
    "A rational number minus an irrational number is irrational.  Compare "
    "~ irradd .",
    f"|- ( {T2} -> ( B - A ) e. {I} )",
    two("( B - A )", [
        ("re", "resubcld", "br a"),
        ("s0", "qsubcl", "",
         "|- ( ( B e. QQ /\\ ( B - A ) e. QQ ) -> "
         "( B - ( B - A ) ) e. QQ )"),
        ("s", "syl2anc", "bu x s0"),
        ("e", "nncand", "bcu acu"),
    ]),
)

T3 = f"( {T1} /\\ B e. QQ /\\ B =/= 0 )"
U3 = f"( {T3} /\\ ( A / B ) e. QQ )"

irrdiv = thm(
    "irrdiv", "Irrational.div__ratCast",
    "An irrational number divided by a nonzero rational number is "
    "irrational.  Compare ~ irrmul .",
    f"|- ( {T3} -> ( A / B ) e. {I} )",
    [
        ("h", "simp1", "", f"|- ( {T3} -> {T1} )"),
    ] + irrarg(T3, "h") + [
        ("b", "simp2", "", f"|- ( {T3} -> B e. QQ )"),
        ("b0", "simp3", "", f"|- ( {T3} -> B =/= 0 )"),
        ("br0", "qre", "", "|- ( B e. QQ -> B e. RR )"),
        ("br", "syl", "b br0"),
        ("bc", "recnd", "br"),
        ("re", "redivcld", "a br b0"),
        ("x", "simpr", "", f"|- ( {U3} -> ( A / B ) e. QQ )"),
        ("bu", "adantr", "b", f"|- ( {U3} -> B e. QQ )"),
        ("acu", "adantr", "ac", f"|- ( {U3} -> A e. CC )"),
        ("bcu", "adantr", "bc", f"|- ( {U3} -> B e. CC )"),
        ("b0u", "adantr", "b0", f"|- ( {U3} -> B =/= 0 )"),
        ("s0", "qmulcl", "",
         "|- ( ( ( A / B ) e. QQ /\\ B e. QQ ) -> "
         "( ( A / B ) x. B ) e. QQ )"),
        ("s", "syl2anc", "x bu s0"),
        ("e", "divcan1d", "acu bcu b0u"),
        ("u", "eqeltrrd", "e s"),
        ("imp", "ex", "u"),
    ] + finish(T3, "( A / B )"),
)

U4 = f"( {T1} /\\ ( 1 / A ) e. QQ )"

irrrec = thm(
    "irrrec", "Irrational.inv",
    "The reciprocal of an irrational number is irrational.  Compare "
    "~ qreccl .",
    f"|- ( {T1} -> ( 1 / A ) e. {I} )",
    [
        ("h", "id", "", f"|- ( {T1} -> {T1} )"),
    ] + irrarg(T1, "h") + [
        ("a00", "irrne0", "", f"|- ( {T1} -> A =/= 0 )"),
        ("a00h", "syl", "h a00"),
        ("re", "rereccld", "a a00h"),
        ("x", "simpr", "", f"|- ( {U4} -> ( 1 / A ) e. QQ )"),
        ("acu", "adantr", "ac", f"|- ( {U4} -> A e. CC )"),
        ("a0u", "adantr", "a00h", f"|- ( {U4} -> A =/= 0 )"),
        ("r0", "recne0d", "acu a0u"),
        ("s0", "qreccl", "",
         "|- ( ( ( 1 / A ) e. QQ /\\ ( 1 / A ) =/= 0 ) -> "
         "( 1 / ( 1 / A ) ) e. QQ )"),
        ("s", "syl2anc", "x r0 s0"),
        ("e", "recrecd", "acu a0u"),
        ("u", "eqeltrrd", "e s"),
        ("imp", "ex", "u"),
    ] + finish(T1, "( 1 / A )"),
)


def cases(label, lean, text, op, ref, cancel, extra):
    """Case split: if ` ( A op B ) ` is irrational then ` A ` or ` B ` is."""
    t = f"( A e. RR /\\ B e. RR /\\ ( A {op} B ) e. {I} )"
    c1 = f"( {t} /\\ A e. QQ )"
    c2 = f"( {t} /\\ -. A e. QQ )"
    disj = f"( A e. {I} \\/ B e. {I} )"
    x = f"( A {op} B )"
    return thm(
        label, lean, text, f"|- ( {t} -> {disj} )",
        [
            ("p", "simpl3", "", f"|- ( {c1} -> {x} e. {I} )"),
            ("aq", "simpr", "", f"|- ( {c1} -> A e. QQ )"),
            ("ar1", "simpl1", "", f"|- ( {c1} -> A e. RR )"),
            ("br1", "simpl2", "", f"|- ( {c1} -> B e. RR )"),
            ("ac", "recnd", "ar1"),
            ("bc", "recnd", "br1"),
        ] + extra + [
            ("e", cancel, cancel_hyps(op)),
            ("f", "eqeltrrd", "e d"),
            ("g", "olcd", "f", f"|- ( {c1} -> {disj} )"),
            ("ar2", "simpl1", "", f"|- ( {c2} -> A e. RR )"),
            ("nq", "simpr", "", f"|- ( {c2} -> -. A e. QQ )"),
            ("ai", "eldifd", "ar2 nq"),
            ("k", "orcd", "ai", f"|- ( {c2} -> {disj} )"),
            ("qed", "pm2.61dan", "g k"),
        ],
    )


def cancel_hyps(op):
    """Hypotheses of ~ pncan2d or ~ divcan3d ."""
    return "ac bc" if op == "+" else "bc ac a0"


irraddcases = cases(
    "irraddcases", "Irrational.add__cases",
    "If a sum of real numbers is irrational, one of the summands is "
    "irrational.  Compare ~ irradd .",
    "+", None, "pncan2d",
    [
        ("d0", "irrsub", "",
         f"|- ( ( ( A + B ) e. {I} /\\ A e. QQ ) -> "
         f"( ( A + B ) - A ) e. {I} )"),
        ("d", "syl2anc", "p aq d0"),
    ],
)

irrmulcases = cases(
    "irrmulcases", "Irrational.mul__cases",
    "If a product of real numbers is irrational, one of the factors is "
    "irrational.  Compare ~ irrmul .",
    "x.", None, "divcan3d",
    [
        ("pn0", "irrne0", "", f"|- ( ( A x. B ) e. {I} -> ( A x. B ) =/= 0 )"),
        ("pn", "syl", "p pn0"),
        ("nb", "mulne0bd", "ac bc"),
        ("nb2", "mpbird", "pn nb"),
        ("a0", "simpld", "nb2"),
        ("d0", "irrdiv", "",
         f"|- ( ( ( A x. B ) e. {I} /\\ A e. QQ /\\ A =/= 0 ) -> "
         f"( ( A x. B ) / A ) e. {I} )"),
        ("d", "syl3anc", "p aq a0 d0"),
    ],
)

T5 = f"( A e. RR /\\ N e. NN0 /\\ ( A ^ N ) e. {I} )"
U5 = f"( {T5} /\\ A e. QQ )"

irrofexp = thm(
    "irrofexp", "Irrational.of__pow",
    "If a power of a real number is irrational, the number is irrational.  "
    "Compare ~ qexpcl .",
    f"|- ( {T5} -> A e. {I} )",
    [
        ("re", "simp1", "", f"|- ( {T5} -> A e. RR )"),
        ("p", "simp3", "", f"|- ( {T5} -> ( A ^ N ) e. {I} )"),
        ("np0", "eldifn", "", f"|- ( ( A ^ N ) e. {I} -> -. ( A ^ N ) e. QQ )"),
        ("na", "syl", "p np0"),
        ("aq", "simpr", "", f"|- ( {U5} -> A e. QQ )"),
        ("n", "simpl2", "", f"|- ( {U5} -> N e. NN0 )"),
        ("s0", "qexpcl", "",
         "|- ( ( A e. QQ /\\ N e. NN0 ) -> ( A ^ N ) e. QQ )"),
        ("u", "syl2anc", "aq n s0"),
        ("imp", "ex", "u"),
        ("nx", "mtod", "na imp", f"|- ( {T5} -> -. A e. QQ )"),
        ("qed", "eldifd", "re nx"),
    ],
)

S = "( sqrt ` 2 )"
T6 = "( A e. RR /\\ B e. RR /\\ A < B )"
U6 = f"( {T6} /\\ y e. QQ )"
X = f"( {S} + y )"
P = f"( A < {X} /\\ {X} < B )"
QB = f"( ( A - {S} ) < y /\\ y < ( B - {S} ) )"
E = f"E. x e. {I} ( A < x /\\ x < B )"

irrbtwn = thm(
    "irrbtwn", "exists__irrational__btwn",
    "Between two real numbers there is an irrational number.  Compare "
    "~ qbtwnre .",
    f"|- ( {T6} -> {E} )",
    [
        ("s1", "resqrtcl", "", f"|- ( ( 2 e. RR /\\ 0 <_ 2 ) -> {S} e. RR )"),
        ("s2", "2re", ""),
        ("s3", "0le2", ""),
        ("s4", "mp2an", "s2 s3 s1"),
        ("s5", "sqrt2irr", ""),
        ("s6", "neli", "s5"),
        ("s7", "eldif", "", f"|- ( {S} e. {I} <-> ( {S} e. RR /\\ -. {S} e. QQ ) )"),
        ("si", "mpbir2an", "s4 s6 s7"),
        ("a", "simp1", "", f"|- ( {T6} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {T6} -> B e. RR )"),
        ("lt", "simp3", "", f"|- ( {T6} -> A < B )"),
        ("sr", "a1i", "s4", f"|- ( {T6} -> {S} e. RR )"),
        ("as", "resubcld", "a sr"),
        ("bs", "resubcld", "b sr"),
        ("l2", "ltsub1dd", "a b sr lt"),
        ("ex0", "qbtwnre", "",
         f"|- ( ( ( A - {S} ) e. RR /\\ ( B - {S} ) e. RR /\\ "
         f"( A - {S} ) < ( B - {S} ) ) -> E. y e. QQ {QB} )"),
        ("ex", "syl3anc", "as bs l2 ex0"),
        ("yq", "simpr", "", f"|- ( {U6} -> y e. QQ )"),
        ("siu", "a1i", "si", f"|- ( {U6} -> {S} e. {I} )"),
        ("sy0", "irradd", "",
         f"|- ( ( {S} e. {I} /\\ y e. QQ ) -> {X} e. {I} )"),
        ("sy", "syl2anc", "siu yq sy0"),
        ("yr0", "qre", "", "|- ( y e. QQ -> y e. RR )"),
        ("yr", "syl", "yq yr0"),
        ("au", "simpl1", "", f"|- ( {U6} -> A e. RR )"),
        ("bu", "simpl2", "", f"|- ( {U6} -> B e. RR )"),
        ("su", "a1i", "s4", f"|- ( {U6} -> {S} e. RR )"),
        ("c10", "ltsubadd2", "",
         f"|- ( ( A e. RR /\\ {S} e. RR /\\ y e. RR ) -> "
         f"( ( A - {S} ) < y <-> A < {X} ) )"),
        ("c1", "syl3anc", "au su yr c10"),
        ("c20", "ltaddsub2", "",
         f"|- ( ( {S} e. RR /\\ y e. RR /\\ B e. RR ) -> "
         f"( {X} < B <-> y < ( B - {S} ) ) )"),
        ("c2", "syl3anc", "su yr bu c20"),
        ("c2r", "bicomd", "c2"),
        ("c3", "anbi12d", "c1 c2r"),
        ("h1", "breq2", "", f"|- ( x = {X} -> ( A < x <-> A < {X} ) )"),
        ("h2", "breq1", "", f"|- ( x = {X} -> ( x < B <-> {X} < B ) )"),
        ("h", "anbi12d", "h1 h2"),
        ("rc", "rspcev", "h", f"|- ( ( {X} e. {I} /\\ {P} ) -> {E} )"),
        ("w1", "sylan", "sy rc"),
        ("w2", "ex", "w1"),
        ("w3", "sylbid", "c3 w2"),
        ("w4", "rexlimdva", "w3"),
        ("qed", "mpd", "ex w4"),
    ],
    dvlines=["$d x y $.", "$d x A $.", "$d x B $.", "$d y A $.",
             "$d y B $."],
)

ALL = [
    irrne0, irrneg, irrsub, qsubirr, irrdiv, irrrec, irraddcases,
    irrmulcases, irrofexp, irrbtwn,
]
