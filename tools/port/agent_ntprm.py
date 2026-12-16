"""Primes and parity on the integers (Mathlib Nat.Prime, Int parity)."""
AUTHOR = "opus"
MPB = "Mathlib.Data.Nat.Prime.Basic"
MGCD = "Mathlib.Algebra.GCDMonoid.Basic"
MFAC = "Mathlib.Data.Nat.Prime.Factorial"
MEVEN = "Mathlib.Algebra.Group.Int.Even"
MPAR = "Mathlib.Algebra.Ring.Int.Parity"


def h(var, cls="ZZ"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


def ad(name, hyp, ctx, stmt):
    """Returns an adantr step weakening ` ( ph -> stmt ) ` to a context."""
    return (name, "adantr", hyp, f"|- ( {ctx} -> {stmt} )")


def dvdstr(name, k, m, n, hk, hm, hn, h2):
    """Returns steps for ` ( ph -> ( k || m -> k || n ) ) ` from
    ` ( ph -> m || n ) `."""
    return [
        (name + "0", "dvdstr", "",
         f"|- ( ( {k} e. ZZ /\\ {m} e. ZZ /\\ {n} e. ZZ ) -> ( ( {k} || {m} "
         f"/\\ {m} || {n} ) -> {k} || {n} ) )"),
        (name + "1", "syl3anc", f"{hk} {hm} {hn} {name}0"),
        (name, "mpan2d", f"{h2} {name}1"),
    ]


PMN = [("p", h("P", "Prime")), ("m", h("M")), ("n", h("N"))]
L = "( M lcm N )"
prmdvdslcmd = thm(
    "prmdvdslcmd", "Prime.dvd__lcm", MGCD,
    "A prime divides the lcm of two integers if and only if it divides one "
    "of them.  Compare ~ euclemma .",
    PMN,
    f"|- ( ph -> ( P || {L} <-> ( P || M \\/ P || N ) ) )",
    [
        ("pz", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pzz", "syl", "p pz"),
        ("lc", "lcmcl", "",
         f"|- ( ( M e. ZZ /\\ N e. ZZ ) -> {L} e. NN0 )"),
        ("ln", "syl2anc", "m n lc"),
        ("lz", "nn0zd", "ln"),
        ("mn", "zmulcld", "m n"),
        ("a0", "dvdsmul1", "",
         "|- ( ( M e. ZZ /\\ N e. ZZ ) -> M || ( M x. N ) )"),
        ("a1", "syl2anc", "m n a0"),
        ("b0", "dvdsmul2", "",
         "|- ( ( M e. ZZ /\\ N e. ZZ ) -> N || ( M x. N ) )"),
        ("b1", "syl2anc", "m n b0"),
        ("c0", "lcmdvds", "",
         "|- ( ( ( M x. N ) e. ZZ /\\ M e. ZZ /\\ N e. ZZ ) -> ( ( M || "
         f"( M x. N ) /\\ N || ( M x. N ) ) -> {L} || ( M x. N ) ) )"),
        ("c1", "syl3anc", "mn m n c0"),
        ("c2", "jca", "a1 b1"),
        ("c3", "mpd", "c2 c1"),
    ] + dvdstr("f1", "P", L, "( M x. N )", "pzz", "lz", "mn", "c3") + [
        ("e0", "euclemma", "",
         "|- ( ( P e. Prime /\\ M e. ZZ /\\ N e. ZZ ) -> ( P || ( M x. N ) "
         "<-> ( P || M \\/ P || N ) ) )"),
        ("e1", "syl3anc", "p m n e0"),
        ("fw", "sylibd", "f1 e1"),
        ("d0", "dvdslcm", "",
         f"|- ( ( M e. ZZ /\\ N e. ZZ ) -> ( M || {L} /\\ N || {L} ) )"),
        ("d1", "syl2anc", "m n d0"),
        ("dl", "simpld", "d1"),
        ("dr", "simprd", "d1"),
    ] + dvdstr("g1", "P", "M", L, "pzz", "m", "lz", "dl")
    + dvdstr("g2", "P", "N", L, "pzz", "n", "lz", "dr") + [
        ("bw", "jaod", "g1 g2"),
        ("qed", "impbid", "fw bw"),
    ],
)

AB = "( A x. B )"
DISJ = "( ( A e. Prime /\\ B = 1 ) \\/ ( B e. Prime /\\ A = 1 ) )"
X1 = "( ph /\\ ( A e. Prime /\\ B = 1 ) )"
X2 = "( ph /\\ ( B e. Prime /\\ A = 1 ) )"
Y = f"( ph /\\ {AB} e. Prime )"
Z1 = f"( {Y} /\\ A = {AB} )"
Z2 = f"( {Y} /\\ A = 1 )"
mulprmbd = thm(
    "mulprmbd", "Nat.prime__mul__iff", MPB,
    "A product of two positive integers is prime if and only if one factor "
    "is prime and the other is one.  Compare ~ 2mulprm and ~ nprm .",
    [("a", h("A", "NN")), ("b", h("B", "NN"))],
    f"|- ( ph -> ( {AB} e. Prime <-> {DISJ} ) )",
    [
        ("ac", "nncnd", "a"),
        ("bc", "nncnd", "b"),
        ("x1", "simprr", "", f"|- ( {X1} -> B = 1 )"),
        ("x2", "oveq2d", "x1", f"|- ( {X1} -> {AB} = ( A x. 1 ) )"),
        ad("x3", "ac", X1, "A e. CC"),
        ("x4", "mulridd", "x3"),
        ("x5", "eqtrd", "x2 x4"),
        ("x6", "simprl", "", f"|- ( {X1} -> A e. Prime )"),
        ("x7", "eqeltrd", "x5 x6"),
        ("x8", "ex", "x7"),
        ("y1", "simprr", "", f"|- ( {X2} -> A = 1 )"),
        ("y2", "oveq1d", "y1", f"|- ( {X2} -> {AB} = ( 1 x. B ) )"),
        ad("y3", "bc", X2, "B e. CC"),
        ("y4", "mullidd", "y3"),
        ("y5", "eqtrd", "y2 y4"),
        ("y6", "simprl", "", f"|- ( {X2} -> B e. Prime )"),
        ("y7", "eqeltrd", "y5 y6"),
        ("y8", "ex", "y7"),
        ("bw", "jaod", "x8 y8"),
        ("w0", "simpr", "", f"|- ( {Y} -> {AB} e. Prime )"),
        ad("wa", "a", Y, "A e. NN"),
        ad("wb", "b", Y, "B e. NN"),
        ("waz", "nnzd", "wa"),
        ("wbz", "nnzd", "wb"),
        ("w1", "dvdsmul1", "",
         f"|- ( ( A e. ZZ /\\ B e. ZZ ) -> A || {AB} )"),
        ("w2", "syl2anc", "waz wbz w1"),
        ("w3", "dvdsprime", "",
         f"|- ( ( {AB} e. Prime /\\ A e. NN ) -> ( A || {AB} <-> "
         f"( A = {AB} \\/ A = 1 ) ) )"),
        ("w4", "syl2anc", "w0 wa w3"),
        ("w5", "mpbid", "w2 w4"),
        ("z0", "simpr", "", f"|- ( {Z1} -> A = {AB} )"),
        ad("za", "wa", Z1, "A e. NN"),
        ad("zb", "wb", Z1, "B e. NN"),
        ad("zp", "w0", Z1, f"{AB} e. Prime"),
        ("zac", "nncnd", "za"),
        ("zbc", "nncnd", "zb"),
        ("za0", "nnne0d", "za"),
        ("z1c", "1cnd", "", f"|- ( {Z1} -> 1 e. CC )"),
        ("z1", "eqcomd", "z0"),
        ("z2", "mulridd", "zac"),
        ("z3", "eqtr4d", "z1 z2"),
        ("z4", "mulcanad", "zbc z1c zac za0 z3"),
        ("z5", "eqeltrd", "z0 zp"),
        ("z6", "jca", "z5 z4"),
        ("c1", "orcd", "z6", f"|- ( {Z1} -> {DISJ} )"),
        ("v0", "simpr", "", f"|- ( {Z2} -> A = 1 )"),
        ad("vb", "wb", Z2, "B e. NN"),
        ad("vp", "w0", Z2, f"{AB} e. Prime"),
        ("vbc", "nncnd", "vb"),
        ("v1", "oveq1d", "v0", f"|- ( {Z2} -> {AB} = ( 1 x. B ) )"),
        ("v2", "mullidd", "vbc"),
        ("v3", "eqtrd", "v1 v2"),
        ("v4", "eqeltrrd", "v3 vp"),
        ("v5", "jca", "v4 v0"),
        ("c2", "olcd", "v5", f"|- ( {Z2} -> {DISJ} )"),
        ("w6", "mpjaodan", "c1 c2 w5"),
        ("fw", "ex", "w6"),
        ("qed", "impbid", "fw bw"),
    ],
)

N0 = "( ph /\\ N = 0 )"
N2 = "( ph /\\ N e. ( ZZ>= ` 2 ) )"
expprmeq1d = thm(
    "expprmeq1d", "Nat.Prime.eq__one__of__pow", MPB,
    "If a power of an integer with nonnegative exponent is prime, the "
    "exponent is one.  Compare ~ expnprm .",
    [("a", h("A")), ("n", h("N", "NN0")),
     ("p", "|- ( ph -> ( A ^ N ) e. Prime )")],
    "|- ( ph -> N = 1 )",
    [
        ("o1", "elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )"),
        ("o2", "sylib", "n o1"),
        ("q0", "simpr", "", f"|- ( {N0} -> N = 0 )"),
        ("q1", "oveq2d", "q0", f"|- ( {N0} -> ( A ^ N ) = ( A ^ 0 ) )"),
        ("ac", "zcnd", "a"),
        ad("ac1", "ac", N0, "A e. CC"),
        ("q2", "exp0d", "ac1"),
        ("q3", "eqtrd", "q1 q2"),
        ad("q4", "p", N0, "( A ^ N ) e. Prime"),
        ("q5", "eqeltrrd", "q3 q4"),
        ("q6", "1nprm", ""),
        ("q7", "a1i", "q6", f"|- ( {N0} -> -. 1 e. Prime )"),
        ("q8", "pm2.65da", "q5 q7"),
        ("o3", "orcomd", "o2"),
        ("o4", "ord", "o3"),
        ("o5", "mpd", "q8 o4"),
        ("r0", "expnprm", "",
         "|- ( ( A e. QQ /\\ N e. ( ZZ>= ` 2 ) ) -> -. ( A ^ N ) e. Prime )"),
        ("aq0", "zq", "", "|- ( A e. ZZ -> A e. QQ )"),
        ("aq", "syl", "a aq0"),
        ad("r1", "aq", N2, "A e. QQ"),
        ("r2", "simpr", "", f"|- ( {N2} -> N e. ( ZZ>= ` 2 ) )"),
        ("r3", "syl2anc", "r1 r2 r0"),
        ad("r4", "p", N2, "( A ^ N ) e. Prime"),
        ("r5", "pm2.65da", "r4 r3"),
        ("e1", "elnn1uz2", "",
         "|- ( N e. NN <-> ( N = 1 \\/ N e. ( ZZ>= ` 2 ) ) )"),
        ("e2", "sylib", "o5 e1"),
        ("e3", "orcomd", "e2"),
        ("e4", "ord", "e3"),
        ("qed", "mpd", "r5 e4"),
    ],
)

W1 = "( ph /\\ ( A ^ K ) = P )"
W2 = "( ph /\\ ( A = P /\\ K = 1 ) )"
expeqprmd = thm(
    "expeqprmd", "Nat.Prime.pow__eq__iff", MPB,
    "A power of an integer with nonnegative exponent equals a prime if and "
    "only if the base is that prime and the exponent is one.",
    [("p", h("P", "Prime")), ("a", h("A")), ("k", h("K", "NN0"))],
    "|- ( ph -> ( ( A ^ K ) = P <-> ( A = P /\\ K = 1 ) ) )",
    [
        ("x0", "simpr", "", f"|- ( {W1} -> ( A ^ K ) = P )"),
        ad("x1", "p", W1, "P e. Prime"),
        ("x2", "eqeltrd", "x0 x1"),
        ad("xa", "a", W1, "A e. ZZ"),
        ad("xk", "k", W1, "K e. NN0"),
        ("x3", "expprmeq1d", "xa xk x2"),
        ("x4", "oveq2d", "x3", f"|- ( {W1} -> ( A ^ K ) = ( A ^ 1 ) )"),
        ("xac", "zcnd", "xa"),
        ("x5", "exp1d", "xac"),
        ("x6", "eqtrd", "x4 x5"),
        ("x7", "eqtr3d", "x6 x0"),
        ("x8", "jca", "x7 x3"),
        ("fw", "ex", "x8"),
        ("y1", "simprl", "", f"|- ( {W2} -> A = P )"),
        ("y2", "simprr", "", f"|- ( {W2} -> K = 1 )"),
        ("y3", "oveq12d", "y1 y2",
         f"|- ( {W2} -> ( A ^ K ) = ( P ^ 1 ) )"),
        ad("yp", "p", W2, "P e. Prime"),
        ("ypz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("ypz", "syl", "yp ypz0"),
        ("ypc", "zcnd", "ypz"),
        ("y4", "exp1d", "ypc"),
        ("y5", "eqtrd", "y3 y4"),
        ("bw", "ex", "y5"),
        ("qed", "impbid", "fw bw"),
    ],
)

PZ = [
    ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
    ("pz", "syl", "p pz0"),
]
ndvdsprmexprpd = thm(
    "ndvdsprmexprpd", "Nat.Prime.coprime__pow__of__not__dvd", MPB,
    "An integer not divisible by a prime is coprime to every power of it.  "
    "Compare ~ coprm and ~ rpexp .",
    [("p", h("P", "Prime")), ("a", h("A")), ("m", h("M", "NN0")),
     ("d", "|- ( ph -> -. P || A )")],
    "|- ( ph -> ( A gcd ( P ^ M ) ) = 1 )",
    PZ + [
        ("c0", "coprm", "",
         "|- ( ( P e. Prime /\\ A e. ZZ ) -> ( -. P || A <-> "
         "( P gcd A ) = 1 ) )"),
        ("c1", "syl2anc", "p a c0"),
        ("c2", "mpbid", "d c1"),
        ("c3", "rpexp1i", "",
         "|- ( ( P e. ZZ /\\ A e. ZZ /\\ M e. NN0 ) -> ( ( P gcd A ) = 1 -> "
         "( ( P ^ M ) gcd A ) = 1 ) )"),
        ("c4", "syl3anc", "pz a m c3"),
        ("c5", "mpd", "c2 c4"),
        ("pm", "zexpcld", "pz m"),
        ("c6", "gcdcomd", "a pm"),
        ("qed", "eqtrd", "c6 c5"),
    ],
)

prmexprpd = thm(
    "prmexprpd", "Nat.coprime__pow__primes", MPB,
    "Powers of two different primes are coprime.  Compare ~ prmrp .",
    [("p", h("P", "Prime")), ("q", h("Q", "Prime")),
     ("ne", "|- ( ph -> P =/= Q )"), ("m", h("M", "NN0")),
     ("n", h("N", "NN0"))],
    "|- ( ph -> ( ( P ^ M ) gcd ( Q ^ N ) ) = 1 )",
    PZ + [
        ("qz0", "prmz", "", "|- ( Q e. Prime -> Q e. ZZ )"),
        ("qz", "syl", "q qz0"),
        ("r0", "prmrp", "",
         "|- ( ( P e. Prime /\\ Q e. Prime ) -> ( ( P gcd Q ) = 1 <-> "
         "P =/= Q ) )"),
        ("r1", "syl2anc", "p q r0"),
        ("r2", "mpbird", "ne r1"),
        ("e0", "rpexp12i", "",
         "|- ( ( P e. ZZ /\\ Q e. ZZ /\\ ( M e. NN0 /\\ N e. NN0 ) ) -> ( "
         "( P gcd Q ) = 1 -> ( ( P ^ M ) gcd ( Q ^ N ) ) = 1 ) )"),
        ("e1", "jca", "m n"),
        ("e2", "syl3anc", "pz qz e1 e0"),
        ("qed", "mpd", "r2 e2"),
    ],
)

prmmuldvdsd = thm(
    "prmmuldvdsd", "Nat.Prime.dvd__mul__of__dvd__ne", MPB,
    "The product of two different primes dividing an integer divides it.  "
    "Compare ~ coprmdvds2 .",
    [("p", h("P", "Prime")), ("q", h("Q", "Prime")),
     ("ne", "|- ( ph -> P =/= Q )"), ("n", h("N")),
     ("pd", "|- ( ph -> P || N )"), ("qd", "|- ( ph -> Q || N )")],
    "|- ( ph -> ( P x. Q ) || N )",
    PZ + [
        ("qz0", "prmz", "", "|- ( Q e. Prime -> Q e. ZZ )"),
        ("qz", "syl", "q qz0"),
        ("r0", "prmrp", "",
         "|- ( ( P e. Prime /\\ Q e. Prime ) -> ( ( P gcd Q ) = 1 <-> "
         "P =/= Q ) )"),
        ("r1", "syl2anc", "p q r0"),
        ("r2", "mpbird", "ne r1"),
        ("c0", "coprmdvds2", "",
         "|- ( ( ( P e. ZZ /\\ Q e. ZZ /\\ N e. ZZ ) /\\ ( P gcd Q ) = 1 ) "
         "-> ( ( P || N /\\ Q || N ) -> ( P x. Q ) || N ) )"),
        ("c1", "3jca", "pz qz n"),
        ("c2", "jca", "c1 r2"),
        ("c3", "syl", "c2 c0"),
        ("c4", "jca", "pd qd"),
        ("qed", "mpd", "c4 c3"),
    ],
)

ltprmrpd = thm(
    "ltprmrpd", "Nat.coprime__of__lt__prime", MPB,
    "A prime is coprime to every smaller positive integer.  Compare "
    "~ ncoprmlnprm .",
    [("p", h("P", "Prime")), ("n", h("N", "NN")),
     ("lt", "|- ( ph -> N < P )")],
    "|- ( ph -> ( P gcd N ) = 1 )",
    PZ + [
        ("nz", "nnzd", "n"),
        ("nr", "nnred", "n"),
        ("pr", "zred", "pz"),
        ("d0", "dvdsle", "",
         "|- ( ( P e. ZZ /\\ N e. NN ) -> ( P || N -> P <_ N ) )"),
        ("d1", "syl2anc", "pz n d0"),
        ("l1", "ltnled", "nr pr"),
        ("l2", "mpbid", "lt l1"),
        ("l3", "mtod", "l2 d1"),
        ("c0", "coprm", "",
         "|- ( ( P e. Prime /\\ N e. ZZ ) -> ( -. P || N <-> "
         "( P gcd N ) = 1 ) )"),
        ("c1", "syl2anc", "p nz c0"),
        ("qed", "mpbid", "l3 c1"),
    ],
)

F = "( ! ` N )"
prmdvdsfacbd = thm(
    "prmdvdsfacbd", "Nat.Prime.dvd__factorial", MFAC,
    "A prime divides the factorial of ` N ` if and only if it is at most "
    "` N ` .  Compare ~ prmfac1 and ~ dvdsfac .",
    [("p", h("P", "Prime")), ("n", h("N", "NN0"))],
    f"|- ( ph -> ( P || {F} <-> P <_ N ) )",
    PZ + [
        ("f0", "prmfac1", "",
         f"|- ( ( N e. NN0 /\\ P e. Prime /\\ P || {F} ) -> P <_ N )"),
        ("f1", "3expia", "f0"),
        ("fw", "syl2anc", "n p f1"),
        ("nz", "nn0zd", "n"),
        ("pn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p pn0"),
        ("u0", "eluz", "",
         "|- ( ( P e. ZZ /\\ N e. ZZ ) -> ( N e. ( ZZ>= ` P ) <-> "
         "P <_ N ) )"),
        ("u1", "syl2anc", "pz nz u0"),
        ("u2", "biimprd", "u1"),
        ("v0", "dvdsfac", "",
         f"|- ( ( P e. NN /\\ N e. ( ZZ>= ` P ) ) -> P || {F} )"),
        ("v1", "ex", "v0"),
        ("v2", "syl", "pn v1"),
        ("bw", "syld", "u2 v2"),
        ("qed", "impbid", "fw bw"),
    ],
)

M1 = "( ph /\\ N e. NN )"
M0 = "( ph /\\ N = 0 )"
RHS = "( 2 || M /\\ N =/= 0 )"
evenexpbd = thm(
    "2dvdsexpbd", "Int.even__pow", MEVEN,
    "A power of an integer with nonnegative exponent is even if and only if "
    "the integer is even and the exponent is not zero.  Compare "
    "~ prmdvdsexp .",
    [("m", h("M")), ("n", h("N", "NN0"))],
    f"|- ( ph -> ( 2 || ( M ^ N ) <-> {RHS} ) )",
    [
        ("o1", "elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )"),
        ("o2", "sylib", "n o1"),
        ("x0", "simpr", "", f"|- ( {M1} -> N e. NN )"),
        ad("x1", "m", M1, "M e. ZZ"),
        ("x2", "2prm", ""),
        ("x3", "a1i", "x2", f"|- ( {M1} -> 2 e. Prime )"),
        ("x4", "prmdvdsexp", "",
         "|- ( ( 2 e. Prime /\\ M e. ZZ /\\ N e. NN ) -> ( 2 || ( M ^ N ) "
         "<-> 2 || M ) )"),
        ("x5", "syl3anc", "x3 x1 x0 x4"),
        ("x6", "nnne0d", "x0"),
        ("x7", "biantrud", "x6", f"|- ( {M1} -> ( 2 || M <-> {RHS} ) )"),
        ("c1", "bitrd", "x5 x7"),
        ("y0", "simpr", "", f"|- ( {M0} -> N = 0 )"),
        ("y1", "oveq2d", "y0", f"|- ( {M0} -> ( M ^ N ) = ( M ^ 0 ) )"),
        ("mc", "zcnd", "m"),
        ad("y2", "mc", M0, "M e. CC"),
        ("y3", "exp0d", "y2"),
        ("y4", "eqtrd", "y1 y3"),
        ("y5", "breq2d", "y4",
         f"|- ( {M0} -> ( 2 || ( M ^ N ) <-> 2 || 1 ) )"),
        ("y6", "n2dvds1", ""),
        ("y7", "a1i", "y6", f"|- ( {M0} -> -. 2 || 1 )"),
        ("y8", "mtbird", "y7 y5"),
        ("z0", "nne", "", "|- ( -. N =/= 0 <-> N = 0 )"),
        ("z1", "sylibr", "y0 z0"),
        ("z2", "intnand", "z1", f"|- ( {M0} -> -. {RHS} )"),
        ("c2", "2falsed", "y8 z2"),
        ("qed", "mpjaodan", "c1 c2 o2"),
    ],
)

n2dvdsmulbd = thm(
    "n2dvdsmulbd", "Int.odd__mul", MPAR,
    "A product of integers is odd if and only if both factors are odd.  "
    "Compare ~ euclemma .",
    [("m", h("M")), ("n", h("N"))],
    "|- ( ph -> ( -. 2 || ( M x. N ) <-> ( -. 2 || M /\\ -. 2 || N ) ) )",
    [
        ("x2", "2prm", ""),
        ("x3", "a1i", "x2", "|- ( ph -> 2 e. Prime )"),
        ("e0", "euclemma", "",
         "|- ( ( 2 e. Prime /\\ M e. ZZ /\\ N e. ZZ ) -> ( 2 || ( M x. N ) "
         "<-> ( 2 || M \\/ 2 || N ) ) )"),
        ("e1", "syl3anc", "x3 m n e0"),
        ("e2", "notbid", "e1"),
        ("e3", "ioran", "",
         "|- ( -. ( 2 || M \\/ 2 || N ) <-> ( -. 2 || M /\\ -. 2 || N ) )"),
        ("qed", "bitrdi", "e2 e3"),
    ],
)

ALL = [
    prmdvdslcmd, mulprmbd, expprmeq1d, expeqprmd, ndvdsprmexprpd, prmexprpd,
    prmmuldvdsd, ltprmrpd, prmdvdsfacbd, evenexpbd, n2dvdsmulbd,
]
