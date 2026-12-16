"""Integer gcd, lcm and coprimality (Mathlib GCDMonoid, Nat.GCD, Coprime)."""
AUTHOR = "opus"
MGCD = "Mathlib.Algebra.GCDMonoid.Basic"
MNAT = "Mathlib.Data.Nat.GCD.Basic"
MCOP = "Mathlib.RingTheory.Coprime.Basic"


def h(var, cls="ZZ"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


def gcddvds(name, a, b, ha, hb):
    """Returns steps for ` ( a gcd b ) || a ` and ` ( a gcd b ) || b `."""
    return [
        (name + "0", "gcddvds", "",
         f"|- ( ( {a} e. ZZ /\\ {b} e. ZZ ) -> ( ( {a} gcd {b} ) || {a} "
         f"/\\ ( {a} gcd {b} ) || {b} ) )"),
        (name + "1", "syl2anc", f"{ha} {hb} {name}0"),
        (name + "l", "simpld", f"{name}1"),
        (name + "r", "simprd", f"{name}1"),
    ]


def dvdsgcd(name, k, m, n, hk, hm, hn, h1, h2):
    """Returns steps for ` k || ( m gcd n ) ` from ` k || m ` and ` k || n `."""
    return [
        (name + "0", "dvdsgcd", "",
         f"|- ( ( {k} e. ZZ /\\ {m} e. ZZ /\\ {n} e. ZZ ) -> ( ( {k} || {m} "
         f"/\\ {k} || {n} ) -> {k} || ( {m} gcd {n} ) ) )"),
        (name + "1", "syl3anc", f"{hk} {hm} {hn} {name}0"),
        (name + "2", "jca", f"{h1} {h2}"),
        (name, "mpd", f"{name}2 {name}1"),
    ]


def lcmdvds(name, k, m, n, hk, hm, hn, h1, h2):
    """Returns steps for ` ( m lcm n ) || k ` from ` m || k ` and ` n || k `."""
    return [
        (name + "0", "lcmdvds", "",
         f"|- ( ( {k} e. ZZ /\\ {m} e. ZZ /\\ {n} e. ZZ ) -> ( ( {m} || {k} "
         f"/\\ {n} || {k} ) -> ( {m} lcm {n} ) || {k} ) )"),
        (name + "1", "syl3anc", f"{hk} {hm} {hn} {name}0"),
        (name + "2", "jca", f"{h1} {h2}"),
        (name, "mpd", f"{name}2 {name}1"),
    ]


def dvdslcm(name, m, n, hm, hn):
    """Returns steps for ` m || ( m lcm n ) `, ` n || ( m lcm n ) ` and
    ` ( m lcm n ) e. ZZ `."""
    return [
        (name + "c", "lcmcl", "",
         f"|- ( ( {m} e. ZZ /\\ {n} e. ZZ ) -> ( {m} lcm {n} ) e. NN0 )"),
        (name + "n", "syl2anc", f"{hm} {hn} {name}c"),
        (name + "z", "nn0zd", f"{name}n"),
        (name + "0", "dvdslcm", "",
         f"|- ( ( {m} e. ZZ /\\ {n} e. ZZ ) -> ( {m} || ( {m} lcm {n} ) "
         f"/\\ {n} || ( {m} lcm {n} ) ) )"),
        (name + "1", "syl2anc", f"{hm} {hn} {name}0"),
        (name + "l", "simpld", f"{name}1"),
        (name + "r", "simprd", f"{name}1"),
    ]


def dvdseq(name, a, b, ha, hb, h1, h2):
    """Returns the step ` a = b ` for nonnegative integers dividing each
    other."""
    return [
        (name + "0", "dvdseq", "",
         f"|- ( ( ( {a} e. NN0 /\\ {b} e. NN0 ) /\\ ( {a} || {b} /\\ {b} || "
         f"{a} ) ) -> {a} = {b} )"),
        (name, "syl22anc", f"{ha} {hb} {h1} {h2} {name}0"),
    ]


KL = [("k", h("K")), ("l", h("L")), ("m", h("M")), ("n", h("N"))]
GKL = "( K gcd L )"

gcddvdsgcdd = thm(
    "gcddvdsgcdd", "gcd__dvd__gcd", MGCD,
    "The gcd is monotone with respect to divisibility in both arguments.  "
    "Compare ~ dvdsgcd .",
    KL + [("km", "|- ( ph -> K || M )"), ("ln", "|- ( ph -> L || N )")],
    f"|- ( ph -> {GKL} || ( M gcd N ) )",
    [
        ("g", "gcdcld", "k l"),
        ("gz", "nn0zd", "g"),
    ] + gcddvds("d", "K", "L", "k", "l") + [
        ("t1", "dvdstrd", "gz k m dl km"),
        ("t2", "dvdstrd", "gz l n dr ln"),
    ] + dvdsgcd("q", GKL, "M", "N", "gz", "m", "n", "t1", "t2"),
)

gcddvdsgcdmuld = thm(
    "gcddvdsgcdmuld", "gcd__dvd__gcd__mul__left", MGCD,
    "The gcd divides the gcd obtained by multiplying the first argument.",
    [("k", h("K")), ("m", h("M")), ("n", h("N"))],
    "|- ( ph -> ( M gcd N ) || ( ( K x. M ) gcd N ) )",
    [
        ("km", "zmulcld", "k m"),
        ("a0", "dvdsmul2", "",
         "|- ( ( K e. ZZ /\\ M e. ZZ ) -> M || ( K x. M ) )"),
        ("a1", "syl2anc", "k m a0"),
        ("b0", "iddvds", "", "|- ( N e. ZZ -> N || N )"),
        ("b1", "syl", "n b0"),
        ("q", "gcddvdsgcdd", "m n km n a1 b1"),
    ],
)

AN = "( ph /\\ N e. NN )"
A0 = "( ph /\\ N = 0 )"
GA = "( ( A ^ N ) gcd B )"
gcdexpdvdsd = thm(
    "gcdexpdvdsd", "gcd__pow__left__dvd__pow__gcd", MGCD,
    "The gcd of a power and an integer divides the power of the gcd.  "
    "Compare ~ zexpgcd .",
    [("a", h("A")), ("b", h("B")), ("n", h("N", "NN0"))],
    f"|- ( ph -> {GA} || ( ( A gcd B ) ^ N ) )",
    [
        ("o1", "elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )"),
        ("o2", "sylib", "n o1"),
        ("p1", "simpr", "", f"|- ( {AN} -> N e. NN )"),
        ("a1", "adantr", "a", f"|- ( {AN} -> A e. ZZ )"),
        ("b1", "adantr", "b", f"|- ( {AN} -> B e. ZZ )"),
        ("n1", "adantr", "n", f"|- ( {AN} -> N e. NN0 )"),
        ("x1", "zexpcld", "a1 n1"),
        ("y1", "zexpcld", "b1 n1"),
        ("g1", "gcdcld", "x1 b1"),
        ("gz", "nn0zd", "g1"),
    ] + gcddvds("d", "( A ^ N )", "B", "x1", "b1") + [
        ("e0", "iddvdsexp", "",
         "|- ( ( B e. ZZ /\\ N e. NN ) -> B || ( B ^ N ) )"),
        ("e1", "syl2anc", "b1 p1 e0"),
        ("t1", "dvdstrd", "gz b1 y1 dr e1"),
    ] + dvdsgcd("u", GA, "( A ^ N )", "( B ^ N )", "gz", "x1", "y1",
                "dl", "t1") + [
        ("z0", "zexpgcd", "",
         "|- ( ( A e. ZZ /\\ B e. ZZ /\\ N e. NN0 ) -> ( ( A gcd B ) ^ N ) "
         "= ( ( A ^ N ) gcd ( B ^ N ) ) )"),
        ("z1", "syl3anc", "a1 b1 n1 z0"),
        ("c1", "breqtrrd", "u z1"),
        ("q0", "simpr", "", f"|- ( {A0} -> N = 0 )"),
        ("a2", "adantr", "a", f"|- ( {A0} -> A e. ZZ )"),
        ("b2", "adantr", "b", f"|- ( {A0} -> B e. ZZ )"),
        ("n2", "adantr", "n", f"|- ( {A0} -> N e. NN0 )"),
        ("ac", "zcnd", "a2"),
        ("q1", "oveq2d", "q0", f"|- ( {A0} -> ( A ^ N ) = ( A ^ 0 ) )"),
        ("q2", "exp0d", "ac"),
        ("q3", "eqtrd", "q1 q2"),
        ("q4", "oveq1d", "q3",
         f"|- ( {A0} -> ( ( A ^ N ) gcd B ) = ( 1 gcd B ) )"),
        ("q5", "1gcd", "", "|- ( B e. ZZ -> ( 1 gcd B ) = 1 )"),
        ("q6", "syl", "b2 q5"),
        ("q7", "eqtrd", "q4 q6"),
        ("w1", "gcdcld", "a2 b2"),
        ("w2", "nn0zd", "w1"),
        ("w3", "zexpcld", "w2 n2"),
        ("w4", "1dvds", "",
         "|- ( ( ( A gcd B ) ^ N ) e. ZZ -> 1 || ( ( A gcd B ) ^ N ) )"),
        ("w5", "syl", "w3 w4"),
        ("c2", "eqbrtrd", "q7 w5"),
        ("qed", "mpjaodan", "c1 c2 o2"),
    ],
)

gcdcongrd = thm(
    "gcdcongrd", "gcd__eq__of__dvd__sub__right", MGCD,
    "Two integers congruent modulo ` A ` have the same gcd with ` A ` .  "
    "Compare ~ gcdaddm and ~ modgcd .",
    [("a", h("A")), ("b", h("B")), ("c", h("C")),
     ("d", "|- ( ph -> A || ( B - C ) )")],
    "|- ( ph -> ( A gcd B ) = ( A gcd C ) )",
    [
        ("g1", "gcdcld", "a b"),
        ("z1", "nn0zd", "g1"),
        ("g2", "gcdcld", "a c"),
        ("z2", "nn0zd", "g2"),
        ("bc", "zsubcld", "b c"),
        ("bn", "zcnd", "b"),
        ("cn", "zcnd", "c"),
    ] + gcddvds("s", "A", "B", "a", "b") + [
        ("t1", "dvdstrd", "z1 a bc sl d"),
        ("t2", "dvds2subd", "z1 b bc sr t1"),
        ("e1", "nncand", "bn cn"),
        ("t3", "breqtrd", "t2 e1"),
    ] + dvdsgcd("u1", "( A gcd B )", "A", "C", "z1", "a", "c", "sl",
                "t3") + gcddvds("r", "A", "C", "a", "c") + [
        ("t4", "dvdstrd", "z2 a bc rl d"),
        ("t5", "dvds2addd", "z2 bc c t4 rr"),
        ("e2", "npcand", "bn cn"),
        ("t6", "breqtrd", "t5 e2"),
    ] + dvdsgcd("u2", "( A gcd C )", "A", "B", "z2", "a", "b", "rl",
                "t6") + dvdseq("qed", "( A gcd B )", "( A gcd C )", "g1",
                               "g2", "u1", "u2"),
)

E1 = "( K gcd ( M x. N ) ) = 1"
rpmulbd = thm(
    "rpmulbd", "IsCoprime.mul__right__iff", MCOP,
    "An integer is coprime to a product if and only if it is coprime to "
    "both factors.  Compare ~ rpmul and ~ rpdvds .",
    [("k", h("K")), ("m", h("M")), ("n", h("N"))],
    f"|- ( ph -> ( {E1} <-> ( ( K gcd M ) = 1 /\\ ( K gcd N ) = 1 ) ) )",
    [
        ("mn", "zmulcld", "m n"),
        ("f0", "rpdvds", "",
         "|- ( ( ( K e. ZZ /\\ M e. ZZ /\\ ( M x. N ) e. ZZ ) /\\ ( "
         f"{E1} /\\ M || ( M x. N ) ) ) -> ( K gcd M ) = 1 )"),
        ("f1", "exp32", "f0"),
        ("f2", "3jca", "k m mn"),
        ("f3", "syl", "f2 f1"),
        ("f4", "dvdsmul1", "",
         "|- ( ( M e. ZZ /\\ N e. ZZ ) -> M || ( M x. N ) )"),
        ("f5", "syl2anc", "m n f4"),
        ("f6", "mpid", "f5 f3"),
        ("g0", "rpdvds", "",
         "|- ( ( ( K e. ZZ /\\ N e. ZZ /\\ ( M x. N ) e. ZZ ) /\\ ( "
         f"{E1} /\\ N || ( M x. N ) ) ) -> ( K gcd N ) = 1 )"),
        ("g1", "exp32", "g0"),
        ("g2", "3jca", "k n mn"),
        ("g3", "syl", "g2 g1"),
        ("g4", "dvdsmul2", "",
         "|- ( ( M e. ZZ /\\ N e. ZZ ) -> N || ( M x. N ) )"),
        ("g5", "syl2anc", "m n g4"),
        ("g6", "mpid", "g5 g3"),
        ("fw", "jcad", "f6 g6"),
        ("b0", "rpmul", "",
         "|- ( ( K e. ZZ /\\ M e. ZZ /\\ N e. ZZ ) -> ( ( ( K gcd M ) = 1 "
         f"/\\ ( K gcd N ) = 1 ) -> {E1} ) )"),
        ("bw", "syl3anc", "k m n b0"),
        ("qed", "impbid", "fw bw"),
    ],
)

G = "( ( A x. B ) gcd C )"
rpdvdsmulgcdd = thm(
    "rpdvdsmulgcdd", "Nat.gcd__mul__of__coprime__of__dvd", MNAT,
    "If ` A ` is coprime to ` C ` and the nonnegative integer ` B ` divides "
    "` C ` , then ` B ` is the gcd of ` ( A x. B ) ` and ` C ` .",
    [("a", h("A")), ("b", h("B", "NN0")), ("c", h("C")),
     ("r", "|- ( ph -> ( A gcd C ) = 1 )"), ("d", "|- ( ph -> B || C )")],
    f"|- ( ph -> {G} = B )",
    [
        ("bz", "nn0zd", "b"),
        ("ab", "zmulcld", "a bz"),
        ("g", "gcdcld", "ab c"),
        ("gz", "nn0zd", "g"),
    ] + gcddvds("s", "( A x. B )", "C", "ab", "c") + [
        ("t0", "3jca", "a gz c"),
        ("t1", "rpdvds", "",
         f"|- ( ( ( A e. ZZ /\\ {G} e. ZZ /\\ C e. ZZ ) /\\ ( ( A gcd C ) "
         f"= 1 /\\ {G} || C ) ) -> ( A gcd {G} ) = 1 )"),
        ("t2", "syl12anc", "t0 r sr t1"),
        ("t3", "gcdcomd", "gz a"),
        ("t4", "eqtrd", "t3 t2"),
        ("u0", "coprmdvds", "",
         f"|- ( ( {G} e. ZZ /\\ A e. ZZ /\\ B e. ZZ ) -> ( ( {G} || "
         f"( A x. B ) /\\ ( {G} gcd A ) = 1 ) -> {G} || B ) )"),
        ("u1", "syl3anc", "gz a bz u0"),
        ("u2", "jca", "sl t4"),
        ("u3", "mpd", "u2 u1"),
        ("v0", "dvdsmul2", "",
         "|- ( ( A e. ZZ /\\ B e. ZZ ) -> B || ( A x. B ) )"),
        ("v1", "syl2anc", "a bz v0"),
    ] + dvdsgcd("w", "B", "( A x. B )", "C", "bz", "ab", "c", "v1", "d")
    + dvdseq("qed", G, "B", "g", "b", "u3", "w"),
)

gcdgcdgcdd = thm(
    "gcdgcdgcdd", "Nat.gcd__gcd__gcd__right", MNAT,
    "Taking the gcd with ` C ` distributes over the gcd.  Compare ~ gcdass .",
    [("a", h("A")), ("b", h("B")), ("c", h("C"))],
    "|- ( ph -> ( ( A gcd C ) gcd ( B gcd C ) ) = ( ( A gcd B ) gcd C ) )",
    [
        ("g", "gcdcld", "b c"),
        ("gz", "nn0zd", "g"),
        ("s0", "gcdass", "",
         "|- ( ( A e. ZZ /\\ C e. ZZ /\\ ( B gcd C ) e. ZZ ) -> ( ( A gcd C )"
         " gcd ( B gcd C ) ) = ( A gcd ( C gcd ( B gcd C ) ) ) )"),
        ("s1", "syl3anc", "a c gz s0"),
        ("x1", "gcdcomd", "c gz"),
        ("x2", "gcdass", "",
         "|- ( ( B e. ZZ /\\ C e. ZZ /\\ C e. ZZ ) -> ( ( B gcd C ) gcd C ) "
         "= ( B gcd ( C gcd C ) ) )"),
        ("x3", "syl3anc", "b c c x2"),
        ("x4", "gcdid", "", "|- ( C e. ZZ -> ( C gcd C ) = ( abs ` C ) )"),
        ("x5", "syl", "c x4"),
        ("x6", "oveq2d", "x5",
         "|- ( ph -> ( B gcd ( C gcd C ) ) = ( B gcd ( abs ` C ) ) )"),
        ("x7", "gcdabs2", "",
         "|- ( ( B e. ZZ /\\ C e. ZZ ) -> ( B gcd ( abs ` C ) ) = "
         "( B gcd C ) )"),
        ("x8", "syl2anc", "b c x7"),
        ("y1", "eqtrd", "x1 x3"),
        ("y2", "eqtrd", "y1 x6"),
        ("y3", "eqtrd", "y2 x8"),
        ("y4", "oveq2d", "y3",
         "|- ( ph -> ( A gcd ( C gcd ( B gcd C ) ) ) = "
         "( A gcd ( B gcd C ) ) )"),
        ("y5", "eqtrd", "s1 y4"),
        ("s2", "gcdass", "",
         "|- ( ( A e. ZZ /\\ B e. ZZ /\\ C e. ZZ ) -> ( ( A gcd B ) gcd C ) "
         "= ( A gcd ( B gcd C ) ) )"),
        ("s3", "syl3anc", "a b c s2"),
        ("qed", "eqtr4d", "y5 s3"),
    ],
)

dvdslcmtr1d = thm(
    "dvdslcmtr1d", "dvd__lcm__of__dvd__left", MGCD,
    "A divisor of an integer divides its lcm with any integer.  Compare "
    "~ dvdsmultr1d .",
    [("k", h("K")), ("m", h("M")), ("n", h("N")),
     ("d", "|- ( ph -> K || M )")],
    "|- ( ph -> K || ( M lcm N ) )",
    dvdslcm("l", "M", "N", "m", "n") + [
        ("qed", "dvdstrd", "k m lz d ll"),
    ],
)

lcmdvdslcmd = thm(
    "lcmdvdslcmd", "lcm__dvd__lcm", MGCD,
    "The lcm is monotone with respect to divisibility in both arguments.",
    KL + [("h1", "|- ( ph -> K || M )"), ("h2", "|- ( ph -> L || N )")],
    "|- ( ph -> ( K lcm L ) || ( M lcm N ) )",
    dvdslcm("l", "M", "N", "m", "n") + [
        ("t1", "dvdstrd", "k m lz h1 ll"),
        ("t2", "dvdstrd", "l n lz h2 lr"),
    ] + lcmdvds("qed", "( M lcm N )", "K", "L", "lz", "k", "l", "t1", "t2"),
)

lcmdvdsmuld = thm(
    "lcmdvdsmuld", "lcm__dvd__mul", MGCD,
    "The lcm of two integers divides their product.  Compare ~ lcmgcd .",
    [("m", h("M")), ("n", h("N"))],
    "|- ( ph -> ( M lcm N ) || ( M x. N ) )",
    [
        ("mn", "zmulcld", "m n"),
        ("a0", "dvdsmul1", "",
         "|- ( ( M e. ZZ /\\ N e. ZZ ) -> M || ( M x. N ) )"),
        ("a1", "syl2anc", "m n a0"),
        ("b0", "dvdsmul2", "",
         "|- ( ( M e. ZZ /\\ N e. ZZ ) -> N || ( M x. N ) )"),
        ("b1", "syl2anc", "m n b0"),
    ] + lcmdvds("qed", "( M x. N )", "M", "N", "mn", "m", "n", "a1", "b1"),
)

L = "( M lcm N )"
lcmeqdvdsd = thm(
    "lcmeqdvdsd", "lcm__eq__left__iff", MGCD,
    "The lcm of a nonnegative integer ` M ` and ` N ` is ` M ` if and only "
    "if ` N ` divides ` M ` .  Compare ~ gcdzeq .",
    [("m", h("M", "NN0")), ("n", h("N"))],
    f"|- ( ph -> ( {L} = M <-> N || M ) )",
    [("mz", "nn0zd", "m")] + dvdslcm("l", "M", "N", "mz", "n") + [
        ("f0", "breq2", "",
         f"|- ( {L} = M -> ( N || {L} <-> N || M ) )"),
        ("f1", "biimpcd", "f0"),
        ("fw", "syl", "lr f1"),
        ("b0", "lcmdvds", "",
         "|- ( ( M e. ZZ /\\ M e. ZZ /\\ N e. ZZ ) -> ( ( M || M /\\ N || M )"
         f" -> {L} || M ) )"),
        ("b1", "syl3anc", "mz mz n b0"),
        ("b2", "iddvds", "", "|- ( M e. ZZ -> M || M )"),
        ("b3", "syl", "mz b2"),
        ("b4", "mpand", "b3 b1"),
        ("c0", "dvdseq", "",
         f"|- ( ( ( {L} e. NN0 /\\ M e. NN0 ) /\\ ( {L} || M /\\ M || {L} ) )"
         f" -> {L} = M )"),
        ("c1", "exp32", "c0"),
        ("c2", "jca", "ln m"),
        ("c3", "syl", "c2 c1"),
        ("c4", "mpid", "ll c3"),
        ("bw", "syld", "b4 c4"),
        ("qed", "impbid", "fw bw"),
    ],
)

lcmeq1d = thm(
    "lcmeq1d", "lcm__eq__one__iff", MGCD,
    "The lcm of two integers is one if and only if both divide one.",
    [("m", h("M")), ("n", h("N"))],
    f"|- ( ph -> ( {L} = 1 <-> ( M || 1 /\\ N || 1 ) ) )",
    [
        ("lc", "lcmcl", "",
         f"|- ( ( M e. ZZ /\\ N e. ZZ ) -> {L} e. NN0 )"),
        ("ln", "syl2anc", "m n lc"),
        ("one", "1zzd", "", "|- ( ph -> 1 e. ZZ )"),
        ("e0", "lcmdvdsb", "",
         "|- ( ( 1 e. ZZ /\\ M e. ZZ /\\ N e. ZZ ) -> ( ( M || 1 /\\ N || 1 )"
         f" <-> {L} || 1 ) )"),
        ("e1", "syl3anc", "one m n e0"),
        ("e2", "dvds1", "",
         f"|- ( {L} e. NN0 -> ( {L} || 1 <-> {L} = 1 ) )"),
        ("e3", "syl", "ln e2"),
        ("e4", "bitrd", "e1 e3"),
        ("qed", "bicomd", "e4"),
    ],
)

rplcmd = thm(
    "rplcmd", "Nat.Coprime.lcm__eq__mul", MNAT,
    "The lcm of two coprime integers is the absolute value of their "
    "product.  Compare ~ lcmgcd .",
    [("m", h("M")), ("n", h("N")), ("r", "|- ( ph -> ( M gcd N ) = 1 )")],
    f"|- ( ph -> {L} = ( abs ` ( M x. N ) ) )",
    dvdslcm("l", "M", "N", "m", "n") + [
        ("lc", "zcnd", "lz"),
        ("e0", "lcmgcd", "",
         f"|- ( ( M e. ZZ /\\ N e. ZZ ) -> ( {L} x. ( M gcd N ) ) = "
         "( abs ` ( M x. N ) ) )"),
        ("e1", "syl2anc", "m n e0"),
        ("e2", "oveq2d", "r",
         f"|- ( ph -> ( {L} x. ( M gcd N ) ) = ( {L} x. 1 ) )"),
        ("e3", "mulridd", "lc"),
        ("e4", "eqtrd", "e2 e3"),
        ("qed", "eqtr3d", "e4 e1"),
    ],
)

S = "( ( A ^ 2 ) + ( B ^ 2 ) )"
rpsqaddne0d = thm(
    "rpsqaddne0d", "IsCoprime.sq__add__sq__ne__zero", MCOP,
    "The sum of the squares of two coprime integers is not zero.",
    [("a", h("A")), ("b", h("B")), ("r", "|- ( ph -> ( A gcd B ) = 1 )")],
    f"|- ( ph -> {S} =/= 0 )",
    [
        ("ar", "zred", "a"),
        ("br", "zred", "b"),
        ("s0", "sumsqeq0", "",
         "|- ( ( A e. RR /\\ B e. RR ) -> ( ( A = 0 /\\ B = 0 ) <-> "
         f"{S} = 0 ) )"),
        ("s1", "syl2anc", "ar br s0"),
        ("s2", "gcdeq0", "",
         "|- ( ( A e. ZZ /\\ B e. ZZ ) -> ( ( A gcd B ) = 0 <-> "
         "( A = 0 /\\ B = 0 ) ) )"),
        ("s3", "syl2anc", "a b s2"),
        ("s4", "bitrd", "s3 s1"),
        ("s5", "biimprd", "s4"),
        ("s6", "necon3d", "s5"),
        ("z0", "ax-1ne0", ""),
        ("z1", "a1i", "z0", "|- ( ph -> 1 =/= 0 )"),
        ("z2", "eqnetrd", "r z1"),
        ("qed", "mpd", "z2 s6"),
    ],
)

ALL = [
    gcddvdsgcdd, gcddvdsgcdmuld, gcdexpdvdsd, gcdcongrd, gcdgcdgcdd,
    rpmulbd, rpdvdsmulgcdd, rpsqaddne0d, dvdslcmtr1d, lcmdvdslcmd,
    lcmdvdsmuld, lcmeqdvdsd, lcmeq1d, rplcmd,
]
