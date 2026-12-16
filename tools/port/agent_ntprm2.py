"""Parity of sums, differences and powers, prime powers (Mathlib Int parity,
Nat.Prime)."""
AUTHOR = "opus"
MPB = "Mathlib.Data.Nat.Prime.Basic"
MEVEN = "Mathlib.Algebra.Group.Int.Even"
MPAR = "Mathlib.Algebra.Ring.Int.Parity"


def h(var, cls="ZZ"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


def thm(label, lean, module, text, hyps, concl, steps, dv=None):
    """Packs one theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def ad(name, hyp, ctx, stmt):
    """Returns an adantr step weakening ` ( ph -> stmt ) ` to a context."""
    return (name, "adantr", hyp, f"|- ( {ctx} -> {stmt} )")


MN = [("m", h("M")), ("n", h("N"))]
BI = "( 2 || M <-> 2 || N )"
T = "( ph /\\ 2 || N )"
F = "( ph /\\ -. 2 || N )"
S = "( M + N )"


def addb(ctx, c, hc, hd):
    """Returns the ` dvdsadd2b ` steps for ` ( 2 || M <-> 2 || ( c + M ) ) `
    in a context, from steps for ` c e. ZZ ` and ` 2 || c `."""
    return [
        (ctx[0] + "z", "a1i", "z0", f"|- ( {ctx[1]} -> 2 e. ZZ )"),
        (ctx[0] + "j", "jca", f"{hc} {hd}"),
        (ctx[0] + "a0", "dvdsadd2b", "",
         f"|- ( ( 2 e. ZZ /\\ M e. ZZ /\\ ( {c} e. ZZ /\\ 2 || {c} ) ) -> "
         f"( 2 || M <-> 2 || ( {c} + M ) ) )"),
        (ctx[0] + "a", "syl3anc",
         f"{ctx[0]}z {ctx[0]}m {ctx[0]}j {ctx[0]}a0"),
    ]


dvdsaddbd = thm(
    "2dvdsaddbd", "Int.even__add", MEVEN,
    "A sum of integers is even if and only if both summands are even or "
    "both are odd.  Compare ~ opeo and ~ epee .",
    MN,
    f"|- ( ph -> ( 2 || {S} <-> {BI} ) )",
    [
        ("z0", "2z", ""),
        ("mc", "zcnd", "m"),
        ("nc", "zcnd", "n"),
        ("t1", "simpr", "", f"|- ( {T} -> 2 || N )"),
        ad("tm", "m", T, "M e. ZZ"),
        ad("tn", "n", T, "N e. ZZ"),
    ]
    + addb(("t", T), "N", "tn", "t1")
    + [
        ("e0", "addcomd", "nc mc", "|- ( ph -> ( N + M ) = ( M + N ) )"),
        ad("e1", "e0", T, "( N + M ) = ( M + N )"),
        ("t2", "breq2d", "e1",
         f"|- ( {T} -> ( 2 || ( N + M ) <-> 2 || {S} ) )"),
        ("t3", "bitrd", "ta t2"),
        ("t4", "pm5.501", "",
         "|- ( 2 || N -> ( 2 || M <-> ( 2 || N <-> 2 || M ) ) )"),
        ("t5", "syl", "t1 t4"),
        ("bc", "bicom", "", f"|- ( ( 2 || N <-> 2 || M ) <-> {BI} )"),
        ("t6", "bitrdi", "t5 bc"),
        ("t7", "bitr3d", "t3 t6"),
        ("f1", "simpr", "", f"|- ( {F} -> -. 2 || N )"),
        ad("fm", "m", F, "M e. ZZ"),
        ad("fn", "n", F, "N e. ZZ"),
        ("o0", "oddp1even", "",
         "|- ( N e. ZZ -> ( -. 2 || N <-> 2 || ( N + 1 ) ) )"),
        ("o1", "syl", "fn o0"),
        ("o2", "mpbid", "f1 o1"),
        ("o3", "peano2zd", "fn"),
    ]
    + addb(("f", F), "( N + 1 )", "o3", "o2")
    + [
        ad("fmc", "mc", F, "M e. CC"),
        ad("fnc", "nc", F, "N e. CC"),
        ("one", "1cnd", "", f"|- ( {F} -> 1 e. CC )"),
        ("g1", "add32d", "fnc one fmc"),
        ("g2", "addcomd", "fnc fmc"),
        ("g3", "oveq1d", "g2",
         f"|- ( {F} -> ( ( N + M ) + 1 ) = ( {S} + 1 ) )"),
        ("g4", "eqtrd", "g1 g3"),
        ("g5", "breq2d", "g4",
         f"|- ( {F} -> ( 2 || ( ( N + 1 ) + M ) <-> 2 || ( {S} + 1 ) ) )"),
        ("g6", "bitrd", "fa g5"),
        ("s0", "zaddcld", "fm fn"),
        ("s1", "oddp1even", "",
         f"|- ( {S} e. ZZ -> ( -. 2 || {S} <-> 2 || ( {S} + 1 ) ) )"),
        ("s2", "syl", "s0 s1"),
        ("s3", "bitr4d", "g6 s2"),
        ("s4", "con2bid", "s3"),
        ("n0", "nbn2", "",
         "|- ( -. 2 || N -> ( -. 2 || M <-> ( 2 || N <-> 2 || M ) ) )"),
        ("n1", "syl", "f1 n0"),
        ("n2", "bitrdi", "n1 bc"),
        ("s5", "bitrd", "s4 n2"),
        ("qed", "pm2.61dan", "t7 s5"),
    ],
)

D = "( M - N )"
dvdssubbd = thm(
    "2dvdssubbd", "Int.even__sub", MEVEN,
    "A difference of integers is even if and only if both are even or both "
    "are odd.  Compare ~ 2dvdsaddbd .",
    MN,
    f"|- ( ph -> ( 2 || {D} <-> {BI} ) )",
    [
        ("s1", "2dvdsaddbd", "m n"),
        ("z0", "2z", ""),
        ("z", "a1i", "z0", "|- ( ph -> 2 e. ZZ )"),
        ("a", "zaddcld", "m n"),
        ("b", "zsubcld", "m n"),
        ("mc", "zcnd", "m"),
        ("nc", "zcnd", "n"),
        ("e0", "pnncan", "", "|- ( ( M e. CC /\\ N e. CC /\\ N e. CC ) -> "
         f"( {S} - {D} ) = ( N + N ) )"),
        ("e1", "syl3anc", "mc nc nc e0"),
        ("e2", "2timesd", "nc"),
        ("e3", "eqtr4d", "e1 e2"),
        ("d0", "dvdsmul1", "",
         "|- ( ( 2 e. ZZ /\\ N e. ZZ ) -> 2 || ( 2 x. N ) )"),
        ("d1", "syl2anc", "z n d0"),
        ("d2", "breqtrrd", "d1 e3"),
        ("g0", "dvdssub2", "",
         f"|- ( ( ( 2 e. ZZ /\\ {S} e. ZZ /\\ {D} e. ZZ ) /\\ "
         f"2 || ( {S} - {D} ) ) -> ( 2 || {S} <-> 2 || {D} ) )"),
        ("g", "syl31anc", "z a b d2 g0"),
        ("qed", "bitr3d", "g s1"),
    ],
)

n2dvdssubbd = thm(
    "n2dvdssubbd", "Int.odd__sub", MPAR,
    "A difference of integers is odd if and only if the first is odd "
    "exactly when the second is even.  Compare ~ omeo .",
    MN,
    f"|- ( ph -> ( -. 2 || {D} <-> ( -. 2 || M <-> 2 || N ) ) )",
    [
        ("s1", "2dvdssubbd", "m n"),
        ("s2", "notbid", "s1"),
        ("s3", "nbbn", "",
         f"|- ( ( -. 2 || M <-> 2 || N ) <-> -. {BI} )"),
        ("qed", "bitr4di", "s2 s3"),
    ],
)

n2dvdsexpbd = thm(
    "n2dvdsexpbd", "Int.odd__pow", MPAR,
    "A power of an integer with nonnegative exponent is odd if and only if "
    "the integer is odd or the exponent is zero.  Compare ~ 2dvdsexpbd .",
    [("m", h("M")), ("n", h("N", "NN0"))],
    "|- ( ph -> ( -. 2 || ( M ^ N ) <-> ( -. 2 || M \\/ N = 0 ) ) )",
    [
        ("s1", "2dvdsexpbd", "m n"),
        ("s2", "notbid", "s1"),
        ("s3", "ianor", "", "|- ( -. ( 2 || M /\\ N =/= 0 ) <-> "
         "( -. 2 || M \\/ -. N =/= 0 ) )"),
        ("s4", "nne", "", "|- ( -. N =/= 0 <-> N = 0 )"),
        ("s5", "orbi2i", "s4", "|- ( ( -. 2 || M \\/ -. N =/= 0 ) <-> "
         "( -. 2 || M \\/ N = 0 ) )"),
        ("s6", "bitri", "s3 s5"),
        ("qed", "bitrdi", "s2 s6"),
    ],
)

C1 = "( ph /\\ N < P )"
C2 = "( ph /\\ N = P )"
OR = "( P = N \\/ ( P gcd N ) = 1 )"
prmeqorrpd = thm(
    "prmeqorrpd", "Nat.eq__or__coprime__of__le__prime", MPB,
    "A prime is equal or coprime to every positive integer not exceeding "
    "it.  Compare ~ ltprmrpd .",
    [("p", h("P", "Prime")), ("n", h("N", "NN")),
     ("le", "|- ( ph -> N <_ P )")],
    f"|- ( ph -> {OR} )",
    [
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p pz0"),
        ("pr", "zred", "pz"),
        ("nr", "nnred", "n"),
        ("l1", "leloed", "nr pr"),
        ("l2", "mpbid", "le l1"),
        ("a1", "simpr", "", f"|- ( {C1} -> N < P )"),
        ad("ap", "p", C1, "P e. Prime"),
        ad("an", "n", C1, "N e. NN"),
        ("a2", "ltprmrpd", "ap an a1"),
        ("a3", "olcd", "a2", f"|- ( {C1} -> {OR} )"),
        ("b1", "simpr", "", f"|- ( {C2} -> N = P )"),
        ("b2", "eqcomd", "b1"),
        ("b3", "orcd", "b2", f"|- ( {C2} -> {OR} )"),
        ("qed", "mpjaodan", "a3 b3 l2"),
    ],
)

PN = "( P ^ N )"
EX = "E. n e. NN0 ( n <_ N /\\ A = ( P ^ n ) )"
K = "( ( ph /\\ n e. NN0 ) /\\ ( n <_ N /\\ A = ( P ^ n ) ) )"
dvdsprmpwbd = thm(
    "dvdsprmpwbd", "Nat.dvd__prime__pow", MPB,
    "The positive divisors of a power of a prime are the powers of the "
    "prime with at most the same exponent.  Compare ~ dvdsprmpweqle .",
    [("p", h("P", "Prime")), ("a", h("A", "NN")), ("nn", h("N", "NN0"))],
    f"|- ( ph -> ( A || {PN} <-> {EX} ) )",
    [
        ("f0", "dvdsprmpweqle", "",
         f"|- ( ( P e. Prime /\\ A e. NN /\\ N e. NN0 ) -> "
         f"( A || {PN} -> {EX} ) )"),
        ("f", "syl3anc", "p a nn f0"),
        ("r1", "simprr", "", f"|- ( {K} -> A = ( P ^ n ) )"),
        ("r2", "simprl", "", f"|- ( {K} -> n <_ N )"),
        ("k1", "simplr", "", f"|- ( {K} -> n e. NN0 )"),
        ("k0", "simpll", "", f"|- ( {K} -> ph )"),
        ("kp", "syl", "k0 p"),
        ("kn", "syl", "k0 nn"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "kp pz0"),
        ("nz", "nn0zd", "k1"),
        ("bz", "nn0zd", "kn"),
        ("u0", "eluz", "", "|- ( ( n e. ZZ /\\ N e. ZZ ) -> "
         "( N e. ( ZZ>= ` n ) <-> n <_ N ) )"),
        ("u1", "syl2anc", "nz bz u0"),
        ("u", "mpbird", "r2 u1"),
        ("d0", "dvdsexp", "", "|- ( ( P e. ZZ /\\ n e. NN0 /\\ "
         f"N e. ( ZZ>= ` n ) ) -> ( P ^ n ) || {PN} )"),
        ("d", "syl3anc", "pz k1 u d0"),
        ("e", "eqbrtrd", "r1 d"),
        ("e1", "ex", "e",
         f"|- ( ( ph /\\ n e. NN0 ) -> ( ( n <_ N /\\ A = ( P ^ n ) ) -> "
         f"A || {PN} ) )"),
        ("e2", "rexlimdva", "e1"),
        ("qed", "impbid", "f e2"),
    ],
    dv=["$d n A $.", "$d n N $.", "$d n P $.", "$d n ph $."],
)

ALL = [
    dvdsaddbd, dvdssubbd, n2dvdssubbd, n2dvdsexpbd, prmeqorrpd, dvdsprmpwbd,
]
