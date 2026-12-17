"""Euler's totient and the multiplicative order modulo N (Mathlib
Nat.totient, orderOf)."""
AUTHOR = "opus"
MTOT = "Mathlib.Data.Nat.Totient"
MORD = "Mathlib.GroupTheory.OrderOfElement"
MFIN = "Mathlib.FieldTheory.Finite.Basic"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed form theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


C3 = "( N e. NN /\\ A e. ZZ /\\ ( A gcd N ) = 1 )"
O = "( ( odZ ` N ) ` A )"
PHI = "( phi ` N )"

phile = thm(
    "phile", "Nat.totient__le", MTOT,
    "The Euler ` phi ` function is at most its argument.  Compare "
    "~ phicl2 .",
    f"|- ( N e. NN -> {PHI} <_ N )",
    [
        ("a", "phicl2", "", f"|- ( N e. NN -> {PHI} e. ( 1 ... N ) )"),
        ("b", "elfzle2", "", f"|- ( {PHI} e. ( 1 ... N ) -> {PHI} <_ N )"),
        ("qed", "syl", "a b"),
    ],
)

U2 = "N e. ( ZZ>= ` 2 )"
philt = thm(
    "philt", "Nat.totient__lt", MTOT,
    "The Euler ` phi ` function is less than its argument from ` 2 ` on.  "
    "Compare ~ phibnd .",
    f"|- ( {U2} -> {PHI} < N )",
    [
        ("a", "phibnd", "", f"|- ( {U2} -> {PHI} <_ ( N - 1 ) )"),
        ("nn", "eluz2nn", "", f"|- ( {U2} -> N e. NN )"),
        ("p", "phicld", "nn"),
        ("pz", "nnzd", "p"),
        ("nz", "nnzd", "nn"),
        ("l", "zltlem1", "", f"|- ( ( {PHI} e. ZZ /\\ N e. ZZ ) -> "
         f"( {PHI} < N <-> {PHI} <_ ( N - 1 ) ) )"),
        ("l2", "syl2anc", "pz nz l"),
        ("qed", "mpbird", "a l2"),
    ],
)

phi2 = thm(
    "phi2", "Nat.totient__two", MTOT,
    "Value of the Euler ` phi ` function at ` 2 ` .",
    "|- ( phi ` 2 ) = 1",
    [
        ("p", "2prm", ""),
        ("a", "phiprm", "", "|- ( 2 e. Prime -> ( phi ` 2 ) = ( 2 - 1 ) )"),
        ("b", "ax-mp", "p a"),
        ("m", "2m1e1", ""),
        ("qed", "eqtri", "b m"),
    ],
)

X = "( P e. Prime /\\ K e. NN0 )"
phiprmpwp1 = thm(
    "phiprmpwp1", "Nat.totient__prime__pow__succ", MTOT,
    "Value of the Euler ` phi ` function at a prime power, with the "
    "exponent written as a successor.  Compare ~ phiprmpw .",
    f"|- ( {X} -> ( phi ` ( P ^ ( K + 1 ) ) ) = "
    "( ( P ^ K ) x. ( P - 1 ) ) )",
    [
        ("p", "simpl", "", f"|- ( {X} -> P e. Prime )"),
        ("k", "simpr", "", f"|- ( {X} -> K e. NN0 )"),
        ("k0", "nn0p1nn", "", "|- ( K e. NN0 -> ( K + 1 ) e. NN )"),
        ("k1", "syl", "k k0"),
        ("a0", "phiprmpw", "", "|- ( ( P e. Prime /\\ ( K + 1 ) e. NN ) -> "
         "( phi ` ( P ^ ( K + 1 ) ) ) = "
         "( ( P ^ ( ( K + 1 ) - 1 ) ) x. ( P - 1 ) ) )"),
        ("a", "syl2anc", "p k1 a0"),
        ("kc", "nn0cnd", "k"),
        ("e0", "pncan1", "", "|- ( K e. CC -> ( ( K + 1 ) - 1 ) = K )"),
        ("e1", "syl", "kc e0"),
        ("e2", "oveq2d", "e1",
         f"|- ( {X} -> ( P ^ ( ( K + 1 ) - 1 ) ) = ( P ^ K ) )"),
        ("e3", "oveq1d", "e2",
         f"|- ( {X} -> ( ( P ^ ( ( K + 1 ) - 1 ) ) x. ( P - 1 ) ) = "
         "( ( P ^ K ) x. ( P - 1 ) ) )"),
        ("qed", "eqtrd", "a e3"),
    ],
)

Y = "( P e. Prime /\\ N e. NN /\\ -. P || N )"
phimulprm = thm(
    "phimulprm", "Nat.totient__mul__of__prime__of__not__dvd", MTOT,
    "The Euler ` phi ` function of a prime times a number not divisible by "
    "it.  Compare ~ phimul .",
    f"|- ( {Y} -> ( phi ` ( P x. N ) ) = ( ( P - 1 ) x. {PHI} ) )",
    [
        ("p", "simp1", "", f"|- ( {Y} -> P e. Prime )"),
        ("n", "simp2", "", f"|- ( {Y} -> N e. NN )"),
        ("d", "simp3", "", f"|- ( {Y} -> -. P || N )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("nz", "nnzd", "n"),
        ("c0", "coprm", "", "|- ( ( P e. Prime /\\ N e. ZZ ) -> "
         "( -. P || N <-> ( P gcd N ) = 1 ) )"),
        ("c1", "syl2anc", "p nz c0"),
        ("c2", "mpbid", "d c1"),
        ("m0", "phimul", "", "|- ( ( P e. NN /\\ N e. NN /\\ "
         "( P gcd N ) = 1 ) -> ( phi ` ( P x. N ) ) = "
         f"( ( phi ` P ) x. {PHI} ) )"),
        ("m1", "syl3anc", "pn n c2 m0"),
        ("f0", "phiprm", "", "|- ( P e. Prime -> ( phi ` P ) = ( P - 1 ) )"),
        ("f1", "syl", "p f0"),
        ("f2", "oveq1d", "f1", f"|- ( {Y} -> ( ( phi ` P ) x. {PHI} ) = "
         f"( ( P - 1 ) x. {PHI} ) )"),
        ("qed", "eqtrd", "m1 f2"),
    ],
)

U3 = "N e. ( ZZ>= ` 3 )"
E = f"( {U3} /\\ -. 2 || {PHI} )"
phieven = thm(
    "phieven", "Nat.totient__even", MTOT,
    "The Euler ` phi ` function is even from ` 3 ` on.  The proof applies "
    "Euler's theorem ~ eulerth to ` -u 1 ` .",
    f"|- ( {U3} -> 2 || {PHI} )",
    [
        ("u", "simpl", "", f"|- ( {E} -> {U3} )"),
        ("o", "simpr", "", f"|- ( {E} -> -. 2 || {PHI} )"),
        ("u0", "uzuzle23", "", f"|- ( {U3} -> {U2} )"),
        ("u1", "eluz2nn", "", f"|- ( {U2} -> N e. NN )"),
        ("u2", "syl", "u0 u1"),
        ("n", "syl", "u u2"),
        ("nz", "nnzd", "n"),
        ("p", "phicld", "n"),
        ("pz", "nnzd", "p"),
        ("m0", "m1expo", "", f"|- ( ( {PHI} e. ZZ /\\ -. 2 || {PHI} ) -> "
         f"( -u 1 ^ {PHI} ) = -u 1 )"),
        ("m1", "syl2anc", "pz o m0"),
        ("z0", "neg1z", ""),
        ("z1", "a1i", "z0", f"|- ( {E} -> -u 1 e. ZZ )"),
        ("w0", "1z", ""),
        ("w1", "a1i", "w0", f"|- ( {E} -> 1 e. ZZ )"),
        ("g0", "neggcd", "", "|- ( ( 1 e. ZZ /\\ N e. ZZ ) -> "
         "( -u 1 gcd N ) = ( 1 gcd N ) )"),
        ("g1", "syl2anc", "w1 nz g0"),
        ("g2", "1gcd", "", "|- ( N e. ZZ -> ( 1 gcd N ) = 1 )"),
        ("g3", "syl", "nz g2"),
        ("g4", "eqtrd", "g1 g3"),
        ("e0", "eulerth", "", "|- ( ( N e. NN /\\ -u 1 e. ZZ /\\ "
         "( -u 1 gcd N ) = 1 ) -> "
         f"( ( -u 1 ^ {PHI} ) mod N ) = ( 1 mod N ) )"),
        ("e1", "syl3anc", "n z1 g4 e0"),
        ("e2", "oveq1d", "m1",
         f"|- ( {E} -> ( ( -u 1 ^ {PHI} ) mod N ) = ( -u 1 mod N ) )"),
        ("e3", "eqtr3d", "e2 e1"),
        ("e4", "eqcomd", "e3"),
        ("v0", "moddvds", "", "|- ( ( N e. NN /\\ 1 e. ZZ /\\ -u 1 e. ZZ ) "
         "-> ( ( 1 mod N ) = ( -u 1 mod N ) <-> N || ( 1 - -u 1 ) ) )"),
        ("v1", "syl3anc", "n w1 z1 v0"),
        ("v2", "mpbid", "e4 v1"),
        ("c1", "ax-1cn", ""),
        ("c2", "subneg", "",
         "|- ( ( 1 e. CC /\\ 1 e. CC ) -> ( 1 - -u 1 ) = ( 1 + 1 ) )"),
        ("c3", "mp2an", "c1 c1 c2"),
        ("c4", "1p1e2", ""),
        ("c5", "eqtri", "c3 c4"),
        ("v3", "breqtrdi", "v2 c5"),
        ("t0", "2nn", ""),
        ("t1", "a1i", "t0", f"|- ( {E} -> 2 e. NN )"),
        ("l0", "dvdsle", "",
         "|- ( ( N e. ZZ /\\ 2 e. NN ) -> ( N || 2 -> N <_ 2 ) )"),
        ("l1", "syl2anc", "nz t1 l0"),
        ("le", "mpd", "v3 l1"),
        ("r2", "2re", ""),
        ("r2a", "a1i", "r2", f"|- ( {E} -> 2 e. RR )"),
        ("r3", "3re", ""),
        ("r3a", "a1i", "r3", f"|- ( {E} -> 3 e. RR )"),
        ("nr", "nnred", "n"),
        ("q0", "2lt3", ""),
        ("q1", "a1i", "q0", f"|- ( {E} -> 2 < 3 )"),
        ("q2", "eluzle", "", f"|- ( {U3} -> 3 <_ N )"),
        ("q3", "syl", "u q2"),
        ("q4", "ltletrd", "r2a r3a nr q1 q3"),
        ("q5", "ltnled", "r2a nr"),
        ("nle", "mpbid", "q4 q5"),
        ("x", "pm2.65da", "le nle"),
        ("qed", "notnotrd", "x"),
    ],
)

D12 = "( N = 1 \\/ N = 2 )"
O2 = f"-. 2 || {PHI}"


def phione(p):
    """Returns steps for ` ( D12 -> ( phi ` N ) = 1 ) ` and
    ` ( ( phi ` N ) = 1 -> -. 2 || ( phi ` N ) ) `."""
    return [
        (p + "a", "fveq2", "", f"|- ( N = 1 -> {PHI} = ( phi ` 1 ) )"),
        (p + "b", "phi1", ""),
        (p + "c", "eqtrdi", f"{p}a {p}b"),
        (p + "d", "fveq2", "", f"|- ( N = 2 -> {PHI} = ( phi ` 2 ) )"),
        (p + "e", "phi2", ""),
        (p + "f", "eqtrdi", f"{p}d {p}e"),
        (p + "g", "jaoi", f"{p}c {p}f"),
        (p + "h", "breq2", "",
         f"|- ( {PHI} = 1 -> ( 2 || {PHI} <-> 2 || 1 ) )"),
        (p + "i", "n2dvds1", ""),
        (p + "j", "mtbiri", f"{p}i {p}h"),
    ]


phiodd = thm(
    "phiodd", "Nat.odd__totient__iff", MTOT,
    "The Euler ` phi ` function is odd only at ` 1 ` and ` 2 ` .  Compare "
    "~ phieven .",
    f"|- ( N e. NN -> ( {O2} <-> {D12} ) )",
    [
        ("d1", "elnn1uz2", "", f"|- ( N e. NN <-> ( N = 1 \\/ {U2} ) )"),
        ("d2", "biimpi", "d1"),
        ("d3", "uzp1", "", f"|- ( {U2} -> "
         "( N = 2 \\/ N e. ( ZZ>= ` ( 2 + 1 ) ) ) )"),
        ("d4", "2p1e3", ""),
        ("d5", "fveq2i", "d4", "|- ( ZZ>= ` ( 2 + 1 ) ) = ( ZZ>= ` 3 )"),
        ("d6", "id", "", "|- ( N e. ( ZZ>= ` ( 2 + 1 ) ) -> "
         "N e. ( ZZ>= ` ( 2 + 1 ) ) )"),
        ("d7", "eleqtrdi", "d6 d5"),
        ("d8", "orim2i", "d7", "|- ( ( N = 2 \\/ N e. ( ZZ>= ` ( 2 + 1 ) ) ) "
         f"-> ( N = 2 \\/ {U3} ) )"),
        ("d9", "syl", "d3 d8"),
        ("d10", "orim2i", "d9", f"|- ( ( N = 1 \\/ {U2} ) -> "
         f"( N = 1 \\/ ( N = 2 \\/ {U3} ) ) )"),
        ("d11", "syl", "d2 d10"),
        ("d12", "orass", "", f"|- ( ( {D12} \\/ {U3} ) <-> "
         f"( N = 1 \\/ ( N = 2 \\/ {U3} ) ) )"),
        ("d13", "sylibr", "d11 d12"),
        ("d14", "ord", "d13"),
        ("d15", "phieven", "", f"|- ( {U3} -> 2 || {PHI} )"),
        ("d16", "syl6", "d14 d15"),
        ("fwd", "con1d", "d16"),
    ]
    + phione("b")
    + [
        ("b8", "syl", "bg bj"),
        ("b9", "a1i", "b8", f"|- ( N e. NN -> ( {D12} -> {O2} ) )"),
        ("qed", "impbid", "fwd b9"),
    ],
)

phieq1 = thm(
    "phieq1", "Nat.totient__eq__one__iff", MTOT,
    "The Euler ` phi ` function takes the value ` 1 ` only at ` 1 ` and "
    "` 2 ` .  Compare ~ phiodd .",
    f"|- ( N e. NN -> ( {PHI} = 1 <-> {D12} ) )",
    phione("b")
    + [
        ("a", "phiodd", "", f"|- ( N e. NN -> ( {O2} <-> {D12} ) )"),
        ("a1", "biimpd", "a"),
        ("f", "syl5", "bj a1"),
        ("r", "a1i", "bg", f"|- ( N e. NN -> ( {D12} -> {PHI} = 1 ) )"),
        ("qed", "impbid", "f r"),
    ],
)

W = f"( N e. NN /\\ {PHI} = ( N - 1 ) )"
R = "{ x e. ( 1 ... N ) | ( x gcd N ) = 1 }"
F = "( 1 ... ( N - 1 ) )"
Z = f"( {W} /\\ z e. ( 2 ... ( N - 1 ) ) )"
phiprmb = thm(
    "phiprmb", "Nat.totient__eq__iff__prime", MTOT,
    "A positive integer ` N ` is prime iff ` ( phi `` N ) = ( N - 1 ) ` .  "
    "Compare ~ phiprm .",
    f"|- ( N e. NN -> ( {PHI} = ( N - 1 ) <-> N e. Prime ) )",
    [
        ("u1", "fveq2", "", f"|- ( N = 1 -> {PHI} = ( phi ` 1 ) )"),
        ("u1a", "phi1", ""),
        ("u2", "eqtrdi", "u1 u1a"),
        ("u3", "oveq1", "", "|- ( N = 1 -> ( N - 1 ) = ( 1 - 1 ) )"),
        ("u3a", "1m1e0", ""),
        ("u4", "eqtrdi", "u3 u3a"),
        ("u5", "eqeq12d", "u2 u4"),
        ("u6", "ax-1ne0", ""),
        ("u7", "neii", "u6"),
        ("u8", "mtbiri", "u7 u5"),
        ("u9", "con2i", "u8"),
        ("y1", "simpl", "", f"|- ( {W} -> N e. NN )"),
        ("y2", "simpr", "", f"|- ( {W} -> {PHI} = ( N - 1 ) )"),
        ("y3", "syl", "y2 u9"),
        ("y4", "neqned", "y3"),
        ("y5", "eluz2b3", "", f"|- ( {U2} <-> ( N e. NN /\\ N =/= 1 ) )"),
        ("y6", "sylanbrc", "y1 y4 y5"),
        ("y7a", "phibndlem", "", f"|- ( {U2} -> {R} C_ {F} )"),
        ("y7", "syl", "y6 y7a"),
        ("y8a", "phival", "", f"|- ( N e. NN -> {PHI} = ( # ` {R} ) )"),
        ("y8", "syl", "y1 y8a"),
        ("y9", "eqtr3d", "y8 y2"),
        ("y10a", "nnm1nn0", "", "|- ( N e. NN -> ( N - 1 ) e. NN0 )"),
        ("y10", "syl", "y1 y10a"),
        ("y11a", "hashfz1", "",
         f"|- ( ( N - 1 ) e. NN0 -> ( # ` {F} ) = ( N - 1 ) )"),
        ("y11", "syl", "y10 y11a"),
        ("y12", "eqtr4d", "y9 y11"),
        ("y13", "fzfid", "", f"|- ( {W} -> {F} e. Fin )"),
        ("y14", "phphashrd", "y13 y7 y12"),
        ("z1", "simpr", "", f"|- ( {Z} -> z e. ( 2 ... ( N - 1 ) ) )"),
        ("z2", "2eluzge1", ""),
        ("z3a", "fzss1", "", "|- ( 2 e. ( ZZ>= ` 1 ) -> "
         f"( 2 ... ( N - 1 ) ) C_ {F} )"),
        ("z3", "ax-mp", "z2 z3a"),
        ("z4", "sselid", "z3 z1"),
        ("z5", "adantr", "y14", f"|- ( {Z} -> {R} = {F} )"),
        ("z6", "eleqtrrd", "z4 z5"),
        ("e1", "oveq1", "", "|- ( x = z -> ( x gcd N ) = ( z gcd N ) )"),
        ("e2", "eqeq1d", "e1",
         "|- ( x = z -> ( ( x gcd N ) = 1 <-> ( z gcd N ) = 1 ) )"),
        ("e3", "elrab", "e2", f"|- ( z e. {R} <-> "
         "( z e. ( 1 ... N ) /\\ ( z gcd N ) = 1 ) )"),
        ("e4", "sylib", "z6 e3"),
        ("z8", "simprd", "e4"),
        ("z9a", "elfzuz", "", "|- ( z e. ( 2 ... ( N - 1 ) ) -> "
         "z e. ( ZZ>= ` 2 ) )"),
        ("z9", "syl", "z1 z9a"),
        ("z10a", "eluz2nn", "", "|- ( z e. ( ZZ>= ` 2 ) -> z e. NN )"),
        ("z10", "syl", "z9 z10a"),
        ("z11a", "eluz2b3", "",
         "|- ( z e. ( ZZ>= ` 2 ) <-> ( z e. NN /\\ z =/= 1 ) )"),
        ("z11b", "biimpi", "z11a"),
        ("z11c", "syl", "z9 z11b"),
        ("z11", "simprd", "z11c"),
        ("z12", "necomd", "z11"),
        ("z13", "eqnetrd", "z8 z12"),
        ("z14", "neneqd", "z13"),
        ("z15", "adantr", "y1", f"|- ( {Z} -> N e. NN )"),
        ("z16a", "gcdeq", "", "|- ( ( z e. NN /\\ N e. NN ) -> "
         "( ( z gcd N ) = z <-> z || N ) )"),
        ("z16", "syl2anc", "z10 z15 z16a"),
        ("z17", "mtbid", "z14 z16"),
        ("r1", "ralrimiva", "z17"),
        ("r2", "isprm3", "", f"|- ( N e. Prime <-> ( {U2} /\\ "
         "A. z e. ( 2 ... ( N - 1 ) ) -. z || N ) )"),
        ("r3", "sylanbrc", "y6 r1 r2"),
        ("v1", "phiprm", "", f"|- ( N e. Prime -> {PHI} = ( N - 1 ) )"),
        ("v2", "adantl", "v1",
         f"|- ( ( N e. NN /\\ N e. Prime ) -> {PHI} = ( N - 1 ) )"),
        ("qed", "impbida", "r3 v2"),
    ],
    dv=["$d x z N $."],
)

odzeq1 = thm(
    "odzeq1", "orderOf__eq__one__iff", MORD,
    "The order of ` A ` modulo ` N ` is ` 1 ` iff ` A ` is congruent to "
    "` 1 ` .  Compare ~ odzdvds .",
    f"|- ( {C3} -> ( {O} = 1 <-> N || ( A - 1 ) ) )",
    [
        ("a1", "1nn0", ""),
        ("a2", "odzdvds", "", f"|- ( ( {C3} /\\ 1 e. NN0 ) -> "
         f"( N || ( ( A ^ 1 ) - 1 ) <-> {O} || 1 ) )"),
        ("a3", "mpan2", "a1 a2"),
        ("az", "simp2", "", f"|- ( {C3} -> A e. ZZ )"),
        ("ac", "zcnd", "az"),
        ("ae", "exp1d", "ac"),
        ("af", "oveq1d", "ae",
         f"|- ( {C3} -> ( ( A ^ 1 ) - 1 ) = ( A - 1 ) )"),
        ("ag", "breq2d", "af", f"|- ( {C3} -> "
         "( N || ( ( A ^ 1 ) - 1 ) <-> N || ( A - 1 ) ) )"),
        ("o1", "odzcl", "", f"|- ( {C3} -> {O} e. NN )"),
        ("o2", "nnnn0d", "o1"),
        ("o3", "dvds1", "",
         f"|- ( {O} e. NN0 -> ( {O} || 1 <-> {O} = 1 ) )"),
        ("o4", "syl", "o2 o3"),
        ("b1", "bitr3d", "ag a3"),
        ("b2", "bitrd", "b1 o4"),
        ("qed", "bicomd", "b2"),
    ],
)

O1 = "( ( odZ ` N ) ` 1 )"
odz1 = thm(
    "odz1", "orderOf__one", MORD,
    "The order of ` 1 ` modulo ` N ` is ` 1 ` .",
    f"|- ( N e. NN -> {O1} = 1 )",
    [
        ("z", "1z", ""),
        ("z1", "a1i", "z", "|- ( N e. NN -> 1 e. ZZ )"),
        ("n", "id", "", "|- ( N e. NN -> N e. NN )"),
        ("nz", "nnzd", "n"),
        ("g", "1gcd", "", "|- ( N e. ZZ -> ( 1 gcd N ) = 1 )"),
        ("g1", "syl", "nz g"),
        ("e", "odzeq1", "", "|- ( ( N e. NN /\\ 1 e. ZZ /\\ "
         f"( 1 gcd N ) = 1 ) -> ( {O1} = 1 <-> N || ( 1 - 1 ) ) )"),
        ("e1", "syl3anc", "n z1 g1 e"),
        ("d", "dvds0", "", "|- ( N e. ZZ -> N || 0 )"),
        ("d1", "syl", "nz d"),
        ("m", "1m1e0", ""),
        ("d2", "breqtrrdi", "d1 m"),
        ("qed", "mpbird", "d2 e1"),
    ],
)

D = f"( {C3} /\\ K e. NN0 )"
KO = f"( K x. {O} )"
AK = "( A ^ K )"
OK = f"( ( odZ ` N ) ` {AK} )"
odzexpdvds = thm(
    "odzexpdvds", "orderOf__pow__dvd", MORD,
    "The order of a power of ` A ` modulo ` N ` divides the order of "
    "` A ` .  Compare ~ odzdvds .",
    f"|- ( {D} -> {OK} || {O} )",
    [
        ("c", "simpl", "", f"|- ( {D} -> {C3} )"),
        ("k", "simpr", "", f"|- ( {D} -> K e. NN0 )"),
        ("nn", "simpl1", "", f"|- ( {D} -> N e. NN )"),
        ("az", "simpl2", "", f"|- ( {D} -> A e. ZZ )"),
        ("g", "simpl3", "", f"|- ( {D} -> ( A gcd N ) = 1 )"),
        ("o", "odzcl", "", f"|- ( {C3} -> {O} e. NN )"),
        ("o1", "syl", "c o"),
        ("o2", "nnnn0d", "o1"),
        ("oz", "nnzd", "o1"),
        ("kz", "nn0zd", "k"),
        ("dm", "dvdsmul2", "",
         f"|- ( ( K e. ZZ /\\ {O} e. ZZ ) -> {O} || {KO} )"),
        ("dm1", "syl2anc", "kz oz dm"),
        ("ko", "nn0mulcld", "k o2"),
        ("od", "odzdvds", "", f"|- ( ( {C3} /\\ {KO} e. NN0 ) -> "
         f"( N || ( ( A ^ {KO} ) - 1 ) <-> {O} || {KO} ) )"),
        ("od1", "syl2anc", "c ko od"),
        ("od2", "mpbird", "dm1 od1"),
        ("ac", "zcnd", "az"),
        ("em", "expmuld", "ac o2 k"),
        ("e2", "oveq1d", "em", f"|- ( {D} -> ( ( A ^ {KO} ) - 1 ) = "
         f"( ( {AK} ^ {O} ) - 1 ) )"),
        ("e3", "breqtrd", "od2 e2"),
        ("ak", "zexpcld", "az k"),
        ("nz", "nnzd", "nn"),
        ("rp", "rpexp1i", "", "|- ( ( A e. ZZ /\\ N e. ZZ /\\ K e. NN0 ) -> "
         f"( ( A gcd N ) = 1 -> ( {AK} gcd N ) = 1 ) )"),
        ("rp1", "syl3anc", "az nz k rp"),
        ("rp2", "mpd", "g rp1"),
        ("q", "odzdvds", "", f"|- ( ( ( N e. NN /\\ {AK} e. ZZ /\\ "
         f"( {AK} gcd N ) = 1 ) /\\ {O} e. NN0 ) -> "
         f"( N || ( ( {AK} ^ {O} ) - 1 ) <-> {OK} || {O} ) )"),
        ("q1", "syl31anc", "nn ak rp2 o2 q"),
        ("qed", "mpbid", "e3 q1"),
    ],
)

D2 = f"( {C3} /\\ ( K e. NN0 /\\ L e. NN0 ) )"


def ad(name, src, ctx, stmt):
    """Returns an adantr step weakening a step to a larger context."""
    return (name, "adantr", src, f"|- ( {ctx} -> {stmt} )")


def core(p, x, y, hx, hy):
    """Returns steps proving, in the context ` ( D2 /\\ y <_ x ) ` , that
    ` ( ( A ^ x ) mod N ) = ( ( A ^ y ) mod N ) ` iff
    ` ( x mod O ) = ( y mod O ) ` ; the last step is ` p + "r4" ` ."""
    g = f"( {D2} /\\ {y} <_ {x} )"
    ax, ay, dxy = f"( A ^ {x} )", f"( A ^ {y} )", f"( {x} - {y} )"
    w = f"( ( A ^ {dxy} ) - 1 )"
    return [
        (p + "le", "simpr", "", f"|- ( {g} -> {y} <_ {x} )"),
        ad(p + "c", "c", g, C3),
        ad(p + "nn", "nn", g, "N e. NN"),
        ad(p + "az", "az", g, "A e. ZZ"),
        ad(p + "g", "g", g, "( A gcd N ) = 1"),
        ad(p + "x", hx, g, f"{x} e. NN0"),
        ad(p + "y", hy, g, f"{y} e. NN0"),
        ad(p + "o", "o1", g, f"{O} e. NN"),
        (p + "d0", "nn0sub2", "", f"|- ( ( {y} e. NN0 /\\ {x} e. NN0 /\\ "
         f"{y} <_ {x} ) -> {dxy} e. NN0 )"),
        (p + "d", "syl3anc", f"{p}y {p}x {p}le {p}d0"),
        (p + "ac", "zcnd", p + "az"),
        (p + "xc", "nn0cnd", p + "x"),
        (p + "yc", "nn0cnd", p + "y"),
        (p + "e1", "expaddd", f"{p}ac {p}d {p}y"),
        (p + "e2", "pncan3d", f"{p}yc {p}xc"),
        (p + "e3", "oveq2d", p + "e2",
         f"|- ( {g} -> ( A ^ ( {y} + {dxy} ) ) = {ax} )"),
        (p + "e4", "eqtr3d", f"{p}e1 {p}e3"),
        (p + "py", "expcld", f"{p}ac {p}y"),
        (p + "pd", "expcld", f"{p}ac {p}d"),
        (p + "one", "1cnd", "", f"|- ( {g} -> 1 e. CC )"),
        (p + "e5", "subdid", f"{p}py {p}pd {p}one"),
        (p + "e6", "mulridd", p + "py"),
        (p + "e7", "oveq12d", f"{p}e4 {p}e6",
         f"|- ( {g} -> ( ( {ay} x. ( A ^ {dxy} ) ) - ( {ay} x. 1 ) ) = "
         f"( {ax} - {ay} ) )"),
        (p + "e8", "eqtrd", f"{p}e5 {p}e7"),
        (p + "m2", "breq2d", p + "e8", f"|- ( {g} -> ( N || ( {ay} x. {w} ) "
         f"<-> N || ( {ax} - {ay} ) ) )"),
        (p + "nz", "nnzd", p + "nn"),
        (p + "yz", "zexpcld", f"{p}az {p}y"),
        (p + "xz", "zexpcld", f"{p}az {p}x"),
        (p + "dz", "zexpcld", f"{p}az {p}d"),
        (p + "wz", "peano2zm", "", f"|- ( ( A ^ {dxy} ) e. ZZ -> {w} e. ZZ )"),
        (p + "w", "syl", f"{p}dz {p}wz"),
        (p + "r0", "rpexp1i", "", f"|- ( ( A e. ZZ /\\ N e. ZZ /\\ "
         f"{y} e. NN0 ) -> ( ( A gcd N ) = 1 -> ( {ay} gcd N ) = 1 ) )"),
        (p + "r1", "syl3anc", f"{p}az {p}nz {p}y {p}r0"),
        (p + "r2", "mpd", f"{p}g {p}r1"),
        (p + "r3", "gcdcom", "", f"|- ( ( N e. ZZ /\\ {ay} e. ZZ ) -> "
         f"( N gcd {ay} ) = ( {ay} gcd N ) )"),
        (p + "r4a", "syl2anc", f"{p}nz {p}yz {p}r3"),
        (p + "r5", "eqtrd", f"{p}r4a {p}r2"),
        (p + "f0", "coprmdvds", "", f"|- ( ( N e. ZZ /\\ {ay} e. ZZ /\\ "
         f"{w} e. ZZ ) -> ( ( N || ( {ay} x. {w} ) /\\ "
         f"( N gcd {ay} ) = 1 ) -> N || {w} ) )"),
        (p + "f1", "syl3anc", f"{p}nz {p}yz {p}w {p}f0"),
        (p + "f2", "mpan2d", f"{p}r5 {p}f1"),
        (p + "f3", "dvdsmultr2", "", f"|- ( ( N e. ZZ /\\ {ay} e. ZZ /\\ "
         f"{w} e. ZZ ) -> ( N || {w} -> N || ( {ay} x. {w} ) ) )"),
        (p + "f4", "syl3anc", f"{p}nz {p}yz {p}w {p}f3"),
        (p + "m3", "impbid", f"{p}f2 {p}f4"),
        (p + "m4a", "odzdvds", "", f"|- ( ( {C3} /\\ {dxy} e. NN0 ) -> "
         f"( N || {w} <-> {O} || {dxy} ) )"),
        (p + "m4", "syl2anc", f"{p}c {p}d {p}m4a"),
        (p + "m1a", "moddvds", "", f"|- ( ( N e. NN /\\ {ax} e. ZZ /\\ "
         f"{ay} e. ZZ ) -> ( ( {ax} mod N ) = ( {ay} mod N ) <-> "
         f"N || ( {ax} - {ay} ) ) )"),
        (p + "m1", "syl3anc", f"{p}nn {p}xz {p}yz {p}m1a"),
        (p + "xi", "nn0zd", p + "x"),
        (p + "yi", "nn0zd", p + "y"),
        (p + "m5a", "moddvds", "", f"|- ( ( {O} e. NN /\\ {x} e. ZZ /\\ "
         f"{y} e. ZZ ) -> ( ( {x} mod {O} ) = ( {y} mod {O} ) <-> "
         f"{O} || {dxy} ) )"),
        (p + "m5", "syl3anc", f"{p}o {p}xi {p}yi {p}m5a"),
        (p + "s1", "bitr3d", f"{p}m2 {p}m3"),
        (p + "s2", "bitrd", f"{p}m1 {p}s1"),
        (p + "s3", "bitrd", f"{p}s2 {p}m4"),
        (p + "r4", "bitr4d", f"{p}s3 {p}m5"),
    ]


def modeq(a, b, n):
    """Returns ` ( a mod n ) = ( b mod n ) ` ."""
    return f"( {a} mod {n} ) = ( {b} mod {n} )"


odzexpeq = thm(
    "odzexpeq", "pow__eq__pow__iff__modEq", MORD,
    "Two powers of ` A ` are congruent modulo ` N ` iff their exponents "
    "are congruent modulo the order of ` A ` .  Compare ~ odzdvds .",
    f"|- ( {D2} -> ( {modeq('( A ^ K )', '( A ^ L )', 'N')} <-> "
    f"{modeq('K', 'L', O)} ) )",
    [
        ("c", "simpl", "", f"|- ( {D2} -> {C3} )"),
        ("nn", "simpl1", "", f"|- ( {D2} -> N e. NN )"),
        ("az", "simpl2", "", f"|- ( {D2} -> A e. ZZ )"),
        ("g", "simpl3", "", f"|- ( {D2} -> ( A gcd N ) = 1 )"),
        ("k", "simprl", "", f"|- ( {D2} -> K e. NN0 )"),
        ("l", "simprr", "", f"|- ( {D2} -> L e. NN0 )"),
        ("o", "odzcl", "", f"|- ( {C3} -> {O} e. NN )"),
        ("o1", "syl", "c o"),
        ("kr", "nn0red", "k"),
        ("lr", "nn0red", "l"),
    ]
    + core("a", "K", "L", "k", "l")
    + core("b", "L", "K", "l", "k")
    + [
        ("q1", "eqcom", "", f"|- ( {modeq('( A ^ K )', '( A ^ L )', 'N')} "
         f"<-> {modeq('( A ^ L )', '( A ^ K )', 'N')} )"),
        ("q2", "eqcom", "", f"|- ( {modeq('K', 'L', O)} <-> "
         f"{modeq('L', 'K', O)} )"),
        ("q3", "3bitr4g", "br4 q1 q2"),
        ("qed", "lecasei", "lr kr ar4 q3"),
    ],
)

KM = f"( K mod {O} )"
odzexpmod = thm(
    "odzexpmod", "pow__mod__orderOf", MORD,
    "A power of ` A ` is congruent modulo ` N ` to the power whose exponent "
    "is reduced modulo the order of ` A ` .  Compare ~ odzexpeq .",
    f"|- ( {D} -> {modeq('( A ^ ' + KM + ' )', AK, 'N')} )",
    [
        ("c", "simpl", "", f"|- ( {D} -> {C3} )"),
        ("k", "simpr", "", f"|- ( {D} -> K e. NN0 )"),
        ("o", "odzcl", "", f"|- ( {C3} -> {O} e. NN )"),
        ("o1", "syl", "c o"),
        ("kz", "nn0zd", "k"),
        ("m0", "zmodcl", "",
         f"|- ( ( K e. ZZ /\\ {O} e. NN ) -> {KM} e. NN0 )"),
        ("m1", "syl2anc", "kz o1 m0"),
        ("e", "odzexpeq", "", f"|- ( ( {C3} /\\ ( {KM} e. NN0 /\\ "
         f"K e. NN0 ) ) -> ( {modeq('( A ^ ' + KM + ' )', AK, 'N')} <-> "
         f"{modeq(KM, 'K', O)} ) )"),
        ("e1", "syl12anc", "c m1 k e"),
        ("kr", "nn0red", "k"),
        ("orp", "nnrpd", "o1"),
        ("a0", "modabs2", "", f"|- ( ( K e. RR /\\ {O} e. RR+ ) -> "
         f"( {KM} mod {O} ) = {KM} )"),
        ("a1", "syl2anc", "kr orp a0"),
        ("qed", "mpbird", "a1 e1"),
    ],
)

V = "( P e. Prime /\\ A e. ZZ /\\ -. P || A )"
odzprmdvds = thm(
    "odzprmdvds", "ZMod.orderOf__dvd__card__sub__one", MFIN,
    "The order of an integer not divisible by a prime ` P ` modulo ` P ` "
    "divides ` P - 1 ` .  Compare ~ odzphi .",
    f"|- ( {V} -> ( ( odZ ` P ) ` A ) || ( P - 1 ) )",
    [
        ("p", "simp1", "", f"|- ( {V} -> P e. Prime )"),
        ("a", "simp2", "", f"|- ( {V} -> A e. ZZ )"),
        ("n", "simp3", "", f"|- ( {V} -> -. P || A )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("pz", "nnzd", "pn"),
        ("cp", "coprm", "", "|- ( ( P e. Prime /\\ A e. ZZ ) -> "
         "( -. P || A <-> ( P gcd A ) = 1 ) )"),
        ("cp1", "syl2anc", "p a cp"),
        ("cp2", "mpbid", "n cp1"),
        ("gc", "gcdcom", "", "|- ( ( A e. ZZ /\\ P e. ZZ ) -> "
         "( A gcd P ) = ( P gcd A ) )"),
        ("gc1", "syl2anc", "a pz gc"),
        ("gc2", "eqtrd", "gc1 cp2"),
        ("od", "odzphi", "", "|- ( ( P e. NN /\\ A e. ZZ /\\ "
         "( A gcd P ) = 1 ) -> ( ( odZ ` P ) ` A ) || ( phi ` P ) )"),
        ("od1", "syl3anc", "pn a gc2 od"),
        ("f0", "phiprm", "", "|- ( P e. Prime -> ( phi ` P ) = ( P - 1 ) )"),
        ("f1", "syl", "p f0"),
        ("qed", "breqtrd", "od1 f1"),
    ],
)

ALL = [
    phile, philt, phi2, phiprmpwp1, phimulprm, phieven, phiodd, phieq1,
    phiprmb, odzeq1, odz1, odzexpdvds, odzexpeq, odzexpmod, odzprmdvds,
]
