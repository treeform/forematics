"""The p-adic valuation ` pCnt ` of integers, and the totient of a prime
times a multiple of it (Mathlib multiplicity of naturals, Nat.totient)."""
AUTHOR = "opus"
MPV = "Mathlib.NumberTheory.Padics.PadicVal.Basic"
MPN = "Mathlib.Data.Nat.PadicValNat"
MTOT = "Mathlib.Data.Nat.Totient"


def thm(label, lean, module, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


NZ = "( N e. ZZ /\\ N =/= 0 )"
VN = "( P pCnt N )"

pcprm = thm(
    "pcprm", "Nat.Prime.multiplicity__self", MPV,
    "The valuation of a prime at itself is ` 1 ` .  Compare ~ pcid .",
    "|- ( P e. Prime -> ( P pCnt P ) = 1 )",
    [
        ("z", "1z", ""),
        ("a", "pcid", "",
         "|- ( ( P e. Prime /\\ 1 e. ZZ ) -> ( P pCnt ( P ^ 1 ) ) = 1 )"),
        ("b", "mpan2", "z a"),
        ("p", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pc", "zcnd", "p"),
        ("e", "exp1d", "pc"),
        ("f", "oveq2d", "e", "|- ( P e. Prime -> "
         "( P pCnt ( P ^ 1 ) ) = ( P pCnt P ) )"),
        ("qed", "eqtr3d", "f b"),
    ],
)

T = "( P e. Prime /\\ Q e. Prime /\\ P =/= Q )"
pcprmne = thm(
    "pcprmne", "multiplicity__primes", MPV,
    "The valuation of a prime at a different prime is ` 0 ` .  Compare "
    "~ pceq0 .",
    f"|- ( {T} -> ( P pCnt Q ) = 0 )",
    [
        ("p", "simp1", "", f"|- ( {T} -> P e. Prime )"),
        ("q", "simp2", "", f"|- ( {T} -> Q e. Prime )"),
        ("ne", "simp3", "", f"|- ( {T} -> P =/= Q )"),
        ("q0", "prmnn", "", "|- ( Q e. Prime -> Q e. NN )"),
        ("qn", "syl", "q q0"),
        ("e0", "pceq0", "", "|- ( ( P e. Prime /\\ Q e. NN ) -> "
         "( ( P pCnt Q ) = 0 <-> -. P || Q ) )"),
        ("e1", "syl2anc", "p qn e0"),
        ("u0", "prmuz2", "", "|- ( P e. Prime -> P e. ( ZZ>= ` 2 ) )"),
        ("u1", "syl", "p u0"),
        ("d0", "dvdsprm", "", "|- ( ( P e. ( ZZ>= ` 2 ) /\\ Q e. Prime ) -> "
         "( P || Q <-> P = Q ) )"),
        ("d1", "syl2anc", "u1 q d0"),
        ("n1", "neneqd", "ne"),
        ("d2", "mtbird", "n1 d1"),
        ("qed", "mpbird", "d2 e1"),
    ],
)

T3 = f"( P e. Prime /\\ {NZ} /\\ K e. NN0 )"
PK = "( P ^ K )"
pcdivexp = thm(
    "pcdivexp", "Nat.multiplicity__div__pow", MPV,
    "Dividing by ` ( P ^ K ) ` lowers the ` P ` -adic valuation by ` K ` .  "
    "Unlike in Mathlib, no divisibility is needed, because the quotient is "
    "a rational number.  Compare ~ pcdiv .",
    f"|- ( {T3} -> ( P pCnt ( N / {PK} ) ) = ( {VN} - K ) )",
    [
        ("p", "simp1", "", f"|- ( {T3} -> P e. Prime )"),
        ("nz", "simp2", "", f"|- ( {T3} -> {NZ} )"),
        ("k", "simp3", "", f"|- ( {T3} -> K e. NN0 )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("pk", "nnexpcld", "pn k"),
        ("a0", "pcdiv", "", f"|- ( ( P e. Prime /\\ {NZ} /\\ {PK} e. NN ) -> "
         f"( P pCnt ( N / {PK} ) ) = ( {VN} - ( P pCnt {PK} ) ) )"),
        ("a", "syl3anc", "p nz pk a0"),
        ("b0", "pcidlem", "",
         f"|- ( ( P e. Prime /\\ K e. NN0 ) -> ( P pCnt {PK} ) = K )"),
        ("b", "syl2anc", "p k b0"),
        ("c", "oveq2d", "b", f"|- ( {T3} -> ( {VN} - ( P pCnt {PK} ) ) = "
         f"( {VN} - K ) )"),
        ("qed", "eqtrd", "a c"),
    ],
)

T2 = f"( P e. Prime /\\ {NZ} )"
pcdivprm = thm(
    "pcdivprm", "Nat.multiplicity__div", MPV,
    "Dividing by ` P ` lowers the ` P ` -adic valuation by ` 1 ` .  Unlike "
    "in Mathlib, no divisibility is needed, because the quotient is a "
    "rational number.  Compare ~ pcdiv .",
    f"|- ( {T2} -> ( P pCnt ( N / P ) ) = ( {VN} - 1 ) )",
    [
        ("p", "simpl", "", f"|- ( {T2} -> P e. Prime )"),
        ("nz", "simpr", "", f"|- ( {T2} -> {NZ} )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("a0", "pcdiv", "", f"|- ( ( P e. Prime /\\ {NZ} /\\ P e. NN ) -> "
         f"( P pCnt ( N / P ) ) = ( {VN} - ( P pCnt P ) ) )"),
        ("a", "syl3anc", "p nz pn a0"),
        ("b0", "pcprm", "", "|- ( P e. Prime -> ( P pCnt P ) = 1 )"),
        ("b", "syl", "p b0"),
        ("c", "oveq2d", "b",
         f"|- ( {T2} -> ( {VN} - ( P pCnt P ) ) = ( {VN} - 1 ) )"),
        ("qed", "eqtrd", "a c"),
    ],
)

MD = "( M e. NN /\\ -. P || M )"
T4 = f"( P e. Prime /\\ {NZ} /\\ {MD} )"
pcdivndvds = thm(
    "pcdivndvds", "Nat.multiplicity__div'", MPV,
    "Dividing by a number not divisible by ` P ` does not change the "
    "` P ` -adic valuation.  Unlike in Mathlib, no divisibility is needed, "
    "because the quotient is a rational number.  Compare ~ pcdiv .",
    f"|- ( {T4} -> ( P pCnt ( N / M ) ) = {VN} )",
    [
        ("p", "simp1", "", f"|- ( {T4} -> P e. Prime )"),
        ("nz", "simp2", "", f"|- ( {T4} -> {NZ} )"),
        ("md", "simp3", "", f"|- ( {T4} -> {MD} )"),
        ("m", "simpld", "md"),
        ("nd", "simprd", "md"),
        ("a0", "pcdiv", "", f"|- ( ( P e. Prime /\\ {NZ} /\\ M e. NN ) -> "
         f"( P pCnt ( N / M ) ) = ( {VN} - ( P pCnt M ) ) )"),
        ("a", "syl3anc", "p nz m a0"),
        ("e0", "pceq0", "", "|- ( ( P e. Prime /\\ M e. NN ) -> "
         "( ( P pCnt M ) = 0 <-> -. P || M ) )"),
        ("e1", "syl2anc", "p m e0"),
        ("e2", "mpbird", "nd e1"),
        ("c", "oveq2d", "e2",
         f"|- ( {T4} -> ( {VN} - ( P pCnt M ) ) = ( {VN} - 0 ) )"),
        ("v0", "pczcl", "", f"|- ( ( P e. Prime /\\ {NZ} ) -> {VN} e. NN0 )"),
        ("v1", "syl2anc", "p nz v0"),
        ("v2", "nn0cnd", "v1"),
        ("v3", "subid1d", "v2"),
        ("c1", "eqtrd", "a c"),
        ("qed", "eqtrd", "c1 v3"),
    ],
)

T5 = "( P e. Prime /\\ N e. NN )"
PV = f"( P ^ {VN} )"
pcltself = thm(
    "pcltself", "Nat.multiplicity__lt__self", MPN,
    "The ` P ` -adic valuation of a positive integer is less than the "
    "integer.  Compare ~ pcdvds .",
    f"|- ( {T5} -> {VN} < N )",
    [
        ("p", "simpl", "", f"|- ( {T5} -> P e. Prime )"),
        ("n", "simpr", "", f"|- ( {T5} -> N e. NN )"),
        ("v", "pccld", "p n"),
        ("u0", "prmuz2", "", "|- ( P e. Prime -> P e. ( ZZ>= ` 2 ) )"),
        ("u1", "syl", "p u0"),
        ("b0", "bernneq3", "", "|- ( ( P e. ( ZZ>= ` 2 ) /\\ "
         f"{VN} e. NN0 ) -> {VN} < {PV} )"),
        ("b", "syl2anc", "u1 v b0"),
        ("d", "pcdvds", "", f"|- ( {T5} -> {PV} || N )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("pv", "nnexpcld", "pn v"),
        ("pvz", "nnzd", "pv"),
        ("l0", "dvdsle", "", f"|- ( ( {PV} e. ZZ /\\ N e. NN ) -> "
         f"( {PV} || N -> {PV} <_ N ) )"),
        ("l1", "syl2anc", "pvz n l0"),
        ("l", "mpd", "d l1"),
        ("vr", "nn0red", "v"),
        ("pvr", "nnred", "pv"),
        ("nr", "nnred", "n"),
        ("qed", "ltletrd", "vr pvr nr b l"),
    ],
)

T6 = "( P e. Prime /\\ A e. NN /\\ B e. NN )"
VA, VB = "( P pCnt A )", "( P pCnt B )"
VG, VL = "( P pCnt ( A gcd B ) )", "( P pCnt ( A lcm B ) )"
IF = f"if ( {VA} <_ {VB} , {VB} , {VA} )"
C1 = f"( {T6} /\\ {VA} <_ {VB} )"
C2 = f"( {T6} /\\ -. {VA} <_ {VB} )"


def ad(name, src, ctx, stmt):
    """Returns an adantr step weakening a step to a larger context."""
    return (name, "adantr", src, f"|- ( {ctx} -> {stmt} )")


pclcm = thm(
    "pclcm", None, MPV,
    "The ` P ` -adic valuation of a least common multiple is the larger of "
    "the two valuations.  This is the pointwise form of "
    "\"Nat.factorization__lcm\" in Mathlib.Data.Nat.Factorization.Basic, "
    "where \"multiplicity\" and \"factorization\" agree at primes.  Compare "
    "~ pcgcd .",
    f"|- ( {T6} -> {VL} = {IF} )",
    [
        ("p", "simp1", "", f"|- ( {T6} -> P e. Prime )"),
        ("a", "simp2", "", f"|- ( {T6} -> A e. NN )"),
        ("b", "simp3", "", f"|- ( {T6} -> B e. NN )"),
        ("az", "nnzd", "a"),
        ("bz", "nnzd", "b"),
        ("a0", "nnne0d", "a"),
        ("b0", "nnne0d", "b"),
        ("aa", "jca", "az a0"),
        ("bb", "jca", "bz b0"),
        ("o1", "jca", "a0 b0"),
        ("o2", "neanior", "", "|- ( ( A =/= 0 /\\ B =/= 0 ) <-> "
         "-. ( A = 0 \\/ B = 0 ) )"),
        ("o3", "sylib", "o1 o2"),
        ("l0", "lcmn0cl", "", "|- ( ( ( A e. ZZ /\\ B e. ZZ ) /\\ "
         "-. ( A = 0 \\/ B = 0 ) ) -> ( A lcm B ) e. NN )"),
        ("l", "syl21anc", "az bz o3 l0"),
        ("g0", "gcdnncl", "",
         "|- ( ( A e. NN /\\ B e. NN ) -> ( A gcd B ) e. NN )"),
        ("g", "syl2anc", "a b g0"),
        ("lz", "nnzd", "l"),
        ("gz", "nnzd", "g"),
        ("l1", "nnne0d", "l"),
        ("g1", "nnne0d", "g"),
        ("ll", "jca", "lz l1"),
        ("gg", "jca", "gz g1"),
        ("m0", "lcmgcd", "", "|- ( ( A e. ZZ /\\ B e. ZZ ) -> "
         "( ( A lcm B ) x. ( A gcd B ) ) = ( abs ` ( A x. B ) ) )"),
        ("m1", "syl2anc", "az bz m0"),
        ("ab", "nnmulcld", "a b"),
        ("abr", "nnred", "ab"),
        ("ab0", "nnnn0d", "ab"),
        ("ab1", "nn0ge0d", "ab0"),
        ("m2", "absidd", "abr ab1"),
        ("m3", "eqtrd", "m1 m2"),
        ("m4", "oveq2d", "m3", f"|- ( {T6} -> "
         "( P pCnt ( ( A lcm B ) x. ( A gcd B ) ) ) = "
         "( P pCnt ( A x. B ) ) )"),
        ("m5", "pcmul", "", "|- ( ( P e. Prime /\\ "
         "( ( A lcm B ) e. ZZ /\\ ( A lcm B ) =/= 0 ) /\\ "
         "( ( A gcd B ) e. ZZ /\\ ( A gcd B ) =/= 0 ) ) -> "
         "( P pCnt ( ( A lcm B ) x. ( A gcd B ) ) ) = "
         f"( {VL} + {VG} ) )"),
        ("m6", "syl3anc", "p ll gg m5"),
        ("m7", "pcmul", "", "|- ( ( P e. Prime /\\ ( A e. ZZ /\\ A =/= 0 ) "
         "/\\ ( B e. ZZ /\\ B =/= 0 ) ) -> "
         f"( P pCnt ( A x. B ) ) = ( {VA} + {VB} ) )"),
        ("m8", "syl3anc", "p aa bb m7"),
        ("m9", "eqtr3d", "m6 m4"),
        ("idn", "eqtrd", "m9 m8"),
        ("vl", "pccld", "p l"),
        ("vg", "pccld", "p g"),
        ("va", "pccld", "p a"),
        ("vb", "pccld", "p b"),
        ("vlc", "nn0cnd", "vl"),
        ("vgc", "nn0cnd", "vg"),
        ("vac", "nn0cnd", "va"),
        ("vbc", "nn0cnd", "vb"),
        ("x1", "pncand", "vlc vgc"),
        ("x2", "oveq1d", "idn", f"|- ( {T6} -> ( ( {VL} + {VG} ) - {VG} ) = "
         f"( ( {VA} + {VB} ) - {VG} ) )"),
        ("x3", "eqtr3d", "x1 x2"),
        # The case where the valuation of A is at most that of B.
        ("c1", "simpr", "", f"|- ( {C1} -> {VA} <_ {VB} )"),
        ad("c1p", "p", C1, "P e. Prime"),
        ad("c1a", "az", C1, "A e. ZZ"),
        ad("c1b", "bz", C1, "B e. ZZ"),
        ("c1g0", "pcgcd1", "", "|- ( ( ( P e. Prime /\\ A e. ZZ /\\ "
         f"B e. ZZ ) /\\ {VA} <_ {VB} ) -> {VG} = {VA} )"),
        ("c1g", "syl31anc", "c1p c1a c1b c1 c1g0"),
        ("c1e", "oveq2d", "c1g", f"|- ( {C1} -> ( ( {VA} + {VB} ) - {VG} ) "
         f"= ( ( {VA} + {VB} ) - {VA} ) )"),
        ad("c1ac", "vac", C1, f"{VA} e. CC"),
        ad("c1bc", "vbc", C1, f"{VB} e. CC"),
        ("c1f", "pncan2d", "c1ac c1bc"),
        ad("c1x", "x3", C1, f"{VL} = ( ( {VA} + {VB} ) - {VG} )"),
        ("c1h", "eqtrd", "c1x c1e"),
        ("c1k", "eqtrd", "c1h c1f"),
        ("c1i", "iftrue", "", f"|- ( {VA} <_ {VB} -> {IF} = {VB} )"),
        ("c1j", "syl", "c1 c1i"),
        ("c1q", "eqtr4d", "c1k c1j"),
        # The case where the valuation of B is smaller.
        ("c2", "simpr", "", f"|- ( {C2} -> -. {VA} <_ {VB} )"),
        ad("c2p", "p", C2, "P e. Prime"),
        ad("c2a", "az", C2, "A e. ZZ"),
        ad("c2b", "bz", C2, "B e. ZZ"),
        ad("c2ar", "va", C2, f"{VA} e. NN0"),
        ad("c2br", "vb", C2, f"{VB} e. NN0"),
        ("c2ar1", "nn0red", "c2ar"),
        ("c2br1", "nn0red", "c2br"),
        ("c2l0", "ltnled", "c2br1 c2ar1"),
        ("c2l1", "mpbird", "c2 c2l0"),
        ("c2l", "ltled", "c2br1 c2ar1 c2l1"),
        ("c2g0", "pcgcd1", "", "|- ( ( ( P e. Prime /\\ B e. ZZ /\\ "
         f"A e. ZZ ) /\\ {VB} <_ {VA} ) -> ( P pCnt ( B gcd A ) ) = {VB} )"),
        ("c2g1", "syl31anc", "c2p c2b c2a c2l c2g0"),
        ("c2c0", "gcdcom", "", "|- ( ( B e. ZZ /\\ A e. ZZ ) -> "
         "( B gcd A ) = ( A gcd B ) )"),
        ("c2c1", "syl2anc", "c2b c2a c2c0"),
        ("c2c2", "oveq2d", "c2c1",
         f"|- ( {C2} -> ( P pCnt ( B gcd A ) ) = {VG} )"),
        ("c2g", "eqtr3d", "c2c2 c2g1"),
        ("c2e", "oveq2d", "c2g", f"|- ( {C2} -> ( ( {VA} + {VB} ) - {VG} ) "
         f"= ( ( {VA} + {VB} ) - {VB} ) )"),
        ad("c2ac", "vac", C2, f"{VA} e. CC"),
        ad("c2bc", "vbc", C2, f"{VB} e. CC"),
        ("c2f", "pncand", "c2ac c2bc"),
        ad("c2x", "x3", C2, f"{VL} = ( ( {VA} + {VB} ) - {VG} )"),
        ("c2h", "eqtrd", "c2x c2e"),
        ("c2k", "eqtrd", "c2h c2f"),
        ("c2i", "iffalse", "", f"|- ( -. {VA} <_ {VB} -> {IF} = {VA} )"),
        ("c2j", "syl", "c2 c2i"),
        ("c2q", "eqtr4d", "c2k c2j"),
        ("qed", "pm2.61dan", "c1q c2q"),
    ],
)

T7 = "( P e. Prime /\\ N e. NN /\\ P || N )"
Q = f"( P ^ {VN} )"
M = f"( N / {Q} )"
Q1 = f"( P ^ ( {VN} + 1 ) )"
W = f"( P ^ ( {VN} - 1 ) )"
S = "( P - 1 )"
FM = f"( phi ` {M} )"
phimulprmdvds = thm(
    "phimulprmdvds", None, MTOT,
    "The Euler ` phi ` function of a prime times a multiple of it.  This is "
    "the prime case of \"Nat.totient__mul__of__dvd\" in Mathlib, whose "
    "former name \"Nat.totient__mul__of__prime__of__dvd\" is kept there as "
    "a deprecated alias.  Compare ~ phimul .",
    f"|- ( {T7} -> ( phi ` ( P x. N ) ) = ( P x. ( phi ` N ) ) )",
    [
        ("p", "simp1", "", f"|- ( {T7} -> P e. Prime )"),
        ("n", "simp2", "", f"|- ( {T7} -> N e. NN )"),
        ("d", "simp3", "", f"|- ( {T7} -> P || N )"),
        ("p0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p p0"),
        ("pz", "nnzd", "pn"),
        ("pc", "nncnd", "pn"),
        ("v", "pccld", "p n"),
        ("vn0", "pcelnn", "", f"|- ( {T5} -> ( {VN} e. NN <-> P || N ) )"),
        ("vn1", "syl2anc", "p n vn0"),
        ("vn", "mpbird", "d vn1"),
        ("q", "nnexpcld", "pn v"),
        ("qd0", "pcdvds", "", f"|- ( {T5} -> {Q} || N )"),
        ("qd", "syl2anc", "p n qd0"),
        ("m0", "nndivdvds", "", f"|- ( ( N e. NN /\\ {Q} e. NN ) -> "
         f"( {Q} || N <-> {M} e. NN ) )"),
        ("m1", "syl2anc", "n q m0"),
        ("m", "mpbid", "qd m1"),
        ("mz", "nnzd", "m"),
        ("nd0", "pcndvds2", "", f"|- ( {T5} -> -. P || {M} )"),
        ("nd", "syl2anc", "p n nd0"),
        ("cp0", "coprm", "", f"|- ( ( P e. Prime /\\ {M} e. ZZ ) -> "
         f"( -. P || {M} <-> ( P gcd {M} ) = 1 ) )"),
        ("cp1", "syl2anc", "p mz cp0"),
        ("cp", "mpbid", "nd cp1"),
        ("v1", "peano2nn0", "", f"|- ( {VN} e. NN0 -> ( {VN} + 1 ) e. NN0 )"),
        ("v1a", "syl", "v v1"),
        ("v1n0", "nn0p1nn", "", f"|- ( {VN} e. NN0 -> ( {VN} + 1 ) e. NN )"),
        ("v1n", "syl", "v v1n0"),
        ("q1", "nnexpcld", "pn v1a"),
        ("r0", "rpexp1i", "", f"|- ( ( P e. ZZ /\\ {M} e. ZZ /\\ "
         f"{VN} e. NN0 ) -> ( ( P gcd {M} ) = 1 -> ( {Q} gcd {M} ) = 1 ) )"),
        ("r1", "syl3anc", "pz mz v r0"),
        ("r", "mpd", "cp r1"),
        ("s0", "rpexp1i", "", f"|- ( ( P e. ZZ /\\ {M} e. ZZ /\\ "
         f"( {VN} + 1 ) e. NN0 ) -> ( ( P gcd {M} ) = 1 -> "
         f"( {Q1} gcd {M} ) = 1 ) )"),
        ("s1", "syl3anc", "pz mz v1a s0"),
        ("s", "mpd", "cp s1"),
        ("nc", "nncnd", "n"),
        ("qc", "nncnd", "q"),
        ("mc", "nncnd", "m"),
        ("q0", "nnne0d", "q"),
        ("e1", "divcan2d", "nc qc q0"),
        ("e2", "expp1d", "pc v"),
        ("e3", "mulcomd", "qc pc"),
        ("e4", "eqtrd", "e2 e3"),
        ("e5", "oveq1d", "e4", f"|- ( {T7} -> ( {Q1} x. {M} ) = "
         f"( ( P x. {Q} ) x. {M} ) )"),
        ("e6", "mulassd", "pc qc mc"),
        ("e7", "oveq2d", "e1",
         f"|- ( {T7} -> ( P x. ( {Q} x. {M} ) ) = ( P x. N ) )"),
        ("e8", "eqtrd", "e5 e6"),
        ("e9", "eqtrd", "e8 e7"),
        ("f1", "fveq2d", "e9", f"|- ( {T7} -> ( phi ` ( {Q1} x. {M} ) ) = "
         "( phi ` ( P x. N ) ) )"),
        ("k0", "phimul", "", f"|- ( ( {Q1} e. NN /\\ {M} e. NN /\\ "
         f"( {Q1} gcd {M} ) = 1 ) -> ( phi ` ( {Q1} x. {M} ) ) = "
         f"( ( phi ` {Q1} ) x. {FM} ) )"),
        ("k1", "syl3anc", "q1 m s k0"),
        ("k2", "eqtr3d", "f1 k1"),
        ("k3a", "phiprmpw", "", f"|- ( ( P e. Prime /\\ ( {VN} + 1 ) e. NN ) "
         f"-> ( phi ` {Q1} ) = ( ( P ^ ( ( {VN} + 1 ) - 1 ) ) x. {S} ) )"),
        ("k3", "syl2anc", "p v1n k3a"),
        ("vc", "nn0cnd", "v"),
        ("k4a", "pncan1", "",
         f"|- ( {VN} e. CC -> ( ( {VN} + 1 ) - 1 ) = {VN} )"),
        ("k4b", "syl", "vc k4a"),
        ("k4c", "oveq2d", "k4b",
         f"|- ( {T7} -> ( P ^ ( ( {VN} + 1 ) - 1 ) ) = {Q} )"),
        ("k4", "oveq1d", "k4c", f"|- ( {T7} -> "
         f"( ( P ^ ( ( {VN} + 1 ) - 1 ) ) x. {S} ) = ( {Q} x. {S} ) )"),
        ("k5", "eqtrd", "k3 k4"),
        ("k6", "oveq1d", "k5", f"|- ( {T7} -> ( ( phi ` {Q1} ) x. {FM} ) = "
         f"( ( {Q} x. {S} ) x. {FM} ) )"),
        ("k7", "eqtrd", "k2 k6"),
        ("j0", "phimul", "", f"|- ( ( {Q} e. NN /\\ {M} e. NN /\\ "
         f"( {Q} gcd {M} ) = 1 ) -> ( phi ` ( {Q} x. {M} ) ) = "
         f"( ( phi ` {Q} ) x. {FM} ) )"),
        ("j1", "syl3anc", "q m r j0"),
        ("j2", "fveq2d", "e1",
         f"|- ( {T7} -> ( phi ` ( {Q} x. {M} ) ) = ( phi ` N ) )"),
        ("j3", "eqtr3d", "j2 j1"),
        ("j4a", "phiprmpw", "", f"|- ( ( P e. Prime /\\ {VN} e. NN ) -> "
         f"( phi ` {Q} ) = ( {W} x. {S} ) )"),
        ("j4", "syl2anc", "p vn j4a"),
        ("j5", "oveq1d", "j4", f"|- ( {T7} -> ( ( phi ` {Q} ) x. {FM} ) = "
         f"( ( {W} x. {S} ) x. {FM} ) )"),
        ("g1", "eqtrd", "j3 j5"),
        ("g2", "oveq2d", "g1", f"|- ( {T7} -> ( P x. ( phi ` N ) ) = "
         f"( P x. ( ( {W} x. {S} ) x. {FM} ) ) )"),
        ("vm0", "nnm1nn0", "", f"|- ( {VN} e. NN -> ( {VN} - 1 ) e. NN0 )"),
        ("vm", "syl", "vn vm0"),
        ("wc", "expcld", "pc vm"),
        ("sn0", "nnm1nn0", "", f"|- ( P e. NN -> {S} e. NN0 )"),
        ("sn", "syl", "pn sn0"),
        ("sc", "nn0cnd", "sn"),
        ("fm", "phicld", "m"),
        ("fc", "nncnd", "fm"),
        ("wsc", "mulcld", "wc sc"),
        ("g3", "mulassd", "pc wsc fc"),
        ("g4", "mulassd", "pc wc sc"),
        ("g5", "mulcomd", "pc wc"),
        ("g6a", "expm1t", "", f"|- ( ( P e. CC /\\ {VN} e. NN ) -> "
         f"{Q} = ( {W} x. P ) )"),
        ("g6", "syl2anc", "pc vn g6a"),
        ("g6b", "eqtr4d", "g5 g6"),
        ("g7", "oveq1d", "g6b", f"|- ( {T7} -> ( ( P x. {W} ) x. {S} ) = "
         f"( {Q} x. {S} ) )"),
        ("h1", "eqtr3d", "g7 g4"),
        ("h2", "oveq1d", "h1", f"|- ( {T7} -> ( ( {Q} x. {S} ) x. {FM} ) = "
         f"( ( P x. ( {W} x. {S} ) ) x. {FM} ) )"),
        ("h3", "eqtrd", "h2 g3"),
        ("h4", "eqtrd", "k7 h3"),
        ("qed", "eqtr4d", "h4 g2"),
    ],
)

ALL = [
    pcprm, pcprmne, pcdivexp, pcdivprm, pcdivndvds, pcltself, pclcm,
    phimulprmdvds,
]
