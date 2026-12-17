"""Mobius function values, von Mangoldt function at powers and its sign, and
Chebyshev and prime counting functions at small arguments (Mathlib
ArithmeticFunction.Moebius, ArithmeticFunction.VonMangoldt, Chebyshev,
PrimeCounting)."""
AUTHOR = "opus"
MMO = "Mathlib.NumberTheory.ArithmeticFunction.Moebius"
MVM = "Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt"
MCH = "Mathlib.NumberTheory.Chebyshev"
MPC = "Mathlib.NumberTheory.PrimeCounting"

M = "( mmu ` A )"
SA = "{ p e. Prime | p || A }"
NA = f"( # ` {SA} )"
PPW = "E. p e. Prime E. k e. NN A = ( p ^ k )"


def thm(label, lean, module, text, concl, steps, dv=()):
    """Packs one closed theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps, dvlines=list(dv),
    )


S1 = "{ p e. Prime | p || 1 }"

mu1 = thm(
    "mu1", "ArithmeticFunction.moebius__apply__one", MMO,
    "The Mobius function at ` 1 ` .  Compare ~ sqf1 and ~ muval2 .",
    "|- ( mmu ` 1 ) = 1",
    [
        ("n1", "1nn", ""),
        ("s1", "sqf1", ""),
        ("vi", "muval2", "", "|- ( ( 1 e. NN /\\ ( mmu ` 1 ) =/= 0 ) -> "
         f"( mmu ` 1 ) = ( -u 1 ^ ( # ` {S1} ) ) )"),
        ("v", "mp2an", "n1 s1 vi"),
        ("e0", "nprmdvds1", "", "|- ( p e. Prime -> -. p || 1 )"),
        ("e1", "rgen", "e0", "|- A. p e. Prime -. p || 1"),
        ("e2", "rabeq0", "", f"|- ( {S1} = (/) <-> "
         "A. p e. Prime -. p || 1 )"),
        ("e", "mpbir", "e1 e2"),
        ("h", "fveq2i", "e", f"|- ( # ` {S1} ) = ( # ` (/) )"),
        ("h0", "hash0", ""),
        ("hh", "eqtri", "h h0"),
        ("o", "oveq2i", "hh", f"|- ( -u 1 ^ ( # ` {S1} ) ) = "
         "( -u 1 ^ 0 )"),
        ("nc", "neg1cn", ""),
        ("x0i", "exp0", "", "|- ( -u 1 e. CC -> ( -u 1 ^ 0 ) = 1 )"),
        ("x0", "ax-mp", "nc x0i"),
        ("qed", "3eqtri", "v o x0"),
    ],
)

CP = "( P e. Prime /\\ p e. Prime )"
SP = "{ p e. Prime | p || P }"

muprm = thm(
    "muprm", "ArithmeticFunction.moebius__apply__prime", MMO,
    "The Mobius function at a prime is ` -u 1 ` .  Compare ~ sqfprm and "
    "~ vmaprm .",
    "|- ( P e. Prime -> ( mmu ` P ) = -u 1 )",
    [
        ("pn", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("s", "sqfprm", "", "|- ( P e. Prime -> ( mmu ` P ) =/= 0 )"),
        ("vi", "muval2", "", "|- ( ( P e. NN /\\ ( mmu ` P ) =/= 0 ) -> "
         f"( mmu ` P ) = ( -u 1 ^ ( # ` {SP} ) ) )"),
        ("v", "syl2anc", "pn s vi"),
        ("r1", "simpr", "", f"|- ( {CP} -> p e. Prime )"),
        ("r2i", "prmuz2", "", "|- ( p e. Prime -> p e. ( ZZ>= ` 2 ) )"),
        ("r2", "syl", "r1 r2i"),
        ("r3", "simpl", "", f"|- ( {CP} -> P e. Prime )"),
        ("ri", "dvdsprm", "", "|- ( ( p e. ( ZZ>= ` 2 ) /\\ P e. Prime ) "
         "-> ( p || P <-> p = P ) )"),
        ("r", "syl2anc", "r2 r3 ri"),
        ("re", "rabbidva", "r", f"|- ( P e. Prime -> {SP} = "
         "{ p e. Prime | p = P } )"),
        ("rs", "rabsn", "", "|- ( P e. Prime -> { p e. Prime | p = P } = "
         "{ P } )"),
        ("rr", "eqtrd", "re rs"),
        ("h", "fveq2d", "rr", f"|- ( P e. Prime -> ( # ` {SP} ) = "
         "( # ` { P } ) )"),
        ("hs", "hashsng", "", "|- ( P e. Prime -> ( # ` { P } ) = 1 )"),
        ("h2", "eqtrd", "h hs"),
        ("o", "oveq2d", "h2", f"|- ( P e. Prime -> ( -u 1 ^ ( # ` {SP} ) ) "
         "= ( -u 1 ^ 1 ) )"),
        ("nc", "neg1cn", ""),
        ("x1i", "exp1", "", "|- ( -u 1 e. CC -> ( -u 1 ^ 1 ) = -u 1 )"),
        ("x1", "ax-mp", "nc x1i"),
        ("x", "a1i", "x1", "|- ( P e. Prime -> ( -u 1 ^ 1 ) = -u 1 )"),
        ("qed", "3eqtrd", "v o x"),
    ],
    ["$d p P $."],
)

C2 = "( P e. Prime /\\ K e. ( ZZ>= ` 2 ) )"

muprmpw2 = thm(
    "muprmpw2", "ArithmeticFunction.moebius__apply__isPrimePow__not__prime",
    MMO,
    "The Mobius function vanishes at a prime power that is not a prime, "
    "written with an exponent at least ` 2 ` .  Compare ~ muprmpw .",
    f"|- ( {C2} -> ( mmu ` ( P ^ K ) ) = 0 )",
    [
        ("p", "simpl", "", f"|- ( {C2} -> P e. Prime )"),
        ("k", "simpr", "", f"|- ( {C2} -> K e. ( ZZ>= ` 2 ) )"),
        ("pni", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p pni"),
        ("kni", "eluz2nn", "", "|- ( K e. ( ZZ>= ` 2 ) -> K e. NN )"),
        ("kn", "syl", "k kni"),
        ("k0", "nnnn0d", "kn"),
        ("a", "nnexpcld", "pn k0"),
        ("ui", "prmuz2", "", "|- ( P e. Prime -> P e. ( ZZ>= ` 2 ) )"),
        ("u", "syl", "p ui"),
        ("pz", "nnzd", "pn"),
        ("t0", "2nn0", ""),
        ("t", "a1i", "t0", f"|- ( {C2} -> 2 e. NN0 )"),
        ("di", "dvdsexp", "", "|- ( ( P e. ZZ /\\ 2 e. NN0 /\\ "
         "K e. ( ZZ>= ` 2 ) ) -> ( P ^ 2 ) || ( P ^ K ) )"),
        ("d", "syl3anc", "pz t k di"),
        ("mi", "muval1", "", "|- ( ( ( P ^ K ) e. NN /\\ "
         "P e. ( ZZ>= ` 2 ) /\\ ( P ^ 2 ) || ( P ^ K ) ) -> "
         "( mmu ` ( P ^ K ) ) = 0 )"),
        ("qed", "syl3anc", "a u d mi"),
    ],
)

CK = "( P e. Prime /\\ K e. NN )"
IF = "if ( K = 1 , -u 1 , 0 )"
T = f"( {CK} /\\ K = 1 )"
F = f"( {CK} /\\ K =/= 1 )"

muprmpw = thm(
    "muprmpw", "ArithmeticFunction.moebius__apply__prime__pow", MMO,
    "The Mobius function at a positive power of a prime.  Compare ~ muprm "
    "and ~ muprmpw2 .",
    f"|- ( {CK} -> ( mmu ` ( P ^ K ) ) = {IF} )",
    [
        ("t1", "simpr", "", f"|- ( {T} -> K = 1 )"),
        ("t2", "oveq2d", "t1", f"|- ( {T} -> ( P ^ K ) = ( P ^ 1 ) )"),
        ("tp", "simpll", "", f"|- ( {T} -> P e. Prime )"),
        ("tni", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("tn", "syl", "tp tni"),
        ("tc", "nncnd", "tn"),
        ("t3", "exp1d", "tc"),
        ("t4", "eqtrd", "t2 t3"),
        ("t5", "fveq2d", "t4", f"|- ( {T} -> ( mmu ` ( P ^ K ) ) = "
         "( mmu ` P ) )"),
        ("t6i", "muprm", "", "|- ( P e. Prime -> ( mmu ` P ) = -u 1 )"),
        ("t6", "syl", "tp t6i"),
        ("t7", "eqtrd", "t5 t6"),
        ("t8i", "iftrue", "", f"|- ( K = 1 -> {IF} = -u 1 )"),
        ("t8", "syl", "t1 t8i"),
        ("tq", "eqtr4d", "t7 t8"),
        ("f1", "simplr", "", f"|- ( {F} -> K e. NN )"),
        ("f2", "simpr", "", f"|- ( {F} -> K =/= 1 )"),
        ("f3i", "eluz2b3", "", "|- ( K e. ( ZZ>= ` 2 ) <-> "
         "( K e. NN /\\ K =/= 1 ) )"),
        ("f3", "sylanbrc", "f1 f2 f3i"),
        ("fp", "simpll", "", f"|- ( {F} -> P e. Prime )"),
        ("f4i", "muprmpw2", "", f"|- ( {C2} -> ( mmu ` ( P ^ K ) ) = 0 )"),
        ("f4", "syl2anc", "fp f3 f4i"),
        ("f6", "neneqd", "f2"),
        ("f7i", "iffalse", "", f"|- ( -. K = 1 -> {IF} = 0 )"),
        ("f7", "syl", "f6 f7i"),
        ("fq", "eqtr4d", "f4 f7"),
        ("qed", "pm2.61dane", "tq fq"),
    ],
)

CN = f"( A e. NN /\\ {M} =/= 0 )"
OR3 = f"( {M} = 0 \\/ {M} = 1 \\/ {M} = -u 1 )"


def hashn(c, tag):
    """Steps for ` ( c -> NA e. NN0 ) ` named ` tag ` , from step ` an ` for
    ` A e. NN ` ."""
    return [
        (tag + "fi", "prmdvdsfi", "", f"|- ( A e. NN -> {SA} e. Fin )"),
        (tag + "f", "syl", f"an {tag}fi"),
        (tag + "hi", "hashcl", "", f"|- ( {SA} e. Fin -> {NA} e. NN0 )"),
        (tag, "syl", f"{tag}f {tag}hi"),
    ]


mu3or = thm(
    "mu3or", "ArithmeticFunction.moebius__eq__or", MMO,
    "The Mobius function takes only the values ` 0 ` , ` 1 ` and ` -u 1 ` .  "
    "Compare ~ mucl and ~ mule1 .",
    f"|- ( A e. NN -> {OR3} )",
    [
        ("z1", "simpr", "", f"|- ( ( A e. NN /\\ {M} = 0 ) -> {M} = 0 )"),
        ("zq", "3mix1d", "z1", f"|- ( ( A e. NN /\\ {M} = 0 ) -> {OR3} )"),
        ("an", "simpl", "", f"|- ( {CN} -> A e. NN )"),
        ("v", "muval2", "", f"|- ( {CN} -> {M} = ( -u 1 ^ {NA} ) )"),
    ] + hashn(CN, "n") + [
        ("nz", "nn0zd", "n"),
        ("mi", "m1expcl2", "", f"|- ( {NA} e. ZZ -> ( -u 1 ^ {NA} ) e. "
         "{ -u 1 , 1 } )"),
        ("m", "syl", "nz mi"),
        ("e", "eqeltrd", "v m"),
        ("pi", "elpri", "", f"|- ( {M} e. {{ -u 1 , 1 }} -> "
         f"( {M} = -u 1 \\/ {M} = 1 ) )"),
        ("p", "syl", "e pi"),
        ("pc", "orcomd", "p"),
        ("po", "olcd", "pc", f"|- ( {CN} -> ( {M} = 0 \\/ "
         f"( {M} = 1 \\/ {M} = -u 1 ) ) )"),
        ("oa", "3orass", "", f"|- ( {OR3} <-> ( {M} = 0 \\/ "
         f"( {M} = 1 \\/ {M} = -u 1 ) ) )"),
        ("nq", "sylibr", "po oa"),
        ("qed", "pm2.61dane", "zq nq"),
    ],
    ["$d p A $."],
)

muabs1 = thm(
    "muabs1", "ArithmeticFunction.abs__moebius__eq__one__of__squarefree",
    MMO,
    "The Mobius function has absolute value ` 1 ` at a squarefree number.  "
    "Compare ~ mule1 .",
    f"|- ( {CN} -> ( abs ` {M} ) = 1 )",
    [
        ("an", "simpl", "", f"|- ( {CN} -> A e. NN )"),
        ("v", "muval2", "", f"|- ( {CN} -> {M} = ( -u 1 ^ {NA} ) )"),
        ("a1", "fveq2d", "v", f"|- ( {CN} -> ( abs ` {M} ) = "
         f"( abs ` ( -u 1 ^ {NA} ) ) )"),
    ] + hashn(CN, "n") + [
        ("nc0", "neg1cn", ""),
        ("nc", "a1i", "nc0", f"|- ( {CN} -> -u 1 e. CC )"),
        ("abi", "absexp", "", f"|- ( ( -u 1 e. CC /\\ {NA} e. NN0 ) -> "
         f"( abs ` ( -u 1 ^ {NA} ) ) = ( ( abs ` -u 1 ) ^ {NA} ) )"),
        ("ab", "syl2anc", "nc n abi"),
        ("o0", "ax-1cn", ""),
        ("o1", "absnegi", "o0", "|- ( abs ` -u 1 ) = ( abs ` 1 )"),
        ("o2", "abs1", ""),
        ("o3", "eqtri", "o1 o2"),
        ("o4", "oveq1i", "o3", f"|- ( ( abs ` -u 1 ) ^ {NA} ) = "
         f"( 1 ^ {NA} )"),
        ("o", "a1i", "o4", f"|- ( {CN} -> ( ( abs ` -u 1 ) ^ {NA} ) = "
         f"( 1 ^ {NA} ) )"),
        ("nz", "nn0zd", "n"),
        ("xi", "1exp", "", f"|- ( {NA} e. ZZ -> ( 1 ^ {NA} ) = 1 )"),
        ("x", "syl", "nz xi"),
        ("e", "3eqtrd", "a1 ab o"),
        ("qed", "eqtrd", "e x"),
    ],
    ["$d p A $."],
)

musq1 = thm(
    "musq1", "ArithmeticFunction.moebius__sq__eq__one__of__squarefree", MMO,
    "The square of the Mobius function is ` 1 ` at a squarefree number.  "
    "Compare ~ muabs1 .",
    f"|- ( {CN} -> ( {M} ^ 2 ) = 1 )",
    [
        ("an", "simpl", "", f"|- ( {CN} -> A e. NN )"),
        ("mi", "mucl", "", f"|- ( A e. NN -> {M} e. ZZ )"),
        ("m", "syl", "an mi"),
        ("mr", "zred", "m"),
        ("ar", "absresq", "", f"|- ( {M} e. RR -> ( ( abs ` {M} ) ^ 2 ) = "
         f"( {M} ^ 2 ) )"),
        ("a", "syl", "mr ar"),
        ("b", "muabs1", "", f"|- ( {CN} -> ( abs ` {M} ) = 1 )"),
        ("c", "oveq1d", "b", f"|- ( {CN} -> ( ( abs ` {M} ) ^ 2 ) = "
         "( 1 ^ 2 ) )"),
        ("d", "eqtr3d", "a c"),
        ("s0", "sq1", ""),
        ("s", "a1i", "s0", f"|- ( {CN} -> ( 1 ^ 2 ) = 1 )"),
        ("qed", "eqtrd", "d s"),
    ],
)

OR2 = f"( {M} = 1 \\/ {M} = -u 1 )"

mune0or = thm(
    "mune0or", "ArithmeticFunction.moebius__ne__zero__iff__eq__or", MMO,
    "The Mobius function is nonzero exactly where it is ` 1 ` or ` -u 1 ` .  "
    "Compare ~ mu3or .",
    f"|- ( A e. NN -> ( {M} =/= 0 <-> {OR2} ) )",
    [
        ("o", "mu3or", "", f"|- ( A e. NN -> {OR3} )"),
        ("oa", "3orass", "", f"|- ( {OR3} <-> ( {M} = 0 \\/ {OR2} ) )"),
        ("o2", "sylib", "o oa"),
        ("o3", "ord", "o2"),
        ("ni", "neneq", "", f"|- ( {M} =/= 0 -> -. {M} = 0 )"),
        ("f", "syl5", "ni o3"),
        ("b1i", "neeq1", "", f"|- ( {M} = 1 -> ( {M} =/= 0 <-> "
         "1 =/= 0 ) )"),
        ("b10", "ax-1ne0", ""),
        ("b1", "mpbiri", "b10 b1i"),
        ("b2i", "neeq1", "", f"|- ( {M} = -u 1 -> ( {M} =/= 0 <-> "
         "-u 1 =/= 0 ) )"),
        ("b20", "neg1ne0", ""),
        ("b2", "mpbiri", "b20 b2i"),
        ("b", "jaoi", "b1 b2"),
        ("ba", "a1i", "b", f"|- ( A e. NN -> ( {OR2} -> {M} =/= 0 ) )"),
        ("qed", "impbid", "f ba"),
    ],
)

L = "( Lam ` A )"
K1 = "{ p e. Prime | p || ( A ^ K ) }"
CV = "( A e. NN /\\ K e. NN )"
I1 = f"if ( ( # ` {K1} ) = 1 , ( log ` U. {K1} ) , 0 )"
I0 = f"if ( ( # ` {SA} ) = 1 , ( log ` U. {SA} ) , 0 )"

vmaexp = thm(
    "vmaexp", "ArithmeticFunction.vonMangoldt__apply__pow", MVM,
    "The von Mangoldt function does not change under a positive power.  "
    "Compare ~ vmappw .",
    f"|- ( {CV} -> ( Lam ` ( A ^ K ) ) = {L} )",
    [
        ("r1", "simpr", "", f"|- ( ( {CV} /\\ p e. Prime ) -> p e. Prime )"),
        ("r2", "simpll", "", f"|- ( ( {CV} /\\ p e. Prime ) -> A e. NN )"),
        ("r2z", "nnzd", "r2"),
        ("r3", "simplr", "", f"|- ( ( {CV} /\\ p e. Prime ) -> K e. NN )"),
        ("ri", "prmdvdsexp", "", "|- ( ( p e. Prime /\\ A e. ZZ /\\ "
         "K e. NN ) -> ( p || ( A ^ K ) <-> p || A ) )"),
        ("r", "syl3anc", "r1 r2z r3 ri"),
        ("re", "rabbidva", "r", f"|- ( {CV} -> {K1} = {SA} )"),
        ("h", "fveq2d", "re", f"|- ( {CV} -> ( # ` {K1} ) = {NA} )"),
        ("hb", "eqeq1d", "h", f"|- ( {CV} -> ( ( # ` {K1} ) = 1 <-> "
         f"{NA} = 1 ) )"),
        ("u", "unieqd", "re", f"|- ( {CV} -> U. {K1} = U. {SA} )"),
        ("lu", "fveq2d", "u", f"|- ( {CV} -> ( log ` U. {K1} ) = "
         f"( log ` U. {SA} ) )"),
        ("ie", "ifbieq1d", "hb lu", f"|- ( {CV} -> {I1} = {I0} )"),
        ("an", "simpl", "", f"|- ( {CV} -> A e. NN )"),
        ("kn", "simpr", "", f"|- ( {CV} -> K e. NN )"),
        ("k0", "nnnn0d", "kn"),
        ("ak", "nnexpcld", "an k0"),
        ("e1", "eqid", "", f"|- {K1} = {K1}"),
        ("v1i", "vmaval", "e1", f"|- ( ( A ^ K ) e. NN -> "
         f"( Lam ` ( A ^ K ) ) = {I1} )"),
        ("v1", "syl", "ak v1i"),
        ("e0", "eqid", "", f"|- {SA} = {SA}"),
        ("v0i", "vmaval", "e0", f"|- ( A e. NN -> {L} = {I0} )"),
        ("v0", "syl", "an v0i"),
        ("w", "eqtrd", "v1 ie"),
        ("qed", "eqtr4d", "w v0"),
    ],
    ["$d p A $.", "$d p K $."],
)

vmagt0 = thm(
    "vmagt0", "ArithmeticFunction.vonMangoldt__pos__iff", MVM,
    "The von Mangoldt function is positive exactly at prime powers.  "
    "Compare ~ isppw2 and ~ vmage0 .",
    f"|- ( A e. NN -> ( 0 < {L} <-> {PPW} ) )",
    [
        ("c", "vmacl", "", f"|- ( A e. NN -> {L} e. RR )"),
        ("g", "vmage0", "", f"|- ( A e. NN -> 0 <_ {L} )"),
        ("ni", "ne0gt0", "", f"|- ( ( {L} e. RR /\\ 0 <_ {L} ) -> "
         f"( {L} =/= 0 <-> 0 < {L} ) )"),
        ("n", "syl2anc", "c g ni"),
        ("i", "isppw2", "", f"|- ( A e. NN -> ( {L} =/= 0 <-> {PPW} ) )"),
        ("qed", "bitr3d", "n i"),
    ],
    ["$d A k p $."],
)

vmaeq0 = thm(
    "vmaeq0", "ArithmeticFunction.vonMangoldt__eq__zero__iff", MVM,
    "The von Mangoldt function vanishes exactly away from prime powers.  "
    "Compare ~ isppw2 .",
    f"|- ( A e. NN -> ( {L} = 0 <-> -. {PPW} ) )",
    [
        ("i", "isppw2", "", f"|- ( A e. NN -> ( {L} =/= 0 <-> {PPW} ) )"),
        ("n", "notbid", "i"),
        ("e", "nne", "", f"|- ( -. {L} =/= 0 <-> {L} = 0 )"),
        ("qed", "bitr3id", "e n"),
    ],
    ["$d A k p $."],
)


def at0(label, lean, module, fn, eq0, text):
    """The value ` 0 ` of a counting function at ` 0 ` ."""
    return thm(
        label, lean, module, text, f"|- ( {fn} ` 0 ) = 0",
        [
            ("z", "0re", ""),
            ("ci", eq0, "", f"|- ( 0 e. RR -> ( ( {fn} ` 0 ) = 0 <-> "
             "0 < 2 ) )"),
            ("c", "ax-mp", "z ci"),
            ("t", "2pos", ""),
            ("qed", "mpbir", "t c"),
        ],
    )


cht0 = at0("cht0", "Chebyshev.theta__zero", MCH, "theta", "chteq0",
           "The first Chebyshev function at ` 0 ` .  Compare ~ cht1 .")
chp0 = at0("chp0", "Chebyshev.psi__zero", MCH, "psi", "chpeq0",
           "The second Chebyshev function at ` 0 ` .  Compare ~ chp1 .")
ppi0 = at0("ppi0", "Nat.primeCounting__zero", MPC, "ppi", "ppieq0",
           "The prime counting function at ` 0 ` .  Compare ~ ppi1 .")

CL = "( A e. RR /\\ A <_ 1 )"


def le1(label, lean, fn, eq0, text):
    """A counting function vanishes at arguments at most ` 1 ` ."""
    return thm(
        label, lean, MCH, text, f"|- ( {CL} -> ( {fn} ` A ) = 0 )",
        [
            ("a", "simpl", "", f"|- ( {CL} -> A e. RR )"),
            ("l", "simpr", "", f"|- ( {CL} -> A <_ 1 )"),
            ("o0", "1re", ""),
            ("o", "a1i", "o0", f"|- ( {CL} -> 1 e. RR )"),
            ("t0", "2re", ""),
            ("t", "a1i", "t0", f"|- ( {CL} -> 2 e. RR )"),
            ("u0", "1lt2", ""),
            ("u", "a1i", "u0", f"|- ( {CL} -> 1 < 2 )"),
            ("lt", "lelttrd", "a o t l u"),
            ("ci", eq0, "", f"|- ( A e. RR -> ( ( {fn} ` A ) = 0 <-> "
             "A < 2 ) )"),
            ("c", "syl", "a ci"),
            ("qed", "mpbird", "lt c"),
        ],
    )


chtle1 = le1("chtle1", "Chebyshev.theta__eq__zero__of__le__one", "theta",
             "chteq0", "The first Chebyshev function vanishes at arguments "
             "at most ` 1 ` .  Compare ~ chteq0 .")
chple1 = le1("chple1", "Chebyshev.psi__eq__zero__of__le__one", "psi",
             "chpeq0", "The second Chebyshev function vanishes at arguments "
             "at most ` 1 ` .  Compare ~ chpeq0 .")

ALL = [mu1, muprm, muprmpw2, muprmpw, mu3or, muabs1, musq1, mune0or,
       vmaexp, vmagt0, vmaeq0, cht0, chp0, ppi0, chtle1, chple1]
