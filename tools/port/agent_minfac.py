"""The least prime factor of an integer, written as the infimum of its prime
divisors, after Mathlib's Nat.minFac lemmas."""
AUTHOR = "opus"
PD = "Mathlib.Data.Nat.Prime.Defs"
HS = ("hs", "|- S = { z e. Prime | z || N }")
DV = ["$d z M $.", "$d z N $.", "$d z S $."]
I = "inf ( S , RR , < )"
U2 = "( ZZ>= ` 2 )"
A = f"N e. {U2}"
SS = [
    ("s1", "ssrab2", "", "|- { z e. Prime | z || N } C_ Prime"),
    ("s2", "eqsstri", "hs s1", "|- S C_ Prime"),
    ("pu2", "prmssuz2", "", f"|- Prime C_ {U2}"),
    ("ss", "sstri", "s2 pu2", f"|- S C_ {U2}"),
]


def thm(label, lean, text, concl, steps):
    """Packs one theorem with the hypothesis defining ` S `."""
    return dict(
        label=label, lean=lean, module=PD, text=text, hyps=[HS],
        concl=concl, steps=steps, dvlines=DV,
    )


minprmfct = thm(
    "minprmfct", None,
    "The set of prime factors of an integer greater than or equal to 2 "
    "contains its infimum, the least prime factor, which Mathlib calls "
    "Nat.minFac .  Compare ~ maxprmfct .",
    f"|- ( {A} -> {I} e. S )",
    SS + [
        ("e", "exprmfct", "", f"|- ( {A} -> E. z e. Prime z || N )"),
        ("r0", "rabn0", "",
         "|- ( { z e. Prime | z || N } =/= (/) <-> E. z e. Prime z || N )"),
        ("ne1", "neeq1i", "hs",
         "|- ( S =/= (/) <-> { z e. Prime | z || N } =/= (/) )"),
        ("ne2", "bitri", "ne1 r0",
         "|- ( S =/= (/) <-> E. z e. Prime z || N )"),
        ("ne", "sylibr", "e ne2", f"|- ( {A} -> S =/= (/) )"),
        ("ssd", "a1i", "ss", f"|- ( {A} -> S C_ {U2} )"),
        ("cl", "infssuzcl", "",
         f"|- ( ( S C_ {U2} /\\ S =/= (/) ) -> {I} e. S )"),
        ("qed", "syl2anc", "ssd ne cl"),
    ],
)


def part(label, lean, text, concl, pick):
    """Packs one conjunct of the membership in ` S `."""
    return thm(label, lean, text, f"|- ( {A} -> {concl} )", [
        ("a", "minprmfct", "hs", f"|- ( {A} -> {I} e. S )"),
        ("eb", "breq1", "",
         f"|- ( z = {I} -> ( z || N <-> {I} || N ) )"),
        ("b", "elrab2", "eb hs",
         f"|- ( {I} e. S <-> ( {I} e. Prime /\\ {I} || N ) )"),
        ("c", "sylib", "a b",
         f"|- ( {A} -> ( {I} e. Prime /\\ {I} || N ) )"),
        ("qed", pick, "c"),
    ])


minprmfctprm = part(
    "minprmfctprm", "Nat.minFac__prime",
    "The least prime factor of an integer greater than or equal to 2 is a "
    "prime.  Mathlib writes it Nat.minFac and needs only ` N =/= 1 ` .",
    f"{I} e. Prime", "simpld",
)

minprmfctdvds = part(
    "minprmfctdvds", "Nat.minFac__dvd",
    "The least prime factor of an integer greater than or equal to 2 "
    "divides it.  Mathlib states it for every natural number.",
    f"{I} || N", "simprd",
)

H = f"( N e. ZZ /\\ M e. {U2} /\\ M || N )"
C2 = f"( ( {H} /\\ z e. Prime ) /\\ z || M )"
minprmfctle = thm(
    "minprmfctle", "Nat.minFac__le__of__dvd",
    "The least prime factor of ` N ` is at most every divisor of ` N ` "
    "greater than or equal to 2.",
    f"|- ( {H} -> {I} <_ M )",
    SS + [
        ("zp", "simplr", "", f"|- ( {C2} -> z e. Prime )"),
        ("zm", "simpr", "", f"|- ( {C2} -> z || M )"),
        ("h", "simpll", "", f"|- ( {C2} -> {H} )"),
        ("nz0", "simp1", "", f"|- ( {H} -> N e. ZZ )"),
        ("nz", "syl", "h nz0"),
        ("m20", "simp2", "", f"|- ( {H} -> M e. {U2} )"),
        ("m2", "syl", "h m20"),
        ("mzi", "eluzelz", "", f"|- ( M e. {U2} -> M e. ZZ )"),
        ("mz", "syl", "m2 mzi"),
        ("mni", "eluz2nn", "", f"|- ( M e. {U2} -> M e. NN )"),
        ("mn", "syl", "m2 mni"),
        ("mnd0", "simp3", "", f"|- ( {H} -> M || N )"),
        ("mnd", "syl", "h mnd0"),
        ("zzi", "prmz", "", "|- ( z e. Prime -> z e. ZZ )"),
        ("zz", "syl", "zp zzi"),
        ("tr0", "dvdstr", "",
         "|- ( ( z e. ZZ /\\ M e. ZZ /\\ N e. ZZ ) -> "
         "( ( z || M /\\ M || N ) -> z || N ) )"),
        ("tr1", "syl3anc", "zz mz nz tr0"),
        ("tr", "mp2and", "zm mnd tr1", f"|- ( {C2} -> z || N )"),
        ("ri", "rabid", "",
         "|- ( z e. { z e. Prime | z || N } <-> ( z e. Prime /\\ z || N ) )"),
        ("el0", "eleq2i", "hs",
         "|- ( z e. S <-> z e. { z e. Prime | z || N } )"),
        ("el", "bitri", "el0 ri"),
        ("zs", "sylanbrc", "zp tr el", f"|- ( {C2} -> z e. S )"),
        ("ssd", "a1i", "ss", f"|- ( {C2} -> S C_ {U2} )"),
        ("le0", "infssuzle", "",
         f"|- ( ( S C_ {U2} /\\ z e. S ) -> {I} <_ z )"),
        ("le1", "syl2anc", "ssd zs le0"),
        ("dl0", "dvdsle", "",
         "|- ( ( z e. ZZ /\\ M e. NN ) -> ( z || M -> z <_ M ) )"),
        ("dl1", "syl2anc", "zz mn dl0"),
        ("le2", "mpd", "zm dl1"),
        ("n0", "ne0d", "zs", f"|- ( {C2} -> S =/= (/) )"),
        ("ic0", "infssuzcl", "",
         f"|- ( ( S C_ {U2} /\\ S =/= (/) ) -> {I} e. S )"),
        ("ic", "syl2anc", "ssd n0 ic0"),
        ("iu", "sseldd", "ssd ic", f"|- ( {C2} -> {I} e. {U2} )"),
        ("iri", "eluzelre", "", f"|- ( {I} e. {U2} -> {I} e. RR )"),
        ("ir", "syl", "iu iri"),
        ("zr", "zred", "zz"),
        ("mr", "zred", "mz"),
        ("le", "letrd", "ir zr mr le1 le2", f"|- ( {C2} -> {I} <_ M )"),
        ("exi", "ex", "le",
         f"|- ( ( {H} /\\ z e. Prime ) -> ( z || M -> {I} <_ M ) )"),
        ("rl", "rexlimdva", "exi",
         f"|- ( {H} -> ( E. z e. Prime z || M -> {I} <_ M ) )"),
        ("ep0", "exprmfct", "", f"|- ( M e. {U2} -> E. z e. Prime z || M )"),
        ("ep", "syl", "m20 ep0"),
        ("qed", "mpd", "ep rl"),
    ],
)

minprmfctlen = thm(
    "minprmfctlen", "Nat.minFac__le",
    "The least prime factor of an integer greater than or equal to 2 is at "
    "most the integer.",
    f"|- ( {A} -> {I} <_ N )",
    [
        ("nz", "eluzelz", "", f"|- ( {A} -> N e. ZZ )"),
        ("i2", "id", "", f"|- ( {A} -> {A} )"),
        ("dd0", "iddvds", "", "|- ( N e. ZZ -> N || N )"),
        ("dd", "syl", "nz dd0"),
        ("l", "minprmfctle", "hs",
         f"|- ( ( N e. ZZ /\\ {A} /\\ N || N ) -> {I} <_ N )"),
        ("qed", "syl3anc", "nz i2 dd l"),
    ],
)

prmminprmfct = thm(
    "prmminprmfct", "Nat.Prime.minFac__eq",
    "The least prime factor of a prime is the prime itself.",
    f"|- ( N e. Prime -> {I} = N )",
    [
        ("u", "prmuz2", "", f"|- ( N e. Prime -> {A} )"),
        ("d", "minprmfctdvds", "hs", f"|- ( {A} -> {I} || N )"),
        ("d1", "syl", "u d"),
        ("p", "minprmfctprm", "hs", f"|- ( {A} -> {I} e. Prime )"),
        ("p1", "syl", "u p"),
        ("pu0", "prmuz2", "", f"|- ( {I} e. Prime -> {I} e. {U2} )"),
        ("pu", "syl", "p1 pu0"),
        ("i2", "id", "", "|- ( N e. Prime -> N e. Prime )"),
        ("dp0", "dvdsprm", "",
         f"|- ( ( {I} e. {U2} /\\ N e. Prime ) -> "
         f"( {I} || N <-> {I} = N ) )"),
        ("dp", "syl2anc", "pu i2 dp0"),
        ("qed", "mpbid", "d1 dp"),
    ],
)

C = f"( {A} /\\ 2 || N )"
minprmfcteq2 = thm(
    "minprmfcteq2", "Nat.minFac__eq__two__iff",
    "The least prime factor of an integer greater than or equal to 2 is 2 "
    "iff the integer is even.",
    f"|- ( {A} -> ( {I} = 2 <-> 2 || N ) )",
    [
        ("d", "minprmfctdvds", "hs", f"|- ( {A} -> {I} || N )"),
        ("f", "breq1", "", f"|- ( {I} = 2 -> ( {I} || N <-> 2 || N ) )"),
        ("f1", "biimpcd", "f", f"|- ( {I} || N -> ( {I} = 2 -> 2 || N ) )"),
        ("fw", "syl", "d f1"),
        ("nz0", "eluzelz", "", f"|- ( {A} -> N e. ZZ )"),
        ("nz", "adantr", "nz0", f"|- ( {C} -> N e. ZZ )"),
        ("t2", "2z", "", "|- 2 e. ZZ"),
        ("t3", "uzid", "", f"|- ( 2 e. ZZ -> 2 e. {U2} )"),
        ("t4", "ax-mp", "t2 t3"),
        ("t5", "a1i", "t4", f"|- ( {C} -> 2 e. {U2} )"),
        ("dv", "simpr", "", f"|- ( {C} -> 2 || N )"),
        ("l0", "minprmfctle", "hs",
         f"|- ( ( N e. ZZ /\\ 2 e. {U2} /\\ 2 || N ) -> {I} <_ 2 )"),
        ("l", "syl3anc", "nz t5 dv l0"),
        ("p0", "minprmfctprm", "hs", f"|- ( {A} -> {I} e. Prime )"),
        ("p", "adantr", "p0", f"|- ( {C} -> {I} e. Prime )"),
        ("pu0", "prmuz2", "", f"|- ( {I} e. Prime -> {I} e. {U2} )"),
        ("pu", "syl", "p pu0"),
        ("g0", "eluzle", "", f"|- ( {I} e. {U2} -> 2 <_ {I} )"),
        ("g", "syl", "pu g0"),
        ("ir0", "eluzelre", "", f"|- ( {I} e. {U2} -> {I} e. RR )"),
        ("ir", "syl", "pu ir0"),
        ("r2", "2re", "", "|- 2 e. RR"),
        ("r2d", "a1i", "r2", f"|- ( {C} -> 2 e. RR )"),
        ("e0", "letri3d", "ir r2d",
         f"|- ( {C} -> ( {I} = 2 <-> ( {I} <_ 2 /\\ 2 <_ {I} ) ) )"),
        ("cj", "jca", "l g"),
        ("e", "mpbird", "cj e0"),
        ("bw", "ex", "e", f"|- ( {A} -> ( 2 || N -> {I} = 2 ) )"),
        ("qed", "impbid", "fw bw"),
    ],
)

D = f"( {A} /\\ -. N e. Prime )"
minprmfctlt = thm(
    "minprmfctlt", "Nat.not__prime__iff__minFac__lt",
    "An integer greater than or equal to 2 is not a prime iff its least "
    "prime factor is smaller than it.",
    f"|- ( {A} -> ( -. N e. Prime <-> {I} < N ) )",
    [
        ("p0", "minprmfctprm", "hs", f"|- ( {A} -> {I} e. Prime )"),
        ("e1", "eleq1", "",
         f"|- ( {I} = N -> ( {I} e. Prime <-> N e. Prime ) )"),
        ("e2", "biimpcd", "e1",
         f"|- ( {I} e. Prime -> ( {I} = N -> N e. Prime ) )"),
        ("e3", "syl", "p0 e2"),
        ("e4", "necon3bd", "e3",
         f"|- ( {A} -> ( -. N e. Prime -> {I} =/= N ) )"),
        ("e5", "imp", "e4", f"|- ( {D} -> {I} =/= N )"),
        ("ne", "necomd", "e5"),
        ("l0", "minprmfctlen", "hs", f"|- ( {A} -> {I} <_ N )"),
        ("l", "adantr", "l0", f"|- ( {D} -> {I} <_ N )"),
        ("pu0", "prmuz2", "", f"|- ( {I} e. Prime -> {I} e. {U2} )"),
        ("pu", "syl", "p0 pu0"),
        ("ir1", "eluzelre", "", f"|- ( {I} e. {U2} -> {I} e. RR )"),
        ("ir", "syl", "pu ir1"),
        ("nr0", "eluzelre", "", f"|- ( {A} -> N e. RR )"),
        ("lt0", "ltlend", "ir nr0",
         f"|- ( {A} -> ( {I} < N <-> ( {I} <_ N /\\ N =/= {I} ) ) )"),
        ("lt1", "adantr", "lt0",
         f"|- ( {D} -> ( {I} < N <-> ( {I} <_ N /\\ N =/= {I} ) ) )"),
        ("cj", "jca", "l ne"),
        ("fw0", "mpbird", "cj lt1"),
        ("fw", "ex", "fw0", f"|- ( {A} -> ( -. N e. Prime -> {I} < N ) )"),
        ("k0", "prmminprmfct", "hs", f"|- ( N e. Prime -> {I} = N )"),
        ("k2", "breq1d", "k0",
         f"|- ( N e. Prime -> ( {I} < N <-> N < N ) )"),
        ("nn", "prmnn", "", "|- ( N e. Prime -> N e. NN )"),
        ("nr", "nnred", "nn"),
        ("k4", "ltnrd", "nr", "|- ( N e. Prime -> -. N < N )"),
        ("k5", "mtbird", "k4 k2"),
        ("k6", "con2i", "k5", f"|- ( {I} < N -> -. N e. Prime )"),
        ("bw", "a1i", "k6", f"|- ( {A} -> ( {I} < N -> -. N e. Prime ) )"),
        ("qed", "impbid", "fw bw"),
    ],
)

ALL = [minprmfct, minprmfctprm, minprmfctdvds, minprmfctle, minprmfctlen,
       prmminprmfct, minprmfcteq2, minprmfctlt]
