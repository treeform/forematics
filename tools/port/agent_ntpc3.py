"""The floor of the logarithm to an integer base as Mathlib's natural
logarithm: its Galois connection with powers, and the p-adic valuation
bounded by it."""
AUTHOR = "opus"
MLOG = "Mathlib.Data.Nat.Log"
MPV = "Mathlib.NumberTheory.Padics.PadicVal.Basic"

T = "( B e. ( ZZ>= ` 2 ) /\\ K e. ZZ /\\ X e. RR+ )"
L = "( B logb X )"
F = f"( |_ ` {L} )"
BK = "( B ^ K )"


def thm(label, lean, module, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


BASE = [
    ("b", "simp1", "", f"|- ( {T} -> B e. ( ZZ>= ` 2 ) )"),
    ("k", "simp2", "", f"|- ( {T} -> K e. ZZ )"),
    ("x", "simp3", "", f"|- ( {T} -> X e. RR+ )"),
]

lefllogb = thm(
    "lefllogb", "Nat.le__log__iff__pow__le", MLOG,
    "An integer is at most the floor of the logarithm of a positive real "
    "to an integer base iff the power of the base is at most the real.  "
    "Compare ~ fllogbd .",
    f"|- ( {T} -> ( K <_ {F} <-> {BK} <_ X ) )",
    BASE + [
        ("lr0", "relogbzcl", "",
         f"|- ( ( B e. ( ZZ>= ` 2 ) /\\ X e. RR+ ) -> {L} e. RR )"),
        ("lr", "syl2anc", "b x lr0"),
        ("f0", "flge", "",
         f"|- ( ( {L} e. RR /\\ K e. ZZ ) -> ( K <_ {L} <-> K <_ {F} ) )"),
        ("f", "syl2anc", "lr k f0"),
        ("bn0", "eluz2nn", "", "|- ( B e. ( ZZ>= ` 2 ) -> B e. NN )"),
        ("bn", "syl", "b bn0"),
        ("bp", "nnrpd", "bn"),
        ("bk0", "rpexpcl", "",
         f"|- ( ( B e. RR+ /\\ K e. ZZ ) -> {BK} e. RR+ )"),
        ("bk", "syl2anc", "bp k bk0"),
        ("lb0", "logbleb", "",
         f"|- ( ( B e. ( ZZ>= ` 2 ) /\\ {BK} e. RR+ /\\ X e. RR+ ) -> "
         f"( {BK} <_ X <-> ( B logb {BK} ) <_ {L} ) )"),
        ("lb", "syl3anc", "b bk x lb0"),
        ("ex0", "nnlogbexp", "",
         f"|- ( ( B e. ( ZZ>= ` 2 ) /\\ K e. ZZ ) -> ( B logb {BK} ) = K )"),
        ("ex", "syl2anc", "b k ex0"),
        ("br", "breq1d", "ex",
         f"|- ( {T} -> ( ( B logb {BK} ) <_ {L} <-> K <_ {L} ) )"),
        ("c", "bitrd", "lb br"),
        ("d", "bitrd", "c f"),
        ("qed", "bicomd", "d"),
    ],
)

fllogblt = thm(
    "fllogblt", "Nat.log__lt__iff__lt__pow", MLOG,
    "The floor of the logarithm of a positive real to an integer base is "
    "less than an integer iff the real is less than the power of the base.",
    f"|- ( {T} -> ( {F} < K <-> X < {BK} ) )",
    BASE + [
        ("a", "lefllogb", "", f"|- ( {T} -> ( K <_ {F} <-> {BK} <_ X ) )"),
        ("n", "notbid", "a"),
        ("lr0", "relogbzcl", "",
         f"|- ( ( B e. ( ZZ>= ` 2 ) /\\ X e. RR+ ) -> {L} e. RR )"),
        ("lr", "syl2anc", "b x lr0"),
        ("fr0", "reflcl", "", f"|- ( {L} e. RR -> {F} e. RR )"),
        ("fr", "syl", "lr fr0"),
        ("kr", "zred", "k"),
        ("l1", "ltnled", "fr kr"),
        ("xr", "rpred", "x"),
        ("bn0", "eluz2nn", "", "|- ( B e. ( ZZ>= ` 2 ) -> B e. NN )"),
        ("bn", "syl", "b bn0"),
        ("bp", "nnrpd", "bn"),
        ("bk0", "rpexpcl", "",
         f"|- ( ( B e. RR+ /\\ K e. ZZ ) -> {BK} e. RR+ )"),
        ("bk", "syl2anc", "bp k bk0"),
        ("bkr", "rpred", "bk"),
        ("l2", "ltnled", "xr bkr"),
        ("qed", "3bitr4d", "n l1 l2"),
    ],
)

P = "( P e. Prime /\\ N e. NN )"
PC = "( P pCnt N )"
pclefllogb = thm(
    "pclefllogb", "multiplicity__le__nat__log", MPV,
    "The ` P ` -adic valuation of a positive integer is at most the floor "
    "of its logarithm to the base ` P ` .",
    f"|- ( {P} -> {PC} <_ ( |_ ` ( P logb N ) ) )",
    [
        ("p", "simpl", "", f"|- ( {P} -> P e. Prime )"),
        ("n", "simpr", "", f"|- ( {P} -> N e. NN )"),
        ("b0", "prmuz2", "", "|- ( P e. Prime -> P e. ( ZZ>= ` 2 ) )"),
        ("b", "syl", "p b0"),
        ("k0", "pccl", "", f"|- ( {P} -> {PC} e. NN0 )"),
        ("kz", "nn0zd", "k0"),
        ("x", "nnrpd", "n"),
        ("a0", "lefllogb", "",
         f"|- ( ( P e. ( ZZ>= ` 2 ) /\\ {PC} e. ZZ /\\ N e. RR+ ) -> "
         f"( {PC} <_ ( |_ ` ( P logb N ) ) <-> ( P ^ {PC} ) <_ N ) )"),
        ("a", "syl3anc", "b kz x a0"),
        ("d", "pcdvds", "", f"|- ( {P} -> ( P ^ {PC} ) || N )"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p pz0"),
        ("pk", "zexpcld", "pz k0"),
        ("le0", "dvdsle", "",
         f"|- ( ( ( P ^ {PC} ) e. ZZ /\\ N e. NN ) -> "
         f"( ( P ^ {PC} ) || N -> ( P ^ {PC} ) <_ N ) )"),
        ("le1", "syl2anc", "pk n le0"),
        ("le", "mpd", "d le1"),
        ("qed", "mpbird", "le a"),
    ],
)

ALL = [lefllogb, fllogblt, pclefllogb]
