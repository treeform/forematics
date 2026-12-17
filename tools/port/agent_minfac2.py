"""The least prime factor of a composite integer is at most the cofactor,
and its square is at most the integer, after Mathlib's Nat.minFac lemmas."""
AUTHOR = "opus"
PD = "Mathlib.Data.Nat.Prime.Defs"
HS = ("hs", "|- S = { z e. Prime | z || N }")
DV = ["$d z N $.", "$d z S $."]
I = "inf ( S , RR , < )"
U2 = "( ZZ>= ` 2 )"
A = f"N e. {U2}"
H = f"( {A} /\\ -. N e. Prime )"
Q = f"( N / {I} )"


def thm(label, lean, text, concl, steps):
    """Packs one theorem with the hypothesis defining ` S `."""
    return dict(
        label=label, lean=lean, module=PD, text=text, hyps=[HS],
        concl=concl, steps=steps, dvlines=DV,
    )


BASE = [
    ("a", "simpl", "", f"|- ( {H} -> {A} )"),
    ("np", "simpr", "", f"|- ( {H} -> -. N e. Prime )"),
    ("ip0", "minprmfctprm", "hs", f"|- ( {A} -> {I} e. Prime )"),
    ("ip", "syl", "a ip0"),
    ("in0", "prmnn", "", f"|- ( {I} e. Prime -> {I} e. NN )"),
    ("in", "syl", "ip in0"),
    ("iz", "nnzd", "in"),
    ("ir", "nnred", "in"),
    ("irp", "nnrpd", "in"),
    ("nz0", "eluzelz", "", f"|- ( {A} -> N e. ZZ )"),
    ("nz", "syl", "a nz0"),
    ("nr", "zred", "nz"),
]

minprmfctlediv = thm(
    "minprmfctlediv", "Nat.minFac__le__div",
    "The least prime factor of an integer greater than 1 that is not prime "
    "is at most the cofactor.",
    f"|- ( {H} -> {I} <_ {Q} )",
    BASE + [
        ("id0", "minprmfctdvds", "hs", f"|- ( {A} -> {I} || N )"),
        ("idv", "syl", "a id0"),
        ("lt0", "minprmfctlt", "hs",
         f"|- ( {A} -> ( -. N e. Prime <-> {I} < N ) )"),
        ("lt1", "syl", "a lt0"),
        ("lt", "mpbid", "np lt1"),
        ("i0", "nnne0d", "in"),
        ("q0", "dvdsval2", "",
         f"|- ( ( {I} e. ZZ /\\ {I} =/= 0 /\\ N e. ZZ ) -> "
         f"( {I} || N <-> {Q} e. ZZ ) )"),
        ("q1", "syl3anc", "iz i0 nz q0"),
        ("qz", "mpbid", "idv q1"),
        ("one", "1red", "", f"|- ( {H} -> 1 e. RR )"),
        ("g1", "ltmuldivd", "one nr irp"),
        ("ic", "recnd", "ir"),
        ("g2", "mullidd", "ic"),
        ("g3", "breq1d", "g2",
         f"|- ( {H} -> ( ( 1 x. {I} ) < N <-> {I} < N ) )"),
        ("g4", "bitr3d", "g3 g1"),
        ("g5", "mpbid", "lt g4"),
        ("u0", "eluz2b1", "",
         f"|- ( {Q} e. {U2} <-> ( {Q} e. ZZ /\\ 1 < {Q} ) )"),
        ("u1", "biimpri", "u0"),
        ("u2", "jca", "qz g5"),
        ("u", "syl", "u2 u1"),
        ("d0", "divconjdvds", "",
         f"|- ( ( {I} || N /\\ {I} =/= 0 ) -> {Q} || N )"),
        ("d", "syl2anc", "idv i0 d0"),
        ("le0", "minprmfctle", "hs",
         f"|- ( ( N e. ZZ /\\ {Q} e. {U2} /\\ {Q} || N ) -> {I} <_ {Q} )"),
        ("qed", "syl3anc", "nz u d le0"),
    ],
)

minprmfctsqle = thm(
    "minprmfctsqle", "Nat.minFac__sq__le__self",
    "The square of the least prime factor of an integer greater than 1 "
    "that is not prime is at most the integer.",
    f"|- ( {H} -> ( {I} ^ 2 ) <_ N )",
    BASE + [
        ("l", "minprmfctlediv", "hs", f"|- ( {H} -> {I} <_ {Q} )"),
        ("m", "lemuldivd", "ir nr irp"),
        ("mm", "mpbird", "l m"),
        ("ic", "recnd", "ir"),
        ("s", "sqvald", "ic"),
        ("qed", "eqbrtrd", "s mm"),
    ],
)

ALL = [minprmfctlediv, minprmfctsqle]
