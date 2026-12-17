"""Parity of integers: products of consecutive integers, odd sums, powers
with positive exponent, parity of a successor, remainders modulo 2 and 4,
halving with the floor function (Mathlib Int and Nat parity)."""
AUTHOR = "opus"
MEVEN = "Mathlib.Algebra.Group.Int.Even"
MPAR = "Mathlib.Algebra.Ring.Int.Parity"
MNAT = "Mathlib.Algebra.Group.Nat.Even"
MRING = "Mathlib.Algebra.Ring.Parity"

Z = "|- ( N e. ZZ -> N e. ZZ )"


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


P1 = "( N x. ( N + 1 ) )"
mulsuc = thm(
    "2dvdsmulsuc", "Int.even__mul__succ__self", MPAR,
    "The product of an integer and its successor is even.  Compare ~ "
    "mulsucdiv2z .",
    [],
    f"|- ( N e. ZZ -> 2 || {P1} )",
    [
        ("z", "id", "", Z),
        ("p", "peano2zd", "z"),
        ("m", "zmulcld", "z p"),
        ("e0", "evend2", "",
         f"|- ( {P1} e. ZZ -> ( 2 || {P1} <-> ( {P1} / 2 ) e. ZZ ) )"),
        ("e", "syl", "m e0"),
        ("d", "mulsucdiv2z", "", f"|- ( N e. ZZ -> ( {P1} / 2 ) e. ZZ )"),
        ("qed", "mpbird", "d e"),
    ],
)
mulpred = thm(
    "2dvdsmulpred", "Int.even__mul__pred__self", MPAR,
    "The product of an integer and its predecessor is even.  Compare ~ "
    "2dvdsmulsuc .",
    [],
    "|- ( N e. ZZ -> 2 || ( N x. ( N - 1 ) ) )",
    [
        ("a", "peano2zm", "", "|- ( N e. ZZ -> ( N - 1 ) e. ZZ )"),
        ("b0", "2dvdsmulsuc", "",
         "|- ( ( N - 1 ) e. ZZ -> 2 || ( ( N - 1 ) x. ( ( N - 1 ) + 1 ) ) )"),
        ("b", "syl", "a b0"),
        ("z", "id", "", Z),
        ("nc", "zcnd", "z"),
        ("one", "1cnd", "", "|- ( N e. ZZ -> 1 e. CC )"),
        ("e1", "npcand", "nc one"),
        ("e2", "oveq2d", "e1",
         "|- ( N e. ZZ -> ( ( N - 1 ) x. ( ( N - 1 ) + 1 ) ) = "
         "( ( N - 1 ) x. N ) )"),
        ("ac", "zcnd", "a"),
        ("e3", "mulcomd", "ac nc"),
        ("e4", "eqtrd", "e2 e3"),
        ("qed", "breqtrd", "b e4"),
    ],
)
MN = [("m", h("M")), ("n", h("N"))]
n2add = thm(
    "n2dvdsaddbd", "Int.odd__add", MPAR,
    "A sum of integers is odd if and only if the first summand is odd "
    "exactly when the second is even.  Compare ~ n2dvdssubbd and ~ opeo .",
    MN,
    "|- ( ph -> ( -. 2 || ( M + N ) <-> ( -. 2 || M <-> 2 || N ) ) )",
    [
        ("s1", "2dvdsaddbd", "m n"),
        ("s2", "notbid", "s1"),
        ("s3", "nbbn", "",
         "|- ( ( -. 2 || M <-> 2 || N ) <-> -. ( 2 || M <-> 2 || N ) )"),
        ("qed", "bitr4di", "s2 s3"),
    ],
)
MNN = [("m", h("M")), ("n", h("N", "NN"))]
evpow = thm(
    "2dvdsexpd", "Int.even__pow'", MEVEN,
    "A power of an integer with positive exponent is even if and only if "
    "the integer is even.  Compare ~ 2dvdsexpbd .",
    MNN,
    "|- ( ph -> ( 2 || ( M ^ N ) <-> 2 || M ) )",
    [
        ("n0", "nnnn0d", "n"),
        ("s1", "2dvdsexpbd", "m n0"),
        ("s2", "nnne0d", "n"),
        ("s3", "biantrud", "s2",
         "|- ( ph -> ( 2 || M <-> ( 2 || M /\\ N =/= 0 ) ) )"),
        ("qed", "bitr4d", "s1 s3"),
    ],
)
oddpow = thm(
    "n2dvdsexpd", "Int.odd__pow'", MPAR,
    "A power of an integer with positive exponent is odd if and only if "
    "the integer is odd.  Compare ~ n2dvdsexpbd .",
    MNN,
    "|- ( ph -> ( -. 2 || ( M ^ N ) <-> -. 2 || M ) )",
    [
        ("s1", "2dvdsexpd", "m n"),
        ("qed", "notbid", "s1"),
    ],
)
p1 = thm(
    "n2dvdsp1", "odd__add__one", MRING,
    "The successor of an integer is odd if and only if the integer is "
    "even.  Compare ~ oddp1even .",
    [],
    "|- ( N e. ZZ -> ( -. 2 || ( N + 1 ) <-> 2 || N ) )",
    [
        ("s1", "oddp1even", "",
         "|- ( N e. ZZ -> ( -. 2 || N <-> 2 || ( N + 1 ) ) )"),
        ("qed", "con1bid", "s1"),
    ],
)
m1 = thm(
    "n2dvdsm1b", "odd__sub__one", MRING,
    "The predecessor of an integer is odd if and only if the integer is "
    "even.  Compare ~ oddm1even .",
    [],
    "|- ( N e. ZZ -> ( -. 2 || ( N - 1 ) <-> 2 || N ) )",
    [
        ("s1", "oddm1even", "",
         "|- ( N e. ZZ -> ( -. 2 || N <-> 2 || ( N - 1 ) ) )"),
        ("qed", "con1bid", "s1"),
    ],
)
S1 = "( N + ( N + 1 ) )"
addsuc = thm(
    "n2dvdsaddsuc", "odd__add__self__one'", MRING,
    "The sum of an integer and its successor is odd.  Compare ~ 2tp1odd .",
    [],
    f"|- ( N e. ZZ -> -. 2 || {S1} )",
    [
        ("z", "id", "", Z),
        ("nc", "zcnd", "z"),
        ("one", "1cnd", "", "|- ( N e. ZZ -> 1 e. CC )"),
        ("e1", "2timesd", "nc"),
        ("e2", "oveq1d", "e1",
         "|- ( N e. ZZ -> ( ( 2 x. N ) + 1 ) = ( ( N + N ) + 1 ) )"),
        ("e3", "addassd", "nc nc one"),
        ("e4", "eqtrd", "e2 e3"),
        ("e5", "eqcomd", "e4"),
        ("t", "2tp1odd", "",
         f"|- ( ( N e. ZZ /\\ {S1} = ( ( 2 x. N ) + 1 ) ) -> -. 2 || {S1} )"),
        ("qed", "syl2anc", "z e5 t"),
    ],
)
A3 = "( M e. ZZ /\\ N e. ZZ /\\ -. 2 || ( M + N ) )"
C = f"( {A3} /\\ M = N )"
addne = thm(
    "n2dvdsaddne", "Int.ne__of__odd__add", MPAR,
    "Two integers with an odd sum are different.  Compare ~ zneo .",
    [],
    f"|- ( {A3} -> M =/= N )",
    [
        ("m0", "simp1", "", f"|- ( {A3} -> M e. ZZ )"),
        ("m", "adantr", "m0", f"|- ( {C} -> M e. ZZ )"),
        ("t0", "2z", ""),
        ("t", "a1i", "t0", f"|- ( {C} -> 2 e. ZZ )"),
        ("d0", "dvdsmul1", "",
         "|- ( ( 2 e. ZZ /\\ M e. ZZ ) -> 2 || ( 2 x. M ) )"),
        ("d", "syl2anc", "t m d0"),
        ("mc", "zcnd", "m"),
        ("e1", "2timesd", "mc"),
        ("q", "simpr", "", f"|- ( {C} -> M = N )"),
        ("e2", "oveq2d", "q", f"|- ( {C} -> ( M + M ) = ( M + N ) )"),
        ("e3", "eqtrd", "e1 e2"),
        ("d2", "breqtrd", "d e3"),
        ("i", "ex", "d2"),
        ("j", "necon3bd", "i"),
        ("k", "simp3", "", f"|- ( {A3} -> -. 2 || ( M + N ) )"),
        ("qed", "mpd", "k j"),
    ],
)
M1 = "( ( N + 1 ) mod 2 )"
p1m0 = thm(
    "p1mod2eq0", "Nat.succ__mod__two__eq__zero__iff", MNAT,
    "The successor of an integer has remainder 0 modulo 2 if and only if "
    "the integer has remainder 1.  Compare ~ oddp1even .",
    [],
    f"|- ( N e. ZZ -> ( {M1} = 0 <-> ( N mod 2 ) = 1 ) )",
    [
        ("z", "id", "", Z),
        ("p", "peano2zd", "z"),
        ("a0", "mod2eq0even", "",
         f"|- ( ( N + 1 ) e. ZZ -> ( {M1} = 0 <-> 2 || ( N + 1 ) ) )"),
        ("a", "syl", "p a0"),
        ("b", "oddp1even", "",
         "|- ( N e. ZZ -> ( -. 2 || N <-> 2 || ( N + 1 ) ) )"),
        ("c", "bitr4d", "a b"),
        ("d", "mod2eq1n2dvds", "",
         "|- ( N e. ZZ -> ( ( N mod 2 ) = 1 <-> -. 2 || N ) )"),
        ("qed", "bitr4d", "c d"),
    ],
)
p1m1 = thm(
    "p1mod2eq1", "Nat.succ__mod__two__eq__one__iff", MNAT,
    "The successor of an integer has remainder 1 modulo 2 if and only if "
    "the integer has remainder 0.  Compare ~ p1mod2eq0 .",
    [],
    f"|- ( N e. ZZ -> ( {M1} = 1 <-> ( N mod 2 ) = 0 ) )",
    [
        ("z", "id", "", Z),
        ("p", "peano2zd", "z"),
        ("a0", "mod2eq1n2dvds", "",
         f"|- ( ( N + 1 ) e. ZZ -> ( {M1} = 1 <-> -. 2 || ( N + 1 ) ) )"),
        ("a", "syl", "p a0"),
        ("b", "n2dvdsp1", "",
         "|- ( N e. ZZ -> ( -. 2 || ( N + 1 ) <-> 2 || N ) )"),
        ("c", "bitrd", "a b"),
        ("d", "mod2eq0even", "",
         "|- ( N e. ZZ -> ( ( N mod 2 ) = 0 <-> 2 || N ) )"),
        ("qed", "bitr4d", "c d"),
    ],
)
T = "( N e. ZZ /\\ 2 || N )"
F = "( N e. ZZ /\\ -. 2 || N )"
SUM = f"( ( N mod 2 ) + {M1} )"
addp1 = thm(
    "mod2addp1", "Nat.mod__two__add__succ__mod__two", MRING,
    "The remainders modulo 2 of an integer and of its successor add up to "
    "1.  Compare ~ p1mod2eq0 .",
    [],
    f"|- ( N e. ZZ -> {SUM} = 1 )",
    [
        ("tz", "simpl", "", f"|- ( {T} -> N e. ZZ )"),
        ("t1", "simpr", "", f"|- ( {T} -> 2 || N )"),
        ("t2", "mod2eq0even", "",
         "|- ( N e. ZZ -> ( ( N mod 2 ) = 0 <-> 2 || N ) )"),
        ("t3", "syl", "tz t2"),
        ("t4", "mpbird", "t1 t3"),
        ("t5", "p1mod2eq1", "",
         f"|- ( N e. ZZ -> ( {M1} = 1 <-> ( N mod 2 ) = 0 ) )"),
        ("t6", "syl", "tz t5"),
        ("t7", "mpbird", "t4 t6"),
        ("t8", "oveq12d", "t4 t7", f"|- ( {T} -> {SUM} = ( 0 + 1 ) )"),
        ("t9", "0p1e1", ""),
        ("ta", "eqtrdi", "t8 t9"),
        ("fz", "simpl", "", f"|- ( {F} -> N e. ZZ )"),
        ("f1", "simpr", "", f"|- ( {F} -> -. 2 || N )"),
        ("f2", "mod2eq1n2dvds", "",
         "|- ( N e. ZZ -> ( ( N mod 2 ) = 1 <-> -. 2 || N ) )"),
        ("f3", "syl", "fz f2"),
        ("f4", "mpbird", "f1 f3"),
        ("f5", "p1mod2eq0", "",
         f"|- ( N e. ZZ -> ( {M1} = 0 <-> ( N mod 2 ) = 1 ) )"),
        ("f6", "syl", "fz f5"),
        ("f7", "mpbird", "f4 f6"),
        ("f8", "oveq12d", "f4 f7", f"|- ( {F} -> {SUM} = ( 1 + 0 ) )"),
        ("f9", "1p0e1", ""),
        ("fa", "eqtrdi", "f8 f9"),
        ("qed", "pm2.61dan", "ta fa"),
    ],
)
X = "( N mod 2 )"
ne1 = thm(
    "mod2ne1", "Int.emod__two__ne__one", MEVEN,
    "The remainder of an integer modulo 2 is not 1 if and only if it is "
    "0.  Compare ~ mod2eq0even .",
    [],
    f"|- ( N e. ZZ -> ( {X} =/= 1 <-> {X} = 0 ) )",
    [
        ("s1", "mod2eq1n2dvds", "",
         f"|- ( N e. ZZ -> ( {X} = 1 <-> -. 2 || N ) )"),
        ("s2", "con2bid", "s1"),
        ("s3", "mod2eq0even", "",
         f"|- ( N e. ZZ -> ( {X} = 0 <-> 2 || N ) )"),
        ("s4", "bitrd", "s3 s2"),
        ("s5", "df-ne", "", f"|- ( {X} =/= 1 <-> -. {X} = 1 )"),
        ("s6", "bitr4di", "s4 s5"),
        ("qed", "bicomd", "s6"),
    ],
)
ne0 = thm(
    "mod2ne0", "Int.emod__two__ne__zero", MEVEN,
    "The remainder of an integer modulo 2 is not 0 if and only if it is "
    "1.  Compare ~ mod2eq1n2dvds .",
    [],
    f"|- ( N e. ZZ -> ( {X} =/= 0 <-> {X} = 1 ) )",
    [
        ("s1", "mod2eq0even", "",
         f"|- ( N e. ZZ -> ( {X} = 0 <-> 2 || N ) )"),
        ("s2", "notbid", "s1"),
        ("s3", "mod2eq1n2dvds", "",
         f"|- ( N e. ZZ -> ( {X} = 1 <-> -. 2 || N ) )"),
        ("s4", "bitr4d", "s2 s3"),
        ("s5", "df-ne", "", f"|- ( {X} =/= 0 <-> -. {X} = 0 )"),
        ("qed", "bitrid", "s5 s4"),
    ],
)
sqm2 = thm(
    "sqmod2", "Int.sq__emod__two", MPAR,
    "An integer and its square have the same remainder modulo 2.  Compare "
    "~ 2dvdsmulpred .",
    [],
    "|- ( N e. ZZ -> ( ( N ^ 2 ) mod 2 ) = ( N mod 2 ) )",
    [
        ("z", "id", "", Z),
        ("t0", "2nn", ""),
        ("t", "a1i", "t0", "|- ( N e. ZZ -> 2 e. NN )"),
        ("q", "zsqcl", "", "|- ( N e. ZZ -> ( N ^ 2 ) e. ZZ )"),
        ("m0", "moddvds", "",
         "|- ( ( 2 e. NN /\\ ( N ^ 2 ) e. ZZ /\\ N e. ZZ ) -> "
         "( ( ( N ^ 2 ) mod 2 ) = ( N mod 2 ) <-> "
         "2 || ( ( N ^ 2 ) - N ) ) )"),
        ("m", "syl3anc", "t q z m0"),
        ("d", "2dvdsmulpred", "",
         "|- ( N e. ZZ -> 2 || ( N x. ( N - 1 ) ) )"),
        ("nc", "zcnd", "z"),
        ("one", "1cnd", "", "|- ( N e. ZZ -> 1 e. CC )"),
        ("e1", "subdid", "nc nc one"),
        ("e2", "mulridd", "nc"),
        ("e3", "oveq2d", "e2",
         "|- ( N e. ZZ -> ( ( N x. N ) - ( N x. 1 ) ) = "
         "( ( N x. N ) - N ) )"),
        ("e4", "eqtrd", "e1 e3"),
        ("e5", "sqvald", "nc"),
        ("e6", "oveq1d", "e5",
         "|- ( N e. ZZ -> ( ( N ^ 2 ) - N ) = ( ( N x. N ) - N ) )"),
        ("e7", "eqtr4d", "e4 e6"),
        ("d2", "breqtrd", "d e7"),
        ("qed", "mpbird", "d2 m"),
    ],
)
SQ = "( ( N ^ 2 ) - 1 )"
sqo4 = thm(
    "sqoddmod4", "Int.sq__emod__four__eq__one__of__odd", MPAR,
    "The square of an odd integer has remainder 1 modulo 4.  Compare ~ "
    "sqoddm1div8z .",
    [],
    f"|- ( {F} -> ( ( N ^ 2 ) mod 4 ) = 1 )",
    [
        ("z", "simpl", "", f"|- ( {F} -> N e. ZZ )"),
        ("q0", "zsqcl", "", "|- ( N e. ZZ -> ( N ^ 2 ) e. ZZ )"),
        ("q", "syl", "z q0"),
        ("o", "1zzd", "", f"|- ( {F} -> 1 e. ZZ )"),
        ("x", "zsubcld", "q o"),
        ("k0", "8nn", ""),
        ("k1", "nnzi", "k0"),
        ("k", "a1i", "k1", f"|- ( {F} -> 8 e. ZZ )"),
        ("kn0", "nnne0i", "k0"),
        ("kn", "a1i", "kn0", f"|- ( {F} -> 8 =/= 0 )"),
        ("v0", "dvdsval2", "",
         f"|- ( ( 8 e. ZZ /\\ 8 =/= 0 /\\ {SQ} e. ZZ ) -> "
         f"( 8 || {SQ} <-> ( {SQ} / 8 ) e. ZZ ) )"),
        ("v", "syl3anc", "k kn x v0"),
        ("w", "sqoddm1div8z", "", f"|- ( {F} -> ( {SQ} / 8 ) e. ZZ )"),
        ("d8", "mpbird", "w v"),
        ("f0", "4z", ""),
        ("f", "a1i", "f0", f"|- ( {F} -> 4 e. ZZ )"),
        ("g0", "2z", ""),
        ("g1", "dvdsmul1", "",
         "|- ( ( 4 e. ZZ /\\ 2 e. ZZ ) -> 4 || ( 4 x. 2 ) )"),
        ("g2", "mp2an", "f0 g0 g1"),
        ("g3", "4t2e8", ""),
        ("g4", "breqtri", "g2 g3"),
        ("g", "a1i", "g4", f"|- ( {F} -> 4 || 8 )"),
        ("d4", "dvdstrd", "f k x g d8"),
        ("h0", "4nn", ""),
        ("h", "a1i", "h0", f"|- ( {F} -> 4 e. NN )"),
        ("m0", "moddvds", "",
         "|- ( ( 4 e. NN /\\ ( N ^ 2 ) e. ZZ /\\ 1 e. ZZ ) -> "
         f"( ( ( N ^ 2 ) mod 4 ) = ( 1 mod 4 ) <-> 4 || {SQ} ) )"),
        ("m", "syl3anc", "h q o m0"),
        ("r", "mpbird", "d4 m"),
        ("u0", "4re", ""),
        ("u1", "1lt4", ""),
        ("u2", "1mod", "",
         "|- ( ( 4 e. RR /\\ 1 < 4 ) -> ( 1 mod 4 ) = 1 )"),
        ("u", "mp2an", "u0 u1 u2"),
        ("qed", "eqtrdi", "r u"),
    ],
)
FL = "( |_ ` ( N / 2 ) )"
evfl = thm(
    "evenfl", "Int.two__mul__ediv__two__of__even", MEVEN,
    "Twice the floor of half an even integer is the integer.  Compare ~ "
    "evend2 .",
    [],
    f"|- ( {T} -> ( 2 x. {FL} ) = N )",
    [
        ("z", "simpl", "", f"|- ( {T} -> N e. ZZ )"),
        ("d", "simpr", "", f"|- ( {T} -> 2 || N )"),
        ("e0", "evend2", "",
         "|- ( N e. ZZ -> ( 2 || N <-> ( N / 2 ) e. ZZ ) )"),
        ("e1", "syl", "z e0"),
        ("h", "mpbid", "d e1"),
        ("f0", "flid", "",
         f"|- ( ( N / 2 ) e. ZZ -> {FL} = ( N / 2 ) )"),
        ("f", "syl", "h f0"),
        ("g", "oveq2d", "f",
         f"|- ( {T} -> ( 2 x. {FL} ) = ( 2 x. ( N / 2 ) ) )"),
        ("nc", "zcnd", "z"),
        ("tc", "2cnd", "", f"|- ( {T} -> 2 e. CC )"),
        ("tn0", "2ne0", ""),
        ("tn", "a1i", "tn0", f"|- ( {T} -> 2 =/= 0 )"),
        ("c", "divcan2d", "nc tc tn"),
        ("qed", "eqtrd", "g c"),
    ],
)
HM = "( ( N - 1 ) / 2 )"
oddfl = thm(
    "oddflm1", "Int.two__mul__ediv__two__of__odd", MPAR,
    "Twice the floor of half an odd integer is its predecessor.  Compare ~ "
    "oddm1d2 .",
    [],
    f"|- ( {F} -> ( 2 x. {FL} ) = ( N - 1 ) )",
    [
        ("z", "simpl", "", f"|- ( {F} -> N e. ZZ )"),
        ("d", "simpr", "", f"|- ( {F} -> -. 2 || N )"),
        ("e0", "oddm1d2", "",
         f"|- ( N e. ZZ -> ( -. 2 || N <-> {HM} e. ZZ ) )"),
        ("e1", "syl", "z e0"),
        ("hz", "mpbid", "d e1"),
        ("nc", "zcnd", "z"),
        ("one", "1cnd", "", f"|- ( {F} -> 1 e. CC )"),
        ("tc", "2cnd", "", f"|- ( {F} -> 2 e. CC )"),
        ("tn0", "2ne0", ""),
        ("tn", "a1i", "tn0", f"|- ( {F} -> 2 =/= 0 )"),
        ("mc", "subcld", "nc one"),
        ("a1", "divdird", "mc one tc tn"),
        ("a2", "npcand", "nc one"),
        ("a3", "oveq1d", "a2",
         f"|- ( {F} -> ( ( ( N - 1 ) + 1 ) / 2 ) = ( N / 2 ) )"),
        ("a4", "eqtr3d", "a3 a1"),
        ("a5", "fveq2d", "a4",
         f"|- ( {F} -> {FL} = ( |_ ` ( {HM} + ( 1 / 2 ) ) ) )"),
        ("hr0", "halfre", ""),
        ("hr", "a1i", "hr0", f"|- ( {F} -> ( 1 / 2 ) e. RR )"),
        ("b0", "flzadd", "",
         f"|- ( ( {HM} e. ZZ /\\ ( 1 / 2 ) e. RR ) -> "
         f"( |_ ` ( {HM} + ( 1 / 2 ) ) ) = "
         f"( {HM} + ( |_ ` ( 1 / 2 ) ) ) )"),
        ("b1", "syl2anc", "hz hr b0"),
        ("c0", "0z", ""),
        ("c1", "flbi", "",
         "|- ( ( ( 1 / 2 ) e. RR /\\ 0 e. ZZ ) -> "
         "( ( |_ ` ( 1 / 2 ) ) = 0 <-> "
         "( 0 <_ ( 1 / 2 ) /\\ ( 1 / 2 ) < ( 0 + 1 ) ) ) )"),
        ("c2", "mp2an", "hr0 c0 c1"),
        ("c3", "halfge0", ""),
        ("c4", "halflt1", ""),
        ("c5", "0p1e1", ""),
        ("c6", "breqtrri", "c4 c5"),
        ("c7", "pm3.2i", "c3 c6"),
        ("c8", "mpbir", "c7 c2"),
        ("c", "a1i", "c8", f"|- ( {F} -> ( |_ ` ( 1 / 2 ) ) = 0 )"),
        ("b2", "oveq2d", "c",
         f"|- ( {F} -> ( {HM} + ( |_ ` ( 1 / 2 ) ) ) = ( {HM} + 0 ) )"),
        ("hc", "zcnd", "hz"),
        ("b3", "addridd", "hc"),
        ("b4", "eqtrd", "b2 b3"),
        ("b5", "eqtrd", "b1 b4"),
        ("b6", "eqtrd", "a5 b5"),
        ("g", "oveq2d", "b6",
         f"|- ( {F} -> ( 2 x. {FL} ) = ( 2 x. {HM} ) )"),
        ("k", "divcan2d", "mc tc tn"),
        ("qed", "eqtrd", "g k"),
    ],
)
W = "( ( 2 x. N ) - 1 )"
tm1 = thm(
    "2tm1odd", "Nat.two__not__dvd__two__mul__sub__one", MNAT,
    "One less than twice an integer is odd.  Compare ~ 2tp1odd .",
    [],
    f"|- ( N e. ZZ -> -. 2 || {W} )",
    [
        ("z", "id", "", Z),
        ("t0", "2z", ""),
        ("t", "a1i", "t0", "|- ( N e. ZZ -> 2 e. ZZ )"),
        ("m", "zmulcld", "t z"),
        ("o", "1zzd", "", "|- ( N e. ZZ -> 1 e. ZZ )"),
        ("w", "zsubcld", "m o"),
        ("a0", "oddp1even", "",
         f"|- ( {W} e. ZZ -> ( -. 2 || {W} <-> 2 || ( {W} + 1 ) ) )"),
        ("a", "syl", "w a0"),
        ("d0", "dvdsmul1", "",
         "|- ( ( 2 e. ZZ /\\ N e. ZZ ) -> 2 || ( 2 x. N ) )"),
        ("d", "syl2anc", "t z d0"),
        ("mc", "zcnd", "m"),
        ("one", "1cnd", "", "|- ( N e. ZZ -> 1 e. CC )"),
        ("e", "npcand", "mc one"),
        ("d2", "breqtrrd", "d e"),
        ("qed", "mpbird", "d2 a"),
    ],
)
EX = "E. n e. ZZ ( N = ( 2 x. n ) \\/ N = ( ( 2 x. n ) + 1 ) )"
DIS = "( N = ( 2 x. n ) \\/ N = ( ( 2 x. n ) + 1 ) )"
zeoex = thm(
    "zeoex", "Int.even__or__odd'", MPAR,
    "Every integer is twice an integer or one more than twice an integer.  "
    "Compare ~ zeo3 , ~ even2n and ~ odd2np1 .",
    [],
    f"|- ( N e. ZZ -> {EX} )",
    [
        ("e1", "even2n", "",
         "|- ( 2 || N <-> E. n e. ZZ ( 2 x. n ) = N )"),
        ("e2", "biimpi", "e1"),
        ("e3", "orc", "",
         f"|- ( N = ( 2 x. n ) -> {DIS} )"),
        ("e4", "eqcoms", "e3"),
        ("e5", "reximi", "e4",
         f"|- ( E. n e. ZZ ( 2 x. n ) = N -> {EX} )"),
        ("e6", "syl", "e2 e5"),
        ("e7", "adantl", "e6", f"|- ( {T} -> {EX} )"),
        ("o1", "odd2np1", "",
         "|- ( N e. ZZ -> ( -. 2 || N <-> "
         "E. n e. ZZ ( ( 2 x. n ) + 1 ) = N ) )"),
        ("o2", "biimpa", "o1"),
        ("o3", "olc", "",
         f"|- ( N = ( ( 2 x. n ) + 1 ) -> {DIS} )"),
        ("o4", "eqcoms", "o3"),
        ("o5", "reximi", "o4",
         f"|- ( E. n e. ZZ ( ( 2 x. n ) + 1 ) = N -> {EX} )"),
        ("o6", "syl", "o2 o5"),
        ("z", "zeo3", "", "|- ( N e. ZZ -> ( 2 || N \\/ -. 2 || N ) )"),
        ("qed", "mpjaodan", "e7 o6 z"),
    ],
    dv=["$d n N $."],
)
G = "( N e. NN /\\ 2 || N )"
gt1 = thm(
    "nnevengt1", "Nat.one__lt__of__ne__zero__of__even", MNAT,
    "A positive even integer is greater than 1.  Compare ~ nnehalf .",
    [],
    f"|- ( {G} -> 1 < N )",
    [
        ("n", "simpl", "", f"|- ( {G} -> N e. NN )"),
        ("d", "simpr", "", f"|- ( {G} -> 2 || N )"),
        ("a0", "n2dvds1", ""),
        ("a1", "breq2", "", "|- ( N = 1 -> ( 2 || N <-> 2 || 1 ) )"),
        ("a2", "mtbiri", "a0 a1"),
        ("a3", "necon2ai", "a2"),
        ("a", "syl", "d a3"),
        ("r", "nnred", "n"),
        ("one", "1red", "", f"|- ( {G} -> 1 e. RR )"),
        ("g0", "nnge1", "", "|- ( N e. NN -> 1 <_ N )"),
        ("g", "syl", "n g0"),
        ("l0", "leltne", "",
         "|- ( ( 1 e. RR /\\ N e. RR /\\ 1 <_ N ) -> "
         "( 1 < N <-> N =/= 1 ) )"),
        ("l", "syl3anc", "one r g l0"),
        ("qed", "mpbird", "a l"),
    ],
)
ALL = [
    mulsuc, mulpred, n2add, evpow, oddpow, p1, m1, addsuc, addne, p1m0,
    p1m1, addp1, ne1, ne0, sqm2, sqo4, evfl, oddfl, tm1, zeoex, gt1,
]
