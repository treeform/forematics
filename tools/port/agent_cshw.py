"""Words: cyclic shifts, prefixes and subwords (Mathlib's Data.List.Rotate
and Data.List.TakeDrop)."""
AUTHOR = "opus"
ROT = "Mathlib.Data.List.Rotate"
TD = "Mathlib.Data.List.TakeDrop"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


L = "( # ` W )"
WV = "W e. Word V"
UV = "U e. Word V"

# W cyclShift N for N in ( 0 ... ( # ` W ) ).
P1 = f"( {WV} /\\ N e. ( 0 ... {L} ) )"
C1 = f"( {P1} /\\ N e. ( 0 ..^ {L} ) )"
C2 = f"( {P1} /\\ N = {L} )"
NM = f"( N mod {L} )"


def rhs(n):
    """Returns the subword after ` n ` followed by the prefix of length ` n `."""
    return f"( ( W substr <. {n} , {L} >. ) ++ ( W prefix {n} ) )"


cshwswrdpfx = thm(
    "cshwswrdpfx", "List.rotate__eq__drop__append__take", ROT,
    "Cyclically shifting a word by at most its length moves its prefix of "
    "that length to the end.  Compare ~ cshword , which reduces the shift "
    "modulo the length first.",
    f"|- ( {P1} -> ( W cyclShift N ) = {rhs('N')} )",
    [
        ("a1", "simpll", "", f"|- ( {C1} -> {WV} )"),
        ("a2", "simplr", "", f"|- ( {C1} -> N e. ( 0 ... {L} ) )"),
        ("a3", "elfzelz", "", f"|- ( N e. ( 0 ... {L} ) -> N e. ZZ )"),
        ("a4", "syl", "a2 a3"),
        ("a5", "cshword", "", f"|- ( ( {WV} /\\ N e. ZZ ) -> "
         f"( W cyclShift N ) = {rhs(NM)} )"),
        ("a6", "syl2anc", "a1 a4 a5"),
        ("a7", "simpr", "", f"|- ( {C1} -> N e. ( 0 ..^ {L} ) )"),
        ("a8", "zmodidfzoimp", "", f"|- ( N e. ( 0 ..^ {L} ) -> {NM} = N )"),
        ("a9", "syl", "a7 a8"),
        ("a10", "opeq1d", "a9", f"|- ( {C1} -> <. {NM} , {L} >. = "
         f"<. N , {L} >. )"),
        ("a11", "oveq2d", "a10", f"|- ( {C1} -> ( W substr <. {NM} , {L} >. )"
         f" = ( W substr <. N , {L} >. ) )"),
        ("a12", "oveq2d", "a9", f"|- ( {C1} -> ( W prefix {NM} ) = "
         "( W prefix N ) )"),
        ("a13", "oveq12d", "a11 a12", f"|- ( {C1} -> {rhs(NM)} = "
         f"{rhs('N')} )"),
        ("a14", "eqtrd", "a6 a13"),
        ("b1", "simpll", "", f"|- ( {C2} -> {WV} )"),
        ("b2", "simpr", "", f"|- ( {C2} -> N = {L} )"),
        ("b3", "oveq2d", "b2", f"|- ( {C2} -> ( W cyclShift N ) = "
         f"( W cyclShift {L} ) )"),
        ("b4", "cshwn", "", f"|- ( {WV} -> ( W cyclShift {L} ) = W )"),
        ("b5", "syl", "b1 b4"),
        ("b6", "eqtrd", "b3 b5"),
        ("b7", "opeq1d", "b2", f"|- ( {C2} -> <. N , {L} >. = "
         f"<. {L} , {L} >. )"),
        ("b8", "oveq2d", "b7", f"|- ( {C2} -> ( W substr <. N , {L} >. ) = "
         f"( W substr <. {L} , {L} >. ) )"),
        ("b9", "swrd00", "", f"|- ( W substr <. {L} , {L} >. ) = (/)"),
        ("b10", "a1i", "b9", f"|- ( {C2} -> "
         f"( W substr <. {L} , {L} >. ) = (/) )"),
        ("b11", "eqtrd", "b8 b10"),
        ("b12", "pfxcl", "", f"|- ( {WV} -> ( W prefix N ) e. Word V )"),
        ("b13", "syl", "b1 b12"),
        ("b14", "oveq1d", "b11", f"|- ( {C2} -> {rhs('N')} = "
         "( (/) ++ ( W prefix N ) ) )"),
        ("b15", "ccatlid", "", "|- ( ( W prefix N ) e. Word V -> "
         "( (/) ++ ( W prefix N ) ) = ( W prefix N ) )"),
        ("b16", "syl", "b13 b15"),
        ("b17", "oveq2d", "b2", f"|- ( {C2} -> ( W prefix N ) = "
         f"( W prefix {L} ) )"),
        ("b18", "pfxid", "", f"|- ( {WV} -> ( W prefix {L} ) = W )"),
        ("b19", "syl", "b1 b18"),
        ("b20", "eqtrd", "b14 b16"),
        ("b21", "eqtrd", "b20 b17"),
        ("b22", "eqtrd", "b21 b19"),
        ("b23", "eqtr4d", "b6 b22"),
        ("c1", "simpr", "", f"|- ( {P1} -> N e. ( 0 ... {L} ) )"),
        ("c2", "elfzr", "", f"|- ( N e. ( 0 ... {L} ) -> "
         f"( N e. ( 0 ..^ {L} ) \\/ N = {L} ) )"),
        ("c3", "syl", "c1 c2"),
        ("qed", "mpjaodan", "a14 b23 c3"),
    ],
)

# Shifting a concatenation by the length of its first part.
PAB = "( A e. Word V /\\ B e. Word V )"
AB = "( A ++ B )"
LA, LB, LAB = "( # ` A )", "( # ` B )", "( # ` ( A ++ B ) )"
cshwccatlen = thm(
    "cshwccatlen", "List.rotate__append__length__eq", ROT,
    "Cyclically shifting a concatenation by the length of its first part "
    "swaps the two parts.  Compare ~ cshwswrdpfx .",
    f"|- ( {PAB} -> ( {AB} cyclShift {LA} ) = ( B ++ A ) )",
    [
        ("s1", "ccatcl", "", f"|- ( {PAB} -> {AB} e. Word V )"),
        ("s2", "simpl", "", f"|- ( {PAB} -> A e. Word V )"),
        ("s3", "lencl", "", f"|- ( A e. Word V -> {LA} e. NN0 )"),
        ("s4", "syl", "s2 s3"),
        ("s5", "nn0fz0", "", f"|- ( {LA} e. NN0 <-> {LA} e. ( 0 ... {LA} ) )"),
        ("s6", "sylib", "s4 s5"),
        ("s7", "elfzelfzccat", "", f"|- ( {PAB} -> ( {LA} e. ( 0 ... {LA} ) "
         f"-> {LA} e. ( 0 ... {LAB} ) ) )"),
        ("s8", "mpd", "s6 s7"),
        ("s9", "cshwswrdpfx", "", f"|- ( ( {AB} e. Word V /\\ "
         f"{LA} e. ( 0 ... {LAB} ) ) -> ( {AB} cyclShift {LA} ) = "
         f"( ( {AB} substr <. {LA} , {LAB} >. ) ++ ( {AB} prefix {LA} ) ) )"),
        ("s10", "syl2anc", "s1 s8 s9"),
        ("s11", "ccatlen", "", f"|- ( {PAB} -> {LAB} = ( {LA} + {LB} ) )"),
        ("s12", "opeq2d", "s11", f"|- ( {PAB} -> <. {LA} , {LAB} >. = "
         f"<. {LA} , ( {LA} + {LB} ) >. )"),
        ("s13", "oveq2d", "s12", f"|- ( {PAB} -> ( {AB} substr "
         f"<. {LA} , {LAB} >. ) = ( {AB} substr "
         f"<. {LA} , ( {LA} + {LB} ) >. ) )"),
        ("s14", "swrdccat2", "", f"|- ( {PAB} -> ( {AB} substr "
         f"<. {LA} , ( {LA} + {LB} ) >. ) = B )"),
        ("s15", "eqtrd", "s13 s14"),
        ("s16", "pfxccat1", "", f"|- ( {PAB} -> ( {AB} prefix {LA} ) = A )"),
        ("s17", "oveq12d", "s15 s16", f"|- ( {PAB} -> ( ( {AB} substr "
         f"<. {LA} , {LAB} >. ) ++ ( {AB} prefix {LA} ) ) = ( B ++ A ) )"),
        ("qed", "eqtrd", "s10 s17"),
    ],
)

# Shifting by a multiple of the length.
PN = f"( {WV} /\\ N e. ZZ )"
LN = f"( {L} x. N )"
K3 = f"( {PN} /\\ W =/= (/) )"
E0 = "( ( # ` (/) ) x. N )"
cshwmullen = thm(
    "cshwmullen", "List.rotate__length__mul", ROT,
    "Cyclically shifting a word by a multiple of its length does not change "
    "it.  Compare ~ cshwn and ~ cshwmodn .",
    f"|- ( {PN} -> ( W cyclShift {LN} ) = W )",
    [
        ("d1", "id", "", "|- ( W = (/) -> W = (/) )"),
        ("d2", "fveq2", "", "|- ( W = (/) -> ( # ` W ) = ( # ` (/) ) )"),
        ("d3", "oveq1d", "d2", f"|- ( W = (/) -> {LN} = {E0} )"),
        ("d4", "oveq12d", "d1 d3", f"|- ( W = (/) -> ( W cyclShift {LN} ) "
         f"= ( (/) cyclShift {E0} ) )"),
        ("d5", "eqeq12d", "d4 d1", f"|- ( W = (/) -> ( ( W cyclShift {LN} ) "
         f"= W <-> ( (/) cyclShift {E0} ) = (/) ) )"),
        ("k1", "simpll", "", f"|- ( {K3} -> {WV} )"),
        ("k2", "simplr", "", f"|- ( {K3} -> N e. ZZ )"),
        ("k3", "simpr", "", f"|- ( {K3} -> W =/= (/) )"),
        ("k4", "lennncl", "", f"|- ( ( {WV} /\\ W =/= (/) ) -> {L} e. NN )"),
        ("k5", "syl2anc", "k1 k3 k4"),
        ("k6", "nnzd", "k5"),
        ("k7", "zmulcl", "", f"|- ( ( {L} e. ZZ /\\ N e. ZZ ) -> {LN} e. ZZ )"),
        ("k8", "syl2anc", "k6 k2 k7"),
        ("k9", "cshwmodn", "", f"|- ( ( {WV} /\\ {LN} e. ZZ ) -> "
         f"( W cyclShift {LN} ) = ( W cyclShift ( {LN} mod {L} ) ) )"),
        ("k10", "syl2anc", "k1 k8 k9"),
        ("k11", "zcnd", "k6"),
        ("k12", "zcnd", "k2"),
        ("k13", "mulcomd", "k11 k12"),
        ("k14", "oveq1d", "k13", f"|- ( {K3} -> ( {LN} mod {L} ) = "
         f"( ( N x. {L} ) mod {L} ) )"),
        ("k15", "nnrpd", "k5"),
        ("k16", "mulmod0", "", f"|- ( ( N e. ZZ /\\ {L} e. RR+ ) -> "
         f"( ( N x. {L} ) mod {L} ) = 0 )"),
        ("k17", "syl2anc", "k2 k15 k16"),
        ("k18", "eqtrd", "k14 k17"),
        ("k19", "oveq2d", "k18", f"|- ( {K3} -> ( W cyclShift ( {LN} mod {L} "
         ") ) = ( W cyclShift 0 ) )"),
        ("k20", "cshw0", "", f"|- ( {WV} -> ( W cyclShift 0 ) = W )"),
        ("k21", "syl", "k1 k20"),
        ("k22", "eqtrd", "k10 k19"),
        ("k23", "eqtrd", "k22 k21"),
        ("e1", "0csh0", "", f"|- ( (/) cyclShift {E0} ) = (/)"),
        ("e2", "a1i", "e1", f"|- ( {PN} -> ( (/) cyclShift {E0} ) = (/) )"),
        ("qed", "pm2.61ne", "d5 k23 e2"),
    ],
)

# Cyclic shifts by the same amount are injective.
P3 = f"( {WV} /\\ {UV} /\\ N e. ZZ )"
cshw11 = thm(
    "cshw11", "List.rotate__eq__rotate", ROT,
    "Two words cyclically shifted by the same amount are equal iff the words "
    "are equal.  Compare ~ cshweqdif2 .",
    f"|- ( {P3} -> ( ( W cyclShift N ) = ( U cyclShift N ) <-> W = U ) )",
    [
        ("p1", "simp1", "", f"|- ( {P3} -> {WV} )"),
        ("p2", "simp2", "", f"|- ( {P3} -> {UV} )"),
        ("p3", "simp3", "", f"|- ( {P3} -> N e. ZZ )"),
        ("q1", "cshweqdif2", "", f"|- ( ( ( {WV} /\\ {UV} ) /\\ "
         "( N e. ZZ /\\ N e. ZZ ) ) -> ( ( W cyclShift N ) = "
         "( U cyclShift N ) -> ( U cyclShift ( N - N ) ) = W ) )"),
        ("q2", "syl22anc", "p1 p2 p3 p3 q1"),
        ("r1", "zcnd", "p3"),
        ("r2", "subidd", "r1"),
        ("r3", "oveq2d", "r2", f"|- ( {P3} -> ( U cyclShift ( N - N ) ) = "
         "( U cyclShift 0 ) )"),
        ("r4", "cshw0", "", f"|- ( {UV} -> ( U cyclShift 0 ) = U )"),
        ("r5", "syl", "p2 r4"),
        ("r6", "eqtrd", "r3 r5"),
        ("r7", "eqeq1d", "r6", f"|- ( {P3} -> ( ( U cyclShift ( N - N ) ) = "
         "W <-> U = W ) )"),
        ("r8", "eqcom", "", "|- ( U = W <-> W = U )"),
        ("r9", "bitrdi", "r7 r8"),
        ("r10", "sylibd", "q2 r9"),
        ("r11", "oveq1", "", "|- ( W = U -> ( W cyclShift N ) = "
         "( U cyclShift N ) )"),
        ("r12", "a1i", "r11", f"|- ( {P3} -> ( W = U -> ( W cyclShift N ) = "
         "( U cyclShift N ) ) )"),
        ("qed", "impbid", "r10 r12"),
    ],
)

# Moving a cyclic shift to the other side of an equation.
X = "( W cyclShift N )"
Y = "( U cyclShift -u N )"
cshweqneg = thm(
    "cshweqneg", "List.rotate__eq__iff", ROT,
    "A cyclic shift of ` W ` equals ` U ` iff ` W ` is the opposite shift of "
    "` U ` .  Mathlib writes the opposite shift as "
    "` ( ( # `` U ) - ( N mod ( # `` U ) ) ) ` .",
    f"|- ( {P3} -> ( {X} = U <-> W = {Y} ) )",
    [
        ("p1", "simp1", "", f"|- ( {P3} -> {WV} )"),
        ("p2", "simp2", "", f"|- ( {P3} -> {UV} )"),
        ("p3", "simp3", "", f"|- ( {P3} -> N e. ZZ )"),
        ("p4a", "znegcl", "", "|- ( N e. ZZ -> -u N e. ZZ )"),
        ("p4", "syl", "p3 p4a"),
        ("t1", "2cshw", "", f"|- ( ( {WV} /\\ N e. ZZ /\\ -u N e. ZZ ) -> "
         f"( {X} cyclShift -u N ) = ( W cyclShift ( N + -u N ) ) )"),
        ("t2", "syl3anc", "p1 p3 p4 t1"),
        ("t3", "zcnd", "p3"),
        ("t4", "negidd", "t3"),
        ("t5", "oveq2d", "t4", f"|- ( {P3} -> ( W cyclShift ( N + -u N ) ) = "
         "( W cyclShift 0 ) )"),
        ("t6", "cshw0", "", f"|- ( {WV} -> ( W cyclShift 0 ) = W )"),
        ("t7", "syl", "p1 t6"),
        ("t8", "eqtrd", "t2 t5"),
        ("t9", "eqtrd", "t8 t7"),
        ("t10", "oveq1", "", f"|- ( {X} = U -> ( {X} cyclShift -u N ) = "
         f"{Y} )"),
        ("t11", "a1i", "t10", f"|- ( {P3} -> ( {X} = U -> "
         f"( {X} cyclShift -u N ) = {Y} ) )"),
        ("t12", "eqeq1d", "t9", f"|- ( {P3} -> ( ( {X} cyclShift -u N ) = "
         f"{Y} <-> W = {Y} ) )"),
        ("t13", "sylibd", "t11 t12"),
        ("u1", "2cshw", "", f"|- ( ( {UV} /\\ -u N e. ZZ /\\ N e. ZZ ) -> "
         f"( {Y} cyclShift N ) = ( U cyclShift ( -u N + N ) ) )"),
        ("u2", "syl3anc", "p2 p4 p3 u1"),
        ("u3", "negcld", "t3"),
        ("u4", "addcomd", "u3 t3"),
        ("u5", "eqtrd", "u4 t4"),
        ("u6", "oveq2d", "u5", f"|- ( {P3} -> ( U cyclShift ( -u N + N ) ) = "
         "( U cyclShift 0 ) )"),
        ("u7", "cshw0", "", f"|- ( {UV} -> ( U cyclShift 0 ) = U )"),
        ("u8", "syl", "p2 u7"),
        ("u9", "eqtrd", "u2 u6"),
        ("u10", "eqtrd", "u9 u8"),
        ("u11", "oveq1", "", f"|- ( W = {Y} -> {X} = ( {Y} cyclShift N ) )"),
        ("u12", "a1i", "u11", f"|- ( {P3} -> ( W = {Y} -> "
         f"{X} = ( {Y} cyclShift N ) ) )"),
        ("u13", "eqeq2d", "u10", f"|- ( {P3} -> ( {X} = "
         f"( {Y} cyclShift N ) <-> {X} = U ) )"),
        ("u14", "sylibd", "u12 u13"),
        ("qed", "impbid", "t13 u14"),
    ],
)

# A cyclic shift is empty iff the word is.
LX = f"( # ` {X} )"
cshweq0 = thm(
    "cshweq0", "List.rotate__eq__nil__iff", ROT,
    "A cyclically shifted word is empty iff the word is empty.  Compare "
    "~ cshwlen .",
    f"|- ( {PN} -> ( {X} = (/) <-> W = (/) ) )",
    [
        ("h0", "ovex", "", f"|- {X} e. _V"),
        ("h1", "hasheq0", "", f"|- ( {X} e. _V -> ( {LX} = 0 <-> "
         f"{X} = (/) ) )"),
        ("h2", "ax-mp", "h0 h1"),
        ("h3", "cshwlen", "", f"|- ( {PN} -> {LX} = {L} )"),
        ("h4", "eqeq1d", "h3", f"|- ( {PN} -> ( {LX} = 0 <-> {L} = 0 ) )"),
        ("h5", "simpl", "", f"|- ( {PN} -> {WV} )"),
        ("h6", "hasheq0", "", f"|- ( {WV} -> ( {L} = 0 <-> W = (/) ) )"),
        ("h7", "syl", "h5 h6"),
        ("h8", "bitrd", "h4 h7"),
        ("qed", "bitr3id", "h2 h8"),
    ],
)

# A cyclic shift is a singleton word iff the word is.
S1 = '<" X ">'
cshweqs1 = thm(
    "cshweqs1", "List.rotate__eq__singleton__iff", ROT,
    "A cyclically shifted word is a singleton word iff the word is that "
    "singleton word.  Compare ~ cshweqneg .",
    f"|- ( {PN} -> ( {X} = {S1} <-> W = {S1} ) )",
    [
        ("v1", "simpl", "", f"|- ( {PN} -> {WV} )"),
        ("v2a", "wrdv", "", f"|- ( {WV} -> W e. Word _V )"),
        ("v2", "syl", "v1 v2a"),
        ("v3", "s1cli", "", f"|- {S1} e. Word _V"),
        ("v3a", "a1i", "v3", f"|- ( {PN} -> {S1} e. Word _V )"),
        ("v4", "simpr", "", f"|- ( {PN} -> N e. ZZ )"),
        ("v5", "cshweqneg", "", f"|- ( ( W e. Word _V /\\ {S1} e. Word _V /\\ "
         f"N e. ZZ ) -> ( {X} = {S1} <-> W = ( {S1} cyclShift -u N ) ) )"),
        ("v6", "syl3anc", "v2 v3a v4 v5"),
        ("v7a", "znegcl", "", "|- ( N e. ZZ -> -u N e. ZZ )"),
        ("v7", "syl", "v4 v7a"),
        ("v8", "cshwmodn", "", f"|- ( ( {S1} e. Word _V /\\ -u N e. ZZ ) -> "
         f"( {S1} cyclShift -u N ) = ( {S1} cyclShift "
         f"( -u N mod ( # ` {S1} ) ) ) )"),
        ("v9", "syl2anc", "v3a v7 v8"),
        ("v10", "s1len", "", f"|- ( # ` {S1} ) = 1"),
        ("v10a", "oveq2i", "v10", f"|- ( -u N mod ( # ` {S1} ) ) = "
         "( -u N mod 1 )"),
        ("v11", "a1i", "v10a", f"|- ( {PN} -> ( -u N mod ( # ` {S1} ) ) = "
         "( -u N mod 1 ) )"),
        ("v12", "zmod10", "", "|- ( -u N e. ZZ -> ( -u N mod 1 ) = 0 )"),
        ("v13", "syl", "v7 v12"),
        ("v14", "eqtrd", "v11 v13"),
        ("v15", "oveq2d", "v14", f"|- ( {PN} -> ( {S1} cyclShift "
         f"( -u N mod ( # ` {S1} ) ) ) = ( {S1} cyclShift 0 ) )"),
        ("v16", "cshw0", "", f"|- ( {S1} e. Word _V -> "
         f"( {S1} cyclShift 0 ) = {S1} )"),
        ("v17", "ax-mp", "v3 v16"),
        ("v18", "a1i", "v17", f"|- ( {PN} -> ( {S1} cyclShift 0 ) = {S1} )"),
        ("v19", "eqtrd", "v9 v15"),
        ("v20", "eqtrd", "v19 v18"),
        ("v21", "eqeq2d", "v20", f"|- ( {PN} -> ( W = ( {S1} cyclShift -u N )"
         f" <-> W = {S1} ) )"),
        ("qed", "bitrd", "v6 v21"),
    ],
)

# Words fixed by a cyclic shift by one.
R = f"( ( W ` 0 ) repeatS {L} )"
K8 = f"( {WV} /\\ W = {R} )"
cshw1repswb = thm(
    "cshw1repswb", "List.rotate__one__eq__self__iff__eq__replicate", ROT,
    "A word is fixed by a cyclic shift by one iff it repeats a single symbol "
    "(namely its first one).  Compare ~ cshw1repsw and ~ repswcshw .",
    f"|- ( {WV} -> ( ( W cyclShift 1 ) = W <-> W = {R} ) )",
    [
        ("w1", "cshw1repsw", "", f"|- ( ( {WV} /\\ ( W cyclShift 1 ) = W ) "
         f"-> W = {R} )"),
        ("w2", "ex", "w1"),
        ("w3", "simpr", "", f"|- ( {K8} -> W = {R} )"),
        ("w4", "oveq1d", "w3", f"|- ( {K8} -> ( W cyclShift 1 ) = "
         f"( {R} cyclShift 1 ) )"),
        ("w5", "repswcshw", "", f"|- ( ( ( W ` 0 ) e. _V /\\ {L} e. NN0 /\\ "
         f"1 e. ZZ ) -> ( {R} cyclShift 1 ) = {R} )"),
        ("w6", "fvex", "", "|- ( W ` 0 ) e. _V"),
        ("w6a", "a1i", "w6", f"|- ( {K8} -> ( W ` 0 ) e. _V )"),
        ("w7", "simpl", "", f"|- ( {K8} -> {WV} )"),
        ("w8a", "lencl", "", f"|- ( {WV} -> {L} e. NN0 )"),
        ("w8", "syl", "w7 w8a"),
        ("w9", "1zzd", "", f"|- ( {K8} -> 1 e. ZZ )"),
        ("w10", "syl3anc", "w6a w8 w9 w5"),
        ("w11", "eqtrd", "w4 w10"),
        ("w12", "eqtr4d", "w11 w3"),
        ("w13", "ex", "w12"),
        ("qed", "impbid", "w2 w13"),
    ],
)

# Words fixed by every cyclic shift.
KA = f"( {K8} /\\ n e. ZZ )"
cshwrepswb = thm(
    "cshwrepswb", "List.rotate__eq__self__iff__eq__replicate", ROT,
    "A word is fixed by every cyclic shift iff it repeats a single symbol "
    "(namely its first one).  Compare ~ cshw1repswb .",
    f"|- ( {WV} -> ( A. n e. ZZ ( W cyclShift n ) = W <-> W = {R} ) )",
    [
        ("x1", "oveq2", "", "|- ( n = 1 -> ( W cyclShift n ) = "
         "( W cyclShift 1 ) )"),
        ("x2", "eqeq1d", "x1", "|- ( n = 1 -> ( ( W cyclShift n ) = W <-> "
         "( W cyclShift 1 ) = W ) )"),
        ("x3", "rspcv", "x2", "|- ( 1 e. ZZ -> ( A. n e. ZZ ( W cyclShift n ) "
         "= W -> ( W cyclShift 1 ) = W ) )"),
        ("x4", "1z", ""),
        ("x5", "ax-mp", "x4 x3"),
        ("x6", "cshw1repswb", "", f"|- ( {WV} -> ( ( W cyclShift 1 ) = W <-> "
         f"W = {R} ) )"),
        ("x7", "biimpd", "x6"),
        ("x8", "syl5", "x5 x7"),
        ("y1", "simplr", "", f"|- ( {KA} -> W = {R} )"),
        ("y2", "oveq1d", "y1", f"|- ( {KA} -> ( W cyclShift n ) = "
         f"( {R} cyclShift n ) )"),
        ("y3", "repswcshw", "", f"|- ( ( ( W ` 0 ) e. _V /\\ {L} e. NN0 /\\ "
         f"n e. ZZ ) -> ( {R} cyclShift n ) = {R} )"),
        ("y4", "fvex", "", "|- ( W ` 0 ) e. _V"),
        ("y5", "a1i", "y4", f"|- ( {KA} -> ( W ` 0 ) e. _V )"),
        ("y6", "simpll", "", f"|- ( {KA} -> {WV} )"),
        ("y7", "lencl", "", f"|- ( {WV} -> {L} e. NN0 )"),
        ("y8", "syl", "y6 y7"),
        ("y9", "simpr", "", f"|- ( {KA} -> n e. ZZ )"),
        ("y10", "syl3anc", "y5 y8 y9 y3"),
        ("y11", "eqtrd", "y2 y10"),
        ("y12", "eqtr4d", "y11 y1"),
        ("y13", "ralrimiva", "y12"),
        ("y14", "ex", "y13"),
        ("qed", "impbid", "x8 y14"),
    ],
    dv=["$d n V $.", "$d n W $."],
)

# Prefixes and subwords one symbol at a time.
PI = f"( {WV} /\\ I e. ( 0 ..^ {L} ) )"
SI = '<" ( W ` I ) ">'
pfxccats1 = thm(
    "pfxccats1", "List.take__concat__get'", TD,
    "Appending the next symbol to a prefix gives the prefix one symbol "
    "longer.  Compare ~ ccatpfx and ~ swrds1 .",
    f"|- ( {PI} -> ( ( W prefix I ) ++ {SI} ) = ( W prefix ( I + 1 ) ) )",
    [
        ("e1", "simpl", "", f"|- ( {PI} -> {WV} )"),
        ("e2", "simpr", "", f"|- ( {PI} -> I e. ( 0 ..^ {L} ) )"),
        ("e3", "elfzonn0", "", f"|- ( I e. ( 0 ..^ {L} ) -> I e. NN0 )"),
        ("e4", "syl", "e2 e3"),
        ("e5", "nn0fz0", "", "|- ( I e. NN0 <-> I e. ( 0 ... I ) )"),
        ("e6", "sylib", "e4 e5"),
        ("e7", "fzelp1", "", "|- ( I e. ( 0 ... I ) -> "
         "I e. ( 0 ... ( I + 1 ) ) )"),
        ("e8", "syl", "e6 e7"),
        ("e9", "fzofzp1", "", f"|- ( I e. ( 0 ..^ {L} ) -> "
         f"( I + 1 ) e. ( 0 ... {L} ) )"),
        ("e10", "syl", "e2 e9"),
        ("e11", "ccatpfx", "", f"|- ( ( {WV} /\\ I e. ( 0 ... ( I + 1 ) ) "
         f"/\\ ( I + 1 ) e. ( 0 ... {L} ) ) -> ( ( W prefix I ) ++ "
         "( W substr <. I , ( I + 1 ) >. ) ) = ( W prefix ( I + 1 ) ) )"),
        ("e12", "syl3anc", "e1 e8 e10 e11"),
        ("e13", "swrds1", "", f"|- ( {PI} -> "
         f"( W substr <. I , ( I + 1 ) >. ) = {SI} )"),
        ("e14", "oveq2d", "e13", f"|- ( {PI} -> ( ( W prefix I ) ++ "
         "( W substr <. I , ( I + 1 ) >. ) ) = "
         f"( ( W prefix I ) ++ {SI} ) )"),
        ("qed", "eqtr3d", "e14 e12"),
    ],
)

PN2 = f"( {WV} /\\ N e. ( 0 ..^ {L} ) )"
SN = '<" ( W ` N ) ">'
LMN = f"( {L} - N )"


def common(tag):
    """Steps giving ` W ` , ` N ` , and the length of ` W ` in range."""
    return [
        (tag + "1", "simpl", "", f"|- ( {PN2} -> {WV} )"),
        (tag + "2", "simpr", "", f"|- ( {PN2} -> N e. ( 0 ..^ {L} ) )"),
        (tag + "3", "lencl", "", f"|- ( {WV} -> {L} e. NN0 )"),
        (tag + "4", "syl", f"{tag}1 {tag}3"),
        (tag + "5", "nn0fz0", "", f"|- ( {L} e. NN0 <-> {L} e. ( 0 ... {L} ) )"),
        (tag + "6", "sylib", f"{tag}4 {tag}5"),
    ]


pfx1swrd = thm(
    "pfx1swrd", "List.take__one__drop__eq__of__lt__length", TD,
    "The prefix of length one of the subword starting at a valid position "
    "is the singleton word of the symbol there.  Compare ~ swrds1 .",
    f"|- ( {PN2} -> ( ( W substr <. N , {L} >. ) prefix 1 ) = {SN} )",
    common("f") + [
        ("f7", "elfzofz", "", f"|- ( N e. ( 0 ..^ {L} ) -> "
         f"N e. ( 0 ... {L} ) )"),
        ("f8", "syl", "f2 f7"),
        ("f9", "fzonnsub", "", f"|- ( N e. ( 0 ..^ {L} ) -> {LMN} e. NN )"),
        ("f10", "syl", "f2 f9"),
        ("f11", "1nn0", ""),
        ("f12", "a1i", "f11", f"|- ( {PN2} -> 1 e. NN0 )"),
        ("f13", "nnnn0d", "f10"),
        ("f14", "nnge1", "", f"|- ( {LMN} e. NN -> 1 <_ {LMN} )"),
        ("f15", "syl", "f10 f14"),
        ("f16", "3jca", "f12 f13 f15"),
        ("f17", "elfz2nn0", "", f"|- ( 1 e. ( 0 ... {LMN} ) <-> ( 1 e. NN0 "
         f"/\\ {LMN} e. NN0 /\\ 1 <_ {LMN} ) )"),
        ("f18", "sylibr", "f16 f17"),
        ("f19", "pfxswrd", "", f"|- ( ( {WV} /\\ {L} e. ( 0 ... {L} ) /\\ "
         f"N e. ( 0 ... {L} ) ) -> ( 1 e. ( 0 ... {LMN} ) -> "
         f"( ( W substr <. N , {L} >. ) prefix 1 ) = "
         "( W substr <. N , ( N + 1 ) >. ) ) )"),
        ("f20", "syl3anc", "f1 f6 f8 f19"),
        ("f21", "mpd", "f18 f20"),
        ("f22", "swrds1", "", f"|- ( {PN2} -> "
         f"( W substr <. N , ( N + 1 ) >. ) = {SN} )"),
        ("qed", "eqtrd", "f21 f22"),
    ],
)

TL = f"( W substr <. ( N + 1 ) , {L} >. )"
s1cctswrd = thm(
    "s1cctswrd", "List.cons__getElem__drop__succ", TD,
    "The subword from a valid position on is the symbol at that position "
    "followed by the subword from the next position on.  Compare "
    "~ wrdeqs1cat and ~ pfxcctswrd .",
    f"|- ( {PN2} -> ( {SN} ++ {TL} ) = ( W substr <. N , {L} >. ) )",
    common("g") + [
        ("g7", "elfzonn0", "", f"|- ( N e. ( 0 ..^ {L} ) -> N e. NN0 )"),
        ("g8", "syl", "g2 g7"),
        ("g9", "nn0fz0", "", "|- ( N e. NN0 <-> N e. ( 0 ... N ) )"),
        ("g10", "sylib", "g8 g9"),
        ("g11", "fzelp1", "", "|- ( N e. ( 0 ... N ) -> "
         "N e. ( 0 ... ( N + 1 ) ) )"),
        ("g12", "syl", "g10 g11"),
        ("g13", "fzofzp1", "", f"|- ( N e. ( 0 ..^ {L} ) -> "
         f"( N + 1 ) e. ( 0 ... {L} ) )"),
        ("g14", "syl", "g2 g13"),
        ("g15", "ccatswrd", "", f"|- ( ( {WV} /\\ ( N e. ( 0 ... ( N + 1 ) ) "
         f"/\\ ( N + 1 ) e. ( 0 ... {L} ) /\\ {L} e. ( 0 ... {L} ) ) ) -> "
         f"( ( W substr <. N , ( N + 1 ) >. ) ++ {TL} ) = "
         f"( W substr <. N , {L} >. ) )"),
        ("g16", "syl13anc", "g1 g12 g14 g6 g15"),
        ("g17", "swrds1", "", f"|- ( {PN2} -> "
         f"( W substr <. N , ( N + 1 ) >. ) = {SN} )"),
        ("g18", "oveq1d", "g17", f"|- ( {PN2} -> ( ( W substr <. N , "
         f"( N + 1 ) >. ) ++ {TL} ) = ( {SN} ++ {TL} ) )"),
        ("qed", "eqtr3d", "g18 g16"),
    ],
)

ALL = [
    cshwswrdpfx, cshwccatlen, cshwmullen, cshw11, cshweqneg, cshweq0,
    cshweqs1, cshw1repswb, cshwrepswb, pfxccats1, pfx1swrd, s1cctswrd,
]
