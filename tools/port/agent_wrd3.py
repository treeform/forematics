"""Words, third pass: reversal, repeated symbols, tails and group sums of
words with insertions, deletions and replacements (Mathlib's Data.List.Basic,
Data.List.Flatten and Algebra.BigOperators.Group.List.Basic)."""
AUTHOR = "opus"
LB = "Mathlib.Data.List.Basic"
LF = "Mathlib.Data.List.Flatten"
BL = "Mathlib.Algebra.BigOperators.Group.List.Basic"

HB = ("b", "|- B = ( Base ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")


def thm(label, lean, module, text, hyps, concl, steps, dv=None):
    """Packs one theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


L = "( # ` W )"
WV = "W e. Word V"
WB = "W e. Word B"
SS = '<" S ">'
RW = "( reverse ` W )"

# Reversal of a word followed by a symbol.
P1 = f"( {WV} /\\ S e. V )"
revccats1 = thm(
    "revccats1", "List.reverse__concat'", LB,
    "Reversing a word followed by one symbol puts the symbol in front of the "
    "reversed word.  Compare ~ revccat and ~ revs1 .",
    [],
    f"|- ( {P1} -> ( reverse ` ( W ++ {SS} ) ) = ( {SS} ++ {RW} ) )",
    [
        ("a1", "simpl", "", f"|- ( {P1} -> {WV} )"),
        ("a2", "simpr", "", f"|- ( {P1} -> S e. V )"),
        ("a3", "s1cl", "", f"|- ( S e. V -> {SS} e. Word V )"),
        ("a4", "syl", "a2 a3"),
        ("a5", "revccat", "", f"|- ( ( {WV} /\\ {SS} e. Word V ) -> "
         f"( reverse ` ( W ++ {SS} ) ) = ( ( reverse ` {SS} ) ++ {RW} ) )"),
        ("a6", "syl2anc", "a1 a4 a5"),
        ("a7", "revs1", "", f"|- ( reverse ` {SS} ) = {SS}"),
        ("a8", "oveq1i", "a7", f"|- ( ( reverse ` {SS} ) ++ {RW} ) = "
         f"( {SS} ++ {RW} )"),
        ("qed", "eqtrdi", "a6 a8"),
    ],
)

# Reversal of a symbol followed by a word.
revs1ccat = thm(
    "revs1ccat", "List.reverse__cons'", LB,
    "Reversing a symbol followed by a word puts the symbol after the "
    "reversed word.  Compare ~ revccats1 .",
    [],
    f"|- ( {P1} -> ( reverse ` ( {SS} ++ W ) ) = ( {RW} ++ {SS} ) )",
    [
        ("b1", "simpl", "", f"|- ( {P1} -> {WV} )"),
        ("b2", "simpr", "", f"|- ( {P1} -> S e. V )"),
        ("b3", "s1cl", "", f"|- ( S e. V -> {SS} e. Word V )"),
        ("b4", "syl", "b2 b3"),
        ("b5", "revccat", "", f"|- ( ( {SS} e. Word V /\\ {WV} ) -> "
         f"( reverse ` ( {SS} ++ W ) ) = ( {RW} ++ ( reverse ` {SS} ) ) )"),
        ("b6", "syl2anc", "b4 b1 b5"),
        ("b7", "revs1", "", f"|- ( reverse ` {SS} ) = {SS}"),
        ("b8", "oveq2i", "b7", f"|- ( {RW} ++ ( reverse ` {SS} ) ) = "
         f"( {RW} ++ {SS} )"),
        ("qed", "eqtrdi", "b6 b8"),
    ],
)

# A word followed by a symbol as a reversal.
RR = f"( reverse ` {RW} )"
ccats1rev = thm(
    "ccats1rev", "List.concat__eq__reverse__cons", LB,
    "A word followed by a symbol is the reversal of the symbol followed by "
    "the reversed word.  Compare ~ revs1ccat .",
    [],
    f"|- ( {P1} -> ( W ++ {SS} ) = ( reverse ` ( {SS} ++ {RW} ) ) )",
    [
        ("c1", "simpl", "", f"|- ( {P1} -> {WV} )"),
        ("c2", "simpr", "", f"|- ( {P1} -> S e. V )"),
        ("c3", "revcl", "", f"|- ( {WV} -> {RW} e. Word V )"),
        ("c4", "syl", "c1 c3"),
        ("c5", "revs1ccat", "", f"|- ( ( {RW} e. Word V /\\ S e. V ) -> "
         f"( reverse ` ( {SS} ++ {RW} ) ) = ( {RR} ++ {SS} ) )"),
        ("c6", "syl2anc", "c4 c2 c5"),
        ("c7", "revrev", "", f"|- ( {WV} -> {RR} = W )"),
        ("c8", "syl", "c1 c7"),
        ("c9", "oveq1d", "c8", f"|- ( {P1} -> ( {RR} ++ {SS} ) = "
         f"( W ++ {SS} ) )"),
        ("c10", "eqtrd", "c6 c9"),
        ("qed", "eqcomd", "c10"),
    ],
)

# Reversal is injective.
P2 = f"( {WV} /\\ U e. Word V )"
RU = "( reverse ` U )"
revinj = thm(
    "revinj", "List.reverse__injective", LB,
    "Reversal of words is injective.  Compare ~ revrev .",
    [],
    f"|- ( {P2} -> ( {RW} = {RU} -> W = U ) )",
    [
        ("d1", "simpl", "", f"|- ( {P2} -> {WV} )"),
        ("d2", "simpr", "", f"|- ( {P2} -> U e. Word V )"),
        ("d3", "revrev", "", f"|- ( {WV} -> {RR} = W )"),
        ("d4", "syl", "d1 d3"),
        ("d5", "revrev", "", f"|- ( U e. Word V -> ( reverse ` {RU} ) = U )"),
        ("d6", "syl", "d2 d5"),
        ("d7", "fveq2", "", f"|- ( {RW} = {RU} -> {RR} = "
         f"( reverse ` {RU} ) )"),
        ("d8", "eqeq12d", "d4 d6", f"|- ( {P2} -> ( {RR} = "
         f"( reverse ` {RU} ) <-> W = U ) )"),
        ("qed", "imbitrid", "d7 d8"),
    ],
)

# Reversal is a bijection of words.
FR = "( x e. Word V |-> ( reverse ` x ) )"
Q = "( T. /\\ ( x e. Word V /\\ y e. Word V ) )"
RX = "( reverse ` x )"
RY = "( reverse ` y )"
revf1o = thm(
    "revf1o", "List.reverse__bijective", LB,
    "Reversal is a bijection from the words over ` V ` onto themselves.  "
    "Compare ~ revinj and ~ revrev .",
    [],
    f"|- {FR} : Word V -1-1-onto-> Word V",
    [
        ("v1", "eqid", "", f"|- {FR} = {FR}"),
        ("v2", "revcl", "", f"|- ( x e. Word V -> {RX} e. Word V )"),
        ("v3", "adantl", "v2", f"|- ( ( T. /\\ x e. Word V ) -> "
         f"{RX} e. Word V )"),
        ("v4", "revcl", "", f"|- ( y e. Word V -> {RY} e. Word V )"),
        ("v5", "adantl", "v4", f"|- ( ( T. /\\ y e. Word V ) -> "
         f"{RY} e. Word V )"),
        ("v6", "simprl", "", f"|- ( {Q} -> x e. Word V )"),
        ("v7", "simprr", "", f"|- ( {Q} -> y e. Word V )"),
        ("v8", "revrev", "", f"|- ( y e. Word V -> ( reverse ` {RY} ) = y )"),
        ("v9", "syl", "v7 v8"),
        ("v10", "revrev", "", f"|- ( x e. Word V -> ( reverse ` {RX} ) = x )"),
        ("v11", "syl", "v6 v10"),
        ("v12", "fveq2", "", f"|- ( x = {RY} -> {RX} = "
         f"( reverse ` {RY} ) )"),
        ("v13", "eqeq2d", "v9", f"|- ( {Q} -> ( {RX} = ( reverse ` {RY} ) "
         f"<-> {RX} = y ) )"),
        ("v14", "imbitrid", "v12 v13"),
        ("v15", "eqcom", "", f"|- ( {RX} = y <-> y = {RX} )"),
        ("v16", "imbitrdi", "v14 v15"),
        ("v17", "fveq2", "", f"|- ( y = {RX} -> {RY} = "
         f"( reverse ` {RX} ) )"),
        ("v18", "eqeq2d", "v11", f"|- ( {Q} -> ( {RY} = ( reverse ` {RX} ) "
         f"<-> {RY} = x ) )"),
        ("v19", "imbitrid", "v17 v18"),
        ("v20", "eqcom", "", f"|- ( {RY} = x <-> x = {RY} )"),
        ("v21", "imbitrdi", "v19 v20"),
        ("v22", "impbid", "v16 v21"),
        ("v23", "f1ocnv2d", "v1 v3 v5 v22", f"|- ( T. -> ( {FR} : Word V "
         f"-1-1-onto-> Word V /\\ `' {FR} = ( y e. Word V |-> {RY} ) ) )"),
        ("v24", "simpld", "v23"),
        ("qed", "mptru", "v24"),
    ],
    dv=["$d x y V $."],
)

# Repeated symbols are equal only for equal symbols.
P3 = "( S e. V /\\ T e. V /\\ N e. NN )"
SN = "( S repeatS N )"
TN = "( T repeatS N )"
repsw11 = thm(
    "repsw11", "List.replicate__right__inj", LB,
    "Two words repeating a symbol the same positive number of times are "
    "equal iff the symbols are equal.  Compare ~ repswfsts .",
    [],
    f"|- ( {P3} -> ( {SN} = {TN} <-> S = T ) )",
    [
        ("e1", "simp1", "", f"|- ( {P3} -> S e. V )"),
        ("e2", "simp2", "", f"|- ( {P3} -> T e. V )"),
        ("e3", "simp3", "", f"|- ( {P3} -> N e. NN )"),
        ("e4", "fveq1", "", f"|- ( {SN} = {TN} -> ( {SN} ` 0 ) = "
         f"( {TN} ` 0 ) )"),
        ("e5", "repswfsts", "", f"|- ( ( S e. V /\\ N e. NN ) -> "
         f"( {SN} ` 0 ) = S )"),
        ("e6", "syl2anc", "e1 e3 e5"),
        ("e7", "repswfsts", "", f"|- ( ( T e. V /\\ N e. NN ) -> "
         f"( {TN} ` 0 ) = T )"),
        ("e8", "syl2anc", "e2 e3 e7"),
        ("e9", "eqeq12d", "e6 e8", f"|- ( {P3} -> ( ( {SN} ` 0 ) = "
         f"( {TN} ` 0 ) <-> S = T ) )"),
        ("e10", "imbitrid", "e4 e9"),
        ("e11", "oveq1", "", f"|- ( S = T -> {SN} = {TN} )"),
        ("e12", "a1i", "e11", f"|- ( {P3} -> ( S = T -> {SN} = {TN} ) )"),
        ("qed", "impbid", "e10 e12"),
    ],
)

# Repetitions of one symbol are equal only for equal lengths.
P4 = "( S e. V /\\ M e. NN0 /\\ N e. NN0 )"
SM = "( S repeatS M )"
repsw11len = thm(
    "repsw11len", "List.replicate__left__inj", LB,
    "Two words repeating the same symbol are equal iff they have the same "
    "length.  Compare ~ repswlen .",
    [],
    f"|- ( {P4} -> ( {SM} = {SN} <-> M = N ) )",
    [
        ("f1", "simp1", "", f"|- ( {P4} -> S e. V )"),
        ("f2", "simp2", "", f"|- ( {P4} -> M e. NN0 )"),
        ("f3", "simp3", "", f"|- ( {P4} -> N e. NN0 )"),
        ("f4", "fveq2", "", f"|- ( {SM} = {SN} -> ( # ` {SM} ) = "
         f"( # ` {SN} ) )"),
        ("f5", "repswlen", "", f"|- ( ( S e. V /\\ M e. NN0 ) -> "
         f"( # ` {SM} ) = M )"),
        ("f6", "syl2anc", "f1 f2 f5"),
        ("f7", "repswlen", "", f"|- ( ( S e. V /\\ N e. NN0 ) -> "
         f"( # ` {SN} ) = N )"),
        ("f8", "syl2anc", "f1 f3 f7"),
        ("f9", "eqeq12d", "f6 f8", f"|- ( {P4} -> ( ( # ` {SM} ) = "
         f"( # ` {SN} ) <-> M = N ) )"),
        ("f10", "imbitrid", "f4 f9"),
        ("f11", "oveq2", "", f"|- ( M = N -> {SM} = {SN} )"),
        ("f12", "a1i", "f11", f"|- ( {P4} -> ( M = N -> {SM} = {SN} ) )"),
        ("qed", "impbid", "f10 f12"),
    ],
)

# A word is a repetition of a symbol iff all its symbols equal it.
AL = f"A. i e. ( 0 ..^ {L} ) ( W ` i ) = S"
SL = f"( S repeatS {L} )"
wrdeqrepsw = thm(
    "wrdeqrepsw", "List.eq__replicate__length", LB,
    "A word is the repetition of ` S ` as often as its length iff all its "
    "symbols are ` S ` .  Compare ~ repsdf2 and ~ repswsymballbi .",
    [],
    f"|- ( {P1} -> ( W = {SL} <-> {AL} ) )",
    [
        ("g1", "simpl", "", f"|- ( {P1} -> {WV} )"),
        ("g2", "simpr", "", f"|- ( {P1} -> S e. V )"),
        ("g3", "lencl", "", f"|- ( {WV} -> {L} e. NN0 )"),
        ("g4", "syl", "g1 g3"),
        ("g5", "repsdf2", "", f"|- ( ( S e. V /\\ {L} e. NN0 ) -> ( W = {SL} "
         f"<-> ( {WV} /\\ {L} = {L} /\\ {AL} ) ) )"),
        ("g6", "syl2anc", "g2 g4 g5"),
        ("g7", "eqidd", "", f"|- ( {P1} -> {L} = {L} )"),
        ("g8", "jca", "g1 g7"),
        ("g9", "biantrurd", "g8", f"|- ( {P1} -> ( {AL} <-> ( ( {WV} /\\ "
         f"{L} = {L} ) /\\ {AL} ) ) )"),
        ("g10", "df-3an", "", f"|- ( ( {WV} /\\ {L} = {L} /\\ {AL} ) <-> "
         f"( ( {WV} /\\ {L} = {L} ) /\\ {AL} ) )"),
        ("g11", "bitr4di", "g9 g10"),
        ("qed", "bitr4d", "g6 g11"),
    ],
    dv=["$d i S $.", "$d i V $.", "$d i W $."],
)

# The tail of a word followed by a symbol.
P5 = f"( {WV} /\\ S e. V /\\ W =/= (/) )"
WS = f"( W ++ {SS} )"
L1 = f"( {L} + 1 )"
swrd1ccats1 = thm(
    "swrd1ccats1", "List.tail__append__singleton__of__ne__nil", LB,
    "The word without its first symbol, of a nonempty word followed by a "
    "symbol, is the word without its first symbol followed by the symbol.  "
    "Compare ~ pfxccatin12 .",
    [],
    f"|- ( {P5} -> ( {WS} substr <. 1 , ( # ` {WS} ) >. ) = "
    f"( ( W substr <. 1 , {L} >. ) ++ {SS} ) )",
    [
        ("h1", "simp1", "", f"|- ( {P5} -> {WV} )"),
        ("h2", "simp2", "", f"|- ( {P5} -> S e. V )"),
        ("h3", "simp3", "", f"|- ( {P5} -> W =/= (/) )"),
        ("h4", "s1cl", "", f"|- ( S e. V -> {SS} e. Word V )"),
        ("h5", "syl", "h2 h4"),
        ("h6", "lennncl", "", f"|- ( ( {WV} /\\ W =/= (/) ) -> {L} e. NN )"),
        ("h7", "syl2anc", "h1 h3 h6"),
        ("h8", "elnnuz", "", f"|- ( {L} e. NN <-> {L} e. ( ZZ>= ` 1 ) )"),
        ("h9", "sylib", "h7 h8"),
        ("h10", "eluzfz1", "", f"|- ( {L} e. ( ZZ>= ` 1 ) -> "
         f"1 e. ( 1 ... {L} ) )"),
        ("h11", "syl", "h9 h10"),
        ("h12", "fz1ssfz0", "", f"|- ( 1 ... {L} ) C_ ( 0 ... {L} )"),
        ("h13", "sseli", "h12", f"|- ( 1 e. ( 1 ... {L} ) -> "
         f"1 e. ( 0 ... {L} ) )"),
        ("h14", "syl", "h11 h13"),
        ("h15", "nnzd", "h7"),
        ("h16", "uzid", "", f"|- ( {L} e. ZZ -> {L} e. ( ZZ>= ` {L} ) )"),
        ("h17", "syl", "h15 h16"),
        ("h18", "peano2uz", "", f"|- ( {L} e. ( ZZ>= ` {L} ) -> "
         f"{L1} e. ( ZZ>= ` {L} ) )"),
        ("h19", "syl", "h17 h18"),
        ("h20", "eluzfz2", "", f"|- ( {L1} e. ( ZZ>= ` {L} ) -> "
         f"{L1} e. ( {L} ... {L1} ) )"),
        ("h21", "syl", "h19 h20"),
        ("h22", "s1len", "", f"|- ( # ` {SS} ) = 1"),
        ("h23", "oveq2i", "h22", f"|- ( {L} + ( # ` {SS} ) ) = {L1}"),
        ("h24", "oveq2i", "h23", f"|- ( {L} ... ( {L} + ( # ` {SS} ) ) ) = "
         f"( {L} ... {L1} )"),
        ("h25", "eleqtrrdi", "h21 h24"),
        ("h26", "eqid", "", f"|- {L} = {L}"),
        ("h27", "pfxccatin12", "h26", f"|- ( ( {WV} /\\ {SS} e. Word V ) -> "
         f"( ( 1 e. ( 0 ... {L} ) /\\ {L1} e. ( {L} ... ( {L} + "
         f"( # ` {SS} ) ) ) ) -> ( {WS} substr <. 1 , {L1} >. ) = "
         f"( ( W substr <. 1 , {L} >. ) ++ ( {SS} prefix ( {L1} - {L} ) ) "
         f") ) )"),
        ("h28", "syl2anc", "h1 h5 h27"),
        ("h29", "mp2and", "h14 h25 h28"),
        ("h30", "nncnd", "h7"),
        ("h31", "1cnd", "", f"|- ( {P5} -> 1 e. CC )"),
        ("h32", "pncan2d", "h30 h31", f"|- ( {P5} -> ( {L1} - {L} ) = 1 )"),
        ("h33", "oveq2d", "h32", f"|- ( {P5} -> ( {SS} prefix ( {L1} - {L} "
         f") ) = ( {SS} prefix 1 ) )"),
        ("h34", "pfxid", "", f"|- ( {SS} e. Word V -> ( {SS} prefix "
         f"( # ` {SS} ) ) = {SS} )"),
        ("h35", "syl", "h5 h34"),
        ("h36", "oveq2i", "h22", f"|- ( {SS} prefix ( # ` {SS} ) ) = "
         f"( {SS} prefix 1 )"),
        ("h37", "eqtr3di", "h35 h36"),
        ("h38", "eqtr4d", "h33 h37"),
        ("h39", "oveq2d", "h38", f"|- ( {P5} -> ( ( W substr <. 1 , {L} >. ) "
         f"++ ( {SS} prefix ( {L1} - {L} ) ) ) = ( ( W substr <. 1 , {L} >. "
         f") ++ {SS} ) )"),
        ("h40", "eqtrd", "h29 h39"),
        ("h41", "ccatws1len", "", f"|- ( {WV} -> ( # ` {WS} ) = {L1} )"),
        ("h42", "syl", "h1 h41"),
        ("h43", "opeq2d", "h42", f"|- ( {P5} -> <. 1 , ( # ` {WS} ) >. = "
         f"<. 1 , {L1} >. )"),
        ("h44", "oveq2d", "h43", f"|- ( {P5} -> ( {WS} substr <. 1 , "
         f"( # ` {WS} ) >. ) = ( {WS} substr <. 1 , {L1} >. ) )"),
        ("qed", "eqtrd", "h44 h40"),
    ],
)

# The last symbol of a prefix one symbol long.
P6 = f"( {WV} /\\ I e. ( 0 ..^ {L} ) )"
I1 = "( I + 1 )"
pfxp1swrd = thm(
    "pfxp1swrd", "List.drop__take__succ__eq__cons__getElem", LF,
    "The prefix of length ` ( I + 1 ) ` without its first ` I ` symbols is "
    "the singleton word of the symbol at ` I ` .  Compare ~ swrds1 .",
    [],
    f"|- ( {P6} -> ( ( W prefix {I1} ) substr <. I , {I1} >. ) = "
    f"<\" ( W ` I ) \"> )",
    [
        ("i1", "simpl", "", f"|- ( {P6} -> {WV} )"),
        ("i2", "simpr", "", f"|- ( {P6} -> I e. ( 0 ..^ {L} ) )"),
        ("i3", "fzofzp1", "", f"|- ( I e. ( 0 ..^ {L} ) -> "
         f"{I1} e. ( 0 ... {L} ) )"),
        ("i4", "syl", "i2 i3"),
        ("i5", "elfzonn0", "", f"|- ( I e. ( 0 ..^ {L} ) -> I e. NN0 )"),
        ("i6", "syl", "i2 i5"),
        ("i7", "fzonn0p1", "", f"|- ( I e. NN0 -> I e. ( 0 ..^ {I1} ) )"),
        ("i8", "syl", "i6 i7"),
        ("i9", "elfzofz", "", f"|- ( I e. ( 0 ..^ {I1} ) -> "
         f"I e. ( 0 ... {I1} ) )"),
        ("i10", "syl", "i8 i9"),
        ("i11", "nn0zd", "i6"),
        ("i12", "uzid", "", "|- ( I e. ZZ -> I e. ( ZZ>= ` I ) )"),
        ("i13", "syl", "i11 i12"),
        ("i14", "peano2uz", "", f"|- ( I e. ( ZZ>= ` I ) -> "
         f"{I1} e. ( ZZ>= ` I ) )"),
        ("i15", "syl", "i13 i14"),
        ("i16", "eluzfz2", "", f"|- ( {I1} e. ( ZZ>= ` I ) -> "
         f"{I1} e. ( I ... {I1} ) )"),
        ("i17", "syl", "i15 i16"),
        ("i18", "swrdpfx", "", f"|- ( ( {WV} /\\ {I1} e. ( 0 ... {L} ) ) -> "
         f"( ( I e. ( 0 ... {I1} ) /\\ {I1} e. ( I ... {I1} ) ) -> "
         f"( ( W prefix {I1} ) substr <. I , {I1} >. ) = "
         f"( W substr <. I , {I1} >. ) ) )"),
        ("i19", "syl2anc", "i1 i4 i18"),
        ("i20", "mp2and", "i10 i17 i19"),
        ("i21", "swrds1", "", f"|- ( {P6} -> ( W substr <. I , {I1} >. ) = "
         f"<\" ( W ` I ) \"> )"),
        ("qed", "eqtrd", "i20 i21"),
    ],
)

# A word with nonzero sum is nonempty.
P7 = f"( {WB} /\\ ( G gsum W ) =/= .0. )"
gsumwn0len = thm(
    "gsumwn0len", "List.length__pos__of__prod__ne__one", BL,
    "A word whose sum is not zero has positive length.  Compare ~ gsum0 .",
    [HZ],
    f"|- ( {P7} -> {L} e. NN )",
    [
        ("j1", "simpl", "", f"|- ( {P7} -> {WB} )"),
        ("j2", "simpr", "", f"|- ( {P7} -> ( G gsum W ) =/= .0. )"),
        ("j3", "gsum0", "z", "|- ( G gsum (/) ) = .0."),
        ("j4", "oveq2", "", "|- ( W = (/) -> ( G gsum W ) = "
         "( G gsum (/) ) )"),
        ("j5", "eqtrdi", "j4 j3"),
        ("j6", "necon3i", "j5"),
        ("j7", "syl", "j2 j6"),
        ("j8", "lennncl", "", f"|- ( ( {WB} /\\ W =/= (/) ) -> {L} e. NN )"),
        ("qed", "syl2anc", "j1 j7 j8"),
    ],
)

# The first symbol plus the sum of the rest.
P8 = f"( G e. Mnd /\\ {WB} /\\ W =/= (/) )"
W0 = "( W ` 0 )"
TL = f"( W substr <. 1 , {L} >. )"
gsumfstswrd = thm(
    "gsumfstswrd", "List.headI__mul__tail__prod__of__ne__nil", BL,
    "The sum of a nonempty word is its first symbol plus the sum of the "
    "rest.  Compare ~ wrdeqs1cat and ~ gsumccat .",
    [HB, HP],
    f"|- ( {P8} -> ( {W0} .+ ( G gsum {TL} ) ) = ( G gsum W ) )",
    [
        ("k1", "simp1", "", f"|- ( {P8} -> G e. Mnd )"),
        ("k2", "simp2", "", f"|- ( {P8} -> {WB} )"),
        ("k3", "simp3", "", f"|- ( {P8} -> W =/= (/) )"),
        ("k4", "wrdeqs1cat", "", f"|- ( ( {WB} /\\ W =/= (/) ) -> W = "
         f"( <\" {W0} \"> ++ {TL} ) )"),
        ("k5", "syl2anc", "k2 k3 k4"),
        ("k6", "oveq2d", "k5", f"|- ( {P8} -> ( G gsum W ) = ( G gsum "
         f"( <\" {W0} \"> ++ {TL} ) ) )"),
        ("k7", "lennncl", "", f"|- ( ( {WB} /\\ W =/= (/) ) -> {L} e. NN )"),
        ("k8", "syl2anc", "k2 k3 k7"),
        ("k9", "lbfzo0", "", f"|- ( 0 e. ( 0 ..^ {L} ) <-> {L} e. NN )"),
        ("k10", "sylibr", "k8 k9"),
        ("k11", "wrdsymbcl", "", f"|- ( ( {WB} /\\ 0 e. ( 0 ..^ {L} ) ) -> "
         f"{W0} e. B )"),
        ("k12", "syl2anc", "k2 k10 k11"),
        ("k13", "s1cl", "", f"|- ( {W0} e. B -> <\" {W0} \"> e. Word B )"),
        ("k14", "syl", "k12 k13"),
        ("k15", "swrdcl", "", f"|- ( {WB} -> {TL} e. Word B )"),
        ("k16", "syl", "k2 k15"),
        ("k17", "gsumccat", "b p", f"|- ( ( G e. Mnd /\\ <\" {W0} \"> e. Word "
         f"B /\\ {TL} e. Word B ) -> ( G gsum ( <\" {W0} \"> ++ {TL} ) ) = "
         f"( ( G gsum <\" {W0} \"> ) .+ ( G gsum {TL} ) ) )"),
        ("k18", "syl3anc", "k1 k14 k16 k17"),
        ("k19", "gsumws1", "b", f"|- ( {W0} e. B -> ( G gsum <\" {W0} \"> ) "
         f"= {W0} )"),
        ("k20", "syl", "k12 k19"),
        ("k21", "oveq1d", "k20", f"|- ( {P8} -> ( ( G gsum <\" {W0} \"> ) .+ "
         f"( G gsum {TL} ) ) = ( {W0} .+ ( G gsum {TL} ) ) )"),
        ("k22", "3eqtrd", "k6 k18 k21"),
        ("qed", "eqcomd", "k22"),
    ],
)

# Sum after inserting a symbol, in a commutative monoid.
P9 = f"( G e. CMnd /\\ {WB} /\\ ( I e. ( 0 ... {L} ) /\\ X e. B ) )"
SX = '<" X ">'
PI = "( W prefix I )"
SI = f"( W substr <. I , {L} >. )"
GP = f"( G gsum {PI} )"
GS = f"( G gsum {SI} )"
SPI = f"( W splice <. I , I , {SX} >. )"
gsumsplins = thm(
    "gsumsplins", "List.CommMonoid.prod__insertIdx", BL,
    "In a commutative monoid, inserting a symbol into a word adds it to the "
    "sum.  Compare ~ gsumspl and ~ gsumccatsn .",
    [HB, HP],
    f"|- ( {P9} -> ( G gsum {SPI} ) = ( X .+ ( G gsum W ) ) )",
    [
        ("l1", "simp1", "", f"|- ( {P9} -> G e. CMnd )"),
        ("l2", "cmnmnd", "", "|- ( G e. CMnd -> G e. Mnd )"),
        ("l3", "syl", "l1 l2"),
        ("l4", "simp2", "", f"|- ( {P9} -> {WB} )"),
        ("l5", "simp3l", "", f"|- ( {P9} -> I e. ( 0 ... {L} ) )"),
        ("l6", "simp3r", "", f"|- ( {P9} -> X e. B )"),
        ("l7", "s1cl", "", f"|- ( X e. B -> {SX} e. Word B )"),
        ("l8", "syl", "l6 l7"),
        ("l9", "3jca", "l5 l5 l8"),
        ("l10", "splval", "", f"|- ( ( {WB} /\\ ( I e. ( 0 ... {L} ) /\\ "
         f"I e. ( 0 ... {L} ) /\\ {SX} e. Word B ) ) -> {SPI} = "
         f"( ( {PI} ++ {SX} ) ++ {SI} ) )"),
        ("l11", "syl2anc", "l4 l9 l10"),
        ("l12", "oveq2d", "l11", f"|- ( {P9} -> ( G gsum {SPI} ) = "
         f"( G gsum ( ( {PI} ++ {SX} ) ++ {SI} ) ) )"),
        ("l13", "pfxcl", "", f"|- ( {WB} -> {PI} e. Word B )"),
        ("l14", "syl", "l4 l13"),
        ("l15", "swrdcl", "", f"|- ( {WB} -> {SI} e. Word B )"),
        ("l16", "syl", "l4 l15"),
        ("l17", "ccatws1cl", "", f"|- ( ( {PI} e. Word B /\\ X e. B ) -> "
         f"( {PI} ++ {SX} ) e. Word B )"),
        ("l18", "syl2anc", "l14 l6 l17"),
        ("l19", "gsumccat", "b p", f"|- ( ( G e. Mnd /\\ ( {PI} ++ {SX} ) e. "
         f"Word B /\\ {SI} e. Word B ) -> ( G gsum ( ( {PI} ++ {SX} ) ++ {SI} "
         f") ) = ( ( G gsum ( {PI} ++ {SX} ) ) .+ {GS} ) )"),
        ("l20", "syl3anc", "l3 l18 l16 l19"),
        ("l21", "gsumccatsn", "b p", f"|- ( ( G e. Mnd /\\ {PI} e. Word B /\\ "
         f"X e. B ) -> ( G gsum ( {PI} ++ {SX} ) ) = ( {GP} .+ X ) )"),
        ("l22", "syl3anc", "l3 l14 l6 l21"),
        ("l23", "oveq1d", "l22", f"|- ( {P9} -> ( ( G gsum ( {PI} ++ {SX} ) ) "
         f".+ {GS} ) = ( ( {GP} .+ X ) .+ {GS} ) )"),
        ("l24", "3eqtrd", "l12 l20 l23"),
        ("l25", "gsumwcl", "b", f"|- ( ( G e. Mnd /\\ {PI} e. Word B ) -> "
         f"{GP} e. B )"),
        ("l26", "syl2anc", "l3 l14 l25"),
        ("l27", "gsumwcl", "b", f"|- ( ( G e. Mnd /\\ {SI} e. Word B ) -> "
         f"{GS} e. B )"),
        ("l28", "syl2anc", "l3 l16 l27"),
        ("l29", "cmn32", "b p", f"|- ( ( G e. CMnd /\\ ( {GP} e. B /\\ X e. B "
         f"/\\ {GS} e. B ) ) -> ( ( {GP} .+ X ) .+ {GS} ) = ( ( {GP} .+ {GS} ) "
         f".+ X ) )"),
        ("l30", "syl13anc", "l1 l26 l6 l28 l29"),
        ("l31", "gsumpfxswrd", "b p", f"|- ( ( G e. Mnd /\\ {WB} /\\ "
         f"I e. ( 0 ... {L} ) ) -> ( {GP} .+ {GS} ) = ( G gsum W ) )"),
        ("l32", "syl3anc", "l3 l4 l5 l31"),
        ("l33", "oveq1d", "l32", f"|- ( {P9} -> ( ( {GP} .+ {GS} ) .+ X ) = "
         f"( ( G gsum W ) .+ X ) )"),
        ("l34", "gsumwcl", "b", f"|- ( ( G e. Mnd /\\ {WB} ) -> "
         f"( G gsum W ) e. B )"),
        ("l35", "syl2anc", "l3 l4 l34"),
        ("l36", "cmncom", "b p", f"|- ( ( G e. CMnd /\\ ( G gsum W ) e. B /\\ "
         f"X e. B ) -> ( ( G gsum W ) .+ X ) = ( X .+ ( G gsum W ) ) )"),
        ("l37", "syl3anc", "l1 l35 l6 l36"),
        ("l38", "3eqtrd", "l24 l30 l33"),
        ("qed", "eqtrd", "l38 l37"),
    ],
)

# A symbol plus the sum after deleting it, in a commutative monoid.
P10 = f"( G e. CMnd /\\ {WB} /\\ I e. ( 0 ..^ {L} ) )"
S1 = f"( W substr <. {I1} , {L} >. )"
G1 = f"( G gsum {S1} )"
WI = "( W ` I )"
SPE = f"( W splice <. I , {I1} , (/) >. )"
gsumsplers = thm(
    "gsumsplers", "List.CommMonoid.mul__prod__eraseIdx", BL,
    "In a commutative monoid, a symbol of a word plus the sum of the word "
    "with that symbol deleted is the sum of the word.  Compare "
    "~ gsumsplins .",
    [HB, HP],
    f"|- ( {P10} -> ( {WI} .+ ( G gsum {SPE} ) ) = ( G gsum W ) )",
    [
        ("m1", "simp1", "", f"|- ( {P10} -> G e. CMnd )"),
        ("m2", "cmnmnd", "", "|- ( G e. CMnd -> G e. Mnd )"),
        ("m3", "syl", "m1 m2"),
        ("m4", "simp2", "", f"|- ( {P10} -> {WB} )"),
        ("m5", "simp3", "", f"|- ( {P10} -> I e. ( 0 ..^ {L} ) )"),
        ("m6", "elfzofz", "", f"|- ( I e. ( 0 ..^ {L} ) -> "
         f"I e. ( 0 ... {L} ) )"),
        ("m7", "syl", "m5 m6"),
        ("m8", "fzofzp1", "", f"|- ( I e. ( 0 ..^ {L} ) -> "
         f"{I1} e. ( 0 ... {L} ) )"),
        ("m9", "syl", "m5 m8"),
        ("m10", "wrd0", "", "|- (/) e. Word B"),
        ("m11", "a1i", "m10", f"|- ( {P10} -> (/) e. Word B )"),
        ("m12", "3jca", "m7 m9 m11"),
        ("m13", "splval", "", f"|- ( ( {WB} /\\ ( I e. ( 0 ... {L} ) /\\ "
         f"{I1} e. ( 0 ... {L} ) /\\ (/) e. Word B ) ) -> {SPE} = "
         f"( ( {PI} ++ (/) ) ++ {S1} ) )"),
        ("m14", "syl2anc", "m4 m12 m13"),
        ("m15", "pfxcl", "", f"|- ( {WB} -> {PI} e. Word B )"),
        ("m16", "syl", "m4 m15"),
        ("m17", "ccatrid", "", f"|- ( {PI} e. Word B -> ( {PI} ++ (/) ) = "
         f"{PI} )"),
        ("m18", "syl", "m16 m17"),
        ("m19", "oveq1d", "m18", f"|- ( {P10} -> ( ( {PI} ++ (/) ) ++ {S1} ) "
         f"= ( {PI} ++ {S1} ) )"),
        ("m20", "eqtrd", "m14 m19"),
        ("m21", "oveq2d", "m20", f"|- ( {P10} -> ( G gsum {SPE} ) = "
         f"( G gsum ( {PI} ++ {S1} ) ) )"),
        ("m22", "swrdcl", "", f"|- ( {WB} -> {S1} e. Word B )"),
        ("m23", "syl", "m4 m22"),
        ("m24", "gsumccat", "b p", f"|- ( ( G e. Mnd /\\ {PI} e. Word B /\\ "
         f"{S1} e. Word B ) -> ( G gsum ( {PI} ++ {S1} ) ) = "
         f"( {GP} .+ {G1} ) )"),
        ("m25", "syl3anc", "m3 m16 m23 m24"),
        ("m26", "eqtrd", "m21 m25"),
        ("m27", "oveq2d", "m26", f"|- ( {P10} -> ( {WI} .+ ( G gsum {SPE} ) "
         f") = ( {WI} .+ ( {GP} .+ {G1} ) ) )"),
        ("m28", "wrdsymbcl", "", f"|- ( ( {WB} /\\ I e. ( 0 ..^ {L} ) ) -> "
         f"{WI} e. B )"),
        ("m29", "syl2anc", "m4 m5 m28"),
        ("m30", "gsumwcl", "b", f"|- ( ( G e. Mnd /\\ {PI} e. Word B ) -> "
         f"{GP} e. B )"),
        ("m31", "syl2anc", "m3 m16 m30"),
        ("m32", "gsumwcl", "b", f"|- ( ( G e. Mnd /\\ {S1} e. Word B ) -> "
         f"{G1} e. B )"),
        ("m33", "syl2anc", "m3 m23 m32"),
        ("m34", "cmn32", "b p", f"|- ( ( G e. CMnd /\\ ( {GP} e. B /\\ "
         f"{WI} e. B /\\ {G1} e. B ) ) -> ( ( {GP} .+ {WI} ) .+ {G1} ) = "
         f"( ( {GP} .+ {G1} ) .+ {WI} ) )"),
        ("m35", "syl13anc", "m1 m31 m29 m33 m34"),
        ("m36", "mndcl", "b p", f"|- ( ( G e. Mnd /\\ {GP} e. B /\\ "
         f"{G1} e. B ) -> ( {GP} .+ {G1} ) e. B )"),
        ("m37", "syl3anc", "m3 m31 m33 m36"),
        ("m38", "cmncom", "b p", f"|- ( ( G e. CMnd /\\ ( {GP} .+ {G1} ) e. B "
         f"/\\ {WI} e. B ) -> ( ( {GP} .+ {G1} ) .+ {WI} ) = "
         f"( {WI} .+ ( {GP} .+ {G1} ) ) )"),
        ("m39", "syl3anc", "m1 m37 m29 m38"),
        ("m40", "eqtrd", "m35 m39"),
        ("m41", "gsumpfxp1", "b p", f"|- ( ( G e. Mnd /\\ {WB} /\\ "
         f"I e. ( 0 ..^ {L} ) ) -> ( G gsum ( W prefix {I1} ) ) = "
         f"( {GP} .+ {WI} ) )"),
        ("m42", "syl3anc", "m3 m4 m5 m41"),
        ("m43", "oveq1d", "m42", f"|- ( {P10} -> ( ( G gsum ( W prefix {I1} "
         f") ) .+ {G1} ) = ( ( {GP} .+ {WI} ) .+ {G1} ) )"),
        ("m44", "gsumpfxswrd", "b p", f"|- ( ( G e. Mnd /\\ {WB} /\\ "
         f"{I1} e. ( 0 ... {L} ) ) -> ( ( G gsum ( W prefix {I1} ) ) .+ "
         f"{G1} ) = ( G gsum W ) )"),
        ("m45", "syl3anc", "m3 m4 m9 m44"),
        ("m46", "eqtr3d", "m43 m45"),
        ("m47", "eqtr3d", "m40 m46"),
        ("qed", "eqtrd", "m27 m47"),
    ],
)

# Sum after replacing a symbol.
P11 = f"( G e. Mnd /\\ {WB} /\\ ( I e. ( 0 ..^ {L} ) /\\ X e. B ) )"
SPS = f"( W splice <. I , {I1} , {SX} >. )"
gsumsplset = thm(
    "gsumsplset", "List.prod__set", BL,
    "The sum of a word with the symbol at ` I ` replaced by ` X ` is the sum "
    "of the prefix of length ` I ` , plus ` X ` , plus the sum of the rest "
    "after ` I ` .  Compare ~ gsumspl .",
    [HB, HP],
    f"|- ( {P11} -> ( G gsum {SPS} ) = ( ( {GP} .+ X ) .+ {G1} ) )",
    [
        ("n1", "simp1", "", f"|- ( {P11} -> G e. Mnd )"),
        ("n2", "simp2", "", f"|- ( {P11} -> {WB} )"),
        ("n3", "simp3l", "", f"|- ( {P11} -> I e. ( 0 ..^ {L} ) )"),
        ("n4", "simp3r", "", f"|- ( {P11} -> X e. B )"),
        ("n5", "elfzofz", "", f"|- ( I e. ( 0 ..^ {L} ) -> "
         f"I e. ( 0 ... {L} ) )"),
        ("n6", "syl", "n3 n5"),
        ("n7", "fzofzp1", "", f"|- ( I e. ( 0 ..^ {L} ) -> "
         f"{I1} e. ( 0 ... {L} ) )"),
        ("n8", "syl", "n3 n7"),
        ("n9", "s1cl", "", f"|- ( X e. B -> {SX} e. Word B )"),
        ("n10", "syl", "n4 n9"),
        ("n11", "3jca", "n6 n8 n10"),
        ("n12", "splval", "", f"|- ( ( {WB} /\\ ( I e. ( 0 ... {L} ) /\\ "
         f"{I1} e. ( 0 ... {L} ) /\\ {SX} e. Word B ) ) -> {SPS} = "
         f"( ( {PI} ++ {SX} ) ++ {S1} ) )"),
        ("n13", "syl2anc", "n2 n11 n12"),
        ("n14", "oveq2d", "n13", f"|- ( {P11} -> ( G gsum {SPS} ) = "
         f"( G gsum ( ( {PI} ++ {SX} ) ++ {S1} ) ) )"),
        ("n15", "pfxcl", "", f"|- ( {WB} -> {PI} e. Word B )"),
        ("n16", "syl", "n2 n15"),
        ("n17", "swrdcl", "", f"|- ( {WB} -> {S1} e. Word B )"),
        ("n18", "syl", "n2 n17"),
        ("n19", "ccatws1cl", "", f"|- ( ( {PI} e. Word B /\\ X e. B ) -> "
         f"( {PI} ++ {SX} ) e. Word B )"),
        ("n20", "syl2anc", "n16 n4 n19"),
        ("n21", "gsumccat", "b p", f"|- ( ( G e. Mnd /\\ ( {PI} ++ {SX} ) e. "
         f"Word B /\\ {S1} e. Word B ) -> ( G gsum ( ( {PI} ++ {SX} ) ++ {S1} "
         f") ) = ( ( G gsum ( {PI} ++ {SX} ) ) .+ {G1} ) )"),
        ("n22", "syl3anc", "n1 n20 n18 n21"),
        ("n23", "gsumccatsn", "b p", f"|- ( ( G e. Mnd /\\ {PI} e. Word B /\\ "
         f"X e. B ) -> ( G gsum ( {PI} ++ {SX} ) ) = ( {GP} .+ X ) )"),
        ("n24", "syl3anc", "n1 n16 n4 n23"),
        ("n25", "oveq1d", "n24", f"|- ( {P11} -> ( ( G gsum ( {PI} ++ {SX} ) "
         f") .+ {G1} ) = ( ( {GP} .+ X ) .+ {G1} ) )"),
        ("qed", "3eqtrd", "n14 n22 n25"),
    ],
)

# An element commuting with every symbol commutes with the sum.
P12 = f"( G e. Mnd /\\ {WB} /\\ Y e. B )"
WIi = "( W ` i )"
AR = f"A. i e. ( 0 ..^ {L} ) ( Y .+ {WIi} ) = ( {WIi} .+ Y )"
AQ = f"A. i e. ( 0 ..^ {L} ) ( {WIi} .+ Y ) = ( Y .+ {WIi} )"
C = f"( {P12} /\\ {AR} )"
D = f"( {P12} /\\ i e. ( 0 ..^ {L} ) )"
ZY = "( ( Cntz ` G ) ` { Y } )"
GW = "( G gsum W )"
DV = ["$d i B $.", "$d i G $.", "$d i W $.", "$d i Y $.", "$d i .+ $."]
gsumwcomr = thm(
    "gsumwcomr", "Commute.list__prod__right", BL,
    "An element that commutes with every symbol of a word commutes with the "
    "sum of the word.  Compare ~ cntzsubm and ~ gsumwsubmcl .",
    [HB, HP],
    f"|- ( {P12} -> ( {AR} -> ( Y .+ {GW} ) = ( {GW} .+ Y ) ) )",
    [
        ("o0", "eqid", "", "|- ( Cntz ` G ) = ( Cntz ` G )"),
        ("o1", "simpl2", "", f"|- ( {D} -> {WB} )"),
        ("o2", "simpl3", "", f"|- ( {D} -> Y e. B )"),
        ("o3", "simpr", "", f"|- ( {D} -> i e. ( 0 ..^ {L} ) )"),
        ("o4", "wrdsymbcl", "", f"|- ( ( {WB} /\\ i e. ( 0 ..^ {L} ) ) -> "
         f"{WIi} e. B )"),
        ("o5", "syl2anc", "o1 o3 o4"),
        ("o6", "elcntzsn", "b p o0", f"|- ( Y e. B -> ( {WIi} e. {ZY} <-> "
         f"( {WIi} e. B /\\ ( {WIi} .+ Y ) = ( Y .+ {WIi} ) ) ) )"),
        ("o7", "syl", "o2 o6"),
        ("o8", "biantrurd", "o5", f"|- ( {D} -> ( ( {WIi} .+ Y ) = "
         f"( Y .+ {WIi} ) <-> ( {WIi} e. B /\\ ( {WIi} .+ Y ) = "
         f"( Y .+ {WIi} ) ) ) )"),
        ("o9", "bitr4d", "o7 o8"),
        ("o10", "eqcom", "", f"|- ( ( {WIi} .+ Y ) = ( Y .+ {WIi} ) <-> "
         f"( Y .+ {WIi} ) = ( {WIi} .+ Y ) )"),
        ("o11", "bitrdi", "o9 o10"),
        ("o12", "biimprd", "o11"),
        ("o13", "ralimdva", "o12", f"|- ( {P12} -> ( {AR} -> "
         f"A. i e. ( 0 ..^ {L} ) {WIi} e. {ZY} ) )"),
        ("o14", "imp", "o13"),
        ("o4a", "simpl1", "", f"|- ( {C} -> G e. Mnd )"),
        ("o5a", "simpl2", "", f"|- ( {C} -> {WB} )"),
        ("o6a", "simpl3", "", f"|- ( {C} -> Y e. B )"),
        ("o17", "wrdfn", "", f"|- ( {WB} -> W Fn ( 0 ..^ {L} ) )"),
        ("o18", "syl", "o5a o17"),
        ("o19", "ffnfv", "", f"|- ( W : ( 0 ..^ {L} ) --> {ZY} <-> "
         f"( W Fn ( 0 ..^ {L} ) /\\ A. i e. ( 0 ..^ {L} ) {WIi} e. {ZY} ) )"),
        ("o20", "a1i", "o19", f"|- ( {C} -> ( W : ( 0 ..^ {L} ) --> {ZY} "
         f"<-> ( W Fn ( 0 ..^ {L} ) /\\ A. i e. ( 0 ..^ {L} ) "
         f"{WIi} e. {ZY} ) ) )"),
        ("o21", "mpbir2and", "o18 o14 o20"),
        ("o22", "iswrdi", "", f"|- ( W : ( 0 ..^ {L} ) --> {ZY} -> "
         f"W e. Word {ZY} )"),
        ("o23", "syl", "o21 o22"),
        ("o24", "snssd", "o6a", f"|- ( {C} -> {{ Y }} C_ B )"),
        ("o25", "cntzsubm", "b o0", f"|- ( ( G e. Mnd /\\ {{ Y }} C_ B ) -> "
         f"{ZY} e. ( SubMnd ` G ) )"),
        ("o26", "syl2anc", "o4a o24 o25"),
        ("o27", "gsumwsubmcl", "", f"|- ( ( {ZY} e. ( SubMnd ` G ) /\\ "
         f"W e. Word {ZY} ) -> {GW} e. {ZY} )"),
        ("o28", "syl2anc", "o26 o23 o27"),
        ("o29", "elcntzsn", "b p o0", f"|- ( Y e. B -> ( {GW} e. {ZY} <-> "
         f"( {GW} e. B /\\ ( {GW} .+ Y ) = ( Y .+ {GW} ) ) ) )"),
        ("o30", "syl", "o6a o29"),
        ("o31", "mpbid", "o28 o30"),
        ("o32", "simprd", "o31"),
        ("o33", "eqcomd", "o32"),
        ("qed", "ex", "o33"),
    ],
    dv=DV,
)

# An element commuting with every symbol, on the other side.
gsumwcoml = thm(
    "gsumwcoml", "Commute.list__prod__left", BL,
    "If every symbol of a word commutes with an element, so does the sum of "
    "the word.  Compare ~ gsumwcomr .",
    [HB, HP],
    f"|- ( {P12} -> ( {AQ} -> ( {GW} .+ Y ) = ( Y .+ {GW} ) ) )",
    [
        ("q1", "gsumwcomr", "b p", f"|- ( {P12} -> ( {AR} -> "
         f"( Y .+ {GW} ) = ( {GW} .+ Y ) ) )"),
        ("q2", "eqcom", "", f"|- ( ( {WIi} .+ Y ) = ( Y .+ {WIi} ) <-> "
         f"( Y .+ {WIi} ) = ( {WIi} .+ Y ) )"),
        ("q3", "ralbii", "q2", f"|- ( {AQ} <-> {AR} )"),
        ("q4", "eqcom", "", f"|- ( ( {GW} .+ Y ) = ( Y .+ {GW} ) <-> "
         f"( Y .+ {GW} ) = ( {GW} .+ Y ) )"),
        ("qed", "3imtr4g", "q1 q3 q4"),
    ],
    dv=DV,
)

ALL = [
    revccats1, revs1ccat, ccats1rev, revinj, revf1o, repsw11, repsw11len,
    wrdeqrepsw, swrd1ccats1, pfxp1swrd, gsumwn0len, gsumfstswrd, gsumsplins,
    gsumsplers, gsumsplset, gsumwcomr, gsumwcoml,
]
