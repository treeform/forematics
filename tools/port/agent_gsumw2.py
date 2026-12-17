"""Group sums of words in groups: reversal, suffixes and prefixes
(Mathlib's Algebra.BigOperators.Group.List.Basic)."""
AUTHOR = "opus"
BL = "Mathlib.Algebra.BigOperators.Group.List.Basic"

HB = ("b", "|- B = ( Base ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HI = ("i", "|- I = ( invg ` G )")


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
WB = "W e. Word B"

# Sum of a reversed word.
P1 = f"( G e. Grp /\\ {WB} )"
IW = "( I o. W )"
gsumrevinv = thm(
    "gsumrevinv", "List.prod__reverse__noncomm", BL,
    "In a group, the sum of a reversed word is the inverse of the sum of the "
    "word of inverses.  Compare ~ gsumwinv and ~ gsumwrev .",
    [HB, HI],
    f"|- ( {P1} -> ( G gsum ( reverse ` W ) ) = "
    f"( I ` ( G gsum {IW} ) ) )",
    [
        ("g1", "simpl", "", f"|- ( {P1} -> G e. Grp )"),
        ("g2", "simpr", "", f"|- ( {P1} -> {WB} )"),
        ("g3", "grpinvf", "b i", "|- ( G e. Grp -> I : B --> B )"),
        ("g4", "syl", "g1 g3"),
        ("g5", "wrdco", "", f"|- ( ( {WB} /\\ I : B --> B ) -> "
         f"{IW} e. Word B )"),
        ("g6", "syl2anc", "g2 g4 g5"),
        ("g7", "gsumwinv", "b i", f"|- ( ( G e. Grp /\\ {IW} e. Word B ) -> "
         f"( I ` ( G gsum {IW} ) ) = "
         f"( G gsum ( reverse ` ( I o. {IW} ) ) ) )"),
        ("g8", "syl2anc", "g1 g6 g7"),
        ("g9", "grpinvf1o", "b i g1", f"|- ( {P1} -> I : B -1-1-onto-> B )"),
        ("g10", "f1ococnv1", "", "|- ( I : B -1-1-onto-> B -> "
         "( `' I o. I ) = ( _I |` B ) )"),
        ("g11", "syl", "g9 g10"),
        ("g12", "grpinvcnv", "b i", "|- ( G e. Grp -> `' I = I )"),
        ("g13", "syl", "g1 g12"),
        ("g14", "coeq1d", "g13", f"|- ( {P1} -> ( `' I o. I ) = "
         "( I o. I ) )"),
        ("g15", "eqtr3d", "g14 g11"),
        ("g16", "coeq1d", "g15", f"|- ( {P1} -> ( ( I o. I ) o. W ) = "
         "( ( _I |` B ) o. W ) )"),
        ("g17", "wrdf", "", f"|- ( {WB} -> W : ( 0 ..^ {L} ) --> B )"),
        ("g18", "syl", "g2 g17"),
        ("g19", "fcoi2", "", f"|- ( W : ( 0 ..^ {L} ) --> B -> "
         "( ( _I |` B ) o. W ) = W )"),
        ("g20", "syl", "g18 g19"),
        ("g21", "eqtrd", "g16 g20"),
        ("g22", "coass", "", f"|- ( ( I o. I ) o. W ) = ( I o. {IW} )"),
        ("g23", "a1i", "g22", f"|- ( {P1} -> ( ( I o. I ) o. W ) = "
         f"( I o. {IW} ) )"),
        ("g24", "eqtr3d", "g23 g21"),
        ("g25", "fveq2d", "g24", f"|- ( {P1} -> ( reverse ` ( I o. {IW} ) )"
         " = ( reverse ` W ) )"),
        ("g26", "oveq2d", "g25", f"|- ( {P1} -> ( G gsum ( reverse ` "
         f"( I o. {IW} ) ) ) = ( G gsum ( reverse ` W ) ) )"),
        ("g27", "eqtrd", "g8 g26"),
        ("qed", "eqcomd", "g27"),
    ],
)

# Sum of a suffix starting one symbol later.
P2 = f"( G e. Grp /\\ {WB} /\\ N e. ( 0 ..^ {L} ) )"
X = "( W ` N )"
T = f"( W substr <. ( N + 1 ) , {L} >. )"
S = f"( W substr <. N , {L} >. )"
ST = f"( G gsum {T} )"
SS = f"( G gsum {S} )"
SX = f"( G gsum <\" {X} \"> )"
gsumswrdp1 = thm(
    "gsumswrdp1", "List.prod__drop__succ", BL,
    "In a group, the sum of the suffix of a word starting after position "
    "` N ` is the inverse of the symbol at ` N ` plus the sum of the suffix "
    "starting at ` N ` .  Compare ~ gsumpfxp1 and ~ s1cctswrd .",
    [HB, HP, HI],
    f"|- ( {P2} -> {ST} = ( ( I ` {X} ) .+ {SS} ) )",
    [
        ("h1", "simp1", "", f"|- ( {P2} -> G e. Grp )"),
        ("h2", "simp2", "", f"|- ( {P2} -> {WB} )"),
        ("h3", "simp3", "", f"|- ( {P2} -> N e. ( 0 ..^ {L} ) )"),
        ("h4", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
        ("h5", "syl", "h1 h4"),
        ("h6", "wrdsymbcl", "", f"|- ( ( {WB} /\\ N e. ( 0 ..^ {L} ) ) -> "
         f"{X} e. B )"),
        ("h7", "syl2anc", "h2 h3 h6"),
        ("h8", "s1cl", "", f"|- ( {X} e. B -> <\" {X} \"> e. Word B )"),
        ("h9", "syl", "h7 h8"),
        ("h10", "swrdcl", "", f"|- ( {WB} -> {T} e. Word B )"),
        ("h11", "syl", "h2 h10"),
        ("h12", "gsumccat", "b p", f"|- ( ( G e. Mnd /\\ <\" {X} \"> e. Word B"
         f" /\\ {T} e. Word B ) -> ( G gsum ( <\" {X} \"> ++ {T} ) ) = "
         f"( {SX} .+ {ST} ) )"),
        ("h13", "syl3anc", "h5 h9 h11 h12"),
        ("h14", "s1cctswrd", "", f"|- ( ( {WB} /\\ N e. ( 0 ..^ {L} ) ) -> "
         f"( <\" {X} \"> ++ {T} ) = {S} )"),
        ("h15", "syl2anc", "h2 h3 h14"),
        ("h16", "oveq2d", "h15", f"|- ( {P2} -> ( G gsum ( <\" {X} \"> ++ "
         f"{T} ) ) = {SS} )"),
        ("h17", "eqtr3d", "h16 h13"),
        ("h18", "gsumws1", "b", f"|- ( {X} e. B -> {SX} = {X} )"),
        ("h19", "syl", "h7 h18"),
        ("h20", "oveq1d", "h19", f"|- ( {P2} -> ( {SX} .+ {ST} ) = "
         f"( {X} .+ {ST} ) )"),
        ("h21", "eqtrd", "h17 h20"),
        ("h22", "swrdcl", "", f"|- ( {WB} -> {S} e. Word B )"),
        ("h23", "syl", "h2 h22"),
        ("h24", "gsumwcl", "b", f"|- ( ( G e. Mnd /\\ {S} e. Word B ) -> "
         f"{SS} e. B )"),
        ("h25", "syl2anc", "h5 h23 h24"),
        ("h26", "gsumwcl", "b", f"|- ( ( G e. Mnd /\\ {T} e. Word B ) -> "
         f"{ST} e. B )"),
        ("h27", "syl2anc", "h5 h11 h26"),
        ("h28", "grpasscan1", "b p i", f"|- ( ( G e. Grp /\\ {X} e. B /\\ "
         f"{SS} e. B ) -> ( {X} .+ ( ( I ` {X} ) .+ {SS} ) ) = {SS} )"),
        ("h29", "syl3anc", "h1 h7 h25 h28"),
        ("h30", "eqtrd", "h29 h21"),
        ("h31", "grpinvcl", "b i", f"|- ( ( G e. Grp /\\ {X} e. B ) -> "
         f"( I ` {X} ) e. B )"),
        ("h32", "syl2anc", "h1 h7 h31"),
        ("h33", "grpcl", "b p", f"|- ( ( G e. Grp /\\ ( I ` {X} ) e. B /\\ "
         f"{SS} e. B ) -> ( ( I ` {X} ) .+ {SS} ) e. B )"),
        ("h34", "syl3anc", "h1 h32 h25 h33"),
        ("h35", "grplcan", "b p", f"|- ( ( G e. Grp /\\ ( ( ( I ` {X} ) .+ "
         f"{SS} ) e. B /\\ {ST} e. B /\\ {X} e. B ) ) -> ( ( {X} .+ "
         f"( ( I ` {X} ) .+ {SS} ) ) = ( {X} .+ {ST} ) <-> ( ( I ` {X} ) .+ "
         f"{SS} ) = {ST} ) )"),
        ("h36", "syl13anc", "h1 h34 h27 h7 h35"),
        ("h37", "mpbid", "h30 h36"),
        ("qed", "eqcomd", "h37"),
    ],
)

# Words with equal prefix sums are equal.
LU = "( # ` U )"
UB = "U e. Word B"
P3 = f"( G e. Grp /\\ {WB} /\\ {UB} )"


def pw(w, n):
    """Returns the sum of the prefix of ` w ` of length ` n ` ."""
    return f"( G gsum ( {w} prefix {n} ) )"


AL = f"A. n e. ( 0 ... {L} ) {pw('W', 'n')} = {pw('U', 'n')}"
H3 = f"( {L} = {LU} /\\ {AL} )"
C3 = f"( {P3} /\\ {H3} )"
D3 = f"( {C3} /\\ i e. ( 0 ..^ {L} ) )"
I1 = "( i + 1 )"
WI = "( W ` i )"
UI = "( U ` i )"
gsumpfxeqwrd = thm(
    "gsumpfxeqwrd", "List.eq__of__prod__take__eq", BL,
    "Two words of the same length over a group whose prefixes of every "
    "length have equal sums are equal.  Mathlib states this for left "
    "cancellative monoids.  Compare ~ gsumpfxp1 and ~ eqwrd .",
    [HB, HP],
    f"|- ( {P3} -> ( {H3} -> W = U ) )",
    [
        ("c1", "simpl1", "", f"|- ( {C3} -> G e. Grp )"),
        ("c2", "simpl2", "", f"|- ( {C3} -> {WB} )"),
        ("c3", "simpl3", "", f"|- ( {C3} -> {UB} )"),
        ("c4", "simprl", "", f"|- ( {C3} -> {L} = {LU} )"),
        ("d1", "simpr", "", f"|- ( {D3} -> i e. ( 0 ..^ {L} ) )"),
        ("d2", "simpll1", "", f"|- ( {D3} -> G e. Grp )"),
        ("d3", "simpll2", "", f"|- ( {D3} -> {WB} )"),
        ("d4", "simpll3", "", f"|- ( {D3} -> {UB} )"),
        ("d5", "simplrl", "", f"|- ( {D3} -> {L} = {LU} )"),
        ("d6", "simplrr", "", f"|- ( {D3} -> {AL} )"),
        ("d7", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
        ("d8", "syl", "d2 d7"),
        ("d9", "gsumpfxp1", "b p", f"|- ( ( G e. Mnd /\\ {WB} /\\ "
         f"i e. ( 0 ..^ {L} ) ) -> {pw('W', I1)} = ( {pw('W', 'i')} .+ "
         f"{WI} ) )"),
        ("d10", "syl3anc", "d8 d3 d1 d9"),
        ("d11", "oveq2d", "d5", f"|- ( {D3} -> ( 0 ..^ {L} ) = "
         f"( 0 ..^ {LU} ) )"),
        ("d12", "eleqtrd", "d1 d11"),
        ("d13", "gsumpfxp1", "b p", f"|- ( ( G e. Mnd /\\ {UB} /\\ "
         f"i e. ( 0 ..^ {LU} ) ) -> {pw('U', I1)} = ( {pw('U', 'i')} .+ "
         f"{UI} ) )"),
        ("d14", "syl3anc", "d8 d4 d12 d13"),
        ("e1", "oveq2", "", f"|- ( n = {I1} -> ( W prefix n ) = "
         f"( W prefix {I1} ) )"),
        ("e2", "oveq2d", "e1", f"|- ( n = {I1} -> {pw('W', 'n')} = "
         f"{pw('W', I1)} )"),
        ("e3", "oveq2", "", f"|- ( n = {I1} -> ( U prefix n ) = "
         f"( U prefix {I1} ) )"),
        ("e4", "oveq2d", "e3", f"|- ( n = {I1} -> {pw('U', 'n')} = "
         f"{pw('U', I1)} )"),
        ("e5", "eqeq12d", "e2 e4"),
        ("e6", "fzofzp1", "", f"|- ( i e. ( 0 ..^ {L} ) -> "
         f"{I1} e. ( 0 ... {L} ) )"),
        ("e7", "syl", "d1 e6"),
        ("e8", "rspcdva", "e5 d6 e7", f"|- ( {D3} -> {pw('W', I1)} = "
         f"{pw('U', I1)} )"),
        ("f1", "oveq2", "", "|- ( n = i -> ( W prefix n ) = ( W prefix i ) )"),
        ("f2", "oveq2d", "f1", f"|- ( n = i -> {pw('W', 'n')} = "
         f"{pw('W', 'i')} )"),
        ("f3", "oveq2", "", "|- ( n = i -> ( U prefix n ) = ( U prefix i ) )"),
        ("f4", "oveq2d", "f3", f"|- ( n = i -> {pw('U', 'n')} = "
         f"{pw('U', 'i')} )"),
        ("f5", "eqeq12d", "f2 f4"),
        ("f6", "elfzofz", "", f"|- ( i e. ( 0 ..^ {L} ) -> "
         f"i e. ( 0 ... {L} ) )"),
        ("f7", "syl", "d1 f6"),
        ("f8", "rspcdva", "f5 d6 f7", f"|- ( {D3} -> {pw('W', 'i')} = "
         f"{pw('U', 'i')} )"),
        ("k1", "eqtr3d", "d10 e8"),
        ("k2", "eqtrd", "k1 d14"),
        ("k3", "oveq1d", "f8", f"|- ( {D3} -> ( {pw('W', 'i')} .+ {WI} ) = "
         f"( {pw('U', 'i')} .+ {WI} ) )"),
        ("k4", "eqtr3d", "k3 k2"),
        ("k5", "wrdsymbcl", "", f"|- ( ( {WB} /\\ i e. ( 0 ..^ {L} ) ) -> "
         f"{WI} e. B )"),
        ("k6", "syl2anc", "d3 d1 k5"),
        ("k7", "wrdsymbcl", "", f"|- ( ( {UB} /\\ i e. ( 0 ..^ {LU} ) ) -> "
         f"{UI} e. B )"),
        ("k8", "syl2anc", "d4 d12 k7"),
        ("k9", "pfxcl", "", f"|- ( {UB} -> ( U prefix i ) e. Word B )"),
        ("k10", "syl", "d4 k9"),
        ("k11", "gsumwcl", "b", f"|- ( ( G e. Mnd /\\ ( U prefix i ) e. "
         f"Word B ) -> {pw('U', 'i')} e. B )"),
        ("k12", "syl2anc", "d8 k10 k11"),
        ("k13", "grplcan", "b p", f"|- ( ( G e. Grp /\\ ( {WI} e. B /\\ "
         f"{UI} e. B /\\ {pw('U', 'i')} e. B ) ) -> ( ( {pw('U', 'i')} .+ "
         f"{WI} ) = ( {pw('U', 'i')} .+ {UI} ) <-> {WI} = {UI} ) )"),
        ("k14", "syl13anc", "d2 k6 k8 k12 k13"),
        ("k15", "mpbid", "k4 k14"),
        ("c5", "ralrimiva", "k15", f"|- ( {C3} -> A. i e. ( 0 ..^ {L} ) "
         f"{WI} = {UI} )"),
        ("c6", "jca", "c4 c5"),
        ("c7", "eqwrd", "", f"|- ( ( {WB} /\\ {UB} ) -> ( W = U <-> "
         f"( {L} = {LU} /\\ A. i e. ( 0 ..^ {L} ) {WI} = {UI} ) ) )"),
        ("c8", "syl2anc", "c2 c3 c7"),
        ("c9", "mpbird", "c6 c8"),
        ("qed", "ex", "c9"),
    ],
    dv=["$d i n B $.", "$d i n G $.", "$d i n U $.", "$d i n W $.",
        "$d i n .+ $."],
)

ALL = [gsumrevinv, gsumswrdp1, gsumpfxeqwrd]
