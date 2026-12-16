"""Group sums of words (Mathlib's Algebra.BigOperators.Group.List)."""
AUTHOR = "opus"
BL = "Mathlib.Algebra.BigOperators.Group.List.Basic"
BD = "Mathlib.Algebra.BigOperators.Group.List.Defs"
BM = "Mathlib.Algebra.BigOperators.Group.List.Lemmas"

HB = ("b", "|- B = ( Base ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HM = ("m", "|- .x. = ( .g ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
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

# Sum of a repeated symbol.
Q1 = "( G e. Mnd /\\ N e. NN0 /\\ X e. B )"
MP = "( x e. ( 0 ..^ N ) |-> X )"
gsumrepsw = thm(
    "gsumrepsw", "List.prod__replicate", BD,
    "The sum of a word repeating one symbol ` N ` times is ` N ` times that "
    "symbol.  Compare ~ gsumconst .",
    [HB, HM],
    f"|- ( {Q1} -> ( G gsum ( X repeatS N ) ) = ( N .x. X ) )",
    [
        ("r1", "simp1", "", f"|- ( {Q1} -> G e. Mnd )"),
        ("r2", "simp2", "", f"|- ( {Q1} -> N e. NN0 )"),
        ("r3", "simp3", "", f"|- ( {Q1} -> X e. B )"),
        ("r4", "reps", "", f"|- ( ( X e. B /\\ N e. NN0 ) -> "
         f"( X repeatS N ) = {MP} )"),
        ("r5", "syl2anc", "r3 r2 r4"),
        ("r6", "oveq2d", "r5", f"|- ( {Q1} -> ( G gsum ( X repeatS N ) ) = "
         f"( G gsum {MP} ) )"),
        ("r7", "fzofi", "", "|- ( 0 ..^ N ) e. Fin"),
        ("r8", "a1i", "r7", f"|- ( {Q1} -> ( 0 ..^ N ) e. Fin )"),
        ("r9", "gsumconst", "b m", f"|- ( ( G e. Mnd /\\ ( 0 ..^ N ) e. Fin "
         f"/\\ X e. B ) -> ( G gsum {MP} ) = "
         "( ( # ` ( 0 ..^ N ) ) .x. X ) )"),
        ("r10", "syl3anc", "r1 r8 r3 r9"),
        ("r11", "hashfzo0", "", "|- ( N e. NN0 -> ( # ` ( 0 ..^ N ) ) = N )"),
        ("r12", "syl", "r2 r11"),
        ("r13", "oveq1d", "r12", f"|- ( {Q1} -> ( ( # ` ( 0 ..^ N ) ) .x. X ) "
         "= ( N .x. X ) )"),
        ("r14", "eqtrd", "r6 r10"),
        ("qed", "eqtrd", "r14 r13"),
    ],
    dv=["$d x B $.", "$d x G $.", "$d x N $.", "$d x X $."],
)

# Sum of a word all of whose symbols are equal.
Q2 = f"( G e. Mnd /\\ {WB} /\\ X e. B )"
AL = f"A. i e. ( 0 ..^ {L} ) ( W ` i ) = X"
K2 = f"( {Q2} /\\ {AL} )"
RW = f"( X repeatS {L} )"
gsumwconst = thm(
    "gsumwconst", "List.prod__eq__pow__length", BD,
    "The sum of a word all of whose symbols equal ` X ` is its length times "
    "` X ` .  Compare ~ gsumrepsw .",
    [HB, HM],
    f"|- ( {Q2} -> ( {AL} -> ( G gsum W ) = ( {L} .x. X ) ) )",
    [
        ("a1", "simpl1", "", f"|- ( {K2} -> G e. Mnd )"),
        ("a2", "simpl2", "", f"|- ( {K2} -> {WB} )"),
        ("a3", "simpl3", "", f"|- ( {K2} -> X e. B )"),
        ("a4", "simpr", "", f"|- ( {K2} -> {AL} )"),
        ("a5", "lencl", "", f"|- ( {WB} -> {L} e. NN0 )"),
        ("a6", "syl", "a2 a5"),
        ("a7", "eqidd", "", f"|- ( {K2} -> {L} = {L} )"),
        ("a8", "3jca", "a2 a7 a4"),
        ("a9", "repsdf2", "", f"|- ( ( X e. B /\\ {L} e. NN0 ) -> ( W = {RW} "
         f"<-> ( {WB} /\\ {L} = {L} /\\ {AL} ) ) )"),
        ("a10", "syl2anc", "a3 a6 a9"),
        ("a11", "mpbird", "a8 a10"),
        ("a12", "oveq2d", "a11", f"|- ( {K2} -> ( G gsum W ) = "
         f"( G gsum {RW} ) )"),
        ("a13", "gsumrepsw", "b m", f"|- ( ( G e. Mnd /\\ {L} e. NN0 /\\ "
         f"X e. B ) -> ( G gsum {RW} ) = ( {L} .x. X ) )"),
        ("a14", "syl3anc", "a1 a6 a3 a13"),
        ("a15", "eqtrd", "a12 a14"),
        ("qed", "ex", "a15"),
    ],
    dv=["$d i B $.", "$d i W $.", "$d i X $."],
)

# Sum of a word of zeros.
Z1 = "{ .0. }"
Q3 = f"( G e. Mnd /\\ W e. Word {Z1} )"
gsumwz = thm(
    "gsumwz", "List.prod__eq__one", BL,
    "The sum of a word all of whose symbols are zero is zero.  Compare "
    "~ gsumz and ~ gsumwsubmcl .",
    [HZ],
    f"|- ( {Q3} -> ( G gsum W ) = .0. )",
    [
        ("z1", "simpl", "", f"|- ( {Q3} -> G e. Mnd )"),
        ("z2", "0subm", "z", f"|- ( G e. Mnd -> {Z1} e. ( SubMnd ` G ) )"),
        ("z3", "syl", "z1 z2"),
        ("z4", "simpr", "", f"|- ( {Q3} -> W e. Word {Z1} )"),
        ("z5", "gsumwsubmcl", "", f"|- ( ( {Z1} e. ( SubMnd ` G ) /\\ "
         f"W e. Word {Z1} ) -> ( G gsum W ) e. {Z1} )"),
        ("z6", "syl2anc", "z3 z4 z5"),
        ("z7", "elsni", "", f"|- ( ( G gsum W ) e. {Z1} -> "
         "( G gsum W ) = .0. )"),
        ("qed", "syl", "z6 z7"),
    ],
)

# Sum of a prefix plus sum of the rest.
Q4 = f"( G e. Mnd /\\ {WB} /\\ N e. ( 0 ... {L} ) )"
PW = "( W prefix N )"
SW = f"( W substr <. N , {L} >. )"
gsumpfxswrd = thm(
    "gsumpfxswrd", "List.prod__take__mul__prod__drop", BL,
    "The sum of a word splits into the sum of a prefix plus the sum of the "
    "rest.  Compare ~ gsumccat and ~ pfxcctswrd .",
    [HB, HP],
    f"|- ( {Q4} -> ( ( G gsum {PW} ) .+ ( G gsum {SW} ) ) = ( G gsum W ) )",
    [
        ("c1", "simp1", "", f"|- ( {Q4} -> G e. Mnd )"),
        ("c2", "simp2", "", f"|- ( {Q4} -> {WB} )"),
        ("c3", "simp3", "", f"|- ( {Q4} -> N e. ( 0 ... {L} ) )"),
        ("c4", "pfxcl", "", f"|- ( {WB} -> {PW} e. Word B )"),
        ("c5", "syl", "c2 c4"),
        ("c6", "swrdcl", "", f"|- ( {WB} -> {SW} e. Word B )"),
        ("c7", "syl", "c2 c6"),
        ("c8", "gsumccat", "b p", f"|- ( ( G e. Mnd /\\ {PW} e. Word B /\\ "
         f"{SW} e. Word B ) -> ( G gsum ( {PW} ++ {SW} ) ) = "
         f"( ( G gsum {PW} ) .+ ( G gsum {SW} ) ) )"),
        ("c9", "syl3anc", "c1 c5 c7 c8"),
        ("c10", "pfxcctswrd", "", f"|- ( ( {WB} /\\ N e. ( 0 ... {L} ) ) -> "
         f"( {PW} ++ {SW} ) = W )"),
        ("c11", "syl2anc", "c2 c3 c10"),
        ("c12", "oveq2d", "c11", f"|- ( {Q4} -> ( G gsum ( {PW} ++ {SW} ) ) "
         "= ( G gsum W ) )"),
        ("qed", "eqtr3d", "c9 c12"),
    ],
)

# Sum of a prefix one symbol longer.
Q5 = f"( G e. Mnd /\\ {WB} /\\ I e. ( 0 ..^ {L} ) )"
PI = "( W prefix I )"
P1 = "( W prefix ( I + 1 ) )"
SI = '<" ( W ` I ) ">'
S11 = "( W substr <. I , ( I + 1 ) >. )"
gsumpfxp1 = thm(
    "gsumpfxp1", "List.prod__take__succ", BL,
    "The sum of a prefix one symbol longer is the sum of the prefix plus the "
    "next symbol.  Compare ~ gsumccatsn .",
    [HB, HP],
    f"|- ( {Q5} -> ( G gsum {P1} ) = ( ( G gsum {PI} ) .+ ( W ` I ) ) )",
    [
        ("e0", "simp1", "", f"|- ( {Q5} -> G e. Mnd )"),
        ("e1", "simp2", "", f"|- ( {Q5} -> {WB} )"),
        ("e2", "simp3", "", f"|- ( {Q5} -> I e. ( 0 ..^ {L} ) )"),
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
        ("e11", "ccatpfx", "", f"|- ( ( {WB} /\\ I e. ( 0 ... ( I + 1 ) ) "
         f"/\\ ( I + 1 ) e. ( 0 ... {L} ) ) -> ( {PI} ++ {S11} ) = {P1} )"),
        ("e12", "syl3anc", "e1 e8 e10 e11"),
        ("e13", "swrds1", "", f"|- ( ( {WB} /\\ I e. ( 0 ..^ {L} ) ) -> "
         f"{S11} = {SI} )"),
        ("e14", "syl2anc", "e1 e2 e13"),
        ("e15", "oveq2d", "e14", f"|- ( {Q5} -> ( {PI} ++ {S11} ) = "
         f"( {PI} ++ {SI} ) )"),
        ("e16", "eqtr3d", "e15 e12"),
        ("e17", "oveq2d", "e16", f"|- ( {Q5} -> ( G gsum ( {PI} ++ {SI} ) ) "
         f"= ( G gsum {P1} ) )"),
        ("e18", "pfxcl", "", f"|- ( {WB} -> {PI} e. Word B )"),
        ("e19", "syl", "e1 e18"),
        ("e20", "wrdsymbcl", "", f"|- ( ( {WB} /\\ I e. ( 0 ..^ {L} ) ) -> "
         "( W ` I ) e. B )"),
        ("e21", "syl2anc", "e1 e2 e20"),
        ("e22", "gsumccatsn", "b p", f"|- ( ( G e. Mnd /\\ {PI} e. Word B /\\ "
         f"( W ` I ) e. B ) -> ( G gsum ( {PI} ++ {SI} ) ) = "
         f"( ( G gsum {PI} ) .+ ( W ` I ) ) )"),
        ("e23", "syl3anc", "e0 e19 e21 e22"),
        ("qed", "eqtr3d", "e17 e23"),
    ],
)

# Cyclic shifts in a commutative monoid, and of a word with zero sum in a
# group.
PL = "( +g ` G )"
IV = "( invg ` G )"
M = f"( N mod {L} )"
SM = f"( W substr <. {M} , {L} >. )"
PM = f"( W prefix {M} )"
GS, GP = f"( G gsum {SM} )", f"( G gsum {PM} )"
CS = "( W cyclShift N )"


def split(q, tag, cmnd):
    """Steps under ` ( q /\\ W =/= (/) ) ` ending in tag + "s" , the sum of the
    shift as ` GS + GP ` , and tag + "w" , the sum of ` W ` as ` GP + GS ` ."""
    k = f"( {q} /\\ W =/= (/) )"
    t = tag
    return k, [
        (t + "1", "simpl1", "", f"|- ( {k} -> G e. {cmnd} )"),
        (t + "2", "simpl2", "", f"|- ( {k} -> {WB} )"),
        (t + "3", "simpl3", "", f"|- ( {k} -> N e. ZZ )"),
        (t + "4", "simpr", "", f"|- ( {k} -> W =/= (/) )"),
        (t + "5", "cmnmnd" if cmnd == "CMnd" else "grpmnd", "",
         f"|- ( G e. {cmnd} -> G e. Mnd )"),
        (t + "6", "syl", f"{t}1 {t}5"),
        (t + "7", "lennncl", "", f"|- ( ( {WB} /\\ W =/= (/) ) -> "
         f"{L} e. NN )"),
        (t + "8", "syl2anc", f"{t}2 {t}4 {t}7"),
        (t + "9", "zmodfzo", "", f"|- ( ( N e. ZZ /\\ {L} e. NN ) -> "
         f"{M} e. ( 0 ..^ {L} ) )"),
        (t + "10", "syl2anc", f"{t}3 {t}8 {t}9"),
        (t + "11", "elfzofz", "", f"|- ( {M} e. ( 0 ..^ {L} ) -> "
         f"{M} e. ( 0 ... {L} ) )"),
        (t + "12", "syl", f"{t}10 {t}11"),
        (t + "13", "cshword", "", f"|- ( ( {WB} /\\ N e. ZZ ) -> {CS} = "
         f"( {SM} ++ {PM} ) )"),
        (t + "14", "syl2anc", f"{t}2 {t}3 {t}13"),
        (t + "15", "oveq2d", f"{t}14", f"|- ( {k} -> ( G gsum {CS} ) = "
         f"( G gsum ( {SM} ++ {PM} ) ) )"),
        (t + "16", "swrdcl", "", f"|- ( {WB} -> {SM} e. Word B )"),
        (t + "17", "syl", f"{t}2 {t}16"),
        (t + "18", "pfxcl", "", f"|- ( {WB} -> {PM} e. Word B )"),
        (t + "19", "syl", f"{t}2 {t}18"),
        (t + "20", "eqid", "", f"|- {PL} = {PL}"),
        (t + "21", "gsumccat", f"b {t}20", f"|- ( ( G e. Mnd /\\ "
         f"{SM} e. Word B /\\ {PM} e. Word B ) -> "
         f"( G gsum ( {SM} ++ {PM} ) ) = ( {GS} {PL} {GP} ) )"),
        (t + "22", "syl3anc", f"{t}6 {t}17 {t}19 {t}21"),
        (t + "s", "eqtrd", f"{t}15 {t}22"),
        (t + "23", "gsumccat", f"b {t}20", f"|- ( ( G e. Mnd /\\ "
         f"{PM} e. Word B /\\ {SM} e. Word B ) -> "
         f"( G gsum ( {PM} ++ {SM} ) ) = ( {GP} {PL} {GS} ) )"),
        (t + "24", "syl3anc", f"{t}6 {t}19 {t}17 {t}23"),
        (t + "25", "pfxcctswrd", "", f"|- ( ( {WB} /\\ {M} e. ( 0 ... {L} ) )"
         f" -> ( {PM} ++ {SM} ) = W )"),
        (t + "26", "syl2anc", f"{t}2 {t}12 {t}25"),
        (t + "27", "oveq2d", f"{t}26", f"|- ( {k} -> "
         f"( G gsum ( {PM} ++ {SM} ) ) = ( G gsum W ) )"),
        (t + "w", "eqtr3d", f"{t}27 {t}24"),
        (t + "28", "gsumwcl", "b", f"|- ( ( G e. Mnd /\\ {SM} e. Word B ) -> "
         f"{GS} e. B )"),
        (t + "29", "syl2anc", f"{t}6 {t}17 {t}28"),
        (t + "30", "gsumwcl", "b", f"|- ( ( G e. Mnd /\\ {PM} e. Word B ) -> "
         f"{GP} e. B )"),
        (t + "31", "syl2anc", f"{t}6 {t}19 {t}30"),
    ]


def empty(tag):
    """Steps for the case ` W = (/) ` : tag + "e3" and tag + "e4" rewrite the
    sums of the shift and of ` W ` ."""
    t = tag
    return [
        (t + "e1", "id", "", "|- ( W = (/) -> W = (/) )"),
        (t + "e2", "oveq1d", f"{t}e1", f"|- ( W = (/) -> {CS} = "
         "( (/) cyclShift N ) )"),
        (t + "e3", "oveq2d", f"{t}e2", f"|- ( W = (/) -> ( G gsum {CS} ) = "
         "( G gsum ( (/) cyclShift N ) ) )"),
        (t + "e4", "oveq2d", f"{t}e1", "|- ( W = (/) -> ( G gsum W ) = "
         "( G gsum (/) ) )"),
    ]


Q6 = f"( G e. CMnd /\\ {WB} /\\ N e. ZZ )"
K6, SPLIT6 = split(Q6, "k", "CMnd")
gsumcshw = thm(
    "gsumcshw", "List.prod__rotate", BM,
    "In a commutative monoid, cyclically shifting a word does not change its "
    "sum.  Compare ~ gsumccat and ~ cshword .",
    [HB],
    f"|- ( {Q6} -> ( G gsum {CS} ) = ( G gsum W ) )",
    empty("d") + [
        ("d5", "eqeq12d", "de3 de4", f"|- ( W = (/) -> ( ( G gsum {CS} ) = "
         "( G gsum W ) <-> ( G gsum ( (/) cyclShift N ) ) = "
         "( G gsum (/) ) ) )"),
    ] + SPLIT6 + [
        ("k32", "cmncom", "b k20", f"|- ( ( G e. CMnd /\\ {GS} e. B /\\ "
         f"{GP} e. B ) -> ( {GS} {PL} {GP} ) = ( {GP} {PL} {GS} ) )"),
        ("k33", "syl3anc", "k1 k29 k31 k32"),
        ("k34", "eqtrd", "ks k33"),
        ("k35", "eqtr4d", "k34 kw"),
        ("h1", "0csh0", "", "|- ( (/) cyclShift N ) = (/)"),
        ("h2", "oveq2i", "h1", "|- ( G gsum ( (/) cyclShift N ) ) = "
         "( G gsum (/) )"),
        ("h3", "a1i", "h2", f"|- ( {Q6} -> ( G gsum ( (/) cyclShift N ) ) = "
         "( G gsum (/) ) )"),
        ("qed", "pm2.61ne", "d5 k35 h3"),
    ],
)

Q8 = f"( G e. Grp /\\ {WB} /\\ N e. ZZ )"
K8, SPLIT8 = split(Q8, "k", "Grp")
Z = ".0."
gsumcshw0 = thm(
    "gsumcshw0", "List.prod__rotate__eq__one__of__prod__eq__one", BM,
    "In a group, every cyclic shift of a word with sum zero has sum zero.  "
    "Compare ~ gsumcshw .",
    [HB, HZ],
    f"|- ( {Q8} -> ( ( G gsum W ) = {Z} -> ( G gsum {CS} ) = {Z} ) )",
    empty("d") + [
        ("d5", "eqeq1d", "de4", f"|- ( W = (/) -> ( ( G gsum W ) = {Z} <-> "
         f"( G gsum (/) ) = {Z} ) )"),
        ("d6", "eqeq1d", "de3", f"|- ( W = (/) -> ( ( G gsum {CS} ) = {Z} <-> "
         f"( G gsum ( (/) cyclShift N ) ) = {Z} ) )"),
        ("d7", "imbi12d", "d5 d6"),
    ] + SPLIT8 + [
        ("k40", "eqid", "", f"|- {IV} = {IV}"),
        ("k41", "grpinvid1", "b k20 z k40", f"|- ( ( G e. Grp /\\ {GP} e. B "
         f"/\\ {GS} e. B ) -> ( ( {IV} ` {GP} ) = {GS} <-> "
         f"( {GP} {PL} {GS} ) = {Z} ) )"),
        ("k42", "syl3anc", "k1 k31 k29 k41"),
        ("k43", "grpinvid2", "b k20 z k40", f"|- ( ( G e. Grp /\\ {GP} e. B "
         f"/\\ {GS} e. B ) -> ( ( {IV} ` {GP} ) = {GS} <-> "
         f"( {GS} {PL} {GP} ) = {Z} ) )"),
        ("k44", "syl3anc", "k1 k31 k29 k43"),
        ("k45", "bitr3d", "k42 k44"),
        ("k46", "eqeq1d", "kw", f"|- ( {K8} -> ( ( G gsum W ) = {Z} <-> "
         f"( {GP} {PL} {GS} ) = {Z} ) )"),
        ("k47", "bitrd", "k46 k45"),
        ("k48", "eqeq1d", "ks", f"|- ( {K8} -> ( ( G gsum {CS} ) = {Z} <-> "
         f"( {GS} {PL} {GP} ) = {Z} ) )"),
        ("k49", "bitr4d", "k47 k48"),
        ("k50", "biimpd", "k49"),
        ("h1", "0csh0", "", "|- ( (/) cyclShift N ) = (/)"),
        ("h2", "oveq2i", "h1", "|- ( G gsum ( (/) cyclShift N ) ) = "
         "( G gsum (/) )"),
        ("h3", "gsum0", "z", f"|- ( G gsum (/) ) = {Z}"),
        ("h4", "eqtri", "h2 h3"),
        ("h5", "a1i", "h4", f"|- ( ( G gsum (/) ) = {Z} -> "
         f"( G gsum ( (/) cyclShift N ) ) = {Z} )"),
        ("h6", "a1i", "h5", f"|- ( {Q8} -> ( ( G gsum (/) ) = {Z} -> "
         f"( G gsum ( (/) cyclShift N ) ) = {Z} ) )"),
        ("qed", "pm2.61ne", "d7 k50 h6"),
    ],
)

# Inverse of the sum of a word in a group.
Q7 = f"( G e. Grp /\\ {WB} )"
OP = "( oppG ` G )"
IW = "( I o. W )"
gsumwinv = thm(
    "gsumwinv", "List.prod__inv__reverse", BL,
    "In a group, the inverse of the sum of a word is the sum of the reversed "
    "word of inverses.  Compare ~ gsumwrev and ~ gsuminv .",
    [HB, HI],
    f"|- ( {Q7} -> ( I ` ( G gsum W ) ) = "
    f"( G gsum ( reverse ` {IW} ) ) )",
    [
        ("j1", "simpl", "", f"|- ( {Q7} -> G e. Grp )"),
        ("j2", "simpr", "", f"|- ( {Q7} -> {WB} )"),
        ("j3", "eqid", "", f"|- {OP} = {OP}"),
        ("j4", "invoppggim", "j3 i", f"|- ( G e. Grp -> "
         f"I e. ( G GrpIso {OP} ) )"),
        ("j5", "syl", "j1 j4"),
        ("j6", "gimghm", "", f"|- ( I e. ( G GrpIso {OP} ) -> "
         f"I e. ( G GrpHom {OP} ) )"),
        ("j7", "syl", "j5 j6"),
        ("j8", "ghmmhm", "", f"|- ( I e. ( G GrpHom {OP} ) -> "
         f"I e. ( G MndHom {OP} ) )"),
        ("j9", "syl", "j7 j8"),
        ("j10", "gsumwmhm", "b", f"|- ( ( I e. ( G MndHom {OP} ) /\\ {WB} ) "
         f"-> ( I ` ( G gsum W ) ) = ( {OP} gsum {IW} ) )"),
        ("j11", "syl2anc", "j9 j2 j10"),
        ("j12", "grpinvf", "b i", "|- ( G e. Grp -> I : B --> B )"),
        ("j13", "syl", "j1 j12"),
        ("j14", "wrdco", "", f"|- ( ( {WB} /\\ I : B --> B ) -> "
         f"{IW} e. Word B )"),
        ("j15", "syl2anc", "j2 j13 j14"),
        ("j16", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
        ("j17", "syl", "j1 j16"),
        ("j18", "gsumwrev", "b j3", f"|- ( ( G e. Mnd /\\ {IW} e. Word B ) -> "
         f"( {OP} gsum {IW} ) = ( G gsum ( reverse ` {IW} ) ) )"),
        ("j19", "syl2anc", "j17 j15 j18"),
        ("qed", "eqtrd", "j11 j19"),
    ],
)

ALL = [
    gsumrepsw, gsumwconst, gsumwz, gsumpfxswrd, gsumpfxp1, gsumcshw,
    gsumcshw0, gsumwinv,
]
