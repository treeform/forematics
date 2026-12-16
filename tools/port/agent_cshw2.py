"""Words: reversal against cyclic shifts, and suffixes of prefixes
(Mathlib's Data.List.Rotate and Data.List.TakeDrop)."""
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

# The prefix of a suffix followed by the rest of the word.
P1 = f"( {WV} /\\ M e. ( 0 ... {L} ) /\\ N e. ( 0 ... ( {L} - M ) ) )"
LM = f"( {L} - M )"
D = f"( W substr <. M , {L} >. )"
LD = f"( # ` {D} )"
T = f"( W substr <. ( M + N ) , {L} >. )"
swrdpfxcct = thm(
    "swrdpfxcct", "List.drop__take__append__drop", TD,
    "The prefix of length ` N ` of the suffix of a word starting at ` M ` , "
    "followed by the suffix starting at ` ( M + N ) ` , is the suffix "
    "starting at ` M ` .  Compare ~ pfxcctswrd and ~ ccatswrd .",
    f"|- ( {P1} -> ( ( {D} prefix N ) ++ {T} ) = {D} )",
    [
        ("s1", "simp1", "", f"|- ( {P1} -> {WV} )"),
        ("s2", "simp2", "", f"|- ( {P1} -> M e. ( 0 ... {L} ) )"),
        ("s3", "simp3", "", f"|- ( {P1} -> N e. ( 0 ... {LM} ) )"),
        ("s4", "swrdcl", "", f"|- ( {WV} -> {D} e. Word V )"),
        ("s5", "syl", "s1 s4"),
        ("s6", "lencl", "", f"|- ( {WV} -> {L} e. NN0 )"),
        ("s7", "syl", "s1 s6"),
        ("s8", "nn0fz0", "", f"|- ( {L} e. NN0 <-> {L} e. ( 0 ... {L} ) )"),
        ("s9", "sylib", "s7 s8"),
        ("s10", "swrdlen", "", f"|- ( ( {WV} /\\ M e. ( 0 ... {L} ) /\\ "
         f"{L} e. ( 0 ... {L} ) ) -> {LD} = {LM} )"),
        ("s11", "syl3anc", "s1 s2 s9 s10"),
        ("s12", "oveq2d", "s11", f"|- ( {P1} -> ( 0 ... {LD} ) = "
         f"( 0 ... {LM} ) )"),
        ("s13", "eleqtrrd", "s3 s12"),
        ("s14", "pfxcctswrd", "", f"|- ( ( {D} e. Word V /\\ "
         f"N e. ( 0 ... {LD} ) ) -> ( ( {D} prefix N ) ++ "
         f"( {D} substr <. N , {LD} >. ) ) = {D} )"),
        ("s15", "syl2anc", "s5 s13 s14"),
        ("s16", "opeq2d", "s11", f"|- ( {P1} -> <. N , {LD} >. = "
         f"<. N , {LM} >. )"),
        ("s17", "oveq2d", "s16", f"|- ( {P1} -> ( {D} substr "
         f"<. N , {LD} >. ) = ( {D} substr <. N , {LM} >. ) )"),
        ("s18", "elfzuz3", "", f"|- ( N e. ( 0 ... {LM} ) -> "
         f"{LM} e. ( ZZ>= ` N ) )"),
        ("s19", "syl", "s3 s18"),
        ("s20", "eluzfz2", "", f"|- ( {LM} e. ( ZZ>= ` N ) -> "
         f"{LM} e. ( N ... {LM} ) )"),
        ("s21", "syl", "s19 s20"),
        ("s22", "jca", "s3 s21"),
        ("s23", "swrdswrd", "", f"|- ( ( {WV} /\\ {L} e. ( 0 ... {L} ) /\\ "
         f"M e. ( 0 ... {L} ) ) -> ( ( N e. ( 0 ... {LM} ) /\\ "
         f"{LM} e. ( N ... {LM} ) ) -> ( {D} substr <. N , {LM} >. ) = "
         f"( W substr <. ( M + N ) , ( M + {LM} ) >. ) ) )"),
        ("s24", "syl3anc", "s1 s9 s2 s23"),
        ("s25", "mpd", "s22 s24"),
        ("s26", "elfzelz", "", f"|- ( M e. ( 0 ... {L} ) -> M e. ZZ )"),
        ("s27", "syl", "s2 s26"),
        ("s28", "zcnd", "s27"),
        ("s29", "nn0cnd", "s7"),
        ("s30", "pncan3d", "s28 s29", f"|- ( {P1} -> ( M + {LM} ) = {L} )"),
        ("s31", "opeq2d", "s30", f"|- ( {P1} -> <. ( M + N ) , "
         f"( M + {LM} ) >. = <. ( M + N ) , {L} >. )"),
        ("s32", "oveq2d", "s31", f"|- ( {P1} -> ( W substr <. ( M + N ) , "
         f"( M + {LM} ) >. ) = {T} )"),
        ("s33", "3eqtrd", "s17 s25 s32"),
        ("s34", "oveq2d", "s33", f"|- ( {P1} -> ( ( {D} prefix N ) ++ "
         f"( {D} substr <. N , {LD} >. ) ) = ( ( {D} prefix N ) ++ {T} ) )"),
        ("qed", "eqtr3d", "s34 s15"),
    ],
)

# Reversal of a cyclic shift.
P2 = f"( {WV} /\\ N e. ZZ )"
C2 = f"( {P2} /\\ W =/= (/) )"
K = f"( N mod {L} )"
J = f"( {L} - {K} )"
R = "( reverse ` W )"
LR = f"( # ` {R} )"
S = f"( W substr <. {K} , {L} >. )"
PK = f"( W prefix {K} )"


def goal(w):
    """Returns the statement of ~ revcshw for the word ` w ` ."""
    lw = f"( # ` {w} )"
    return (f"( reverse ` ( {w} cyclShift N ) ) = ( ( reverse ` {w} ) "
            f"cyclShift ( {lw} - ( N mod {lw} ) ) )")


revcshw = thm(
    "revcshw", "List.reverse__rotate", ROT,
    "Reversing a cyclic shift of a word by ` N ` is the cyclic shift of the "
    "reversed word by the length minus ` N ` modulo the length.  Compare "
    "~ revccat and ~ cshwswrdpfx .",
    f"|- ( {P2} -> {goal('W')} )",
    [
        ("x1", "id", "", "|- ( W = (/) -> W = (/) )"),
        ("x2", "oveq1d", "x1", "|- ( W = (/) -> ( W cyclShift N ) = "
         "( (/) cyclShift N ) )"),
        ("x3", "fveq2d", "x2", "|- ( W = (/) -> ( reverse ` ( W cyclShift N "
         ") ) = ( reverse ` ( (/) cyclShift N ) ) )"),
        ("x4", "fveq2d", "x1", f"|- ( W = (/) -> {R} = ( reverse ` (/) ) )"),
        ("x5", "fveq2d", "x1", f"|- ( W = (/) -> {L} = ( # ` (/) ) )"),
        ("x6", "oveq2d", "x5", f"|- ( W = (/) -> {K} = "
         "( N mod ( # ` (/) ) ) )"),
        ("x7", "oveq12d", "x5 x6", f"|- ( W = (/) -> {J} = ( ( # ` (/) ) - "
         "( N mod ( # ` (/) ) ) ) )"),
        ("x8", "oveq12d", "x4 x7", f"|- ( W = (/) -> ( {R} cyclShift {J} ) "
         "= ( ( reverse ` (/) ) cyclShift ( ( # ` (/) ) - "
         "( N mod ( # ` (/) ) ) ) ) )"),
        ("x9", "eqeq12d", "x3 x8", f"|- ( W = (/) -> ( {goal('W')} <-> "
         f"{goal('(/)')} ) )"),
        ("y1", "0csh0", "", "|- ( (/) cyclShift N ) = (/)"),
        ("y2", "fveq2i", "y1", "|- ( reverse ` ( (/) cyclShift N ) ) = "
         "( reverse ` (/) )"),
        ("y3", "rev0", "", "|- ( reverse ` (/) ) = (/)"),
        ("y4", "eqtri", "y2 y3"),
        ("y5", "oveq1i", "y3", "|- ( ( reverse ` (/) ) cyclShift ( ( # ` (/) "
         ") - ( N mod ( # ` (/) ) ) ) ) = ( (/) cyclShift ( ( # ` (/) ) - "
         "( N mod ( # ` (/) ) ) ) )"),
        ("y6", "0csh0", "", "|- ( (/) cyclShift ( ( # ` (/) ) - "
         "( N mod ( # ` (/) ) ) ) ) = (/)"),
        ("y7", "eqtri", "y5 y6"),
        ("y8", "eqtr4i", "y4 y7"),
        ("y9", "a1i", "y8", f"|- ( {P2} -> {goal('(/)')} )"),
        ("m1", "simpll", "", f"|- ( {C2} -> {WV} )"),
        ("m2", "simplr", "", f"|- ( {C2} -> N e. ZZ )"),
        ("m3", "simpr", "", f"|- ( {C2} -> W =/= (/) )"),
        ("m4", "lennncl", "", f"|- ( ( {WV} /\\ W =/= (/) ) -> {L} e. NN )"),
        ("m5", "syl2anc", "m1 m3 m4"),
        ("m6", "zmodfzo", "", f"|- ( ( N e. ZZ /\\ {L} e. NN ) -> "
         f"{K} e. ( 0 ..^ {L} ) )"),
        ("m7", "syl2anc", "m2 m5 m6"),
        ("m8", "elfzofz", "", f"|- ( {K} e. ( 0 ..^ {L} ) -> "
         f"{K} e. ( 0 ... {L} ) )"),
        ("m9", "syl", "m7 m8"),
        ("m10", "cshwmodn", "", f"|- ( {P2} -> ( W cyclShift N ) = "
         f"( W cyclShift {K} ) )"),
        ("m11", "syl2anc", "m1 m2 m10"),
        ("m12", "cshwswrdpfx", "", f"|- ( ( {WV} /\\ {K} e. ( 0 ... {L} ) ) "
         f"-> ( W cyclShift {K} ) = ( {S} ++ {PK} ) )"),
        ("m13", "syl2anc", "m1 m9 m12"),
        ("m14", "eqtrd", "m11 m13"),
        ("m15", "fveq2d", "m14", f"|- ( {C2} -> ( reverse ` ( W cyclShift N "
         f") ) = ( reverse ` ( {S} ++ {PK} ) ) )"),
        ("m16", "swrdcl", "", f"|- ( {WV} -> {S} e. Word V )"),
        ("m17", "syl", "m1 m16"),
        ("m18", "pfxcl", "", f"|- ( {WV} -> {PK} e. Word V )"),
        ("m19", "syl", "m1 m18"),
        ("m20", "revccat", "", f"|- ( ( {S} e. Word V /\\ {PK} e. Word V ) "
         f"-> ( reverse ` ( {S} ++ {PK} ) ) = ( ( reverse ` {PK} ) ++ "
         f"( reverse ` {S} ) ) )"),
        ("m21", "syl2anc", "m17 m19 m20"),
        ("m22", "revpfxsfxrev", "", f"|- ( ( {WV} /\\ {K} e. ( 0 ... {L} ) ) "
         f"-> ( reverse ` {PK} ) = ( {R} substr <. {J} , {L} >. ) )"),
        ("m23", "syl2anc", "m1 m9 m22"),
        # The reversed suffix is a prefix of the reversed word.
        ("r1", "revcl", "", f"|- ( {WV} -> {R} e. Word V )"),
        ("r2", "syl", "m1 r1"),
        ("r3", "revlen", "", f"|- ( {WV} -> {LR} = {L} )"),
        ("r4", "syl", "m1 r3"),
        ("r5", "fznn0sub2", "", f"|- ( {K} e. ( 0 ... {L} ) -> "
         f"{J} e. ( 0 ... {L} ) )"),
        ("r6", "syl", "m9 r5"),
        ("r7", "oveq2d", "r4", f"|- ( {C2} -> ( 0 ... {LR} ) = "
         f"( 0 ... {L} ) )"),
        ("r8", "eleqtrrd", "r6 r7"),
        ("r9", "revpfxsfxrev", "", f"|- ( ( {R} e. Word V /\\ "
         f"{J} e. ( 0 ... {LR} ) ) -> ( reverse ` ( {R} prefix {J} ) ) = "
         f"( ( reverse ` {R} ) substr <. ( {LR} - {J} ) , {LR} >. ) )"),
        ("r10", "syl2anc", "r2 r8 r9"),
        ("r11", "revrev", "", f"|- ( {WV} -> ( reverse ` {R} ) = W )"),
        ("r12", "syl", "m1 r11"),
        ("r13", "oveq1d", "r4", f"|- ( {C2} -> ( {LR} - {J} ) = "
         f"( {L} - {J} ) )"),
        ("r14", "nnzd", "m5"),
        ("r15", "zcnd", "r14"),
        ("r16", "elfzelz", "", f"|- ( {K} e. ( 0 ... {L} ) -> {K} e. ZZ )"),
        ("r17", "syl", "m9 r16"),
        ("r18", "zcnd", "r17"),
        ("r19", "nncand", "r15 r18", f"|- ( {C2} -> ( {L} - {J} ) = {K} )"),
        ("r20", "eqtrd", "r13 r19"),
        ("r21", "opeq12d", "r20 r4", f"|- ( {C2} -> <. ( {LR} - {J} ) , "
         f"{LR} >. = <. {K} , {L} >. )"),
        ("r22", "oveq12d", "r12 r21", f"|- ( {C2} -> ( ( reverse ` {R} ) "
         f"substr <. ( {LR} - {J} ) , {LR} >. ) = {S} )"),
        ("r23", "eqtrd", "r10 r22"),
        ("r24", "fveq2d", "r23", f"|- ( {C2} -> ( reverse ` ( reverse ` "
         f"( {R} prefix {J} ) ) ) = ( reverse ` {S} ) )"),
        ("r25", "pfxcl", "", f"|- ( {R} e. Word V -> ( {R} prefix {J} ) "
         "e. Word V )"),
        ("r26", "syl", "r2 r25"),
        ("r27", "revrev", "", f"|- ( ( {R} prefix {J} ) e. Word V -> "
         f"( reverse ` ( reverse ` ( {R} prefix {J} ) ) ) = "
         f"( {R} prefix {J} ) )"),
        ("r28", "syl", "r26 r27"),
        ("r29", "eqtr3d", "r24 r28"),
        ("m24", "oveq12d", "m23 r29", f"|- ( {C2} -> ( ( reverse ` {PK} ) ++ "
         f"( reverse ` {S} ) ) = ( ( {R} substr <. {J} , {L} >. ) ++ "
         f"( {R} prefix {J} ) ) )"),
        ("m25", "3eqtrd", "m15 m21 m24"),
        ("m26", "cshwswrdpfx", "", f"|- ( ( {R} e. Word V /\\ "
         f"{J} e. ( 0 ... {LR} ) ) -> ( {R} cyclShift {J} ) = ( ( {R} substr "
         f"<. {J} , {LR} >. ) ++ ( {R} prefix {J} ) ) )"),
        ("m27", "syl2anc", "r2 r8 m26"),
        ("m28", "opeq2d", "r4", f"|- ( {C2} -> <. {J} , {LR} >. = "
         f"<. {J} , {L} >. )"),
        ("m29", "oveq2d", "m28", f"|- ( {C2} -> ( {R} substr <. {J} , {LR} "
         f">. ) = ( {R} substr <. {J} , {L} >. ) )"),
        ("m30", "oveq1d", "m29", f"|- ( {C2} -> ( ( {R} substr <. {J} , {LR} "
         f">. ) ++ ( {R} prefix {J} ) ) = ( ( {R} substr <. {J} , {L} >. ) "
         f"++ ( {R} prefix {J} ) ) )"),
        ("m31", "eqtrd", "m27 m30"),
        ("m32", "eqtr4d", "m25 m31"),
        ("qed", "pm2.61ne", "x9 m32 y9"),
    ],
)

# Cyclic shift of a reversed word.
LS = f"( {L} - {K} )"
cshwrev = thm(
    "cshwrev", "List.rotate__reverse", ROT,
    "A cyclic shift of the reversed word by ` N ` is the reversal of the "
    "cyclic shift of the word by the length minus ` N ` modulo the length.  "
    "Compare ~ revcshw .",
    f"|- ( {P2} -> ( {R} cyclShift N ) = ( reverse ` ( W cyclShift {LS} ) "
    ") )",
    [
        ("a1", "simpl", "", f"|- ( {P2} -> {WV} )"),
        ("a2", "simpr", "", f"|- ( {P2} -> N e. ZZ )"),
        ("a3", "revcl", "", f"|- ( {WV} -> {R} e. Word V )"),
        ("a4", "syl", "a1 a3"),
        ("a5", "revcshw", "", f"|- ( ( {R} e. Word V /\\ N e. ZZ ) -> "
         f"{goal(R)} )"),
        ("a6", "syl2anc", "a4 a2 a5"),
        ("a7", "revrev", "", f"|- ( {WV} -> ( reverse ` {R} ) = W )"),
        ("a8", "syl", "a1 a7"),
        ("a9", "revlen", "", f"|- ( {WV} -> {LR} = {L} )"),
        ("a10", "syl", "a1 a9"),
        ("a11", "oveq2d", "a10", f"|- ( {P2} -> ( N mod {LR} ) = {K} )"),
        ("a12", "oveq12d", "a10 a11", f"|- ( {P2} -> ( {LR} - "
         f"( N mod {LR} ) ) = {LS} )"),
        ("a13", "oveq12d", "a8 a12", f"|- ( {P2} -> ( ( reverse ` {R} ) "
         f"cyclShift ( {LR} - ( N mod {LR} ) ) ) = ( W cyclShift {LS} ) )"),
        ("a14", "eqtrd", "a6 a13"),
        ("a15", "fveq2d", "a14", f"|- ( {P2} -> ( reverse ` ( reverse ` "
         f"( {R} cyclShift N ) ) ) = ( reverse ` ( W cyclShift {LS} ) ) )"),
        ("a16", "cshwcl", "", f"|- ( {R} e. Word V -> ( {R} cyclShift N ) "
         "e. Word V )"),
        ("a17", "syl", "a4 a16"),
        ("a18", "revrev", "", f"|- ( ( {R} cyclShift N ) e. Word V -> "
         f"( reverse ` ( reverse ` ( {R} cyclShift N ) ) ) = "
         f"( {R} cyclShift N ) )"),
        ("a19", "syl", "a17 a18"),
        ("qed", "eqtr3d", "a19 a15"),
    ],
)

ALL = [swrdpfxcct, revcshw, cshwrev]
