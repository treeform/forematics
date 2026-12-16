"""Membership in spans with one added vector and in spans of triples."""
AUTHOR = "opus"
SPAN = "Mathlib.LinearAlgebra.Span.Defs"
HYPS = {
    "v": "|- V = ( Base ` W )",
    "p": "|- .+ = ( +g ` W )",
    "m": "|- .- = ( -g ` W )",
    "t": "|- .x. = ( .s ` W )",
    "f": "|- F = ( Scalar ` W )",
    "k": "|- K = ( Base ` F )",
    "i": "|- I = ( invg ` F )",
    "n": "|- N = ( LSpan ` W )",
    "w": "|- ( ph -> W e. LMod )",
    "x": "|- ( ph -> X e. V )",
    "y": "|- ( ph -> Y e. V )",
    "zv": "|- ( ph -> Z e. V )",
    "uv": "|- ( ph -> U C_ V )",
}


def thm(label, lean, module, text, hyps, concl, steps, dvlines=None):
    """Packs one module theorem in deduction form."""
    d = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )
    if dvlines:
        d["dvlines"] = dvlines
    return d


def dvs(bound, others):
    """Returns distinct variable lines for bound variables."""
    b = " ".join(bound)
    lines = [f"$d {b} $."] if len(bound) > 1 else []
    return lines + [f"$d {b} {v} $." for v in others.split()]


NU = "( N ` U )"
KY = "( k .x. Y )"
IK = "( ( I ` k ) .x. Y )"
IJ = "( ( I ` j ) .x. Y )"
EK = f"E. z e. {NU} X = ( {KY} .+ z )"
C = "( ph /\\ k e. K )"
D = f"( {C} /\\ z e. {NU} )"
SUB = f"( X .- {KY} )"
lspsnunel2 = thm(
    "lspsnunel2", "Submodule.mem__span__insert'", SPAN,
    "A vector is in the span of a set with one more vector iff adding some "
    "scalar multiple of the added vector to it gives an element of the span "
    "of the set.  Compare ~ lspsnunel .",
    "v p m t f k i n w x y uv",
    f"( X e. ( N ` ( {{ Y }} u. U ) ) <-> E. k e. K ( X .+ {KY} ) e. {NU} )",
    [
        ("a", "lspsnunel", "v p f k t n w y uv",
         f"|- ( ph -> ( X e. ( N ` ( {{ Y }} u. U ) ) <-> E. k e. K {EK} ) )"),
        ("dw", "ad2antrr", "w", f"|- ( {D} -> W e. LMod )"),
        ("dx", "ad2antrr", "x", f"|- ( {D} -> X e. V )"),
        ("dy", "ad2antrr", "y", f"|- ( {D} -> Y e. V )"),
        ("dk", "simplr", "", f"|- ( {D} -> k e. K )"),
        ("dky0", "lmodvscl", "v f t k", f"|- ( ( W e. LMod /\\ k e. K /\\ "
         f"Y e. V ) -> {KY} e. V )"),
        ("dky", "syl3anc", "dw dk dy dky0"),
        ("ss0", "lspssv", "v n", f"|- ( ( W e. LMod /\\ U C_ V ) -> "
         f"{NU} C_ V )"),
        ("ss1", "syl2anc", "w uv ss0"),
        ("ss", "ad2antrr", "ss1", f"|- ( {D} -> {NU} C_ V )"),
        ("dzn", "simpr", "", f"|- ( {D} -> z e. {NU} )"),
        ("dz", "sseldd", "ss dzn"),
        ("ab0", "lmodabl", "", "|- ( W e. LMod -> W e. Abel )"),
        ("dab", "syl", "dw ab0"),
        ("e10", "ablsubadd", "v p m", f"|- ( ( W e. Abel /\\ ( X e. V /\\ "
         f"{KY} e. V /\\ z e. V ) ) -> ( {SUB} = z <-> ( {KY} .+ z ) = X ) )"),
        ("e1", "syl13anc", "dab dx dky dz e10"),
        ("e2", "eqcom", "", f"|- ( z = {SUB} <-> {SUB} = z )"),
        ("e3", "eqcom", "", f"|- ( X = ( {KY} .+ z ) <-> "
         f"( {KY} .+ z ) = X )"),
        ("e4", "3bitr4g", "e1 e2 e3"),
        ("e5", "rexbidva", "e4", f"|- ( {C} -> ( E. z e. {NU} z = {SUB} "
         f"<-> {EK} ) )"),
        ("rs", "risset", "", f"|- ( {SUB} e. {NU} <-> "
         f"E. z e. {NU} z = {SUB} )"),
        ("e6", "bitr2id", "rs e5", f"|- ( {C} -> ( {EK} <-> "
         f"{SUB} e. {NU} ) )"),
        ("cw", "adantr", "w", f"|- ( {C} -> W e. LMod )"),
        ("ck", "simpr", "", f"|- ( {C} -> k e. K )"),
        ("cx", "adantr", "x", f"|- ( {C} -> X e. V )"),
        ("cy", "adantr", "y", f"|- ( {C} -> Y e. V )"),
        ("sv", "lmodsubvs", "v p m t f k i cw ck cx cy",
         f"|- ( {C} -> {SUB} = ( X .+ {IK} ) )"),
        ("e7", "eleq1d", "sv", f"|- ( {C} -> ( {SUB} e. {NU} <-> "
         f"( X .+ {IK} ) e. {NU} ) )"),
        ("e8", "bitrd", "e6 e7"),
        ("b", "rexbidva", "e8", f"|- ( ph -> ( E. k e. K {EK} <-> "
         f"E. k e. K ( X .+ {IK} ) e. {NU} ) )"),
        ("cv0", "fveq2", "", "|- ( k = j -> ( I ` k ) = ( I ` j ) )"),
        ("cv1", "oveq1d", "cv0", f"|- ( k = j -> {IK} = {IJ} )"),
        ("cv2", "oveq2d", "cv1", f"|- ( k = j -> ( X .+ {IK} ) = "
         f"( X .+ {IJ} ) )"),
        ("cv3", "eleq1d", "cv2", f"|- ( k = j -> ( ( X .+ {IK} ) e. {NU} "
         f"<-> ( X .+ {IJ} ) e. {NU} ) )"),
        ("cv", "cbvrexvw", "cv3", f"|- ( E. k e. K ( X .+ {IK} ) e. {NU} "
         f"<-> E. j e. K ( X .+ {IJ} ) e. {NU} )"),
        ("s0", "oveq1", "", f"|- ( k = ( I ` j ) -> {KY} = {IJ} )"),
        ("s1", "oveq2d", "s0", f"|- ( k = ( I ` j ) -> ( X .+ {KY} ) = "
         f"( X .+ {IJ} ) )"),
        ("s2", "eleq1d", "s1", f"|- ( k = ( I ` j ) -> ( ( X .+ {KY} ) e. "
         f"{NU} <-> ( X .+ {IJ} ) e. {NU} ) )"),
        ("g0", "subgrexinv", "i s2", f"|- ( K e. ( SubGrp ` F ) -> "
         f"( E. j e. K ( X .+ {IJ} ) e. {NU} <-> "
         f"E. k e. K ( X .+ {KY} ) e. {NU} ) )"),
        ("fg0", "lmodfgrp", "f", "|- ( W e. LMod -> F e. Grp )"),
        ("fg", "syl", "w fg0"),
        ("sg0", "subgid", "k", "|- ( F e. Grp -> K e. ( SubGrp ` F ) )"),
        ("sg", "syl", "fg sg0"),
        ("g", "syl", "sg g0"),
        ("c", "bitrid", "cv g", f"|- ( ph -> ( E. k e. K ( X .+ {IK} ) e. "
         f"{NU} <-> E. k e. K ( X .+ {KY} ) e. {NU} ) )"),
        ("qed", "3bitrd", "a b c"),
    ],
    dvs("jkz", "F I K N U V W X Y .+ .- .x. ph"),
)

XY = "{ X , Y }"
NXY = f"( N ` {XY} )"
MZ = "( m .x. Z )"
KL = "( ( k .x. X ) .+ ( l .x. Y ) )"
MPO = f"( k e. K , l e. K |-> {KL} )"
AB = f"{{ v | E. k e. K E. l e. K v = {KL} }}"
EU = f"E. u e. {NXY} A = ( {MZ} .+ u )"
EKL = f"E. k e. K E. l e. K A = ( {MZ} .+ {KL} )"
PS = f"( {KL} .+ {MZ} ) = A"
CM = "( ( ( ph /\\ m e. K ) /\\ k e. K ) /\\ l e. K )"
lsptpel = thm(
    "lsptpel", "Submodule.mem__span__triple", SPAN,
    "A vector is in the span of three vectors iff it is a linear "
    "combination of them.  Compare ~ lspprel .",
    "v p f k t n w x y zv",
    f"( A e. ( N ` {{ X , Y , Z }} ) <-> "
    f"E. k e. K E. l e. K E. m e. K {PS} )",
    [
        ("h1", "df-tp", "", f"|- {{ X , Y , Z }} = ( {XY} u. {{ Z }} )"),
        ("h2", "uncom", "", f"|- ( {XY} u. {{ Z }} ) = "
         f"( {{ Z }} u. {XY} )"),
        ("h3", "eqtri", "h1 h2"),
        ("h4", "fveq2i", "h3", f"|- ( N ` {{ X , Y , Z }} ) = "
         f"( N ` ( {{ Z }} u. {XY} ) )"),
        ("h5", "eleq2i", "h4", f"|- ( A e. ( N ` {{ X , Y , Z }} ) <-> "
         f"A e. ( N ` ( {{ Z }} u. {XY} ) ) )"),
        ("pr", "prssd", "x y", f"|- ( ph -> {XY} C_ V )"),
        ("h6", "lspsnunel", "v p f k t n w zv pr",
         f"|- ( ph -> ( A e. ( N ` ( {{ Z }} u. {XY} ) ) <-> "
         f"E. m e. K {EU} ) )"),
        ("lp", "lsppr", "v p f k t n w x y", f"|- ( ph -> {NXY} = {AB} )"),
        ("me", "eqid", "", f"|- {MPO} = {MPO}"),
        ("rn", "rnmpo", "me", f"|- ran {MPO} = {AB}"),
        ("lp2", "eqtr4di", "lp rn"),
        ("re", "rexeqdv", "lp2", f"|- ( ph -> ( {EU} <-> "
         f"E. u e. ran {MPO} A = ( {MZ} .+ u ) ) )"),
        ("o1", "oveq2", "", f"|- ( u = {KL} -> ( {MZ} .+ u ) = "
         f"( {MZ} .+ {KL} ) )"),
        ("o2", "eqeq2d", "o1", f"|- ( u = {KL} -> ( A = ( {MZ} .+ u ) <-> "
         f"A = ( {MZ} .+ {KL} ) ) )"),
        ("rr0", "rexrnmpo", "me o2", f"|- ( A. k e. K A. l e. K {KL} e. _V "
         f"-> ( E. u e. ran {MPO} A = ( {MZ} .+ u ) <-> {EKL} ) )"),
        ("ov", "ovex", "", f"|- {KL} e. _V"),
        ("rg", "rgen2w", "ov", f"|- A. k e. K A. l e. K {KL} e. _V"),
        ("rr", "ax-mp", "rg rr0"),
        ("r1", "bitrdi", "re rr"),
        ("r2", "rexbidv", "r1", f"|- ( ph -> ( E. m e. K {EU} <-> "
         f"E. m e. K {EKL} ) )"),
        ("cw", "ad3antrrr", "w", f"|- ( {CM} -> W e. LMod )"),
        ("cx", "ad3antrrr", "x", f"|- ( {CM} -> X e. V )"),
        ("cy", "ad3antrrr", "y", f"|- ( {CM} -> Y e. V )"),
        ("cz", "ad3antrrr", "zv", f"|- ( {CM} -> Z e. V )"),
        ("cm", "simpllr", "", f"|- ( {CM} -> m e. K )"),
        ("ck", "simplr", "", f"|- ( {CM} -> k e. K )"),
        ("cl", "simpr", "", f"|- ( {CM} -> l e. K )"),
        ("sc", "lmodvscl", "v f t k", "|- ( ( W e. LMod /\\ m e. K /\\ "
         "Z e. V ) -> ( m .x. Z ) e. V )"),
        ("s1", "syl3anc", "cw cm cz sc"),
        ("sc2", "lmodvscl", "v f t k", "|- ( ( W e. LMod /\\ k e. K /\\ "
         "X e. V ) -> ( k .x. X ) e. V )"),
        ("s2", "syl3anc", "cw ck cx sc2"),
        ("sc3", "lmodvscl", "v f t k", "|- ( ( W e. LMod /\\ l e. K /\\ "
         "Y e. V ) -> ( l .x. Y ) e. V )"),
        ("s3", "syl3anc", "cw cl cy sc3"),
        ("ac", "lmodvacl", "v p", "|- ( ( W e. LMod /\\ ( k .x. X ) e. V "
         f"/\\ ( l .x. Y ) e. V ) -> {KL} e. V )"),
        ("s4", "syl3anc", "cw s2 s3 ac"),
        ("co0", "lmodcom", "v p", f"|- ( ( W e. LMod /\\ {MZ} e. V /\\ "
         f"{KL} e. V ) -> ( {MZ} .+ {KL} ) = ( {KL} .+ {MZ} ) )"),
        ("co", "syl3anc", "cw s1 s4 co0"),
        ("q1", "eqeq2d", "co", f"|- ( {CM} -> ( A = ( {MZ} .+ {KL} ) <-> "
         f"A = ( {KL} .+ {MZ} ) ) )"),
        ("q2", "eqcom", "", f"|- ( A = ( {KL} .+ {MZ} ) <-> {PS} )"),
        ("q3", "bitrdi", "q1 q2"),
        ("q4", "rexbidva", "q3"),
        ("q5", "rexbidva", "q4"),
        ("q6", "rexbidva", "q5", f"|- ( ph -> ( E. m e. K {EKL} <-> "
         f"E. m e. K E. k e. K E. l e. K {PS} ) )"),
        ("t1", "rexcom", "", f"|- ( E. m e. K E. k e. K E. l e. K {PS} <-> "
         f"E. k e. K E. m e. K E. l e. K {PS} )"),
        ("t2", "rexcom", "", f"|- ( E. m e. K E. l e. K {PS} <-> "
         f"E. l e. K E. m e. K {PS} )"),
        ("t3", "rexbii", "t2", f"|- ( E. k e. K E. m e. K E. l e. K {PS} "
         f"<-> E. k e. K E. l e. K E. m e. K {PS} )"),
        ("t4", "bitri", "t1 t3"),
        ("b1", "3bitrd", "h6 r2 q6"),
        ("b2", "bitrdi", "b1 t4"),
        ("qed", "bitrid", "h5 b2"),
    ],
    dvs("klmuv", "A F K N V W X Y Z .+ .x. ph"),
)

ALL = [lspsnunel2, lsptpel]
