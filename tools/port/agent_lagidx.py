"""The index as a quotient of orders, and orders of kernels and ranges of
homomorphisms of finite groups, from Mathlib's GroupTheory.Index."""
AUTHOR = "opus"
IDX = "Mathlib.GroupTheory.Index"
HX, HYY = "( # ` X )", "( # ` Y )"
QS = "( X /. .~ )"
HQ = f"( # ` {QS} )"
P = "( Y e. ( SubGrp ` G ) /\\ X e. Fin )"

lagidxdiv = dict(
    label="lagidxdiv", lean="Subgroup.index__eq__card__div", module=IDX,
    text="The index of a subgroup of a finite group is the order of the "
    "group divided by the order of the subgroup.  Compare ~ lagsubg2 .",
    hyps=[("b", "|- X = ( Base ` G )"), ("r", "|- .~ = ( G ~QG Y )")],
    concl=f"|- ( {P} -> {HQ} = ( {HX} / {HYY} ) )",
    steps=[
        ("s", "simpl", "", f"|- ( {P} -> Y e. ( SubGrp ` G ) )"),
        ("f", "simpr", "", f"|- ( {P} -> X e. Fin )"),
        ("lg", "lagsubg2", "b r s f",
         f"|- ( {P} -> {HX} = ( {HQ} x. {HYY} ) )"),
        ("xn0", "hashcl", "", f"|- ( X e. Fin -> {HX} e. NN0 )"),
        ("xn", "syl", "f xn0"),
        ("xc", "nn0cnd", "xn"),
        ("dv0", "lagidxdvds", "b r", f"|- ( {P} -> {HQ} || {HX} )"),
        ("z0", "dvdszrcl", "", f"|- ( {HQ} || {HX} -> ( {HQ} e. ZZ /\\ "
         f"{HX} e. ZZ ) )"),
        ("z1", "syl", "dv0 z0"),
        ("z", "simpld", "z1"),
        ("qc", "zcnd", "z"),
        ("ss0", "subgss", "b", "|- ( Y e. ( SubGrp ` G ) -> Y C_ X )"),
        ("ss", "syl", "s ss0"),
        ("yf0", "ssfi", "", "|- ( ( X e. Fin /\\ Y C_ X ) -> Y e. Fin )"),
        ("yf", "syl2anc", "f ss yf0"),
        ("ze", "eqid", "", "|- ( 0g ` G ) = ( 0g ` G )"),
        ("y00", "subg0cl", "ze", "|- ( Y e. ( SubGrp ` G ) -> "
         "( 0g ` G ) e. Y )"),
        ("y0", "syl", "s y00"),
        ("yne", "ne0d", "y0"),
        ("yn0", "hashnncl", "", f"|- ( Y e. Fin -> ( {HYY} e. NN <-> "
         "Y =/= (/) ) )"),
        ("yn1", "syl", "yf yn0"),
        ("yn", "mpbird", "yne yn1"),
        ("yc", "nncnd", "yn"),
        ("y1", "nnne0d", "yn"),
        ("d0", "divmul3", "", f"|- ( ( {HX} e. CC /\\ {HQ} e. CC /\\ "
         f"( {HYY} e. CC /\\ {HYY} =/= 0 ) ) -> ( ( {HX} / {HYY} ) = {HQ} "
         f"<-> {HX} = ( {HQ} x. {HYY} ) ) )"),
        ("d1", "syl112anc", "xc qc yc y1 d0"),
        ("d", "mpbird", "lg d1"),
        ("qed", "eqcomd", "d"),
    ],
)

FH = "F e. ( G GrpHom H )"
K = "( `' F \" { ( 0g ` H ) } )"
R = f"( G ~QG {K} )"
Q = f"( G /s {R} )"
HBB, HCC, HK = "( # ` B )", "( # ` C )", f"( # ` {K} )"
QB = f"( B /. {R} )"
C2 = f"( {FH} /\\ F : B -onto-> C /\\ B e. Fin )"
lagghmker = dict(
    label="lagghmker", lean="Subgroup.card__ker__mul__card__of__surjective",
    module=IDX,
    text="For a surjective homomorphism of finite groups, the order of the "
    "kernel times the order of the image is the order of the domain.  "
    "Compare ~ lagghmfo .",
    hyps=[("b", "|- B = ( Base ` G )"), ("c", "|- C = ( Base ` H )")],
    concl=f"|- ( {C2} -> ( {HK} x. {HCC} ) = {HBB} )",
    steps=[
        ("f", "simp1", "", f"|- ( {C2} -> {FH} )"),
        ("o", "simp2", "", f"|- ( {C2} -> F : B -onto-> C )"),
        ("fi", "simp3", "", f"|- ( {C2} -> B e. Fin )"),
        ("z", "eqid", "", "|- ( 0g ` H ) = ( 0g ` H )"),
        ("ke", "eqid", "", f"|- {K} = {K}"),
        ("qe", "eqid", "", f"|- {Q} = {Q}"),
        ("rn0", "forn", "", "|- ( F : B -onto-> C -> ran F = C )"),
        ("rn1", "syl", "o rn0"),
        ("rn", "eqtrdi", "rn1 c", f"|- ( {C2} -> ran F = ( Base ` H ) )"),
        ("gi", "gicqusker", "z f ke qe rn", f"|- ( {C2} -> {Q} ~=g H )"),
        ("bq", "eqid", "", f"|- ( Base ` {Q} ) = ( Base ` {Q} )"),
        ("en0", "gicen", "bq c",
         f"|- ( {Q} ~=g H -> ( Base ` {Q} ) ~~ C )"),
        ("en", "syl", "gi en0"),
        ("h0", "hasheni", "", f"|- ( ( Base ` {Q} ) ~~ C -> "
         f"( # ` ( Base ` {Q} ) ) = {HCC} )"),
        ("h", "syl", "en h0"),
        ("qq", "eqidd", "", f"|- ( {C2} -> {Q} = {Q} )"),
        ("bb", "a1i", "b", f"|- ( {C2} -> B = ( Base ` G ) )"),
        ("rv", "ovexd", "", f"|- ( {C2} -> {R} e. _V )"),
        ("g0", "ghmgrp1", "", f"|- ( {FH} -> G e. Grp )"),
        ("g", "syl", "f g0"),
        ("qb", "qusbas", "qq bb rv g",
         f"|- ( {C2} -> {QB} = ( Base ` {Q} ) )"),
        ("hq0", "fveq2d", "qb",
         f"|- ( {C2} -> ( # ` {QB} ) = ( # ` ( Base ` {Q} ) ) )"),
        ("hq", "eqtrd", "hq0 h"),
        ("kn0", "ghmker", "z", f"|- ( {FH} -> {K} e. ( NrmSGrp ` G ) )"),
        ("kn", "syl", "f kn0"),
        ("ks0", "nsgsubg", "", f"|- ( {K} e. ( NrmSGrp ` G ) -> "
         f"{K} e. ( SubGrp ` G ) )"),
        ("ks", "syl", "kn ks0"),
        ("re", "eqid", "", f"|- {R} = {R}"),
        ("lg", "lagsubg2", "b re ks fi",
         f"|- ( {C2} -> {HBB} = ( ( # ` {QB} ) x. {HK} ) )"),
        ("m", "oveq1d", "hq",
         f"|- ( {C2} -> ( ( # ` {QB} ) x. {HK} ) = ( {HCC} x. {HK} ) )"),
        ("lg2", "eqtrd", "lg m"),
        ("cf0", "fofi", "",
         "|- ( ( B e. Fin /\\ F : B -onto-> C ) -> C e. Fin )"),
        ("cf", "syl2anc", "fi o cf0"),
        ("cn0", "hashcl", "", f"|- ( C e. Fin -> {HCC} e. NN0 )"),
        ("cn", "syl", "cf cn0"),
        ("cc", "nn0cnd", "cn"),
        ("kb0", "subgss", "b", f"|- ( {K} e. ( SubGrp ` G ) -> {K} C_ B )"),
        ("kb", "syl", "ks kb0"),
        ("kf0", "ssfi", "",
         f"|- ( ( B e. Fin /\\ {K} C_ B ) -> {K} e. Fin )"),
        ("kf", "syl2anc", "fi kb kf0"),
        ("kn1", "hashcl", "", f"|- ( {K} e. Fin -> {HK} e. NN0 )"),
        ("kc0", "syl", "kf kn1"),
        ("kc", "nn0cnd", "kc0"),
        ("mc", "mulcomd", "kc cc", f"|- ( {C2} -> ( {HK} x. {HCC} ) = "
         f"( {HCC} x. {HK} ) )"),
        ("qed", "eqtr4d", "mc lg2"),
    ],
)

C3 = f"( {FH} /\\ B e. Fin )"
HR = "( H |`s ran F )"
BR = f"( Base ` {HR} )"
lagghmrn = dict(
    label="lagghmrn", lean="Subgroup.card__range__dvd", module=IDX,
    text="The order of the range of a homomorphism from a finite group "
    "divides the order of the group.  Compare ~ lagghmfo .",
    hyps=[("b", "|- B = ( Base ` G )")],
    concl=f"|- ( {C3} -> ( # ` ran F ) || {HBB} )",
    steps=[
        ("f", "simpl", "", f"|- ( {C3} -> {FH} )"),
        ("fi", "simpr", "", f"|- ( {C3} -> B e. Fin )"),
        ("rs0", "ghmrn", "", f"|- ( {FH} -> ran F e. ( SubGrp ` H ) )"),
        ("rs", "syl", "f rs0"),
        ("ss0", "ssid", "", "|- ran F C_ ran F"),
        ("ss", "a1i", "ss0", f"|- ( {C3} -> ran F C_ ran F )"),
        ("he", "eqid", "", f"|- {HR} = {HR}"),
        ("rb0", "resghm2b", "he", "|- ( ( ran F e. ( SubGrp ` H ) /\\ "
         f"ran F C_ ran F ) -> ( {FH} <-> F e. ( G GrpHom {HR} ) ) )"),
        ("rb", "syl2anc", "rs ss rb0"),
        ("f2", "mpbid", "f rb"),
        ("ce", "eqid", "", "|- ( Base ` H ) = ( Base ` H )"),
        ("ff0", "ghmf", "b ce", f"|- ( {FH} -> F : B --> ( Base ` H ) )"),
        ("ff", "syl", "f ff0"),
        ("fn0", "ffn", "", "|- ( F : B --> ( Base ` H ) -> F Fn B )"),
        ("fn", "syl", "ff fn0"),
        ("fo0", "dffn4", "", "|- ( F Fn B <-> F : B -onto-> ran F )"),
        ("fo", "sylib", "fn fo0"),
        ("sb0", "subgbas", "he", f"|- ( ran F e. ( SubGrp ` H ) -> "
         f"ran F = {BR} )"),
        ("sb", "syl", "rs sb0"),
        ("fq0", "foeq3", "", f"|- ( ran F = {BR} -> ( F : B -onto-> ran F "
         f"<-> F : B -onto-> {BR} ) )"),
        ("fq", "syl", "sb fq0"),
        ("fo2", "mpbid", "fo fq"),
        ("bre", "eqid", "", f"|- {BR} = {BR}"),
        ("l0", "lagghmfo", "b bre", f"|- ( ( F e. ( G GrpHom {HR} ) /\\ "
         f"F : B -onto-> {BR} /\\ B e. Fin ) -> ( # ` {BR} ) || {HBB} )"),
        ("l", "syl3anc", "f2 fo2 fi l0"),
        ("h", "fveq2d", "sb", f"|- ( {C3} -> ( # ` ran F ) = "
         f"( # ` {BR} ) )"),
        ("qed", "eqbrtrd", "h l"),
    ],
)

ALL = [lagidxdiv, lagghmker, lagghmrn]
