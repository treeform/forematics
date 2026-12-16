"""Lagrange's theorem along injective and surjective group homomorphisms."""
AUTHOR = "opus"
CARD = "Mathlib.GroupTheory.Coset.Card"
IDX = "Mathlib.GroupTheory.Index"
HB = ("b", "|- B = ( Base ` G )")
HC = ("c", "|- C = ( Base ` H )")
FH = "F e. ( G GrpHom H )"
K = "( `' F \" { ( 0g ` H ) } )"
R = f"( G ~QG {K} )"
Q = f"( G /s {R} )"
HBB, HCC, HK = "( # ` B )", "( # ` C )", f"( # ` {K} )"
QB = f"( B /. {R} )"

C1 = f"( {FH} /\\ F : B -1-1-> C /\\ C e. Fin )"
lagghmf1 = dict(
    label="lagghmf1", lean="Subgroup.card__dvd__of__injective", module=CARD,
    text="If there is an injective group homomorphism into a finite group, "
    "the order of its domain divides the order of the finite group.  "
    "Compare ~ lagsubg .",
    hyps=[HB, HC],
    concl=f"|- ( {C1} -> {HBB} || {HCC} )",
    steps=[
        ("f", "simp1", "", f"|- ( {C1} -> {FH} )"),
        ("i", "simp2", "", f"|- ( {C1} -> F : B -1-1-> C )"),
        ("fi", "simp3", "", f"|- ( {C1} -> C e. Fin )"),
        ("r0", "ghmrn", "", f"|- ( {FH} -> ran F e. ( SubGrp ` H ) )"),
        ("r", "syl", "f r0"),
        ("l0", "lagsubg", "c", "|- ( ( ran F e. ( SubGrp ` H ) /\\ "
         f"C e. Fin ) -> ( # ` ran F ) || {HCC} )"),
        ("l", "syl2anc", "r fi l0"),
        ("o0", "f1f1orn", "",
         "|- ( F : B -1-1-> C -> F : B -1-1-onto-> ran F )"),
        ("o", "syl", "i o0"),
        ("bv", "fvexi", "b", "|- B e. _V"),
        ("e0", "f1oeng", "",
         "|- ( ( B e. _V /\\ F : B -1-1-onto-> ran F ) -> B ~~ ran F )"),
        ("e", "sylancr", "bv o e0"),
        ("h0", "hasheni", "", f"|- ( B ~~ ran F -> {HBB} = ( # ` ran F ) )"),
        ("h", "syl", "e h0"),
        ("qed", "eqbrtrd", "h l"),
    ],
)

C2 = f"( {FH} /\\ F : B -onto-> C /\\ B e. Fin )"
lagghmfo = dict(
    label="lagghmfo", lean="Subgroup.card__dvd__of__surjective", module=IDX,
    text="The image of a finite group under a surjective group "
    "homomorphism has an order dividing the order of the group.  The proof "
    "uses the first isomorphism theorem ~ gicqusker and ~ lagsubg2 .",
    hyps=[HB, HC],
    concl=f"|- ( {C2} -> {HCC} || {HBB} )",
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
        ("cz", "nn0zd", "cn"),
        ("kb0", "subgss", "b", f"|- ( {K} e. ( SubGrp ` G ) -> {K} C_ B )"),
        ("kb", "syl", "ks kb0"),
        ("kf0", "ssfi", "",
         f"|- ( ( B e. Fin /\\ {K} C_ B ) -> {K} e. Fin )"),
        ("kf", "syl2anc", "fi kb kf0"),
        ("kn1", "hashcl", "", f"|- ( {K} e. Fin -> {HK} e. NN0 )"),
        ("kc", "syl", "kf kn1"),
        ("kz", "nn0zd", "kc"),
        ("dv0", "dvdsmul1", "", f"|- ( ( {HCC} e. ZZ /\\ {HK} e. ZZ ) -> "
         f"{HCC} || ( {HCC} x. {HK} ) )"),
        ("dv", "syl2anc", "cz kz dv0"),
        ("qed", "breqtrrd", "dv lg2"),
    ],
)

ALL = [lagghmf1, lagghmfo]
