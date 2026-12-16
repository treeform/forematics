"""Cyclic groups: generators, orders and homomorphisms, from Mathlib."""
AUTHOR = "opus"
CB = "Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic"
CS = "Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup"
CY = "Mathlib.GroupTheory.SpecificGroups.Cyclic"
HB = ("b", "|- B = ( Base ` G )")
HO = ("o", "|- O = ( od ` G )")
HT = ("t", "|- .x. = ( .g ` G )")
TG = "( .g ` G )"
HBB = "( # ` B )"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def lift(name, src, ctxs, concl):
    """Returns adantr steps carrying a fact through growing contexts."""
    out, prev = [], src
    for i, ctx in enumerate(ctxs):
        step = name if i == len(ctxs) - 1 else f"{name}{i}"
        out.append((step, "adantr", prev, f"|- ( {ctx} -> {concl} )"))
        prev = step
    return out


EE = f"{{ y e. B | ran ( n e. ZZ |-> ( n {TG} y ) ) = B }}"
PH = "( G e. Grp /\\ B e. Fin )"
OX = "( O ` x )"
iscygod = dict(
    label="iscygod", lean="isCyclic__iff__exists__orderOf__eq__natCard",
    module=CS,
    text="A finite group is cyclic iff it has an element whose order is "
    "the order of the group.  Compare ~ cyggenod and ~ iscygodd .",
    hyps=[HB, HO],
    concl=f"|- ( {PH} -> ( G e. CycGrp <-> E. x e. B {OX} = {HBB} ) )",
    dvlines=dvs(("n", "x", "y"), ("B", "G", "O")) + ["$d n x y $."],
    steps=[
        eqid("t", TG),
        eqid("ee", EE),
        ("c2", "iscyg2", "b t ee",
         f"|- ( G e. CycGrp <-> ( G e. Grp /\\ {EE} =/= (/) ) )"),
        ("g", "simpl", "", f"|- ( {PH} -> G e. Grp )"),
        ("ba", "biantrurd", "g", f"|- ( {PH} -> ( {EE} =/= (/) <-> "
         f"( G e. Grp /\\ {EE} =/= (/) ) ) )"),
        ("c3", "bitr4id", "c2 ba"),
        ("n0", "n0", "", f"|- ( {EE} =/= (/) <-> E. x x e. {EE} )"),
        ("c4", "bitrdi", "c3 n0"),
        ("cg", "cyggenod", "b t ee o", f"|- ( {PH} -> ( x e. {EE} <-> "
         f"( x e. B /\\ {OX} = {HBB} ) ) )"),
        ("ce", "exbidv", "cg", f"|- ( {PH} -> ( E. x x e. {EE} <-> "
         f"E. x ( x e. B /\\ {OX} = {HBB} ) ) )"),
        ("c5", "bitrd", "c4 ce"),
        ("dr", "df-rex", "", f"|- ( E. x e. B {OX} = {HBB} <-> "
         f"E. x ( x e. B /\\ {OX} = {HBB} ) )"),
        ("qed", "bitr4di", "c5 dr"),
    ],
)

HK = ("k", "|- K = ( mrCls ` ( SubGrp ` G ) )")
RN = f"ran ( n e. ZZ |-> ( n {TG} x ) )"
iscygmrc = dict(
    label="iscygmrc", lean="isCyclic__iff__exists__zpowers__eq__top",
    module=CS,
    text="A group is cyclic iff it is generated, as a subgroup, by one of "
    "its elements.  Compare ~ iscyg and ~ cycsubg2 .",
    hyps=[HB, HK],
    concl="|- ( G e. CycGrp <-> ( G e. Grp /\\ "
    "E. x e. B ( K ` { x } ) = B ) )",
    dvlines=dvs(("n", "x"), ("B", "G", "K")) + ["$d n x $."],
    steps=[
        eqid("t", TG),
        ("cy", "iscyg", "b t",
         f"|- ( G e. CycGrp <-> ( G e. Grp /\\ E. x e. B {RN} = B ) )"),
        eqid("fe", f"( n e. ZZ |-> ( n {TG} x ) )"),
        ("cs", "cycsubg2", "b t fe k", "|- ( ( G e. Grp /\\ x e. B ) -> "
         f"( K ` {{ x }} ) = {RN} )"),
        ("eq", "eqeq1d", "cs", "|- ( ( G e. Grp /\\ x e. B ) -> "
         f"( ( K ` {{ x }} ) = B <-> {RN} = B ) )"),
        ("rb", "rexbidva", "eq"),
        ("pm", "pm5.32i", "rb"),
        ("qed", "bitr4i", "cy pm"),
    ],
)

OXX = "( O ` X )"
C3 = f"( {PH} /\\ ( X e. B /\\ {HBB} <_ {OXX} ) )"
iscygodle = dict(
    label="iscygodle", lean="isCyclic__of__card__le__orderOf", module=CS,
    text="A finite group is cyclic if some element has order at least the "
    "order of the group.  Compare ~ iscygodd .",
    hyps=[HB, HO],
    concl=f"|- ( {C3} -> G e. CycGrp )",
    steps=[
        ("g", "simpll", "", f"|- ( {C3} -> G e. Grp )"),
        ("f", "simplr", "", f"|- ( {C3} -> B e. Fin )"),
        ("x", "simprl", "", f"|- ( {C3} -> X e. B )"),
        ("le", "simprr", "", f"|- ( {C3} -> {HBB} <_ {OXX} )"),
        ("d0", "oddvds2", "b o", "|- ( ( G e. Grp /\\ B e. Fin /\\ X e. B ) "
         f"-> {OXX} || {HBB} )"),
        ("d", "syl3anc", "g f x d0"),
        ("n0", "odcl2", "b o", "|- ( ( G e. Grp /\\ B e. Fin /\\ X e. B ) "
         f"-> {OXX} e. NN )"),
        ("n", "syl3anc", "g f x n0"),
        ("nz", "nnzd", "n"),
        ("nr", "nnred", "n"),
        ("ne", "ne0d", "x", f"|- ( {C3} -> B =/= (/) )"),
        ("hn0", "hashnncl", "",
         f"|- ( B e. Fin -> ( {HBB} e. NN <-> B =/= (/) ) )"),
        ("hn1", "syl", "f hn0"),
        ("hn", "mpbird", "ne hn1"),
        ("hr", "nnred", "hn"),
        ("dl0", "dvdsle", "", f"|- ( ( {OXX} e. ZZ /\\ {HBB} e. NN ) -> "
         f"( {OXX} || {HBB} -> {OXX} <_ {HBB} ) )"),
        ("dl1", "syl2anc", "nz hn dl0"),
        ("dl", "mpd", "d dl1"),
        ("tr0", "letri3", "", f"|- ( ( {OXX} e. RR /\\ {HBB} e. RR ) -> "
         f"( {OXX} = {HBB} <-> ( {OXX} <_ {HBB} /\\ {HBB} <_ {OXX} ) ) )"),
        ("tr", "syl2anc", "nr hr tr0"),
        ("eq", "mpbir2and", "dl le tr"),
        ("qed", "iscygodd", "b o g x eq"),
    ],
)

C4 = f"( G e. Grp /\\ P e. Prime /\\ {HBB} || P )"
cygdvdsprm = dict(
    label="cygdvdsprm", lean="isCyclic__of__card__dvd__prime", module=CS,
    text="A group whose order divides a prime is cyclic.  Compare "
    "~ prmcyg and ~ 0cyg .",
    hyps=[HB],
    concl=f"|- ( {C4} -> G e. CycGrp )",
    steps=[
        ("g", "simp1", "", f"|- ( {C4} -> G e. Grp )"),
        ("p", "simp2", "", f"|- ( {C4} -> P e. Prime )"),
        ("dv", "simp3", "", f"|- ( {C4} -> {HBB} || P )"),
        ("zz0", "dvdszrcl", "",
         f"|- ( {HBB} || P -> ( {HBB} e. ZZ /\\ P e. ZZ ) )"),
        ("zz", "syl", "dv zz0"),
        ("hz", "simpld", "zz"),
        ("bv", "fvexi", "b", "|- B e. _V"),
        ("h00", "hashge0", "", f"|- ( B e. _V -> 0 <_ {HBB} )"),
        ("h0", "ax-mp", "bv h00"),
        ("h0d", "a1i", "h0", f"|- ( {C4} -> 0 <_ {HBB} )"),
        ("nn00", "elnn0z", "",
         f"|- ( {HBB} e. NN0 <-> ( {HBB} e. ZZ /\\ 0 <_ {HBB} ) )"),
        ("nn0", "a1i", "nn00", f"|- ( {C4} -> ( {HBB} e. NN0 <-> "
         f"( {HBB} e. ZZ /\\ 0 <_ {HBB} ) ) )"),
        ("hn0", "mpbir2and", "hz h0d nn0"),
        ("fb0", "hashclb", "",
         f"|- ( B e. _V -> ( B e. Fin <-> {HBB} e. NN0 ) )"),
        ("fb", "ax-mp", "bv fb0"),
        ("f", "sylibr", "hn0 fb"),
        ("n0", "grpbn0", "b", "|- ( G e. Grp -> B =/= (/) )"),
        ("n", "syl", "g n0"),
        ("hn1", "hashnncl", "",
         f"|- ( B e. Fin -> ( {HBB} e. NN <-> B =/= (/) ) )"),
        ("hn2", "syl", "f hn1"),
        ("hn", "mpbird", "n hn2"),
        ("dp0", "dvdsprime", "", f"|- ( ( P e. Prime /\\ {HBB} e. NN ) -> "
         f"( {HBB} || P <-> ( {HBB} = P \\/ {HBB} = 1 ) ) )"),
        ("dp", "syl2anc", "p hn dp0"),
        ("or", "mpbid", "dv dp"),
        ("e1", "eleq1", "",
         f"|- ( {HBB} = P -> ( {HBB} e. Prime <-> P e. Prime ) )"),
        ("e2", "biimprcd", "e1"),
        ("e3", "syl", "p e2"),
        ("pc0", "prmcyg", "b",
         f"|- ( ( G e. Grp /\\ {HBB} e. Prime ) -> G e. CycGrp )"),
        ("pc1", "ex", "pc0"),
        ("pc2", "syl", "g pc1"),
        ("c1", "syld", "e3 pc2"),
        ("h1", "hashen1", "", f"|- ( B e. _V -> ( {HBB} = 1 <-> B ~~ 1o ) )"),
        ("h1a", "ax-mp", "bv h1"),
        ("h1b", "biimpi", "h1a"),
        ("zc0", "0cyg", "b",
         "|- ( ( G e. Grp /\\ B ~~ 1o ) -> G e. CycGrp )"),
        ("zc1", "ex", "zc0"),
        ("zc2", "syl", "g zc1"),
        ("c2", "syl5", "h1b zc2"),
        ("jo", "jaod", "c1 c2"),
        ("qed", "mpd", "or jo"),
    ],
)

HE3 = ("e", "|- E = { x e. B | ran ( n e. ZZ |-> ( n .x. x ) ) = B }")
C5 = "( G e. Grp /\\ X e. E /\\ -. B e. Fin )"
IFB = f"if ( B e. Fin , {HBB} , 0 )"
cyggenod0 = dict(
    label="cyggenod0",
    lean="Infinite.orderOf__eq__zero__of__forall__mem__zpowers", module=CS,
    text="A generator of an infinite cyclic group has order zero.  Compare "
    "~ cyggenod2 .",
    hyps=[HB, HT, HE3, HO],
    concl=f"|- ( {C5} -> {OXX} = 0 )",
    dvlines=dvs(("n", "x"), ("B", "G", "O", "X", ".x.")) + ["$d n x $."],
    steps=[
        ("ga", "3simpa", "", f"|- ( {C5} -> ( G e. Grp /\\ X e. E ) )"),
        ("c0", "cyggenod2", "b t e o",
         f"|- ( ( G e. Grp /\\ X e. E ) -> {OXX} = {IFB} )"),
        ("c", "syl", "ga c0"),
        ("nf", "simp3", "", f"|- ( {C5} -> -. B e. Fin )"),
        ("i0", "iffalse", "", f"|- ( -. B e. Fin -> {IFB} = 0 )"),
        ("i", "syl", "nf i0"),
        ("qed", "eqtrd", "c i"),
    ],
)

C6 = "( G e. CycGrp /\\ -. B e. Fin )"
cyggex0 = dict(
    label="cyggex0", lean="IsCyclic.exponent__eq__zero__of__infinite",
    module=CY,
    text="An infinite cyclic group has exponent zero.  Compare ~ cyggex2 .",
    hyps=[HB, ("e", "|- E = ( gEx ` G )")],
    concl=f"|- ( {C6} -> E = 0 )",
    steps=[
        ("c0", "cyggex2", "b e", f"|- ( G e. CycGrp -> E = {IFB} )"),
        ("g", "simpl", "", f"|- ( {C6} -> G e. CycGrp )"),
        ("c", "syl", "g c0"),
        ("nf", "simpr", "", f"|- ( {C6} -> -. B e. Fin )"),
        ("i0", "iffalse", "", f"|- ( -. B e. Fin -> {IFB} = 0 )"),
        ("i", "syl", "nf i0"),
        ("qed", "eqtrd", "c i"),
    ],
)

cyggicb = dict(
    label="cyggicb", lean="MulEquiv.isCyclic", module=CB,
    text="Of two isomorphic groups, one is cyclic iff the other is.  "
    "Compare ~ giccyg .",
    hyps=[],
    concl="|- ( G ~=g H -> ( G e. CycGrp <-> H e. CycGrp ) )",
    steps=[
        ("a", "giccyg", "",
         "|- ( G ~=g H -> ( G e. CycGrp -> H e. CycGrp ) )"),
        ("s", "gicsym", "", "|- ( G ~=g H -> H ~=g G )"),
        ("b0", "giccyg", "",
         "|- ( H ~=g G -> ( H e. CycGrp -> G e. CycGrp ) )"),
        ("b", "syl", "s b0"),
        ("qed", "impbid", "a b"),
    ],
)

FH = "F e. ( G GrpHom G )"
K0 = f"( G e. CycGrp /\\ {FH} )"
GEN = "A. y e. B E. n e. ZZ y = ( n .x. g )"
K1 = f"( {K0} /\\ g e. B )"
K2 = f"( {K1} /\\ {GEN} )"
K3 = f"( {K2} /\\ m e. ZZ )"
FG = "( F ` g ) = ( m .x. g )"
K4 = f"( {K3} /\\ {FG} )"
K5 = f"( {K4} /\\ x e. B )"
K6 = f"( {K5} /\\ k e. ZZ )"
XE = "x = ( k .x. g )"
K7 = f"( {K6} /\\ {XE} )"
ALLX = "A. x e. B ( F ` x ) = ( m .x. x )"
cygghmend = dict(
    label="cygghmend", lean="MonoidHom.map__cyclic", module=CB,
    text="Every endomorphism of a cyclic group is multiplication by a "
    "fixed integer.",
    hyps=[HB, HT],
    concl=f"|- ( {K0} -> E. m e. ZZ {ALLX} )",
    dvlines=dvs(("g", "k", "m", "n", "x", "y"), ("B", "F", "G", ".x."))
    + ["$d g k m n x y $."],
    steps=[
        ("f0", "simpr", "", f"|- ( {K0} -> {FH} )"),
        ("c0", "simpl", "", f"|- ( {K0} -> G e. CycGrp )"),
        ("gg0", "cyggrp", "", "|- ( G e. CycGrp -> G e. Grp )"),
        ("gg", "syl", "c0 gg0"),
        *lift("f7", "f0", [K1, K2, K3, K4, K5, K6, K7], FH),
        *lift("g7", "gg", [K1, K2, K3, K4, K5, K6, K7], "G e. Grp"),
        ("gb1", "simpr", "", f"|- ( {K1} -> g e. B )"),
        *lift("gb7", "gb1", [K2, K3, K4, K5, K6, K7], "g e. B"),
        ("m3", "simpr", "", f"|- ( {K3} -> m e. ZZ )"),
        *lift("m7", "m3", [K4, K5, K6, K7], "m e. ZZ"),
        ("fg4", "simpr", "", f"|- ( {K4} -> {FG} )"),
        *lift("fg7", "fg4", [K5, K6, K7], FG),
        ("k6", "simpr", "", f"|- ( {K6} -> k e. ZZ )"),
        *lift("k7", "k6", [K7], "k e. ZZ"),
        ("xe7", "simpr", "", f"|- ( {K7} -> {XE} )"),
        ("s1", "fveq2d", "xe7",
         f"|- ( {K7} -> ( F ` x ) = ( F ` ( k .x. g ) ) )"),
        ("s20", "ghmmulg", "b t t", f"|- ( ( {FH} /\\ k e. ZZ /\\ g e. B ) "
         "-> ( F ` ( k .x. g ) ) = ( k .x. ( F ` g ) ) )"),
        ("s2", "syl3anc", "f7 k7 gb7 s20"),
        ("s3", "oveq2d", "fg7", f"|- ( {K7} -> ( k .x. ( F ` g ) ) = "
         "( k .x. ( m .x. g ) ) )"),
        ("s4c", "3jca", "k7 m7 gb7",
         f"|- ( {K7} -> ( k e. ZZ /\\ m e. ZZ /\\ g e. B ) )"),
        ("s40", "mulgass", "b t", "|- ( ( G e. Grp /\\ ( k e. ZZ /\\ "
         "m e. ZZ /\\ g e. B ) ) -> ( ( k x. m ) .x. g ) = "
         "( k .x. ( m .x. g ) ) )"),
        ("s4", "syl2anc", "g7 s4c s40"),
        ("kc", "zcnd", "k7"),
        ("mc", "zcnd", "m7"),
        ("s5", "mulcomd", "kc mc"),
        ("s5o", "oveq1d", "s5", f"|- ( {K7} -> ( ( k x. m ) .x. g ) = "
         "( ( m x. k ) .x. g ) )"),
        ("s6c", "3jca", "m7 k7 gb7",
         f"|- ( {K7} -> ( m e. ZZ /\\ k e. ZZ /\\ g e. B ) )"),
        ("s60", "mulgass", "b t", "|- ( ( G e. Grp /\\ ( m e. ZZ /\\ "
         "k e. ZZ /\\ g e. B ) ) -> ( ( m x. k ) .x. g ) = "
         "( m .x. ( k .x. g ) ) )"),
        ("s6", "syl2anc", "g7 s6c s60"),
        ("s7", "oveq2d", "xe7",
         f"|- ( {K7} -> ( m .x. x ) = ( m .x. ( k .x. g ) ) )"),
        ("e1", "eqtrd", "s1 s2"),
        ("e2", "eqtrd", "e1 s3"),
        ("e3", "eqtr4d", "e2 s4"),
        ("e4", "eqtrd", "e3 s5o"),
        ("e5", "eqtrd", "e4 s6"),
        ("e6", "eqtr4d", "e5 s7"),
        ("r6", "ex", "e6"),
        ("r5", "rexlimdva", "r6", f"|- ( {K5} -> ( E. k e. ZZ {XE} -> "
         "( F ` x ) = ( m .x. x ) ) )"),
        ("gen2", "simpr", "", f"|- ( {K2} -> {GEN} )"),
        *lift("gen5", "gen2", [K3, K4, K5], GEN),
        ("xb5", "simpr", "", f"|- ( {K5} -> x e. B )"),
        ("q1", "eqeq1", "",
         "|- ( y = x -> ( y = ( n .x. g ) <-> x = ( n .x. g ) ) )"),
        ("q2", "rexbidv", "q1", "|- ( y = x -> ( E. n e. ZZ y = "
         "( n .x. g ) <-> E. n e. ZZ x = ( n .x. g ) ) )"),
        ("q3", "rspcv", "q2",
         f"|- ( x e. B -> ( {GEN} -> E. n e. ZZ x = ( n .x. g ) ) )"),
        ("q4", "syl", "xb5 q3"),
        ("q5", "mpd", "gen5 q4"),
        ("w1", "oveq1", "", "|- ( n = k -> ( n .x. g ) = ( k .x. g ) )"),
        ("w2", "eqeq2d", "w1", "|- ( n = k -> ( x = ( n .x. g ) <-> "
         f"{XE} ) )"),
        ("w3", "cbvrexvw", "w2", "|- ( E. n e. ZZ x = ( n .x. g ) <-> "
         f"E. k e. ZZ {XE} )"),
        ("q6", "sylib", "q5 w3"),
        ("r4", "mpd", "q6 r5"),
        ("a4", "ralrimiva", "r4"),
        ("a3", "ex", "a4"),
        ("a2", "reximdva", "a3", f"|- ( {K2} -> ( E. m e. ZZ {FG} -> "
         f"E. m e. ZZ {ALLX} ) )"),
        ("bb", "eqid", "", "|- B = B"),
        ("ff0", "ghmf", "b b", f"|- ( {FH} -> F : B --> B )"),
        *lift("f2", "f0", [K1, K2], FH),
        ("ff", "syl", "f2 ff0"),
        *lift("gb2", "gb1", [K2], "g e. B"),
        ("fgb", "ffvelcdmd", "ff gb2"),
        ("u1", "eqeq1", "", "|- ( y = ( F ` g ) -> ( y = ( n .x. g ) <-> "
         "( F ` g ) = ( n .x. g ) ) )"),
        ("u2", "rexbidv", "u1", "|- ( y = ( F ` g ) -> ( E. n e. ZZ y = "
         "( n .x. g ) <-> E. n e. ZZ ( F ` g ) = ( n .x. g ) ) )"),
        ("u3", "rspcv", "u2", f"|- ( ( F ` g ) e. B -> ( {GEN} -> "
         "E. n e. ZZ ( F ` g ) = ( n .x. g ) ) )"),
        ("u4", "syl", "fgb u3"),
        ("u5", "mpd", "gen2 u4"),
        ("v1", "oveq1", "", "|- ( n = m -> ( n .x. g ) = ( m .x. g ) )"),
        ("v2", "eqeq2d", "v1", "|- ( n = m -> ( ( F ` g ) = ( n .x. g ) "
         f"<-> {FG} ) )"),
        ("v3", "cbvrexvw", "v2", "|- ( E. n e. ZZ ( F ` g ) = ( n .x. g ) "
         f"<-> E. m e. ZZ {FG} )"),
        ("u6", "sylib", "u5 v3"),
        ("a1", "mpd", "u6 a2"),
        ("a0", "ex", "a1"),
        ("w", "rexlimdva", "a0", f"|- ( {K0} -> ( E. g e. B {GEN} -> "
         f"E. m e. ZZ {ALLX} ) )"),
        ("cy", "iscyg3", "b t", "|- ( G e. CycGrp <-> ( G e. Grp /\\ "
         f"E. g e. B {GEN} ) )"),
        ("cy1", "biimpi", "cy"),
        ("cy2", "syl", "c0 cy1"),
        ("cy3", "simprd", "cy2"),
        ("qed", "mpd", "cy3 w"),
    ],
)

ALL = [
    iscygod, iscygmrc, iscygodle, cygdvdsprm, cyggenod0, cyggex0, cyggicb,
    cygghmend,
]
