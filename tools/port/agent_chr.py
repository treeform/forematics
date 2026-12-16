"""The characteristic of a ring, from Mathlib's CharP files."""
AUTHOR = "opus"
CD = "Mathlib.Algebra.CharP.Defs"
CB = "Mathlib.Algebra.CharP.Basic"
CL = "Mathlib.Algebra.CharP.Lemmas"
C2 = "Mathlib.Algebra.CharP.Two"
HC = ("c", "|- C = ( chr ` R )")
HL = ("l", "|- L = ( ZRHom ` R )")
HZ = ("z", "|- .0. = ( 0g ` R )")
HB = ("b", "|- B = ( Base ` R )")
HU = ("u", "|- .1. = ( 1r ` R )")
HP = ("p", "|- .+ = ( +g ` R )")
HN = ("n", "|- N = ( invg ` R )")
HM = ("m", "|- .- = ( -g ` R )")
T = "( .1. .+ .1. )"
NU = "( N ` .1. )"
GR = "( .g ` R )"


X = "A. x e. NN0 ( ( L ` x ) = .0. <-> N || x )"
RN = "( R e. Ring /\\ N e. NN0 )"
chreq = dict(
    label="chreq", lean="ringChar.eq__iff", module=CD,
    text="A number is the characteristic of a ring iff exactly its "
    "multiples are mapped to zero.  Compare ~ chrdvds .",
    hyps=[HC, HL, HZ],
    concl=f"|- ( {RN} -> ( C = N <-> {X} ) )",
    dvlines=["$d x C $.", "$d x L $.", "$d x N $.", "$d x R $.",
             "$d x .0. $."],
    steps=[
        ("r", "simpl", "", f"|- ( {RN} -> R e. Ring )"),
        ("n", "simpr", "", f"|- ( {RN} -> N e. NN0 )"),
        ("c0", "chrcl", "c", "|- ( R e. Ring -> C e. NN0 )"),
        ("cc", "syl", "r c0"),
        ("de", "dvdsext", "",
         "|- ( ( C e. NN0 /\\ N e. NN0 ) -> "
         "( C = N <-> A. x e. NN0 ( C || x <-> N || x ) ) )"),
        ("d1", "syl2anc", "cc n de"),
        ("rx", "adantr", "r", f"|- ( ( {RN} /\\ x e. NN0 ) -> R e. Ring )"),
        ("x0", "simpr", "", f"|- ( ( {RN} /\\ x e. NN0 ) -> x e. NN0 )"),
        ("xz", "nn0zd", "x0", f"|- ( ( {RN} /\\ x e. NN0 ) -> x e. ZZ )"),
        ("cd", "chrdvds", "c l z",
         "|- ( ( R e. Ring /\\ x e. ZZ ) -> "
         "( C || x <-> ( L ` x ) = .0. ) )"),
        ("cd2", "syl2anc", "rx xz cd"),
        ("bb", "bibi1d", "cd2",
         f"|- ( ( {RN} /\\ x e. NN0 ) -> ( ( C || x <-> N || x ) <-> "
         "( ( L ` x ) = .0. <-> N || x ) ) )"),
        ("ra", "ralbidva", "bb",
         f"|- ( {RN} -> ( A. x e. NN0 ( C || x <-> N || x ) <-> {X} ) )"),
        ("qed", "bitrd", "d1 ra"),
    ],
)

CR = "( chr ` R )"
BR = "( Base ` R )"
chr1 = dict(
    label="chr1", lean="ringChar.ringChar__eq__one", module=CD,
    text="A ring has characteristic one iff it has exactly one element.  "
    "Compare ~ chrnzr and ~ 0ringnnzr .",
    hyps=[HB, HC],
    concl="|- ( R e. Ring -> ( C = 1 <-> ( # ` B ) = 1 ) )",
    steps=[
        ("a", "chrnzr", "",
         f"|- ( R e. Ring -> ( R e. NzRing <-> {CR} =/= 1 ) )"),
        ("ne", "df-ne", "", f"|- ( {CR} =/= 1 <-> -. {CR} = 1 )"),
        ("a2", "bitrdi", "a ne"),
        ("a3", "con2bid", "a2",
         f"|- ( R e. Ring -> ( {CR} = 1 <-> -. R e. NzRing ) )"),
        ("o", "0ringnnzr", "",
         f"|- ( R e. Ring -> ( ( # ` {BR} ) = 1 <-> -. R e. NzRing ) )"),
        ("a4", "bitr4d", "a3 o"),
        ("ce", "eqeq1i", "c", f"|- ( C = 1 <-> {CR} = 1 )"),
        ("bf", "fveq2i", "b", f"|- ( # ` B ) = ( # ` {BR} )"),
        ("be", "eqeq1i", "bf", f"|- ( ( # ` B ) = 1 <-> ( # ` {BR} ) = 1 )"),
        ("qed", "3bitr4g", "a4 ce be"),
    ],
)

RF = "( R e. Ring /\\ B e. Fin )"
chrfinn = dict(
    label="chrfinn", lean="CharP.ringChar__ne__zero__of__finite", module=CL,
    text="A finite ring has positive characteristic.",
    hyps=[HB, HC],
    concl=f"|- ( {RF} -> C e. NN )",
    steps=[
        ("oi", "eqid", "", "|- ( od ` R ) = ( od ` R )"),
        ("ui", "eqid", "", "|- ( 1r ` R ) = ( 1r ` R )"),
        ("cv", "chrval", "oi ui c", "|- ( ( od ` R ) ` ( 1r ` R ) ) = C"),
        ("r", "simpl", "", f"|- ( {RF} -> R e. Ring )"),
        ("g0", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r g0"),
        ("f", "simpr", "", f"|- ( {RF} -> B e. Fin )"),
        ("u0", "ringidcl", "b ui", "|- ( R e. Ring -> ( 1r ` R ) e. B )"),
        ("u", "syl", "r u0"),
        ("od", "odcl2", "b oi",
         "|- ( ( R e. Grp /\\ B e. Fin /\\ ( 1r ` R ) e. B ) -> "
         "( ( od ` R ) ` ( 1r ` R ) ) e. NN )"),
        ("od3", "syl3anc", "g f u od"),
        ("qed", "eqeltrrid", "cv od3"),
    ],
)

DF = "( R e. Domn /\\ B e. Fin )"
chrfiprm = dict(
    label="chrfiprm", lean="CharP.char__is__prime", module=CL,
    text="The characteristic of a finite domain is a prime.  Compare "
    "~ domnchr .",
    hyps=[HB, HC],
    concl=f"|- ( {DF} -> C e. Prime )",
    steps=[
        ("d", "simpl", "", f"|- ( {DF} -> R e. Domn )"),
        ("f", "simpr", "", f"|- ( {DF} -> B e. Fin )"),
        ("dn", "domnnzr", "", "|- ( R e. Domn -> R e. NzRing )"),
        ("nr", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("r0", "syl", "dn nr"),
        ("r", "syl", "d r0"),
        ("nn0", "chrfinn", "b c", f"|- ( {RF} -> C e. NN )"),
        ("nn", "syl2anc", "r f nn0"),
        ("ne", "nnne0d", "nn", f"|- ( {DF} -> C =/= 0 )"),
        ("nq", "neneqd", "ne", f"|- ( {DF} -> -. C = 0 )"),
        ("dc", "domnchr", "",
         f"|- ( R e. Domn -> ( {CR} = 0 \\/ {CR} e. Prime ) )"),
        ("ce", "eqeq1i", "c", f"|- ( C = 0 <-> {CR} = 0 )"),
        ("cp", "eleq1i", "c", f"|- ( C e. Prime <-> {CR} e. Prime )"),
        ("oo", "orbi12i", "ce cp",
         f"|- ( ( C = 0 \\/ C e. Prime ) <-> ( {CR} = 0 \\/ {CR} e. Prime ) )"),
        ("dc2", "sylibr", "dc oo",
         "|- ( R e. Domn -> ( C = 0 \\/ C e. Prime ) )"),
        ("dc3", "syl", "d dc2"),
        ("or", "ord", "dc3", f"|- ( {DF} -> ( -. C = 0 -> C e. Prime ) )"),
        ("qed", "mpd", "nq or"),
    ],
)

NP = "( R e. NzRing /\\ P e. Prime /\\ ( L ` P ) = .0. )"
chrprmeq = dict(
    label="chrprmeq", lean="CharP.ringChar__of__prime__eq__zero", module=CB,
    text="If a prime is mapped to zero in a nonzero ring, it is the "
    "characteristic.",
    hyps=[HC, HL, HZ],
    concl=f"|- ( {NP} -> C = P )",
    steps=[
        ("nz", "simp1", "", f"|- ( {NP} -> R e. NzRing )"),
        ("nr", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("r", "syl", "nz nr"),
        ("p", "simp2", "", f"|- ( {NP} -> P e. Prime )"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "p pz0"),
        ("l0", "simp3", "", f"|- ( {NP} -> ( L ` P ) = .0. )"),
        ("cd", "chrdvds", "c l z",
         "|- ( ( R e. Ring /\\ P e. ZZ ) -> ( C || P <-> ( L ` P ) = .0. ) )"),
        ("cd2", "syl2anc", "r pz cd"),
        ("dv", "mpbird", "l0 cd2"),
        ("b0", "breq1", "", "|- ( C = 0 -> ( C || P <-> 0 || P ) )"),
        ("b1", "biimpcd", "b0", "|- ( C || P -> ( C = 0 -> 0 || P ) )"),
        ("b2", "syl", "dv b1"),
        ("0d", "0dvds", "", "|- ( P e. ZZ -> ( 0 || P <-> P = 0 ) )"),
        ("0d2", "syl", "pz 0d"),
        ("b3", "sylibd", "b2 0d2",
         f"|- ( {NP} -> ( C = 0 -> P = 0 ) )"),
        ("b4", "necon3d", "b3", f"|- ( {NP} -> ( P =/= 0 -> C =/= 0 ) )"),
        ("pn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p pn0"),
        ("pne", "nnne0d", "pn", f"|- ( {NP} -> P =/= 0 )"),
        ("cne", "mpd", "pne b4"),
        ("c00", "chrcl", "c", "|- ( R e. Ring -> C e. NN0 )"),
        ("c0", "syl", "r c00"),
        ("cnn", "elnnne0", "", "|- ( C e. NN <-> ( C e. NN0 /\\ C =/= 0 ) )"),
        ("cn", "sylanbrc", "c0 cne cnn"),
        ("dp", "dvdsprime", "",
         "|- ( ( P e. Prime /\\ C e. NN ) -> "
         "( C || P <-> ( C = P \\/ C = 1 ) ) )"),
        ("dp2", "syl2anc", "p cn dp"),
        ("o", "mpbid", "dv dp2"),
        ("cz", "chrnzr", "",
         f"|- ( R e. Ring -> ( R e. NzRing <-> {CR} =/= 1 ) )"),
        ("cz2", "syl", "r cz"),
        ("c1", "mpbid", "nz cz2"),
        ("cne1", "neeq1i", "c", f"|- ( C =/= 1 <-> {CR} =/= 1 )"),
        ("c2", "sylibr", "c1 cne1"),
        ("c3", "neneqd", "c2", f"|- ( {NP} -> -. C = 1 )"),
        ("or", "orel2", "", "|- ( -. C = 1 -> ( ( C = P \\/ C = 1 ) -> C = P ) )"),
        ("qed", "sylc", "c3 o or"),
    ],
)

NP2 = "( R e. NzRing /\\ P e. Prime )"
chrprmb = dict(
    label="chrprmb", lean="CharP.charP__iff__prime__eq__zero", module=CB,
    text="A prime is the characteristic of a nonzero ring iff it is mapped "
    "to zero.",
    hyps=[HC, HL, HZ],
    concl=f"|- ( {NP2} -> ( C = P <-> ( L ` P ) = .0. ) )",
    steps=[
        ("nz", "simpl", "", f"|- ( {NP2} -> R e. NzRing )"),
        ("nr", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("r", "syl", "nz nr"),
        ("ci", "chrid", "c l z", "|- ( R e. Ring -> ( L ` C ) = .0. )"),
        ("ci2", "syl", "r ci"),
        ("fq", "fveq2", "", "|- ( C = P -> ( L ` C ) = ( L ` P ) )"),
        ("eq", "eqeq1d", "fq",
         "|- ( C = P -> ( ( L ` C ) = .0. <-> ( L ` P ) = .0. ) )"),
        ("f1", "syl5ibcom", "ci2 eq",
         f"|- ( {NP2} -> ( C = P -> ( L ` P ) = .0. ) )"),
        ("pe", "chrprmeq", "c l z", f"|- ( {NP} -> C = P )"),
        ("f2", "3expia", "pe"),
        ("qed", "impbid", "f1 f2"),
    ],
)

NZ = "R e. NzRing"
chrtwob = dict(
    label="chrtwob", lean=None, module=C2,
    text="A nonzero ring has characteristic two iff one plus one is zero.  "
    "This combines theorems CharTwo.two__eq__zero and "
    "CharTwo.of__one__ne__zero__of__two__eq__zero in Lean's Mathlib.",
    hyps=[HB, HC, HZ, HU, HP],
    concl=f"|- ( {NZ} -> ( C = 2 <-> {T} = .0. ) )",
    steps=[
        ("li", "eqid", "", "|- ( ZRHom ` R ) = ( ZRHom ` R )"),
        ("nr", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("2p", "2prm", ""),
        ("pb", "chrprmb", "c li z",
         f"|- ( ( {NZ} /\\ 2 e. Prime ) -> "
         "( C = 2 <-> ( ( ZRHom ` R ) ` 2 ) = .0. ) )"),
        ("pb2", "mpan2", "2p pb"),
        ("zm", "zrhmulg", "li gi u",
         "|- ( ( R e. Ring /\\ 2 e. ZZ ) -> "
         f"( ( ZRHom ` R ) ` 2 ) = ( 2 {GR} .1. ) )"),
        ("2z", "2z", ""),
        ("zm2", "mpan2", "2z zm"),
        ("ucl", "ringidcl", "b u", "|- ( R e. Ring -> .1. e. B )"),
        ("m2", "mulg2", "b gi p", f"|- ( .1. e. B -> ( 2 {GR} .1. ) = {T} )"),
        ("m22", "syl", "ucl m2"),
        ("l2", "eqtrd", "zm2 m22"),
        ("l3", "syl", "nr l2"),
        ("eq", "eqeq1d", "l3",
         f"|- ( {NZ} -> ( ( ( ZRHom ` R ) ` 2 ) = .0. <-> {T} = .0. ) )"),
        ("qed", "bitrd", "pb2 eq"),
    ],
)
chrtwob["steps"].insert(0, ("gi", "eqid", "", f"|- {GR} = {GR}"))

RC2 = "( R e. Ring /\\ C = 2 )"
chrtwo = dict(
    label="chrtwo", lean="CharTwo.two__eq__zero", module=C2,
    text="In a ring of characteristic two, one plus one is zero.",
    hyps=[HB, HC, HZ, HU, HP],
    concl=f"|- ( {RC2} -> {T} = .0. )",
    steps=[
        ("gi", "eqid", "", f"|- {GR} = {GR}"),
        ("li", "eqid", "", "|- ( ZRHom ` R ) = ( ZRHom ` R )"),
        ("r", "simpl", "", f"|- ( {RC2} -> R e. Ring )"),
        ("c2", "simpr", "", f"|- ( {RC2} -> C = 2 )"),
        ("ci", "chrid", "c li z",
         "|- ( R e. Ring -> ( ( ZRHom ` R ) ` C ) = .0. )"),
        ("ci2", "syl", "r ci"),
        ("fq", "fveq2d", "c2",
         f"|- ( {RC2} -> ( ( ZRHom ` R ) ` C ) = ( ( ZRHom ` R ) ` 2 ) )"),
        ("e1", "eqtr3d", "fq ci2"),
        ("2z", "2z", ""),
        ("2za", "a1i", "2z", f"|- ( {RC2} -> 2 e. ZZ )"),
        ("zm", "zrhmulg", "li gi u",
         "|- ( ( R e. Ring /\\ 2 e. ZZ ) -> "
         f"( ( ZRHom ` R ) ` 2 ) = ( 2 {GR} .1. ) )"),
        ("zm2", "syl2anc", "r 2za zm"),
        ("ucl", "ringidcl", "b u", "|- ( R e. Ring -> .1. e. B )"),
        ("ucl2", "syl", "r ucl"),
        ("m2", "mulg2", "b gi p", f"|- ( .1. e. B -> ( 2 {GR} .1. ) = {T} )"),
        ("m22", "syl", "ucl2 m2"),
        ("l2", "eqtrd", "zm2 m22"),
        ("qed", "eqtr3d", "l2 e1"),
    ],
)

chrtwo2 = dict(
    label="chrtwo2", lean="CharTwo.of__one__ne__zero__of__two__eq__zero",
    module=C2,
    text="A nonzero ring in which one plus one is zero has characteristic "
    "two.  Compare ~ chrtwob .",
    hyps=[HB, HC, HZ, HU, HP],
    concl=f"|- ( ( {NZ} /\\ {T} = .0. ) -> C = 2 )",
    steps=[
        ("a", "chrtwob", "b c z u p"),
        ("qed", "biimpar", "a"),
    ],
)

chrne2two = dict(
    label="chrne2two", lean="Ring.two__ne__zero", module=CB,
    text="In a nonzero ring whose characteristic is not two, one plus one is "
    "not zero.",
    hyps=[HB, HC, HZ, HU, HP],
    concl=f"|- ( ( {NZ} /\\ C =/= 2 ) -> {T} =/= .0. )",
    steps=[
        ("a", "chrtwob", "b c z u p"),
        ("n", "necon3bid", "a",
         f"|- ( {NZ} -> ( C =/= 2 <-> {T} =/= .0. ) )"),
        ("qed", "biimpa", "n"),
    ],
)


def negone(r):
    """Steps proving ( ( N ` .1. ) = .1. <-> ( .1. .+ .1. ) = .0. )."""
    return [
        ("g0", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", f"{r} g0"),
        ("ucl", "ringidcl", "b u", "|- ( R e. Ring -> .1. e. B )"),
        ("uc", "syl", f"{r} ucl"),
        ("gi", "grpinvid1", "b p z n",
         f"|- ( ( R e. Grp /\\ .1. e. B /\\ .1. e. B ) -> "
         f"( {NU} = .1. <-> {T} = .0. ) )"),
        ("gi3", "syl3anc", "g uc uc gi"),
    ]


chrtwoneg1b = dict(
    label="chrtwoneg1b", lean=None, module=C2,
    text="A nonzero ring has characteristic two iff minus one is one.  "
    "This combines theorems CharTwo.neg__one__eq__one and "
    "Ring.neg__one__ne__one__of__char__ne__two in Lean's Mathlib.",
    hyps=[HB, HC, HZ, HU, HP, HN],
    concl=f"|- ( {NZ} -> ( C = 2 <-> {NU} = .1. ) )",
    steps=[("r", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )")]
    + negone("r") + [
        ("a", "chrtwob", "b c z u p"),
        ("qed", "bitr4d", "a gi3"),
    ],
)

chrne2neg1 = dict(
    label="chrne2neg1", lean="Ring.neg__one__ne__one__of__char__ne__two",
    module=CB,
    text="In a nonzero ring whose characteristic is not two, minus one is "
    "not one.",
    hyps=[HB, HC, HZ, HU, HP, HN],
    concl=f"|- ( ( {NZ} /\\ C =/= 2 ) -> {NU} =/= .1. )",
    steps=[
        ("a", "chrtwoneg1b", "b c z u p n"),
        ("n", "necon3bid", "a",
         f"|- ( {NZ} -> ( C =/= 2 <-> {NU} =/= .1. ) )"),
        ("qed", "biimpa", "n"),
    ],
)

R2 = "( R e. Ring /\\ 2 < C )"
chrgt2neg1 = dict(
    label="chrgt2neg1", lean="CharP.neg__one__ne__one", module=CD,
    text="In a ring whose characteristic is greater than two, minus one is "
    "not one.",
    hyps=[HB, HC, HZ, HU, HP, HN],
    concl=f"|- ( {R2} -> {NU} =/= .1. )",
    steps=[
        ("r", "simpl", "", f"|- ( {R2} -> R e. Ring )"),
        ("lt", "simpr", "", f"|- ( {R2} -> 2 < C )"),
        ("c00", "chrcl", "c", "|- ( R e. Ring -> C e. NN0 )"),
        ("c0", "syl", "r c00"),
        ("cr", "nn0red", "c0", f"|- ( {R2} -> C e. RR )"),
        ("1r", "1red", "", f"|- ( {R2} -> 1 e. RR )"),
        ("2r", "2re", ""),
        ("2ra", "a1i", "2r", f"|- ( {R2} -> 2 e. RR )"),
        ("12", "1lt2", ""),
        ("12a", "a1i", "12", f"|- ( {R2} -> 1 < 2 )"),
        ("1c", "lttrd", "1r 2ra cr 12a lt"),
        ("c1", "gtned", "1r 1c", f"|- ( {R2} -> C =/= 1 )"),
        ("c2", "gtned", "2ra lt", f"|- ( {R2} -> C =/= 2 )"),
        ("cz", "chrnzr", "",
         f"|- ( R e. Ring -> ( R e. NzRing <-> {CR} =/= 1 ) )"),
        ("cz2", "syl", "r cz"),
        ("cne1", "neeq1i", "c", f"|- ( C =/= 1 <-> {CR} =/= 1 )"),
        ("c3", "sylib", "c1 cne1"),
        ("nz", "mpbird", "c3 cz2"),
        ("ne", "chrne2neg1", "b c z u p n",
         f"|- ( ( {NZ} /\\ C =/= 2 ) -> {NU} =/= .1. )"),
        ("qed", "syl2anc", "nz c2 ne"),
    ],
)

RCX = "( R e. Ring /\\ C = 2 /\\ X e. B )"


def rcx():
    """Steps splitting ( R e. Ring /\\ C = 2 /\\ X e. B )."""
    return [
        ("r", "simp1", "", f"|- ( {RCX} -> R e. Ring )"),
        ("c2", "simp2", "", f"|- ( {RCX} -> C = 2 )"),
        ("x", "simp3", "", f"|- ( {RCX} -> X e. B )"),
    ]


chrtwoadd = dict(
    label="chrtwoadd", lean="CharTwo.add__self__eq__zero", module=C2,
    text="In a ring of characteristic two, every element added to itself "
    "is zero.",
    hyps=[HB, HC, HZ, HP],
    concl=f"|- ( {RCX} -> ( X .+ X ) = .0. )",
    steps=rcx() + [
        ("ui", "eqid", "", "|- ( 1r ` R ) = ( 1r ` R )"),
        ("ti", "eqid", "", "|- ( .r ` R ) = ( .r ` R )"),
        ("o2", "ringo2times", "b p ti ui",
         "|- ( ( R e. Ring /\\ X e. B ) -> ( X .+ X ) = "
         "( ( ( 1r ` R ) .+ ( 1r ` R ) ) ( .r ` R ) X ) )"),
        ("o22", "syl2anc", "r x o2"),
        ("tw", "chrtwo", "b c z ui p",
         "|- ( ( R e. Ring /\\ C = 2 ) -> "
         "( ( 1r ` R ) .+ ( 1r ` R ) ) = .0. )"),
        ("tw2", "syl2anc", "r c2 tw"),
        ("ov", "oveq1d", "tw2",
         f"|- ( {RCX} -> ( ( ( 1r ` R ) .+ ( 1r ` R ) ) ( .r ` R ) X ) "
         "= ( .0. ( .r ` R ) X ) )"),
        ("lz", "ringlz", "b ti z",
         "|- ( ( R e. Ring /\\ X e. B ) -> ( .0. ( .r ` R ) X ) = .0. )"),
        ("lz2", "syl2anc", "r x lz"),
        ("qed", "3eqtrd", "o22 ov lz2"),
    ],
)

chrtwoneg = dict(
    label="chrtwoneg", lean="CharTwo.neg__eq", module=C2,
    text="In a ring of characteristic two, every element is its own "
    "negative.",
    hyps=[HB, HC, HZ, HP, HN],
    concl=f"|- ( {RCX} -> ( N ` X ) = X )",
    steps=rcx() + [
        ("g0", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r g0"),
        ("gi", "grpinvid1", "b p z n",
         "|- ( ( R e. Grp /\\ X e. B /\\ X e. B ) -> "
         "( ( N ` X ) = X <-> ( X .+ X ) = .0. ) )"),
        ("gi3", "syl3anc", "g x x gi"),
        ("ad", "chrtwoadd", "b c z p",
         f"|- ( {RCX} -> ( X .+ X ) = .0. )"),
        ("qed", "mpbird", "ad gi3"),
    ],
)

chrtwoneg1 = dict(
    label="chrtwoneg1", lean="CharTwo.neg__one__eq__one", module=C2,
    text="In a ring of characteristic two, minus one is one.",
    hyps=[HB, HC, HU, HN],
    concl=f"|- ( {RC2} -> {NU} = .1. )",
    steps=[
        ("zi", "eqid", "", "|- ( 0g ` R ) = ( 0g ` R )"),
        ("pi", "eqid", "", "|- ( +g ` R ) = ( +g ` R )"),
        ("r", "simpl", "", f"|- ( {RC2} -> R e. Ring )"),
        ("c2", "simpr", "", f"|- ( {RC2} -> C = 2 )"),
        ("ucl", "ringidcl", "b u", "|- ( R e. Ring -> .1. e. B )"),
        ("uc", "syl", "r ucl"),
        ("ng", "chrtwoneg", "b c zi pi n",
         f"|- ( ( R e. Ring /\\ C = 2 /\\ .1. e. B ) -> {NU} = .1. )"),
        ("qed", "syl3anc", "r c2 uc ng"),
    ],
)

RCXY = "( R e. Ring /\\ C = 2 /\\ ( X e. B /\\ Y e. B ) )"
chrtwosub = dict(
    label="chrtwosub", lean="CharTwo.sub__eq__add", module=C2,
    text="In a ring of characteristic two, subtraction is addition.",
    hyps=[HB, HC, HP, HM],
    concl=f"|- ( {RCXY} -> ( X .- Y ) = ( X .+ Y ) )",
    steps=[
        ("zi", "eqid", "", "|- ( 0g ` R ) = ( 0g ` R )"),
        ("ii", "eqid", "", "|- ( invg ` R ) = ( invg ` R )"),
        ("r", "simp1", "", f"|- ( {RCXY} -> R e. Ring )"),
        ("c2", "simp2", "", f"|- ( {RCXY} -> C = 2 )"),
        ("xy", "simp3", "", f"|- ( {RCXY} -> ( X e. B /\\ Y e. B ) )"),
        ("y", "simprd", "xy", f"|- ( {RCXY} -> Y e. B )"),
        ("sv", "grpsubval", "b p ii m",
         "|- ( ( X e. B /\\ Y e. B ) -> "
         "( X .- Y ) = ( X .+ ( ( invg ` R ) ` Y ) ) )"),
        ("sv2", "syl", "xy sv"),
        ("ng", "chrtwoneg", "b c zi p ii",
         "|- ( ( R e. Ring /\\ C = 2 /\\ Y e. B ) -> "
         "( ( invg ` R ) ` Y ) = Y )"),
        ("ng3", "syl3anc", "r c2 y ng"),
        ("ov", "oveq2d", "ng3",
         f"|- ( {RCXY} -> ( X .+ ( ( invg ` R ) ` Y ) ) = ( X .+ Y ) )"),
        ("qed", "eqtrd", "sv2 ov"),
    ],
)

DCX = "( R e. Domn /\\ C =/= 2 /\\ X e. B )"
TT = "( ( 1r ` R ) .+ ( 1r ` R ) )"
chrne2negeq = dict(
    label="chrne2negeq", lean="Ring.eq__self__iff__eq__zero__of__char__ne__two",
    module=CB,
    text="In a domain whose characteristic is not two, only zero is its own "
    "negative.",
    hyps=[HB, HC, HZ, HP, HN],
    concl=f"|- ( {DCX} -> ( ( N ` X ) = X <-> X = .0. ) )",
    steps=[
        ("ui", "eqid", "", "|- ( 1r ` R ) = ( 1r ` R )"),
        ("ti", "eqid", "", "|- ( .r ` R ) = ( .r ` R )"),
        ("d", "simp1", "", f"|- ( {DCX} -> R e. Domn )"),
        ("c2", "simp2", "", f"|- ( {DCX} -> C =/= 2 )"),
        ("x", "simp3", "", f"|- ( {DCX} -> X e. B )"),
        ("dn", "domnnzr", "", "|- ( R e. Domn -> R e. NzRing )"),
        ("nz", "syl", "d dn"),
        ("nr", "nzrring", "", "|- ( R e. NzRing -> R e. Ring )"),
        ("r", "syl", "nz nr"),
        ("g0", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r g0"),
        ("gi", "grpinvid1", "b p z n",
         "|- ( ( R e. Grp /\\ X e. B /\\ X e. B ) -> "
         "( ( N ` X ) = X <-> ( X .+ X ) = .0. ) )"),
        ("gi3", "syl3anc", "g x x gi"),
        ("o2", "ringo2times", "b p ti ui",
         "|- ( ( R e. Ring /\\ X e. B ) -> ( X .+ X ) = "
         f"( {TT} ( .r ` R ) X ) )"),
        ("o22", "syl2anc", "r x o2"),
        ("e1", "eqeq1d", "o22",
         f"|- ( {DCX} -> ( ( X .+ X ) = .0. <-> "
         f"( {TT} ( .r ` R ) X ) = .0. ) )"),
        ("ucl", "ringidcl", "b ui", "|- ( R e. Ring -> ( 1r ` R ) e. B )"),
        ("uc", "syl", "r ucl"),
        ("ac", "ringacl", "b p",
         "|- ( ( R e. Ring /\\ ( 1r ` R ) e. B /\\ ( 1r ` R ) e. B ) -> "
         f"{TT} e. B )"),
        ("tc", "syl3anc", "r uc uc ac"),
        ("dq", "domneq0", "b ti z",
         f"|- ( ( R e. Domn /\\ {TT} e. B /\\ X e. B ) -> "
         f"( ( {TT} ( .r ` R ) X ) = .0. <-> "
         f"( {TT} = .0. \\/ X = .0. ) ) )"),
        ("dq3", "syl3anc", "d tc x dq"),
        ("tn", "chrne2two", "b c z ui p",
         f"|- ( ( R e. NzRing /\\ C =/= 2 ) -> {TT} =/= .0. )"),
        ("tn2", "syl2anc", "nz c2 tn"),
        ("tn3", "neneqd", "tn2", f"|- ( {DCX} -> -. {TT} = .0. )"),
        ("bo", "biorf", "",
         f"|- ( -. {TT} = .0. -> ( X = .0. <-> "
         f"( {TT} = .0. \\/ X = .0. ) ) )"),
        ("bo2", "syl", "tn3 bo"),
        ("e2", "bitr4d", "dq3 bo2"),
        ("qed", "3bitrd", "gi3 e1 e2"),
    ],
)

ALL = [chreq, chr1, chrfinn, chrfiprm, chrprmeq, chrprmb, chrtwob, chrtwo,
       chrtwo2, chrne2two, chrtwoneg1b, chrne2neg1, chrgt2neg1, chrtwoadd,
       chrtwoneg, chrtwoneg1, chrtwosub, chrne2negeq]
