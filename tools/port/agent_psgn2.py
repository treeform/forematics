"""Moved points, disjoint permutations and transpositions, from Mathlib."""
AUTHOR = "opus"
EQB = "Mathlib.Logic.Equiv.Basic"
DIS = "Mathlib.GroupTheory.Perm.Support.Disjoint"
SFB = "Mathlib.GroupTheory.Perm.Support.Finset.Basic"
SFC = "Mathlib.GroupTheory.Perm.Support.Finset.Card"
F1O = "-1-1-onto->"
MF = "dom ( F \\ _I )"
MG = "dom ( G \\ _I )"
MH = "dom ( H \\ _I )"
MFG = "dom ( ( F o. G ) \\ _I )"
MGH = "dom ( ( G o. H ) \\ _I )"
IA = "( _I |` A )"
FA = f"F : A {F1O} A"
GA = f"G : A {F1O} A"
DFG = f"( {MF} i^i {MG} ) = (/)"
C3 = f"( {FA} /\\ {GA} /\\ {DFG} )"
HTT = ("t", "|- T = ( pmTrsp ` D )")
HR = ("r", "|- R = ran T")


def mvdss(name, f, ante, a="A"):
    """Returns steps proving ( ante -> dom ( f \\ _I ) C_ a ).

    Needs a step named name + "f" proving ( ante -> f : a -1-1-onto-> a )."""
    return [
        (name + "d", "difss", "", f"|- ( {f} \\ _I ) C_ {f}"),
        (name + "mi", "dmss", "", f"|- ( ( {f} \\ _I ) C_ {f} -> "
         f"dom ( {f} \\ _I ) C_ dom {f} )"),
        (name + "m", "ax-mp", f"{name}d {name}mi"),
        (name + "oi", "f1odm", "",
         f"|- ( {f} : {a} {F1O} {a} -> dom {f} = {a} )"),
        (name + "o", "syl", f"{name}f {name}oi"),
        (name, "sseqtrid", f"{name}m {name}o"),
    ]


f1omvdfvb = dict(
    label="f1omvdfvb", lean="Equiv.Perm.apply__mem__supportFinset",
    module=SFB,
    text="A permutation moves the image of a point if and only if it moves "
    "the point.  Compare ~ f1omvdmvd .",
    hyps=[],
    concl=f"|- ( ( {FA} /\\ X e. A ) -> ( ( F ` X ) e. {MF} <-> "
    f"X e. {MF} ) )",
    steps=[
        ("f", "simpl", "", f"|- ( ( {FA} /\\ X e. A ) -> {FA} )"),
        ("x", "simpr", "", f"|- ( ( {FA} /\\ X e. A ) -> X e. A )"),
        ("fni", "f1ofn", "", f"|- ( {FA} -> F Fn A )"),
        ("fn", "syl", "f fni"),
        ("ffi", "f1of", "", f"|- ( {FA} -> F : A --> A )"),
        ("ff", "syl", "f ffi"),
        ("fxi", "ffvelcdm", "", "|- ( ( F : A --> A /\\ X e. A ) -> "
         "( F ` X ) e. A )"),
        ("fx", "syl2anc", "ff x fxi"),
        ("e1i", "fnelnfp", "", f"|- ( ( F Fn A /\\ ( F ` X ) e. A ) -> "
         f"( ( F ` X ) e. {MF} <-> ( F ` ( F ` X ) ) =/= ( F ` X ) ) )"),
        ("e1", "syl2anc", "fn fx e1i"),
        ("e2i", "fnelnfp", "", f"|- ( ( F Fn A /\\ X e. A ) -> "
         f"( X e. {MF} <-> ( F ` X ) =/= X ) )"),
        ("e2", "syl2anc", "fn x e2i"),
        ("f1i", "f1of1", "", f"|- ( {FA} -> F : A -1-1-> A )"),
        ("f1", "syl", "f f1i"),
        ("inji", "f1fveq", "", "|- ( ( F : A -1-1-> A /\\ ( ( F ` X ) e. A "
         "/\\ X e. A ) ) -> ( ( F ` ( F ` X ) ) = ( F ` X ) <-> "
         "( F ` X ) = X ) )"),
        ("inj", "syl12anc", "f1 fx x inji"),
        ("ne", "necon3bid", "inj"),
        ("t", "bitrd", "e1 ne"),
        ("qed", "bitr4d", "t e2"),
    ],
)


def dist(name, a, b, c):
    """Returns steps proving ( ( ( a i^i b ) = (/) /\\ ( a i^i c ) = (/) )
    <-> ( a i^i ( b u. c ) ) = (/) )."""
    return [
        (name + "u", "un00", "", f"|- ( ( ( {a} i^i {b} ) = (/) /\\ "
         f"( {a} i^i {c} ) = (/) ) <-> ( ( {a} i^i {b} ) u. "
         f"( {a} i^i {c} ) ) = (/) )"),
        (name + "d", "indi", "", f"|- ( {a} i^i ( {b} u. {c} ) ) = "
         f"( ( {a} i^i {b} ) u. ( {a} i^i {c} ) )"),
        (name + "e", "eqeq1i", name + "d",
         f"|- ( ( {a} i^i ( {b} u. {c} ) ) = (/) <-> "
         f"( ( {a} i^i {b} ) u. ( {a} i^i {c} ) ) = (/) )"),
        (name, "bitr4i", f"{name}u {name}e"),
    ]


mvdcodisj2 = dict(
    label="mvdcodisj2", lean="Equiv.Perm.Disjoint.mul__right", module=DIS,
    text="If the points moved by ` F ` are disjoint from those moved by "
    "` G ` and from those moved by ` H ` , then they are disjoint from those "
    "moved by the composite ` ( G o. H ) ` .  Mathlib's disjointness of "
    "permutations is disjointness of these sets.",
    hyps=[],
    concl=f"|- ( ( ( {MF} i^i {MG} ) = (/) /\\ ( {MF} i^i {MH} ) = (/) ) -> "
    f"( {MF} i^i {MGH} ) = (/) )",
    steps=dist("b", MF, MG, MH) + [
        ("i", "biimpi", "b"),
        ("m", "mvdco", "", f"|- {MGH} C_ ( {MG} u. {MH} )"),
        ("s", "sslin", "", f"|- ( {MGH} C_ ( {MG} u. {MH} ) -> "
         f"( {MF} i^i {MGH} ) C_ ( {MF} i^i ( {MG} u. {MH} ) ) )"),
        ("s2", "ax-mp", "m s"),
        ("q", "sseq0", "", f"|- ( ( ( {MF} i^i {MGH} ) C_ "
         f"( {MF} i^i ( {MG} u. {MH} ) ) /\\ ( {MF} i^i ( {MG} u. {MH} ) ) "
         f"= (/) ) -> ( {MF} i^i {MGH} ) = (/) )"),
        ("q2", "mpan", "s2 q"),
        ("qed", "syl", "i q2"),
    ],
)

mvdcodisj1 = dict(
    label="mvdcodisj1", lean="Equiv.Perm.Disjoint.mul__left", module=DIS,
    text="If the points moved by ` F ` and those moved by ` G ` are both "
    "disjoint from those moved by ` H ` , then so are those moved by "
    "` ( F o. G ) ` .  Compare ~ mvdcodisj2 .",
    hyps=[],
    concl=f"|- ( ( ( {MF} i^i {MH} ) = (/) /\\ ( {MG} i^i {MH} ) = (/) ) -> "
    f"( {MFG} i^i {MH} ) = (/) )",
    steps=[
        ("c1", "incom", "", f"|- ( {MF} i^i {MH} ) = ( {MH} i^i {MF} )"),
        ("e1", "eqeq1i", "c1", f"|- ( ( {MF} i^i {MH} ) = (/) <-> "
         f"( {MH} i^i {MF} ) = (/) )"),
        ("c2", "incom", "", f"|- ( {MG} i^i {MH} ) = ( {MH} i^i {MG} )"),
        ("e2", "eqeq1i", "c2", f"|- ( ( {MG} i^i {MH} ) = (/) <-> "
         f"( {MH} i^i {MG} ) = (/) )"),
        ("a", "mvdcodisj2", "", f"|- ( ( ( dom ( H \\ _I ) i^i {MF} ) = (/) "
         f"/\\ ( {MH} i^i {MG} ) = (/) ) -> ( {MH} i^i {MFG} ) = (/) )"),
        ("b", "syl2anb", "e1 e2 a"),
        ("c3", "incom", "", f"|- ( {MFG} i^i {MH} ) = ( {MH} i^i {MFG} )"),
        ("qed", "eqtrid", "c3 b"),
    ],
)

mvdcodisj = dict(
    label="mvdcodisj", lean="Equiv.Perm.Disjoint.supportFinset__mul",
    module=SFB,
    text="The points moved by a composite of two permutations with disjoint "
    "sets of moved points are the points moved by either.  Compare "
    "~ mvdco .",
    hyps=[],
    dvlines=["$d x A $.", "$d x F $.", "$d x G $."],
    concl=f"|- ( {C3} -> {MFG} = ( {MF} u. {MG} ) )",
    steps=[
        ("m", "mvdco", "", f"|- {MFG} C_ ( {MF} u. {MG} )"),
        ("m2", "a1i", "m", f"|- ( {C3} -> {MFG} C_ ( {MF} u. {MG} ) )"),
        ("f", "simpl1", "", f"|- ( ( {C3} /\\ x e. ( {MF} u. {MG} ) ) -> "
         f"{FA} )"),
        ("g", "simpl2", "", f"|- ( ( {C3} /\\ x e. ( {MF} u. {MG} ) ) -> "
         f"{GA} )"),
        ("d", "simpl3", "", f"|- ( ( {C3} /\\ x e. ( {MF} u. {MG} ) ) -> "
         f"{DFG} )"),
        ("xu", "simpr", "", f"|- ( ( {C3} /\\ x e. ( {MF} u. {MG} ) ) -> "
         f"x e. ( {MF} u. {MG} ) )"),
        ("eu", "elun", "", f"|- ( x e. ( {MF} u. {MG} ) <-> "
         f"( x e. {MF} \\/ x e. {MG} ) )"),
        ("or", "sylib", "xu eu"),
        ("dj", "disjel", "", f"|- ( ( {DFG} /\\ x e. {MF} ) -> "
         f"-. x e. {MG} )"),
        ("dj2", "ex", "dj"),
        ("im", "imnan", "", f"|- ( ( x e. {MF} -> -. x e. {MG} ) <-> "
         f"-. ( x e. {MF} /\\ x e. {MG} ) )"),
        ("dj3", "sylib", "dj2 im"),
        ("na", "syl", "d dj3"),
        ("xo", "xor2", "", f"|- ( ( x e. {MF} \\/_ x e. {MG} ) <-> "
         f"( ( x e. {MF} \\/ x e. {MG} ) /\\ "
         f"-. ( x e. {MF} /\\ x e. {MG} ) ) )"),
        ("xr", "sylanbrc", "or na xo"),
        ("ci", "f1omvdco3", "", f"|- ( ( {FA} /\\ {GA} /\\ "
         f"( x e. {MF} \\/_ x e. {MG} ) ) -> x e. {MFG} )"),
        ("c", "syl3anc", "f g xr ci"),
        ("ce", "ex", "c"),
        ("ss", "ssrdv", "ce"),
        ("qed", "eqssd", "m2 ss"),
    ],
)


def fnsteps(name, f, ante, src):
    """Returns steps proving ( ante -> f Fn A ) from step src."""
    return [
        (name + "i", "f1ofn", "", f"|- ( {f} : A {F1O} A -> {f} Fn A )"),
        (name, "syl", f"{src} {name}i"),
    ]


P5 = f"( {C3} /\\ X e. A )"


def fixd(name, f, m, ante, fn, x):
    """Returns steps proving ( ante -> ( ( f ` X ) = X <-> -. X e. m ) )."""
    return [
        (name + "i", "fnelnfp", "", f"|- ( ( {f} Fn A /\\ X e. A ) -> "
         f"( X e. {m} <-> ( {f} ` X ) =/= X ) )"),
        (name + "n", "syl2anc", f"{fn} {x} {name}i"),
        (name, "necon2bbid", name + "n"),
    ]


FGA = f"( F o. G ) : A {F1O} A"
f1ofvcodisj = dict(
    label="f1ofvcodisj", lean="Equiv.Perm.Disjoint.mul__apply__eq__iff",
    module=DIS,
    text="A composite of two permutations with disjoint sets of moved points "
    "fixes a point if and only if both permutations fix it.",
    hyps=[],
    concl=f"|- ( {P5} -> ( ( ( F o. G ) ` X ) = X <-> "
    f"( ( F ` X ) = X /\\ ( G ` X ) = X ) ) )",
    steps=[
        ("c", "simpl", "", f"|- ( {P5} -> {C3} )"),
        ("x", "simpr", "", f"|- ( {P5} -> X e. A )"),
        ("f", "simpl1", "", f"|- ( {P5} -> {FA} )"),
        ("g", "simpl2", "", f"|- ( {P5} -> {GA} )"),
        ("hi", "f1oco", "", f"|- ( ( {FA} /\\ {GA} ) -> {FGA} )"),
        ("h", "syl2anc", "f g hi"),
    ] + fnsteps("ffn", "F", P5, "f") + fnsteps("gfn", "G", P5, "g")
    + fnsteps("hfn", "( F o. G )", P5, "h") + [
        ("ui", "mvdcodisj", "", f"|- ( {C3} -> {MFG} = ( {MF} u. {MG} ) )"),
        ("u", "syl", "c ui"),
        ("e", "eleq2d", "u", f"|- ( {P5} -> ( X e. {MFG} <-> "
         f"X e. ( {MF} u. {MG} ) ) )"),
        ("eu", "elun", "", f"|- ( X e. ( {MF} u. {MG} ) <-> "
         f"( X e. {MF} \\/ X e. {MG} ) )"),
        ("e3", "bitrdi", "e eu"),
        ("n", "notbid", "e3"),
        ("io", "ioran", "", f"|- ( -. ( X e. {MF} \\/ X e. {MG} ) <-> "
         f"( -. X e. {MF} /\\ -. X e. {MG} ) )"),
        ("n3", "bitrdi", "n io"),
    ] + fixd("xh", "( F o. G )", MFG, P5, "hfn", "x")
    + fixd("xf", "F", MF, P5, "ffn", "x")
    + fixd("xg", "G", MG, P5, "gfn", "x") + [
        ("ab", "anbi12d", "xf xg"),
        ("t", "bitrd", "xh n3"),
        ("qed", "bitr4d", "t ab"),
    ],
)

f1ocodisjid = dict(
    label="f1ocodisjid", lean="Equiv.Perm.Disjoint.mul__eq__one__iff",
    module=DIS,
    text="A composite of two permutations with disjoint sets of moved points "
    "is the identity if and only if both permutations are.",
    hyps=[],
    concl=f"|- ( {C3} -> ( ( F o. G ) = {IA} <-> ( F = {IA} /\\ "
    f"G = {IA} ) ) )",
    steps=[
        ("f", "simp1", "", f"|- ( {C3} -> {FA} )"),
        ("g", "simp2", "", f"|- ( {C3} -> {GA} )"),
        ("hi", "f1oco", "", f"|- ( ( {FA} /\\ {GA} ) -> {FGA} )"),
        ("h", "syl2anc", "f g hi"),
    ] + fnsteps("ffn", "F", C3, "f") + fnsteps("gfn", "G", C3, "g")
    + fnsteps("hfn", "( F o. G )", C3, "h") + [
        ("hzi", "fnnfpeq0", "", f"|- ( ( F o. G ) Fn A -> ( {MFG} = (/) <-> "
         f"( F o. G ) = {IA} ) )"),
        ("hz", "syl", "hfn hzi"),
        ("fzi", "fnnfpeq0", "", f"|- ( F Fn A -> ( {MF} = (/) <-> "
         f"F = {IA} ) )"),
        ("fz", "syl", "ffn fzi"),
        ("gzi", "fnnfpeq0", "", f"|- ( G Fn A -> ( {MG} = (/) <-> "
         f"G = {IA} ) )"),
        ("gz", "syl", "gfn gzi"),
        ("u", "mvdcodisj", "", f"|- ( {C3} -> {MFG} = ( {MF} u. {MG} ) )"),
        ("ue", "eqeq1d", "u", f"|- ( {C3} -> ( {MFG} = (/) <-> "
         f"( {MF} u. {MG} ) = (/) ) )"),
        ("u0", "un00", "", f"|- ( ( {MF} = (/) /\\ {MG} = (/) ) <-> "
         f"( {MF} u. {MG} ) = (/) )"),
        ("u2", "bitr4di", "ue u0"),
        ("ab", "anbi12d", "fz gz"),
        ("t1", "bitr3d", "hz u2"),
        ("qed", "bitrd", "t1 ab"),
    ],
)

P7 = f"( ( A e. Fin /\\ {FA} /\\ {GA} ) /\\ {DFG} )"
hashmvdcodisj = dict(
    label="hashmvdcodisj",
    lean="Equiv.Perm.Disjoint.card__supportFinset__mul", module=SFC,
    text="The number of points moved by a composite of two permutations of a "
    "finite set with disjoint sets of moved points is the sum of the numbers "
    "of points moved by each.",
    hyps=[],
    concl=f"|- ( {P7} -> ( # ` {MFG} ) = ( ( # ` {MF} ) + ( # ` {MG} ) ) )",
    steps=[
        ("a", "simpl1", "", f"|- ( {P7} -> A e. Fin )"),
        ("sf", "simpl2", "", f"|- ( {P7} -> {FA} )"),
        ("sgf", "simpl3", "", f"|- ( {P7} -> {GA} )"),
        ("d", "simpr", "", f"|- ( {P7} -> {DFG} )"),
    ] + mvdss("s", "F", P7) + mvdss("sg", "G", P7) + [
        ("fi", "ssfi", "", f"|- ( ( A e. Fin /\\ {MF} C_ A ) -> "
         f"{MF} e. Fin )"),
        ("ff", "syl2anc", "a s fi"),
        ("gi", "ssfi", "", f"|- ( ( A e. Fin /\\ {MG} C_ A ) -> "
         f"{MG} e. Fin )"),
        ("gf", "syl2anc", "a sg gi"),
        ("c", "3jca", "sf sgf d"),
        ("ui", "mvdcodisj", "", f"|- ( {C3} -> {MFG} = ( {MF} u. {MG} ) )"),
        ("u", "syl", "c ui"),
        ("h", "fveq2d", "u", f"|- ( {P7} -> ( # ` {MFG} ) = "
         f"( # ` ( {MF} u. {MG} ) ) )"),
        ("hui", "hashun", "", f"|- ( ( {MF} e. Fin /\\ {MG} e. Fin /\\ "
         f"{DFG} ) -> ( # ` ( {MF} u. {MG} ) ) = "
         f"( ( # ` {MF} ) + ( # ` {MG} ) ) )"),
        ("hu", "syl3anc", "ff gf d hui"),
        ("qed", "eqtrd", "h hu"),
    ],
)

P8 = f"( A e. V /\\ {FA} )"


def mvdex(name):
    """Returns steps proving ( P8 -> dom ( F \\ _I ) e. _V )."""
    return [
        (name + "f", "simpr", "", f"|- ( {P8} -> {FA} )"),
        (name + "a", "simpl", "", f"|- ( {P8} -> A e. V )"),
        (name + "sf", "simpr", "", f"|- ( {P8} -> {FA} )"),
    ] + mvdss(name + "s", "F", P8) + [
        (name + "i", "ssexg", "", f"|- ( ( {MF} C_ A /\\ A e. V ) -> "
         f"{MF} e. _V )"),
        (name, "syl2anc", f"{name}s {name}a {name}i"),
    ]


hashmvd0 = dict(
    label="hashmvd0", lean="Equiv.Perm.card__supportFinset__eq__zero",
    module=SFC,
    text="A permutation moves no point if and only if it is the identity.  "
    "Compare ~ fnnfpeq0 .",
    hyps=[],
    concl=f"|- ( {P8} -> ( ( # ` {MF} ) = 0 <-> F = {IA} ) )",
    steps=mvdex("v") + [
        ("hi", "hasheq0", "", f"|- ( {MF} e. _V -> ( ( # ` {MF} ) = 0 <-> "
         f"{MF} = (/) ) )"),
        ("h", "syl", "v hi"),
        ("fni", "f1ofn", "", f"|- ( {FA} -> F Fn A )"),
        ("fn", "syl", "vf fni"),
        ("zi", "fnnfpeq0", "", f"|- ( F Fn A -> ( {MF} = (/) <-> "
         f"F = {IA} ) )"),
        ("z", "syl", "fn zi"),
        ("qed", "bitrd", "h z"),
    ],
)

hashmvdle1 = dict(
    label="hashmvdle1", lean="Equiv.Perm.card__supportFinset__le__one",
    module=SFC,
    text="A permutation moves at most one point if and only if it is the "
    "identity.  Compare ~ f1omvd2le .",
    hyps=[],
    concl=f"|- ( {P8} -> ( ( # ` {MF} ) <_ 1 <-> F = {IA} ) )",
    steps=mvdex("v") + [
        ("ci", "hashxrcl", "", f"|- ( {MF} e. _V -> ( # ` {MF} ) e. RR* )"),
        ("c", "syl", "v ci"),
        ("c1", "adantr", "c", f"|- ( ( {P8} /\\ F =/= {IA} ) -> "
         f"( # ` {MF} ) e. RR* )"),
        ("twi", "f1omvd2le", "", f"|- ( ( A e. V /\\ {FA} /\\ F =/= {IA} ) "
         f"-> 2 <_ ( # ` {MF} ) )"),
        ("tw", "3expa", "twi"),
        ("l12", "1lt2", "", "|- 1 < 2"),
        ("j", "jctil", "tw l12", f"|- ( ( {P8} /\\ F =/= {IA} ) -> "
         f"( 1 < 2 /\\ 2 <_ ( # ` {MF} ) ) )"),
        ("x1", "1xr", "", "|- 1 e. RR*"),
        ("x2r", "2re", "", "|- 2 e. RR"),
        ("x2", "rexri", "x2r"),
        ("lti", "xrltletr", "", f"|- ( ( 1 e. RR* /\\ 2 e. RR* /\\ "
         f"( # ` {MF} ) e. RR* ) -> ( ( 1 < 2 /\\ 2 <_ ( # ` {MF} ) ) -> "
         f"1 < ( # ` {MF} ) ) )"),
        ("lt2", "mp3an12", "x1 x2 lti"),
        ("lt", "sylc", "c1 j lt2"),
        ("nli", "xrltnle", "", f"|- ( ( 1 e. RR* /\\ ( # ` {MF} ) e. RR* ) "
         f"-> ( 1 < ( # ` {MF} ) <-> -. ( # ` {MF} ) <_ 1 ) )"),
        ("nl2", "mpan", "x1 nli"),
        ("nl", "syl", "c1 nl2", f"|- ( ( {P8} /\\ F =/= {IA} ) -> "
         f"( 1 < ( # ` {MF} ) <-> -. ( # ` {MF} ) <_ 1 ) )"),
        ("n", "mpbid", "lt nl"),
        ("n2", "ex", "n"),
        ("r1", "necon4ad", "n2"),
        ("z", "hashmvd0", "", f"|- ( {P8} -> ( ( # ` {MF} ) = 0 <-> "
         f"F = {IA} ) )"),
        ("zb", "biimpar", "z"),
        ("le", "0le1", "", "|- 0 <_ 1"),
        ("zl", "eqbrtrdi", "zb le"),
        ("r2", "ex", "zl"),
        ("qed", "impbid", "r1 r2"),
    ],
)

P10 = f"( D e. Fin /\\ F : D {F1O} D )"
hashmvd2 = dict(
    label="hashmvd2", lean="Equiv.Perm.card__supportFinset__eq__two",
    module=SFC,
    text="A permutation of a finite set moves exactly two points if and only "
    "if it is a transposition.  Compare ~ pmtrfb .",
    hyps=[HTT, HR],
    concl=f"|- ( {P10} -> ( ( # ` {MF} ) = 2 <-> F e. R ) )",
    steps=[
        ("sf", "simpr", "", f"|- ( {P10} -> F : D {F1O} D )"),
        ("d", "simpl", "", f"|- ( {P10} -> D e. Fin )"),
    ] + mvdss("s", "F", P10, "D") + [
        ("fi", "ssfi", "", f"|- ( ( D e. Fin /\\ {MF} C_ D ) -> "
         f"{MF} e. Fin )"),
        ("ff", "syl2anc", "d s fi"),
        ("o", "2onn", "", "|- 2o e. _om"),
        ("o1i", "nnfi", "", "|- ( 2o e. _om -> 2o e. Fin )"),
        ("o2i", "ax-mp", "o o1i"),
        ("o2", "a1i", "o2i", f"|- ( {P10} -> 2o e. Fin )"),
        ("hei", "hashen", "", f"|- ( ( {MF} e. Fin /\\ 2o e. Fin ) -> "
         f"( ( # ` {MF} ) = ( # ` 2o ) <-> {MF} ~~ 2o ) )"),
        ("he", "syl2anc", "ff o2 hei"),
        ("h2", "hash2", "", "|- ( # ` 2o ) = 2"),
        ("h3", "eqeq2i", "h2", f"|- ( ( # ` {MF} ) = ( # ` 2o ) <-> "
         f"( # ` {MF} ) = 2 )"),
        ("h4", "bitr3id", "h3 he"),
        ("vi", "elex", "", "|- ( D e. Fin -> D e. _V )"),
        ("v", "syl", "d vi"),
        ("j", "jca", "v sf"),
        ("bt", "biantrurd", "j", f"|- ( {P10} -> ( {MF} ~~ 2o <-> "
         f"( ( D e. _V /\\ F : D {F1O} D ) /\\ {MF} ~~ 2o ) ) )"),
        ("fb", "pmtrfb", "t r", f"|- ( F e. R <-> ( D e. _V /\\ "
         f"F : D {F1O} D /\\ {MF} ~~ 2o ) )"),
        ("f3", "df-3an", "", f"|- ( ( D e. _V /\\ F : D {F1O} D /\\ "
         f"{MF} ~~ 2o ) <-> ( ( D e. _V /\\ F : D {F1O} D ) /\\ "
         f"{MF} ~~ 2o ) )"),
        ("fb2", "bitri", "fb f3"),
        ("t", "bitrd", "h4 bt"),
        ("qed", "bitr4di", "t fb2"),
    ],
)

pmtrffvfv = dict(
    label="pmtrffvfv", lean="Equiv.swap__apply__self", module=EQB,
    text="Applying a transposition twice to a point gives the point back.  "
    "Pointwise form of ~ pmtrfinv .",
    hyps=[HTT, HR],
    concl="|- ( ( F e. R /\\ Z e. D ) -> ( F ` ( F ` Z ) ) = Z )",
    steps=[
        ("f", "pmtrff1o", "t r", f"|- ( F e. R -> F : D {F1O} D )"),
        ("ci", "f1ocnvfv1", "", f"|- ( ( F : D {F1O} D /\\ Z e. D ) -> "
         "( `' F ` ( F ` Z ) ) = Z )"),
        ("c", "sylan", "f ci"),
        ("v", "pmtrfcnv", "t r", "|- ( F e. R -> `' F = F )"),
        ("v2", "fveq1d", "v", "|- ( F e. R -> ( `' F ` ( F ` Z ) ) = "
         "( F ` ( F ` Z ) ) )"),
        ("v3", "adantr", "v2", "|- ( ( F e. R /\\ Z e. D ) -> "
         "( `' F ` ( F ` Z ) ) = ( F ` ( F ` Z ) ) )"),
        ("qed", "eqtr3d", "v3 c"),
    ],
)

P12 = "( F e. R /\\ Z e. D /\\ W e. D )"
pmtrffveqb = dict(
    label="pmtrffveqb", lean="Equiv.swap__apply__eq__iff", module=EQB,
    text="A transposition maps ` Z ` to ` W ` if and only if it maps ` W ` "
    "to ` Z ` .  Compare ~ nvofveqb .",
    hyps=[HTT, HR],
    concl=f"|- ( {P12} -> ( ( F ` Z ) = W <-> Z = ( F ` W ) ) )",
    steps=[
        ("f", "pmtrff1o", "t r", f"|- ( F e. R -> F : D {F1O} D )"),
        ("ai", "f1ocnvfvb", "", f"|- ( ( F : D {F1O} D /\\ Z e. D /\\ "
         "W e. D ) -> ( ( F ` Z ) = W <-> ( `' F ` W ) = Z ) )"),
        ("a", "syl3an1", "f ai"),
        ("v", "pmtrfcnv", "t r", "|- ( F e. R -> `' F = F )"),
        ("v2", "fveq1d", "v", "|- ( F e. R -> ( `' F ` W ) = ( F ` W ) )"),
        ("v3", "3ad2ant1", "v2", f"|- ( {P12} -> ( `' F ` W ) = "
         "( F ` W ) )"),
        ("v4", "eqeq1d", "v3", f"|- ( {P12} -> ( ( `' F ` W ) = Z <-> "
         "( F ` W ) = Z ) )"),
        ("ec", "eqcom", "", "|- ( ( F ` W ) = Z <-> Z = ( F ` W ) )"),
        ("t", "bitrd", "a v4"),
        ("qed", "bitrdi", "t ec"),
    ],
)

P13 = "( D e. V /\\ ( X e. D /\\ Y e. D /\\ X =/= Y ) /\\ Z e. D )"
TP = "( T ` { X , Y } )"
pmtrprfvne = dict(
    label="pmtrprfvne", lean="Equiv.swap__apply__ne__self__iff", module=EQB,
    text="The transposition of two distinct points moves exactly those two "
    "points.  Pointwise form of ~ pmtrmvd .",
    hyps=[HTT],
    concl=f"|- ( {P13} -> ( ( {TP} ` Z ) =/= Z <-> ( Z = X \\/ Z = Y ) ) )",
    steps=[
        ("dv", "simp1", "", f"|- ( {P13} -> D e. V )"),
        ("p", "simp2", "", f"|- ( {P13} -> ( X e. D /\\ Y e. D /\\ "
         "X =/= Y ) )"),
        ("zd", "simp3", "", f"|- ( {P13} -> Z e. D )"),
        ("xd", "simp1d", "p"),
        ("yd", "simp2d", "p"),
        ("ssi", "prssi", "", "|- ( ( X e. D /\\ Y e. D ) -> "
         "{ X , Y } C_ D )"),
        ("ss", "syl2anc", "xd yd ssi"),
        ("eni", "enpr2", "", "|- ( ( X e. D /\\ Y e. D /\\ X =/= Y ) -> "
         "{ X , Y } ~~ 2o )"),
        ("en", "syl", "p eni"),
        ("fi", "pmtrf", "t", "|- ( ( D e. V /\\ { X , Y } C_ D /\\ "
         f"{{ X , Y }} ~~ 2o ) -> {TP} : D --> D )"),
        ("f", "syl3anc", "dv ss en fi"),
        ("fni", "ffn", "", f"|- ( {TP} : D --> D -> {TP} Fn D )"),
        ("fn", "syl", "f fni"),
        ("mi", "pmtrmvd", "t", "|- ( ( D e. V /\\ { X , Y } C_ D /\\ "
         f"{{ X , Y }} ~~ 2o ) -> dom ( {TP} \\ _I ) = {{ X , Y }} )"),
        ("m", "syl3anc", "dv ss en mi"),
        ("n1i", "fnelnfp", "", f"|- ( ( {TP} Fn D /\\ Z e. D ) -> "
         f"( Z e. dom ( {TP} \\ _I ) <-> ( {TP} ` Z ) =/= Z ) )"),
        ("n1", "syl2anc", "fn zd n1i"),
        ("n2", "eleq2d", "m", f"|- ( {P13} -> ( Z e. dom ( {TP} \\ _I ) "
         "<-> Z e. { X , Y } ) )"),
        ("n3i", "elprg", "", "|- ( Z e. D -> ( Z e. { X , Y } <-> "
         "( Z = X \\/ Z = Y ) ) )"),
        ("n3", "syl", "zd n3i"),
        ("t", "bitr3d", "n1 n2"),
        ("qed", "bitrd", "t n3"),
    ],
)

mvdresi = dict(
    label="mvdresi", lean="Equiv.Perm.supportFinset__one", module=SFB,
    text="The identity permutation moves no point.",
    hyps=[],
    concl=f"|- dom ( {IA} \\ _I ) = (/)",
    steps=[
        ("fn", "fnresi", "", f"|- {IA} Fn A"),
        ("zi", "fnnfpeq0", "", f"|- ( {IA} Fn A -> ( dom ( {IA} \\ _I ) = "
         f"(/) <-> {IA} = {IA} ) )"),
        ("z", "ax-mp", "fn zi"),
        ("e", "eqid", "", f"|- {IA} = {IA}"),
        ("qed", "mpbir", "e z"),
    ],
)

P15 = f"( F : A --> A /\\ H : A --> A /\\ {GA} )"
CF = "dom ( ( ( G o. F ) o. `' G ) \\ _I )"
CH = "dom ( ( ( G o. H ) o. `' G ) \\ _I )"
f1omvdconjdisj = dict(
    label="f1omvdconjdisj", lean="Equiv.Perm.disjoint__conj", module=DIS,
    text="Two permutations move disjoint sets of points if and only if their "
    "conjugates by the same permutation do.  Compare ~ f1omvdconj .",
    hyps=[],
    concl=f"|- ( {P15} -> ( ( {CF} i^i {CH} ) = (/) <-> "
    f"( {MF} i^i {MH} ) = (/) ) )",
    steps=[
        ("f", "simp1", "", f"|- ( {P15} -> F : A --> A )"),
        ("h", "simp2", "", f"|- ( {P15} -> H : A --> A )"),
        ("g", "simp3", "", f"|- ( {P15} -> {GA} )"),
        ("c1i", "f1omvdconj", "", f"|- ( ( F : A --> A /\\ {GA} ) -> "
         f"{CF} = ( G \" {MF} ) )"),
        ("c1", "syl2anc", "f g c1i"),
        ("c2i", "f1omvdconj", "", f"|- ( ( H : A --> A /\\ {GA} ) -> "
         f"{CH} = ( G \" {MH} ) )"),
        ("c2", "syl2anc", "h g c2i"),
        ("i", "ineq12d", "c1 c2"),
        ("cvi", "f1ocnv", "", f"|- ( {GA} -> `' G : A {F1O} A )"),
        ("cv", "syl", "g cvi"),
        ("fui", "f1ofun", "", f"|- ( `' G : A {F1O} A -> Fun `' G )"),
        ("fu", "syl", "cv fui"),
        ("imi", "imain", "", f"|- ( Fun `' G -> ( G \" ( {MF} i^i {MH} ) ) "
         f"= ( ( G \" {MF} ) i^i ( G \" {MH} ) ) )"),
        ("im", "syl", "fu imi"),
        ("e", "eqtr4d", "i im"),
        ("eq", "eqeq1d", "e", f"|- ( {P15} -> ( ( {CF} i^i {CH} ) = (/) "
         f"<-> ( G \" ( {MF} i^i {MH} ) ) = (/) ) )"),
        ("fni", "f1ofn", "", f"|- ( {GA} -> G Fn A )"),
        ("fn", "syl", "g fni"),
        ("d", "difss", "", "|- ( F \\ _I ) C_ F"),
        ("dmi", "dmss", "", "|- ( ( F \\ _I ) C_ F -> "
         "dom ( F \\ _I ) C_ dom F )"),
        ("dm", "ax-mp", "d dmi"),
        ("fdi", "fdm", "", "|- ( F : A --> A -> dom F = A )"),
        ("fd", "syl", "f fdi"),
        ("s1", "sseqtrid", "dm fd"),
        ("in", "inss1", "", f"|- ( {MF} i^i {MH} ) C_ {MF}"),
        ("s", "sstrid", "in s1"),
        ("zi", "fnimaeq0", "", f"|- ( ( G Fn A /\\ ( {MF} i^i {MH} ) C_ A ) "
         f"-> ( ( G \" ( {MF} i^i {MH} ) ) = (/) <-> "
         f"( {MF} i^i {MH} ) = (/) ) )"),
        ("z", "syl2anc", "fn s zi"),
        ("qed", "bitrd", "eq z"),
    ],
)

ALL = [mvdresi, f1omvdfvb, mvdcodisj2, mvdcodisj1, mvdcodisj, f1ofvcodisj,
       f1ocodisjid, hashmvdcodisj, hashmvd0, hashmvdle1, hashmvd2,
       f1omvdconjdisj, pmtrffvfv, pmtrffveqb, pmtrprfvne]
