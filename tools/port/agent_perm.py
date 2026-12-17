"""Transpositions and moved points of permutations, from Mathlib."""
AUTHOR = "opus"
END = "Mathlib.Algebra.Group.End"
CARD = "Mathlib.GroupTheory.Perm.Support.Finset.Card"
HT = ("t", "|- T = ran ( pmTrsp ` D )")
HG = ("g", "|- G = ( SymGrp ` D )")
HB = ("b", "|- B = ( Base ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HI = ("i", "|- I = ( invg ` G )")
HTT = ("t", "|- T = ( pmTrsp ` D )")

EB = ("eb", "eqid", "", "|- ( Base ` G ) = ( Base ` G )")
ET = ("et", "eqid", "", "|- ( pmTrsp ` D ) = ( pmTrsp ` D )")
EI = ("ei", "eqid", "", "|- ( invg ` G ) = ( invg ` G )")
ER = ("er", "eqid", "", "|- ran T = ran T")
F1O = "-1-1-onto->"


def dvex(name, ante, f="F"):
    """Returns steps proving ( ante -> D e. _V ) from ( ante -> F e. T )."""
    return [
        (name + "b", "pmtrfb", "et t",
         f"|- ( {f} e. T <-> ( D e. _V /\\ {f} : D {F1O} D /\\ "
         f"dom ( {f} \\ _I ) ~~ 2o ) )"),
        (name + "i", "simp1bi", name + "b", f"|- ( {f} e. T -> D e. _V )"),
    ]


pmtrinvg = dict(
    label="pmtrinvg", lean="Equiv.swap__inv", module=END,
    text="A transposition is its own inverse in the symmetric group.  "
    "Group form of ~ pmtrfcnv .",
    hyps=[HT, HG, HI],
    concl="|- ( F e. T -> ( I ` F ) = F )",
    steps=[
        EB,
        ("ss", "symgtrf", "t g eb", "|- T C_ ( Base ` G )"),
        ("fb", "sseli", "ss", "|- ( F e. T -> F e. ( Base ` G ) )"),
        ("ivi", "symginv", "g eb i",
         "|- ( F e. ( Base ` G ) -> ( I ` F ) = `' F )"),
        ("iv", "syl", "fb ivi"),
        ET,
        ("cv", "pmtrfcnv", "et t", "|- ( F e. T -> `' F = F )"),
        ("qed", "eqtrd", "iv cv"),
    ],
)

pmtrgid = dict(
    label="pmtrgid", lean="Equiv.swap__mul__self", module=END,
    text="A transposition composed with itself is the identity of the "
    "symmetric group.  Group form of ~ pmtrfinv .",
    hyps=[HT, HG, HP],
    concl="|- ( F e. T -> ( F .+ F ) = ( 0g ` G ) )",
    steps=[
        EB,
        ("ss", "symgtrf", "t g eb", "|- T C_ ( Base ` G )"),
        ("fb", "sseli", "ss", "|- ( F e. T -> F e. ( Base ` G ) )"),
        ("ovi", "symgov", "g eb p",
         "|- ( ( F e. ( Base ` G ) /\\ F e. ( Base ` G ) ) -> "
         "( F .+ F ) = ( F o. F ) )"),
        ("ov", "syl2anc", "fb fb ovi"),
        ET,
        ("fi", "pmtrfinv", "et t",
         "|- ( F e. T -> ( F o. F ) = ( _I |` D ) )"),
    ] + dvex("dv", "F e. T") + [
        ("idi", "symgid", "g",
         "|- ( D e. _V -> ( _I |` D ) = ( 0g ` G ) )"),
        ("id", "syl", "dvi idi"),
        ("qed", "3eqtrd", "ov fi id"),
    ],
)

C1 = "( F e. T /\\ X e. B )"


def canpre():
    """Returns the common steps of the two cancellation laws."""
    return [
        ("ft", "simpl", "", f"|- ( {C1} -> F e. T )"),
        ("xb", "simpr", "", f"|- ( {C1} -> X e. B )"),
        ("ss", "symgtrf", "t g b", "|- T C_ B"),
        ("fb", "sselid", "ss ft", f"|- ( {C1} -> F e. B )"),
        ET,
    ] + dvex("dv", "F e. T") + [
        ("dd", "syl", "ft dvi"),
        ("ggi", "symggrp", "g", "|- ( D e. _V -> G e. Grp )"),
        ("gg", "syl", "dd ggi"),
        EI,
        ("ivi", "pmtrinvg", "t g ei",
         "|- ( F e. T -> ( ( invg ` G ) ` F ) = F )"),
        ("iv", "syl", "ft ivi"),
    ]


pmtrcan1 = dict(
    label="pmtrcan1", lean="Equiv.swap__mul__self__mul", module=END,
    text="Composing with a transposition twice on the left gives back the "
    "original permutation.",
    hyps=[HT, HG, HB, HP],
    concl=f"|- ( {C1} -> ( F .+ ( F .+ X ) ) = X )",
    steps=canpre() + [
        ("cai", "grpasscan1", "b p ei",
         "|- ( ( G e. Grp /\\ F e. B /\\ X e. B ) -> "
         "( F .+ ( ( ( invg ` G ) ` F ) .+ X ) ) = X )"),
        ("ca", "syl3anc", "gg fb xb cai"),
        ("o1", "oveq1d", "iv",
         f"|- ( {C1} -> ( ( ( invg ` G ) ` F ) .+ X ) = ( F .+ X ) )"),
        ("o2", "oveq2d", "o1",
         f"|- ( {C1} -> ( F .+ ( ( ( invg ` G ) ` F ) .+ X ) ) = "
         "( F .+ ( F .+ X ) ) )"),
        ("qed", "eqtr3d", "o2 ca"),
    ],
)

pmtrcan2 = dict(
    label="pmtrcan2", lean="Equiv.mul__swap__mul__self", module=END,
    text="Composing with a transposition twice on the right gives back the "
    "original permutation.",
    hyps=[HT, HG, HB, HP],
    concl=f"|- ( {C1} -> ( ( X .+ F ) .+ F ) = X )",
    steps=canpre() + [
        ("cai", "grpasscan2", "b p ei",
         "|- ( ( G e. Grp /\\ X e. B /\\ F e. B ) -> "
         "( ( X .+ ( ( invg ` G ) ` F ) ) .+ F ) = X )"),
        ("ca", "syl3anc", "gg xb fb cai"),
        ("o1", "oveq2d", "iv",
         f"|- ( {C1} -> ( X .+ ( ( invg ` G ) ` F ) ) = ( X .+ F ) )"),
        ("o2", "oveq1d", "o1",
         f"|- ( {C1} -> ( ( X .+ ( ( invg ` G ) ` F ) ) .+ F ) = "
         "( ( X .+ F ) .+ F ) )"),
        ("qed", "eqtr3d", "o2 ca"),
    ],
)

PH = f"( D e. V /\\ G : D {F1O} D /\\ ( X e. D /\\ Y e. D /\\ X =/= Y ) )"
S = "( T ` { X , Y } )"
GX = "( G ` X )"
GY = "( G ` Y )"
Q = f"{{ {GX} , {GY} }}"
TQ = f"( T ` {Q} )"
CJ = f"( ( G o. {S} ) o. `' G )"
TRI = "( D e. V /\\ {0} C_ D /\\ {0} ~~ 2o )"


def pmtrsteps(name, pr, a, b, ne):
    """Returns steps for a pair: subset, size two, transposition facts."""
    return [
        (name + "s", "prssd", f"{a} {b}", f"|- ( ph -> {pr} C_ D )"),
        (name + "nn", "neneqd", ne),
        (name + "e", "enpr2d", f"{a} {b} {name}nn",
         f"|- ( ph -> {pr} ~~ 2o )"),
        (name + "ri", "pmtrrn", "t er",
         f"|- ( {TRI.format(pr)} -> ( T ` {pr} ) e. ran T )"),
        (name + "r", "syl3anc", f"dv {name}s {name}e {name}ri"),
        (name + "fi", "pmtrff1o", "t er",
         f"|- ( ( T ` {pr} ) e. ran T -> ( T ` {pr} ) : D {F1O} D )"),
        (name + "f", "syl", f"{name}r {name}fi"),
        (name + "mi", "pmtrmvd", "t",
         f"|- ( {TRI.format(pr)} -> dom ( ( T ` {pr} ) \\ _I ) = {pr} )"),
        (name + "m", "syl3anc", f"dv {name}s {name}e {name}mi"),
    ]


def sub(steps, ph):
    """Replaces the placeholder antecedent ph in step formulas."""
    out = []
    for s in steps:
        if len(s) > 3:
            toks = [ph if t == "ph" else t for t in s[3].split(" ")]
            s = s[:3] + (" ".join(toks),)
        out.append(s)
    return out


pmtrconj = dict(
    label="pmtrconj", lean="Equiv.swap__apply__apply", module=END,
    text="Conjugating the transposition of two points by a permutation "
    "gives the transposition of their images.  Compare ~ pmtrfconj .",
    hyps=[HTT],
    concl=f"|- ( {PH} -> {CJ} = {TQ} )",
    steps=sub([
        ("dv", "simp1", "", "|- ( ph -> D e. V )"),
        ("gf", "simp2", "", f"|- ( ph -> G : D {F1O} D )"),
        ("xd", "simp31", "", "|- ( ph -> X e. D )"),
        ("yd", "simp32", "", "|- ( ph -> Y e. D )"),
        ("ne", "simp33", "", "|- ( ph -> X =/= Y )"),
        ER,
    ] + pmtrsteps("p", "{ X , Y }", "xd", "yd", "ne") + [
        ("gff", "f1of", "", f"|- ( G : D {F1O} D -> G : D --> D )"),
        ("gfd", "syl", "gf gff"),
        ("gx", "ffvelcdmd", "gfd xd", f"|- ( ph -> {GX} e. D )"),
        ("gy", "ffvelcdmd", "gfd yd", f"|- ( ph -> {GY} e. D )"),
        ("g1i", "f1of1", "", f"|- ( G : D {F1O} D -> G : D -1-1-> D )"),
        ("g1", "syl", "gf g1i"),
        ("fvi", "f1fveq", "",
         f"|- ( ( G : D -1-1-> D /\\ ( X e. D /\\ Y e. D ) ) -> "
         f"( {GX} = {GY} <-> X = Y ) )"),
        ("fv", "syl12anc", "g1 xd yd fvi"),
        ("fn", "necon3bid", "fv",
         f"|- ( ph -> ( {GX} =/= {GY} <-> X =/= Y ) )"),
        ("gne", "mpbird", "ne fn"),
    ] + pmtrsteps("q", Q, "gx", "gy", "gne") + [
        ("sff", "f1of", "", f"|- ( {S} : D {F1O} D -> {S} : D --> D )"),
        ("sf", "syl", "pf sff"),
        ("mci", "f1omvdconj", "",
         f"|- ( ( {S} : D --> D /\\ G : D {F1O} D ) -> "
         f"dom ( {CJ} \\ _I ) = ( G \" dom ( {S} \\ _I ) ) )"),
        ("mc", "syl2anc", "sf gf mci"),
        ("im", "imaeq2d", "pm",
         f"|- ( ph -> ( G \" dom ( {S} \\ _I ) ) = ( G \" {{ X , Y }} ) )"),
        ("gfni", "f1ofn", "", f"|- ( G : D {F1O} D -> G Fn D )"),
        ("gfn", "syl", "gf gfni"),
        ("ipi", "fnimapr", "",
         f"|- ( ( G Fn D /\\ X e. D /\\ Y e. D ) -> "
         f"( G \" {{ X , Y }} ) = {Q} )"),
        ("ip", "syl3anc", "gfn xd yd ipi"),
        ("mc2", "3eqtrd", "mc im ip"),
        ("ce", "eqbrtrd", "mc2 qe"),
        ("eqm", "eqtr4d", "qm mc2"),
        ("pci", "pmtrfconj", "t er",
         f"|- ( ( {S} e. ran T /\\ G : D {F1O} D ) -> {CJ} e. ran T )"),
        ("pc", "syl2anc", "pr gf pci"),
        ("cfi", "pmtrff1o", "t er",
         f"|- ( {CJ} e. ran T -> {CJ} : D {F1O} D )"),
        ("cf", "syl", "pc cfi"),
        ("qedi", "f1otrspeq", "",
         f"|- ( ( ( {CJ} : D {F1O} D /\\ {TQ} : D {F1O} D ) /\\ "
         f"( dom ( {CJ} \\ _I ) ~~ 2o /\\ "
         f"dom ( {TQ} \\ _I ) = dom ( {CJ} \\ _I ) ) ) -> {CJ} = {TQ} )"),
        ("qed", "syl22anc", "cf qf ce eqm qedi"),
    ], PH),
)

GS = f"( G o. {S} )"
pmtrco1 = dict(
    label="pmtrco1", lean="Equiv.mul__swap__eq__swap__mul", module=END,
    text="Moving a permutation past a transposition replaces the "
    "transposed points by their images.",
    hyps=[HTT],
    concl=f"|- ( {PH} -> {GS} = ( {TQ} o. G ) )",
    steps=sub([
        ("cj", "pmtrconj", "t", f"|- ( ph -> {CJ} = {TQ} )"),
        ("c1", "coeq1d", "cj",
         f"|- ( ph -> ( {CJ} o. G ) = ( {TQ} o. G ) )"),
        ("asi", "coass", "",
         f"|- ( {CJ} o. G ) = ( {GS} o. ( `' G o. G ) )"),
        ("as", "a1i", "asi", f"|- ( ph -> ( {CJ} o. G ) = "
         f"( {GS} o. ( `' G o. G ) ) )"),
        ("gf", "simp2", "", f"|- ( ph -> G : D {F1O} D )"),
        ("cci", "f1ococnv1", "",
         f"|- ( G : D {F1O} D -> ( `' G o. G ) = ( _I |` D ) )"),
        ("cc", "syl", "gf cci"),
        ("c2", "coeq2d", "cc",
         f"|- ( ph -> ( {GS} o. ( `' G o. G ) ) = "
         f"( {GS} o. ( _I |` D ) ) )"),
        ("dv", "simp1", "", "|- ( ph -> D e. V )"),
        ("xd", "simp31", "", "|- ( ph -> X e. D )"),
        ("yd", "simp32", "", "|- ( ph -> Y e. D )"),
        ("ne", "simp33", "", "|- ( ph -> X =/= Y )"),
        ("ps", "prssd", "xd yd", "|- ( ph -> { X , Y } C_ D )"),
        ("nn", "neneqd", "ne"),
        ("pe", "enpr2d", "xd yd nn", "|- ( ph -> { X , Y } ~~ 2o )"),
        ("sfi", "pmtrf", "t",
         f"|- ( {TRI.format('{ X , Y }')} -> {S} : D --> D )"),
        ("sf", "syl3anc", "dv ps pe sfi"),
        ("gff", "f1of", "", f"|- ( G : D {F1O} D -> G : D --> D )"),
        ("gfd", "syl", "gf gff"),
        ("cfi", "fco", "",
         f"|- ( ( G : D --> D /\\ {S} : D --> D ) -> {GS} : D --> D )"),
        ("cf", "syl2anc", "gfd sf cfi"),
        ("idi", "fcoi1", "",
         f"|- ( {GS} : D --> D -> ( {GS} o. ( _I |` D ) ) = {GS} )"),
        ("id", "syl", "cf idi"),
        ("c3", "3eqtrd", "as c2 id"),
        ("qed", "eqtr3d", "c3 c1"),
    ], PH),
)

IX = "( `' G ` X )"
IY = "( `' G ` Y )"
P2 = f"( D e. V /\\ G : D {F1O} D /\\ ( {IX} e. D /\\ {IY} e. D /\\ " \
    f"{IX} =/= {IY} ) )"
GIX = f"( G ` {IX} )"
GIY = f"( G ` {IY} )"
pmtrco2 = dict(
    label="pmtrco2", lean="Equiv.swap__mul__eq__mul__swap", module=END,
    text="Moving a transposition past a permutation replaces the "
    "transposed points by their preimages.",
    hyps=[HTT],
    concl=f"|- ( {PH} -> ( {S} o. G ) = "
    f"( G o. ( T ` {{ {IX} , {IY} }} ) ) )",
    steps=sub([
        ("dv", "simp1", "", "|- ( ph -> D e. V )"),
        ("gf", "simp2", "", f"|- ( ph -> G : D {F1O} D )"),
        ("xd", "simp31", "", "|- ( ph -> X e. D )"),
        ("yd", "simp32", "", "|- ( ph -> Y e. D )"),
        ("ne", "simp33", "", "|- ( ph -> X =/= Y )"),
        ("cgi", "f1ocnv", "", f"|- ( G : D {F1O} D -> `' G : D {F1O} D )"),
        ("cg", "syl", "gf cgi"),
        ("cgfi", "f1of", "", f"|- ( `' G : D {F1O} D -> `' G : D --> D )"),
        ("cgf", "syl", "cg cgfi"),
        ("cx", "ffvelcdmd", "cgf xd", f"|- ( ph -> {IX} e. D )"),
        ("cy", "ffvelcdmd", "cgf yd", f"|- ( ph -> {IY} e. D )"),
        ("c1i", "f1of1", "", f"|- ( `' G : D {F1O} D -> `' G : D -1-1-> D )"),
        ("c1", "syl", "cg c1i"),
        ("fvi", "f1fveq", "",
         f"|- ( ( `' G : D -1-1-> D /\\ ( X e. D /\\ Y e. D ) ) -> "
         f"( {IX} = {IY} <-> X = Y ) )"),
        ("fv", "syl12anc", "c1 xd yd fvi"),
        ("fn", "necon3bid", "fv",
         f"|- ( ph -> ( {IX} =/= {IY} <-> X =/= Y ) )"),
        ("cne", "mpbird", "ne fn"),
        ("c3", "3jca", "cx cy cne",
         f"|- ( ph -> ( {IX} e. D /\\ {IY} e. D /\\ {IX} =/= {IY} ) )"),
        ("api", "pmtrco1", "t",
         f"|- ( {P2} -> ( G o. ( T ` {{ {IX} , {IY} }} ) ) = "
         f"( ( T ` {{ {GIX} , {GIY} }} ) o. G ) )"),
        ("ap", "syl3anc", "dv gf c3 api"),
        ("gxi", "f1ocnvfv2", "",
         f"|- ( ( G : D {F1O} D /\\ X e. D ) -> {GIX} = X )"),
        ("gx", "syl2anc", "gf xd gxi"),
        ("gyi", "f1ocnvfv2", "",
         f"|- ( ( G : D {F1O} D /\\ Y e. D ) -> {GIY} = Y )"),
        ("gy", "syl2anc", "gf yd gyi"),
        ("pq", "preq12d", "gx gy",
         f"|- ( ph -> {{ {GIX} , {GIY} }} = {{ X , Y }} )"),
        ("fq", "fveq2d", "pq",
         f"|- ( ph -> ( T ` {{ {GIX} , {GIY} }} ) = {S} )"),
        ("cq", "coeq1d", "fq",
         f"|- ( ph -> ( ( T ` {{ {GIX} , {GIY} }} ) o. G ) = "
         f"( {S} o. G ) )"),
        ("qed", "eqtr2d", "ap cq"),
    ], PH),
)

P3 = "( D e. V /\\ ( X e. D /\\ Y e. D /\\ Z e. D ) /\\ " \
    "( X =/= Y /\\ X =/= Z /\\ Y =/= Z ) )"
U = "( T ` { Y , Z } )"
UXY = f"( {U} o. {S} )"
PU = f"( D e. V /\\ {U} : D {F1O} D /\\ ( X e. D /\\ Y e. D /\\ X =/= Y ) )"
UX = f"( {U} ` X )"
UY = f"( {U} ` Y )"
pmtr3conj = dict(
    label="pmtr3conj", lean="Equiv.swap__mul__swap__mul__swap",
    module=END,
    text="Conjugating one transposition by another one sharing a point "
    "with it.  Compare ~ pmtr3ncom .",
    hyps=[HTT],
    concl=f"|- ( {P3} -> ( {UXY} o. {U} ) = ( T ` {{ X , Z }} ) )",
    steps=sub([
        ("dv", "simp1", "", "|- ( ph -> D e. V )"),
        ("xd", "simp21", "", "|- ( ph -> X e. D )"),
        ("yd", "simp22", "", "|- ( ph -> Y e. D )"),
        ("zd", "simp23", "", "|- ( ph -> Z e. D )"),
        ("nxy", "simp31", "", "|- ( ph -> X =/= Y )"),
        ("nxz", "simp32", "", "|- ( ph -> X =/= Z )"),
        ("nyz", "simp33", "", "|- ( ph -> Y =/= Z )"),
        ER,
        ("us", "prssd", "yd zd", "|- ( ph -> { Y , Z } C_ D )"),
        ("unn", "neneqd", "nyz"),
        ("ue", "enpr2d", "yd zd unn", "|- ( ph -> { Y , Z } ~~ 2o )"),
        ("uri", "pmtrrn", "t er",
         f"|- ( {TRI.format('{ Y , Z }')} -> {U} e. ran T )"),
        ("ur", "syl3anc", "dv us ue uri"),
        ("ufi", "pmtrff1o", "t er",
         f"|- ( {U} e. ran T -> {U} : D {F1O} D )"),
        ("uf", "syl", "ur ufi"),
        ("x3", "3jca", "xd yd nxy",
         "|- ( ph -> ( X e. D /\\ Y e. D /\\ X =/= Y ) )"),
        ("cji", "pmtrconj", "t",
         f"|- ( {PU} -> ( {UXY} o. `' {U} ) = ( T ` {{ {UX} , {UY} }} ) )"),
        ("cj", "syl3anc", "dv uf x3 cji"),
        ("cvi", "pmtrfcnv", "t er", f"|- ( {U} e. ran T -> `' {U} = {U} )"),
        ("cv", "syl", "ur cvi"),
        ("c2", "coeq2d", "cv",
         f"|- ( ph -> ( {UXY} o. `' {U} ) = ( {UXY} o. {U} ) )"),
        ("nyx", "necomd", "nxy", "|- ( ph -> Y =/= X )"),
        ("nzx", "necomd", "nxz", "|- ( ph -> Z =/= X )"),
        ("d3", "3jca", "yd zd xd",
         "|- ( ph -> ( Y e. D /\\ Z e. D /\\ X e. D ) )"),
        ("n3", "3jca", "nyz nyx nzx",
         "|- ( ph -> ( Y =/= Z /\\ Y =/= X /\\ Z =/= X ) )"),
        ("uxi", "pmtrprfv3", "t",
         f"|- ( ( D e. V /\\ ( Y e. D /\\ Z e. D /\\ X e. D ) /\\ "
         f"( Y =/= Z /\\ Y =/= X /\\ Z =/= X ) ) -> {UX} = X )"),
        ("ux", "syl3anc", "dv d3 n3 uxi"),
        ("y3", "3jca", "yd zd nyz",
         "|- ( ph -> ( Y e. D /\\ Z e. D /\\ Y =/= Z ) )"),
        ("uyi", "pmtrprfv", "t",
         f"|- ( ( D e. V /\\ ( Y e. D /\\ Z e. D /\\ Y =/= Z ) ) -> "
         f"{UY} = Z )"),
        ("uy", "syl2anc", "dv y3 uyi"),
        ("pq", "preq12d", "ux uy",
         f"|- ( ph -> {{ {UX} , {UY} }} = {{ X , Z }} )"),
        ("fq", "fveq2d", "pq",
         f"|- ( ph -> ( T ` {{ {UX} , {UY} }} ) = ( T ` {{ X , Z }} ) )"),
        ("c3", "eqtrd", "cj fq"),
        ("qed", "eqtr3d", "c2 c3"),
    ], P3),
)

M = "dom ( F \\ _I )"
f1omvdnen1 = dict(
    label="f1omvdnen1", lean="Equiv.Perm.card__supportFinset__ne__one",
    module=CARD,
    text="A permutation never moves exactly one point.",
    hyps=[],
    dvlines=["$d x A $.", "$d x F $."],
    concl=f"|- ( F : A {F1O} A -> -. {M} ~~ 1o )",
    steps=sub([
        ("a1", "simpr", "", f"|- ( ( ph /\\ {M} = {{ x }} ) -> {M} = {{ x }} )"),
        ("sn", "vsnid", "", "|- x e. { x }"),
        ("a2", "eleqtrrid", "sn a1",
         f"|- ( ( ph /\\ {M} = {{ x }} ) -> x e. {M} )"),
        ("a0", "simpl", "",
         f"|- ( ( ph /\\ {M} = {{ x }} ) -> F : A {F1O} A )"),
        ("a3i", "f1omvdmvd", "",
         f"|- ( ( F : A {F1O} A /\\ x e. {M} ) -> "
         f"( F ` x ) e. ( {M} \\ {{ x }} ) )"),
        ("a3", "syl2anc", "a0 a2 a3i"),
        ("a4", "difeq1d", "a1",
         f"|- ( ( ph /\\ {M} = {{ x }} ) -> ( {M} \\ {{ x }} ) = "
         "( { x } \\ { x } ) )"),
        ("a5", "difid", "", "|- ( { x } \\ { x } ) = (/)"),
        ("a6", "eqtrdi", "a4 a5"),
        ("a7", "eleqtrd", "a3 a6"),
        ("no", "noel", "", "|- -. ( F ` x ) e. (/)"),
        ("no2", "a1i", "no", "|- ( ph -> -. ( F ` x ) e. (/) )"),
        ("a8", "mtand", "no2 a7"),
        ("a9", "nexdv", "a8", f"|- ( ph -> -. E. x {M} = {{ x }} )"),
        ("en", "en1", "", f"|- ( {M} ~~ 1o <-> E. x {M} = {{ x }} )"),
        ("qed", "sylnibr", "a9 en"),
    ], f"F : A {F1O} A"),
)

hashpmtrmvd = dict(
    label="hashpmtrmvd", lean="Equiv.Perm.card__supportFinset__swap",
    module=CARD,
    text="The transposition of two different points moves exactly two "
    "points.",
    hyps=[HTT],
    concl="|- ( ( D e. V /\\ ( X e. D /\\ Y e. D /\\ X =/= Y ) ) -> "
    f"( # ` dom ( {S} \\ _I ) ) = 2 )",
    steps=sub([
        ("dv", "simpl", "", "|- ( ph -> D e. V )"),
        ("xd", "simpr1", "", "|- ( ph -> X e. D )"),
        ("yd", "simpr2", "", "|- ( ph -> Y e. D )"),
        ("ne", "simpr3", "", "|- ( ph -> X =/= Y )"),
        ("ps", "prssd", "xd yd", "|- ( ph -> { X , Y } C_ D )"),
        ("nn", "neneqd", "ne"),
        ("pe", "enpr2d", "xd yd nn", "|- ( ph -> { X , Y } ~~ 2o )"),
        ("mi", "pmtrmvd", "t",
         f"|- ( {TRI.format('{ X , Y }')} -> "
         f"dom ( {S} \\ _I ) = {{ X , Y }} )"),
        ("m", "syl3anc", "dv ps pe mi"),
        ("h", "fveq2d", "m",
         f"|- ( ph -> ( # ` dom ( {S} \\ _I ) ) = ( # ` {{ X , Y }} ) )"),
        ("hpi", "hashprg", "",
         "|- ( ( X e. D /\\ Y e. D ) -> "
         "( X =/= Y <-> ( # ` { X , Y } ) = 2 ) )"),
        ("hp", "syl2anc", "xd yd hpi"),
        ("h2", "mpbid", "ne hp"),
        ("qed", "eqtrd", "h h2"),
    ], "( D e. V /\\ ( X e. D /\\ Y e. D /\\ X =/= Y ) )"),
)

P4 = f"( A e. V /\\ F : A {F1O} A /\\ F =/= ( _I |` A ) )"
FX = "( F ` x )"
EX = f"E. a e. {M} E. b e. {M} a =/= b"
f1omvd2le = dict(
    label="f1omvd2le",
    lean="Equiv.Perm.two__le__card__supportFinset__of__ne__one",
    module=CARD,
    text="A permutation of a set which is not the identity moves at least "
    "two points.",
    hyps=[],
    dvlines=["$d a b x A $.", "$d a b x F $.", "$d a b x V $.",
             "$d a b x $."],
    concl=f"|- ( {P4} -> 2 <_ ( # ` {M} ) )",
    steps=sub([
        ("av", "simp1", "", "|- ( ph -> A e. V )"),
        ("ff", "simp2", "", f"|- ( ph -> F : A {F1O} A )"),
        ("nid", "simp3", "", "|- ( ph -> F =/= ( _I |` A ) )"),
        ("ds", "difss", "", "|- ( F \\ _I ) C_ F"),
        ("dsi", "dmss", "", f"|- ( ( F \\ _I ) C_ F -> {M} C_ dom F )"),
        ("dd", "ax-mp", "ds dsi"),
        ("fdi", "f1odm", "", f"|- ( F : A {F1O} A -> dom F = A )"),
        ("fd", "syl", "ff fdi"),
        ("ms", "sseqtrid", "dd fd", f"|- ( ph -> {M} C_ A )"),
        ("mv", "ssexd", "av ms"),
        ("fni", "f1ofn", "", f"|- ( F : A {F1O} A -> F Fn A )"),
        ("fn", "syl", "ff fni"),
        ("e0i", "fnnfpeq0", "",
         f"|- ( F Fn A -> ( {M} = (/) <-> F = ( _I |` A ) ) )"),
        ("e0", "syl", "fn e0i"),
        ("n0b", "necon3bid", "e0",
         f"|- ( ph -> ( {M} =/= (/) <-> F =/= ( _I |` A ) ) )"),
        ("n0", "mpbird", "nid n0b"),
        ("exb", "n0", "", f"|- ( {M} =/= (/) <-> E. x x e. {M} )"),
        ("e1", "sylib", "n0 exb"),
        ("b0", "adantr", "ff", f"|- ( ( ph /\\ x e. {M} ) -> F : A {F1O} A )"),
        ("bx", "simpr", "", f"|- ( ( ph /\\ x e. {M} ) -> x e. {M} )"),
        ("bmi", "f1omvdmvd", "",
         f"|- ( ( F : A {F1O} A /\\ x e. {M} ) -> "
         f"{FX} e. ( {M} \\ {{ x }} ) )"),
        ("bm", "syl2anc", "b0 bx bmi"),
        ("bmd", "eldifsn", "",
         f"|- ( {FX} e. ( {M} \\ {{ x }} ) <-> "
         f"( {FX} e. {M} /\\ {FX} =/= x ) )"),
        ("bm2", "sylib", "bm bmd"),
        ("by", "simpld", "bm2"),
        ("bn", "simprd", "bm2"),
        ("bn2", "necomd", "bn", f"|- ( ( ph /\\ x e. {M} ) -> x =/= {FX} )"),
        ("rsb", "neeq2", "",
         f"|- ( b = {FX} -> ( x =/= b <-> x =/= {FX} ) )"),
        ("rs", "rspcev", "rsb",
         f"|- ( ( {FX} e. {M} /\\ x =/= {FX} ) -> E. b e. {M} x =/= b )"),
        ("bry", "syl2anc", "by bn2 rs"),
        ("ra1", "neeq1", "", "|- ( a = x -> ( a =/= b <-> x =/= b ) )"),
        ("ra2", "rexbidv", "ra1",
         f"|- ( a = x -> ( E. b e. {M} a =/= b <-> E. b e. {M} x =/= b ) )"),
        ("rx", "rspcev", "ra2",
         f"|- ( ( x e. {M} /\\ E. b e. {M} x =/= b ) -> {EX} )"),
        ("brx", "syl2anc", "bx bry rx"),
        ("bex", "ex", "brx"),
        ("ex2", "exlimdv", "bex",
         f"|- ( ph -> ( E. x x e. {M} -> {EX} ) )"),
        ("ex3", "mpd", "e1 ex2"),
        ("hi", "hashge2el2difr", "",
         f"|- ( ( {M} e. _V /\\ {EX} ) -> "
         f"2 <_ ( # ` {M} ) )"),
        ("qed", "syl2anc", "mv ex3 hi"),
    ], P4),
)

ALL = [pmtrinvg, pmtrgid, pmtrcan1, pmtrcan2, pmtrconj, pmtrco1, pmtrco2,
       pmtr3conj, f1omvdnen1, hashpmtrmvd, f1omvd2le]
