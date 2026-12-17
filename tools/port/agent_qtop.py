"""Quotient topologies, from Mathlib.Topology.Order and Topology.Maps.Basic.

Mathlib's coinduced topology `t.coinduced f` is `( J qTop F )`, with `F`
onto the base set.  A quotient map `F` from `J` onto `K` is
`K = ( J qTop F )`.  Mathlib orders topologies by fineness, so
`t1 <= t2` means that every `t2`-open set is `t1`-open.
"""
AUTHOR = "opus"
ORD = "Mathlib.Topology.Order"
MAPS = "Mathlib.Topology.Maps.Basic"


def dv(*vs):
    """Distinct variable lines for the bound variable x."""
    return [f"$d x {v} $." for v in vs]


H = "( J e. ( TopOn ` X ) /\\ F : X -onto-> Y /\\ G : Y -onto-> Z )"
JF = "( J qTop F )"
GX = "( `' G \" x )"
FGX = f"( `' F \" {GX} )"
CGX = "( `' ( G o. F ) \" x )"
qtopco = dict(
    label="qtopco", lean="coinduced__compose", module=ORD,
    text="A quotient of a quotient topology is the quotient topology of "
    "the composite map.  Compare ~ qtopcn .",
    hyps=[],
    concl=f"|- ( {H} -> ( {JF} qTop G ) = ( J qTop ( G o. F ) ) )",
    dvlines=dv("F", "G", "J", "X", "Y", "Z"),
    steps=[
        ("j", "simp1", "", f"|- ( {H} -> J e. ( TopOn ` X ) )"),
        ("f", "simp2", "", f"|- ( {H} -> F : X -onto-> Y )"),
        ("g", "simp3", "", f"|- ( {H} -> G : Y -onto-> Z )"),
        ("kti", "qtoptopon", "", f"|- ( ( J e. ( TopOn ` X ) /\\ "
         f"F : X -onto-> Y ) -> {JF} e. ( TopOn ` Y ) )"),
        ("kt", "syl2anc", "j f kti"),
        ("gfi", "foco", "", "|- ( ( G : Y -onto-> Z /\\ F : X -onto-> Y ) "
         "-> ( G o. F ) : X -onto-> Z )"),
        ("gf", "syl2anc", "g f gfi"),
        ("e1i", "elqtop3", "", f"|- ( ( {JF} e. ( TopOn ` Y ) /\\ "
         f"G : Y -onto-> Z ) -> ( x e. ( {JF} qTop G ) <-> ( x C_ Z /\\ "
         f"{GX} e. {JF} ) ) )"),
        ("e1", "syl2anc", "kt g e1i"),
        ("e2i", "elqtop3", "", f"|- ( ( J e. ( TopOn ` X ) /\\ "
         f"F : X -onto-> Y ) -> ( {GX} e. {JF} <-> ( {GX} C_ Y /\\ "
         f"{FGX} e. J ) ) )"),
        ("e2", "syl2anc", "j f e2i"),
        ("cs", "cnvimass", "", f"|- {GX} C_ dom G"),
        ("gffi", "fof", "", "|- ( G : Y -onto-> Z -> G : Y --> Z )"),
        ("gff", "syl", "g gffi"),
        ("gdi", "fdm", "", "|- ( G : Y --> Z -> dom G = Y )"),
        ("gd", "syl", "gff gdi"),
        ("cy", "sseqtrid", "cs gd"),
        ("ba", "biantrurd", "cy", f"|- ( {H} -> ( {FGX} e. J <-> "
         f"( {GX} C_ Y /\\ {FGX} e. J ) ) )"),
        ("b2", "bitr4d", "e2 ba"),
        ("c0", "cnvco", "", "|- `' ( G o. F ) = ( `' F o. `' G )"),
        ("c1", "imaeq1i", "c0", f"|- {CGX} = ( ( `' F o. `' G ) \" x )"),
        ("c2", "imaco", "", f"|- ( ( `' F o. `' G ) \" x ) = {FGX}"),
        ("c3", "eqtri", "c1 c2"),
        ("c4", "eleq1i", "c3", f"|- ( {CGX} e. J <-> {FGX} e. J )"),
        ("b3", "bitr4di", "b2 c4"),
        ("an", "anbi2d", "b3", f"|- ( {H} -> ( ( x C_ Z /\\ {GX} e. {JF} ) "
         f"<-> ( x C_ Z /\\ {CGX} e. J ) ) )"),
        ("e3i", "elqtop3", "", f"|- ( ( J e. ( TopOn ` X ) /\\ "
         f"( G o. F ) : X -onto-> Z ) -> ( x e. ( J qTop ( G o. F ) ) <-> "
         f"( x C_ Z /\\ {CGX} e. J ) ) )"),
        ("e3", "syl2anc", "j gf e3i"),
        ("b4", "3bitr4d", "an e1 e3"),
        ("qed", "eqrdv", "b4"),
    ],
)

H2 = "( J e. ( TopOn ` X ) /\\ K e. ( TopOn ` X ) /\\ F : X -onto-> Y )"
P2 = f"( {H2} /\\ K C_ J )"
FX = "( `' F \" x )"
qtopss2 = dict(
    label="qtopss2", lean="coinduced__mono", module=ORD,
    text="A finer topology has a finer quotient topology.",
    hyps=[],
    concl=f"|- ( {H2} -> ( K C_ J -> ( K qTop F ) C_ ( J qTop F ) ) )",
    dvlines=dv("F", "J", "K", "X", "Y"),
    steps=[
        ("j", "simpl1", "", f"|- ( {P2} -> J e. ( TopOn ` X ) )"),
        ("k", "simpl2", "", f"|- ( {P2} -> K e. ( TopOn ` X ) )"),
        ("f", "simpl3", "", f"|- ( {P2} -> F : X -onto-> Y )"),
        ("s", "simpr", "", f"|- ( {P2} -> K C_ J )"),
        ("si", "ssel", "", f"|- ( K C_ J -> ( {FX} e. K -> {FX} e. J ) )"),
        ("s2", "syl", "s si"),
        ("a", "anim2d", "s2", f"|- ( {P2} -> ( ( x C_ Y /\\ {FX} e. K ) -> "
         f"( x C_ Y /\\ {FX} e. J ) ) )"),
        ("eki", "elqtop3", "", f"|- ( ( K e. ( TopOn ` X ) /\\ "
         f"F : X -onto-> Y ) -> ( x e. ( K qTop F ) <-> ( x C_ Y /\\ "
         f"{FX} e. K ) ) )"),
        ("ek", "syl2anc", "k f eki"),
        ("eji", "elqtop3", "", f"|- ( ( J e. ( TopOn ` X ) /\\ "
         f"F : X -onto-> Y ) -> ( x e. ( J qTop F ) <-> ( x C_ Y /\\ "
         f"{FX} e. J ) ) )"),
        ("ej", "syl2anc", "j f eji"),
        ("i", "3imtr4d", "a ek ej"),
        ("ss", "ssrdv", "i"),
        ("qed", "ex", "ss"),
    ],
)

H3 = "( X e. V /\\ F : X -onto-> Y )"
qtopdis = dict(
    label="qtopdis", lean="coinduced__bot", module=ORD,
    text="The quotient of a discrete topology is discrete.",
    hyps=[],
    concl=f"|- ( {H3} -> ( ~P X qTop F ) = ~P Y )",
    dvlines=dv("F", "V", "X", "Y"),
    steps=[
        ("x", "simpl", "", f"|- ( {H3} -> X e. V )"),
        ("f", "simpr", "", f"|- ( {H3} -> F : X -onto-> Y )"),
        ("di", "distopon", "", "|- ( X e. V -> ~P X e. ( TopOn ` X ) )"),
        ("d", "syl", "x di"),
        ("ei", "elqtop3", "", "|- ( ( ~P X e. ( TopOn ` X ) /\\ "
         "F : X -onto-> Y ) -> ( x e. ( ~P X qTop F ) <-> ( x C_ Y /\\ "
         f"{FX} e. ~P X ) ) )"),
        ("e", "syl2anc", "d f ei"),
        ("cs", "cnvimass", "", f"|- {FX} C_ dom F"),
        ("ffi", "fof", "", "|- ( F : X -onto-> Y -> F : X --> Y )"),
        ("ff", "syl", "f ffi"),
        ("fdi", "fdm", "", "|- ( F : X --> Y -> dom F = X )"),
        ("fd", "syl", "ff fdi"),
        ("cx", "sseqtrid", "cs fd"),
        ("pi", "elpw2g", "", f"|- ( X e. V -> ( {FX} e. ~P X <-> "
         f"{FX} C_ X ) )"),
        ("p", "syl", "x pi"),
        ("pe", "mpbird", "cx p"),
        ("b", "biantrud", "pe", f"|- ( {H3} -> ( x C_ Y <-> ( x C_ Y /\\ "
         f"{FX} e. ~P X ) ) )"),
        ("b2", "bitr4d", "e b"),
        ("v", "velpw", "", "|- ( x e. ~P Y <-> x C_ Y )"),
        ("b3", "bitr4di", "b2 v"),
        ("qed", "eqrdv", "b3"),
    ],
)

H4 = "( J e. ( TopOn ` X ) /\\ K e. ( TopOn ` Y ) /\\ F : X -onto-> Y )"
CN = "F e. ( J Cn K )"
P4 = f"( {H4} /\\ {CN} )"
Q4 = f"( {H4} /\\ K C_ {JF} )"
qtopssb = dict(
    label="qtopssb", lean="continuous__iff__coinduced__le", module=ORD,
    text="A surjection is continuous if and only if the quotient topology "
    "is finer than the target topology.  Compare ~ qtopss .",
    hyps=[],
    concl=f"|- ( {H4} -> ( {CN} <-> K C_ {JF} ) )",
    steps=[
        ("pc", "simpr", "", f"|- ( {P4} -> {CN} )"),
        ("pk", "simpl2", "", f"|- ( {P4} -> K e. ( TopOn ` Y ) )"),
        ("pf", "simpl3", "", f"|- ( {P4} -> F : X -onto-> Y )"),
        ("pri", "forn", "", "|- ( F : X -onto-> Y -> ran F = Y )"),
        ("pr", "syl", "pf pri"),
        ("pi", "qtopss", "", f"|- ( ( {CN} /\\ K e. ( TopOn ` Y ) /\\ "
         f"ran F = Y ) -> K C_ {JF} )"),
        ("p", "syl3anc", "pc pk pr pi"),
        ("qj", "simpl1", "", f"|- ( {Q4} -> J e. ( TopOn ` X ) )"),
        ("qk", "simpl2", "", f"|- ( {Q4} -> K e. ( TopOn ` Y ) )"),
        ("qf", "simpl3", "", f"|- ( {Q4} -> F : X -onto-> Y )"),
        ("qs", "simpr", "", f"|- ( {Q4} -> K C_ {JF} )"),
        ("qni", "fofn", "", "|- ( F : X -onto-> Y -> F Fn X )"),
        ("qn", "syl", "qf qni"),
        ("ii", "qtopid", "", f"|- ( ( J e. ( TopOn ` X ) /\\ F Fn X ) -> "
         f"F e. ( J Cn {JF} ) )"),
        ("i", "syl2anc", "qj qn ii"),
        ("ti", "qtoptopon", "", f"|- ( ( J e. ( TopOn ` X ) /\\ "
         f"F : X -onto-> Y ) -> {JF} e. ( TopOn ` Y ) )"),
        ("t", "syl2anc", "qj qf ti"),
        ("ui", "toponuni", "", f"|- ( {JF} e. ( TopOn ` Y ) -> "
         f"Y = U. {JF} )"),
        ("u", "syl", "t ui"),
        ("uf", "fveq2d", "u", f"|- ( {Q4} -> ( TopOn ` Y ) = "
         f"( TopOn ` U. {JF} ) )"),
        ("ku", "eleqtrd", "qk uf"),
        ("e", "eqid", "", f"|- U. {JF} = U. {JF}"),
        ("ci", "cnss2", "e", f"|- ( ( K e. ( TopOn ` U. {JF} ) /\\ "
         f"K C_ {JF} ) -> ( J Cn {JF} ) C_ ( J Cn K ) )"),
        ("c", "syl2anc", "ku qs ci"),
        ("q", "sseldd", "c i"),
        ("qed", "impbida", "p q"),
    ],
)

HO = [
    ("1", "|- ( ph -> J e. ( TopOn ` X ) )"),
    ("2", "|- ( ph -> K e. ( TopOn ` Y ) )"),
    ("3", "|- ( ph -> F e. ( J Cn K ) )"),
    ("4", "|- ( ph -> G e. ( K Cn L ) )"),
    ("5", "|- ( ph -> ( G o. F ) : X -onto-> Z )"),
    ("6", "|- ( ph -> L = ( J qTop ( G o. F ) ) )"),
]
KG = "( K qTop G )"
qtopco2 = dict(
    label="qtopco2", lean="IsQuotientMap.of__comp", module=MAPS,
    text="If the composite of two continuous maps is a quotient map, then "
    "the second map is a quotient map.  Compare ~ qtopco .",
    hyps=HO,
    concl=f"|- ( ph -> L = {KG} )",
    dvlines=dv("F", "G", "J", "K", "L", "X", "Y", "Z", "ph"),
    steps=[
        ("lti", "qtoptopon", "", "|- ( ( J e. ( TopOn ` X ) /\\ "
         "( G o. F ) : X -onto-> Z ) -> ( J qTop ( G o. F ) ) e. "
         "( TopOn ` Z ) )"),
        ("lt0", "syl2anc", "1 5 lti"),
        ("lt", "eqeltrd", "6 lt0"),
        ("gfi", "cnf2", "", "|- ( ( K e. ( TopOn ` Y ) /\\ "
         "L e. ( TopOn ` Z ) /\\ G e. ( K Cn L ) ) -> G : Y --> Z )"),
        ("gf", "syl3anc", "2 lt 4 gfi"),
        ("r1i", "frn", "", "|- ( G : Y --> Z -> ran G C_ Z )"),
        ("r1", "syl", "gf r1i"),
        ("r2i", "forn", "", "|- ( ( G o. F ) : X -onto-> Z -> "
         "ran ( G o. F ) = Z )"),
        ("r2", "syl", "5 r2i"),
        ("r3", "rncoss", "", "|- ran ( G o. F ) C_ ran G"),
        ("r3a", "a1i", "r3", "|- ( ph -> ran ( G o. F ) C_ ran G )"),
        ("r4", "eqsstrrd", "r2 r3a"),
        ("rg", "eqssd", "r1 r4"),
        ("s1i", "qtopss", "", f"|- ( ( G e. ( K Cn L ) /\\ "
         f"L e. ( TopOn ` Z ) /\\ ran G = Z ) -> L C_ {KG} )"),
        ("s1", "syl3anc", "4 lt rg s1i"),
        ("fo", "dffo2", "", "|- ( G : Y -onto-> Z <-> ( G : Y --> Z /\\ "
         "ran G = Z ) )"),
        ("go", "sylanbrc", "gf rg fo"),
        ("e1i", "elqtop3", "", f"|- ( ( K e. ( TopOn ` Y ) /\\ "
         f"G : Y -onto-> Z ) -> ( x e. {KG} <-> ( x C_ Z /\\ "
         f"{GX} e. K ) ) )"),
        ("e1", "syl2anc", "2 go e1i"),
        ("e3i", "elqtop3", "", f"|- ( ( J e. ( TopOn ` X ) /\\ "
         f"( G o. F ) : X -onto-> Z ) -> ( x e. ( J qTop ( G o. F ) ) <-> "
         f"( x C_ Z /\\ {CGX} e. J ) ) )"),
        ("e3", "syl2anc", "1 5 e3i"),
        ("el", "eleq2d", "6", "|- ( ph -> ( x e. L <-> "
         "x e. ( J qTop ( G o. F ) ) ) )"),
        ("e4", "bitrd", "el e3"),
        ("ci", "cnima", "", f"|- ( ( F e. ( J Cn K ) /\\ {GX} e. K ) -> "
         f"{FGX} e. J )"),
        ("c", "sylan", "3 ci"),
        ("c0", "cnvco", "", "|- `' ( G o. F ) = ( `' F o. `' G )"),
        ("c1", "imaeq1i", "c0", f"|- {CGX} = ( ( `' F o. `' G ) \" x )"),
        ("c2", "imaco", "", f"|- ( ( `' F o. `' G ) \" x ) = {FGX}"),
        ("c3", "eqtri", "c1 c2"),
        ("c4", "eqeltrid", "c3 c"),
        ("c5", "ex", "c4"),
        ("a", "anim2d", "c5", f"|- ( ph -> ( ( x C_ Z /\\ {GX} e. K ) -> "
         f"( x C_ Z /\\ {CGX} e. J ) ) )"),
        ("i", "3imtr4d", "a e1 e4"),
        ("s2", "ssrdv", "i"),
        ("qed", "eqssd", "s1 s2"),
    ],
)

HI = [
    ("1", "|- ( ph -> J e. ( TopOn ` X ) )"),
    ("2", "|- ( ph -> K e. ( TopOn ` Y ) )"),
    ("3", "|- ( ph -> F e. ( J Cn K ) )"),
    ("4", "|- ( ph -> G e. ( K Cn J ) )"),
    ("5", "|- ( ph -> ( G o. F ) = ( _I |` X ) )"),
]
qtopinv = dict(
    label="qtopinv", lean="IsQuotientMap.of__inverse", module=MAPS,
    text="A continuous map with a continuous right inverse is a quotient "
    "map.  Compare ~ qtopco2 .",
    hyps=HI,
    concl="|- ( ph -> J = ( K qTop G ) )",
    steps=[
        ("i1", "f1oi", "", "|- ( _I |` X ) : X -1-1-onto-> X"),
        ("i2i", "f1ofo", "", "|- ( ( _I |` X ) : X -1-1-onto-> X -> "
         "( _I |` X ) : X -onto-> X )"),
        ("i2", "ax-mp", "i1 i2i"),
        ("fe", "foeq1", "", "|- ( ( G o. F ) = ( _I |` X ) -> "
         "( ( G o. F ) : X -onto-> X <-> ( _I |` X ) : X -onto-> X ) )"),
        ("fb", "syl", "5 fe"),
        ("i3", "a1i", "i2", "|- ( ph -> ( _I |` X ) : X -onto-> X )"),
        ("o", "mpbird", "i3 fb"),
        ("q1", "oveq2d", "5", "|- ( ph -> ( J qTop ( G o. F ) ) = "
         "( J qTop ( _I |` X ) ) )"),
        ("q2i", "idqtop", "", "|- ( J e. ( TopOn ` X ) -> "
         "( J qTop ( _I |` X ) ) = J )"),
        ("q2", "syl", "1 q2i"),
        ("q3", "eqtrd", "q1 q2"),
        ("q", "eqcomd", "q3"),
        ("qed", "qtopco2", "1 2 3 4 o q"),
    ],
)

ALL = [qtopco, qtopss2, qtopdis, qtopssb, qtopco2, qtopinv]
