"""Transitive and reflexive-transitive closures, from Mathlib.Logic.Relation,
and asymmetric relations, from Mathlib.Order.Defs.Unbundled.  Mathlib's
TransGen r is ( t+ ` R ) and ReflTransGen r is ( t* ` R ) , which in set.mm
is reflexive only on the field of ` R ` .  A relation ` R ` is irreflexive
when ( R i^i _I ) = (/) (see ~ intirr ) and asymmetric when
( R i^i `' R ) = (/) ."""
AUTHOR = "opus"
REL = "Mathlib.Logic.Relation"
UNB = "Mathlib.Order.Defs.Unbundled"


def thm(label, lean, text, concl, steps, hyps=(), module=REL, dv=()):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=list(steps), dvlines=list(dv),
    )


P = "( R e. V /\\ Rel R )"
TS = "( t* ` R )"
TR = "( t*rec ` R )"
TP = "( t+ ` R )"
IUN = "U_ n e. NN0 ( R ^r n )"


def fld(r):
    """The identity on the field of a relation."""
    return f"( _I |` ( dom {r} u. ran {r} ) )"


def body(r, z="z"):
    """The defining property of the reflexive-transitive closure."""
    return f"( {fld(r)} C_ {z} /\\ {r} C_ {z} /\\ ( {z} o. {z} ) C_ {z} )"


def cl(r):
    """The class whose intersection is the closure."""
    return f"{{ z | {body(r)} }}"


def elcl(pre, r, t, ph):
    """Steps showing ` t ` is in cl(r) under ph from steps pre+f, +l, +t."""
    return [
        (pre + "e1", "id", "", f"|- ( z = {t} -> z = {t} )"),
        (pre + "e2", "coeq12d", pre + "e1 " + pre + "e1"),
        (pre + "e3", "sseq12d", pre + "e2 " + pre + "e1"),
        (pre + "e4", "sseq2", "",
         f"|- ( z = {t} -> ( {fld(r)} C_ z <-> {fld(r)} C_ {t} ) )"),
        (pre + "e5", "sseq2", "",
         f"|- ( z = {t} -> ( {r} C_ z <-> {r} C_ {t} ) )"),
        (pre + "e6", "3anbi123d", pre + "e4 " + pre + "e5 " + pre + "e3"),
        (pre + "e7", "elabg", pre + "e6",
         f"|- ( {t} e. _V -> ( {t} e. {cl(r)} <-> {body(r, t)} ) )"),
        (pre + "e8", "fvex", "", f"|- {t} e. _V"),
        (pre + "e9", "ax-mp", pre + "e8 " + pre + "e7"),
        (pre + "e10", "a1i", pre + "e9",
         f"|- ( {ph} -> ( {t} e. {cl(r)} <-> {body(r, t)} ) )"),
        (pre + "e11", "mpbir3and",
         pre + "f " + pre + "l " + pre + "t " + pre + "e10"),
    ]


def rtsteps(ph, r, ev, rel, pre):
    """Steps for ` r C_ ( t* ` r ) ` and transitivity of ` ( t* ` r ) ` ,
    given steps ev ( ph -> r e. V ) and rel ( ph -> Rel r )."""
    ts, tr = f"( t* ` {r} )", f"( t*rec ` {r} )"
    return [
        (pre + "1", "dfrtrcl2", rel, f"|- ( {ph} -> {ts} = {tr} )"),
        (pre + "2", "rtrclreclem1", ev),
        (pre + "lb", "sseqtrrd", pre + "2 " + pre + "1"),
        (pre + "3", "rtrclreclem3", rel),
        (pre + "4", "coeq12d", pre + "1 " + pre + "1"),
        (pre + "5", "sseq12d", pre + "4 " + pre + "1"),
        (pre + "tr", "mpbird", pre + "3 " + pre + "5"),
    ]


rtrclrecfv = thm(
    "rtrclrecfv", None,
    "Value of the reflexive-transitive closure built as the union of all "
    "powers of a relation.  Compare ~ dfrtrclrec2 .",
    f"|- ( R e. V -> {TR} = {IUN} )",
    [
        ("a1", "oveq1", "", "|- ( r = R -> ( r ^r n ) = ( R ^r n ) )"),
        ("a2", "iuneq2d", "a1",
         f"|- ( r = R -> U_ n e. NN0 ( r ^r n ) = {IUN} )"),
        ("a3", "df-rtrclrec", "",
         "|- t*rec = ( r e. _V |-> U_ n e. NN0 ( r ^r n ) )"),
        ("a4", "fvmptg", "a2 a3",
         f"|- ( ( R e. _V /\\ {IUN} e. _V ) -> {TR} = {IUN} )"),
        ("a5", "elex", "", "|- ( R e. V -> R e. _V )"),
        ("a6", "nn0ex", ""),
        ("a7", "ovex", "", "|- ( R ^r n ) e. _V"),
        ("a8", "iunex", "a6 a7", f"|- {IUN} e. _V"),
        ("a9", "a1i", "a8", f"|- ( R e. V -> {IUN} e. _V )"),
        ("qed", "syl2anc", "a5 a9 a4"),
    ],
    dv=["$d n r R $."],
)

IX = f"|^| {cl('R')}"
IXX = ("|^| { z | ( ( _I |` ( dom x u. ran x ) ) C_ z /\\ x C_ z /\\ "
       "( z o. z ) C_ z ) }")
rtrclfv = thm(
    "rtrclfv", None,
    "The reflexive-transitive closure of a relation, as the intersection "
    "of all transitive relations containing it and the identity on its "
    "field.  Compare ~ trclfv .",
    f"|- ( {P} -> {TS} = {IX} )",
    [
        ("b1", "dmeq", "", "|- ( x = R -> dom x = dom R )"),
        ("b2", "rneq", "", "|- ( x = R -> ran x = ran R )"),
        ("b3", "uneq12d", "b1 b2"),
        ("b4", "reseq2d", "b3",
         f"|- ( x = R -> ( _I |` ( dom x u. ran x ) ) = {fld('R')} )"),
        ("b5", "sseq1d", "b4",
         f"|- ( x = R -> ( ( _I |` ( dom x u. ran x ) ) C_ z <-> "
         f"{fld('R')} C_ z ) )"),
        ("b6", "sseq1", "", "|- ( x = R -> ( x C_ z <-> R C_ z ) )"),
        ("b7", "biidd", "",
         "|- ( x = R -> ( ( z o. z ) C_ z <-> ( z o. z ) C_ z ) )"),
        ("b8", "3anbi123d", "b5 b6 b7"),
        ("b9", "abbidv", "b8", f"|- ( x = R -> {IXX[4:]} = {cl('R')} )"),
        ("b10", "inteqd", "b9"),
        ("b11", "df-rtrcl", "", f"|- t* = ( x e. _V |-> {IXX} )"),
        ("b12", "fvmptg", "b10 b11",
         f"|- ( ( R e. _V /\\ {IX} e. _V ) -> {TS} = {IX} )"),
        ("c1", "elex", "", "|- ( R e. V -> R e. _V )"),
        ("c2", "adantr", "c1", f"|- ( {P} -> R e. _V )"),
        ("d1", "simpr", "", f"|- ( {P} -> Rel R )"),
        ("d2", "simpl", "", f"|- ( {P} -> R e. V )"),
        ("d3", "rtrclreclem2", "d1 d2"),
        ("d4", "relfld", "", "|- ( Rel R -> U. U. R = ( dom R u. ran R ) )"),
        ("d5", "syl", "d1 d4"),
        ("d6", "reseq2d", "d5",
         f"|- ( {P} -> ( _I |` U. U. R ) = {fld('R')} )"),
        ("gf", "eqsstrrd", "d6 d3"),
        ("gl", "rtrclreclem1", "d2"),
        ("gt", "rtrclreclem3", "d1"),
    ] + elcl("g", "R", TR, P) + [
        ("e12", "ne0i", "", f"|- ( {TR} e. {cl('R')} -> {cl('R')} =/= (/) )"),
        ("e13", "syl", "ge11 e12"),
        ("e14", "intex", "",
         f"|- ( {cl('R')} =/= (/) <-> {IX} e. _V )"),
        ("e15", "sylib", "e13 e14"),
        ("qed", "syl2anc", "c2 e15 b12"),
    ],
    dv=["$d x z R $.", "$d z V $."],
)

trclfvcoss1 = thm(
    "trclfvcoss1", "Relation.TransGen.head",
    "Prepending a step of a relation to a path in its transitive closure "
    "gives a path in the transitive closure.",
    f"|- ( R e. V -> ( {TP} o. R ) C_ {TP} )",
    [
        ("a", "trclfvlb", "", f"|- ( R e. V -> R C_ {TP} )"),
        ("b", "coss2", "",
         f"|- ( R C_ {TP} -> ( {TP} o. R ) C_ ( {TP} o. {TP} ) )"),
        ("c", "syl", "a b"),
        ("d", "trclfvcotr", "", f"|- ( R e. V -> ( {TP} o. {TP} ) C_ {TP} )"),
        ("qed", "sstrd", "c d"),
    ],
)

rtrclfvcoss1 = thm(
    "rtrclfvcoss1", "Relation.ReflTransGen.head",
    "Prepending a step of a relation to a path in its reflexive-transitive "
    "closure gives a path in the reflexive-transitive closure.",
    f"|- ( {P} -> ( {TS} o. R ) C_ {TS} )",
    [
        ("s1", "simpl", "", f"|- ( {P} -> R e. V )"),
        ("s2", "simpr", "", f"|- ( {P} -> Rel R )"),
    ] + rtsteps(P, "R", "s1", "s2", "l") + [
        ("c1", "coss2", "",
         f"|- ( R C_ {TS} -> ( {TS} o. R ) C_ ( {TS} o. {TS} ) )"),
        ("c2", "syl", "llb c1"),
        ("qed", "sstrd", "c2 ltr"),
    ],
)

rtrclfvcoss2 = thm(
    "rtrclfvcoss2", "Relation.ReflTransGen.tail",
    "Appending a step of a relation to a path in its reflexive-transitive "
    "closure gives a path in the reflexive-transitive closure.",
    f"|- ( {P} -> ( R o. {TS} ) C_ {TS} )",
    [
        ("s1", "simpl", "", f"|- ( {P} -> R e. V )"),
        ("s2", "simpr", "", f"|- ( {P} -> Rel R )"),
    ] + rtsteps(P, "R", "s1", "s2", "l") + [
        ("c1", "coss1", "",
         f"|- ( R C_ {TS} -> ( R o. {TS} ) C_ ( {TS} o. {TS} ) )"),
        ("c2", "syl", "llb c1"),
        ("qed", "sstrd", "c2 ltr"),
    ],
)

CLT = "{ x | ( R C_ x /\\ ( x o. x ) C_ x ) }"
trclssrtrcl = thm(
    "trclssrtrcl", "Relation.transGen__le__reflTransGen",
    "The transitive closure of a relation is included in its "
    "reflexive-transitive closure.",
    f"|- ( {P} -> {TP} C_ {TS} )",
    [
        ("s1", "simpl", "", f"|- ( {P} -> R e. V )"),
        ("s2", "simpr", "", f"|- ( {P} -> Rel R )"),
    ] + rtsteps(P, "R", "s1", "s2", "l") + [
        ("e1", "id", "", f"|- ( x = {TS} -> x = {TS} )"),
        ("e2", "coeq12d", "e1 e1"),
        ("e3", "sseq12d", "e2 e1"),
        ("e4", "sseq2", "", f"|- ( x = {TS} -> ( R C_ x <-> R C_ {TS} ) )"),
        ("e5", "anbi12d", "e4 e3"),
        ("e6", "elabg", "e5",
         f"|- ( {TS} e. _V -> ( {TS} e. {CLT} <-> "
         f"( R C_ {TS} /\\ ( {TS} o. {TS} ) C_ {TS} ) ) )"),
        ("e7", "fvex", "", f"|- {TS} e. _V"),
        ("e8", "ax-mp", "e7 e6"),
        ("e9", "a1i", "e8",
         f"|- ( {P} -> ( {TS} e. {CLT} <-> "
         f"( R C_ {TS} /\\ ( {TS} o. {TS} ) C_ {TS} ) ) )"),
        ("e10", "mpbir2and", "llb ltr e9"),
        ("e11", "intss1", "", f"|- ( {TS} e. {CLT} -> |^| {CLT} C_ {TS} )"),
        ("e12", "syl", "e10 e11"),
        ("f1", "trclfv", "", f"|- ( R e. V -> {TP} = |^| {CLT} )"),
        ("f2", "syl", "s1 f1"),
        ("qed", "eqsstrd", "f2 e12"),
    ],
    dv=["$d x R $.", "$d x V $."],
)

Q = "( S e. W /\\ Rel S /\\ R C_ S )"
TSS = "( t* ` S )"
rtrclfvss = thm(
    "rtrclfvss", "Relation.ReflTransGen.mono",
    "The reflexive-transitive closure is monotone.  Compare ~ trclfvss .",
    f"|- ( {Q} -> {TS} C_ {TSS} )",
    [
        ("q1", "simp1", "", f"|- ( {Q} -> S e. W )"),
        ("q2", "simp2", "", f"|- ( {Q} -> Rel S )"),
        ("q3", "simp3", "", f"|- ( {Q} -> R C_ S )"),
        ("r1", "ssexg", "", "|- ( ( R C_ S /\\ S e. W ) -> R e. _V )"),
        ("r2", "syl2anc", "q3 q1 r1"),
        ("r3", "relss", "", "|- ( R C_ S -> ( Rel S -> Rel R ) )"),
        ("r4", "sylc", "q3 q2 r3"),
        ("r5", "rtrclfv", "",
         f"|- ( ( R e. _V /\\ Rel R ) -> {TS} = {IX} )"),
        ("r6", "syl2anc", "r2 r4 r5"),
        ("g1", "rtrclfv", "",
         f"|- ( ( S e. W /\\ Rel S ) -> {TSS} = |^| {cl('S')} )"),
        ("g2", "syl2anc", "q1 q2 g1"),
        ("h1", "simp1", "", f"|- ( {body('S')} -> {fld('S')} C_ z )"),
        ("h2", "ax-gen", "h1",
         f"|- A. z ( {body('S')} -> {fld('S')} C_ z )"),
        ("h3", "ssintab", "",
         f"|- ( {fld('S')} C_ |^| {cl('S')} <-> "
         f"A. z ( {body('S')} -> {fld('S')} C_ z ) )"),
        ("h4", "mpbir", "h2 h3"),
        ("h5", "a1i", "h4", f"|- ( {Q} -> {fld('S')} C_ |^| {cl('S')} )"),
        ("h6", "sseqtrrd", "h5 g2"),
        ("i1", "simp2", "", f"|- ( {body('S')} -> S C_ z )"),
        ("i2", "ax-gen", "i1",
         f"|- A. z ( {body('S')} -> S C_ z )"),
        ("i3", "ssintab", "",
         f"|- ( S C_ |^| {cl('S')} <-> A. z ( {body('S')} -> S C_ z ) )"),
        ("i4", "mpbir", "i2 i3"),
        ("i5", "a1i", "i4", f"|- ( {Q} -> S C_ |^| {cl('S')} )"),
        ("i6", "sseqtrrd", "i5 g2"),
        ("j1", "dmss", "", "|- ( R C_ S -> dom R C_ dom S )"),
        ("j2", "syl", "q3 j1"),
        ("j3", "rnss", "", "|- ( R C_ S -> ran R C_ ran S )"),
        ("j4", "syl", "q3 j3"),
        ("j5", "unss12", "",
         "|- ( ( dom R C_ dom S /\\ ran R C_ ran S ) -> "
         "( dom R u. ran R ) C_ ( dom S u. ran S ) )"),
        ("j6", "syl2anc", "j2 j4 j5"),
        ("j7", "ssres2", "",
         "|- ( ( dom R u. ran R ) C_ ( dom S u. ran S ) -> "
         f"{fld('R')} C_ {fld('S')} )"),
        ("j8", "syl", "j6 j7"),
        ("kf", "sstrd", "j8 h6"),
        ("kl", "sstrd", "q3 i6"),
        ("m1", "dfrtrcl2", "q2", f"|- ( {Q} -> {TSS} = ( t*rec ` S ) )"),
        ("m2", "rtrclreclem3", "q2"),
        ("m3", "coeq12d", "m1 m1"),
        ("m4", "sseq12d", "m3 m1"),
        ("kt", "mpbird", "m2 m4"),
    ] + elcl("k", "R", TSS, Q) + [
        ("n1", "intss1", "", f"|- ( {TSS} e. {cl('R')} -> {IX} C_ {TSS} )"),
        ("n2", "syl", "ke11 n1"),
        ("qed", "eqsstrd", "r6 n2"),
    ],
    dv=["$d z R $.", "$d z S $.", "$d z W $."],
)

H = (f"( {P} /\\ ( {fld('R')} C_ R /\\ ( R o. R ) C_ R ) )")
cotrrtrclfv = thm(
    "cotrrtrclfv", "Relation.reflTransGen__eq__self",
    "The reflexive-transitive closure of a relation which is transitive and "
    "reflexive on its field is the relation itself.  Compare "
    "~ cotrtrclfv .",
    f"|- ( {H} -> {TS} = R )",
    [
        ("a1", "rtrclfv", "", f"|- ( {P} -> {TS} = {IX} )"),
        ("a2", "adantr", "a1", f"|- ( {H} -> {TS} = {IX} )"),
        ("b1", "id", "", "|- ( z = R -> z = R )"),
        ("b2", "coeq12d", "b1 b1"),
        ("b3", "sseq12d", "b2 b1"),
        ("b4", "sseq2", "",
         f"|- ( z = R -> ( {fld('R')} C_ z <-> {fld('R')} C_ R ) )"),
        ("b5", "sseq2", "", "|- ( z = R -> ( R C_ z <-> R C_ R ) )"),
        ("b6", "3anbi123d", "b4 b5 b3"),
        ("b7", "elabg", "b6",
         f"|- ( R e. V -> ( R e. {cl('R')} <-> {body('R', 'R')} ) )"),
        ("c1", "simpll", "", f"|- ( {H} -> R e. V )"),
        ("c2", "syl", "c1 b7"),
        ("c3", "simprl", "", f"|- ( {H} -> {fld('R')} C_ R )"),
        ("c4", "ssidd", "", f"|- ( {H} -> R C_ R )"),
        ("c5", "simprr", "", f"|- ( {H} -> ( R o. R ) C_ R )"),
        ("c6", "mpbir3and", "c3 c4 c5 c2"),
        ("c7", "intss1", "", f"|- ( R e. {cl('R')} -> {IX} C_ R )"),
        ("c8", "syl", "c6 c7"),
        ("c9", "eqsstrd", "a2 c8"),
        ("d1", "simplr", "", f"|- ( {H} -> Rel R )"),
        ("d2", "dfrtrcl2", "d1", f"|- ( {H} -> {TS} = {TR} )"),
        ("d3", "rtrclreclem1", "c1"),
        ("d4", "sseqtrrd", "d3 d2"),
        ("qed", "eqssd", "c9 d4"),
    ],
    dv=["$d z R $.", "$d z V $."],
)

TSC = "( t* ` `' R )"
TRC = "( t*rec ` `' R )"
IUC = "U_ n e. NN0 ( `' R ^r n )"
cnvrtrclfv = thm(
    "cnvrtrclfv", "Relation.reflTransGen__swap",
    "The converse of the reflexive-transitive closure is the "
    "reflexive-transitive closure of the converse.",
    f"|- ( {P} -> `' {TS} = {TSC} )",
    [
        ("s1", "simpl", "", f"|- ( {P} -> R e. V )"),
        ("s2", "simpr", "", f"|- ( {P} -> Rel R )"),
        ("i1", "dfrtrcl2", "s2", f"|- ( {P} -> {TS} = {TR} )"),
        ("i2", "rtrclrecfv", "", f"|- ( R e. V -> {TR} = {IUN} )"),
        ("i3", "syl", "s1 i2"),
        ("i4", "eqtrd", "i1 i3"),
        ("i5", "cnveqd", "i4"),
        ("c1", "relcnv", "", f"|- Rel `' {IUN}"),
        ("c2", "relcnv", "", "|- Rel `' ( R ^r n )"),
        ("c3", "a1i", "c2", "|- ( n e. NN0 -> Rel `' ( R ^r n ) )"),
        ("c4", "reliun", "", f"|- ( Rel U_ n e. NN0 `' ( R ^r n ) <-> "
         "A. n e. NN0 Rel `' ( R ^r n ) )"),
        ("c5", "mprgbir", "c4 c3"),
        ("c6", "vex", "", "|- x e. _V"),
        ("c7", "vex", "", "|- y e. _V"),
        ("c8", "opelcnv", "c6 c7",
         f"|- ( <. x , y >. e. `' {IUN} <-> <. y , x >. e. {IUN} )"),
        ("c9", "eliun", "", f"|- ( <. y , x >. e. {IUN} <-> "
         "E. n e. NN0 <. y , x >. e. ( R ^r n ) )"),
        ("c10", "opelcnv", "c6 c7", "|- ( <. x , y >. e. `' ( R ^r n ) <-> "
         "<. y , x >. e. ( R ^r n ) )"),
        ("c11", "rexbii", "c10",
         "|- ( E. n e. NN0 <. x , y >. e. `' ( R ^r n ) <-> "
         "E. n e. NN0 <. y , x >. e. ( R ^r n ) )"),
        ("c12", "eliun", "", f"|- ( <. x , y >. e. U_ n e. NN0 `' ( R ^r n ) <-> "
         "E. n e. NN0 <. x , y >. e. `' ( R ^r n ) )"),
        ("c13", "bitri", "c8 c9"),
        ("c14", "bitri", "c12 c11"),
        ("c15", "bitr4i", "c13 c14"),
        ("i6", "eqrelriiv", "c1 c5 c15"),
        ("i7", "a1i", "i6",
         f"|- ( {P} -> `' {IUN} = U_ n e. NN0 `' ( R ^r n ) )"),
        ("i8", "eqtrd", "i5 i7"),
        ("j1", "simpr", "", f"|- ( ( {P} /\\ n e. NN0 ) -> n e. NN0 )"),
        ("j2", "simpll", "", f"|- ( ( {P} /\\ n e. NN0 ) -> R e. V )"),
        ("j3", "relexpcnv", "",
         "|- ( ( n e. NN0 /\\ R e. V ) -> `' ( R ^r n ) = ( `' R ^r n ) )"),
        ("j4", "syl2anc", "j1 j2 j3"),
        ("j5", "iuneq2dv", "j4"),
        ("j6", "eqtrd", "i8 j5"),
        ("k1", "relcnv", "", "|- Rel `' R"),
        ("k2", "a1i", "k1", f"|- ( {P} -> Rel `' R )"),
        ("k3", "dfrtrcl2", "k2", f"|- ( {P} -> {TSC} = {TRC} )"),
        ("k4", "cnvexg", "", "|- ( R e. V -> `' R e. _V )"),
        ("k5", "syl", "s1 k4"),
        ("k6", "rtrclrecfv", "", f"|- ( `' R e. _V -> {TRC} = {IUC} )"),
        ("k7", "syl", "k5 k6"),
        ("k8", "eqtrd", "k3 k7"),
        ("qed", "eqtr4d", "j6 k8"),
    ],
    dv=["$d n x y R $.", "$d n x y V $."],
)

C3 = "( R e. V /\\ S e. W /\\ R C_ ( t+ ` S ) )"
TPS = "( t+ ` S )"
trclfvss2 = thm(
    "trclfvss2", "Relation.TransGen.closed",
    "If a relation is included in the transitive closure of another, so is "
    "its transitive closure.  Compare ~ trclfvss .",
    f"|- ( {C3} -> {TP} C_ {TPS} )",
    [
        ("a1", "simp1", "", f"|- ( {C3} -> R e. V )"),
        ("a2", "fvex", "", f"|- {TPS} e. _V"),
        ("a3", "a1i", "a2", f"|- ( {C3} -> {TPS} e. _V )"),
        ("a4", "simp3", "", f"|- ( {C3} -> R C_ {TPS} )"),
        ("a5", "trclfvss", "",
         f"|- ( ( R e. V /\\ {TPS} e. _V /\\ R C_ {TPS} ) -> "
         f"{TP} C_ ( t+ ` {TPS} ) )"),
        ("a6", "syl3anc", "a1 a3 a4 a5"),
        ("b1", "simp2", "", f"|- ( {C3} -> S e. W )"),
        ("b2", "trclidm", "", f"|- ( S e. W -> ( t+ ` {TPS} ) = {TPS} )"),
        ("b3", "syl", "b1 b2"),
        ("qed", "sseqtrd", "a6 b3"),
    ],
)

T0 = "( R i^i _I )"
TA = "( R i^i `' R )"
asymirr = thm(
    "asymirr", "Std.Asymm.irrefl",
    "An asymmetric relation is irreflexive.",
    f"|- ( {TA} = (/) -> {T0} = (/) )",
    [
        ("k1", "inss2", "", f"|- {T0} C_ _I"),
        ("k2", "iss", "", f"|- ( {T0} C_ _I <-> {T0} = ( _I |` dom {T0} ) )"),
        ("k3", "mpbi", "k1 k2"),
        ("k4", "cnveqi", "k3"),
        ("k5", "cnvresid", "",
         f"|- `' ( _I |` dom {T0} ) = ( _I |` dom {T0} )"),
        ("k6", "eqtri", "k4 k5"),
        ("k7", "eqtr4i", "k6 k3"),
        ("k8", "cnvin", "", f"|- `' {T0} = ( `' R i^i `' _I )"),
        ("k9", "inss1", "", "|- ( `' R i^i `' _I ) C_ `' R"),
        ("k10", "eqsstri", "k8 k9"),
        ("k11", "eqsstrri", "k7 k10"),
        ("k12", "inss1", "", f"|- {T0} C_ R"),
        ("k13", "ssini", "k12 k11"),
        ("k14", "sseq2", "",
         f"|- ( {TA} = (/) -> ( {T0} C_ {TA} <-> {T0} C_ (/) ) )"),
        ("k15", "mpbii", "k13 k14"),
        ("k16", "ss0", "", f"|- ( {T0} C_ (/) -> {T0} = (/) )"),
        ("qed", "syl", "k15 k16"),
    ],
    module=UNB,
)

asymantisym = thm(
    "asymantisym", "Std.Asymm.antisymm",
    "An asymmetric relation is antisymmetric.  Compare ~ intasym .",
    f"|- ( {TA} = (/) -> {TA} C_ _I )",
    [
        ("a1", "0ss", "", "|- (/) C_ _I"),
        ("a2", "sseq1", "", f"|- ( {TA} = (/) -> ( {TA} C_ _I <-> (/) C_ _I ) )"),
        ("qed", "mpbiri", "a1 a2"),
    ],
    module=UNB,
)

M = f"( ( R o. R ) C_ R /\\ {T0} = (/) )"
DT = f"( _I |` dom {TA} )"
trirrasym = thm(
    "trirrasym", "asymm__of__isTrans__of__irrefl",
    "A transitive irreflexive relation is asymmetric.  Compare ~ po2nr .",
    f"|- ( {M} -> {TA} = (/) )",
    [
        ("m1", "cnvin", "", f"|- `' {TA} = ( `' R i^i `' `' R )"),
        ("m2", "inss2", "", "|- ( `' R i^i `' `' R ) C_ `' `' R"),
        ("m3", "cnvcnvss", "", "|- `' `' R C_ R"),
        ("m4", "sstri", "m2 m3"),
        ("m5", "eqsstri", "m1 m4"),
        ("m6", "a1i", "m5", f"|- ( {M} -> `' {TA} C_ R )"),
        ("m7", "inss1", "", f"|- {TA} C_ R"),
        ("m8", "a1i", "m7", f"|- ( {M} -> {TA} C_ R )"),
        ("m9", "coss12d", "m6 m8"),
        ("m10", "simpl", "", f"|- ( {M} -> ( R o. R ) C_ R )"),
        ("m11", "sstrd", "m9 m10"),
        ("n1", "idresdmsscocnv1", "", f"|- {DT} C_ ( `' {TA} o. {TA} )"),
        ("n2", "a1i", "n1", f"|- ( {M} -> {DT} C_ ( `' {TA} o. {TA} ) )"),
        ("n3", "sstrd", "n2 m11"),
        ("n4", "resss", "", f"|- {DT} C_ _I"),
        ("n5", "a1i", "n4", f"|- ( {M} -> {DT} C_ _I )"),
        ("n6", "ssind", "n3 n5"),
        ("n7", "simpr", "", f"|- ( {M} -> {T0} = (/) )"),
        ("n8", "sseqtrd", "n6 n7"),
        ("n9", "ss0", "", f"|- ( {DT} C_ (/) -> {DT} = (/) )"),
        ("n10", "syl", "n8 n9"),
        ("n11", "dmeqd", "n10"),
        ("n12", "dmresi", "", f"|- dom {DT} = dom {TA}"),
        ("n13", "dm0", "", "|- dom (/) = (/)"),
        ("n14", "3eqtr3g", "n11 n12 n13"),
        ("p1", "relcnv", "", "|- Rel `' R"),
        ("p2", "relin2", "", f"|- ( Rel `' R -> Rel {TA} )"),
        ("p3", "ax-mp", "p1 p2"),
        ("p4", "reldm0", "", f"|- ( Rel {TA} -> ( {TA} = (/) <-> "
         f"dom {TA} = (/) ) )"),
        ("p5", "ax-mp", "p3 p4"),
        ("qed", "sylibr", "n14 p5"),
    ],
    module=UNB,
)

RF = "( R o. F )"
G = "( `' F o. ( R o. F ) )"
FF = "( F o. `' F )"
K = "( Fun F /\\ ( R o. R ) C_ R )"
cotrcnvco = thm(
    "cotrcnvco", "IsTrans.comap",
    "The pullback of a transitive relation along a function, related "
    "elements being those whose images are related, is transitive.  "
    "Compare ~ cotr .",
    f"|- ( {K} -> ( {G} o. {G} ) C_ {G} )",
    [
        ("a1", "funcocnv2", "", f"|- ( Fun F -> {FF} = ( _I |` ran F ) )"),
        ("a2", "resss", "", "|- ( _I |` ran F ) C_ _I"),
        ("a3", "a1i", "a2", "|- ( Fun F -> ( _I |` ran F ) C_ _I )"),
        ("a4", "eqsstrd", "a1 a3"),
        ("a5", "coss1", "",
         f"|- ( {FF} C_ _I -> ( {FF} o. {RF} ) C_ ( _I o. {RF} ) )"),
        ("a6", "syl", "a4 a5"),
        ("a7", "relco", "", f"|- Rel {RF}"),
        ("a8", "coi2", "", f"|- ( Rel {RF} -> ( _I o. {RF} ) = {RF} )"),
        ("a9", "ax-mp", "a7 a8"),
        ("a10", "a1i", "a9", f"|- ( Fun F -> ( _I o. {RF} ) = {RF} )"),
        ("a11", "sseqtrd", "a6 a10"),
        ("a12", "coass", "", f"|- ( {FF} o. {RF} ) = ( F o. {G} )"),
        ("a13", "eqsstrrid", "a12 a11"),
        ("a14", "coss2", "",
         f"|- ( ( F o. {G} ) C_ {RF} -> ( R o. ( F o. {G} ) ) C_ "
         f"( R o. {RF} ) )"),
        ("a15", "syl", "a13 a14"),
        ("a16", "adantr", "a15",
         f"|- ( {K} -> ( R o. ( F o. {G} ) ) C_ ( R o. {RF} ) )"),
        ("b1", "simpr", "", f"|- ( {K} -> ( R o. R ) C_ R )"),
        ("b2", "coss1", "",
         f"|- ( ( R o. R ) C_ R -> ( ( R o. R ) o. F ) C_ {RF} )"),
        ("b3", "syl", "b1 b2"),
        ("b4", "coass", "", f"|- ( ( R o. R ) o. F ) = ( R o. {RF} )"),
        ("b5", "eqsstrrid", "b4 b3"),
        ("b6", "sstrd", "a16 b5"),
        ("b7", "coass", "", f"|- ( {RF} o. {G} ) = ( R o. ( F o. {G} ) )"),
        ("b8", "eqsstrid", "b7 b6"),
        ("b9", "coss2", "",
         f"|- ( ( {RF} o. {G} ) C_ {RF} -> ( `' F o. ( {RF} o. {G} ) ) C_ "
         f"{G} )"),
        ("b10", "syl", "b8 b9"),
        ("b11", "coass", "",
         f"|- ( {G} o. {G} ) = ( `' F o. ( {RF} o. {G} ) )"),
        ("qed", "eqsstrid", "b11 b10"),
    ],
)

cnvsymcnvco = thm(
    "cnvsymcnvco", "Std.Symm.comap",
    "The pullback of a symmetric relation along a class ` F ` , related "
    "elements being those whose images are related, is symmetric.  "
    "Compare ~ cnvsym .",
    f"|- ( `' R C_ R -> `' {G} C_ {G} )",
    [
        ("a1", "cnvco", "", f"|- `' {G} = ( `' {RF} o. `' `' F )"),
        ("a2", "cocnvcnv2", "",
         f"|- ( `' {RF} o. `' `' F ) = ( `' {RF} o. F )"),
        ("a3", "cnvco", "", f"|- `' {RF} = ( `' F o. `' R )"),
        ("a4", "coeq1i", "a3",
         f"|- ( `' {RF} o. F ) = ( ( `' F o. `' R ) o. F )"),
        ("a5", "coass", "",
         "|- ( ( `' F o. `' R ) o. F ) = ( `' F o. ( `' R o. F ) )"),
        ("a6", "3eqtri", "a1 a2 a4"),
        ("a7", "eqtri", "a6 a5"),
        ("b1", "coss1", "", f"|- ( `' R C_ R -> ( `' R o. F ) C_ {RF} )"),
        ("b2", "coss2", "",
         f"|- ( ( `' R o. F ) C_ {RF} -> ( `' F o. ( `' R o. F ) ) C_ {G} )"),
        ("b3", "syl", "b1 b2"),
        ("qed", "eqsstrid", "a7 b3"),
    ],
)

ALL = [
    rtrclrecfv, rtrclfv, trclfvcoss1, rtrclfvcoss1, rtrclfvcoss2,
    trclssrtrcl, rtrclfvss, cotrrtrclfv, cnvrtrclfv, trclfvss2,
    asymirr, asymantisym, trirrasym, cotrcnvco, cnvsymcnvco,
]
