"""A toolkit for the reflexive-transitive closure ( t* ` R ) : one step,
reflexivity on the field, transitivity, adding a step at either end,
decomposition at the last and at the first step, invariants, determinism for
functions and images under a map.  These are general theorems, used by the
computability part for several steps of beta reduction and of a Turing
machine.  In set.mm ( t* ` R ) is reflexive only on ( dom R u. ran R ) .
The inductions use ~ rtrclind ."""
AUTHOR = "opus"

VR = "( R e. V /\\ Rel R )"
VF = "( R e. V /\\ Fun R )"
VS = "( S e. W /\\ Rel S )"
TS = "( t* ` R )"
TSS = "( t* ` S )"
TR = "( t*rec ` R )"
FLD = "( dom R u. ran R )"
FLDS = "( dom S u. ran S )"
IUN = "U_ n e. NN0 ( R ^r n )"


def thm(label, text, concl, steps, dv=()):
    """Packs one theorem without a Lean counterpart."""
    return dict(
        label=label, lean=None, module=None, text=text, hyps=[],
        concl=concl, steps=list(steps), dvlines=list(dv),
    )


def dvs(bound, classes):
    """Distinct variable lines between setvars and each class variable."""
    return [f"$d {bound} {c} $." for c in classes]


def rtsteps(ph, ev, rel, pre):
    """Steps for ` R C_ ( t* ` R ) ` and transitivity of ` ( t* ` R ) ` ,
    given steps ev ( ph -> R e. V ) and rel ( ph -> Rel R )."""
    return [
        (pre + "1", "dfrtrcl2", rel, f"|- ( {ph} -> {TS} = {TR} )"),
        (pre + "2", "rtrclreclem1", ev),
        (pre + "lb", "sseqtrrd", pre + "2 " + pre + "1"),
        (pre + "3", "rtrclreclem3", rel),
        (pre + "4", "coeq12d", pre + "1 " + pre + "1"),
        (pre + "5", "sseq12d", pre + "4 " + pre + "1"),
        (pre + "tr", "mpbird", pre + "3 " + pre + "5"),
    ]


def sets(pre, ctx, vr, br, a, b):
    """Steps ` pre+a ` ( ctx -> a e. _V ) and ` pre+b ` ( ctx -> b e. _V )
    from steps vr ( ctx -> VR ) and br ( ctx -> a ( t* ` R ) b )."""
    return [
        (pre + "r0", "relrtrclfv", "", f"|- ( {VR} -> Rel {TS} )"),
        (pre + "r1", "syl", f"{vr} {pre}r0"),
        (pre + "r2", "brrelex1", "",
         f"|- ( ( Rel {TS} /\\ {a} {TS} {b} ) -> {a} e. _V )"),
        (pre + "r3", "brrelex2", "",
         f"|- ( ( Rel {TS} /\\ {a} {TS} {b} ) -> {b} e. _V )"),
        (pre + "a", "syl2anc", f"{pre}r1 {br} {pre}r2"),
        (pre + "b", "syl2anc", f"{pre}r1 {br} {pre}r3"),
    ]


def induct(pre, eqs, rel, aset, bset, base, step):
    """The four substitution steps and ~ rtrclind with i , j , k ."""
    return (
        eqs(pre + "4", "i", "A") + eqs(pre + "5", "i", "k")
        + eqs(pre + "6", "i", "j") + eqs(pre + "7", "k", "B") + [
            (pre + "ind", "rtrclind",
             f"{rel} {aset} {bset} {pre}4 {pre}5 {pre}6 {pre}7 "
             f"{base} {step}"),
        ]
    )


relrtrclfv = thm(
    "relrtrclfv",
    "The reflexive-transitive closure of a relation is a relation.  "
    "Compare ~ reltrclfv .",
    f"|- ( {VR} -> Rel {TS} )",
    [
        ("s1", "simpl", "", f"|- ( {VR} -> R e. V )"),
        ("s2", "simpr", "", f"|- ( {VR} -> Rel R )"),
        ("a1", "oveq1", "", "|- ( r = R -> ( r ^r n ) = ( R ^r n ) )"),
        ("a2", "iuneq2d", "a1",
         f"|- ( r = R -> U_ n e. NN0 ( r ^r n ) = {IUN} )"),
        ("a3", "df-rtrclrec", "",
         "|- t*rec = ( r e. _V |-> U_ n e. NN0 ( r ^r n ) )"),
        ("a4", "fvmptg", "a2 a3",
         f"|- ( ( R e. _V /\\ {IUN} e. _V ) -> {TR} = {IUN} )"),
        ("a5", "elex", "", "|- ( R e. V -> R e. _V )"),
        ("a6", "syl", "s1 a5"),
        ("a7", "nn0ex", ""),
        ("a8", "ovex", "", "|- ( R ^r n ) e. _V"),
        ("a9", "iunex", "a7 a8", f"|- {IUN} e. _V"),
        ("a10", "a1i", "a9", f"|- ( {VR} -> {IUN} e. _V )"),
        ("a11", "syl2anc", "a6 a10 a4"),
        ("b1", "dfrtrcl2", "s2", f"|- ( {VR} -> {TS} = {TR} )"),
        ("b2", "eqtrd", "b1 a11"),
        ("b3", "releqd", "b2"),
        ("c1", "adantr", "s2", f"|- ( ( {VR} /\\ n e. NN0 ) -> Rel R )"),
        ("c2", "simpr", "", f"|- ( ( {VR} /\\ n e. NN0 ) -> n e. NN0 )"),
        ("c3", "relexpreld", "c1 c2"),
        ("c4", "ralrimiva", "c3",
         f"|- ( {VR} -> A. n e. NN0 Rel ( R ^r n ) )"),
        ("c5", "reliun", "",
         f"|- ( Rel {IUN} <-> A. n e. NN0 Rel ( R ^r n ) )"),
        ("c6", "sylibr", "c4 c5"),
        ("qed", "mpbird", "c6 b3"),
    ],
    dv=["$d n r R $.", "$d n V $."],
)

rtrclbr1 = thm(
    "rtrclbr1",
    "A relation is included in its reflexive-transitive closure, stated "
    "for one step.  Compare ~ rtrclreclem1 .",
    f"|- ( ( {VR} /\\ A R B ) -> A {TS} B )",
    [
        ("s1", "simpl", "", f"|- ( {VR} -> R e. V )"),
        ("s2", "simpr", "", f"|- ( {VR} -> Rel R )"),
    ] + rtsteps(VR, "s1", "s2", "l") + [
        ("c1", "ssbrd", "llb", f"|- ( {VR} -> ( A R B -> A {TS} B ) )"),
        ("qed", "imp", "c1"),
    ],
)

P2 = f"( {VR} /\\ A e. {FLD} )"
rtrclrefl = thm(
    "rtrclrefl",
    "The reflexive-transitive closure of a relation is reflexive on the "
    "field of the relation.  Compare ~ rtrclreclem2 .",
    f"|- ( {P2} -> A {TS} A )",
    [
        ("s1", "simpl", "", f"|- ( {VR} -> R e. V )"),
        ("s2", "simpr", "", f"|- ( {VR} -> Rel R )"),
        ("d3", "rtrclreclem2", "s2 s1"),
        ("d4", "relfld", "", f"|- ( Rel R -> U. U. R = {FLD} )"),
        ("d5", "syl", "s2 d4"),
        ("d6", "reseq2d", "d5",
         f"|- ( {VR} -> ( _I |` U. U. R ) = ( _I |` {FLD} ) )"),
        ("d7", "eqsstrrd", "d6 d3"),
        ("d8", "dfrtrcl2", "s2", f"|- ( {VR} -> {TS} = {TR} )"),
        ("d9", "sseqtrrd", "d7 d8"),
        ("e1", "adantr", "d9", f"|- ( {P2} -> ( _I |` {FLD} ) C_ {TS} )"),
        ("e2", "ssbrd", "e1",
         f"|- ( {P2} -> ( A ( _I |` {FLD} ) A -> A {TS} A ) )"),
        ("e3", "simpr", "", f"|- ( {P2} -> A e. {FLD} )"),
        ("e4", "resieq", "",
         f"|- ( ( A e. {FLD} /\\ A e. {FLD} ) -> "
         f"( A ( _I |` {FLD} ) A <-> A = A ) )"),
        ("e5", "syl2anc", "e3 e3 e4"),
        ("e6", "eqidd", "", f"|- ( {P2} -> A = A )"),
        ("e7", "mpbird", "e6 e5"),
        ("qed", "mpd", "e7 e2"),
    ],
)

Q3 = f"( {VR} /\\ A {TS} B /\\ B {TS} C )"
rtrcltr = thm(
    "rtrcltr",
    "The reflexive-transitive closure of a relation is transitive.  "
    "Compare ~ rtrclreclem3 .",
    f"|- ( {Q3} -> A {TS} C )",
    [
        ("s1", "simp1l", "", f"|- ( {Q3} -> R e. V )"),
        ("s2", "simp1r", "", f"|- ( {Q3} -> Rel R )"),
    ] + rtsteps(Q3, "s1", "s2", "l") + [
        ("v0", "simp1", "", f"|- ( {Q3} -> {VR} )"),
        ("h1", "simp2", "", f"|- ( {Q3} -> A {TS} B )"),
        ("h2", "simp3", "", f"|- ( {Q3} -> B {TS} C )"),
    ] + sets("x", Q3, "v0", "h1", "A", "B") + sets(
        "y", Q3, "v0", "h2", "B", "C") + [
        ("z1", "3jca", "xa yb xb"),
        ("z2", "jca", "h1 h2"),
        ("z3", "brcogw", "",
         f"|- ( ( ( A e. _V /\\ C e. _V /\\ B e. _V ) /\\ "
         f"( A {TS} B /\\ B {TS} C ) ) -> A ( {TS} o. {TS} ) C )"),
        ("z4", "syl2anc", "z1 z2 z3"),
        ("z5", "ssbrd", "ltr",
         f"|- ( {Q3} -> ( A ( {TS} o. {TS} ) C -> A {TS} C ) )"),
        ("qed", "mpd", "z4 z5"),
    ],
)

QR = f"( {VR} /\\ A {TS} B /\\ B R C )"
rtrclstepr = thm(
    "rtrclstepr",
    "Appending a step of a relation to a path in its reflexive-transitive "
    "closure.  Compare ~ rtrclfvcoss2 .",
    f"|- ( {QR} -> A {TS} C )",
    [
        ("a", "simp1", "", f"|- ( {QR} -> {VR} )"),
        ("b", "simp3", "", f"|- ( {QR} -> B R C )"),
        ("c", "jca", "a b"),
        ("d", "rtrclbr1", "", f"|- ( ( {VR} /\\ B R C ) -> B {TS} C )"),
        ("e", "syl", "c d"),
        ("f", "simp2", "", f"|- ( {QR} -> A {TS} B )"),
        ("g", "rtrcltr", "",
         f"|- ( ( {VR} /\\ A {TS} B /\\ B {TS} C ) -> A {TS} C )"),
        ("qed", "syl3anc", "a f e g"),
    ],
)

QL = f"( {VR} /\\ A R B /\\ B {TS} C )"
rtrclstepl = thm(
    "rtrclstepl",
    "Prepending a step of a relation to a path in its reflexive-transitive "
    "closure.  Compare ~ rtrclfvcoss1 .",
    f"|- ( {QL} -> A {TS} C )",
    [
        ("a", "simp1", "", f"|- ( {QL} -> {VR} )"),
        ("b", "simp2", "", f"|- ( {QL} -> A R B )"),
        ("c", "jca", "a b"),
        ("d", "rtrclbr1", "", f"|- ( ( {VR} /\\ A R B ) -> A {TS} B )"),
        ("e", "syl", "c d"),
        ("f", "simp3", "", f"|- ( {QL} -> B {TS} C )"),
        ("g", "rtrcltr", "",
         f"|- ( ( {VR} /\\ A {TS} B /\\ B {TS} C ) -> A {TS} C )"),
        ("qed", "syl3anc", "a e f g"),
    ],
)

E = f"( {VR} /\\ A {TS} B )"
DV5 = dvs("i j k x", ["A", "B", "R", "V"])


def tcr(v):
    """Induction statement of ~ rtrclcaser ."""
    return f"( A = {v} \\/ E. x ( A {TS} x /\\ x R {v} ) )"


def eqcr(p, a, b):
    """Substitution steps for tcr."""
    return [
        (p + "a", "eqeq2", "", f"|- ( {a} = {b} -> ( A = {a} <-> A = {b} ) )"),
        (p + "b", "breq2", "", f"|- ( {a} = {b} -> ( x R {a} <-> x R {b} ) )"),
        (p + "c", "anbi2d", p + "b",
         f"|- ( {a} = {b} -> ( ( A {TS} x /\\ x R {a} ) <-> "
         f"( A {TS} x /\\ x R {b} ) ) )"),
        (p + "d", "exbidv", p + "c",
         f"|- ( {a} = {b} -> ( E. x ( A {TS} x /\\ x R {a} ) <-> "
         f"E. x ( A {TS} x /\\ x R {b} ) ) )"),
        (p, "orbi12d", p + "a " + p + "d"),
    ]


C1 = f"( ( {E} /\\ j R k ) /\\ {tcr('j')} )"
D1 = f"( ( {E} /\\ j R k ) /\\ A = j )"
I2 = f"( ( {E} /\\ j R k ) /\\ ( A {TS} x /\\ x R j ) )"
rtrclcaser = thm(
    "rtrclcaser",
    "Decomposition of a path in the reflexive-transitive closure at its "
    "last step: either it is empty or it ends with a step of the relation.",
    f"|- ( {E} -> {tcr('B')} )",
    [
        ("r1", "simplr", "", f"|- ( {E} -> Rel R )"),
        ("v0", "simpl", "", f"|- ( {E} -> {VR} )"),
        ("h1", "simpr", "", f"|- ( {E} -> A {TS} B )"),
    ] + sets("x", E, "v0", "h1", "A", "B") + [
        ("b1", "eqid", "", "|- A = A"),
        ("b2", "orci", "b1", f"|- {tcr('A')}"),
        ("b3", "a1i", "b2", f"|- ( {E} -> {tcr('A')} )"),
        ("p1", "simplll", "", f"|- ( {D1} -> {VR} )"),
        ("p2", "simpr", "", f"|- ( {D1} -> A = j )"),
        ("p3", "simplr", "", f"|- ( {D1} -> j R k )"),
        ("p4", "eqbrtrd", "p2 p3"),
        ("p5", "simprd", "p1", f"|- ( {D1} -> Rel R )"),
        ("p6", "releldm", "", "|- ( ( Rel R /\\ A R k ) -> A e. dom R )"),
        ("p7", "syl2anc", "p5 p4 p6"),
        ("p8", "elun1", "", f"|- ( A e. dom R -> A e. {FLD} )"),
        ("p9", "syl", "p7 p8"),
        ("p10", "rtrclrefl", "", f"|- ( ( {VR} /\\ A e. {FLD} ) -> A {TS} A )"),
        ("p11", "syl2anc", "p1 p9 p10"),
        ("p12", "breqtrd", "p11 p2"),
        ("q1", "simplll", "", f"|- ( {I2} -> {VR} )"),
        ("q2", "simprl", "", f"|- ( {I2} -> A {TS} x )"),
        ("q3", "simprr", "", f"|- ( {I2} -> x R j )"),
        ("q4", "rtrclstepr", "",
         f"|- ( ( {VR} /\\ A {TS} x /\\ x R j ) -> A {TS} j )"),
        ("q5", "syl3anc", "q1 q2 q3 q4"),
        ("q6", "ex", "q5"),
        ("q7", "exlimdv", "q6",
         f"|- ( ( {E} /\\ j R k ) -> ( E. x ( A {TS} x /\\ x R j ) -> "
         f"A {TS} j ) )"),
        ("q8", "imp", "q7"),
        ("m1", "jaodan", "p12 q8"),
        ("m2", "simplr", "", f"|- ( {C1} -> j R k )"),
        ("m3", "jca", "m1 m2"),
        ("m4", "vex", "", "|- j e. _V"),
        ("m5", "breq2", "", f"|- ( x = j -> ( A {TS} x <-> A {TS} j ) )"),
        ("m6", "breq1", "", "|- ( x = j -> ( x R k <-> j R k ) )"),
        ("m7", "anbi12d", "m5 m6"),
        ("m8", "spcev", "m4 m7",
         f"|- ( ( A {TS} j /\\ j R k ) -> E. x ( A {TS} x /\\ x R k ) )"),
        ("m9", "syl", "m3 m8"),
        ("m10", "olcd", "m9", f"|- ( {C1} -> {tcr('k')} )"),
        ("m11", "ex", "m10"),
        ("m12", "ex", "m11"),
    ] + induct("n", eqcr, "r1", "xa", "xb", "b3", "m12") + [
        ("qed", "mpd", "h1 nind"),
    ],
    dv=DV5,
)


def tcl(v):
    """Induction statement of ~ rtrclcasel ."""
    return f"( A = {v} \\/ E. x ( A R x /\\ x {TS} {v} ) )"


def eqcl(p, a, b):
    """Substitution steps for tcl."""
    return [
        (p + "a", "eqeq2", "", f"|- ( {a} = {b} -> ( A = {a} <-> A = {b} ) )"),
        (p + "b", "breq2", "",
         f"|- ( {a} = {b} -> ( x {TS} {a} <-> x {TS} {b} ) )"),
        (p + "c", "anbi2d", p + "b",
         f"|- ( {a} = {b} -> ( ( A R x /\\ x {TS} {a} ) <-> "
         f"( A R x /\\ x {TS} {b} ) ) )"),
        (p + "d", "exbidv", p + "c",
         f"|- ( {a} = {b} -> ( E. x ( A R x /\\ x {TS} {a} ) <-> "
         f"E. x ( A R x /\\ x {TS} {b} ) ) )"),
        (p, "orbi12d", p + "a " + p + "d"),
    ]


C1L = f"( ( {E} /\\ j R k ) /\\ {tcl('j')} )"
I2L = f"( ( {E} /\\ j R k ) /\\ ( A R x /\\ x {TS} j ) )"
EXK = f"E. x ( A R x /\\ x {TS} k )"
rtrclcasel = thm(
    "rtrclcasel",
    "Decomposition of a path in the reflexive-transitive closure at its "
    "first step: either it is empty or it starts with a step of the "
    "relation.",
    f"|- ( {E} -> {tcl('B')} )",
    [
        ("r1", "simplr", "", f"|- ( {E} -> Rel R )"),
        ("v0", "simpl", "", f"|- ( {E} -> {VR} )"),
        ("h1", "simpr", "", f"|- ( {E} -> A {TS} B )"),
    ] + sets("x", E, "v0", "h1", "A", "B") + [
        ("b1", "eqid", "", "|- A = A"),
        ("b2", "orci", "b1", f"|- {tcl('A')}"),
        ("b3", "a1i", "b2", f"|- ( {E} -> {tcl('A')} )"),
        ("p1", "simplll", "", f"|- ( {D1} -> {VR} )"),
        ("p2", "simpr", "", f"|- ( {D1} -> A = j )"),
        ("p3", "simplr", "", f"|- ( {D1} -> j R k )"),
        ("p4", "eqbrtrd", "p2 p3"),
        ("p5", "simprd", "p1", f"|- ( {D1} -> Rel R )"),
        ("p6", "relelrn", "", "|- ( ( Rel R /\\ j R k ) -> k e. ran R )"),
        ("p7", "syl2anc", "p5 p3 p6"),
        ("p8", "elun2", "", f"|- ( k e. ran R -> k e. {FLD} )"),
        ("p9", "syl", "p7 p8"),
        ("p10", "rtrclrefl", "", f"|- ( ( {VR} /\\ k e. {FLD} ) -> k {TS} k )"),
        ("p11", "syl2anc", "p1 p9 p10"),
        ("p12", "jca", "p4 p11"),
        ("p13", "vex", "", "|- k e. _V"),
        ("p14", "breq2", "", "|- ( x = k -> ( A R x <-> A R k ) )"),
        ("p15", "breq1", "", f"|- ( x = k -> ( x {TS} k <-> k {TS} k ) )"),
        ("p16", "anbi12d", "p14 p15"),
        ("p17", "spcev", "p13 p16",
         f"|- ( ( A R k /\\ k {TS} k ) -> {EXK} )"),
        ("p18", "syl", "p12 p17"),
        ("q1", "simplll", "", f"|- ( {I2L} -> {VR} )"),
        ("q2", "simprl", "", f"|- ( {I2L} -> A R x )"),
        ("q3", "simprr", "", f"|- ( {I2L} -> x {TS} j )"),
        ("q4", "simplr", "", f"|- ( {I2L} -> j R k )"),
        ("q5", "rtrclstepr", "",
         f"|- ( ( {VR} /\\ x {TS} j /\\ j R k ) -> x {TS} k )"),
        ("q6", "syl3anc", "q1 q3 q4 q5"),
        ("q7", "jca", "q2 q6"),
        ("q8", "ex", "q7"),
        ("q9", "eximdv", "q8",
         f"|- ( ( {E} /\\ j R k ) -> ( E. x ( A R x /\\ x {TS} j ) -> "
         f"{EXK} ) )"),
        ("q10", "imp", "q9"),
        ("m1", "jaodan", "p18 q10"),
        ("m2", "olcd", "m1", f"|- ( {C1L} -> {tcl('k')} )"),
        ("m3", "ex", "m2"),
        ("m4", "ex", "m3"),
    ] + induct("n", eqcl, "r1", "xa", "xb", "b3", "m4") + [
        ("qed", "mpd", "h1 nind"),
    ],
    dv=DV5,
)

QN = f"( {VR} /\\ A {TS} B /\\ -. A e. dom R )"
IN = f"( {QN} /\\ ( A R x /\\ x {TS} B ) )"
EXB = f"E. x ( A R x /\\ x {TS} B )"
rtrclndm = thm(
    "rtrclndm",
    "A point outside the domain of a relation reaches only itself in the "
    "reflexive-transitive closure.",
    f"|- ( {QN} -> A = B )",
    [
        ("a1", "simp1", "", f"|- ( {QN} -> {VR} )"),
        ("a2", "simp2", "", f"|- ( {QN} -> A {TS} B )"),
        ("a3", "jca", "a1 a2"),
        ("a4", "rtrclcasel", "", f"|- ( {E} -> ( A = B \\/ {EXB} ) )"),
        ("a5", "syl", "a3 a4"),
        ("b1", "simpl1", "", f"|- ( {IN} -> {VR} )"),
        ("b2", "simprd", "b1", f"|- ( {IN} -> Rel R )"),
        ("b3", "simprl", "", f"|- ( {IN} -> A R x )"),
        ("b4", "releldm", "", "|- ( ( Rel R /\\ A R x ) -> A e. dom R )"),
        ("b5", "syl2anc", "b2 b3 b4"),
        ("b6", "ex", "b5"),
        ("b7", "exlimdv", "b6", f"|- ( {QN} -> ( {EXB} -> A e. dom R ) )"),
        ("c1", "simp3", "", f"|- ( {QN} -> -. A e. dom R )"),
        ("c2", "mtod", "c1 b7"),
        ("c3", "orel2", "",
         f"|- ( -. {EXB} -> ( ( A = B \\/ {EXB} ) -> A = B ) )"),
        ("qed", "sylc", "c2 a5 c3"),
    ],
    dv=dvs("x", ["A", "B", "R", "V"]),
)


def tfc(v):
    """Induction statement of ~ rtrclfuncomp ."""
    return f"( {v} {TS} C \\/ C {TS} {v} )"


def eqfc(p, a, b):
    """Substitution steps for tfc."""
    return [
        (p + "a", "breq1", "",
         f"|- ( {a} = {b} -> ( {a} {TS} C <-> {b} {TS} C ) )"),
        (p + "b", "breq2", "",
         f"|- ( {a} = {b} -> ( C {TS} {a} <-> C {TS} {b} ) )"),
        (p, "orbi12d", p + "a " + p + "b"),
    ]


QF = f"( {VF} /\\ A {TS} B /\\ A {TS} C )"
CA = f"( ( {QF} /\\ j R k ) /\\ j {TS} C )"
CB = f"( ( {QF} /\\ j R k ) /\\ C {TS} j )"
EXC = f"E. x ( j R x /\\ x {TS} C )"
IA = f"( {CA} /\\ ( j R x /\\ x {TS} C ) )"
rtrclfuncomp = thm(
    "rtrclfuncomp",
    "For a function, two points reached from the same point in the "
    "reflexive-transitive closure are comparable: one reaches the other.",
    f"|- ( {QF} -> {tfc('B')} )",
    [
        ("g1", "simp1l", "", f"|- ( {QF} -> R e. V )"),
        ("g2", "simp1r", "", f"|- ( {QF} -> Fun R )"),
        ("g3a", "funrel", "", "|- ( Fun R -> Rel R )"),
        ("g3", "syl", "g2 g3a"),
        ("g4", "jca", "g1 g3"),
        ("h1", "simp2", "", f"|- ( {QF} -> A {TS} B )"),
    ] + sets("x", QF, "g4", "h1", "A", "B") + [
        ("b1", "simp3", "", f"|- ( {QF} -> A {TS} C )"),
        ("b2", "orcd", "b1", f"|- ( {QF} -> {tfc('A')} )"),
        # Case j ( t* ` R ) C .
        ("a1", "simpll", "", f"|- ( {CA} -> {QF} )"),
        ("a2", "syl", "a1 g4"),
        ("a3", "syl", "a1 g2"),
        ("a4", "simplr", "", f"|- ( {CA} -> j R k )"),
        ("a5", "simpr", "", f"|- ( {CA} -> j {TS} C )"),
        ("a6", "jca", "a2 a5"),
        ("a7", "rtrclcasel", "",
         f"|- ( ( {VR} /\\ j {TS} C ) -> ( j = C \\/ {EXC} ) )"),
        ("a8", "syl", "a6 a7"),
        ("u1", "simpr", "", f"|- ( ( {CA} /\\ j = C ) -> j = C )"),
        ("u2", "adantr", "a4", f"|- ( ( {CA} /\\ j = C ) -> j R k )"),
        ("u3", "eqbrtrrd", "u1 u2"),
        ("u4", "adantr", "a2", f"|- ( ( {CA} /\\ j = C ) -> {VR} )"),
        ("u5", "rtrclbr1", "", f"|- ( ( {VR} /\\ C R k ) -> C {TS} k )"),
        ("u6", "syl2anc", "u4 u3 u5"),
        ("u7", "olcd", "u6",
         f"|- ( ( {CA} /\\ j = C ) -> {tfc('k')} )"),
        ("w1", "adantr", "a3", f"|- ( {IA} -> Fun R )"),
        ("w2", "simprl", "", f"|- ( {IA} -> j R x )"),
        ("w3", "funbrfv", "", "|- ( Fun R -> ( j R x -> ( R ` j ) = x ) )"),
        ("w4", "sylc", "w1 w2 w3"),
        ("w5", "adantr", "a4", f"|- ( {IA} -> j R k )"),
        ("w6", "funbrfv", "", "|- ( Fun R -> ( j R k -> ( R ` j ) = k ) )"),
        ("w7", "sylc", "w1 w5 w6"),
        ("w8", "eqtr3d", "w4 w7"),
        ("w9", "simprr", "", f"|- ( {IA} -> x {TS} C )"),
        ("w10", "eqbrtrrd", "w8 w9"),
        ("w11", "orcd", "w10", f"|- ( {IA} -> {tfc('k')} )"),
        ("w12", "ex", "w11"),
        ("w13", "exlimdv", "w12", f"|- ( {CA} -> ( {EXC} -> {tfc('k')} ) )"),
        ("w14", "imp", "w13"),
        ("ca", "mpjaodan", "u7 w14 a8"),
        # Case C ( t* ` R ) j .
        ("e1", "simpll", "", f"|- ( {CB} -> {QF} )"),
        ("e2", "syl", "e1 g4"),
        ("e3", "simpr", "", f"|- ( {CB} -> C {TS} j )"),
        ("e4", "simplr", "", f"|- ( {CB} -> j R k )"),
        ("e5", "rtrclstepr", "",
         f"|- ( ( {VR} /\\ C {TS} j /\\ j R k ) -> C {TS} k )"),
        ("e6", "syl3anc", "e2 e3 e4 e5"),
        ("cb", "olcd", "e6", f"|- ( {CB} -> {tfc('k')} )"),
        ("m1", "jaodan", "ca cb"),
        ("m2", "ex", "m1"),
        ("m3", "ex", "m2"),
    ] + induct("n", eqfc, "g3", "xa", "xb", "b2", "m3") + [
        ("qed", "mpd", "h1 nind"),
    ],
    dv=dvs("i j k x", ["A", "B", "C", "R", "V"]),
)

QH = (f"( {VF} /\\ ( A {TS} B /\\ -. B e. dom R ) /\\ "
      f"( A {TS} C /\\ -. C e. dom R ) )")
rtrclfunhalt = thm(
    "rtrclfunhalt",
    "For a function, a point outside its domain reached from a point in "
    "the reflexive-transitive closure is unique: a deterministic run halts "
    "in at most one state.",
    f"|- ( {QH} -> B = C )",
    [
        ("a1", "simp1", "", f"|- ( {QH} -> {VF} )"),
        ("a2", "simp2l", "", f"|- ( {QH} -> A {TS} B )"),
        ("a3", "simp3l", "", f"|- ( {QH} -> A {TS} C )"),
        ("a4", "rtrclfuncomp", "", f"|- ( {QF} -> {tfc('B')} )"),
        ("a5", "syl3anc", "a1 a2 a3 a4"),
        ("g1", "simp1l", "", f"|- ( {QH} -> R e. V )"),
        ("g2", "simp1r", "", f"|- ( {QH} -> Fun R )"),
        ("g3a", "funrel", "", "|- ( Fun R -> Rel R )"),
        ("g3", "syl", "g2 g3a"),
        ("g4", "jca", "g1 g3"),
        ("h1", "adantr", "g4", f"|- ( ( {QH} /\\ B {TS} C ) -> {VR} )"),
        ("h2", "simpr", "", f"|- ( ( {QH} /\\ B {TS} C ) -> B {TS} C )"),
        ("h3a", "simp2r", "", f"|- ( {QH} -> -. B e. dom R )"),
        ("h3", "adantr", "h3a",
         f"|- ( ( {QH} /\\ B {TS} C ) -> -. B e. dom R )"),
        ("h4", "rtrclndm", "",
         f"|- ( ( {VR} /\\ B {TS} C /\\ -. B e. dom R ) -> B = C )"),
        ("h5", "syl3anc", "h1 h2 h3 h4"),
        ("k1", "adantr", "g4", f"|- ( ( {QH} /\\ C {TS} B ) -> {VR} )"),
        ("k2", "simpr", "", f"|- ( ( {QH} /\\ C {TS} B ) -> C {TS} B )"),
        ("k3a", "simp3r", "", f"|- ( {QH} -> -. C e. dom R )"),
        ("k3", "adantr", "k3a",
         f"|- ( ( {QH} /\\ C {TS} B ) -> -. C e. dom R )"),
        ("k4", "rtrclndm", "",
         f"|- ( ( {VR} /\\ C {TS} B /\\ -. C e. dom R ) -> C = B )"),
        ("k5", "syl3anc", "k1 k2 k3 k4"),
        ("k6", "eqcomd", "k5"),
        ("qed", "mpjaodan", "h5 k6 a5"),
    ],
)

ALLP = "A. x e. P A. y ( x R y -> y e. P )"
QI = f"( {VR} /\\ {ALLP} /\\ ( A e. P /\\ A {TS} B ) )"


def eqinv(p, a, b):
    """Substitution step for membership in ` P ` ."""
    return [
        (p, "eleq1", "", f"|- ( {a} = {b} -> ( {a} e. P <-> {b} e. P ) )"),
    ]


rtrclinv = thm(
    "rtrclinv",
    "A class closed under steps of a relation is closed under its "
    "reflexive-transitive closure: an invariant is preserved along a path.",
    f"|- ( {QI} -> B e. P )",
    [
        ("r1", "simp1r", "", f"|- ( {QI} -> Rel R )"),
        ("v0", "simp1", "", f"|- ( {QI} -> {VR} )"),
        ("h1", "simp3r", "", f"|- ( {QI} -> A {TS} B )"),
    ] + sets("x", QI, "v0", "h1", "A", "B") + [
        ("b1", "simp3l", "", f"|- ( {QI} -> A e. P )"),
        ("s1", "simp2", "", f"|- ( {QI} -> {ALLP} )"),
        ("s2a", "breq1", "", "|- ( x = j -> ( x R y <-> j R y ) )"),
        ("s2b", "imbi1d", "s2a",
         "|- ( x = j -> ( ( x R y -> y e. P ) <-> ( j R y -> y e. P ) ) )"),
        ("s2", "albidv", "s2b",
         "|- ( x = j -> ( A. y ( x R y -> y e. P ) <-> "
         "A. y ( j R y -> y e. P ) ) )"),
        ("s3", "rspcv", "s2",
         f"|- ( j e. P -> ( {ALLP} -> A. y ( j R y -> y e. P ) ) )"),
        ("s4", "com12", "s3"),
        ("s5", "syl", "s1 s4"),
        ("s6", "vex", "", "|- k e. _V"),
        ("s7a", "breq2", "", "|- ( y = k -> ( j R y <-> j R k ) )"),
        ("s7b", "eleq1", "", "|- ( y = k -> ( y e. P <-> k e. P ) )"),
        ("s7", "imbi12d", "s7a s7b"),
        ("s8", "spcv", "s6 s7",
         "|- ( A. y ( j R y -> y e. P ) -> ( j R k -> k e. P ) )"),
        ("s9", "syl6", "s5 s8"),
        ("s10", "com23", "s9"),
    ] + induct("n", eqinv, "r1", "xa", "xb", "b1", "s10") + [
        ("qed", "mpd", "h1 nind"),
    ],
    dv=dvs("i j k x y", ["A", "B", "P", "R", "V"]),
)

ALLF = "A. x A. y ( x R y -> ( F ` x ) S ( F ` y ) )"
QG = (f"( ( {VR} /\\ {VS} /\\ {ALLF} ) /\\ "
      f"( A {TS} B /\\ ( F ` A ) e. {FLDS} ) )")


def tim(v):
    """Induction statement of ~ rtrclimg ."""
    return f"( F ` A ) {TSS} ( F ` {v} )"


def eqim(p, a, b):
    """Substitution steps for tim."""
    return [
        (p + "a", "fveq2", "", f"|- ( {a} = {b} -> ( F ` {a} ) = ( F ` {b} ) )"),
        (p, "breq2d", p + "a",
         f"|- ( {a} = {b} -> ( {tim(a)} <-> {tim(b)} ) )"),
    ]


CG = f"( ( {QG} /\\ j R k ) /\\ {tim('j')} )"
XY = "( x = j /\\ y = k )"
rtrclimg = thm(
    "rtrclimg",
    "A map which sends steps of ` R ` to steps of ` S ` sends paths in the "
    "reflexive-transitive closure of ` R ` to paths in that of ` S ` , if "
    "the image of the start is in the field of ` S ` .  This lifts "
    "one-step congruence rules to several steps.",
    f"|- ( {QG} -> {tim('B')} )",
    [
        ("v0", "simpl1", "", f"|- ( {QG} -> {VR} )"),
        ("r1", "simprd", "v0", f"|- ( {QG} -> Rel R )"),
        ("h1", "simprl", "", f"|- ( {QG} -> A {TS} B )"),
    ] + sets("x", QG, "v0", "h1", "A", "B") + [
        ("t0", "simpl2", "", f"|- ( {QG} -> {VS} )"),
        ("t1", "simprr", "", f"|- ( {QG} -> ( F ` A ) e. {FLDS} )"),
        ("t2", "rtrclrefl", "",
         f"|- ( ( {VS} /\\ ( F ` A ) e. {FLDS} ) -> {tim('A')} )"),
        ("t3", "syl2anc", "t0 t1 t2"),
        ("u1", "simpll", "", f"|- ( {CG} -> {QG} )"),
        ("u3", "simpl3", "", f"|- ( {QG} -> {ALLF} )"),
        ("u4", "syl", "u1 u3"),
        ("u5", "vex", "", "|- j e. _V"),
        ("u6", "vex", "", "|- k e. _V"),
        ("e1", "simpl", "", f"|- ( {XY} -> x = j )"),
        ("e2", "simpr", "", f"|- ( {XY} -> y = k )"),
        ("e3", "fveq2d", "e1", f"|- ( {XY} -> ( F ` x ) = ( F ` j ) )"),
        ("e4", "fveq2d", "e2", f"|- ( {XY} -> ( F ` y ) = ( F ` k ) )"),
        ("e5", "breq12d", "e3 e4",
         f"|- ( {XY} -> ( ( F ` x ) S ( F ` y ) <-> "
         f"( F ` j ) S ( F ` k ) ) )"),
        ("e6", "breq12", "", f"|- ( {XY} -> ( x R y <-> j R k ) )"),
        ("e7", "imbi12d", "e6 e5"),
        ("u7", "spc2gv", "e7",
         f"|- ( ( j e. _V /\\ k e. _V ) -> ( {ALLF} -> "
         f"( j R k -> ( F ` j ) S ( F ` k ) ) ) )"),
        ("u8", "mp2an", "u5 u6 u7"),
        ("u9", "syl", "u4 u8"),
        ("u10", "simplr", "", f"|- ( {CG} -> j R k )"),
        ("u11", "mpd", "u10 u9"),
        ("u12", "syl", "u1 t0"),
        ("u13", "simpr", "", f"|- ( {CG} -> {tim('j')} )"),
        ("u14", "rtrclstepr", "",
         f"|- ( ( {VS} /\\ {tim('j')} /\\ ( F ` j ) S ( F ` k ) ) -> "
         f"{tim('k')} )"),
        ("u15", "syl3anc", "u12 u13 u11 u14"),
        ("u16", "ex", "u15"),
        ("u17", "ex", "u16"),
    ] + induct("n", eqim, "r1", "xa", "xb", "t3", "u17") + [
        ("qed", "mpd", "h1 nind"),
    ],
    dv=dvs("i j k x y", ["A", "B", "F", "R", "S", "V", "W"]),
)

ALL = [
    relrtrclfv, rtrclbr1, rtrclrefl, rtrcltr, rtrclstepr, rtrclstepl,
    rtrclcaser, rtrclcasel, rtrclndm, rtrclfuncomp, rtrclfunhalt, rtrclinv,
    rtrclimg,
]
