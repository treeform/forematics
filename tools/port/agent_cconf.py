"""The reflexive-transitive closure ( t* ` R ) as the least reflexive
transitive relation, idempotence, and confluence: the strip lemma, the
diamond property of the closure of a relation with the diamond property and
uniqueness of normal forms.  These are general theorems, used for the
Church-Rosser theorem of the lambda calculus.  In set.mm ( t* ` R ) is
reflexive only on ( dom R u. ran R ) .  The inductions use ~ rtrclind ."""
AUTHOR = "opus"

VR = "( R e. V /\\ Rel R )"
VS = "( S e. W /\\ Rel S )"
TS = "( t* ` R )"
TSS = "( t* ` S )"
TR = "( t*rec ` R )"
FLD = "( dom R u. ran R )"
FLDS = "( dom S u. ran S )"
FLDT = f"( dom {TS} u. ran {TS} )"
IF = f"( _I |` {FLD} )"
DIA = ("A. x A. y A. z ( ( x R y /\\ x R z ) -> "
       "E. w ( y R w /\\ z R w ) )")
CONF = (f"A. x A. y A. z ( ( x {TS} y /\\ x {TS} z ) -> "
        f"E. w ( y {TS} w /\\ z {TS} w ) )")


def thm(label, text, concl, steps, dv=()):
    """Packs one theorem without a Lean counterpart."""
    return dict(
        label=label, lean=None, module=None, text=text, hyps=[],
        concl=concl, steps=list(steps), dvlines=list(dv),
    )


def dvs(bound, classes):
    """Distinct variable lines: bound variables among themselves and against
    each class variable."""
    out = [f"$d {bound} $."]
    return out + [f"$d {bound} {c} $." for c in classes]


def clo(ph, ev, rel, x, pre):
    """Closure facts for the class x, from steps ev ( ph -> x e. V ) and
    rel ( ph -> Rel x ).  Gives pre+lb ( x C_ ( t* ` x ) ), pre+id
    ( identity on the field C_ ( t* ` x ) ), pre+tr (transitivity), and the
    same for ( t*rec ` x ) in pre+2, pre+10, pre+3."""
    t = f"( t* ` {x} )"
    r = f"( t*rec ` {x} )"
    fl = f"( dom {x} u. ran {x} )"
    return [
        (pre + "1", "dfrtrcl2", rel, f"|- ( {ph} -> {t} = {r} )"),
        (pre + "2", "rtrclreclem1", ev, f"|- ( {ph} -> {x} C_ {r} )"),
        (pre + "lb", "sseqtrrd", pre + "2 " + pre + "1"),
        (pre + "3", "rtrclreclem3", rel),
        (pre + "4", "coeq12d", pre + "1 " + pre + "1"),
        (pre + "5", "sseq12d", pre + "4 " + pre + "1"),
        (pre + "tr", "mpbird", pre + "3 " + pre + "5"),
        (pre + "6", "rtrclreclem2", rel + " " + ev),
        (pre + "7", "relfld", "", f"|- ( Rel {x} -> U. U. {x} = {fl} )"),
        (pre + "8", "syl", rel + " " + pre + "7"),
        (pre + "9", "reseq2d", pre + "8",
         f"|- ( {ph} -> ( _I |` U. U. {x} ) = ( _I |` {fl} ) )"),
        (pre + "10", "eqsstrrd", pre + "9 " + pre + "6"),
        (pre + "id", "sseqtrrd", pre + "10 " + pre + "1"),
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


def induct(pre, eqs, rel, aset, bset, base, step, start, end):
    """The four substitution steps and ~ rtrclind with i , j , k ."""
    return (
        eqs(pre + "4", "i", start) + eqs(pre + "5", "i", "k")
        + eqs(pre + "6", "i", "j") + eqs(pre + "7", "k", end) + [
            (pre + "ind", "rtrclind",
             f"{rel} {aset} {bset} {pre}4 {pre}5 {pre}6 {pre}7 "
             f"{base} {step}"),
        ]
    )


def inst3(pre, rel, a, b, c):
    """Instance of the diamond property of rel at a , b , c : step pre
    ( ( a e. _V /\\ b e. _V /\\ c e. _V ) -> ( all -> instance ) )."""
    x3 = f"( x = {a} /\\ y = {b} /\\ z = {c} )"
    allf = (f"A. x A. y A. z ( ( x {rel} y /\\ x {rel} z ) -> "
            f"E. w ( y {rel} w /\\ z {rel} w ) )")
    inst = (f"( ( {a} {rel} {b} /\\ {a} {rel} {c} ) -> "
            f"E. w ( {b} {rel} w /\\ {c} {rel} w ) )")
    return [
        (pre + "1", "simp1", "", f"|- ( {x3} -> x = {a} )"),
        (pre + "2", "simp2", "", f"|- ( {x3} -> y = {b} )"),
        (pre + "3", "simp3", "", f"|- ( {x3} -> z = {c} )"),
        (pre + "4", "breq12d", pre + "1 " + pre + "2",
         f"|- ( {x3} -> ( x {rel} y <-> {a} {rel} {b} ) )"),
        (pre + "5", "breq12d", pre + "1 " + pre + "3",
         f"|- ( {x3} -> ( x {rel} z <-> {a} {rel} {c} ) )"),
        (pre + "6", "anbi12d", pre + "4 " + pre + "5"),
        (pre + "7", "breq1d", pre + "2",
         f"|- ( {x3} -> ( y {rel} w <-> {b} {rel} w ) )"),
        (pre + "8", "breq1d", pre + "3",
         f"|- ( {x3} -> ( z {rel} w <-> {c} {rel} w ) )"),
        (pre + "9", "anbi12d", pre + "7 " + pre + "8"),
        (pre + "10", "exbidv", pre + "9",
         f"|- ( {x3} -> ( E. w ( y {rel} w /\\ z {rel} w ) <-> "
         f"E. w ( {b} {rel} w /\\ {c} {rel} w ) ) )"),
        (pre + "11", "imbi12d", pre + "6 " + pre + "10"),
        (pre, "spc3gv", pre + "11",
         f"|- ( ( {a} e. _V /\\ {b} e. _V /\\ {c} e. _V ) -> "
         f"( {allf} -> {inst} ) )"),
    ]


H1 = (f"( {VR} /\\ ( R C_ S /\\ {IF} C_ S /\\ ( S o. S ) C_ S ) )")
T = f"( S i^i {TR} )"
rtrclsscl = thm(
    "rtrclsscl",
    "The reflexive-transitive closure of a relation is included in every "
    "relation which contains it, contains the identity on its field and is "
    "transitive: it is the least such relation.  The class ` S ` need not "
    "be a set.  Compare ~ rtrclreclem4 .",
    f"|- ( {H1} -> {TS} C_ S )",
    [
        ("e1", "simpll", "", f"|- ( {H1} -> R e. V )"),
        ("r1", "simplr", "", f"|- ( {H1} -> Rel R )"),
    ] + clo(H1, "e1", "r1", "R", "l") + [
        ("a1", "rtrclreclem4", "r1",
         f"|- ( {H1} -> A. s ( ( {IF} C_ s /\\ R C_ s /\\ "
         f"( s o. s ) C_ s ) -> {TR} C_ s ) )"),
        ("b1", "fvex", "", f"|- {TR} e. _V"),
        ("b2", "inex2", "b1", f"|- {T} e. _V"),
        ("b3", "sseq2", "", f"|- ( s = {T} -> ( {IF} C_ s <-> {IF} C_ {T} ) )"),
        ("b4", "sseq2", "", f"|- ( s = {T} -> ( R C_ s <-> R C_ {T} ) )"),
        ("b5", "id", "", f"|- ( s = {T} -> s = {T} )"),
        ("b6", "coeq12d", "b5 b5"),
        ("b7", "sseq12d", "b6 b5"),
        ("b8", "3anbi123d", "b3 b4 b7"),
        ("b9", "sseq2", "", f"|- ( s = {T} -> ( {TR} C_ s <-> {TR} C_ {T} ) )"),
        ("b10", "imbi12d", "b8 b9"),
        ("b11", "spcv", "b2 b10"),
        ("b12", "syl", "a1 b11"),
        ("c1", "simpr1", "", f"|- ( {H1} -> R C_ S )"),
        ("c2", "simpr2", "", f"|- ( {H1} -> {IF} C_ S )"),
        ("c3", "simpr3", "", f"|- ( {H1} -> ( S o. S ) C_ S )"),
        ("d1", "ssind", "c1 l2"),
        ("d2", "ssind", "c2 l10"),
        ("d3a", "inss1", "", f"|- {T} C_ S"),
        ("d3b", "a1i", "d3a", f"|- ( {H1} -> {T} C_ S )"),
        ("d3", "coss12d", "d3b d3b"),
        ("d4", "sstrd", "d3 c3"),
        ("d5a", "inss2", "", f"|- {T} C_ {TR}"),
        ("d5b", "a1i", "d5a", f"|- ( {H1} -> {T} C_ {TR} )"),
        ("d5", "coss12d", "d5b d5b"),
        ("d6", "sstrd", "d5 l3"),
        ("d7", "ssind", "d4 d6"),
        ("d8", "3jca", "d2 d1 d7"),
        ("d9", "mpd", "d8 b12"),
        ("d10", "sstrd", "d9 d3b"),
        ("qed", "eqsstrd", "l1 d10"),
    ],
    dv=["$d s R $.", "$d s S $.", "$d s V $."],
)

E = f"( {VR} /\\ A {TS} B )"
EXL = f"E. x ( A R x /\\ x {TS} B )"
EXR = f"E. x ( A {TS} x /\\ x R B )"
rtrclbrrefl = thm(
    "rtrclbrrefl",
    "Both ends of a path in the reflexive-transitive closure are related to "
    "themselves, even if they are outside the field of the relation.",
    f"|- ( {E} -> ( A {TS} A /\\ B {TS} B ) )",
    [
        ("v0", "simpl", "", f"|- ( {E} -> {VR} )"),
        ("h1", "simpr", "", f"|- ( {E} -> A {TS} B )"),
        # A ( t* ` R ) A .
        ("a1", "rtrclcasel", "", f"|- ( {E} -> ( A = B \\/ {EXL} ) )"),
        ("a2", "adantr", "h1", f"|- ( ( {E} /\\ A = B ) -> A {TS} B )"),
        ("a3", "simpr", "", f"|- ( ( {E} /\\ A = B ) -> A = B )"),
        ("a4", "breqtrrd", "a2 a3", f"|- ( ( {E} /\\ A = B ) -> A {TS} A )"),
        ("a5", "simprd", "v0", f"|- ( {E} -> Rel R )"),
        ("a6", "simprl", "", f"|- ( ( {E} /\\ ( A R x /\\ x {TS} B ) ) "
                             f"-> A R x )"),
        ("a7", "adantr", "a5",
         f"|- ( ( {E} /\\ ( A R x /\\ x {TS} B ) ) -> Rel R )"),
        ("a8", "releldm", "", "|- ( ( Rel R /\\ A R x ) -> A e. dom R )"),
        ("a9", "syl2anc", "a7 a6 a8"),
        ("a10", "ex", "a9"),
        ("a11", "exlimdv", "a10", f"|- ( {E} -> ( {EXL} -> A e. dom R ) )"),
        ("a12", "imp", "a11"),
        ("a13", "elun1", "", f"|- ( A e. dom R -> A e. {FLD} )"),
        ("a14", "syl", "a12 a13"),
        ("a15", "adantr", "v0", f"|- ( ( {E} /\\ {EXL} ) -> {VR} )"),
        ("a16", "rtrclrefl", "",
         f"|- ( ( {VR} /\\ A e. {FLD} ) -> A {TS} A )"),
        ("a17", "syl2anc", "a15 a14 a16"),
        ("a", "mpjaodan", "a4 a17 a1"),
        # B ( t* ` R ) B .
        ("b1", "rtrclcaser", "", f"|- ( {E} -> ( A = B \\/ {EXR} ) )"),
        ("b4", "eqbrtrrd", "a3 a2", f"|- ( ( {E} /\\ A = B ) -> B {TS} B )"),
        ("b6", "simprr", "", f"|- ( ( {E} /\\ ( A {TS} x /\\ x R B ) ) "
                             f"-> x R B )"),
        ("b7", "adantr", "a5",
         f"|- ( ( {E} /\\ ( A {TS} x /\\ x R B ) ) -> Rel R )"),
        ("b8", "relelrn", "", "|- ( ( Rel R /\\ x R B ) -> B e. ran R )"),
        ("b9", "syl2anc", "b7 b6 b8"),
        ("b10", "ex", "b9"),
        ("b11", "exlimdv", "b10", f"|- ( {E} -> ( {EXR} -> B e. ran R ) )"),
        ("b12", "imp", "b11"),
        ("b13", "elun2", "", f"|- ( B e. ran R -> B e. {FLD} )"),
        ("b14", "syl", "b12 b13"),
        ("b15", "adantr", "v0", f"|- ( ( {E} /\\ {EXR} ) -> {VR} )"),
        ("b16", "rtrclrefl", "",
         f"|- ( ( {VR} /\\ B e. {FLD} ) -> B {TS} B )"),
        ("b17", "syl2anc", "b15 b14 b16"),
        ("b", "mpjaodan", "b4 b17 b1"),
        ("qed", "jca", "a b"),
    ],
    dv=["$d x A $.", "$d x B $.", "$d x R $.", "$d x V $."],
)

rtrclresi = thm(
    "rtrclresi",
    "The reflexive-transitive closure of a relation contains the identity "
    "on its own field.",
    f"|- ( {VR} -> ( _I |` {FLDT} ) C_ {TS} )",
    [
        ("a1", "rtrclbrrefl", "",
         f"|- ( ( {VR} /\\ x {TS} y ) -> ( x {TS} x /\\ y {TS} y ) )"),
        ("a2", "simpld", "a1", f"|- ( ( {VR} /\\ x {TS} y ) -> x {TS} x )"),
        ("a3", "ex", "a2"),
        ("a4", "exlimdv", "a3",
         f"|- ( {VR} -> ( E. y x {TS} y -> x {TS} x ) )"),
        ("v", "vex", "", "|- x e. _V"),
        ("a5", "eldm", "v", f"|- ( x e. dom {TS} <-> E. y x {TS} y )"),
        ("a6", "biimtrid", "a5 a4"),
        ("b1", "rtrclbrrefl", "",
         f"|- ( ( {VR} /\\ y {TS} x ) -> ( y {TS} y /\\ x {TS} x ) )"),
        ("b2", "simprd", "b1", f"|- ( ( {VR} /\\ y {TS} x ) -> x {TS} x )"),
        ("b3", "ex", "b2"),
        ("b4", "exlimdv", "b3",
         f"|- ( {VR} -> ( E. y y {TS} x -> x {TS} x ) )"),
        ("b5", "elrn", "v", f"|- ( x e. ran {TS} <-> E. y y {TS} x )"),
        ("b6", "biimtrid", "b5 b4"),
        ("c1", "jaod", "a6 b6"),
        ("c2", "elun", "",
         f"|- ( x e. {FLDT} <-> ( x e. dom {TS} \\/ x e. ran {TS} ) )"),
        ("c3", "biimtrid", "c2 c1"),
        ("c4", "imp", "c3"),
        ("c5", "ralrimiva", "c4",
         f"|- ( {VR} -> A. x e. {FLDT} x {TS} x )"),
        ("c6", "idref", "",
         f"|- ( ( _I |` {FLDT} ) C_ {TS} <-> A. x e. {FLDT} x {TS} x )"),
        ("qed", "sylibr", "c5 c6"),
    ],
    dv=["$d x y $.", "$d x y R $.", "$d x y V $."],
)

TT = f"( t* ` {TS} )"
rtrclidm = thm(
    "rtrclidm",
    "The reflexive-transitive closure is idempotent.",
    f"|- ( {VR} -> {TT} = {TS} )",
    [
        ("e1", "simpl", "", f"|- ( {VR} -> R e. V )"),
        ("e2", "simpr", "", f"|- ( {VR} -> Rel R )"),
        ("a1", "fvex", "", f"|- {TS} e. _V"),
        ("a2", "a1i", "a1", f"|- ( {VR} -> {TS} e. _V )"),
        ("a3", "relrtrclfv", "", f"|- ( {VR} -> Rel {TS} )"),
    ] + clo(VR, "a2", "a3", TS, "c") + clo(VR, "e1", "e2", "R", "r") + [
        ("b1", "jca", "a2 a3"),
        ("b2", "ssidd", "", f"|- ( {VR} -> {TS} C_ {TS} )"),
        ("b3", "rtrclresi", "", f"|- ( {VR} -> ( _I |` {FLDT} ) C_ {TS} )"),
        ("b5", "3jca", "b2 b3 rtr"),
        ("b6", "jca", "b1 b5"),
        ("b7", "rtrclsscl", "",
         f"|- ( ( ( {TS} e. _V /\\ Rel {TS} ) /\\ ( {TS} C_ {TS} /\\ "
         f"( _I |` {FLDT} ) C_ {TS} /\\ ( {TS} o. {TS} ) C_ {TS} ) ) -> "
         f"{TT} C_ {TS} )"),
        ("b8", "syl", "b6 b7"),
        ("qed", "eqssd", "b8 clb"),
    ],
)

G = f"( {VR} /\\ {VS} /\\ ( R C_ S /\\ S C_ {TS} ) )"
rtrclsub = thm(
    "rtrclsub",
    "A relation between a relation and its reflexive-transitive closure has "
    "the same reflexive-transitive closure.",
    f"|- ( {G} -> {TSS} = {TS} )",
    [
        ("g1", "simp1l", "", f"|- ( {G} -> R e. V )"),
        ("g2", "simp1r", "", f"|- ( {G} -> Rel R )"),
        ("g3", "simp2l", "", f"|- ( {G} -> S e. W )"),
        ("g4", "simp2r", "", f"|- ( {G} -> Rel S )"),
        ("g5", "simp3l", "", f"|- ( {G} -> R C_ S )"),
        ("g6", "simp3r", "", f"|- ( {G} -> S C_ {TS} )"),
        ("v0", "simp1", "", f"|- ( {G} -> {VR} )"),
        ("w0", "simp2", "", f"|- ( {G} -> {VS} )"),
    ] + clo(G, "g1", "g2", "R", "a") + clo(G, "g3", "g4", "S", "b") + [
        # ( t* ` S ) C_ ( t* ` R ) .
        ("i1", "rtrclresi", "", f"|- ( {VR} -> ( _I |` {FLDT} ) C_ {TS} )"),
        ("i2", "syl", "v0 i1"),
        ("i3a", "dmss", "", f"|- ( S C_ {TS} -> dom S C_ dom {TS} )"),
        ("i3", "syl", "g6 i3a"),
        ("i4a", "rnss", "", f"|- ( S C_ {TS} -> ran S C_ ran {TS} )"),
        ("i4", "syl", "g6 i4a"),
        ("i5", "unss12", "",
         f"|- ( ( dom S C_ dom {TS} /\\ ran S C_ ran {TS} ) -> "
         f"{FLDS} C_ {FLDT} )"),
        ("i6", "syl2anc", "i3 i4 i5"),
        ("i7", "ssres2", "",
         f"|- ( {FLDS} C_ {FLDT} -> ( _I |` {FLDS} ) C_ ( _I |` {FLDT} ) )"),
        ("i8", "syl", "i6 i7"),
        ("i9", "sstrd", "i8 i2"),
        ("i10", "3jca", "g6 i9 atr"),
        ("i11", "jca", "w0 i10"),
        ("i12", "rtrclsscl", "",
         f"|- ( ( {VS} /\\ ( S C_ {TS} /\\ ( _I |` {FLDS} ) C_ {TS} /\\ "
         f"( {TS} o. {TS} ) C_ {TS} ) ) -> {TSS} C_ {TS} )"),
        ("i13", "syl", "i11 i12"),
        # ( t* ` R ) C_ ( t* ` S ) .
        ("j1", "sstrd", "g5 blb"),
        ("j2a", "dmss", "", "|- ( R C_ S -> dom R C_ dom S )"),
        ("j2", "syl", "g5 j2a"),
        ("j3a", "rnss", "", "|- ( R C_ S -> ran R C_ ran S )"),
        ("j3", "syl", "g5 j3a"),
        ("j4", "unss12", "",
         f"|- ( ( dom R C_ dom S /\\ ran R C_ ran S ) -> {FLD} C_ {FLDS} )"),
        ("j5", "syl2anc", "j2 j3 j4"),
        ("j6", "ssres2", "",
         f"|- ( {FLD} C_ {FLDS} -> {IF} C_ ( _I |` {FLDS} ) )"),
        ("j7", "syl", "j5 j6"),
        ("j8", "sstrd", "j7 bid"),
        ("j9", "3jca", "j1 j8 btr"),
        ("j10", "jca", "v0 j9"),
        ("j11", "rtrclsscl", "",
         f"|- ( ( {VR} /\\ ( R C_ {TSS} /\\ {IF} C_ {TSS} /\\ "
         f"( {TSS} o. {TSS} ) C_ {TSS} ) ) -> {TS} C_ {TSS} )"),
        ("j12", "syl", "j10 j11"),
        ("qed", "eqssd", "i13 j12"),
    ],
)


def pstrip(v):
    """Induction statement of ~ rtrclstrip ."""
    return f"E. d ( B {TS} d /\\ {v} R d )"


def eqstrip(p, a, b):
    """Substitution steps for pstrip."""
    return [
        (p + "a", "breq1", "", f"|- ( {a} = {b} -> ( {a} R d <-> {b} R d ) )"),
        (p + "b", "anbi2d", p + "a",
         f"|- ( {a} = {b} -> ( ( B {TS} d /\\ {a} R d ) <-> "
         f"( B {TS} d /\\ {b} R d ) ) )"),
        (p, "exbidv", p + "b",
         f"|- ( {a} = {b} -> ( {pstrip(a)} <-> {pstrip(b)} ) )"),
    ]


ES = f"( ( {VR} /\\ {DIA} ) /\\ ( A R B /\\ A {TS} C ) )"
CS = f"( ( {ES} /\\ j R k ) /\\ ( B {TS} v /\\ j R v ) )"
CW = f"( {CS} /\\ ( k R u /\\ v R u ) )"
ALLV = ["A", "B", "C", "R", "V"]
rtrclstrip = thm(
    "rtrclstrip",
    "Strip lemma: if a relation has the diamond property, then a step and a "
    "path in its reflexive-transitive closure from the same point can be "
    "joined by a path and a step.",
    f"|- ( ( {VR} /\\ {DIA} ) -> ( ( A R B /\\ A {TS} C ) -> "
    f"{pstrip('C')} ) )",
    [
        ("v0", "simpll", "", f"|- ( {ES} -> {VR} )"),
        ("r1", "simprd", "v0", f"|- ( {ES} -> Rel R )"),
        ("h1", "simprr", "", f"|- ( {ES} -> A {TS} C )"),
    ] + sets("x", ES, "v0", "h1", "A", "C") + [
        # Base case: d = B .
        ("hb", "simprl", "", f"|- ( {ES} -> A R B )"),
        ("b1", "relelrn", "", "|- ( ( Rel R /\\ A R B ) -> B e. ran R )"),
        ("b2", "syl2anc", "r1 hb b1"),
        ("b3", "elun2", "", f"|- ( B e. ran R -> B e. {FLD} )"),
        ("b4", "syl", "b2 b3"),
        ("b5", "rtrclrefl", "", f"|- ( ( {VR} /\\ B e. {FLD} ) -> B {TS} B )"),
        ("b6", "syl2anc", "v0 b4 b5"),
        ("b7", "jca", "b6 hb"),
        ("b8", "brrelex2", "", "|- ( ( Rel R /\\ A R B ) -> B e. _V )"),
        ("b9", "syl2anc", "r1 hb b8"),
        ("b10", "breq2", "", f"|- ( d = B -> ( B {TS} d <-> B {TS} B ) )"),
        ("b11", "breq2", "", "|- ( d = B -> ( A R d <-> A R B ) )"),
        ("b12", "anbi12d", "b10 b11"),
        ("b13", "spcegv", "b12",
         f"|- ( B e. _V -> ( ( B {TS} B /\\ A R B ) -> {pstrip('A')} ) )"),
        ("b14", "sylc", "b9 b7 b13"),
        # Step case.
        ("dia", "simplr", "", f"|- ( {ES} -> {DIA} )"),
        ("c1", "simpll", "", f"|- ( {CS} -> {ES} )"),
        ("c2", "syl", "c1 dia"),
    ] + inst3("f", "R", "j", "k", "v") + [
        ("fj", "vex", "", "|- j e. _V"),
        ("fk", "vex", "", "|- k e. _V"),
        ("fd", "vex", "", "|- v e. _V"),
        ("f12", "mp3an", "fj fk fd f"),
        ("c3", "syl", "c2 f12"),
        ("c4", "simplr", "", f"|- ( {CS} -> j R k )"),
        ("c5", "simprr", "", f"|- ( {CS} -> j R v )"),
        ("c6", "jca", "c4 c5"),
        ("c7a", "mpd", "c6 c3"),
        ("c7b", "breq2", "", "|- ( w = u -> ( k R w <-> k R u ) )"),
        ("c7c", "breq2", "", "|- ( w = u -> ( v R w <-> v R u ) )"),
        ("c7d", "anbi12d", "c7b c7c"),
        ("c7e", "cbvexvw", "c7d"),
        ("c7", "sylib", "c7a c7e"),
        ("c8", "simprl", "", f"|- ( {CS} -> B {TS} v )"),
        ("g0", "simpl", "", f"|- ( {CW} -> {CS} )"),
        ("g1", "syl", "g0 c1"),
        ("g2", "syl", "g1 v0"),
        ("g3", "syl", "g0 c8"),
        ("g4", "simprr", "", f"|- ( {CW} -> v R u )"),
        ("g5", "rtrclstepr", "",
         f"|- ( ( {VR} /\\ B {TS} v /\\ v R u ) -> B {TS} u )"),
        ("g6", "syl3anc", "g2 g3 g4 g5"),
        ("g7", "simprl", "", f"|- ( {CW} -> k R u )"),
        ("g8", "jca", "g6 g7"),
        ("g9", "vex", "", "|- u e. _V"),
        ("g10", "breq2", "", f"|- ( d = u -> ( B {TS} d <-> B {TS} u ) )"),
        ("g11", "breq2", "", "|- ( d = u -> ( k R d <-> k R u ) )"),
        ("g12", "anbi12d", "g10 g11"),
        ("g13", "spcev", "g9 g12",
         f"|- ( ( B {TS} u /\\ k R u ) -> {pstrip('k')} )"),
        ("g14", "syl", "g8 g13"),
        ("g15", "ex", "g14"),
        ("g16", "exlimdv", "g15",
         f"|- ( {CS} -> ( E. u ( k R u /\\ v R u ) -> {pstrip('k')} ) )"),
        ("g17", "mpd", "c7 g16"),
        ("g18", "ex", "g17"),
        ("g19a", "exlimdv", "g18",
         f"|- ( ( {ES} /\\ j R k ) -> ( E. v ( B {TS} v /\\ j R v ) -> "
         f"{pstrip('k')} ) )"),
        ("g19b", "breq2", "", f"|- ( d = v -> ( B {TS} d <-> B {TS} v ) )"),
        ("g19c", "breq2", "", "|- ( d = v -> ( j R d <-> j R v ) )"),
        ("g19d", "anbi12d", "g19b g19c"),
        ("g19e", "cbvexvw", "g19d"),
        ("g19", "biimtrid", "g19e g19a"),
        ("g20", "ex", "g19"),
    ] + induct("n", eqstrip, "r1", "xa", "xb", "b14", "g20", "A", "C") + [
        ("q1", "mpd", "h1 nind"),
        ("qed", "ex", "q1"),
    ],
    dv=dvs("d i j k u v w x y z", ALLV),
)


def pdia(v):
    """Induction statement of ~ rtrcldiamond ."""
    return f"E. e ( {v} {TS} e /\\ C {TS} e )"


def eqdia(p, a, b):
    """Substitution steps for pdia."""
    return [
        (p + "a", "breq1", "",
         f"|- ( {a} = {b} -> ( {a} {TS} e <-> {b} {TS} e ) )"),
        (p + "b", "anbi1d", p + "a",
         f"|- ( {a} = {b} -> ( ( {a} {TS} e /\\ C {TS} e ) <-> "
         f"( {b} {TS} e /\\ C {TS} e ) ) )"),
        (p, "exbidv", p + "b",
         f"|- ( {a} = {b} -> ( {pdia(a)} <-> {pdia(b)} ) )"),
    ]


ED = f"( ( {VR} /\\ {DIA} ) /\\ ( A {TS} B /\\ A {TS} C ) )"
CD = f"( ( {ED} /\\ j R k ) /\\ ( j {TS} v /\\ C {TS} v ) )"
CE = f"( {CD} /\\ ( k {TS} d /\\ v R d ) )"
EXD = f"E. d ( k {TS} d /\\ v R d )"
rtrcldiamond = thm(
    "rtrcldiamond",
    "If a relation has the diamond property, then so has its "
    "reflexive-transitive closure: two paths from the same point can be "
    "joined.  The proof uses the strip lemma ~ rtrclstrip .",
    f"|- ( ( {VR} /\\ {DIA} ) -> ( ( A {TS} B /\\ A {TS} C ) -> "
    f"E. d ( B {TS} d /\\ C {TS} d ) ) )",
    [
        ("v0", "simpll", "", f"|- ( {ED} -> {VR} )"),
        ("r1", "simprd", "v0", f"|- ( {ED} -> Rel R )"),
        ("h1", "simprl", "", f"|- ( {ED} -> A {TS} B )"),
        ("h2", "simprr", "", f"|- ( {ED} -> A {TS} C )"),
    ] + sets("x", ED, "v0", "h1", "A", "B")
      + sets("y", ED, "v0", "h2", "A", "C") + [
        # Base case: e = C .
        ("b1", "rtrclbrrefl", "",
         f"|- ( ( {VR} /\\ A {TS} C ) -> ( A {TS} A /\\ C {TS} C ) )"),
        ("b2", "syl2anc", "v0 h2 b1"),
        ("b3", "simprd", "b2"),
        ("b4", "jca", "h2 b3"),
        ("b5", "breq2", "", f"|- ( e = C -> ( A {TS} e <-> A {TS} C ) )"),
        ("b6", "breq2", "", f"|- ( e = C -> ( C {TS} e <-> C {TS} C ) )"),
        ("b7", "anbi12d", "b5 b6"),
        ("b8", "spcegv", "b7",
         f"|- ( C e. _V -> ( ( A {TS} C /\\ C {TS} C ) -> {pdia('A')} ) )"),
        ("b9", "sylc", "yb b4 b8"),
        # Step case.
        ("c1", "simpll", "", f"|- ( {CD} -> {ED} )"),
        ("c2a", "simpl", "", f"|- ( {ED} -> ( {VR} /\\ {DIA} ) )"),
        ("c2", "syl", "c1 c2a"),
        ("c3a", "rtrclstrip", "",
         f"|- ( ( {VR} /\\ {DIA} ) -> ( ( j R k /\\ j {TS} v ) -> {EXD} ) )"),
        ("c3", "syl", "c2 c3a"),
        ("c4", "simplr", "", f"|- ( {CD} -> j R k )"),
        ("c5", "simprl", "", f"|- ( {CD} -> j {TS} v )"),
        ("c6", "jca", "c4 c5"),
        ("c7", "mpd", "c6 c3"),
        ("c8", "simprr", "", f"|- ( {CD} -> C {TS} v )"),
        ("c9", "syl", "c1 v0"),
        ("g0", "simpl", "", f"|- ( {CE} -> {CD} )"),
        ("g2", "syl", "g0 c9"),
        ("g3", "syl", "g0 c8"),
        ("g4", "simprr", "", f"|- ( {CE} -> v R d )"),
        ("g5", "rtrclstepr", "",
         f"|- ( ( {VR} /\\ C {TS} v /\\ v R d ) -> C {TS} d )"),
        ("g6", "syl3anc", "g2 g3 g4 g5"),
        ("g7", "simprl", "", f"|- ( {CE} -> k {TS} d )"),
        ("g8", "jca", "g7 g6"),
        ("g9", "vex", "", "|- d e. _V"),
        ("g10", "breq2", "", f"|- ( e = d -> ( k {TS} e <-> k {TS} d ) )"),
        ("g11", "breq2", "", f"|- ( e = d -> ( C {TS} e <-> C {TS} d ) )"),
        ("g12", "anbi12d", "g10 g11"),
        ("g13", "spcev", "g9 g12",
         f"|- ( ( k {TS} d /\\ C {TS} d ) -> {pdia('k')} )"),
        ("g14", "syl", "g8 g13"),
        ("g15", "ex", "g14"),
        ("g16", "exlimdv", "g15", f"|- ( {CD} -> ( {EXD} -> {pdia('k')} ) )"),
        ("g17", "mpd", "c7 g16"),
        ("g18", "ex", "g17"),
        ("g19a", "exlimdv", "g18",
         f"|- ( ( {ED} /\\ j R k ) -> ( E. v ( j {TS} v /\\ C {TS} v ) -> "
         f"{pdia('k')} ) )"),
        ("g19b", "breq2", "", f"|- ( e = v -> ( j {TS} e <-> j {TS} v ) )"),
        ("g19c", "breq2", "", f"|- ( e = v -> ( C {TS} e <-> C {TS} v ) )"),
        ("g19d", "anbi12d", "g19b g19c"),
        ("g19e", "cbvexvw", "g19d"),
        ("g19", "biimtrid", "g19e g19a"),
        ("g20", "ex", "g19"),
    ] + induct("n", eqdia, "r1", "xa", "xb", "b9", "g20", "A", "B") + [
        ("q1", "mpd", "h1 nind"),
        ("q2", "breq2", "", f"|- ( e = d -> ( B {TS} e <-> B {TS} d ) )"),
        ("q3", "breq2", "", f"|- ( e = d -> ( C {TS} e <-> C {TS} d ) )"),
        ("q4", "anbi12d", "q2 q3"),
        ("q5", "cbvexvw", "q4"),
        ("q6", "sylib", "q1 q5"),
        ("qed", "ex", "q6"),
    ],
    dv=dvs("d e i j k v w x y z", ALLV),
)

EN = (f"( ( {VR} /\\ {CONF} ) /\\ ( ( A {TS} B /\\ -. B e. dom R ) /\\ "
      f"( A {TS} C /\\ -. C e. dom R ) ) )")
CN = f"( {EN} /\\ ( B {TS} u /\\ C {TS} u ) )"
rtrclnf = thm(
    "rtrclnf",
    "Uniqueness of normal forms: if the reflexive-transitive closure of a "
    "relation has the diamond property (the relation is confluent), then "
    "two points outside the domain of the relation reached from the same "
    "point are equal.",
    f"|- ( {EN} -> B = C )",
    [
        ("v0", "simpll", "", f"|- ( {EN} -> {VR} )"),
        ("cf", "simplr", "", f"|- ( {EN} -> {CONF} )"),
        ("hb", "simprll", "", f"|- ( {EN} -> A {TS} B )"),
        ("nb", "simprlr", "", f"|- ( {EN} -> -. B e. dom R )"),
        ("hc", "simprrl", "", f"|- ( {EN} -> A {TS} C )"),
        ("nc", "simprrr", "", f"|- ( {EN} -> -. C e. dom R )"),
    ] + sets("x", EN, "v0", "hb", "A", "B")
      + sets("y", EN, "v0", "hc", "A", "C")
      + inst3("f", TS, "A", "B", "C") + [
        ("n2", "3jca", "xa xb yb"),
        ("n3", "syl", "n2 f"),
        ("n4", "mpd", "cf n3"),
        ("n5", "jca", "hb hc"),
        ("n6a", "mpd", "n5 n4"),
        ("n6b", "breq2", "", f"|- ( w = u -> ( B {TS} w <-> B {TS} u ) )"),
        ("n6c", "breq2", "", f"|- ( w = u -> ( C {TS} w <-> C {TS} u ) )"),
        ("n6d", "anbi12d", "n6b n6c"),
        ("n6e", "cbvexvw", "n6d"),
        ("n6", "sylib", "n6a n6e"),
        ("w1", "adantr", "v0", f"|- ( {CN} -> {VR} )"),
        ("w2", "simprl", "", f"|- ( {CN} -> B {TS} u )"),
        ("w3", "adantr", "nb", f"|- ( {CN} -> -. B e. dom R )"),
        ("w4", "rtrclndm", "",
         f"|- ( ( {VR} /\\ B {TS} u /\\ -. B e. dom R ) -> B = u )"),
        ("w5", "syl3anc", "w1 w2 w3 w4"),
        ("w6", "simprr", "", f"|- ( {CN} -> C {TS} u )"),
        ("w7", "adantr", "nc", f"|- ( {CN} -> -. C e. dom R )"),
        ("w8", "rtrclndm", "",
         f"|- ( ( {VR} /\\ C {TS} u /\\ -. C e. dom R ) -> C = u )"),
        ("w9", "syl3anc", "w1 w6 w7 w8"),
        ("w10", "eqtr4d", "w5 w9"),
        ("w11", "ex", "w10"),
        ("w12", "exlimdv", "w11",
         f"|- ( {EN} -> ( E. u ( B {TS} u /\\ C {TS} u ) -> B = C ) )"),
        ("qed", "mpd", "n6 w12"),
    ],
    dv=dvs("u w x y z", ALLV),
)

ALL = [
    rtrclsscl, rtrclbrrefl, rtrclresi, rtrclidm, rtrclsub, rtrclstrip,
    rtrcldiamond, rtrclnf,
]
