"""Primitive and partial recursive functions: recursion equations of prRec,
typing of the operations, totality of PrimRec and first primitive recursive
functions."""
AUTHOR = "opus"


def norm(s):
    """Normalizes spacing and writes conjunctions."""
    return " ".join(s.replace("&", "/\\").split())


def T(label, text, concl, steps, dv=(), hyps=()):
    """Packs one theorem, adding ` |- ` to formulas."""
    out = []
    for st in steps:
        if len(st) > 3:
            out.append((st[0], st[1], st[2], "|- " + norm(st[3])))
        else:
            out.append(st)
    return dict(
        label=label, lean=None, text=text,
        hyps=[(n, "|- " + norm(h)) for n, h in hyps],
        concl="|- " + norm(concl), steps=out, dvlines=list(dv),
    )


PM = "( NN0 ^pm NN0 )"
MP = "( NN0 ^m NN0 )"
PF = f"( F e. {PM} & G e. {PM} )"
AN = "( F e. V & G e. W )"
TT = "( F : NN0 --> NN0 & G : NN0 --> NN0 )"
SUC = "( n e. NN0 |-> ( n + 1 ) )"
ZERO = "( NN0 X. { 0 } )"
R = "( F prRec G )"
DVR = ["$d i k m n y F $.", "$d i k m n y G $."]
DVS = ["$d i k u v y A $.", "$d i k u v y F $.", "$d i k u v y G $.",
       "$d i k u v y K $."]


def mpoA(a, g="G"):
    return (f"( i e. _V , y e. _V |-> ( {g} ` ( {a} NCPair "
            f"( ( y - 1 ) NCPair i ) ) ) )")


def mptA(a, f="F"):
    return f"( k e. NN0 |-> if ( k = 0 , ( {f} ` {a} ) , k ) )"


def Q(a):
    """The sequence of ~ df-prrec with first argument ` a ` ."""
    return f"seq 0 ( {mpoA(a)} , {mptA(a)} )"


def QV(a, k):
    return f"( {Q(a)} ` {k} )"


def IF(x):
    return f"if ( {x} e. NN0 , {x} , (/) )"


def seqchain(tag, ph, x, y, i1, i2, ex, ei):
    """Steps for ` ( ph -> ( Q(x) ` i1 ) = ( Q(y) ` i2 ) ) ` from steps
    ` ex ` : ` ( ph -> x = y ) ` and ` ei ` : ` ( ph -> i1 = i2 ) ` ."""
    p = "( ( y - 1 ) NCPair i )"
    return [
        (f"{tag}1", "oveq1d", ex, f"( {ph} -> ( {x} NCPair {p} ) = "
         f"( {y} NCPair {p} ) )"),
        (f"{tag}2", "fveq2d", f"{tag}1", f"( {ph} -> ( G ` ( {x} NCPair {p} ) )"
         f" = ( G ` ( {y} NCPair {p} ) ) )"),
        (f"{tag}3", "mpoeq3dv", f"{tag}2", f"( {ph} -> {mpoA(x)} = "
         f"{mpoA(y)} )"),
        (f"{tag}4", "fveq2d", ex, f"( {ph} -> ( F ` {x} ) = ( F ` {y} ) )"),
        (f"{tag}5", "ifeq1d", f"{tag}4", f"( {ph} -> if ( k = 0 , ( F ` {x} )"
         f" , k ) = if ( k = 0 , ( F ` {y} ) , k ) )"),
        (f"{tag}6", "mpteq2dv", f"{tag}5", f"( {ph} -> {mptA(x)} = "
         f"{mptA(y)} )"),
        (f"{tag}7", "seqeq2d", f"{tag}3", f"( {ph} -> seq 0 ( {mpoA(x)} , "
         f"{mptA(x)} ) = seq 0 ( {mpoA(y)} , {mptA(x)} ) )"),
        (f"{tag}8", "seqeq3d", f"{tag}6", f"( {ph} -> seq 0 ( {mpoA(y)} , "
         f"{mptA(x)} ) = {Q(y)} )"),
        (f"{tag}9", "eqtrd", f"{tag}7 {tag}8"),
        (tag, "fveq12d", f"{tag}9 {ei}", f"( {ph} -> {QV(x, i1)} = "
         f"{QV(y, i2)} )"),
    ]


def ifeq(tag, ph, x, y, e):
    """Steps for ` ( ph -> IF(x) = IF(y) ) ` from ` e ` : ` ( ph -> x = y ) ` ."""
    return [
        (f"{tag}a", "eleq1d", e, f"( {ph} -> ( {x} e. NN0 <-> {y} e. NN0 ) )"),
        (tag, "ifbieq1d", f"{tag}a {e}", f"( {ph} -> {IF(x)} = {IF(y)} )"),
    ]


prlem0nn0 = T(
    "prlem0nn0",
    "The empty set is not a nonnegative integer.",
    "-. (/) e. NN0",
    [
        ("a", "0ncn", ""),
        ("b", "nn0cn", "", "( (/) e. NN0 -> (/) e. CC )"),
        ("qed", "mto", "a b"),
    ],
)

DMNC = [
    ("df0", "ncpairf", ""),
    ("df1", "fdm", "", "( NCPair : ( NN0 X. NN0 ) --> NN0 -> "
     "dom NCPair = ( NN0 X. NN0 ) )"),
    ("df", "ax-mp", "df0 df1"),
]

ncpairnn0b = T(
    "ncpairnn0b",
    "A value of the Cantor pairing function ~ df-ncpair is a nonnegative "
    "integer exactly when both arguments are; otherwise it is the empty "
    "set.",
    "( ( A NCPair B ) e. NN0 <-> ( A e. NN0 & B e. NN0 ) )",
    DMNC + [
        ("a", "ndmov", "df", "( -. ( A e. NN0 & B e. NN0 ) -> "
         "( A NCPair B ) = (/) )"),
        ("b", "eleq1d", "a", "( -. ( A e. NN0 & B e. NN0 ) -> "
         "( ( A NCPair B ) e. NN0 <-> (/) e. NN0 ) )"),
        ("z", "prlem0nn0", ""),
        ("c", "mtbiri", "z b"),
        ("d", "con4i", "c"),
        ("e", "ncpaircl", "", "( ( A e. NN0 & B e. NN0 ) -> "
         "( A NCPair B ) e. NN0 )"),
        ("qed", "impbii", "d e"),
    ],
)

OPB = "{ <. n , m >. | ( ( n e. NN0 & m e. NN0 ) & m = B ) }"
PHO = "( ( n e. NN0 & m e. NN0 ) & m = B )"


def phx(x):
    return f"( ( N e. NN0 & {x} e. NN0 ) & {x} = C )"


def opch(tag, x):
    """Steps for the substitution hypothesis of ~ opelopabga ."""
    c = f"( n = N & m = {x} )"
    return [
        (f"{tag}1", "eleq1", "", "( n = N -> ( n e. NN0 <-> N e. NN0 ) )"),
        (f"{tag}2", "adantr", f"{tag}1", f"( {c} -> ( n e. NN0 <-> N e. NN0 ) )"),
        (f"{tag}3", "eleq1", "", f"( m = {x} -> ( m e. NN0 <-> {x} e. NN0 ) )"),
        (f"{tag}4", "adantl", f"{tag}3", f"( {c} -> ( m e. NN0 <-> {x} e. NN0 ) )"),
        (f"{tag}5", "anbi12d", f"{tag}2 {tag}4"),
        (f"{tag}6", "simpr", "", f"( {c} -> m = {x} )"),
        (f"{tag}7", "adantr", "h", f"( {c} -> B = C )"),
        (f"{tag}8", "eqeq12d", f"{tag}6 {tag}7"),
        (tag, "anbi12d", f"{tag}5 {tag}8", f"( {c} -> ( {PHO} <-> {phx(x)} ) )"),
    ]


C1 = "( N e. NN0 & C e. NN0 )"
C2 = "( N e. NN0 & -. C e. NN0 )"
prlemfvopab = T(
    "prlemfvopab",
    "Lemma for ~ prrecfvif :  value of a function given by an ordered-pair "
    "class abstraction with values in ` NN0 ` , outside of which it is the "
    "empty set.",
    f"( N e. NN0 -> ( {OPB} ` N ) = {IF('C')} )",
    opch("hc", "C") + [
        ("t1", "opelopabga", "hc", f"( {C1} -> ( <. N , C >. e. {OPB} <-> "
         f"{phx('C')} ) )"),
        ("t2", "id", "", f"( {C1} -> {C1} )"),
        ("t3", "eqidd", "", f"( {C1} -> C = C )"),
        ("t4", "jca", "t2 t3"),
        ("t5", "mpbird", "t4 t1"),
        ("t6", "funopab4", "", f"Fun {OPB}"),
        ("t7", "funopfv", "", f"( Fun {OPB} -> ( <. N , C >. e. {OPB} -> "
         f"( {OPB} ` N ) = C ) )"),
        ("t8", "ax-mp", "t6 t7"),
        ("t9", "syl", "t5 t8"),
        ("e7", "iftrue", "", f"( C e. NN0 -> {IF('C')} = C )"),
        ("e8", "adantl", "e7", f"( {C1} -> {IF('C')} = C )"),
        ("e9", "eqtr4d", "t9 e8"),
    ] + opch("hz", "z") + [
        ("g1", "opelopabga", "hz", f"( ( N e. _V & z e. _V ) -> "
         f"( <. N , z >. e. {OPB} <-> {phx('z')} ) )"),
        ("g2", "vex", "", "z e. _V"),
        ("g3", "mpan2", "g2 g1"),
        ("g4", "biimpd", "g3"),
        ("g5", "simpr", "", f"( {phx('z')} -> z = C )"),
        ("g6", "simplr", "", f"( {phx('z')} -> z e. NN0 )"),
        ("g7", "eqeltrrd", "g5 g6"),
        ("g8", "syl6", "g4 g7"),
        ("g9", "exlimdv", "g8", f"( N e. _V -> ( E. z <. N , z >. e. {OPB} "
         "-> C e. NN0 ) )"),
        ("g10", "eldm2g", "", f"( N e. _V -> ( N e. dom {OPB} <-> "
         f"E. z <. N , z >. e. {OPB} ) )"),
        ("g11", "sylbid", "g10 g9"),
        ("f0", "simpl", "", f"( {C2} -> N e. NN0 )"),
        ("f00", "elexd", "f0"),
        ("f01", "syl", "f00 g11"),
        ("f1", "simpr", "", f"( {C2} -> -. C e. NN0 )"),
        ("f3", "mtod", "f1 f01"),
        ("f4", "ndmfv", "", f"( -. N e. dom {OPB} -> ( {OPB} ` N ) = (/) )"),
        ("f5", "syl", "f3 f4"),
        ("f6", "iffalse", "", f"( -. C e. NN0 -> {IF('C')} = (/) )"),
        ("f7", "syl", "f1 f6"),
        ("f8", "eqtr4d", "f5 f7"),
        ("qed", "pm2.61dan", "e9 f8"),
    ],
    hyps=[("h", "( n = N -> B = C )")],
    dv=["$d m n z $.", "$d m n z N $.", "$d m n z C $.", "$d m z B $."],
)


def mpoU(a):
    return (f"( u e. _V , v e. _V |-> ( G ` ( {a} NCPair "
            f"( ( v - 1 ) NCPair u ) ) ) )")


def QU(a):
    """The sequence of ~ df-prrec with renamed bound variables."""
    return f"seq 0 ( {mpoU(a)} , {mptA(a)} )"


def QUV(a, k):
    return f"( {QU(a)} ` {k} )"


def cbv(tag, a):
    """Steps for ` mpoA(a) = mpoU(a) ` ."""
    return [
        (f"{tag}1", "oveq2", "", "( i = u -> ( ( y - 1 ) NCPair i ) = "
         "( ( y - 1 ) NCPair u ) )"),
        (f"{tag}2", "oveq2d", f"{tag}1", f"( i = u -> ( {a} NCPair ( ( y - 1 )"
         f" NCPair i ) ) = ( {a} NCPair ( ( y - 1 ) NCPair u ) ) )"),
        (f"{tag}3", "fveq2d", f"{tag}2", f"( i = u -> ( G ` ( {a} NCPair "
         f"( ( y - 1 ) NCPair i ) ) ) = ( G ` ( {a} NCPair ( ( y - 1 ) "
         f"NCPair u ) ) ) )"),
        (f"{tag}4", "oveq1", "", "( y = v -> ( y - 1 ) = ( v - 1 ) )"),
        (f"{tag}5", "oveq1d", f"{tag}4", "( y = v -> ( ( y - 1 ) NCPair u ) "
         "= ( ( v - 1 ) NCPair u ) )"),
        (f"{tag}6", "oveq2d", f"{tag}5", f"( y = v -> ( {a} NCPair ( ( y - 1 )"
         f" NCPair u ) ) = ( {a} NCPair ( ( v - 1 ) NCPair u ) ) )"),
        (f"{tag}7", "fveq2d", f"{tag}6", f"( y = v -> ( G ` ( {a} NCPair "
         f"( ( y - 1 ) NCPair u ) ) ) = ( G ` ( {a} NCPair ( ( v - 1 ) "
         f"NCPair u ) ) ) )"),
        (tag, "cbvmpov", f"{tag}3 {tag}7", f"{mpoA(a)} = {mpoU(a)}"),
    ]


N1, N2 = "( NC1st ` n )", "( NC2nd ` n )"
M1, M2 = "( NC1st ` N )", "( NC2nd ` N )"
SQN = QV(M1, M2)
RRF = (f"{{ <. n , m >. | ( ( n e. NN0 & m e. NN0 ) & m = {QV(N1, N2)} ) }}")
prrecfvif = T(
    "prrecfvif",
    "The value of a primitive recursion ~ df-prrec at a nonnegative integer "
    "is the value of the defining sequence when that is a nonnegative "
    "integer, and the empty set otherwise.",
    f"( ( {AN} & N e. NN0 ) -> ( {R} ` N ) = {IF(SQN)} )",
    [
        ("v", "prrecval", "", f"( {AN} -> {R} = {RRF} )"),
        ("va", "adantr", "v", f"( ( {AN} & N e. NN0 ) -> {R} = {RRF} )"),
        ("f", "fveq1d", "va", f"( ( {AN} & N e. NN0 ) -> ( {R} ` N ) = "
         f"( {RRF} ` N ) )"),
        ("e", "fveq2", "", f"( n = N -> {N1} = {M1} )"),
        ("ei", "fveq2", "", f"( n = N -> {N2} = {M2} )"),
    ] + seqchain("h", "n = N", N1, M1, N2, M2, "e", "ei") + [
        ("o", "prlemfvopab", "h", f"( N e. NN0 -> ( {RRF} ` N ) = {IF(SQN)} )"),
        ("oa", "adantl", "o", f"( ( {AN} & N e. NN0 ) -> ( {RRF} ` N ) = "
         f"{IF(SQN)} )"),
        ("qed", "eqtrd", "f oa"),
    ],
    dv=DVR + ["$d i k m n y N $."],
)

AK = "( A e. NN0 & K e. NN0 )"
P1, P2 = "( NC1st ` ( A NCPair K ) )", "( NC2nd ` ( A NCPair K ) )"
prrecfvpair = T(
    "prrecfvpair",
    "The value of a primitive recursion ~ df-prrec at a pair, in terms of "
    "the defining sequence.",
    f"( ( {AN} & {AK} ) -> ( {R} ` ( A NCPair K ) ) = {IF(QUV('A', 'K'))} )",
    [
        ("p1", "ncpaircl", "", f"( {AK} -> ( A NCPair K ) e. NN0 )"),
        ("p2", "prrecfvif", "", f"( ( {AN} & ( A NCPair K ) e. NN0 ) -> "
         f"( {R} ` ( A NCPair K ) ) = {IF(QV(P1, P2))} )"),
        ("p3", "sylan2", "p1 p2"),
        ("e", "nc1stpair", "", f"( {AK} -> {P1} = A )"),
        ("ei", "nc2ndpair", "", f"( {AK} -> {P2} = K )"),
    ] + seqchain("h", AK, P1, "A", P2, "K", "e", "ei") + cbv("c", "A") + [
        ("c9", "seqeq2", "", f"( {mpoA('A')} = {mpoU('A')} -> {Q('A')} = "
         f"{QU('A')} )"),
        ("c10", "ax-mp", "c c9"),
        ("c11", "fveq1i", "c10", f"{QV('A', 'K')} = {QUV('A', 'K')}"),
        ("c12", "a1i", "c11", f"( {AK} -> {QV('A', 'K')} = {QUV('A', 'K')} )"),
        ("c13", "eqtrd", "h c12"),
    ] + ifeq("w", AK, QV(P1, P2), QUV("A", "K"), "c13") + [
        ("wa", "adantl", "w", f"( ( {AN} & {AK} ) -> {IF(QV(P1, P2))} = "
         f"{IF(QUV('A', 'K'))} )"),
        ("qed", "eqtrd", "p3 wa"),
    ],
    dv=DVR + ["$d i k u v y A $.", "$d i k u v y K $.", "$d u v F $.",
              "$d u v G $."],
)

prlemseq0 = T(
    "prlemseq0",
    "Lemma for ~ prrecfv0 :  the first term of the sequence of ~ df-prrec .",
    f"{QUV('A', '0')} = ( F ` A )",
    [
        ("z", "0z", ""),
        ("s", "seq1", "", f"( 0 e. ZZ -> {QUV('A', '0')} = ( {mptA('A')} ` 0 ) )"),
        ("s2", "ax-mp", "z s"),
        ("m1", "iftrue", "", "( k = 0 -> if ( k = 0 , ( F ` A ) , k ) = "
         "( F ` A ) )"),
        ("m2", "eqid", "", f"{mptA('A')} = {mptA('A')}"),
        ("m3", "fvex", "", "( F ` A ) e. _V"),
        ("m4", "fvmpt", "m1 m2 m3", f"( 0 e. NN0 -> ( {mptA('A')} ` 0 ) = "
         "( F ` A ) )"),
        ("m5", "0nn0", ""),
        ("m6", "ax-mp", "m5 m4"),
        ("qed", "eqtri", "s2 m6"),
    ],
    dv=["$d k A $.", "$d k F $."],
)

XK = QUV("A", "K")
GZ = f"( G ` ( A NCPair ( K NCPair {XK} ) ) )"
K1 = "( K + 1 )"
IFK = f"if ( {K1} = 0 , ( F ` A ) , {K1} )"
prlemseqsuc = T(
    "prlemseqsuc",
    "Lemma for ~ prrecfvsuc :  the recursion step of the sequence of "
    "~ df-prrec .",
    f"( K e. NN0 -> {QUV('A', K1)} = {GZ} )",
    [
        ("u1", "nn0uz", ""),
        ("u3", "eleq2i", "u1", "( K e. NN0 <-> K e. ( ZZ>= ` 0 ) )"),
        ("u4", "biimpi", "u3"),
        ("s", "seqp1", "", f"( K e. ( ZZ>= ` 0 ) -> {QUV('A', K1)} = "
         f"( {XK} {mpoU('A')} ( {mptA('A')} ` {K1} ) ) )"),
        ("s2", "syl", "u4 s"),
        ("m1", "eqeq1", "", f"( k = {K1} -> ( k = 0 <-> {K1} = 0 ) )"),
        ("m2", "id", "", f"( k = {K1} -> k = {K1} )"),
        ("m3", "ifbieq2d", "m1 m2", f"( k = {K1} -> if ( k = 0 , ( F ` A ) , k )"
         f" = {IFK} )"),
        ("m4", "eqid", "", f"{mptA('A')} = {mptA('A')}"),
        ("m5", "fvex", "", "( F ` A ) e. _V"),
        ("m6", "ovex", "", f"{K1} e. _V"),
        ("m7", "ifex", "m5 m6", f"{IFK} e. _V"),
        ("m8", "fvmpt", "m3 m4 m7", f"( {K1} e. NN0 -> ( {mptA('A')} ` {K1} ) "
         f"= {IFK} )"),
        ("m9", "peano2nn0", "", f"( K e. NN0 -> {K1} e. NN0 )"),
        ("m10", "syl", "m9 m8"),
        ("n1", "nn0p1nn", "", f"( K e. NN0 -> {K1} e. NN )"),
        ("n2", "nnne0", "", f"( {K1} e. NN -> {K1} =/= 0 )"),
        ("n3", "syl", "n1 n2"),
        ("n4", "neneqd", "n3"),
        ("n5", "iffalse", "", f"( -. {K1} = 0 -> {IFK} = {K1} )"),
        ("n6", "syl", "n4 n5"),
        ("n7", "eqtrd", "m10 n6"),
        ("o1", "oveq2d", "n7", f"( K e. NN0 -> ( {XK} {mpoU('A')} "
         f"( {mptA('A')} ` {K1} ) ) = ( {XK} {mpoU('A')} {K1} ) )"),
    ] + cbv("c", "A") + [
        ("c9", "oveqi", "c", f"( {XK} {mpoA('A')} {K1} ) = "
         f"( {XK} {mpoU('A')} {K1} )"),
        ("v1", "oveq2", "", f"( i = {XK} -> ( ( y - 1 ) NCPair i ) = "
         f"( ( y - 1 ) NCPair {XK} ) )"),
        ("v2", "oveq2d", "v1", f"( i = {XK} -> ( A NCPair ( ( y - 1 ) NCPair i"
         f" ) ) = ( A NCPair ( ( y - 1 ) NCPair {XK} ) ) )"),
        ("v3", "fveq2d", "v2", f"( i = {XK} -> ( G ` ( A NCPair ( ( y - 1 ) "
         f"NCPair i ) ) ) = ( G ` ( A NCPair ( ( y - 1 ) NCPair {XK} ) ) ) )"),
        ("w1", "oveq1", "", f"( y = {K1} -> ( y - 1 ) = ( {K1} - 1 ) )"),
        ("w2", "oveq1d", "w1", f"( y = {K1} -> ( ( y - 1 ) NCPair {XK} ) = "
         f"( ( {K1} - 1 ) NCPair {XK} ) )"),
        ("w3", "oveq2d", "w2", f"( y = {K1} -> ( A NCPair ( ( y - 1 ) NCPair "
         f"{XK} ) ) = ( A NCPair ( ( {K1} - 1 ) NCPair {XK} ) ) )"),
        ("w4", "fveq2d", "w3", f"( y = {K1} -> ( G ` ( A NCPair ( ( y - 1 ) "
         f"NCPair {XK} ) ) ) = ( G ` ( A NCPair ( ( {K1} - 1 ) NCPair {XK} ) ) ) )"),
        ("w5", "eqid", "", f"{mpoA('A')} = {mpoA('A')}"),
        ("w6", "fvex", "", f"( G ` ( A NCPair ( ( {K1} - 1 ) NCPair {XK} ) ) ) "
         "e. _V"),
        ("w7", "ovmpo", "v3 w4 w5 w6", f"( ( {XK} e. _V & {K1} e. _V ) -> "
         f"( {XK} {mpoA('A')} {K1} ) = ( G ` ( A NCPair ( ( {K1} - 1 ) NCPair "
         f"{XK} ) ) ) )"),
        ("w8", "fvex", "", f"{XK} e. _V"),
        ("w9", "mp2an", "w8 m6 w7"),
        ("w10", "eqtr3i", "c9 w9"),
        ("w11", "a1i", "w10", f"( K e. NN0 -> ( {XK} {mpoU('A')} {K1} ) = "
         f"( G ` ( A NCPair ( ( {K1} - 1 ) NCPair {XK} ) ) ) )"),
        ("p1", "nn0cn", "", "( K e. NN0 -> K e. CC )"),
        ("p2", "pncan1", "", f"( K e. CC -> ( {K1} - 1 ) = K )"),
        ("p3", "syl", "p1 p2"),
        ("p4", "oveq1d", "p3", f"( K e. NN0 -> ( ( {K1} - 1 ) NCPair {XK} ) = "
         f"( K NCPair {XK} ) )"),
        ("p5", "oveq2d", "p4", f"( K e. NN0 -> ( A NCPair ( ( {K1} - 1 ) "
         f"NCPair {XK} ) ) = ( A NCPair ( K NCPair {XK} ) ) )"),
        ("p6", "fveq2d", "p5", f"( K e. NN0 -> ( G ` ( A NCPair ( ( {K1} - 1 ) "
         f"NCPair {XK} ) ) ) = {GZ} )"),
        ("e1", "eqtrd", "s2 o1"),
        ("e2", "eqtrd", "e1 w11"),
        ("qed", "eqtrd", "e2 p6"),
    ],
    dv=["$d i k u v y A $.", "$d i k u v y K $.", "$d i k u v y F $.",
        "$d i k u v y G $."],
)

prlemiffv = T(
    "prlemiffv",
    "Lemma for ~ prrecfvsuc :  a value of a partial function on ` NN0 ` is "
    "a nonnegative integer or the empty set.",
    f"( G e. {PM} -> {IF('( G ` X )')} = ( G ` X ) )",
    [
        ("t", "iftrue", "", f"( ( G ` X ) e. NN0 -> {IF('( G ` X )')} = "
         "( G ` X ) )"),
        ("t2", "adantl", "t", f"( ( G e. {PM} & ( G ` X ) e. NN0 ) -> "
         f"{IF('( G ` X )')} = ( G ` X ) )"),
        ("p1", "elpmi", "", f"( G e. {PM} -> ( G : dom G --> NN0 & "
         "dom G C_ NN0 ) )"),
        ("p2", "simpld", "p1"),
        ("p3", "ffvelcdm", "", "( ( G : dom G --> NN0 & X e. dom G ) -> "
         "( G ` X ) e. NN0 )"),
        ("p4", "sylan", "p2 p3"),
        ("p5", "ex", "p4"),
        ("p6", "con3d", "p5"),
        ("p7", "imp", "p6"),
        ("p8", "ndmfv", "", "( -. X e. dom G -> ( G ` X ) = (/) )"),
        ("p9", "syl", "p7 p8"),
        ("p10", "iffalse", "", f"( -. ( G ` X ) e. NN0 -> {IF('( G ` X )')} = "
         "(/) )"),
        ("p11", "adantl", "p10", f"( ( G e. {PM} & -. ( G ` X ) e. NN0 ) -> "
         f"{IF('( G ` X )')} = (/) )"),
        ("p12", "eqtr4d", "p11 p9"),
        ("qed", "pm2.61dan", "t2 p12"),
    ],
)

prlemifpair = T(
    "prlemifpair",
    "Lemma for ~ prrecfvsuc :  the Cantor pairing ~ df-ncpair does not see "
    "the difference between a class outside ` NN0 ` and the empty set.",
    f"( K NCPair X ) = ( K NCPair {IF('X')} )",
    DMNC + [
        ("a", "iftrue", "", f"( X e. NN0 -> {IF('X')} = X )"),
        ("b", "oveq2d", "a", f"( X e. NN0 -> ( K NCPair {IF('X')} ) = "
         "( K NCPair X ) )"),
        ("c", "eqcomd", "b"),
        ("d1", "id", "", "( -. X e. NN0 -> -. X e. NN0 )"),
        ("d2", "intnand", "d1", "( -. X e. NN0 -> -. ( K e. NN0 & X e. NN0 ) )"),
        ("d3", "ndmov", "df", "( -. ( K e. NN0 & X e. NN0 ) -> "
         "( K NCPair X ) = (/) )"),
        ("d", "syl", "d2 d3"),
        ("e1", "iffalse", "", f"( -. X e. NN0 -> {IF('X')} = (/) )"),
        ("e2", "oveq2d", "e1", f"( -. X e. NN0 -> ( K NCPair {IF('X')} ) = "
         "( K NCPair (/) ) )"),
        ("z", "prlem0nn0", ""),
        ("e3", "intnan", "z", "-. ( K e. NN0 & (/) e. NN0 )"),
        ("e4", "ndmov", "df", "( -. ( K e. NN0 & (/) e. NN0 ) -> "
         "( K NCPair (/) ) = (/) )"),
        ("e5", "ax-mp", "e3 e4"),
        ("e6", "a1i", "e5", "( -. X e. NN0 -> ( K NCPair (/) ) = (/) )"),
        ("e", "eqtrd", "e2 e6"),
        ("f", "eqtr4d", "d e"),
        ("qed", "pm2.61i", "c f"),
    ],
)

prlempmeldm = T(
    "prlempmeldm",
    "A partial function on ` NN0 ` is defined at a point exactly when its "
    "value there is a nonnegative integer.",
    f"( H e. {PM} -> ( N e. dom H <-> ( H ` N ) e. NN0 ) )",
    [
        ("p1", "elpmi", "", f"( H e. {PM} -> ( H : dom H --> NN0 & "
         "dom H C_ NN0 ) )"),
        ("p2", "simpld", "p1"),
        ("p3", "ffvelcdm", "", "( ( H : dom H --> NN0 & N e. dom H ) -> "
         "( H ` N ) e. NN0 )"),
        ("p4", "sylan", "p2 p3"),
        ("p5", "ex", "p4"),
        ("n1", "ndmfv", "", "( -. N e. dom H -> ( H ` N ) = (/) )"),
        ("n2", "eleq1d", "n1", "( -. N e. dom H -> ( ( H ` N ) e. NN0 <-> "
         "(/) e. NN0 ) )"),
        ("z", "prlem0nn0", ""),
        ("n3", "mtbiri", "z n2"),
        ("n4", "con4i", "n3"),
        ("n5", "a1i", "n4", f"( H e. {PM} -> ( ( H ` N ) e. NN0 -> "
         "N e. dom H ) )"),
        ("qed", "impbid", "p5 n5"),
    ],
)

C3 = "( Fun H & dom H C_ NN0 & ran H C_ NN0 )"
prlempm = T(
    "prlempm",
    "A function with domain and range in ` NN0 ` is a partial function on "
    "` NN0 ` .",
    f"( {C3} -> H e. {PM} )",
    [
        ("a", "simp1", "", f"( {C3} -> Fun H )"),
        ("b", "fdmrn", "", "( Fun H <-> H : dom H --> ran H )"),
        ("b2", "biimpi", "b"),
        ("c", "syl", "a b2"),
        ("d", "simp3", "", f"( {C3} -> ran H C_ NN0 )"),
        ("e", "fss", "", "( ( H : dom H --> ran H & ran H C_ NN0 ) -> "
         "H : dom H --> NN0 )"),
        ("f", "syl2anc", "c d e"),
        ("g", "simp2", "", f"( {C3} -> dom H C_ NN0 )"),
        ("h", "jca", "f g"),
        ("n", "nn0ex", ""),
        ("nn", "pm3.2i", "n n"),
        ("nn2", "a1i", "nn", f"( {C3} -> ( NN0 e. _V & NN0 e. _V ) )"),
        ("el", "elpm2r", "", f"( ( ( NN0 e. _V & NN0 e. _V ) & "
         f"( H : dom H --> NN0 & dom H C_ NN0 ) ) -> H e. {PM} )"),
        ("qed", "syl2anc", "nn2 h el"),
    ],
)

prrecpm = T(
    "prrecpm",
    "Primitive recursion ~ df-prrec gives a partial function on ` NN0 ` .",
    f"{R} e. {PM}",
    [
        ("a", "prrecfun", "", f"Fun {R}"),
        ("b", "prrecdmss", "", f"dom {R} C_ NN0"),
        ("c", "prrecrnss", "", f"ran {R} C_ NN0"),
        ("d", "prlempm", "", f"( ( Fun {R} & dom {R} C_ NN0 & ran {R} C_ NN0 )"
         f" -> {R} e. {PM} )"),
        ("qed", "mp3an", "a b c d"),
    ],
)

MF = "( prMin ` F )"
prminpm = T(
    "prminpm",
    "Minimization ~ df-prmin gives a partial function on ` NN0 ` .",
    f"{MF} e. {PM}",
    [
        ("a", "prminfun", "", f"Fun {MF}"),
        ("b", "prmindmss", "", f"dom {MF} C_ NN0"),
        ("c", "prminrnss", "", f"ran {MF} C_ NN0"),
        ("d", "prlempm", "", f"( ( Fun {MF} & dom {MF} C_ NN0 & ran {MF} C_ NN0 )"
         f" -> {MF} e. {PM} )"),
        ("qed", "mp3an", "a b c d"),
    ],
)

FG = "( F o. G )"
copm = T(
    "copm",
    "The composition of two partial functions on ` NN0 ` is a partial "
    "function on ` NN0 ` .",
    f"( {PF} -> {FG} e. {PM} )",
    [
        ("f1", "pmfun", "", f"( F e. {PM} -> Fun F )"),
        ("g1", "pmfun", "", f"( G e. {PM} -> Fun G )"),
        ("a1", "funco", "", f"( ( Fun F & Fun G ) -> Fun {FG} )"),
        ("fun", "syl2an", "f1 g1 a1"),
        ("d1", "dmcoss", "", f"dom {FG} C_ dom G"),
        ("d2", "elpmi", "", f"( G e. {PM} -> ( G : dom G --> NN0 & "
         "dom G C_ NN0 ) )"),
        ("d3", "simprd", "d2"),
        ("d4", "adantl", "d3", f"( {PF} -> dom G C_ NN0 )"),
        ("d", "sstrid", "d1 d4"),
        ("r1", "rncoss", "", f"ran {FG} C_ ran F"),
        ("r2", "elpmi", "", f"( F e. {PM} -> ( F : dom F --> NN0 & "
         "dom F C_ NN0 ) )"),
        ("r3", "simpld", "r2"),
        ("r4", "frn", "", "( F : dom F --> NN0 -> ran F C_ NN0 )"),
        ("r5", "syl", "r3 r4"),
        ("r6", "adantr", "r5", f"( {PF} -> ran F C_ NN0 )"),
        ("r", "sstrid", "r1 r6"),
        ("e", "prlempm", "", f"( ( Fun {FG} & dom {FG} C_ NN0 & ran {FG} C_ "
         f"NN0 ) -> {FG} e. {PM} )"),
        ("qed", "syl3anc", "fun d r e"),
    ],
)

A0 = f"( {PF} & A e. NN0 )"
prrecfv0 = T(
    "prrecfv0",
    "The value of a primitive recursion ~ df-prrec at a pair with second "
    "component zero.  Both sides are the empty set when undefined.",
    f"( {A0} -> ( {R} ` ( A NCPair 0 ) ) = ( F ` A ) )",
    [
        ("s", "simpl", "", f"( {A0} -> {PF} )"),
        ("a", "simpr", "", f"( {A0} -> A e. NN0 )"),
        ("z", "0nn0", ""),
        ("a0", "jctir", "a z", f"( {A0} -> ( A e. NN0 & 0 e. NN0 ) )"),
        ("v", "prrecfvpair", "", f"( ( {PF} & ( A e. NN0 & 0 e. NN0 ) ) -> "
         f"( {R} ` ( A NCPair 0 ) ) = {IF(QUV('A', '0'))} )"),
        ("v2", "syl2anc", "s a0 v"),
        ("q", "prlemseq0", "", f"{QUV('A', '0')} = ( F ` A )"),
        ("q1", "a1i", "q", f"( {A0} -> {QUV('A', '0')} = ( F ` A ) )"),
    ] + ifeq("w", A0, QUV("A", "0"), "( F ` A )", "q1") + [
        ("f", "simpll", "", f"( {A0} -> F e. {PM} )"),
        ("l", "prlemiffv", "", f"( F e. {PM} -> {IF('( F ` A )')} = "
         "( F ` A ) )"),
        ("l2", "syl", "f l"),
        ("e1", "eqtrd", "v2 w"),
        ("qed", "eqtrd", "e1 l2"),
    ],
    dv=DVS,
)

AKC = f"( {PF} & {AK} )"
XR = f"( {R} ` ( A NCPair K ) )"
GR = f"( G ` ( A NCPair ( K NCPair {XR} ) ) )"
prrecfvsuc = T(
    "prrecfvsuc",
    "The value of a primitive recursion ~ df-prrec at a pair with second "
    "component a successor.  Both sides are the empty set when undefined.",
    f"( {AKC} -> ( {R} ` ( A NCPair {K1} ) ) = {GR} )",
    [
        ("s", "simpl", "", f"( {AKC} -> {PF} )"),
        ("a", "simprl", "", f"( {AKC} -> A e. NN0 )"),
        ("k", "simprr", "", f"( {AKC} -> K e. NN0 )"),
        ("k1", "peano2nn0", "", f"( K e. NN0 -> {K1} e. NN0 )"),
        ("k2", "syl", "k k1"),
        ("ak", "jca", "a k2"),
        ("v1", "prrecfvpair", "", f"( ( {PF} & ( A e. NN0 & {K1} e. NN0 ) ) -> "
         f"( {R} ` ( A NCPair {K1} ) ) = {IF(QUV('A', K1))} )"),
        ("v2", "syl2anc", "s ak v1"),
        ("q", "prlemseqsuc", "", f"( K e. NN0 -> {QUV('A', K1)} = {GZ} )"),
        ("q2", "syl", "k q"),
    ] + ifeq("w", AKC, QUV("A", K1), GZ, "q2") + [
        ("g", "simplr", "", f"( {AKC} -> G e. {PM} )"),
        ("l", "prlemiffv", "", f"( G e. {PM} -> {IF(GZ)} = {GZ} )"),
        ("l2", "syl", "g l"),
        ("e1", "eqtrd", "v2 w"),
        ("e2", "eqtrd", "e1 l2"),
        ("v3", "prrecfvpair", "", f"( {AKC} -> {XR} = {IF(XK)} )"),
        ("r1", "oveq2d", "v3", f"( {AKC} -> ( K NCPair {XR} ) = "
         f"( K NCPair {IF(XK)} ) )"),
        ("p", "prlemifpair", "", f"( K NCPair {XK} ) = ( K NCPair {IF(XK)} )"),
        ("p2", "a1i", "p", f"( {AKC} -> ( K NCPair {XK} ) = "
         f"( K NCPair {IF(XK)} ) )"),
        ("r2", "eqtr4d", "r1 p2"),
        ("r3", "oveq2d", "r2", f"( {AKC} -> ( A NCPair ( K NCPair {XR} ) ) = "
         f"( A NCPair ( K NCPair {XK} ) ) )"),
        ("r4", "fveq2d", "r3", f"( {AKC} -> {GR} = {GZ} )"),
        ("qed", "eqtr4d", "e2 r4"),
    ],
    dv=DVS,
)

prrecdm0 = T(
    "prrecdm0",
    "A primitive recursion ~ df-prrec is defined at a pair with second "
    "component zero exactly when the first function is defined at the "
    "first component.",
    f"( {A0} -> ( ( A NCPair 0 ) e. dom {R} <-> A e. dom F ) )",
    [
        ("m", "prrecpm", "", f"{R} e. {PM}"),
        ("m1", "prlempmeldm", "", f"( {R} e. {PM} -> ( ( A NCPair 0 ) e. "
         f"dom {R} <-> ( {R} ` ( A NCPair 0 ) ) e. NN0 ) )"),
        ("m2", "ax-mp", "m m1"),
        ("v", "prrecfv0", "", f"( {A0} -> ( {R} ` ( A NCPair 0 ) ) = "
         "( F ` A ) )"),
        ("v2", "eleq1d", "v", f"( {A0} -> ( ( {R} ` ( A NCPair 0 ) ) e. NN0 "
         "<-> ( F ` A ) e. NN0 ) )"),
        ("b", "bitrid", "m2 v2"),
        ("f", "simpll", "", f"( {A0} -> F e. {PM} )"),
        ("l", "prlempmeldm", "", f"( F e. {PM} -> ( A e. dom F <-> "
         "( F ` A ) e. NN0 ) )"),
        ("l2", "syl", "f l"),
        ("qed", "bitr4d", "b l2"),
    ],
)

ZR = f"( A NCPair ( K NCPair {XR} ) )"
prrecdmsuc = T(
    "prrecdmsuc",
    "A primitive recursion ~ df-prrec is defined at a pair with second "
    "component ` ( K + 1 ) ` exactly when it is defined at the pair with "
    "second component ` K ` and the second function is defined at the "
    "resulting triple.",
    f"( {AKC} -> ( ( A NCPair {K1} ) e. dom {R} <-> ( ( A NCPair K ) e. "
    f"dom {R} & {ZR} e. dom G ) ) )",
    [
        ("m", "prrecpm", "", f"{R} e. {PM}"),
        ("m1", "prlempmeldm", "", f"( {R} e. {PM} -> ( ( A NCPair {K1} ) e. "
         f"dom {R} <-> ( {R} ` ( A NCPair {K1} ) ) e. NN0 ) )"),
        ("m2", "ax-mp", "m m1"),
        ("v", "prrecfvsuc", "", f"( {AKC} -> ( {R} ` ( A NCPair {K1} ) ) = "
         f"( G ` {ZR} ) )"),
        ("v2", "eleq1d", "v", f"( {AKC} -> ( ( {R} ` ( A NCPair {K1} ) ) e. "
         f"NN0 <-> ( G ` {ZR} ) e. NN0 ) )"),
        ("b", "bitrid", "m2 v2"),
        ("g", "simplr", "", f"( {AKC} -> G e. {PM} )"),
        ("l", "prlempmeldm", "", f"( G e. {PM} -> ( {ZR} e. dom G <-> "
         f"( G ` {ZR} ) e. NN0 ) )"),
        ("l2", "syl", "g l"),
        ("b2", "bitr4d", "b l2"),
        ("c1", "ncpairnn0b", "", f"( {ZR} e. NN0 <-> ( A e. NN0 & "
         f"( K NCPair {XR} ) e. NN0 ) )"),
        ("c1b", "simprbi", "c1"),
        ("c2", "ncpairnn0b", "", f"( ( K NCPair {XR} ) e. NN0 <-> "
         f"( K e. NN0 & {XR} e. NN0 ) )"),
        ("c2b", "simprbi", "c2"),
        ("c3", "prlempmeldm", "", f"( {R} e. {PM} -> ( ( A NCPair K ) e. "
         f"dom {R} <-> {XR} e. NN0 ) )"),
        ("c3b", "ax-mp", "m c3"),
        ("c3c", "biimpri", "c3b"),
        ("c4", "syl", "c1b c2b"),
        ("c5", "syl", "c4 c3c"),
        ("s1", "elpmi", "", f"( G e. {PM} -> ( G : dom G --> NN0 & "
         "dom G C_ NN0 ) )"),
        ("s2", "simprd", "s1"),
        ("s3", "ssel", "", f"( dom G C_ NN0 -> ( {ZR} e. dom G -> "
         f"{ZR} e. NN0 ) )"),
        ("s4", "syl", "s2 s3"),
        ("s5", "syl6", "s4 c5"),
        ("s6", "syl", "g s5"),
        ("s7", "pm4.71rd", "s6"),
        ("qed", "bitrd", "b2 s7"),
    ],
)


D = "( dom F i^i dom G )"
PP = "( n e. ( dom F i^i dom G ) |-> ( ( F ` n ) NCPair ( G ` n ) ) )"
PG = "( F prPair G )"
CN = f"( {PF} & n e. {D} )"
prpairfdm = T(
    "prpairfdm",
    "The pairing ~ df-prpair of two partial functions on ` NN0 ` maps the "
    "intersection of their domains to ` NN0 ` .",
    f"( {PF} -> {PG} : {D} --> NN0 )",
    [
        ("v", "prpairval", "", f"( {PF} -> {PG} = {PP} )"),
        ("a1", "elinel1", "", f"( n e. {D} -> n e. dom F )"),
        ("a2", "adantl", "a1", f"( {CN} -> n e. dom F )"),
        ("f0", "simpl", "", f"( {PF} -> F e. {PM} )"),
        ("f1", "elpmi", "", f"( F e. {PM} -> ( F : dom F --> NN0 & "
         "dom F C_ NN0 ) )"),
        ("f2", "simpld", "f1"),
        ("f3", "syl", "f0 f2"),
        ("f4", "adantr", "f3", f"( {CN} -> F : dom F --> NN0 )"),
        ("f5", "ffvelcdm", "", "( ( F : dom F --> NN0 & n e. dom F ) -> "
         "( F ` n ) e. NN0 )"),
        ("f6", "syl2anc", "f4 a2 f5"),
        ("b1", "elinel2", "", f"( n e. {D} -> n e. dom G )"),
        ("b2", "adantl", "b1", f"( {CN} -> n e. dom G )"),
        ("g0", "simpr", "", f"( {PF} -> G e. {PM} )"),
        ("g1", "elpmi", "", f"( G e. {PM} -> ( G : dom G --> NN0 & "
         "dom G C_ NN0 ) )"),
        ("g2", "simpld", "g1"),
        ("g3", "syl", "g0 g2"),
        ("g4", "adantr", "g3", f"( {CN} -> G : dom G --> NN0 )"),
        ("g5", "ffvelcdm", "", "( ( G : dom G --> NN0 & n e. dom G ) -> "
         "( G ` n ) e. NN0 )"),
        ("g6", "syl2anc", "g4 b2 g5"),
        ("c", "ncpaircl", "", "( ( ( F ` n ) e. NN0 & ( G ` n ) e. NN0 ) -> "
         "( ( F ` n ) NCPair ( G ` n ) ) e. NN0 )"),
        ("c2", "syl2anc", "f6 g6 c"),
        ("m", "fmpttd", "c2", f"( {PF} -> {PP} : {D} --> NN0 )"),
        ("e", "feq1d", "v", f"( {PF} -> ( {PG} : {D} --> NN0 <-> "
         f"{PP} : {D} --> NN0 ) )"),
        ("qed", "mpbird", "m e"),
    ],
    dv=["$d n F $.", "$d n G $."],
)

prpairpm = T(
    "prpairpm",
    "The pairing ~ df-prpair of two partial functions on ` NN0 ` is a "
    "partial function on ` NN0 ` .",
    f"( {PF} -> {PG} e. {PM} )",
    [
        ("a", "prpairfdm", "", f"( {PF} -> {PG} : {D} --> NN0 )"),
        ("d1", "inss1", "", f"{D} C_ dom F"),
        ("f1", "elpmi", "", f"( F e. {PM} -> ( F : dom F --> NN0 & "
         "dom F C_ NN0 ) )"),
        ("f2", "simprd", "f1"),
        ("f3", "adantr", "f2", f"( {PF} -> dom F C_ NN0 )"),
        ("d", "sstrid", "d1 f3"),
        ("h", "jca", "a d"),
        ("n", "nn0ex", ""),
        ("nn", "pm3.2i", "n n"),
        ("nn2", "a1i", "nn", f"( {PF} -> ( NN0 e. _V & NN0 e. _V ) )"),
        ("el", "elpm2r", "", f"( ( ( NN0 e. _V & NN0 e. _V ) & "
         f"( {PG} : {D} --> NN0 & {D} C_ NN0 ) ) -> {PG} e. {PM} )"),
        ("qed", "syl2anc", "nn2 h el"),
    ],
)

prlemfpm = T(
    "prlemfpm",
    "A function from ` NN0 ` to ` NN0 ` is a partial function on ` NN0 ` .",
    f"( H : NN0 --> NN0 -> H e. {PM} )",
    [
        ("n", "nn0ex", ""),
        ("a", "fpmg", "", f"( ( NN0 e. _V & NN0 e. _V & H : NN0 --> NN0 ) -> "
         f"H e. {PM} )"),
        ("qed", "mp3an12", "n n a"),
    ],
)


def q(f, g, s):
    return (f"( ( {f} o. {g} ) e. {s} & ( {f} prPair {g} ) e. {s} "
            f"& ( {f} prRec {g} ) e. {s} )")


def basemaps():
    """Steps showing that the four base functions map ` NN0 ` to ` NN0 ` ."""
    return [
        ("z0", "0nn0", ""),
        ("z1", "fconst6g", "", f"( 0 e. NN0 -> {ZERO} : NN0 --> NN0 )"),
        ("z", "ax-mp", "z0 z1"),
        ("s0", "eqid", "", f"{SUC} = {SUC}"),
        ("s1", "peano2nn0", "", "( n e. NN0 -> ( n + 1 ) e. NN0 )"),
        ("s", "fmpti", "s0 s1"),
        ("o", "nc1stf", ""),
        ("t", "nc2ndf", ""),
    ]


CLP = (f"A. f e. {PM} ( ( prMin ` f ) e. {PM} & A. g e. {PM} "
       f"{q('f', 'g', PM)} )")
partrecpm = T(
    "partrecpm",
    "Every partial recursive function is a partial function on ` NN0 ` .",
    f"PartRec C_ {PM}",
    basemaps() + [
        ("z2", "prlemfpm", "", f"( {ZERO} : NN0 --> NN0 -> {ZERO} e. {PM} )"),
        ("z3", "ax-mp", "z z2"),
        ("s2", "prlemfpm", "", f"( {SUC} : NN0 --> NN0 -> {SUC} e. {PM} )"),
        ("s3", "ax-mp", "s s2"),
        ("o2", "prlemfpm", "", f"( NC1st : NN0 --> NN0 -> NC1st e. {PM} )"),
        ("o3", "ax-mp", "o o2"),
        ("t2", "prlemfpm", "", f"( NC2nd : NN0 --> NN0 -> NC2nd e. {PM} )"),
        ("t3", "ax-mp", "t t2"),
        ("c1", "copm", "", f"( ( f e. {PM} & g e. {PM} ) -> ( f o. g ) e. {PM} )"),
        ("c2", "prpairpm", "", f"( ( f e. {PM} & g e. {PM} ) -> "
         f"( f prPair g ) e. {PM} )"),
        ("c3", "prrecpm", "", f"( f prRec g ) e. {PM}"),
        ("c3a", "a1i", "c3", f"( ( f e. {PM} & g e. {PM} ) -> "
         f"( f prRec g ) e. {PM} )"),
        ("c4", "3jca", "c1 c2 c3a"),
        ("c5", "ralrimiva", "c4", f"( f e. {PM} -> A. g e. {PM} "
         f"{q('f', 'g', PM)} )"),
        ("m", "prminpm", "", f"( prMin ` f ) e. {PM}"),
        ("m2", "a1i", "m", f"( f e. {PM} -> ( prMin ` f ) e. {PM} )"),
        ("j", "jca", "m2 c5"),
        ("r", "rgen", "j", CLP),
        ("a1", "pm3.2i", "z3 s3"),
        ("a2", "pm3.2i", "o3 t3"),
        ("a3", "3pm3.2i", "a1 a2 r"),
        ("ex", "ovex", "", f"{PM} e. _V"),
        ("pm", "partrecmin", "", f"( ( {PM} e. _V & ( ( {ZERO} e. {PM} & "
         f"{SUC} e. {PM} ) & ( NC1st e. {PM} & NC2nd e. {PM} ) & {CLP} ) ) -> "
         f"PartRec C_ {PM} )"),
        ("qed", "mp2an", "ex a3 pm"),
    ],
    dv=["$d f g n $."],
)


def inpm(tag):
    return [
        (f"{tag}a", "partrecpm", "", f"PartRec C_ {PM}"),
        (f"{tag}b", "ssel", "", f"( PartRec C_ {PM} -> ( F e. PartRec -> "
         f"F e. {PM} ) )"),
        (tag, "ax-mp", f"{tag}a {tag}b"),
    ]


partrecfun = T(
    "partrecfun",
    "A partial recursive function is a function.",
    "( F e. PartRec -> Fun F )",
    inpm("p") + [
        ("f", "pmfun", "", f"( F e. {PM} -> Fun F )"),
        ("qed", "syl", "p f"),
    ],
)

partrecdmss = T(
    "partrecdmss",
    "The domain of a partial recursive function consists of nonnegative "
    "integers.",
    "( F e. PartRec -> dom F C_ NN0 )",
    inpm("p") + [
        ("f1", "elpmi", "", f"( F e. {PM} -> ( F : dom F --> NN0 & "
         "dom F C_ NN0 ) )"),
        ("f2", "simprd", "f1"),
        ("qed", "syl", "p f2"),
    ],
)

partrecfvcl = T(
    "partrecfvcl",
    "A value of a partial recursive function in its domain is a "
    "nonnegative integer.",
    "( ( F e. PartRec & N e. dom F ) -> ( F ` N ) e. NN0 )",
    inpm("p") + [
        ("f1", "elpmi", "", f"( F e. {PM} -> ( F : dom F --> NN0 & "
         "dom F C_ NN0 ) )"),
        ("f2", "simpld", "f1"),
        ("f3", "syl", "p f2"),
        ("f4", "ffvelcdm", "", "( ( F : dom F --> NN0 & N e. dom F ) -> "
         "( F ` N ) e. NN0 )"),
        ("qed", "sylan", "f3 f4"),
    ],
)


def ttpf(tag):
    """Steps ` ( TT -> PF ) ` (tag) and ` ( TT -> dom F i^i dom G = NN0 ) `
    (tag + 'd')."""
    return [
        (f"{tag}1", "simpl", "", f"( {TT} -> F : NN0 --> NN0 )"),
        (f"{tag}2", "prlemfpm", "", f"( F : NN0 --> NN0 -> F e. {PM} )"),
        (f"{tag}3", "syl", f"{tag}1 {tag}2"),
        (f"{tag}4", "simpr", "", f"( {TT} -> G : NN0 --> NN0 )"),
        (f"{tag}5", "prlemfpm", "", f"( G : NN0 --> NN0 -> G e. {PM} )"),
        (f"{tag}6", "syl", f"{tag}4 {tag}5"),
        (tag, "jca", f"{tag}3 {tag}6"),
        (f"{tag}7", "fdm", "", "( F : NN0 --> NN0 -> dom F = NN0 )"),
        (f"{tag}8", "syl", f"{tag}1 {tag}7"),
        (f"{tag}9", "fdm", "", "( G : NN0 --> NN0 -> dom G = NN0 )"),
        (f"{tag}10", "syl", f"{tag}4 {tag}9"),
        (f"{tag}11", "ineq12d", f"{tag}8 {tag}10", f"( {TT} -> {D} = "
         "( NN0 i^i NN0 ) )"),
        (f"{tag}12", "inidm", "", "( NN0 i^i NN0 ) = NN0"),
        (f"{tag}d", "eqtrdi", f"{tag}11 {tag}12"),
    ]


prpairf = T(
    "prpairf",
    "The pairing ~ df-prpair of two functions from ` NN0 ` to ` NN0 ` is "
    "a function from ` NN0 ` to ` NN0 ` .",
    f"( {TT} -> {PG} : NN0 --> NN0 )",
    ttpf("t") + [
        ("q", "prpairfdm", "", f"( {PF} -> {PG} : {D} --> NN0 )"),
        ("q2", "syl", "t q"),
        ("e", "feq2d", "td", f"( {TT} -> ( {PG} : {D} --> NN0 <-> "
         f"{PG} : NN0 --> NN0 ) )"),
        ("qed", "mpbid", "q2 e"),
    ],
)

PH = f"( {TT} & A e. NN0 )"


def zj(j):
    return f"( A NCPair ( {j} NCPair ( {R} ` ( A NCPair {j} ) ) ) )"


SC = f"( ( {PH} & j e. NN0 ) & ( A NCPair j ) e. dom {R} )"
J1 = "( j + 1 )"
prrecdmnn0 = T(
    "prrecdmnn0",
    "Lemma for ~ prrecf :  a primitive recursion ~ df-prrec of two "
    "functions from ` NN0 ` to ` NN0 ` is defined at every pair.",
    f"( ( {PH} & K e. NN0 ) -> ( A NCPair K ) e. dom {R} )",
    [
        (f"h{t}a", "oveq2", "", f"( x = {v} -> ( A NCPair x ) = "
         f"( A NCPair {v} ) )") for t, v in
        (("0", "0"), ("1", "j"), ("2", J1), ("3", "K"))
    ] + [
        (f"h{t}", "eleq1d", f"h{t}a", f"( x = {v} -> ( ( A NCPair x ) e. dom "
         f"{R} <-> ( A NCPair {v} ) e. dom {R} ) )") for t, v in
        (("0", "0"), ("1", "j"), ("2", J1), ("3", "K"))
    ] + ttpf("t") + [
        ("p0", "simpl", "", f"( {PH} -> {TT} )"),
        ("pf", "syl", "p0 t"),
        ("b1", "prrecdm0", "", f"( ( {PF} & A e. NN0 ) -> ( ( A NCPair 0 ) e. "
         f"dom {R} <-> A e. dom F ) )"),
        ("b2", "simpr", "", f"( {PH} -> A e. NN0 )"),
        ("b3", "jca", "pf b2"),
        ("b4", "syl", "b3 b1"),
        ("b5", "syl", "p0 t8"),
        ("b6", "eleqtrrd", "b2 b5"),
        ("b7", "mpbird", "b6 b4"),
        ("t20", "prrecdmsuc", "", f"( ( {PF} & ( A e. NN0 & j e. NN0 ) ) -> "
         f"( ( A NCPair {J1} ) e. dom {R} <-> ( ( A NCPair j ) e. dom {R} & "
         f"{zj('j')} e. dom G ) ) )"),
        ("c0", "simpll", "", f"( {SC} -> {PH} )"),
        ("c1", "syl", "c0 pf"),
        ("c2", "syl", "c0 b2"),
        ("c3", "simplr", "", f"( {SC} -> j e. NN0 )"),
        ("c4", "jca", "c2 c3"),
        ("c5", "syl2anc", "c1 c4 t20"),
        ("ih", "simpr", "", f"( {SC} -> ( A NCPair j ) e. dom {R} )"),
        ("m", "prrecpm", "", f"{R} e. {PM}"),
        ("m1", "prlempmeldm", "", f"( {R} e. {PM} -> ( ( A NCPair j ) e. "
         f"dom {R} <-> ( {R} ` ( A NCPair j ) ) e. NN0 ) )"),
        ("m2", "ax-mp", "m m1"),
        ("m3", "sylib", "ih m2"),
        ("n1", "ncpaircl", "", f"( ( j e. NN0 & ( {R} ` ( A NCPair j ) ) e. "
         f"NN0 ) -> ( j NCPair ( {R} ` ( A NCPair j ) ) ) e. NN0 )"),
        ("n2", "syl2anc", "c3 m3 n1"),
        ("n3", "ncpaircl", "", f"( ( A e. NN0 & ( j NCPair ( {R} ` "
         f"( A NCPair j ) ) ) e. NN0 ) -> {zj('j')} e. NN0 )"),
        ("n4", "syl2anc", "c2 n2 n3"),
        ("n5", "simpl", "", f"( {PH} -> {TT} )"),
        ("n6", "syl", "c0 n5"),
        ("n7", "syl", "n6 t10"),
        ("n8", "eleqtrrd", "n4 n7"),
        ("n9", "jca", "ih n8"),
        ("st", "mpbird", "n9 c5"),
        ("qed", "nn0indd", "h0 h1 h2 h3 b7 st"),
    ],
    dv=["$d j x $.", "$d j x A $.", "$d j x F $.", "$d j x G $.",
        "$d j x K $."],
)

CX = f"( {TT} & x e. NN0 )"
X1, X2 = "( NC1st ` x )", "( NC2nd ` x )"
prrecf = T(
    "prrecf",
    "The primitive recursion ~ df-prrec of two functions from ` NN0 ` to "
    "` NN0 ` is a function from ` NN0 ` to ` NN0 ` .",
    f"( {TT} -> {R} : NN0 --> NN0 )",
    [
        ("a0", "prrecfun", "", f"Fun {R}"),
        ("a", "a1i", "a0", f"( {TT} -> Fun {R} )"),
        ("d0", "prrecdmss", "", f"dom {R} C_ NN0"),
        ("d1", "a1i", "d0", f"( {TT} -> dom {R} C_ NN0 )"),
        ("e1", "simpr", "", f"( {CX} -> x e. NN0 )"),
        ("e2a", "nc1stcl", "", f"( x e. NN0 -> {X1} e. NN0 )"),
        ("e2", "syl", "e1 e2a"),
        ("e3a", "nc2ndcl", "", f"( x e. NN0 -> {X2} e. NN0 )"),
        ("e3", "syl", "e1 e3a"),
        ("e4", "simpl", "", f"( {CX} -> {TT} )"),
        ("e5", "jca", "e4 e2"),
        ("e6", "prrecdmnn0", "", f"( ( ( {TT} & {X1} e. NN0 ) & {X2} e. NN0 ) "
         f"-> ( {X1} NCPair {X2} ) e. dom {R} )"),
        ("e7", "syl2anc", "e5 e3 e6"),
        ("e8a", "ncpair1st2nd", "", f"( x e. NN0 -> ( {X1} NCPair {X2} ) = x )"),
        ("e8", "syl", "e1 e8a"),
        ("e9", "eqeltrrd", "e8 e7"),
        ("d2", "ex", "e9"),
        ("d3", "ssrdv", "d2", f"( {TT} -> NN0 C_ dom {R} )"),
        ("d", "eqssd", "d1 d3"),
        ("fn0", "df-fn", "", f"( {R} Fn NN0 <-> ( Fun {R} & dom {R} = NN0 ) )"),
        ("fn", "sylanbrc", "a d fn0"),
        ("r0", "prrecrnss", "", f"ran {R} C_ NN0"),
        ("r", "a1i", "r0", f"( {TT} -> ran {R} C_ NN0 )"),
        ("f0", "df-f", "", f"( {R} : NN0 --> NN0 <-> ( {R} Fn NN0 & "
         f"ran {R} C_ NN0 ) )"),
        ("qed", "sylanbrc", "fn r f0"),
    ],
    dv=["$d x F $.", "$d x G $."],
)


def elm(tag, h):
    return (tag, "elmap", "n n", f"( {h} e. {MP} <-> {h} : NN0 --> NN0 )")


CLM = f"A. f e. {MP} A. g e. {MP} {q('f', 'g', MP)}"
FM = "( f e. " + MP + " & g e. " + MP + " )"
FT = "( f : NN0 --> NN0 & g : NN0 --> NN0 )"
primrecssmap = T(
    "primrecssmap",
    "Every primitive recursive function is a function from ` NN0 ` to "
    "` NN0 ` .",
    f"PrimRec C_ {MP}",
    basemaps() + [
        ("n", "nn0ex", ""),
        elm("z2", ZERO), ("z3", "mpbir", "z z2"),
        elm("s2", SUC), ("s3", "mpbir", "s s2"),
        elm("o2", "NC1st"), ("o3", "mpbir", "o o2"),
        elm("t2", "NC2nd"), ("t3", "mpbir", "t t2"),
        elm("f1", "f"), ("f2", "biimpi", "f1"),
        elm("g1", "g"), ("g2", "biimpi", "g1"),
        ("tf", "anim12i", "f2 g2"),
        ("c1", "fco", "", f"( ( f : NN0 --> NN0 & g : NN0 --> NN0 ) -> "
         "( f o. g ) : NN0 --> NN0 )"),
        elm("c1e", "( f o. g )"), ("c1m", "sylibr", "c1 c1e"),
        ("c2", "prpairf", "", f"( {FT} -> ( f prPair g ) : NN0 --> NN0 )"),
        elm("c2e", "( f prPair g )"), ("c2m", "sylibr", "c2 c2e"),
        ("c3", "prrecf", "", f"( {FT} -> ( f prRec g ) : NN0 --> NN0 )"),
        elm("c3e", "( f prRec g )"), ("c3m", "sylibr", "c3 c3e"),
        ("c4", "3jca", "c1m c2m c3m"),
        ("c5", "syl", "tf c4"),
        ("r", "rgen2", "c5", CLM),
        ("a1", "pm3.2i", "z3 s3"),
        ("a2", "pm3.2i", "o3 t3"),
        ("a3", "3pm3.2i", "a1 a2 r"),
        ("ex", "ovex", "", f"{MP} e. _V"),
        ("pm", "primrecmin", "", f"( ( {MP} e. _V & ( ( {ZERO} e. {MP} & "
         f"{SUC} e. {MP} ) & ( NC1st e. {MP} & NC2nd e. {MP} ) & {CLM} ) ) -> "
         f"PrimRec C_ {MP} )"),
        ("qed", "mp2an", "ex a3 pm"),
    ],
    dv=["$d f g n $."],
)

primrecf = T(
    "primrecf",
    "A primitive recursive function is a function from ` NN0 ` to ` NN0 ` .",
    "( F e. PrimRec -> F : NN0 --> NN0 )",
    [
        ("a", "primrecssmap", "", f"PrimRec C_ {MP}"),
        ("b", "ssel", "", f"( PrimRec C_ {MP} -> ( F e. PrimRec -> "
         f"F e. {MP} ) )"),
        ("c", "ax-mp", "a b"),
        ("n", "nn0ex", ""),
        elm("d", "F"),
        ("qed", "sylib", "c d"),
    ],
)

primrecfvcl = T(
    "primrecfvcl",
    "A value of a primitive recursive function is a nonnegative integer.",
    "( ( F e. PrimRec & N e. NN0 ) -> ( F ` N ) e. NN0 )",
    [
        ("a", "primrecf", "", "( F e. PrimRec -> F : NN0 --> NN0 )"),
        ("b", "ffvelcdm", "", "( ( F : NN0 --> NN0 & N e. NN0 ) -> "
         "( F ` N ) e. NN0 )"),
        ("qed", "sylan", "a b"),
    ],
)

CT = f"( {TT} & N e. NN0 )"
prpairfv2 = T(
    "prpairfv2",
    "Value of the pairing ~ df-prpair of two functions from ` NN0 ` to "
    "` NN0 ` .",
    f"( {CT} -> ( {PG} ` N ) = ( ( F ` N ) NCPair ( G ` N ) ) )",
    ttpf("t") + [
        ("a", "simpl", "", f"( {CT} -> {TT} )"),
        ("b", "syl", "a t"),
        ("c", "simpr", "", f"( {CT} -> N e. NN0 )"),
        ("d", "syl", "a td"),
        ("e", "eleqtrrd", "c d"),
        ("f", "prpairfv", "", f"( ( {PF} & N e. {D} ) -> ( {PG} ` N ) = "
         "( ( F ` N ) NCPair ( G ` N ) ) )"),
        ("qed", "syl2anc", "b e f"),
    ],
)



def P(a, t):
    return f"( {R} ` ( {a} NCPair {t} ) ) = ( H ` ( {a} NCPair {t} ) )"


def psub(tag, var, val, a, which):
    """Steps for ` ( var = val -> ( P <-> P' ) ) ` substituting in the first
    (which = 1) or second (which = 2) component."""
    if which == 2:
        x, y, ref = f"( {a} NCPair {var} )", f"( {a} NCPair {val} )", "oveq2"
        new = P(a, val)
        old = P(a, var)
    else:
        x, y, ref = f"( {var} NCPair {a} )", f"( {val} NCPair {a} )", "oveq1"
        new = P(val, a)
        old = P(var, a)
    h = f"{var} = {val}"
    return [
        (f"{tag}a", ref, "", f"( {h} -> {x} = {y} )"),
        (f"{tag}b", "fveq2d", f"{tag}a", f"( {h} -> ( {R} ` {x} ) = "
         f"( {R} ` {y} ) )"),
        (f"{tag}c", "fveq2d", f"{tag}a", f"( {h} -> ( H ` {x} ) = "
         f"( H ` {y} ) )"),
        (tag, "eqeq12d", f"{tag}b {tag}c", f"( {h} -> ( {old} <-> {new} ) )"),
    ]


PA = "( ph & a e. NN0 )"
SU = f"( ( {PA} & k e. NN0 ) & {P('a', 'k')} )"
UX = "( ph & x e. NN0 )"
C1, C2 = "( NC1st ` x )", "( NC2nd ` x )"
HAK = "( H ` ( a NCPair k ) )"
prrecuniq = T(
    "prrecuniq",
    "Uniqueness of primitive recursion ~ df-prrec :  a function from "
    "` NN0 ` to ` NN0 ` that satisfies the recursion equations of two "
    "total functions is their primitive recursion.",
    f"( ph -> {R} = H )",
    psub("h0", "j", "0", "a", 2) + psub("h1", "j", "k", "a", 2)
    + psub("h2", "j", "( k + 1 )", "a", 2) + psub("h3", "j", "m", "a", 2) + [
        ("tf1", "prlemfpm", "", f"( F : NN0 --> NN0 -> F e. {PM} )"),
        ("tf2", "syl", "u1 tf1"),
        ("tf3", "prlemfpm", "", f"( G : NN0 --> NN0 -> G e. {PM} )"),
        ("tf4", "syl", "u2 tf3"),
        ("tf", "jca", "tf2 tf4"),
        ("b1", "prrecfv0", "", f"( ( {PF} & a e. NN0 ) -> "
         "( ( F prRec G ) ` ( a NCPair 0 ) ) = ( F ` a ) )"),
        ("b2", "simpl", "", f"( {PA} -> ph )"),
        ("b3", "syl", "b2 tf"),
        ("b4", "simpr", "", f"( {PA} -> a e. NN0 )"),
        ("b5", "syl2anc", "b3 b4 b1"),
        ("b6", "eqtr4d", "b5 u4"),
        ("s0", "simpll", "", f"( {SU} -> {PA} )"),
        ("s1", "syl", "s0 b2"),
        ("s2", "syl", "s1 tf"),
        ("s3", "syl", "s0 b4"),
        ("s4", "simplr", "", f"( {SU} -> k e. NN0 )"),
        ("s5", "jca", "s3 s4"),
        ("s6", "prrecfvsuc", "", f"( ( {PF} & ( a e. NN0 & k e. NN0 ) ) -> "
         f"( {R} ` ( a NCPair ( k + 1 ) ) ) = ( G ` ( a NCPair ( k NCPair "
         f"( {R} ` ( a NCPair k ) ) ) ) ) )"),
        ("s7", "syl2anc", "s2 s5 s6"),
        ("ih", "simpr", "", f"( {SU} -> {P('a', 'k')} )"),
        ("i1", "oveq2d", "ih", f"( {SU} -> ( k NCPair ( {R} ` ( a NCPair k ) ) )"
         f" = ( k NCPair {HAK} ) )"),
        ("i2", "oveq2d", "i1", f"( {SU} -> ( a NCPair ( k NCPair ( {R} ` "
         f"( a NCPair k ) ) ) ) = ( a NCPair ( k NCPair {HAK} ) ) )"),
        ("i3", "fveq2d", "i2", f"( {SU} -> ( G ` ( a NCPair ( k NCPair ( {R} ` "
         f"( a NCPair k ) ) ) ) ) = ( G ` ( a NCPair ( k NCPair {HAK} ) ) ) )"),
        ("s8", "eqtrd", "s7 i3"),
        ("s9", "3jca", "s1 s3 s4"),
        ("s10", "syl", "s9 u5"),
        ("st", "eqtr4d", "s8 s10"),
        ("ind", "nn0indd", "h0 h1 h2 h3 b6 st"),
        ("an", "anasss", "ind"),
        ("ra", "ralrimivva", "an", f"( ph -> A. a e. NN0 A. m e. NN0 "
         f"{P('a', 'm')} )"),
        ("x1", "simpr", "", f"( {UX} -> x e. NN0 )"),
        ("c1a", "nc1stcl", "", f"( x e. NN0 -> {C1} e. NN0 )"),
        ("c1", "syl", "x1 c1a"),
        ("c2a", "nc2ndcl", "", f"( x e. NN0 -> {C2} e. NN0 )"),
        ("c2", "syl", "x1 c2a"),
    ] + psub("g1", "a", C1, "m", 1) + psub("g2", "m", C2, C1, 2) + [
        ("rs", "rspc2v", "g1 g2", f"( ( {C1} e. NN0 & {C2} e. NN0 ) -> "
         f"( A. a e. NN0 A. m e. NN0 {P('a', 'm')} -> {P(C1, C2)} ) )"),
        ("r1", "syl2anc", "c1 c2 rs"),
        ("r2", "adantr", "ra", f"( {UX} -> A. a e. NN0 A. m e. NN0 "
         f"{P('a', 'm')} )"),
        ("r3", "mpd", "r2 r1"),
        ("e0", "ncpair1st2nd", "", f"( x e. NN0 -> ( {C1} NCPair {C2} ) = x )"),
        ("e", "syl", "x1 e0"),
        ("e1", "fveq2d", "e", f"( {UX} -> ( {R} ` ( {C1} NCPair {C2} ) ) = "
         f"( {R} ` x ) )"),
        ("e2", "fveq2d", "e", f"( {UX} -> ( H ` ( {C1} NCPair {C2} ) ) = "
         f"( H ` x ) )"),
        ("t1", "eqtr3d", "e1 r3"),
        ("r4", "eqtrd", "t1 e2"),
        ("rx", "ralrimiva", "r4", f"( ph -> A. x e. NN0 ( {R} ` x ) = "
         "( H ` x ) )"),
        ("f1", "prrecf", "", f"( {TT} -> {R} : NN0 --> NN0 )"),
        ("f2", "syl2anc", "u1 u2 f1"),
        ("f3", "ffn", "", f"( {R} : NN0 --> NN0 -> {R} Fn NN0 )"),
        ("f4", "syl", "f2 f3"),
        ("f5", "ffn", "", "( H : NN0 --> NN0 -> H Fn NN0 )"),
        ("f6", "syl", "u3 f5"),
        ("q", "eqfnfv", "", f"( ( {R} Fn NN0 & H Fn NN0 ) -> ( {R} = H <-> "
         f"A. x e. NN0 ( {R} ` x ) = ( H ` x ) ) )"),
        ("q2", "syl2anc", "f4 f6 q"),
        ("qed", "mpbird", "rx q2"),
    ],
    hyps=[
        ("u1", "( ph -> F : NN0 --> NN0 )"),
        ("u2", "( ph -> G : NN0 --> NN0 )"),
        ("u3", "( ph -> H : NN0 --> NN0 )"),
        ("u4", "( ( ph & a e. NN0 ) -> ( H ` ( a NCPair 0 ) ) = ( F ` a ) )"),
        ("u5", "( ( ph & a e. NN0 & k e. NN0 ) -> ( H ` ( a NCPair "
         "( k + 1 ) ) ) = ( G ` ( a NCPair ( k NCPair ( H ` ( a NCPair k ) ) "
         ") ) ) )"),
    ],
    dv=["$d a j k m x $.", "$d a j k m x ph $.", "$d a j k m x F $.",
        "$d a j k m x G $.", "$d a j k m x H $."],
)

I = "( _I |` NN0 )"
PP1 = "( NC1st prPair NC2nd )"
T1 = "( NC1st : NN0 --> NN0 & NC2nd : NN0 --> NN0 )"
primrecid = dict(T(
    "primrecid",
    "The identity function on ` NN0 ` is primitive recursive:  it is the "
    "pairing ~ df-prpair of the two unpairing functions.",
    f"{I} e. PrimRec",
    [
        ("a", "nc1stf", ""),
        ("b", "nc2ndf", ""),
        ("c", "pm3.2i", "a b"),
        ("d", "prpairf", "", f"( {T1} -> {PP1} : NN0 --> NN0 )"),
        ("e", "ax-mp", "c d"),
        ("f0", "ffn", "", f"( {PP1} : NN0 --> NN0 -> {PP1} Fn NN0 )"),
        ("f", "ax-mp", "e f0"),
        ("g", "fnresi", "", f"{I} Fn NN0"),
        ("h", "eqfnfv", "", f"( ( {PP1} Fn NN0 & {I} Fn NN0 ) -> ( {PP1} = {I}"
         f" <-> A. x e. NN0 ( {PP1} ` x ) = ( {I} ` x ) ) )"),
        ("h2", "mp2an", "f g h"),
        ("v", "prpairfv2", "", f"( ( {T1} & x e. NN0 ) -> ( {PP1} ` x ) = "
         f"( {C1} NCPair {C2} ) )"),
        ("v2", "mpan", "c v"),
        ("v3", "ncpair1st2nd", "", f"( x e. NN0 -> ( {C1} NCPair {C2} ) = x )"),
        ("v4", "eqtrd", "v2 v3"),
        ("v5", "fvresi", "", f"( x e. NN0 -> ( {I} ` x ) = x )"),
        ("v6", "eqtr4d", "v4 v5"),
        ("r", "rgen", "v6", f"A. x e. NN0 ( {PP1} ` x ) = ( {I} ` x )"),
        ("eq", "mpbir", "r h2"),
        ("m", "primrecpair", "", f"( ( NC1st e. PrimRec & NC2nd e. PrimRec ) "
         f"-> {PP1} e. PrimRec )"),
        ("m0", "primrec1st", ""),
        ("m1", "primrec2nd", ""),
        ("m2", "mp2an", "m0 m1 m"),
        ("qed", "eqeltrri", "eq m2"),
    ],
), lean="Nat.Primrec.id", module="Mathlib.Computability.Primrec.Basic")

MA = "( x e. NN0 |-> A )"
MB = "( x e. NN0 |-> B )"
CO = "( F o. ( x e. NN0 |-> A ) )"
PHC = f"( {MA} e. PrimRec & F e. PrimRec )"
PXC = f"( {PHC} & x e. NN0 )"


def mval(tag, ph, px, m, a, src):
    """Steps ` ( px -> ( m ` x ) = a ) ` and ` ( px -> a e. NN0 ) ` (tag
    + 'c') from ` src ` : ` ( ph -> m : NN0 --> NN0 ) ` ."""
    return [
        (f"{tag}0", "eqid", "", f"{m} = {m}"),
        (f"{tag}1", "fmpt", f"{tag}0", f"( A. x e. NN0 {a} e. NN0 <-> "
         f"{m} : NN0 --> NN0 )"),
        (f"{tag}2", "sylibr", f"{src} {tag}1"),
        (f"{tag}c", "r19.21bi", f"{tag}2", f"( {px} -> {a} e. NN0 )"),
        (f"{tag}x", "simpr", "", f"( {px} -> x e. NN0 )"),
        (f"{tag}5", "fvmpt2", f"{tag}0", f"( ( x e. NN0 & {a} e. NN0 ) -> "
         f"( {m} ` x ) = {a} )"),
        (tag, "syl2anc", f"{tag}x {tag}c {tag}5"),
    ]


primrecmptco = T(
    "primrecmptco",
    "Composition ~ primrecco of primitive recursive functions given by a "
    "mapping.",
    f"( {PHC} -> ( x e. NN0 |-> ( F ` A ) ) e. PrimRec )",
    [
        ("n1", "nfmpt1", "", f"F/_ x {MA}"),
        ("n2", "nfel1", "n1", f"F/ x {MA} e. PrimRec"),
        ("n3", "nfv", "", "F/ x F e. PrimRec"),
        ("n4", "nfan", "n2 n3"),
        ("m1", "simpl", "", f"( {PHC} -> {MA} e. PrimRec )"),
        ("m2", "primrecf", "", f"( {MA} e. PrimRec -> {MA} : NN0 --> NN0 )"),
        ("m3", "syl", "m1 m2"),
        ("f1", "simpr", "", f"( {PHC} -> F e. PrimRec )"),
        ("f2", "primrecf", "", "( F e. PrimRec -> F : NN0 --> NN0 )"),
        ("f3", "syl", "f1 f2"),
        ("c1", "fco", "", f"( ( F : NN0 --> NN0 & {MA} : NN0 --> NN0 ) -> "
         f"{CO} : NN0 --> NN0 )"),
        ("c2", "syl2anc", "f3 m3 c1"),
        ("c3", "ffn", "", f"( {CO} : NN0 --> NN0 -> {CO} Fn NN0 )"),
        ("c4", "syl", "c2 c3"),
        ("d1", "nfcv", "", "F/_ x F"),
        ("d2", "nfco", "d1 n1"),
        ("d3", "dffn5f", "d2", f"( {CO} Fn NN0 <-> {CO} = ( x e. NN0 |-> "
         f"( {CO} ` x ) ) )"),
        ("d4", "sylib", "c4 d3"),
    ] + mval("v", PHC, PXC, MA, "A", "m3") + [
        ("v7", "adantr", "m3", f"( {PXC} -> {MA} : NN0 --> NN0 )"),
        ("v8", "fvco3", "", f"( ( {MA} : NN0 --> NN0 & x e. NN0 ) -> "
         f"( {CO} ` x ) = ( F ` ( {MA} ` x ) ) )"),
        ("v9", "syl2anc", "v7 vx v8"),
        ("v10", "fveq2d", "v", f"( {PXC} -> ( F ` ( {MA} ` x ) ) = "
         "( F ` A ) )"),
        ("v11", "eqtrd", "v9 v10"),
        ("w", "mpteq2da", "n4 v11", f"( {PHC} -> ( x e. NN0 |-> ( {CO} ` x ) )"
         " = ( x e. NN0 |-> ( F ` A ) ) )"),
        ("e", "eqtrd", "d4 w"),
        ("p", "primrecco", "", f"( ( F e. PrimRec & {MA} e. PrimRec ) -> "
         f"{CO} e. PrimRec )"),
        ("p2", "syl2anc", "f1 m1 p"),
        ("qed", "eqeltrrd", "e p2"),
    ],
    dv=["$d x F $."],
)

PG2 = f"( {MA} prPair {MB} )"
PHP = f"( {MA} e. PrimRec & {MB} e. PrimRec )"
PXP = f"( {PHP} & x e. NN0 )"
TP = f"( {MA} : NN0 --> NN0 & {MB} : NN0 --> NN0 )"
primrecmptpair = T(
    "primrecmptpair",
    "Pairing ~ primrecpair of primitive recursive functions given by "
    "mappings.",
    f"( {PHP} -> ( x e. NN0 |-> ( A NCPair B ) ) e. PrimRec )",
    [
        ("n1", "nfmpt1", "", f"F/_ x {MA}"),
        ("n2", "nfel1", "n1", f"F/ x {MA} e. PrimRec"),
        ("n5", "nfmpt1", "", f"F/_ x {MB}"),
        ("n6", "nfel1", "n5", f"F/ x {MB} e. PrimRec"),
        ("n4", "nfan", "n2 n6"),
        ("m1", "simpl", "", f"( {PHP} -> {MA} e. PrimRec )"),
        ("m2", "primrecf", "", f"( {MA} e. PrimRec -> {MA} : NN0 --> NN0 )"),
        ("m3", "syl", "m1 m2"),
        ("k1", "simpr", "", f"( {PHP} -> {MB} e. PrimRec )"),
        ("k2", "primrecf", "", f"( {MB} e. PrimRec -> {MB} : NN0 --> NN0 )"),
        ("k3", "syl", "k1 k2"),
        ("tp", "jca", "m3 k3"),
        ("c1", "prpairf", "", f"( {TP} -> {PG2} : NN0 --> NN0 )"),
        ("c2", "syl", "tp c1"),
        ("c3", "ffn", "", f"( {PG2} : NN0 --> NN0 -> {PG2} Fn NN0 )"),
        ("c4", "syl", "c2 c3"),
        ("d1", "nfcv", "", "F/_ x prPair"),
        ("d2", "nfov", "n1 d1 n5"),
        ("d3", "dffn5f", "d2", f"( {PG2} Fn NN0 <-> {PG2} = ( x e. NN0 |-> "
         f"( {PG2} ` x ) ) )"),
        ("d4", "sylib", "c4 d3"),
    ] + mval("v", PHP, PXP, MA, "A", "m3") + mval("u", PHP, PXP, MB, "B", "k3")
    + [
        ("v7", "adantr", "tp", f"( {PXP} -> {TP} )"),
        ("v8", "prpairfv2", "", f"( ( {TP} & x e. NN0 ) -> ( {PG2} ` x ) = "
         f"( ( {MA} ` x ) NCPair ( {MB} ` x ) ) )"),
        ("v9", "syl2anc", "v7 vx v8"),
        ("v10", "oveq12d", "v u", f"( {PXP} -> ( ( {MA} ` x ) NCPair "
         f"( {MB} ` x ) ) = ( A NCPair B ) )"),
        ("v11", "eqtrd", "v9 v10"),
        ("w", "mpteq2da", "n4 v11", f"( {PHP} -> ( x e. NN0 |-> ( {PG2} ` x ) )"
         " = ( x e. NN0 |-> ( A NCPair B ) ) )"),
        ("e", "eqtrd", "d4 w"),
        ("p", "primrecpair", "", f"( {PHP} -> {PG2} e. PrimRec )"),
        ("qed", "eqeltrrd", "e p"),
    ],
)


def csub(tag, v):
    return [
        (f"{tag}a", "sneq", "", f"( j = {v} -> {{ j }} = {{ {v} }} )"),
        (f"{tag}b", "xpeq2d", f"{tag}a", f"( j = {v} -> ( NN0 X. {{ j }} ) = "
         f"( NN0 X. {{ {v} }} ) )"),
        (tag, "eleq1d", f"{tag}b", f"( j = {v} -> ( ( NN0 X. {{ j }} ) e. "
         f"PrimRec <-> ( NN0 X. {{ {v} }} ) e. PrimRec ) )"),
    ]


MK = "( x e. NN0 |-> k )"
MS = f"( x e. NN0 |-> ( {SUC} ` k ) )"
MK1 = "( x e. NN0 |-> ( k + 1 ) )"
primrecconst = dict(T(
    "primrecconst",
    "A constant function on ` NN0 ` is primitive recursive.",
    "( K e. NN0 -> ( NN0 X. { K } ) e. PrimRec )",
    csub("h0", "0") + csub("h1", "k") + csub("h2", "( k + 1 )")
    + csub("h3", "K") + [
        ("b", "primrec0", ""),
        ("f0", "fconstmpt", "", f"( NN0 X. {{ k }} ) = {MK}"),
        ("f1", "eleq1i", "f0", f"( ( NN0 X. {{ k }} ) e. PrimRec <-> "
         f"{MK} e. PrimRec )"),
        ("f2", "biimpi", "f1"),
        ("s0", "primrecsuc", "", f"{SUC} e. PrimRec"),
        ("c0", "primrecmptco", "", f"( ( {MK} e. PrimRec & {SUC} e. PrimRec ) "
         f"-> {MS} e. PrimRec )"),
        ("c1", "mpan2", "s0 c0"),
        ("g1", "syl", "f2 c1"),
        ("v0", "oveq1", "", "( n = k -> ( n + 1 ) = ( k + 1 ) )"),
        ("v1", "eqid", "", f"{SUC} = {SUC}"),
        ("v2", "ovex", "", "( k + 1 ) e. _V"),
        ("v3", "fvmpt", "v0 v1 v2", f"( k e. NN0 -> ( {SUC} ` k ) = "
         "( k + 1 ) )"),
        ("v4", "mpteq2dv", "v3", f"( k e. NN0 -> {MS} = {MK1} )"),
        ("v5", "eleq1d", "v4", f"( k e. NN0 -> ( {MS} e. PrimRec <-> "
         f"{MK1} e. PrimRec ) )"),
        ("v6", "biimpd", "v5"),
        ("g3", "syl5", "g1 v6"),
        ("f3", "fconstmpt", "", f"( NN0 X. {{ ( k + 1 ) }} ) = {MK1}"),
        ("f4", "eleq1i", "f3", f"( ( NN0 X. {{ ( k + 1 ) }} ) e. PrimRec <-> "
         f"{MK1} e. PrimRec )"),
        ("f5", "biimpri", "f4"),
        ("st", "syl6", "g3 f5"),
        ("qed", "nn0ind", "h0 h1 h2 h3 b st"),
    ],
    dv=["$d j k n x $.", "$d j k x K $."],
), lean="Nat.Primrec.const", module="Mathlib.Computability.Primrec.Basic")



def hval(tag, ctx, h, body, N, src):
    """Steps ` ( ctx -> ( h ` N ) = body(N) ) ` for the mapping
    ` h = ( n e. NN0 |-> body(n) ) ` , from ` src ` : ` ( ctx -> N e. NN0 ) ` ."""
    bn, bN = body("n"), body(N)
    return [
        (f"{tag}a", "fveq2", "", f"( n = {N} -> ( NC1st ` n ) = "
         f"( NC1st ` {N} ) )"),
        (f"{tag}b", "fveq2", "", f"( n = {N} -> ( NC2nd ` n ) = "
         f"( NC2nd ` {N} ) )"),
        (f"{tag}c", "oveq12d", f"{tag}a {tag}b", f"( n = {N} -> {bn} = {bN} )"),
        (f"{tag}d", "eqid", "", f"{h} = {h}"),
        (f"{tag}e", "ovex", "", f"{bN} e. _V"),
        (f"{tag}f", "fvmpt", f"{tag}c {tag}d {tag}e", f"( {N} e. NN0 -> "
         f"( {h} ` {N} ) = {bN} )"),
        (tag, "syl", f"{src} {tag}f"),
    ]


def addb(n):
    return f"( ( NC1st ` {n} ) + ( NC2nd ` {n} ) )"


HA = f"( n e. NN0 |-> {addb('n')} )"
C22 = "( NC2nd o. NC2nd )"
G0 = f"( {SUC} o. {C22} )"
X4 = "( T. & a e. NN0 )"
X5 = "( T. & a e. NN0 & k e. NN0 )"
HK = f"( {HA} ` ( a NCPair k ) )"
ZA = f"( a NCPair ( k NCPair {HK} ) )"
AK1 = "( a + k )"


def comps(tag, ctx, a, b, src):
    """Steps ` tagf ` : first component, ` tags ` : second component,
    ` tag ` : the pair is in ` NN0 ` , from ` src ` : both in ` NN0 ` ."""
    p = f"( {a} NCPair {b} )"
    return [
        (f"{tag}0", "ncpaircl", "", f"( ( {a} e. NN0 & {b} e. NN0 ) -> {p} e. NN0 )"),
        (tag, "syl", f"{src} {tag}0"),
        (f"{tag}f0", "nc1stpair", "", f"( ( {a} e. NN0 & {b} e. NN0 ) -> "
         f"( NC1st ` {p} ) = {a} )"),
        (f"{tag}f", "syl", f"{src} {tag}f0"),
        (f"{tag}s0", "nc2ndpair", "", f"( ( {a} e. NN0 & {b} e. NN0 ) -> "
         f"( NC2nd ` {p} ) = {b} )"),
        (f"{tag}s", "syl", f"{src} {tag}s0"),
    ]


def primrecbase():
    """Steps ` i1 ` : ` ( _I |` NN0 ) : NN0 --> NN0 ` and ` g0 ` ,
    ` g0f ` : membership and typing of ` G0 ` ."""
    return [
        ("i0", "primrecid", ""),
        ("i0f", "primrecf", "", f"( {I} e. PrimRec -> {I} : NN0 --> NN0 )"),
        ("i1", "ax-mp", "i0 i0f"),
        ("q0", "primrec2nd", ""),
        ("q1", "primrecco", "", f"( ( NC2nd e. PrimRec & NC2nd e. PrimRec ) -> "
         f"{C22} e. PrimRec )"),
        ("q2", "mp2an", "q0 q0 q1"),
        ("q3", "primrecsuc", "", f"{SUC} e. PrimRec"),
        ("q4", "primrecco", "", f"( ( {SUC} e. PrimRec & {C22} e. PrimRec ) -> "
         f"{G0} e. PrimRec )"),
        ("g0", "mp2an", "q3 q2 q4"),
        ("g0a", "primrecf", "", f"( {G0} e. PrimRec -> {G0} : NN0 --> NN0 )"),
        ("g0f", "ax-mp", "g0 g0a"),
    ]


primrecadd = dict(T(
    "primrecadd",
    "Addition of the two components of a pair is primitive recursive:  it is "
    "the primitive recursion ~ df-prrec of the identity and the successor of "
    "the last argument.",
    f"{HA} e. PrimRec",
    primrecbase() + [
        ("u1", "a1i", "i1", f"( T. -> {I} : NN0 --> NN0 )"),
        ("u2", "a1i", "g0f", f"( T. -> {G0} : NN0 --> NN0 )"),
        ("h0", "eqid", "", f"{HA} = {HA}"),
        ("h1", "nc1stcl", "", "( n e. NN0 -> ( NC1st ` n ) e. NN0 )"),
        ("h2", "nc2ndcl", "", "( n e. NN0 -> ( NC2nd ` n ) e. NN0 )"),
        ("h3", "nn0addcl", "", f"( ( ( NC1st ` n ) e. NN0 & ( NC2nd ` n ) e. "
         f"NN0 ) -> {addb('n')} e. NN0 )"),
        ("h4", "syl2anc", "h1 h2 h3"),
        ("h5", "fmpti", "h0 h4", f"{HA} : NN0 --> NN0"),
        ("u3", "a1i", "h5", f"( T. -> {HA} : NN0 --> NN0 )"),
        # u4
        ("a0", "simpr", "", f"( {X4} -> a e. NN0 )"),
        ("z0", "0nn0", ""),
        ("z1", "a1i", "z0", f"( {X4} -> 0 e. NN0 )"),
        ("ab", "jca", "a0 z1"),
    ] + comps("p", X4, "a", "0", "ab") + hval(
        "v", X4, HA, addb, "( a NCPair 0 )", "p") + [
        ("w1", "oveq12d", "pf ps", f"( {X4} -> {addb('( a NCPair 0 )')} = "
         "( a + 0 ) )"),
        ("w2", "nn0cnd", "a0"),
        ("w3", "addrid", "", "( a e. CC -> ( a + 0 ) = a )"),
        ("w4", "syl", "w2 w3"),
        ("w5", "3eqtrd", "v w1 w4"),
        ("w6", "fvresi", "", f"( a e. NN0 -> ( {I} ` a ) = a )"),
        ("w7", "syl", "a0 w6"),
        ("u4", "eqtr4d", "w5 w7"),
        # u5
        ("b0", "simp2", "", f"( {X5} -> a e. NN0 )"),
        ("k0", "simp3", "", f"( {X5} -> k e. NN0 )"),
        ("k1a", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("k1", "syl", "k0 k1a"),
        ("ak1", "jca", "b0 k1"),
        ("ak0", "jca", "b0 k0"),
    ] + comps("r", X5, "a", "( k + 1 )", "ak1") + hval(
        "x", X5, HA, addb, "( a NCPair ( k + 1 ) )", "r") + [
        ("l1", "oveq12d", "rf rs", f"( {X5} -> {addb('( a NCPair ( k + 1 ) )')}"
         " = ( a + ( k + 1 ) ) )"),
        ("l2", "eqtrd", "x l1"),
    ] + comps("t", X5, "a", "k", "ak0") + hval(
        "y", X5, HA, addb, "( a NCPair k )", "t") + [
        ("m1", "oveq12d", "tf ts", f"( {X5} -> {addb('( a NCPair k )')} = "
         f"{AK1} )"),
        ("m2", "eqtrd", "y m1"),
        ("m3a", "nn0addcl", "", f"( ( a e. NN0 & k e. NN0 ) -> {AK1} e. NN0 )"),
        ("m3", "syl", "ak0 m3a"),
        ("m4", "eqeltrd", "m2 m3"),
        ("kh", "jca", "k0 m4"),
    ] + comps("o", X5, "k", HK, "kh") + [
        ("az", "jca", "b0 o"),
    ] + comps("zz", X5, "a", f"( k NCPair {HK} )", "az") + [
        ("c1", "nc2ndf", ""),
        ("c2", "fco", "", f"( ( NC2nd : NN0 --> NN0 & NC2nd : NN0 --> NN0 ) -> "
         f"{C22} : NN0 --> NN0 )"),
        ("c3", "mp2an", "c1 c1 c2"),
        ("c4", "a1i", "c3", f"( {X5} -> {C22} : NN0 --> NN0 )"),
        ("g1", "fvco3", "", f"( ( {C22} : NN0 --> NN0 & {ZA} e. NN0 ) -> "
         f"( {G0} ` {ZA} ) = ( {SUC} ` ( {C22} ` {ZA} ) ) )"),
        ("g2", "syl2anc", "c4 zz g1"),
        ("c5", "a1i", "c1", f"( {X5} -> NC2nd : NN0 --> NN0 )"),
        ("g3", "fvco3", "", f"( ( NC2nd : NN0 --> NN0 & {ZA} e. NN0 ) -> "
         f"( {C22} ` {ZA} ) = ( NC2nd ` ( NC2nd ` {ZA} ) ) )"),
        ("g4", "syl2anc", "c5 zz g3"),
        ("g5", "fveq2d", "zzs", f"( {X5} -> ( NC2nd ` ( NC2nd ` {ZA} ) ) = "
         f"( NC2nd ` ( k NCPair {HK} ) ) )"),
        ("g6", "3eqtrd", "g4 g5 os"),
        ("g7", "eqtrd", "g6 m2"),
        ("g8", "fveq2d", "g7", f"( {X5} -> ( {SUC} ` ( {C22} ` {ZA} ) ) = "
         f"( {SUC} ` {AK1} ) )"),
        ("s0", "oveq1", "", f"( n = {AK1} -> ( n + 1 ) = ( {AK1} + 1 ) )"),
        ("s1", "eqid", "", f"{SUC} = {SUC}"),
        ("s2", "ovex", "", f"( {AK1} + 1 ) e. _V"),
        ("s3", "fvmpt", "s0 s1 s2", f"( {AK1} e. NN0 -> ( {SUC} ` {AK1} ) = "
         f"( {AK1} + 1 ) )"),
        ("s4", "syl", "m3 s3"),
        ("g9", "3eqtrd", "g2 g8 s4"),
        ("n1", "nn0cnd", "b0"),
        ("n2", "nn0cnd", "k0"),
        ("n3", "1cnd", "", f"( {X5} -> 1 e. CC )"),
        ("n4", "addassd", "n1 n2 n3"),
        ("g10", "eqtrd", "g9 n4"),
        ("u5", "eqtr4d", "l2 g10"),
        ("uq", "prrecuniq", "u1 u2 u3 u4 u5"),
        ("e", "mptru", "uq"),
        ("m", "primrecrec", "", f"( ( {I} e. PrimRec & {G0} e. PrimRec ) -> "
         f"( {I} prRec {G0} ) e. PrimRec )"),
        ("m5", "mp2an", "i0 g0 m"),
        ("qed", "eqeltrri", "e m5"),
    ],
    dv=["$d a k n $."],
), lean="Nat.Primrec.add", module="Mathlib.Computability.Primrec.Basic")



def hv(tag, h, v, bv, bN, N, src, chain):
    """Steps ` ( ctx -> ( h ` N ) = bN ) ` for ` h = ( v e. NN0 |-> bv ) ` ;
    ` chain ` proves ` ( v = N -> bv = bN ) ` in its last step, ` exs `
    gives ` bN e. _V ` ."""
    return chain + [
        (f"{tag}d", "eqid", "", f"{h} = {h}"),
        (f"{tag}f", "fvmpt", f"{tag}c {tag}d {tag}e", f"( {N} e. NN0 -> "
         f"( {h} ` {N} ) = {bN} )"),
        (tag, "syl", f"{src} {tag}f"),
    ]


def predb(t):
    return f"if ( {t} = 0 , 0 , ( {t} - 1 ) )"


def predeq(tag, ph, x, y, e):
    """Steps ` ( ph -> predb(x) = predb(y) ) ` from ` e ` : ` ( ph -> x = y ) ` ."""
    return [
        (f"{tag}p", "eqeq1d", e, f"( {ph} -> ( {x} = 0 <-> {y} = 0 ) )"),
        (f"{tag}q", "oveq1d", e, f"( {ph} -> ( {x} - 1 ) = ( {y} - 1 ) )"),
        (tag, "ifbieq2d", f"{tag}p {tag}q", f"( {ph} -> {predb(x)} = "
         f"{predb(y)} )"),
    ]


def mulb(n):
    return f"( ( NC1st ` {n} ) x. ( NC2nd ` {n} ) )"


def mulchain(tag, N):
    return [
        (f"{tag}a", "fveq2", "", f"( n = {N} -> ( NC1st ` n ) = "
         f"( NC1st ` {N} ) )"),
        (f"{tag}b", "fveq2", "", f"( n = {N} -> ( NC2nd ` n ) = "
         f"( NC2nd ` {N} ) )"),
        (f"{tag}c", "oveq12d", f"{tag}a {tag}b", f"( n = {N} -> {mulb('n')} = "
         f"{mulb(N)} )"),
        (f"{tag}e", "ovex", "", f"{mulb(N)} e. _V"),
    ]


def addchain(tag, N):
    return [
        (f"{tag}a", "fveq2", "", f"( n = {N} -> ( NC1st ` n ) = "
         f"( NC1st ` {N} ) )"),
        (f"{tag}b", "fveq2", "", f"( n = {N} -> ( NC2nd ` n ) = "
         f"( NC2nd ` {N} ) )"),
        (f"{tag}c", "oveq12d", f"{tag}a {tag}b", f"( n = {N} -> {addb('n')} = "
         f"{addb(N)} )"),
        (f"{tag}e", "ovex", "", f"{addb(N)} e. _V"),
    ]


def predchain(tag, N, v="w"):
    a, b = f"( NC2nd ` {v} )", f"( NC2nd ` {N} )"
    return [
        (f"{tag}a", "fveq2", "", f"( {v} = {N} -> {a} = {b} )"),
    ] + predeq(f"{tag}c", f"{v} = {N}", a, b, f"{tag}a") + [
        (f"{tag}e0", "c0ex", ""),
        (f"{tag}e1", "ovex", "", f"( {b} - 1 ) e. _V"),
        (f"{tag}e", "ifex", f"{tag}e0 {tag}e1", f"{predb(b)} e. _V"),
    ]


HM = f"( n e. NN0 |-> {mulb('n')} )"
PG1 = f"( NC1st prPair {C22} )"
G1 = f"( {HA} o. {PG1} )"
HKM = f"( {HM} ` ( a NCPair k ) )"
ZM = f"( a NCPair ( k NCPair {HKM} ) )"
AMK = "( a x. k )"
primrecmul = dict(T(
    "primrecmul",
    "Multiplication of the two components of a pair is primitive "
    "recursive:  it is the primitive recursion ~ df-prrec of zero and the "
    "addition ~ primrecadd of the first and the last argument.",
    f"{HM} e. PrimRec",
    [
        ("q0", "primrec2nd", ""),
        ("q1", "primrecco", "", f"( ( NC2nd e. PrimRec & NC2nd e. PrimRec ) -> "
         f"{C22} e. PrimRec )"),
        ("q2", "mp2an", "q0 q0 q1"),
        ("p1", "primrec1st", ""),
        ("p2", "primrecpair", "", f"( ( NC1st e. PrimRec & {C22} e. PrimRec ) "
         f"-> {PG1} e. PrimRec )"),
        ("p3", "mp2an", "p1 q2 p2"),
        ("ad", "primrecadd", "", f"{HA} e. PrimRec"),
        ("g1", "primrecco", "", f"( ( {HA} e. PrimRec & {PG1} e. PrimRec ) -> "
         f"{G1} e. PrimRec )"),
        ("g0", "mp2an", "ad p3 g1"),
        ("g0a", "primrecf", "", f"( {G1} e. PrimRec -> {G1} : NN0 --> NN0 )"),
        ("g0f", "ax-mp", "g0 g0a"),
        ("z", "primrec0", ""),
        ("z0", "0nn0", ""),
        ("z1", "fconst6g", "", f"( 0 e. NN0 -> {ZERO} : NN0 --> NN0 )"),
        ("zf", "ax-mp", "z0 z1"),
        ("u1", "a1i", "zf", f"( T. -> {ZERO} : NN0 --> NN0 )"),
        ("u2", "a1i", "g0f", f"( T. -> {G1} : NN0 --> NN0 )"),
        ("h0", "eqid", "", f"{HM} = {HM}"),
        ("h1", "nc1stcl", "", "( n e. NN0 -> ( NC1st ` n ) e. NN0 )"),
        ("h2", "nc2ndcl", "", "( n e. NN0 -> ( NC2nd ` n ) e. NN0 )"),
        ("h3", "nn0mulcl", "", f"( ( ( NC1st ` n ) e. NN0 & ( NC2nd ` n ) e. "
         f"NN0 ) -> {mulb('n')} e. NN0 )"),
        ("h4", "syl2anc", "h1 h2 h3"),
        ("h5", "fmpti", "h0 h4", f"{HM} : NN0 --> NN0"),
        ("u3", "a1i", "h5", f"( T. -> {HM} : NN0 --> NN0 )"),
        ("a0", "simpr", "", f"( {X4} -> a e. NN0 )"),
        ("z2", "a1i", "z0", f"( {X4} -> 0 e. NN0 )"),
        ("ab", "jca", "a0 z2"),
    ] + comps("p", X4, "a", "0", "ab") + hv(
        "v", HM, "n", mulb("n"), mulb("( a NCPair 0 )"), "( a NCPair 0 )", "p",
        mulchain("v", "( a NCPair 0 )")) + [
        ("w1", "oveq12d", "pf ps", f"( {X4} -> {mulb('( a NCPair 0 )')} = "
         "( a x. 0 ) )"),
        ("w2", "nn0cnd", "a0"),
        ("w3", "mul01d", "w2"),
        ("w5", "3eqtrd", "v w1 w3"),
        ("w6c", "c0ex", ""),
        ("w6", "fvconst2", "w6c", f"( a e. NN0 -> ( {ZERO} ` a ) = 0 )"),
        ("w7", "syl", "a0 w6"),
        ("u4", "eqtr4d", "w5 w7"),
        ("b0", "simp2", "", f"( {X5} -> a e. NN0 )"),
        ("k0", "simp3", "", f"( {X5} -> k e. NN0 )"),
        ("k1a", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("k1", "syl", "k0 k1a"),
        ("ak1", "jca", "b0 k1"),
        ("ak0", "jca", "b0 k0"),
    ] + comps("r", X5, "a", "( k + 1 )", "ak1") + hv(
        "x", HM, "n", mulb("n"), mulb("( a NCPair ( k + 1 ) )"),
        "( a NCPair ( k + 1 ) )", "r",
        mulchain("x", "( a NCPair ( k + 1 ) )")) + [
        ("l1", "oveq12d", "rf rs", f"( {X5} -> {mulb('( a NCPair ( k + 1 ) )')}"
         " = ( a x. ( k + 1 ) ) )"),
        ("l2", "eqtrd", "x l1"),
    ] + comps("t", X5, "a", "k", "ak0") + hv(
        "y", HM, "n", mulb("n"), mulb("( a NCPair k )"), "( a NCPair k )", "t",
        mulchain("y", "( a NCPair k )")) + [
        ("m1", "oveq12d", "tf ts", f"( {X5} -> {mulb('( a NCPair k )')} = "
         f"{AMK} )"),
        ("m2", "eqtrd", "y m1"),
        ("m3a", "nn0mulcl", "", f"( ( a e. NN0 & k e. NN0 ) -> {AMK} e. NN0 )"),
        ("m3", "syl", "ak0 m3a"),
        ("m4", "eqeltrd", "m2 m3"),
        ("kh", "jca", "k0 m4"),
    ] + comps("o", X5, "k", HKM, "kh") + [
        ("az", "jca", "b0 o"),
    ] + comps("zz", X5, "a", f"( k NCPair {HKM} )", "az") + [
        ("c1", "nc2ndf", ""),
        ("c2", "fco", "", f"( ( NC2nd : NN0 --> NN0 & NC2nd : NN0 --> NN0 ) -> "
         f"{C22} : NN0 --> NN0 )"),
        ("c3", "mp2an", "c1 c1 c2"),
        ("c6", "nc1stf", ""),
        ("c7", "pm3.2i", "c6 c3"),
        ("c8", "prpairf", "", f"( ( NC1st : NN0 --> NN0 & {C22} : NN0 --> NN0 ) "
         f"-> {PG1} : NN0 --> NN0 )"),
        ("c9", "ax-mp", "c7 c8"),
        ("c10", "a1i", "c9", f"( {X5} -> {PG1} : NN0 --> NN0 )"),
        ("e1", "fvco3", "", f"( ( {PG1} : NN0 --> NN0 & {ZM} e. NN0 ) -> "
         f"( {G1} ` {ZM} ) = ( {HA} ` ( {PG1} ` {ZM} ) ) )"),
        ("e1b", "syl2anc", "c10 zz e1"),
        ("c11", "a1i", "c7", f"( {X5} -> ( NC1st : NN0 --> NN0 & "
         f"{C22} : NN0 --> NN0 ) )"),
        ("e2", "prpairfv2", "", f"( ( ( NC1st : NN0 --> NN0 & {C22} : NN0 --> "
         f"NN0 ) & {ZM} e. NN0 ) -> ( {PG1} ` {ZM} ) = ( ( NC1st ` {ZM} ) "
         f"NCPair ( {C22} ` {ZM} ) ) )"),
        ("e2b", "syl2anc", "c11 zz e2"),
        ("c5", "a1i", "c1", f"( {X5} -> NC2nd : NN0 --> NN0 )"),
        ("g3", "fvco3", "", f"( ( NC2nd : NN0 --> NN0 & {ZM} e. NN0 ) -> "
         f"( {C22} ` {ZM} ) = ( NC2nd ` ( NC2nd ` {ZM} ) ) )"),
        ("g4", "syl2anc", "c5 zz g3"),
        ("g5", "fveq2d", "zzs", f"( {X5} -> ( NC2nd ` ( NC2nd ` {ZM} ) ) = "
         f"( NC2nd ` ( k NCPair {HKM} ) ) )"),
        ("g6", "3eqtrd", "g4 g5 os"),
        ("g7", "eqtrd", "g6 m2"),
        ("e3", "oveq12d", "zzf g7", f"( {X5} -> ( ( NC1st ` {ZM} ) NCPair "
         f"( {C22} ` {ZM} ) ) = ( a NCPair {AMK} ) )"),
        ("e4", "eqtrd", "e2b e3"),
        ("e5", "fveq2d", "e4", f"( {X5} -> ( {HA} ` ( {PG1} ` {ZM} ) ) = "
         f"( {HA} ` ( a NCPair {AMK} ) ) )"),
        ("am", "jca", "b0 m3"),
    ] + comps("j", X5, "a", AMK, "am") + hv(
        "i", HA, "n", addb("n"), addb(f"( a NCPair {AMK} )"),
        f"( a NCPair {AMK} )", "j", addchain("i", f"( a NCPair {AMK} )")) + [
        ("e6", "oveq12d", "jf js", f"( {X5} -> {addb(f'( a NCPair {AMK} )')} = "
         f"( a + {AMK} ) )"),
        ("e7", "3eqtrd", "e1b e5 i"),
        ("e8", "eqtrd", "e7 e6"),
        ("n1", "nn0cnd", "b0"),
        ("n2", "nn0cnd", "k0"),
        ("n3", "1cnd", "", f"( {X5} -> 1 e. CC )"),
        ("n4", "adddid", "n1 n2 n3"),
        ("n5", "mulridd", "n1"),
        ("n6", "oveq2d", "n5", f"( {X5} -> ( {AMK} + ( a x. 1 ) ) = "
         f"( {AMK} + a ) )"),
        ("n7", "nn0cnd", "m3"),
        ("n8", "addcomd", "n7 n1"),
        ("n9", "3eqtrd", "n4 n6 n8"),
        ("n10", "eqtrd", "l2 n9"),
        ("u5", "eqtr4d", "n10 e8"),
        ("uq", "prrecuniq", "u1 u2 u3 u4 u5"),
        ("e", "mptru", "uq"),
        ("m", "primrecrec", "", f"( ( {ZERO} e. PrimRec & {G1} e. PrimRec ) -> "
         f"( {ZERO} prRec {G1} ) e. PrimRec )"),
        ("m5", "mp2an", "z g0 m"),
        ("qed", "eqeltrri", "e m5"),
    ],
    dv=["$d a k n $."],
), lean="Nat.Primrec.mul", module="Mathlib.Computability.Primrec.Basic")

prlempredcl = T(
    "prlempredcl",
    "Lemma for ~ primrecpred :  the predecessor of a nonnegative integer, "
    "with the predecessor of zero being zero, is a nonnegative integer.",
    f"( N e. NN0 -> {predb('N')} e. NN0 )",
    [
        ("a", "0nn0", ""),
        ("a1", "a1i", "a", "( ( N e. NN0 & N = 0 ) -> 0 e. NN0 )"),
        ("b1", "simpl", "", "( ( N e. NN0 & -. N = 0 ) -> N e. NN0 )"),
        ("b2", "simpr", "", "( ( N e. NN0 & -. N = 0 ) -> -. N = 0 )"),
        ("b3", "neqne", "", "( -. N = 0 -> N =/= 0 )"),
        ("b4", "syl", "b2 b3"),
        ("b5", "elnnne0", "", "( N e. NN <-> ( N e. NN0 & N =/= 0 ) )"),
        ("b6", "sylanbrc", "b1 b4 b5"),
        ("b7", "nnm1nn0", "", "( N e. NN -> ( N - 1 ) e. NN0 )"),
        ("b8", "syl", "b6 b7"),
        ("qed", "ifclda", "a1 b8"),
    ],
)

W2 = "( NC2nd ` w )"
HP = f"( w e. NN0 |-> {predb(W2)} )"
GP = "( NC1st o. NC2nd )"
PR = f"( {ZERO} prRec {GP} )"
HKP = f"( {HP} ` ( a NCPair k ) )"
ZP = f"( a NCPair ( k NCPair {HKP} ) )"
PRED = f"( n e. NN0 |-> {predb('n')} )"
M0N = "( n e. NN0 |-> ( 0 NCPair n ) )"
MPN = f"( n e. NN0 |-> ( {PR} ` ( 0 NCPair n ) ) )"
primrecpred = dict(T(
    "primrecpred",
    "The predecessor function is primitive recursive.",
    f"{PRED} e. PrimRec",
    [
        ("p1", "primrec1st", ""),
        ("q0", "primrec2nd", ""),
        ("g1", "primrecco", "", f"( ( NC1st e. PrimRec & NC2nd e. PrimRec ) -> "
         f"{GP} e. PrimRec )"),
        ("g0", "mp2an", "p1 q0 g1"),
        ("g0a", "primrecf", "", f"( {GP} e. PrimRec -> {GP} : NN0 --> NN0 )"),
        ("g0f", "ax-mp", "g0 g0a"),
        ("z", "primrec0", ""),
        ("z0", "0nn0", ""),
        ("z1", "fconst6g", "", f"( 0 e. NN0 -> {ZERO} : NN0 --> NN0 )"),
        ("zf", "ax-mp", "z0 z1"),
        ("u1", "a1i", "zf", f"( T. -> {ZERO} : NN0 --> NN0 )"),
        ("u2", "a1i", "g0f", f"( T. -> {GP} : NN0 --> NN0 )"),
        ("h0", "eqid", "", f"{HP} = {HP}"),
        ("h2", "nc2ndcl", "", f"( w e. NN0 -> {W2} e. NN0 )"),
        ("h3", "prlempredcl", "", f"( {W2} e. NN0 -> {predb(W2)} e. NN0 )"),
        ("h4", "syl", "h2 h3"),
        ("h5", "fmpti", "h0 h4", f"{HP} : NN0 --> NN0"),
        ("u3", "a1i", "h5", f"( T. -> {HP} : NN0 --> NN0 )"),
        ("a0", "simpr", "", f"( {X4} -> a e. NN0 )"),
        ("z2", "a1i", "z0", f"( {X4} -> 0 e. NN0 )"),
        ("ab", "jca", "a0 z2"),
    ] + comps("p", X4, "a", "0", "ab") + hv(
        "v", HP, "w", predb(W2), predb("( NC2nd ` ( a NCPair 0 ) )"),
        "( a NCPair 0 )", "p", predchain("v", "( a NCPair 0 )")) + predeq(
        "w1", X4, "( NC2nd ` ( a NCPair 0 ) )", "0", "ps") + [
        ("w2", "eqid", "", "0 = 0"),
        ("w3", "iftrue", "", f"( 0 = 0 -> {predb('0')} = 0 )"),
        ("w4", "ax-mp", "w2 w3"),
        ("w4a", "a1i", "w4", f"( {X4} -> {predb('0')} = 0 )"),
        ("w5", "3eqtrd", "v w1 w4a"),
        ("w6c", "c0ex", ""),
        ("w6", "fvconst2", "w6c", f"( a e. NN0 -> ( {ZERO} ` a ) = 0 )"),
        ("w7", "syl", "a0 w6"),
        ("u4", "eqtr4d", "w5 w7"),
        ("b0", "simp2", "", f"( {X5} -> a e. NN0 )"),
        ("k0", "simp3", "", f"( {X5} -> k e. NN0 )"),
        ("k1a", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("k1", "syl", "k0 k1a"),
        ("ak1", "jca", "b0 k1"),
        ("ak0", "jca", "b0 k0"),
    ] + comps("r", X5, "a", "( k + 1 )", "ak1") + hv(
        "x", HP, "w", predb(W2), predb("( NC2nd ` ( a NCPair ( k + 1 ) ) )"),
        "( a NCPair ( k + 1 ) )", "r",
        predchain("x", "( a NCPair ( k + 1 ) )")) + predeq(
        "l1", X5, "( NC2nd ` ( a NCPair ( k + 1 ) ) )", "( k + 1 )", "rs") + [
        ("l2", "nn0p1nn", "", "( k e. NN0 -> ( k + 1 ) e. NN )"),
        ("l3", "nnne0", "", "( ( k + 1 ) e. NN -> ( k + 1 ) =/= 0 )"),
        ("l4", "syl", "l2 l3"),
        ("l5", "neneqd", "l4"),
        ("l6", "iffalse", "", f"( -. ( k + 1 ) = 0 -> {predb('( k + 1 )')} = "
         "( ( k + 1 ) - 1 ) )"),
        ("l7", "syl", "l5 l6"),
        ("l8", "nn0cn", "", "( k e. NN0 -> k e. CC )"),
        ("l9", "pncan1", "", "( k e. CC -> ( ( k + 1 ) - 1 ) = k )"),
        ("l10", "syl", "l8 l9"),
        ("l11", "eqtrd", "l7 l10"),
        ("l12", "syl", "k0 l11"),
        ("l13", "3eqtrd", "x l1 l12"),
    ] + comps("t", X5, "a", "k", "ak0") + [
        ("m0", "a1i", "h5", f"( {X5} -> {HP} : NN0 --> NN0 )"),
        ("m1", "ffvelcdm", "", f"( ( {HP} : NN0 --> NN0 & ( a NCPair k ) e. NN0 )"
         f" -> {HKP} e. NN0 )"),
        ("m4", "syl2anc", "m0 t m1"),
        ("kh", "jca", "k0 m4"),
    ] + comps("o", X5, "k", HKP, "kh") + [
        ("az", "jca", "b0 o"),
    ] + comps("zz", X5, "a", f"( k NCPair {HKP} )", "az") + [
        ("c1", "nc2ndf", ""),
        ("c5", "a1i", "c1", f"( {X5} -> NC2nd : NN0 --> NN0 )"),
        ("g3", "fvco3", "", f"( ( NC2nd : NN0 --> NN0 & {ZP} e. NN0 ) -> "
         f"( {GP} ` {ZP} ) = ( NC1st ` ( NC2nd ` {ZP} ) ) )"),
        ("g4", "syl2anc", "c5 zz g3"),
        ("g5", "fveq2d", "zzs", f"( {X5} -> ( NC1st ` ( NC2nd ` {ZP} ) ) = "
         f"( NC1st ` ( k NCPair {HKP} ) ) )"),
        ("g6", "3eqtrd", "g4 g5 of"),
        ("u5", "eqtr4d", "l13 g6"),
        ("uq", "prrecuniq", "u1 u2 u3 u4 u5"),
        ("e", "mptru", "uq"),
        ("m", "primrecrec", "", f"( ( {ZERO} e. PrimRec & {GP} e. PrimRec ) -> "
         f"{PR} e. PrimRec )"),
        ("m5", "mp2an", "z g0 m"),
        ("f0", "fconstmpt", "", f"{ZERO} = ( n e. NN0 |-> 0 )"),
        ("f1", "eqeltrri", "f0 z"),
        ("f2", "mptresid", "", f"{I} = ( n e. NN0 |-> n )"),
        ("f3", "primrecid", ""),
        ("f4", "eqeltrri", "f2 f3"),
        ("f5", "primrecmptpair", "", f"( ( ( n e. NN0 |-> 0 ) e. PrimRec & "
         f"( n e. NN0 |-> n ) e. PrimRec ) -> {M0N} e. PrimRec )"),
        ("f6", "mp2an", "f1 f4 f5"),
        ("f7", "primrecmptco", "", f"( ( {M0N} e. PrimRec & {PR} e. PrimRec ) "
         f"-> {MPN} e. PrimRec )"),
        ("f8", "mp2an", "f6 m5 f7"),
        ("y0", "fveq1i", "e", f"( {PR} ` ( 0 NCPair n ) ) = "
         f"( {HP} ` ( 0 NCPair n ) )"),
        ("y1", "a1i", "y0", f"( n e. NN0 -> ( {PR} ` ( 0 NCPair n ) ) = "
         f"( {HP} ` ( 0 NCPair n ) ) )"),
        ("y2", "id", "", "( n e. NN0 -> n e. NN0 )"),
        ("y3", "jctil", "y2 z0", "( n e. NN0 -> ( 0 e. NN0 & n e. NN0 ) )"),
    ] + comps("s", "n e. NN0", "0", "n", "y3") + hv(
        "sv", HP, "w", predb(W2), predb("( NC2nd ` ( 0 NCPair n ) )"),
        "( 0 NCPair n )", "s", predchain("sv", "( 0 NCPair n )")) + predeq(
        "y4", "n e. NN0", "( NC2nd ` ( 0 NCPair n ) )", "n", "ss") + [
        ("y5", "3eqtrd", "y1 sv y4"),
        ("y6", "mpteq2ia", "y5", f"{MPN} = {PRED}"),
        ("qed", "eqeltrri", "y6 f8"),
    ],
    dv=["$d a k w $.", "$d n w $."],
), lean="Nat.Primrec.pred", module="Mathlib.Computability.Primrec.Basic")



def SB(x, y):
    return f"if ( {x} <_ {y} , 0 , ( {x} - {y} ) )"


ABK = "( A e. NN0 & B e. NN0 )"
prlemsubcl = T(
    "prlemsubcl",
    "Lemma for ~ primrecsub :  truncated subtraction of nonnegative "
    "integers is a nonnegative integer.",
    f"( {ABK} -> {SB('A', 'B')} e. NN0 )",
    [
        ("a", "0nn0", ""),
        ("a1", "a1i", "a", f"( ( {ABK} & A <_ B ) -> 0 e. NN0 )"),
        ("c0", "simpl", "", f"( ( {ABK} & -. A <_ B ) -> {ABK} )"),
        ("c1", "simpld", "c0"),
        ("c2", "simprd", "c0"),
        ("c3", "nn0red", "c1"),
        ("c4", "nn0red", "c2"),
        ("c5", "ltnled", "c4 c3", f"( ( {ABK} & -. A <_ B ) -> ( B < A <-> "
         "-. A <_ B ) )"),
        ("c6", "simpr", "", f"( ( {ABK} & -. A <_ B ) -> -. A <_ B )"),
        ("c7", "mpbird", "c6 c5"),
        ("c8", "ltled", "c4 c3 c7"),
        ("c9", "nn0sub", "", "( ( B e. NN0 & A e. NN0 ) -> ( B <_ A <-> "
         "( A - B ) e. NN0 ) )"),
        ("c10", "syl2anc", "c2 c1 c9"),
        ("c11", "mpbid", "c8 c10"),
        ("qed", "ifclda", "a1 c11"),
    ],
)

prlemsub0 = T(
    "prlemsub0",
    "Lemma for ~ primrecsub :  truncated subtraction of zero.",
    f"( A e. NN0 -> {SB('A', '0')} = A )",
    [
        ("a1", "iftrue", "", f"( A <_ 0 -> {SB('A', '0')} = 0 )"),
        ("a2", "adantl", "a1", f"( ( A e. NN0 & A <_ 0 ) -> {SB('A', '0')} = 0 )"),
        ("a3", "nn0le0eq0", "", "( A e. NN0 -> ( A <_ 0 <-> A = 0 ) )"),
        ("a4", "biimpa", "a3"),
        ("a5", "eqtr4d", "a2 a4"),
        ("b1", "iffalse", "", f"( -. A <_ 0 -> {SB('A', '0')} = ( A - 0 ) )"),
        ("b2", "adantl", "b1", f"( ( A e. NN0 & -. A <_ 0 ) -> {SB('A', '0')} = "
         "( A - 0 ) )"),
        ("b3", "nn0cn", "", "( A e. NN0 -> A e. CC )"),
        ("b4", "subid1", "", "( A e. CC -> ( A - 0 ) = A )"),
        ("b5", "syl", "b3 b4"),
        ("b6", "adantr", "b5", "( ( A e. NN0 & -. A <_ 0 ) -> ( A - 0 ) = A )"),
        ("b7", "eqtrd", "b2 b6"),
        ("qed", "pm2.61dan", "a5 b7"),
    ],
)

AKS = "( A e. NN0 & K e. NN0 )"
S1 = f"( {AKS} & A <_ K )"
S2 = f"( {AKS} & -. A <_ K )"
S2A = f"( {S2} & A <_ ( K + 1 ) )"
S2B = f"( {S2} & -. A <_ ( K + 1 ) )"
SK = SB("A", "K")
SK1 = SB("A", "( K + 1 )")
AK1S = "( A - ( K + 1 ) )"
prlemsubsuc = T(
    "prlemsubsuc",
    "Lemma for ~ primrecsub :  truncated subtraction of a successor is the "
    "predecessor of the truncated subtraction.",
    f"( {AKS} -> {predb(SK)} = {SK1} )",
    [
        ("r0", "simpl", "", f"( {AKS} -> A e. NN0 )"),
        ("r1", "simpr", "", f"( {AKS} -> K e. NN0 )"),
        ("r2", "nn0red", "r0"),
        ("r3", "nn0red", "r1"),
        ("r4a", "peano2nn0", "", "( K e. NN0 -> ( K + 1 ) e. NN0 )"),
        ("r4", "syl", "r1 r4a"),
        ("r5", "nn0red", "r4"),
        ("i1", "iftrue", "", f"( A <_ K -> {SK} = 0 )"),
        ("i2", "adantl", "i1", f"( {S1} -> {SK} = 0 )"),
    ] + predeq("i3", S1, SK, "0", "i2") + [
        ("z0", "eqid", "", "0 = 0"),
        ("z1", "iftrue", "", f"( 0 = 0 -> {predb('0')} = 0 )"),
        ("z2", "ax-mp", "z0 z1"),
        ("z3", "a1i", "z2", f"( {S1} -> {predb('0')} = 0 )"),
        ("i4", "eqtrd", "i3 z3"),
        ("j1", "adantr", "r2", f"( {S1} -> A e. RR )"),
        ("j2", "adantr", "r3", f"( {S1} -> K e. RR )"),
        ("j3", "adantr", "r5", f"( {S1} -> ( K + 1 ) e. RR )"),
        ("j4", "simpr", "", f"( {S1} -> A <_ K )"),
        ("j5", "lep1d", "j2", f"( {S1} -> K <_ ( K + 1 ) )"),
        ("j6", "letrd", "j1 j2 j3 j4 j5"),
        ("j7", "iftrue", "", f"( A <_ ( K + 1 ) -> {SK1} = 0 )"),
        ("j8", "syl", "j6 j7"),
        ("c1", "eqtr4d", "i4 j8"),
        ("k1", "iffalse", "", f"( -. A <_ K -> {SK} = ( A - K ) )"),
        ("k2", "adantl", "k1", f"( {S2} -> {SK} = ( A - K ) )"),
    ] + predeq("k3", S2, SK, "( A - K )", "k2") + [
        ("l1", "adantr", "r2", f"( {S2} -> A e. RR )"),
        ("l2", "adantr", "r3", f"( {S2} -> K e. RR )"),
        ("l3", "ltnled", "l2 l1", f"( {S2} -> ( K < A <-> -. A <_ K ) )"),
        ("l4", "simpr", "", f"( {S2} -> -. A <_ K )"),
        ("l5", "mpbird", "l4 l3"),
        ("l6", "posdifd", "l2 l1", f"( {S2} -> ( K < A <-> 0 < ( A - K ) ) )"),
        ("l7", "mpbid", "l5 l6"),
        ("l8", "gt0ne0d", "l7"),
        ("l9", "neneqd", "l8"),
        ("l10", "iffalse", "", f"( -. ( A - K ) = 0 -> {predb('( A - K )')} = "
         "( ( A - K ) - 1 ) )"),
        ("l11", "syl", "l9 l10"),
        ("l12", "recnd", "l1"),
        ("l13", "recnd", "l2"),
        ("l14", "1cnd", "", f"( {S2} -> 1 e. CC )"),
        ("l15", "subsub4d", "l12 l13 l14"),
        ("l16", "3eqtrd", "k3 l11 l15"),
        ("m1", "iftrue", "", f"( A <_ ( K + 1 ) -> {SK1} = 0 )"),
        ("m2", "adantl", "m1", f"( {S2A} -> {SK1} = 0 )"),
        ("m3", "simpr", "", f"( {S2A} -> A <_ ( K + 1 ) )"),
        ("m4", "nn0ltp1le", "", "( ( K e. NN0 & A e. NN0 ) -> ( K < A <-> "
         "( K + 1 ) <_ A ) )"),
        ("m5", "adantr", "r1", f"( {S2} -> K e. NN0 )"),
        ("m6", "adantr", "r0", f"( {S2} -> A e. NN0 )"),
        ("m7", "syl2anc", "m5 m6 m4"),
        ("m8", "mpbid", "l5 m7"),
        ("m9", "adantr", "m8", f"( {S2A} -> ( K + 1 ) <_ A )"),
        ("m10", "adantr", "l1", f"( {S2A} -> A e. RR )"),
        ("m11a", "adantr", "r5", f"( {S2} -> ( K + 1 ) e. RR )"),
        ("m11", "adantr", "m11a", f"( {S2A} -> ( K + 1 ) e. RR )"),
        ("m12", "letri3d", "m10 m11", f"( {S2A} -> ( A = ( K + 1 ) <-> "
         "( A <_ ( K + 1 ) & ( K + 1 ) <_ A ) ) )"),
        ("m13", "jca", "m3 m9"),
        ("m14", "mpbird", "m13 m12"),
        ("m15", "oveq1d", "m14", f"( {S2A} -> {AK1S} = ( ( K + 1 ) - "
         "( K + 1 ) ) )"),
        ("m16", "recnd", "m11"),
        ("m17", "subidd", "m16"),
        ("m18", "eqtrd", "m15 m17"),
        ("m19", "eqtr4d", "m2 m18"),
        ("n1", "iffalse", "", f"( -. A <_ ( K + 1 ) -> {SK1} = {AK1S} )"),
        ("n2", "adantl", "n1", f"( {S2B} -> {SK1} = {AK1S} )"),
        ("n3", "pm2.61dan", "m19 n2"),
        ("c2", "eqtr4d", "l16 n3"),
        ("qed", "pm2.61dan", "c1 c2"),
    ],
)


def sbw(v):
    return SB(f"( NC1st ` {v} )", f"( NC2nd ` {v} )")


def sbchain(tag, N, v="w"):
    a1, b1 = f"( NC1st ` {v} )", f"( NC2nd ` {v} )"
    a2, b2 = f"( NC1st ` {N} )", f"( NC2nd ` {N} )"
    h = f"{v} = {N}"
    return [
        (f"{tag}a", "fveq2", "", f"( {h} -> {a1} = {a2} )"),
        (f"{tag}b", "fveq2", "", f"( {h} -> {b1} = {b2} )"),
    ] + sbeq(f"{tag}c", h, a1, a2, b1, b2, f"{tag}a", f"{tag}b") + [
        (f"{tag}e0", "c0ex", ""),
        (f"{tag}e1", "ovex", "", f"( {a2} - {b2} ) e. _V"),
        (f"{tag}e", "ifex", f"{tag}e0 {tag}e1", f"{SB(a2, b2)} e. _V"),
    ]


def sbeq(tag, ph, x1, y1, x2, y2, e1, e2):
    return [
        (f"{tag}p", "breq12d", f"{e1} {e2}", f"( {ph} -> ( {x1} <_ {x2} <-> "
         f"{y1} <_ {y2} ) )"),
        (f"{tag}q", "oveq12d", f"{e1} {e2}", f"( {ph} -> ( {x1} - {x2} ) = "
         f"( {y1} - {y2} ) )"),
        (tag, "ifbieq2d", f"{tag}p {tag}q", f"( {ph} -> {SB(x1, x2)} = "
         f"{SB(y1, y2)} )"),
    ]


HS = f"( w e. NN0 |-> {sbw('w')} )"
GS = f"( {PRED} o. {C22} )"
HKS = f"( {HS} ` ( a NCPair k ) )"
ZS = f"( a NCPair ( k NCPair {HKS} ) )"
SUBM = f"( n e. NN0 |-> {sbw('n')} )"
primrecsub = dict(T(
    "primrecsub",
    "Truncated subtraction of the two components of a pair is primitive "
    "recursive:  it is the primitive recursion ~ df-prrec of the identity "
    "and the predecessor ~ primrecpred of the last argument.",
    f"{SUBM} e. PrimRec",
    [
        ("i0", "primrecid", ""),
        ("i0f", "primrecf", "", f"( {I} e. PrimRec -> {I} : NN0 --> NN0 )"),
        ("i1", "ax-mp", "i0 i0f"),
        ("q0", "primrec2nd", ""),
        ("q1", "primrecco", "", f"( ( NC2nd e. PrimRec & NC2nd e. PrimRec ) -> "
         f"{C22} e. PrimRec )"),
        ("q2", "mp2an", "q0 q0 q1"),
        ("q3", "primrecpred", "", f"{PRED} e. PrimRec"),
        ("q4", "primrecco", "", f"( ( {PRED} e. PrimRec & {C22} e. PrimRec ) -> "
         f"{GS} e. PrimRec )"),
        ("g0", "mp2an", "q3 q2 q4"),
        ("g0a", "primrecf", "", f"( {GS} e. PrimRec -> {GS} : NN0 --> NN0 )"),
        ("g0f", "ax-mp", "g0 g0a"),
        ("u1", "a1i", "i1", f"( T. -> {I} : NN0 --> NN0 )"),
        ("u2", "a1i", "g0f", f"( T. -> {GS} : NN0 --> NN0 )"),
        ("h0", "eqid", "", f"{HS} = {HS}"),
        ("h1", "nc1stcl", "", "( w e. NN0 -> ( NC1st ` w ) e. NN0 )"),
        ("h2", "nc2ndcl", "", "( w e. NN0 -> ( NC2nd ` w ) e. NN0 )"),
        ("h3", "prlemsubcl", "", f"( ( ( NC1st ` w ) e. NN0 & ( NC2nd ` w ) e. "
         f"NN0 ) -> {sbw('w')} e. NN0 )"),
        ("h4", "syl2anc", "h1 h2 h3"),
        ("h5", "fmpti", "h0 h4", f"{HS} : NN0 --> NN0"),
        ("u3", "a1i", "h5", f"( T. -> {HS} : NN0 --> NN0 )"),
        ("a0", "simpr", "", f"( {X4} -> a e. NN0 )"),
        ("z0", "0nn0", ""),
        ("z2", "a1i", "z0", f"( {X4} -> 0 e. NN0 )"),
        ("ab", "jca", "a0 z2"),
    ] + comps("p", X4, "a", "0", "ab") + hv(
        "v", HS, "w", sbw("w"), sbw("( a NCPair 0 )"), "( a NCPair 0 )", "p",
        sbchain("v", "( a NCPair 0 )")) + sbeq(
        "w1", X4, "( NC1st ` ( a NCPair 0 ) )", "a",
        "( NC2nd ` ( a NCPair 0 ) )", "0", "pf", "ps") + [
        ("w2", "prlemsub0", "", f"( a e. NN0 -> {SB('a', '0')} = a )"),
        ("w3", "syl", "a0 w2"),
        ("w5", "3eqtrd", "v w1 w3"),
        ("w6", "fvresi", "", f"( a e. NN0 -> ( {I} ` a ) = a )"),
        ("w7", "syl", "a0 w6"),
        ("u4", "eqtr4d", "w5 w7"),
        ("b0", "simp2", "", f"( {X5} -> a e. NN0 )"),
        ("k0", "simp3", "", f"( {X5} -> k e. NN0 )"),
        ("k1a", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("k1", "syl", "k0 k1a"),
        ("ak1", "jca", "b0 k1"),
        ("ak0", "jca", "b0 k0"),
    ] + comps("r", X5, "a", "( k + 1 )", "ak1") + hv(
        "x", HS, "w", sbw("w"), sbw("( a NCPair ( k + 1 ) )"),
        "( a NCPair ( k + 1 ) )", "r",
        sbchain("x", "( a NCPair ( k + 1 ) )")) + sbeq(
        "l1", X5, "( NC1st ` ( a NCPair ( k + 1 ) ) )", "a",
        "( NC2nd ` ( a NCPair ( k + 1 ) ) )", "( k + 1 )", "rf", "rs") + [
        ("l2", "eqtrd", "x l1"),
    ] + comps("t", X5, "a", "k", "ak0") + hv(
        "y", HS, "w", sbw("w"), sbw("( a NCPair k )"), "( a NCPair k )", "t",
        sbchain("y", "( a NCPair k )")) + sbeq(
        "m1", X5, "( NC1st ` ( a NCPair k ) )", "a",
        "( NC2nd ` ( a NCPair k ) )", "k", "tf", "ts") + [
        ("m2", "eqtrd", "y m1"),
        ("m0", "a1i", "h5", f"( {X5} -> {HS} : NN0 --> NN0 )"),
        ("m3", "ffvelcdm", "", f"( ( {HS} : NN0 --> NN0 & ( a NCPair k ) e. NN0 )"
         f" -> {HKS} e. NN0 )"),
        ("m4", "syl2anc", "m0 t m3"),
        ("kh", "jca", "k0 m4"),
    ] + comps("o", X5, "k", HKS, "kh") + [
        ("az", "jca", "b0 o"),
    ] + comps("zz", X5, "a", f"( k NCPair {HKS} )", "az") + [
        ("c1", "nc2ndf", ""),
        ("c2", "fco", "", f"( ( NC2nd : NN0 --> NN0 & NC2nd : NN0 --> NN0 ) -> "
         f"{C22} : NN0 --> NN0 )"),
        ("c3", "mp2an", "c1 c1 c2"),
        ("c4", "a1i", "c3", f"( {X5} -> {C22} : NN0 --> NN0 )"),
        ("g1", "fvco3", "", f"( ( {C22} : NN0 --> NN0 & {ZS} e. NN0 ) -> "
         f"( {GS} ` {ZS} ) = ( {PRED} ` ( {C22} ` {ZS} ) ) )"),
        ("g2", "syl2anc", "c4 zz g1"),
        ("c5", "a1i", "c1", f"( {X5} -> NC2nd : NN0 --> NN0 )"),
        ("g3", "fvco3", "", f"( ( NC2nd : NN0 --> NN0 & {ZS} e. NN0 ) -> "
         f"( {C22} ` {ZS} ) = ( NC2nd ` ( NC2nd ` {ZS} ) ) )"),
        ("g4", "syl2anc", "c5 zz g3"),
        ("g5", "fveq2d", "zzs", f"( {X5} -> ( NC2nd ` ( NC2nd ` {ZS} ) ) = "
         f"( NC2nd ` ( k NCPair {HKS} ) ) )"),
        ("g6", "3eqtrd", "g4 g5 os"),
        ("g8", "fveq2d", "g6", f"( {X5} -> ( {PRED} ` ( {C22} ` {ZS} ) ) = "
         f"( {PRED} ` {HKS} ) )"),
        ("s0", "id", "", f"( n = {HKS} -> n = {HKS} )"),
    ] + predeq("s1", f"n = {HKS}", "n", HKS, "s0") + [
        ("s2", "eqid", "", f"{PRED} = {PRED}"),
        ("s3a", "c0ex", ""),
        ("s3b", "ovex", "", f"( {HKS} - 1 ) e. _V"),
        ("s3", "ifex", "s3a s3b", f"{predb(HKS)} e. _V"),
        ("s4", "fvmpt", "s1 s2 s3", f"( {HKS} e. NN0 -> ( {PRED} ` {HKS} ) = "
         f"{predb(HKS)} )"),
        ("s5", "syl", "m4 s4"),
    ] + predeq("s6", X5, HKS, SB("a", "k"), "m2") + [
        ("s7", "prlemsubsuc", "", f"( ( a e. NN0 & k e. NN0 ) -> "
         f"{predb(SB('a', 'k'))} = {SB('a', '( k + 1 )')} )"),
        ("s8", "syl", "ak0 s7"),
        ("g9", "3eqtrd", "g2 g8 s5"),
        ("g10", "3eqtrd", "g9 s6 s8"),
        ("u5", "eqtr4d", "l2 g10"),
        ("uq", "prrecuniq", "u1 u2 u3 u4 u5"),
        ("e", "mptru", "uq"),
        ("m", "primrecrec", "", f"( ( {I} e. PrimRec & {GS} e. PrimRec ) -> "
         f"( {I} prRec {GS} ) e. PrimRec )"),
        ("m5", "mp2an", "i0 g0 m"),
        ("f1", "eqeltrri", "e m5"),
    ] + sbchain("cv", "n", "w") + [
        ("cvm", "cbvmptv", "cvc", f"{HS} = {SUBM}"),
        ("qed", "eqeltrri", "cvm f1"),
    ],
    dv=["$d a k n w $."],
), lean="Nat.Primrec.sub", module="Mathlib.Computability.Primrec.Basic")

ALL = [prlem0nn0, ncpairnn0b, prlemfvopab, prrecfvif, prrecfvpair,
       prlemseq0, prlemseqsuc, prlemiffv, prlemifpair, prlempmeldm,
       prlempm, prrecpm, prminpm, copm, prrecfv0, prrecfvsuc, prrecdm0,
       prrecdmsuc, prpairfdm, prpairpm, prlemfpm, partrecpm, partrecfun,
       partrecdmss, partrecfvcl, prpairf, prrecdmnn0, prrecf, primrecssmap,
       primrecf, primrecfvcl, prpairfv2, prrecuniq, primrecid,
       primrecmptco, primrecmptpair, primrecconst, primrecadd,
       primrecmul, prlempredcl, primrecpred,
       prlemsubcl, prlemsub0, prlemsubsuc, primrecsub]
