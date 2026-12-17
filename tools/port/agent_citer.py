"""Iteration of a primitive recursive step function, minimization of total
functions, and the bridge from machine models with a primitive recursive
step function to partial recursive functions."""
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
    dv = list(dv)
    if "u e. _V , v e. _V" in concl + str(hyps) and \
            not any(d.startswith("$d u v") for d in dv):
        dv.append("$d u v S $.")
    return dict(
        label=label, lean=None, text=text,
        hyps=[(n, "|- " + norm(h)) for n, h in hyps],
        concl="|- " + norm(concl), steps=out, dvlines=list(dv),
    )


def M(a, x="x"):
    """The mapping ` ( x e. NN0 |-> a ) ` ."""
    return f"( {x} e. NN0 |-> {a} )"


def PR(a, x="x"):
    return f"{M(a, x)} e. PrimRec"


MPO = "( u e. _V , v e. _V |-> ( S ` u ) )"


def SQ(a, s="S"):
    return f"seq 0 ( {MPO.replace('( S `', '( ' + s + ' `')} , ( NN0 X. {{ {a} }} ) )"


def IT(a, k, s="S"):
    """The ` k ` -fold iterate of ` s ` at ` a ` ."""
    return f"( {SQ(a, s)} ` {k} )"


def iteq(tag, ctx, a1, k1, a2, k2, ea, ek, s="S"):
    """Steps ` tag ` : ` ( ctx -> IT(a1, k1) = IT(a2, k2) ) ` from ` ea ` :
    ` ( ctx -> a1 = a2 ) ` (or None) and ` ek ` : ` ( ctx -> k1 = k2 ) `
    (or None)."""
    if ea is None:
        return [(tag, "fveq2d", ek, f"( {ctx} -> {IT(a1, k1, s)} = "
                 f"{IT(a2, k2, s)} )")]
    out = [
        (f"{tag}s", "sneqd", ea, f"( {ctx} -> {{ {a1} }} = {{ {a2} }} )"),
        (f"{tag}x", "xpeq2d", f"{tag}s", f"( {ctx} -> ( NN0 X. {{ {a1} }} ) = "
         f"( NN0 X. {{ {a2} }} ) )"),
        (f"{tag}q", "seqeq3d", f"{tag}x", f"( {ctx} -> {SQ(a1, s)} = "
         f"{SQ(a2, s)} )"),
    ]
    if ek is None:
        out.append((tag, "fveq1d", f"{tag}q", f"( {ctx} -> {IT(a1, k1, s)} = "
                    f"{IT(a2, k2, s)} )"))
    else:
        out.append((tag, "fveq12d", f"{tag}q {ek}", f"( {ctx} -> "
                    f"{IT(a1, k1, s)} = {IT(a2, k2, s)} )"))
    return out


priterlemov = T(
    "priterlemov",
    "Lemma for ~ pritervalsuc :  the operation of the sequence that iterates "
    "` S ` applies ` S ` to its first argument.",
    f"( ( X e. _V & Y e. _V ) -> ( X {MPO} Y ) = ( S ` X ) )",
    [
        ("a", "fveq2", "", "( u = w -> ( S ` u ) = ( S ` w ) )"),
        ("b", "eqidd", "", "( v = z -> ( S ` w ) = ( S ` w ) )"),
        ("c", "eqid", "", f"{MPO} = {MPO}"),
        ("d", "fvex", "", "( S ` w ) e. _V"),
        ("e", "ovmpo", "a b c d", f"( ( w e. _V & z e. _V ) -> "
         f"( w {MPO} z ) = ( S ` w ) )"),
        ("f1", "oveq1", "", f"( w = X -> ( w {MPO} z ) = ( X {MPO} z ) )"),
        ("f2", "fveq2", "", "( w = X -> ( S ` w ) = ( S ` X ) )"),
        ("f", "eqeq12d", "f1 f2", f"( w = X -> ( ( w {MPO} z ) = ( S ` w ) "
         f"<-> ( X {MPO} z ) = ( S ` X ) ) )"),
        ("g1", "oveq2", "", f"( z = Y -> ( X {MPO} z ) = ( X {MPO} Y ) )"),
        ("g", "eqeq1d", "g1", f"( z = Y -> ( ( X {MPO} z ) = ( S ` X ) "
         f"<-> ( X {MPO} Y ) = ( S ` X ) ) )"),
        ("qed", "vtocl2ga", "f g e"),
    ],
    dv=["$d u v w z S $.", "$d w z X $.", "$d w z Y $."],
)

FA = "( NN0 X. { A } )"
priterval0 = T(
    "priterval0",
    "The ` 0 ` -fold iterate of ` S ` at ` A ` is ` A ` .  The iterate is "
    "written as a sequence ~ df-seq whose operation applies ` S ` to the "
    "previous value.",
    f"( A e. V -> {IT('A', '0')} = A )",
    [
        ("z", "0z", ""),
        ("s", "seq1", "", f"( 0 e. ZZ -> {IT('A', '0')} = ( {FA} ` 0 ) )"),
        ("s2", "ax-mp", "z s"),
        ("n", "0nn0", ""),
        ("f", "fvconst2g", "", f"( ( A e. V & 0 e. NN0 ) -> ( {FA} ` 0 ) = A )"),
        ("f2", "mpan2", "n f"),
        ("qed", "eqtrid", "s2 f2"),
    ],
)

K1 = "( K + 1 )"
pritervalsuc = T(
    "pritervalsuc",
    "The ` ( K + 1 ) ` -fold iterate of ` S ` at ` A ` is ` S ` applied to "
    "the ` K ` -fold iterate, see ~ priterval0 .",
    f"( K e. NN0 -> {IT('A', K1)} = ( S ` {IT('A', 'K')} ) )",
    [
        ("u", "elnn0uz", "", "( K e. NN0 <-> K e. ( ZZ>= ` 0 ) )"),
        ("u2", "biimpi", "u"),
        ("s", "seqp1", "", f"( K e. ( ZZ>= ` 0 ) -> {IT('A', K1)} = "
         f"( {IT('A', 'K')} {MPO} ( {FA} ` {K1} ) ) )"),
        ("s2", "syl", "u2 s"),
        ("o1", "fvex", "", f"{IT('A', 'K')} e. _V"),
        ("o2", "fvex", "", f"( {FA} ` {K1} ) e. _V"),
        ("o3", "priterlemov", "", f"( ( {IT('A', 'K')} e. _V & "
         f"( {FA} ` {K1} ) e. _V ) -> ( {IT('A', 'K')} {MPO} ( {FA} ` {K1} ) )"
         f" = ( S ` {IT('A', 'K')} ) )"),
        ("o4", "mp2an", "o1 o2 o3"),
        ("qed", "eqtrdi", "s2 o4"),
    ],
)

PC = "( S : NN0 --> NN0 & A e. NN0 & K e. NN0 )"
pritercl = T(
    "pritercl",
    "The iterates of a function from ` NN0 ` to ` NN0 ` at a nonnegative "
    "integer are nonnegative integers.",
    f"( {PC} -> {IT('A', 'K')} e. NN0 )",
    [
        ("k", "simp3", "", f"( {PC} -> K e. NN0 )"),
        ("u", "elnn0uz", "", "( K e. NN0 <-> K e. ( ZZ>= ` 0 ) )"),
        ("h1", "sylib", "k u"),
        ("a1", "simpr", "", f"( ( {PC} & x e. ( 0 ... K ) ) -> "
         "x e. ( 0 ... K ) )"),
        ("a2", "elfznn0", "", "( x e. ( 0 ... K ) -> x e. NN0 )"),
        ("a3", "syl", "a1 a2"),
        ("a4", "simp2", "", f"( {PC} -> A e. NN0 )"),
        ("a5", "adantr", "a4", f"( ( {PC} & x e. ( 0 ... K ) ) -> A e. NN0 )"),
        ("a6", "fvconst2g", "", f"( ( A e. NN0 & x e. NN0 ) -> ( {FA} ` x ) "
         "= A )"),
        ("a7", "syl2anc", "a5 a3 a6"),
        ("h2", "eqeltrd", "a7 a5"),
        ("b1", "vex", "", "x e. _V"),
        ("b2", "vex", "", "y e. _V"),
        ("b3", "priterlemov", "", f"( ( x e. _V & y e. _V ) -> ( x {MPO} y ) "
         "= ( S ` x ) )"),
        ("b4", "mp2an", "b1 b2 b3"),
        ("c1", "simp1", "", f"( {PC} -> S : NN0 --> NN0 )"),
        ("c2", "ffvelcdm", "", "( ( S : NN0 --> NN0 & x e. NN0 ) -> "
         "( S ` x ) e. NN0 )"),
        ("c3", "sylan", "c1 c2", f"( ( {PC} & x e. NN0 ) -> ( S ` x ) e. NN0 )"),
        ("c4", "adantrr", "c3", f"( ( {PC} & ( x e. NN0 & y e. NN0 ) ) -> "
         "( S ` x ) e. NN0 )"),
        ("h3", "eqeltrid", "b4 c4"),
        ("qed", "seqcl", "h1 h2 h3"),
    ],
    dv=["$d u v x y S $.", "$d x y A $.", "$d x y K $."],
)

C1N, C2N = "( NC1st ` n )", "( NC2nd ` n )"
HM = M(IT(C1N, C2N), "n")
AK = "( A e. NN0 & K e. NN0 )"
PAK = "( A NCPair K )"
C1P, C2P = f"( NC1st ` {PAK} )", f"( NC2nd ` {PAK} )"
priterlemfv = T(
    "priterlemfv",
    "Lemma for ~ primreciter :  the value of the iteration function at a "
    "pair.",
    f"( {AK} -> ( {HM} ` {PAK} ) = {IT('A', 'K')} )",
    [
        ("p", "ncpaircl", "", f"( {AK} -> {PAK} e. NN0 )"),
        ("h1", "fveq2", "", f"( n = {PAK} -> {C1N} = {C1P} )"),
        ("h2", "fveq2", "", f"( n = {PAK} -> {C2N} = {C2P} )"),
    ] + iteq("h", f"n = {PAK}", C1N, C2N, C1P, C2P, "h1", "h2") + [
        ("b0", "eqid", "", f"{HM} = {HM}"),
        ("b1", "fvex", "", f"{IT(C1P, C2P)} e. _V"),
        ("b2", "a1i", "b1", f"( {AK} -> {IT(C1P, C2P)} e. _V )"),
        ("v", "fvmptd3", "b0 h p b2"),
        ("c1", "nc1stpair", "", f"( {AK} -> {C1P} = A )"),
        ("c2", "nc2ndpair", "", f"( {AK} -> {C2P} = K )"),
    ] + iteq("e", AK, C1P, C2P, "A", "K", "c1", "c2") + [
        ("qed", "eqtrd", "v e"),
    ],
    dv=["$d n u v $.", "$d n A $.", "$d n K $.", "$d n S $."],
)

C2X = "( NC2nd ` x )"
C22X = f"( NC2nd ` {C2X} )"
GX = f"( S ` {C22X} )"
GM = M(GX)
PH = "S e. PrimRec"
PA = f"( {PH} & a e. NN0 )"
XK = f"( {PH} & a e. NN0 & k e. NN0 )"
VK = f"( {HM} ` ( a NCPair k ) )"
WK = f"( k NCPair {VK} )"
ZK = f"( a NCPair {WK} )"
IDN = "( _I |` NN0 )"
primreciter = T(
    "primreciter",
    "Iteration of a primitive recursive function is primitive recursive:  "
    "the ` K ` -fold iterate of ` S ` at ` A ` , as a function of the Cantor "
    "pair of ` A ` and ` K ` .  By ~ primrecmptrec with the identity as the "
    "initial function and ` S ` applied to the previous value as the step.",
    f"( {PH} -> {HM} e. PrimRec )",
    [
        ("r1a", "primrecid", ""),
        ("r1", "a1i", "r1a", f"( {PH} -> {IDN} e. PrimRec )"),
        ("g0", "primrecmptid", "", PR("x")),
        ("g1", "primrecmpt2nd", "", f"( {PR('x')} -> {PR(C2X)} )"),
        ("g2", "ax-mp", "g0 g1"),
        ("g3", "primrecmpt2nd", "", f"( {PR(C2X)} -> {PR(C22X)} )"),
        ("g4", "ax-mp", "g2 g3"),
        ("g5", "primrecmptco", "", f"( ( {PR(C22X)} & {PH} ) -> {PR(GX)} )"),
        ("r2", "mpan", "g4 g5"),
        # typing
        ("t1", "primrecf", "", f"( {PH} -> S : NN0 --> NN0 )"),
        ("t1a", "adantr", "t1", f"( ( {PH} & n e. NN0 ) -> S : NN0 --> NN0 )"),
        ("t2", "simpr", "", f"( ( {PH} & n e. NN0 ) -> n e. NN0 )"),
        ("t3a", "nc1stcl", "", f"( n e. NN0 -> {C1N} e. NN0 )"),
        ("t3", "syl", "t2 t3a"),
        ("t4a", "nc2ndcl", "", f"( n e. NN0 -> {C2N} e. NN0 )"),
        ("t4", "syl", "t2 t4a"),
        ("t5", "pritercl", "", f"( ( S : NN0 --> NN0 & {C1N} e. NN0 & "
         f"{C2N} e. NN0 ) -> {IT(C1N, C2N)} e. NN0 )"),
        ("t6", "syl3anc", "t1a t3 t4 t5"),
        ("t7", "eqid", "", f"{HM} = {HM}"),
        ("r3", "fmptd", "t6 t7", f"( {PH} -> {HM} : NN0 --> NN0 )"),
        # base
        ("a0", "simpr", "", f"( {PA} -> a e. NN0 )"),
        ("z0", "0nn0", ""),
        ("z1", "a1i", "z0", f"( {PA} -> 0 e. NN0 )"),
        ("v0", "priterlemfv", "", f"( ( a e. NN0 & 0 e. NN0 ) -> "
         f"( {HM} ` ( a NCPair 0 ) ) = {IT('a', '0')} )"),
        ("v1", "syl2anc", "a0 z1 v0"),
        ("v2", "priterval0", "", f"( a e. NN0 -> {IT('a', '0')} = a )"),
        ("v3", "syl", "a0 v2"),
        ("v4", "eqtrd", "v1 v3"),
        ("v5", "fvresi", "", f"( a e. NN0 -> ( {IDN} ` a ) = a )"),
        ("v6", "syl", "a0 v5"),
        ("r4", "eqtr4d", "v4 v6"),
        # step
        ("x1", "simp1", "", f"( {XK} -> {PH} )"),
        ("x2", "simp2", "", f"( {XK} -> a e. NN0 )"),
        ("x3", "simp3", "", f"( {XK} -> k e. NN0 )"),
        ("k1a", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("k1", "syl", "x3 k1a"),
        ("l1a", "priterlemfv", "", f"( ( a e. NN0 & ( k + 1 ) e. NN0 ) -> "
         f"( {HM} ` ( a NCPair ( k + 1 ) ) ) = {IT('a', '( k + 1 )')} )"),
        ("l1", "syl2anc", "x2 k1 l1a"),
        ("l2a", "pritervalsuc", "", f"( k e. NN0 -> {IT('a', '( k + 1 )')} = "
         f"( S ` {IT('a', 'k')} ) )"),
        ("l2", "syl", "x3 l2a"),
        ("l3", "eqtrd", "l1 l2"),
        ("y1a", "priterlemfv", "", f"( ( a e. NN0 & k e. NN0 ) -> {VK} = "
         f"{IT('a', 'k')} )"),
        ("y1", "syl2anc", "x2 x3 y1a"),
        ("y2a", "syl", "x1 r3"),
        ("y2b", "ncpaircl", "", "( ( a e. NN0 & k e. NN0 ) -> ( a NCPair k ) "
         "e. NN0 )"),
        ("y2c", "syl2anc", "x2 x3 y2b"),
        ("y2d", "ffvelcdm", "", f"( ( {HM} : NN0 --> NN0 & ( a NCPair k ) e. "
         f"NN0 ) -> {VK} e. NN0 )"),
        ("y2", "syl2anc", "y2a y2c y2d"),
        ("y3a", "ncpaircl", "", f"( ( k e. NN0 & {VK} e. NN0 ) -> {WK} e. NN0 )"),
        ("y3", "syl2anc", "x3 y2 y3a"),
        ("y4a", "ncpaircl", "", f"( ( a e. NN0 & {WK} e. NN0 ) -> {ZK} e. NN0 )"),
        ("y4", "syl2anc", "x2 y3 y4a"),
        ("f1", "fveq2", "", f"( x = {ZK} -> {C2X} = ( NC2nd ` {ZK} ) )"),
        ("f2", "fveq2d", "f1", f"( x = {ZK} -> {C22X} = ( NC2nd ` ( NC2nd ` "
         f"{ZK} ) ) )"),
        ("f3", "fveq2d", "f2", f"( x = {ZK} -> {GX} = ( S ` ( NC2nd ` "
         f"( NC2nd ` {ZK} ) ) ) )"),
        ("f4", "eqid", "", f"{GM} = {GM}"),
        ("f5", "fvex", "", f"( S ` ( NC2nd ` ( NC2nd ` {ZK} ) ) ) e. _V"),
        ("f6", "a1i", "f5", f"( {XK} -> ( S ` ( NC2nd ` ( NC2nd ` {ZK} ) ) ) "
         "e. _V )"),
        ("f", "fvmptd3", "f4 f3 y4 f6"),
        ("z1a", "nc2ndpair", "", f"( ( a e. NN0 & {WK} e. NN0 ) -> "
         f"( NC2nd ` {ZK} ) = {WK} )"),
        ("zz1", "syl2anc", "x2 y3 z1a"),
        ("zz2", "fveq2d", "zz1", f"( {XK} -> ( NC2nd ` ( NC2nd ` {ZK} ) ) = "
         f"( NC2nd ` {WK} ) )"),
        ("z3a", "nc2ndpair", "", f"( ( k e. NN0 & {VK} e. NN0 ) -> "
         f"( NC2nd ` {WK} ) = {VK} )"),
        ("zz3", "syl2anc", "x3 y2 z3a"),
        ("zz4", "3eqtrd", "zz2 zz3 y1"),
        ("zz5", "fveq2d", "zz4", f"( {XK} -> ( S ` ( NC2nd ` ( NC2nd ` {ZK} ) ) )"
         f" = ( S ` {IT('a', 'k')} ) )"),
        ("g", "eqtrd", "f zz5"),
        ("r5", "eqtr4d", "l3 g"),
        ("qed", "primrecmptrec", "r1 r2 r3 r4 r5"),
    ],
    dv=["$d a k n x u v $.", "$d a k n x S $."],
)

CTX2 = "( ( A e. NN0 & K e. NN0 ) & n = ( A NCPair K ) )"


def proj(tag, ctx=CTX2, a="A", b="K"):
    """Steps ` tag1 ` : ` ( ctx -> ( NC1st ` n ) = a ) ` and ` tag2 ` for
    the second component, in the context ` ctx ` of ~ primrecmptsb2 ."""
    p = f"( {a} NCPair {b} )"
    return [
        (f"{tag}n", "simpr", "", f"( {ctx} -> n = {p} )"),
        (f"{tag}s", "simpl", "", f"( {ctx} -> ( {a} e. NN0 & {b} e. NN0 ) )"),
        (f"{tag}a", "fveq2d", f"{tag}n", f"( {ctx} -> {C1N} = ( NC1st ` {p} ) )"),
        (f"{tag}b", "nc1stpair", "", f"( ( {a} e. NN0 & {b} e. NN0 ) -> "
         f"( NC1st ` {p} ) = {a} )"),
        (f"{tag}c", "syl", f"{tag}s {tag}b"),
        (f"{tag}1", "eqtrd", f"{tag}a {tag}c"),
        (f"{tag}d", "fveq2d", f"{tag}n", f"( {ctx} -> {C2N} = ( NC2nd ` {p} ) )"),
        (f"{tag}e", "nc2ndpair", "", f"( ( {a} e. NN0 & {b} e. NN0 ) -> "
         f"( NC2nd ` {p} ) = {b} )"),
        (f"{tag}f", "syl", f"{tag}s {tag}e"),
        (f"{tag}2", "eqtrd", f"{tag}d {tag}f"),
    ]


MA, MK = M("A"), M("K")
PH3 = f"( {PH} & {MA} e. PrimRec & {MK} e. PrimRec )"
primrecmptiter = T(
    "primrecmptiter",
    "Substitution form of ~ primreciter :  the ` K ` -fold iterate of a "
    "primitive recursive function ` S ` at ` A ` , for ` A ` and ` K ` "
    "given by primitive recursive mappings, is primitive recursive.",
    f"( {PH3} -> {PR(IT('A', 'K'))} )",
    [
        ("a", "primreciter", "", f"( {PH} -> {HM} e. PrimRec )"),
    ] + proj("p") + iteq("e", CTX2, C1N, C2N, "A", "K", "p1", "p2") + [
        ("s", "primrecmptsb2", "e", f"( ( {HM} e. PrimRec & {MA} e. PrimRec & "
         f"{MK} e. PrimRec ) -> {PR(IT('A', 'K'))} )"),
        ("qed", "syl3an1", "a s"),
    ],
    dv=["$d n x u v $.", "$d n x S $.", "$d n A $.", "$d n K $."],
)

ITB = IT("A", "K")
PS = lambda x: f"{IT('A', '( ' + x + ' + K )')} = {IT(ITB, x)}"


def addeq(tag, v):
    """Steps ` tag ` : ` ( x = v -> ( PS(x) <-> PS(v) ) ) ` ."""
    return [
        (f"{tag}a", "oveq1", "", f"( x = {v} -> ( x + K ) = ( {v} + K ) )"),
    ] + iteq(f"{tag}b", f"x = {v}", "A", "( x + K )", "A", f"( {v} + K )",
             None, f"{tag}a") + [
        (f"{tag}c", "fveq2", "", f"( x = {v} -> {IT(ITB, 'x')} = "
         f"{IT(ITB, v)} )"),
        (tag, "eqeq12d", f"{tag}b {tag}c", f"( x = {v} -> ( {PS('x')} <-> "
         f"{PS(v)} ) )"),
    ]


YK = "( ( K e. NN0 & y e. NN0 ) & " + PS("y") + " )"
priteradd = T(
    "priteradd",
    "Iterating ` K ` times and then ` J ` times is iterating ` ( J + K ) ` "
    "times.",
    f"( ( J e. NN0 & K e. NN0 ) -> {PS('J')} )",
    addeq("h1", "0") + addeq("h2", "y") + addeq("h3", "( y + 1 )")
    + addeq("h4", "J") + [
        # base
        ("b1", "nn0cn", "", "( K e. NN0 -> K e. CC )"),
        ("b2", "addlid", "", "( K e. CC -> ( 0 + K ) = K )"),
        ("b3", "syl", "b1 b2"),
    ] + iteq("b4", "K e. NN0", "A", "( 0 + K )", "A", "K", None, "b3") + [
        ("b5", "fvex", "", f"{ITB} e. _V"),
        ("b6", "priterval0", "", f"( {ITB} e. _V -> {IT(ITB, '0')} = {ITB} )"),
        ("b7", "ax-mp", "b5 b6"),
        ("b8", "a1i", "b7", f"( K e. NN0 -> {IT(ITB, '0')} = {ITB} )"),
        ("b", "eqtr4d", "b4 b8"),
        # step
        ("s1", "simplr", "", f"( {YK} -> y e. NN0 )"),
        ("s2", "simpll", "", f"( {YK} -> K e. NN0 )"),
        ("s3", "simpr", "", f"( {YK} -> {PS('y')} )"),
        ("c1", "nn0cnd", "s1", f"( {YK} -> y e. CC )"),
        ("c2", "1cnd", "", f"( {YK} -> 1 e. CC )"),
        ("c3", "nn0cnd", "s2", f"( {YK} -> K e. CC )"),
        ("c4", "add32", "", "( ( y e. CC & 1 e. CC & K e. CC ) -> "
         "( ( y + 1 ) + K ) = ( ( y + K ) + 1 ) )"),
        ("c5", "syl3anc", "c1 c2 c3 c4"),
    ] + iteq("c6", YK, "A", "( ( y + 1 ) + K )", "A", "( ( y + K ) + 1 )",
             None, "c5") + [
        ("d1", "nn0addcl", "", "( ( y e. NN0 & K e. NN0 ) -> ( y + K ) e. NN0 )"),
        ("d2", "syl2anc", "s1 s2 d1"),
        ("d3", "pritervalsuc", "", f"( ( y + K ) e. NN0 -> "
         f"{IT('A', '( ( y + K ) + 1 )')} = ( S ` {IT('A', '( y + K )')} ) )"),
        ("d4", "syl", "d2 d3"),
        ("d5", "fveq2d", "s3", f"( {YK} -> ( S ` {IT('A', '( y + K )')} ) = "
         f"( S ` {IT(ITB, 'y')} ) )"),
        ("d6", "pritervalsuc", "", f"( y e. NN0 -> {IT(ITB, '( y + 1 )')} = "
         f"( S ` {IT(ITB, 'y')} ) )"),
        ("d7", "syl", "s1 d6"),
        ("d8", "eqtr4d", "d5 d7"),
        ("st", "3eqtrd", "c6 d4 d8"),
        ("i", "nn0indd", "h1 h2 h3 h4 b st"),
        ("qed", "ancoms", "i"),
    ],
    dv=["$d x y u v $.", "$d x y A $.", "$d x y J $.", "$d x y K $.",
        "$d x y S $."],
)

TOT = "H : NN0 --> NN0"
PM = "( prMin ` H )"


def ZE(x, n, h="H"):
    return f"( {h} ` ( {x} NCPair {n} ) ) = 0"


def NZ(x, n, h="H", m="m"):
    return f"A. {m} e. ( 0 ..^ {n} ) ( {h} ` ( {x} NCPair {m} ) ) =/= 0"


def NNs(x, n):
    return f"A. m e. ( 0 ..^ {n} ) ( H ` ( {x} NCPair m ) ) e. NN"


def RHS(x, n):
    return f"( ( {x} e. NN0 & {n} e. NN0 ) & ( {ZE(x, n)} & {NZ(x, n)} ) )"


OP = (f"{{ <. x , n >. | ( ( x e. NN0 & n e. NN0 ) & ( {ZE('x', 'n')} & "
      f"{NNs('x', 'n')} ) ) }}")
CX = "( x = X & n = N )"
QX = f"( {TOT} & ( X e. NN0 & N e. NN0 ) )"
QM = f"( {QX} & m e. ( 0 ..^ N ) )"
VXM = "( H ` ( X NCPair m ) )"
prminbr = T(
    "prminbr",
    "The minimization ~ df-prmin of a total function relates ` X ` to "
    "` N ` exactly when ` N ` is the least zero of ` H ` at the pairs of "
    "` X ` and nonnegative integers.",
    f"( {TOT} -> ( X {PM} N <-> {RHS('X', 'N')} ) )",
    [
        ("a1", "prlemfpm", "", f"( {TOT} -> H e. ( NN0 ^pm NN0 ) )"),
        ("a2", "prminval", "", f"( H e. ( NN0 ^pm NN0 ) -> {PM} = {OP} )"),
        ("a3", "syl", "a1 a2"),
        ("a4", "breqd", "a3", f"( {TOT} -> ( X {PM} N <-> X {OP} N ) )"),
        ("c1", "oveq12", "", f"( {CX} -> ( x NCPair n ) = ( X NCPair N ) )"),
        ("c2", "fveq2d", "c1", f"( {CX} -> ( H ` ( x NCPair n ) ) = "
         "( H ` ( X NCPair N ) ) )"),
        ("c3", "eqeq1d", "c2", f"( {CX} -> ( {ZE('x', 'n')} <-> "
         f"{ZE('X', 'N')} ) )"),
        ("c4", "simpr", "", f"( {CX} -> n = N )"),
        ("c5", "oveq2d", "c4", f"( {CX} -> ( 0 ..^ n ) = ( 0 ..^ N ) )"),
        ("c6", "simpl", "", f"( {CX} -> x = X )"),
        ("c7", "oveq1d", "c6", f"( {CX} -> ( x NCPair m ) = ( X NCPair m ) )"),
        ("c8", "fveq2d", "c7", f"( {CX} -> ( H ` ( x NCPair m ) ) = {VXM} )"),
        ("c9", "eleq1d", "c8", f"( {CX} -> ( ( H ` ( x NCPair m ) ) e. NN "
         f"<-> {VXM} e. NN ) )"),
        ("c10", "raleqbidv", "c5 c9", f"( {CX} -> ( {NNs('x', 'n')} <-> "
         f"{NNs('X', 'N')} ) )"),
        ("c", "anbi12d", "c3 c10"),
        ("b0", "eqid", "", f"{OP} = {OP}"),
        ("b", "brab2a", "c b0", f"( X {OP} N <-> ( ( X e. NN0 & N e. NN0 ) & "
         f"( {ZE('X', 'N')} & {NNs('X', 'N')} ) ) )"),
        ("a5", "bitrdi", "a4 b"),
        ("d1", "simplrl", "", f"( {QM} -> X e. NN0 )"),
        ("d2", "simpr", "", f"( {QM} -> m e. ( 0 ..^ N ) )"),
        ("d3a", "elfzonn0", "", "( m e. ( 0 ..^ N ) -> m e. NN0 )"),
        ("d3", "syl", "d2 d3a"),
        ("d4", "ncpaircl", "", "( ( X e. NN0 & m e. NN0 ) -> ( X NCPair m ) "
         "e. NN0 )"),
        ("d5", "syl2anc", "d1 d3 d4"),
        ("d6", "simpll", "", f"( {QM} -> {TOT} )"),
        ("d7", "ffvelcdm", "", f"( ( {TOT} & ( X NCPair m ) e. NN0 ) -> "
         f"{VXM} e. NN0 )"),
        ("d8", "syl2anc", "d6 d5 d7"),
        ("d9", "elnnne0", "", f"( {VXM} e. NN <-> ( {VXM} e. NN0 & "
         f"{VXM} =/= 0 ) )"),
        ("d10", "baib", "d9"),
        ("d11", "syl", "d8 d10"),
        ("d12", "ralbidva", "d11", f"( {QX} -> ( {NNs('X', 'N')} <-> "
         f"{NZ('X', 'N')} ) )"),
        ("d13", "anbi2d", "d12", f"( {QX} -> ( ( {ZE('X', 'N')} & "
         f"{NNs('X', 'N')} ) <-> ( {ZE('X', 'N')} & {NZ('X', 'N')} ) ) )"),
        ("d14", "pm5.32da", "d13"),
        ("qed", "bitrd", "a5 d14"),
    ],
    dv=["$d m n x H $.", "$d m n x X $.", "$d m n x N $."],
)

PC = f"( ( {TOT} & X e. NN0 & N e. NN0 ) & ( {ZE('X', 'N')} & {NZ('X', 'N')} ) )"
prminfv = T(
    "prminfv",
    "The value of the minimization ~ df-prmin of a total function at ` X ` "
    "is the least ` N ` at which it is zero at the pair of ` X ` and ` N ` .",
    f"( {PC} -> ( {PM} ` X ) = N )",
    [
        ("a", "simpl1", "", f"( {PC} -> {TOT} )"),
        ("b1", "simpl2", "", f"( {PC} -> X e. NN0 )"),
        ("b2", "simpl3", "", f"( {PC} -> N e. NN0 )"),
        ("b3", "jca", "b1 b2"),
        ("b4", "simpr", "", f"( {PC} -> ( {ZE('X', 'N')} & {NZ('X', 'N')} ) )"),
        ("b", "jca", "b3 b4"),
        ("c1", "prminbr", "", f"( {TOT} -> ( X {PM} N <-> {RHS('X', 'N')} ) )"),
        ("c2", "syl", "a c1"),
        ("c", "mpbird", "b c2"),
        ("f1", "prminfun", "", f"Fun {PM}"),
        ("f2", "funbrfv", "", f"( Fun {PM} -> ( X {PM} N -> ( {PM} ` X ) = N ) )"),
        ("f3", "ax-mp", "f1 f2"),
        ("qed", "syl", "c f3"),
    ],
    dv=["$d m H $.", "$d m X $.", "$d m N $."],
)

PMX = f"( {PM} ` X )"
EX = f"E. n e. NN0 {ZE('X', 'n')}"
RD = f"( X e. NN0 & {EX} )"
FD = f"( {TOT} & X e. dom {PM} )"
BD = f"( {TOT} & {RD} )"
S0 = f"{{ n e. NN0 | {ZE('X', 'n')} }}"
C1 = f"( ( {BD} & j e. {S0} ) & A. k e. {S0} j <_ k )"
C2 = f"( {C1} & m e. ( 0 ..^ j ) )"


def zeq(tag, v, w="n"):
    """Steps ` tag ` : ` ( w = v -> ( ZE(X, w) <-> ZE(X, v) ) ) ` ."""
    return [
        (f"{tag}1", "oveq2", "", f"( {w} = {v} -> ( X NCPair {w} ) = "
         f"( X NCPair {v} ) )"),
        (f"{tag}2", "fveq2d", f"{tag}1", f"( {w} = {v} -> ( H ` ( X NCPair "
         f"{w} ) ) = ( H ` ( X NCPair {v} ) ) )"),
        (tag, "eqeq1d", f"{tag}2", f"( {w} = {v} -> ( {ZE('X', w)} <-> "
         f"{ZE('X', v)} ) )"),
    ]


prmindmtot = T(
    "prmindmtot",
    "The minimization ~ df-prmin of a total function is defined at ` X ` "
    "exactly when the function is zero at the pair of ` X ` and some "
    "nonnegative integer.",
    f"( {TOT} -> ( X e. dom {PM} <-> {RD} ) )",
    [
        ("f1", "prminfun", "", f"Fun {PM}"),
        ("f2", "funfvbrb", "", f"( Fun {PM} -> ( X e. dom {PM} <-> "
         f"X {PM} {PMX} ) )"),
        ("f3", "ax-mp", "f1 f2"),
        ("f4", "prminbr", "", f"( {TOT} -> ( X {PM} {PMX} <-> "
         f"{RHS('X', PMX)} ) )"),
        ("f5", "bitrid", "f3 f4"),
        ("f6", "biimpa", "f5"),
        ("f7", "simpld", "f6"),
        ("f8", "simpld", "f7"),
        ("f9", "simprd", "f7"),
        ("f10", "simprd", "f6"),
        ("f11", "simpld", "f10"),
    ] + zeq("e", PMX) + [
        ("f12a", "rspcev", "e", f"( ( {PMX} e. NN0 & {ZE('X', PMX)} ) -> "
         f"{EX} )"),
        ("f12", "syl2anc", "f9 f11 f12a"),
        ("f13", "jca", "f8 f12"),
        ("fw", "ex", "f13"),
        # backward
        ("w1", "ssrab2", "", f"{S0} C_ NN0"),
        ("w2", "nn0uz", ""),
        ("w3", "sseqtri", "w1 w2"),
        ("w4", "rabn0", "", f"( {S0} =/= (/) <-> {EX} )"),
        ("w5", "simprr", "", f"( {BD} -> {EX} )"),
        ("w6", "sylibr", "w5 w4"),
        ("w7", "uzwo", "", f"( ( {S0} C_ ( ZZ>= ` 0 ) & {S0} =/= (/) ) -> "
         f"E. j e. {S0} A. k e. {S0} j <_ k )"),
        ("w8", "sylancr", "w3 w6 w7"),
    ] + zeq("jq", "j") + [
        ("j4", "elrab", "jq", f"( j e. {S0} <-> ( j e. NN0 & {ZE('X', 'j')} ) )"),
        ("j5", "simplr", "", f"( {C1} -> j e. {S0} )"),
        ("j6", "sylib", "j5 j4"),
        ("j7", "simpld", "j6"),
        ("j8", "simprd", "j6"),
    ] + zeq("mq", "m") + [
        ("m4", "elrab", "mq", f"( m e. {S0} <-> ( m e. NN0 & {ZE('X', 'm')} ) )"),
        ("m5", "biimpri", "m4"),
        ("m6", "ex", "m5"),
        ("m7", "simpr", "", f"( {C2} -> m e. ( 0 ..^ j ) )"),
        ("m8a", "elfzonn0", "", "( m e. ( 0 ..^ j ) -> m e. NN0 )"),
        ("m8", "syl", "m7 m8a"),
        ("m9", "syl", "m8 m6"),
        ("m10a", "breq2", "", "( k = m -> ( j <_ k <-> j <_ m ) )"),
        ("m10", "rspcv", "m10a", f"( m e. {S0} -> ( A. k e. {S0} j <_ k -> "
         "j <_ m ) )"),
        ("m11", "com12", "m10"),
        ("m12", "simplr", "", f"( {C2} -> A. k e. {S0} j <_ k )"),
        ("m13", "syl", "m12 m11"),
        ("m14", "syld", "m9 m13"),
        ("m15", "elfzolt2", "", "( m e. ( 0 ..^ j ) -> m < j )"),
        ("m16", "syl", "m7 m15"),
        ("m17", "nn0red", "m8"),
        ("m18", "adantr", "j7", f"( {C2} -> j e. NN0 )"),
        ("m19", "nn0red", "m18"),
        ("m20", "ltnled", "m17 m19"),
        ("m21", "mpbid", "m16 m20"),
        ("m22", "mtod", "m21 m14"),
        ("m23", "neqned", "m22"),
        ("m24", "ralrimiva", "m23", f"( {C1} -> {NZ('X', 'j')} )"),
        ("n1", "simplll", "", f"( {C1} -> {TOT} )"),
        ("n2a", "simpllr", "", f"( {C1} -> {RD} )"),
        ("n2", "simpld", "n2a"),
        ("n3", "jca", "n2 j7"),
        ("n4", "jca", "j8 m24"),
        ("n5", "jca", "n3 n4"),
        ("n6", "prminbr", "", f"( {TOT} -> ( X {PM} j <-> {RHS('X', 'j')} ) )"),
        ("n7", "syl", "n1 n6"),
        ("n8", "mpbird", "n5 n7"),
        ("n9", "breldmg", "", f"( ( X e. NN0 & j e. NN0 & X {PM} j ) -> "
         f"X e. dom {PM} )"),
        ("n10", "syl3anc", "n2 j7 n8 n9"),
        ("n11", "ex", "n10"),
        ("n12", "rexlimdva", "n11"),
        ("n13", "mpd", "w8 n12"),
        ("bw", "ex", "n13"),
        ("qed", "impbid", "fw bw"),
    ],
    dv=["$d j k m n $.", "$d j k m n H $.", "$d j k m n X $."],
)

prminpartrec = T(
    "prminpartrec",
    "The minimization ~ df-prmin of a primitive recursive function is "
    "partial recursive.",
    "( H e. PrimRec -> ( prMin ` H ) e. PartRec )",
    [
        ("a", "primrecpartrec", "", "( H e. PrimRec -> H e. PartRec )"),
        ("b", "partrecmin1", "", "( H e. PartRec -> ( prMin ` H ) e. PartRec )"),
        ("qed", "syl", "a b"),
    ],
)

PQ = "( P : NN0 --> NN0 & Q : NN0 --> NN0 )"
TP = "( prMin ` P )"
GP = f"( {IDN} prPair {TP} )"
CP = f"( Q o. {GP} )"
PMS = "( NN0 ^pm NN0 )"
DT = f"( dom {IDN} i^i dom {TP} )"
TX = f"( {TP} ` X )"
QXT = f"( Q ` ( X NCPair {TX} ) )"
VC = f"( {PQ} & X e. dom {TP} )"
prmincobr = T(
    "prmincobr",
    "The composition of ` Q ` with the pairing of the identity and the "
    "minimization ~ df-prmin of ` P ` relates ` X ` to ` Y ` exactly when "
    "the minimization is defined at ` X ` and ` Y ` is the value of ` Q ` "
    "at the pair of ` X ` and the least zero.",
    f"( {PQ} -> ( X {CP} Y <-> ( X e. dom {TP} & {QXT} = Y ) ) )",
    [
        ("g1a", "nn0ex", ""),
        ("g1b", "resiexg", "", f"( NN0 e. _V -> {IDN} e. _V )"),
        ("g1", "ax-mp", "g1a g1b"),
        ("g2", "prminex", "", f"{TP} e. _V"),
        ("g3", "prpairfn", "", f"( ( {IDN} e. _V & {TP} e. _V ) -> {GP} Fn {DT} )"),
        ("g4", "mp2an", "g1 g2 g3"),
        ("g5", "dmresi", "", f"dom {IDN} = NN0"),
        ("g6", "ineq1i", "g5", f"{DT} = ( NN0 i^i dom {TP} )"),
        ("g7", "prmindmss", "", f"dom {TP} C_ NN0"),
        ("g8", "sseqin2", "", f"( dom {TP} C_ NN0 <-> ( NN0 i^i dom {TP} ) = "
         f"dom {TP} )"),
        ("g9", "mpbi", "g7 g8"),
        ("g10", "eqtri", "g6 g9"),
        ("g11", "fneq2i", "g10", f"( {GP} Fn {DT} <-> {GP} Fn dom {TP} )"),
        ("g12", "mpbi", "g4 g11"),
        ("g13a", "fnfun", "", f"( {GP} Fn dom {TP} -> Fun {GP} )"),
        ("g13", "ax-mp", "g12 g13a"),
        ("g14a", "fndm", "", f"( {GP} Fn dom {TP} -> dom {GP} = dom {TP} )"),
        ("g14", "ax-mp", "g12 g14a"),
        ("q1", "simpr", "", f"( {PQ} -> Q : NN0 --> NN0 )"),
        ("q2", "ffun", "", "( Q : NN0 --> NN0 -> Fun Q )"),
        ("q3", "syl", "q1 q2"),
        ("q4", "funco", "", f"( ( Fun Q & Fun {GP} ) -> Fun {CP} )"),
        ("q5", "mpan2", "g13 q4"),
        ("q6", "syl", "q3 q5"),
        ("r1", "primrecid", ""),
        ("r2", "primrecf", "", f"( {IDN} e. PrimRec -> {IDN} : NN0 --> NN0 )"),
        ("r3", "ax-mp", "r1 r2"),
        ("r4", "prlemfpm", "", f"( {IDN} : NN0 --> NN0 -> {IDN} e. {PMS} )"),
        ("r5", "ax-mp", "r3 r4"),
        ("r6", "prminpm", "", f"{TP} e. {PMS}"),
        ("r7", "prpairpm", "", f"( ( {IDN} e. {PMS} & {TP} e. {PMS} ) -> "
         f"{GP} e. {PMS} )"),
        ("r8", "mp2an", "r5 r6 r7"),
        ("r9", "elpmi", "", f"( {GP} e. {PMS} -> ( {GP} : dom {GP} --> NN0 & "
         f"dom {GP} C_ NN0 ) )"),
        ("r10", "ax-mp", "r8 r9"),
        ("r11", "simpli", "r10"),
        ("r12a", "frn", "", f"( {GP} : dom {GP} --> NN0 -> ran {GP} C_ NN0 )"),
        ("r12", "ax-mp", "r11 r12a"),
        ("q7", "fdm", "", "( Q : NN0 --> NN0 -> dom Q = NN0 )"),
        ("q8", "syl", "q1 q7"),
        ("r13", "a1i", "r12", f"( {PQ} -> ran {GP} C_ NN0 )"),
        ("r14", "sseqtrrd", "r13 q8"),
        ("d1", "dmcosseq", "", f"( ran {GP} C_ dom Q -> dom {CP} = dom {GP} )"),
        ("d2", "syl", "r14 d1"),
        ("d3", "eqtrdi", "d2 g14"),
        ("e1", "funbrfv2b", "", f"( Fun {CP} -> ( X {CP} Y <-> ( X e. dom {CP} "
         f"& ( {CP} ` X ) = Y ) ) )"),
        ("e2", "syl", "q6 e1"),
        ("e3", "eleq2d", "d3", f"( {PQ} -> ( X e. dom {CP} <-> X e. dom {TP} ) )"),
        ("e4", "anbi1d", "e3", f"( {PQ} -> ( ( X e. dom {CP} & ( {CP} ` X ) = Y )"
         f" <-> ( X e. dom {TP} & ( {CP} ` X ) = Y ) ) )"),
        ("e5", "bitrd", "e2 e4"),
        ("v1", "simpr", "", f"( {VC} -> X e. dom {TP} )"),
        ("v2", "eleqtrrdi", "v1 g14", f"( {VC} -> X e. dom {GP} )"),
        ("v3", "fvco", "", f"( ( Fun {GP} & X e. dom {GP} ) -> ( {CP} ` X ) = "
         f"( Q ` ( {GP} ` X ) ) )"),
        ("v4", "sylancr", "g13 v2 v3"),
        ("v5", "eleqtrrdi", "v1 g10", f"( {VC} -> X e. {DT} )"),
        ("g15", "pm3.2i", "g1 g2"),
        ("v6", "prpairfv", "", f"( ( ( {IDN} e. _V & {TP} e. _V ) & X e. {DT} ) "
         f"-> ( {GP} ` X ) = ( ( {IDN} ` X ) NCPair {TX} ) )"),
        ("v7", "sylancr", "g15 v5 v6"),
        ("v8", "sselid", "g7 v1", f"( {VC} -> X e. NN0 )"),
        ("v9", "fvresi", "", f"( X e. NN0 -> ( {IDN} ` X ) = X )"),
        ("v10", "syl", "v8 v9"),
        ("v11", "oveq1d", "v10", f"( {VC} -> ( ( {IDN} ` X ) NCPair {TX} ) = "
         f"( X NCPair {TX} ) )"),
        ("v12", "eqtrd", "v7 v11"),
        ("v13", "fveq2d", "v12", f"( {VC} -> ( Q ` ( {GP} ` X ) ) = {QXT} )"),
        ("v14", "eqtrd", "v4 v13"),
        ("v15", "eqeq1d", "v14", f"( {VC} -> ( ( {CP} ` X ) = Y <-> {QXT} = Y ) )"),
        ("e6", "pm5.32da", "v15"),
        ("qed", "bitrd", "e5 e6"),
    ],
)


def RH(x, n, h, m):
    return (f"( ( {x} e. NN0 & {n} e. NN0 ) & ( {ZE(x, n, h)} & "
            f"{NZ(x, n, h, m)} ) )")


def CONJ(k):
    return (f"( {ZE('n', k, 'P')} & {NZ('n', k, 'P', 'j')} & "
            f"m = ( Q ` ( n NCPair {k} ) ) )")


RO = f"( ( n e. NN0 & m e. NN0 ) & E. k e. NN0 {CONJ('k')} )"
OPR = f"{{ <. n , m >. | {RO} }}"
TN = f"( {TP} ` n )"
QN = f"( Q ` ( n NCPair {TN} ) )"
LD = f"( n e. dom {TP} & {QN} = m )"
FW = f"( {PQ} & {LD} )"
BW = f"( {PQ} & ( n e. NN0 & m e. NN0 ) )"
K3 = f"( ( {BW} & k e. NN0 ) & {CONJ('k')} )"
COEQ = [
        ("a1", "prmincobr", "", f"( {PQ} -> ( n {CP} m <-> {LD} ) )"),
        ("u1", "simprl", "", f"( {FW} -> n e. dom {TP} )"),
        ("u2a", "prminfun", "", f"Fun {TP}"),
        ("u2b", "funfvbrb", "", f"( Fun {TP} -> ( n e. dom {TP} <-> "
         f"n {TP} {TN} ) )"),
        ("u2c", "ax-mp", "u2a u2b"),
        ("u2", "sylib", "u1 u2c"),
        ("u3a", "simpll", "", f"( {FW} -> P : NN0 --> NN0 )"),
        ("u3b", "prminbr", "", f"( P : NN0 --> NN0 -> ( n {TP} {TN} <-> "
         f"{RH('n', TN, 'P', 'j')} ) )"),
        ("u3", "syl", "u3a u3b"),
        ("u4", "mpbid", "u2 u3"),
        ("u5", "simpld", "u4"),
        ("u6", "simpld", "u5"),
        ("u7", "simprd", "u5"),
        ("u8", "simprd", "u4"),
        ("u9", "simpld", "u8"),
        ("u10", "simprd", "u8"),
        ("u11", "simprr", "", f"( {FW} -> {QN} = m )"),
        ("u12", "eqcomd", "u11"),
        ("u13", "ncpaircl", "", f"( ( n e. NN0 & {TN} e. NN0 ) -> "
         f"( n NCPair {TN} ) e. NN0 )"),
        ("u14", "syl2anc", "u6 u7 u13"),
        ("u15", "simplr", "", f"( {FW} -> Q : NN0 --> NN0 )"),
        ("u16", "ffvelcdm", "", f"( ( Q : NN0 --> NN0 & ( n NCPair {TN} ) e. "
         f"NN0 ) -> {QN} e. NN0 )"),
        ("u17", "syl2anc", "u15 u14 u16"),
        ("u18", "eqeltrrd", "u11 u17"),
        ("u19", "jca", "u6 u18"),
        ("kq1", "oveq2", "", f"( k = {TN} -> ( n NCPair k ) = ( n NCPair {TN} ) )"),
        ("kq2", "fveq2d", "kq1", f"( k = {TN} -> ( P ` ( n NCPair k ) ) = "
         f"( P ` ( n NCPair {TN} ) ) )"),
        ("kq3", "eqeq1d", "kq2", f"( k = {TN} -> ( {ZE('n', 'k', 'P')} <-> "
         f"{ZE('n', TN, 'P')} ) )"),
        ("kq4", "oveq2", "", f"( k = {TN} -> ( 0 ..^ k ) = ( 0 ..^ {TN} ) )"),
        ("kq5", "raleqdv", "kq4", f"( k = {TN} -> ( {NZ('n', 'k', 'P', 'j')} "
         f"<-> {NZ('n', TN, 'P', 'j')} ) )"),
        ("kq6", "fveq2d", "kq1", f"( k = {TN} -> ( Q ` ( n NCPair k ) ) = {QN} )"),
        ("kq7", "eqeq2d", "kq6", f"( k = {TN} -> ( m = ( Q ` ( n NCPair k ) ) "
         f"<-> m = {QN} ) )"),
        ("kq", "3anbi123d", "kq3 kq5 kq7"),
        ("u20", "3jca", "u9 u10 u12"),
        ("u21", "rspcev", "kq", f"( ( {TN} e. NN0 & {CONJ(TN)} ) -> "
         f"E. k e. NN0 {CONJ('k')} )"),
        ("u22", "syl2anc", "u7 u20 u21"),
        ("u23", "jca", "u19 u22"),
        ("fw", "ex", "u23"),
        ("w1", "simpr", "", f"( {BW} -> ( n e. NN0 & m e. NN0 ) )"),
        ("w2", "simpld", "w1"),
        ("w3", "ad2antrr", "w2", f"( {K3} -> n e. NN0 )"),
        ("w4", "simplr", "", f"( {K3} -> k e. NN0 )"),
        ("w5", "simpr", "", f"( {K3} -> {CONJ('k')} )"),
        ("w6", "simp1d", "w5"),
        ("w7", "simp2d", "w5"),
        ("w8", "simp3d", "w5"),
        ("w9", "jca", "w3 w4"),
        ("w10", "jca", "w6 w7"),
        ("w11", "jca", "w9 w10"),
        ("w12", "simplll", "", f"( {K3} -> {PQ} )"),
        ("w13", "simpld", "w12"),
        ("w14", "prminbr", "", f"( P : NN0 --> NN0 -> ( n {TP} k <-> "
         f"{RH('n', 'k', 'P', 'j')} ) )"),
        ("w15", "syl", "w13 w14"),
        ("w16", "mpbird", "w11 w15"),
        ("w17", "breldmg", "", f"( ( n e. NN0 & k e. NN0 & n {TP} k ) -> "
         f"n e. dom {TP} )"),
        ("w18", "syl3anc", "w3 w4 w16 w17"),
        ("w19", "funbrfv", "", f"( Fun {TP} -> ( n {TP} k -> {TN} = k ) )"),
        ("w20", "ax-mp", "u2a w19"),
        ("w21", "syl", "w16 w20"),
        ("w22", "oveq2d", "w21", f"( {K3} -> ( n NCPair {TN} ) = ( n NCPair k ) )"),
        ("w23", "fveq2d", "w22", f"( {K3} -> {QN} = ( Q ` ( n NCPair k ) ) )"),
        ("w24", "eqtr4d", "w23 w8"),
        ("w25", "jca", "w18 w24"),
        ("w26", "ex", "w25"),
        ("w27", "rexlimdva", "w26"),
        ("w29", "impr", "w27"),
        ("bw", "ex", "w29"),
        ("b1", "impbid", "fw bw"),
        ("b2", "bitrd", "a1 b1"),
]


def ab(t):
    """Renames the free ` n ` and ` m ` to ` a ` and ` b ` ."""
    return " ".join({"n": "a", "m": "b"}.get(w, w) for w in norm(t).split())


def abSteps(steps):
    return [(st[0], st[1], st[2]) + ((ab(st[3]),) if len(st) > 3 else ())
            for st in steps]


CB = "( n = a & m = b )"
EXK = f"E. k e. NN0 {CONJ('k')}"
prmincoeq = T(
    "prmincoeq",
    "The composition of ` Q ` with the pairing of the identity and the "
    "minimization ~ df-prmin of ` P ` , for total ` P ` and ` Q ` :  it "
    "relates ` n ` to the value of ` Q ` at the pair of ` n ` and the least "
    "zero of ` P ` at the pairs of ` n ` .",
    f"( {PQ} -> {CP} = {OPR} )",
    abSteps(COEQ) + [
        ("s1", "simpl", "", f"( {CB} -> n = a )"),
        ("s2", "oveq1d", "s1", f"( {CB} -> ( n NCPair k ) = ( a NCPair k ) )"),
        ("s3", "fveq2d", "s2", f"( {CB} -> ( P ` ( n NCPair k ) ) = "
         "( P ` ( a NCPair k ) ) )"),
        ("s4", "eqeq1d", "s3", f"( {CB} -> ( {ZE('n', 'k', 'P')} <-> "
         f"{ZE('a', 'k', 'P')} ) )"),
        ("s5", "oveq1d", "s1", f"( {CB} -> ( n NCPair j ) = ( a NCPair j ) )"),
        ("s6", "fveq2d", "s5", f"( {CB} -> ( P ` ( n NCPair j ) ) = "
         "( P ` ( a NCPair j ) ) )"),
        ("s7", "neeq1d", "s6", f"( {CB} -> ( ( P ` ( n NCPair j ) ) =/= 0 <-> "
         "( P ` ( a NCPair j ) ) =/= 0 ) )"),
        ("s8", "ralbidv", "s7", f"( {CB} -> ( {NZ('n', 'k', 'P', 'j')} <-> "
         f"{NZ('a', 'k', 'P', 'j')} ) )"),
        ("s9", "simpr", "", f"( {CB} -> m = b )"),
        ("s10", "fveq2d", "s2", f"( {CB} -> ( Q ` ( n NCPair k ) ) = "
         "( Q ` ( a NCPair k ) ) )"),
        ("s11", "eqeq12d", "s9 s10"),
        ("s12", "3anbi123d", "s4 s8 s11"),
        ("s13", "rexbidv", "s12", f"( {CB} -> ( {EXK} <-> {ab(EXK)} ) )"),
        ("o0", "eqid", "", f"{OPR} = {OPR}"),
        ("o3", "brab2a", "s13 o0", f"( a {OPR} b <-> {ab(RO)} )"),
        ("b3", "bitr4di", "b2 o3"),
        ("r1", "relco", "", f"Rel {CP}"),
        ("r2", "a1i", "r1", f"( {PQ} -> Rel {CP} )"),
        ("r3", "relopab", "", f"Rel {OPR}"),
        ("r4", "a1i", "r3", f"( {PQ} -> Rel {OPR} )"),
        ("qed", "eqbrrdv", "r2 r4 b3"),
    ],
    dv=["$d a b j k m n $.", "$d a b j k m n P $.", "$d a b j k m n Q $."],
)

PQR = "( P e. PrimRec & Q e. PrimRec )"
prmincopartrec = T(
    "prmincopartrec",
    "For primitive recursive ` P ` and ` Q ` , the partial function that "
    "maps ` n ` to the value of ` Q ` at the pair of ` n ` and the least "
    "zero of ` P ` at the pairs of ` n ` is partial recursive.",
    f"( {PQR} -> {OPR} e. PartRec )",
    [
        ("a1", "primrecf", "", "( P e. PrimRec -> P : NN0 --> NN0 )"),
        ("a2", "primrecf", "", "( Q e. PrimRec -> Q : NN0 --> NN0 )"),
        ("a3", "anim12i", "a1 a2", f"( {PQR} -> {PQ} )"),
        ("a4", "prmincoeq", "", f"( {PQ} -> {CP} = {OPR} )"),
        ("a5", "syl", "a3 a4"),
        ("b1", "primrecpartrec", "", "( Q e. PrimRec -> Q e. PartRec )"),
        ("b2", "primrecid", ""),
        ("b3", "primrecpartrec", "", f"( {IDN} e. PrimRec -> {IDN} e. PartRec )"),
        ("b4", "ax-mp", "b2 b3"),
        ("b5", "prminpartrec", "", f"( P e. PrimRec -> {TP} e. PartRec )"),
        ("b6", "partrecpair", "", f"( ( {IDN} e. PartRec & {TP} e. PartRec ) -> "
         f"{GP} e. PartRec )"),
        ("b7", "mpan", "b4 b6"),
        ("b8", "syl", "b5 b7"),
        ("b9", "partrecco", "", f"( ( Q e. PartRec & {GP} e. PartRec ) -> "
         f"{CP} e. PartRec )"),
        ("b10", "syl2anr", "b1 b8 b9"),
        ("qed", "eqeltrrd", "a5 b10"),
    ],
    dv=["$d j k m n $.", "$d j k m n P $.", "$d j k m n Q $."],
)

C1X = "( NC1st ` x )"
IC1X = f"( I ` {C1X} )"
ITX = IT(IC1X, C2X)


def FM(f):
    return M(f"( {f} ` {ITX} )")


IA = "( I ` A )"
C1PI, IC1P = "( NC1st ` ( A NCPair K ) )", "( I ` ( NC1st ` ( A NCPair K ) ) )"
priterlemfv2 = T(
    "priterlemfv2",
    "Lemma for ~ primrecrun :  value at a pair of a function applied to the "
    "iterate of ` S ` at the input ` ( I `` A ) ` .",
    f"( {AK} -> ( {FM('F')} ` {PAK} ) = ( F ` {IT(IA, 'K')} ) )",
    [
        ("p", "ncpaircl", "", f"( {AK} -> {PAK} e. NN0 )"),
        ("h1", "fveq2", "", f"( x = {PAK} -> {C1X} = {C1P} )"),
        ("h1b", "fveq2d", "h1", f"( x = {PAK} -> {IC1X} = {IC1P} )"),
        ("h2", "fveq2", "", f"( x = {PAK} -> {C2X} = {C2P} )"),
    ] + iteq("h", f"x = {PAK}", IC1X, C2X, IC1P, C2P, "h1b", "h2") + [
        ("hf", "fveq2d", "h", f"( x = {PAK} -> ( F ` {ITX} ) = "
         f"( F ` {IT(IC1P, C2P)} ) )"),
        ("b0", "eqid", "", f"{FM('F')} = {FM('F')}"),
        ("b1", "fvex", "", f"( F ` {IT(IC1P, C2P)} ) e. _V"),
        ("b2", "a1i", "b1", f"( {AK} -> ( F ` {IT(IC1P, C2P)} ) e. _V )"),
        ("v", "fvmptd3", "b0 hf p b2"),
        ("c1", "nc1stpair", "", f"( {AK} -> {C1P} = A )"),
        ("c1b", "fveq2d", "c1", f"( {AK} -> {IC1P} = {IA} )"),
        ("c2", "nc2ndpair", "", f"( {AK} -> {C2P} = K )"),
    ] + iteq("e", AK, IC1P, C2P, IA, "K", "c1b", "c2") + [
        ("ef", "fveq2d", "e", f"( {AK} -> ( F ` {IT(IC1P, C2P)} ) = "
         f"( F ` {IT(IA, 'K')} ) )"),
        ("qed", "eqtrd", "v ef"),
    ],
    dv=["$d x u v $.", "$d x A $.", "$d x K $.", "$d x F $.", "$d x I $.",
        "$d x S $."],
)


def subPQ(t, p, q):
    return " ".join(p if w == "P" else q if w == "Q" else w for w in t.split())


FMH, FMO = FM("H"), FM("O")
OPR2 = subPQ(norm(OPR), FMH, FMO)
IN = "( I ` n )"


def RUNC(k):
    return (f"( ( H ` {IT(IN, k)} ) = 0 & A. j e. ( 0 ..^ {k} ) "
            f"( H ` {IT(IN, 'j')} ) =/= 0 & m = ( O ` {IT(IN, k)} ) )")


RUNR = f"( ( n e. NN0 & m e. NN0 ) & E. k e. NN0 {RUNC('k')} )"
RUN = f"{{ <. n , m >. | {RUNR} }}"
PH4 = "( ( S e. PrimRec & H e. PrimRec ) & ( I e. PrimRec & O e. PrimRec ) )"
E3 = "( ( n e. NN0 & m e. NN0 ) & k e. NN0 )"
E4 = f"( {E3} & j e. ( 0 ..^ k ) )"
primrecrun = T(
    "primrecrun",
    "The bridge from machine models to partial recursive functions:  for a "
    "primitive recursive step function ` S ` on coded configurations, a "
    "primitive recursive halting test ` H ` (value ` 0 ` means halted), "
    "input coding ` I ` and output decoding ` O ` , the partial function "
    "that maps ` n ` to the output at the first halting configuration of "
    "the run from ` ( I `` n ) ` is partial recursive.",
    f"( {PH4} -> {RUN} e. PartRec )",
    [
        ("i0", "primrecmptid", "", PR("x")),
        ("i1", "primrecmpt1st", "", f"( {PR('x')} -> {PR(C1X)} )"),
        ("i2", "ax-mp", "i0 i1"),
        ("i3", "primrecmptco", "", f"( ( {PR(C1X)} & I e. PrimRec ) -> "
         f"{PR(IC1X)} )"),
        ("i4", "mpan", "i2 i3"),
        ("i5", "primrecmpt2nd", "", f"( {PR('x')} -> {PR(C2X)} )"),
        ("i6", "ax-mp", "i0 i5"),
        ("i7", "primrecmptiter", "", f"( ( S e. PrimRec & {PR(IC1X)} & "
         f"{PR(C2X)} ) -> {PR(ITX)} )"),
        ("i8", "mp3an3", "i6 i7"),
        ("i9", "sylan2", "i4 i8"),
        ("i10", "primrecmptco", "", f"( ( {PR(ITX)} & H e. PrimRec ) -> "
         f"{FMH} e. PrimRec )"),
        ("i11", "primrecmptco", "", f"( ( {PR(ITX)} & O e. PrimRec ) -> "
         f"{FMO} e. PrimRec )"),
        ("t1", "simpll", "", f"( {PH4} -> S e. PrimRec )"),
        ("t2", "simprl", "", f"( {PH4} -> I e. PrimRec )"),
        ("t3", "syl2anc", "t1 t2 i9"),
        ("t4", "simplr", "", f"( {PH4} -> H e. PrimRec )"),
        ("t5", "syl2anc", "t3 t4 i10"),
        ("t6", "simprr", "", f"( {PH4} -> O e. PrimRec )"),
        ("t7", "syl2anc", "t3 t6 i11"),
        ("t8", "prmincopartrec", "", f"( ( {FMH} e. PrimRec & {FMO} e. PrimRec )"
         f" -> {OPR2} e. PartRec )"),
        ("t9", "syl2anc", "t5 t7 t8"),
        # the two classes are equal
        ("e1", "simpll", "", f"( {E3} -> n e. NN0 )"),
        ("e2", "simpr", "", f"( {E3} -> k e. NN0 )"),
        ("e3", "priterlemfv2", "", f"( ( n e. NN0 & k e. NN0 ) -> ( {FMH} ` "
         f"( n NCPair k ) ) = ( H ` {IT(IN, 'k')} ) )"),
        ("e4", "syl2anc", "e1 e2 e3"),
        ("e5", "eqeq1d", "e4", f"( {E3} -> ( ( {FMH} ` ( n NCPair k ) ) = 0 "
         f"<-> ( H ` {IT(IN, 'k')} ) = 0 ) )"),
        ("f1", "simplll", "", f"( {E4} -> n e. NN0 )"),
        ("f2", "simpr", "", f"( {E4} -> j e. ( 0 ..^ k ) )"),
        ("f3a", "elfzonn0", "", "( j e. ( 0 ..^ k ) -> j e. NN0 )"),
        ("f3", "syl", "f2 f3a"),
        ("f4", "priterlemfv2", "", f"( ( n e. NN0 & j e. NN0 ) -> ( {FMH} ` "
         f"( n NCPair j ) ) = ( H ` {IT(IN, 'j')} ) )"),
        ("f5", "syl2anc", "f1 f3 f4"),
        ("f6", "neeq1d", "f5", f"( {E4} -> ( ( {FMH} ` ( n NCPair j ) ) =/= 0 "
         f"<-> ( H ` {IT(IN, 'j')} ) =/= 0 ) )"),
        ("f7", "ralbidva", "f6", f"( {E3} -> ( A. j e. ( 0 ..^ k ) ( {FMH} ` "
         f"( n NCPair j ) ) =/= 0 <-> A. j e. ( 0 ..^ k ) ( H ` "
         f"{IT(IN, 'j')} ) =/= 0 ) )"),
        ("g1", "priterlemfv2", "", f"( ( n e. NN0 & k e. NN0 ) -> ( {FMO} ` "
         f"( n NCPair k ) ) = ( O ` {IT(IN, 'k')} ) )"),
        ("g2", "syl2anc", "e1 e2 g1"),
        ("g3", "eqeq2d", "g2", f"( {E3} -> ( m = ( {FMO} ` ( n NCPair k ) ) "
         f"<-> m = ( O ` {IT(IN, 'k')} ) ) )"),
        ("g4", "3anbi123d", "e5 f7 g3"),
        ("g5", "rexbidva", "g4"),
        ("g6", "pm5.32i", "g5"),
        ("g7", "opabbii", "g6", f"{OPR2} = {RUN}"),
        ("qed", "eqeltrrid", "g7 t9"),
    ],
    dv=["$d j k m n x u v $."] + [f"$d j k m n x {c} $." for c in "SHIO"],
)

def dvs(bound, others):
    """One ` $d ` line for the bound variables and one per other variable."""
    out = [f"$d {bound} $."]
    for o in others.split():
        out.append(f"$d {bound} {o} $.")
    return out


RO4 = ("{ <. a , b >. | ( ( a e. NN0 & b e. NN0 ) & ( ( H ` a ) =/= 0 & "
       "b = ( S ` a ) ) ) }")
HR = [("r", f"R = {RO4}")]
DVR = ["$d a b H $.", "$d a b S $."]
priterlemrel = T(
    "priterlemrel",
    "Lemma for ~ priterrtrcl :  the step relation of a machine with step "
    "function ` S ` and halting test ` H ` is a relation and a set.",
    "( R e. _V & Rel R )",
    [
        ("a", "opabssxp", "", f"{RO4} C_ ( NN0 X. NN0 )"),
        ("b", "eqsstri", "r a"),
        ("c0", "nn0ex", ""),
        ("c", "xpex", "c0 c0", "( NN0 X. NN0 ) e. _V"),
        ("d", "ssexi", "c b"),
        ("e", "relopabiv", "r"),
        ("qed", "pm3.2i", "d e"),
    ],
    hyps=HR, dv=DVR,
)

CB4 = "( a = X & b = Y )"
priterlembr = T(
    "priterlembr",
    "Lemma for ~ priterrtrcl :  the step relation relates ` X ` to ` Y ` "
    "when ` X ` has not halted and ` Y ` is the next configuration.",
    "( X R Y <-> ( ( X e. NN0 & Y e. NN0 ) & ( ( H ` X ) =/= 0 & "
    "Y = ( S ` X ) ) ) )",
    [
        ("s1", "simpl", "", f"( {CB4} -> a = X )"),
        ("s2", "fveq2d", "s1", f"( {CB4} -> ( H ` a ) = ( H ` X ) )"),
        ("s3", "neeq1d", "s2", f"( {CB4} -> ( ( H ` a ) =/= 0 <-> "
         "( H ` X ) =/= 0 ) )"),
        ("s4", "simpr", "", f"( {CB4} -> b = Y )"),
        ("s5", "fveq2d", "s1", f"( {CB4} -> ( S ` a ) = ( S ` X ) )"),
        ("s6", "eqeq12d", "s4 s5"),
        ("s7", "anbi12d", "s3 s6"),
        ("qed", "brab2a", "s7 r"),
    ],
    hyps=HR, dv=DVR + ["$d a b X $.", "$d a b Y $."],
)


def NZA(k):
    return f"A. j e. ( 0 ..^ {k} ) ( H ` {IT('A', 'j')} ) =/= 0"


HJ = f"( H ` {IT('A', 'j')} ) =/= 0"
HK = f"( H ` {IT('A', 'K')} ) =/= 0"
priterlemsplit = T(
    "priterlemsplit",
    "Lemma for ~ priterrtrcl :  the iterates below ` ( K + 1 ) ` have not "
    "halted when those below ` K ` and the ` K ` -th have not.",
    f"( K e. NN0 -> ( {NZA('( K + 1 )')} <-> ( {NZA('K')} & {HK} ) ) )",
    [
        ("a0", "elnn0uz", "", "( K e. NN0 <-> K e. ( ZZ>= ` 0 ) )"),
        ("a", "biimpi", "a0"),
        ("b", "fzosplitsn", "", "( K e. ( ZZ>= ` 0 ) -> ( 0 ..^ ( K + 1 ) ) = "
         "( ( 0 ..^ K ) u. { K } ) )"),
        ("c", "syl", "a b"),
        ("d", "raleqdv", "c", f"( K e. NN0 -> ( {NZA('( K + 1 )')} <-> "
         f"A. j e. ( ( 0 ..^ K ) u. {{ K }} ) {HJ} ) )"),
        ("e", "ralunb", "", f"( A. j e. ( ( 0 ..^ K ) u. {{ K }} ) {HJ} <-> "
         f"( {NZA('K')} & A. j e. {{ K }} {HJ} ) )"),
        ("f", "bitrdi", "d e"),
        ("g1", "id", "", "( j = K -> j = K )"),
    ] + iteq("g2", "j = K", "A", "j", "A", "K", None, "g1") + [
        ("g3", "fveq2d", "g2", f"( j = K -> ( H ` {IT('A', 'j')} ) = "
         f"( H ` {IT('A', 'K')} ) )"),
        ("g4", "neeq1d", "g3", f"( j = K -> ( {HJ} <-> {HK} ) )"),
        ("g", "ralsng", "g4", f"( K e. NN0 -> ( A. j e. {{ K }} {HJ} <-> "
         f"{HK} ) )"),
        ("h", "anbi2d", "g", f"( K e. NN0 -> ( ( {NZA('K')} & "
         f"A. j e. {{ K }} {HJ} ) <-> ( {NZA('K')} & {HK} ) ) )"),
        ("qed", "bitrd", "f h"),
    ],
    dv=dvs("j u v", "A H K S"),
)


def CJ(w, k):
    return f"( {w} = {IT('A', k)} & {NZA(k)} )"


def PSI(w):
    return f"E. k e. NN0 {CJ(w, 'k')}"


def kq(tag, w, v, k="k"):
    """Steps ` tag ` : ` ( k = v -> ( CJ(w, k) <-> CJ(w, v) ) ) ` ."""
    return [
        (f"{tag}a", "fveq2", "", f"( {k} = {v} -> {IT('A', k)} = "
         f"{IT('A', v)} )"),
        (f"{tag}b", "eqeq2d", f"{tag}a", f"( {k} = {v} -> ( {w} = "
         f"{IT('A', k)} <-> {w} = {IT('A', v)} ) )"),
        (f"{tag}c", "oveq2", "", f"( {k} = {v} -> ( 0 ..^ {k} ) = "
         f"( 0 ..^ {v} ) )"),
        (f"{tag}d", "raleqdv", f"{tag}c", f"( {k} = {v} -> ( {NZA(k)} <-> "
         f"{NZA(v)} ) )"),
        (tag, "anbi12d", f"{tag}b {tag}d"),
    ]


def weq(tag, w, v, th="eqeq1"):
    """Steps ` tag ` : ` ( w = v -> ( PSI(w) <-> PSI(v) ) ) ` ."""
    return [
        (f"{tag}a", th, "", f"( {w} = {v} -> ( {w} = {IT('A', 'k')} <-> "
         f"{v} = {IT('A', 'k')} ) )"),
        (f"{tag}b", "anbi1d", f"{tag}a", f"( {w} = {v} -> ( {CJ(w, 'k')} <-> "
         f"{CJ(v, 'k')} ) )"),
        (tag, "rexbidv", f"{tag}b", f"( {w} = {v} -> ( {PSI(w)} <-> "
         f"{PSI(v)} ) )"),
    ]


priterlemrt0 = T(
    "priterlemrt0",
    "Lemma for ~ priterrtrcl :  ` A ` is its own ` 0 ` -fold iterate, and "
    "no iterate below ` 0 ` has halted.",
    f"( A e. NN0 -> {PSI('A')} )",
    [
        ("b2", "priterval0", "", f"( A e. NN0 -> {IT('A', '0')} = A )"),
        ("b4", "eqcomd", "b2"),
        ("b5", "fzo0", "", "( 0 ..^ 0 ) = (/)"),
        ("b6", "raleqi", "b5", f"( {NZA('0')} <-> A. j e. (/) {HJ} )"),
        ("b7", "ral0", "", f"A. j e. (/) {HJ}"),
        ("b8", "mpbir", "b7 b6"),
        ("b9", "a1i", "b8", f"( A e. NN0 -> {NZA('0')} )"),
        ("b10", "jca", "b4 b9"),
    ] + kq("q", "A", "0") + [
        ("b11", "rspcev", "q", f"( ( 0 e. NN0 & {CJ('A', '0')} ) -> "
         f"{PSI('A')} )"),
        ("b12", "0nn0", ""),
        ("qed", "sylancr", "b12 b10 b11"),
    ],
    dv=dvs("j k u v", "A H S"),
)

PH2 = "( S : NN0 --> NN0 & A e. NN0 )"
TR = "( t* ` R )"
CT = f"( {PH2} & A {TR} B )"
C4 = f"( ( ( {CT} & y R z ) & l e. NN0 ) & {CJ('y', 'l')} )"
L1 = "( l + 1 )"
priterlemrt1 = T(
    "priterlemrt1",
    "Lemma for ~ priterrtrcl :  every configuration reachable from ` A ` "
    "in the step relation is an iterate of ` S ` at ` A ` , and the "
    "iterates before it have not halted.",
    f"( {CT} -> {PSI('B')} )",
    [
        ("rl", "priterlemrel", "r"),
        ("rl2", "simpri", "rl"),
        ("h1", "a1i", "rl2", f"( {CT} -> Rel R )"),
        ("h2", "simplr", "", f"( {CT} -> A e. NN0 )"),
        ("t1", "relrtrclfv", "", f"( ( R e. _V & Rel R ) -> Rel {TR} )"),
        ("t2", "ax-mp", "rl t1"),
        ("t3", "simpr", "", f"( {CT} -> A {TR} B )"),
        ("t4", "brrelex2", "", f"( ( Rel {TR} & A {TR} B ) -> B e. _V )"),
        ("h3", "sylancr", "t2 t3 t4"),
    ] + weq("h4", "w", "A") + weq("h5", "w", "z") + weq("h6", "w", "y")
    + weq("h7", "z", "B") + [
        ("h8a", "priterlemrt0", "", f"( A e. NN0 -> {PSI('A')} )"),
        ("h8", "syl", "h2 h8a"),
        ("c1", "priterlembr", "r", "( y R z <-> ( ( y e. NN0 & z e. NN0 ) & "
         "( ( H ` y ) =/= 0 & z = ( S ` y ) ) ) )"),
        ("c2", "simpllr", "", f"( {C4} -> y R z )"),
        ("c3", "sylib", "c2 c1"),
        ("c4", "simprd", "c3"),
        ("c5", "simpld", "c4"),
        ("c6", "simprd", "c4"),
        ("c7", "simpr", "", f"( {C4} -> {CJ('y', 'l')} )"),
        ("c8", "simpld", "c7"),
        ("c9", "simprd", "c7"),
        ("c10", "fveq2d", "c8", f"( {C4} -> ( S ` y ) = ( S ` {IT('A', 'l')} ) )"),
        ("c11", "simplr", "", f"( {C4} -> l e. NN0 )"),
        ("c12", "pritervalsuc", "", f"( l e. NN0 -> {IT('A', L1)} = "
         f"( S ` {IT('A', 'l')} ) )"),
        ("c13", "syl", "c11 c12"),
        ("c14", "eqtrd", "c6 c10"),
        ("c15", "eqtr4d", "c14 c13"),
        ("c16", "fveq2d", "c8", f"( {C4} -> ( H ` y ) = ( H ` {IT('A', 'l')} ) )"),
        ("c17", "neeq1d", "c16", f"( {C4} -> ( ( H ` y ) =/= 0 <-> "
         f"( H ` {IT('A', 'l')} ) =/= 0 ) )"),
        ("c18", "mpbid", "c5 c17"),
        ("c19", "priterlemsplit", "", f"( l e. NN0 -> ( {NZA(L1)} <-> "
         f"( {NZA('l')} & ( H ` {IT('A', 'l')} ) =/= 0 ) ) )"),
        ("c20", "syl", "c11 c19"),
        ("c21", "jca", "c9 c18"),
        ("c22", "mpbird", "c21 c20"),
        ("c23", "jca", "c15 c22"),
        ("c24", "peano2nn0", "", f"( l e. NN0 -> {L1} e. NN0 )"),
        ("c25", "syl", "c11 c24"),
    ] + kq("q1", "z", L1) + [
        ("c26", "rspcev", "q1", f"( ( {L1} e. NN0 & {CJ('z', L1)} ) -> "
         f"{PSI('z')} )"),
        ("c27", "syl2anc", "c25 c23 c26"),
        ("c28", "ex", "c27"),
        ("c29", "rexlimdva", "c28"),
    ] + kq("q2", "y", "l") + [
        ("c30", "cbvrexvw", "q2", f"( {PSI('y')} <-> E. l e. NN0 "
         f"{CJ('y', 'l')} )"),
        ("c31", "biimtrid", "c30 c29"),
        ("h9", "ex", "c31"),
        ("ri", "rtrclind", "h1 h2 h3 h4 h5 h6 h7 h8 h9",
         f"( {CT} -> ( A {TR} B -> {PSI('B')} ) )"),
        ("qed", "mpd", "t3 ri"),
    ],
    hyps=HR,
    dv=DVR + dvs("j k l w y z u v", "A B H R S") + ["$d a b j k l w y z $.", "$d a b A $.", "$d a b u v $."],
)


def PHI(x):
    return (f"( {NZA(x)} -> ( A = {IT('A', x)} \\/ A {TR} "
            f"{IT('A', x)} ) )")


def phieq(tag, v):
    """Steps ` tag ` : ` ( x = v -> ( PHI(x) <-> PHI(v) ) ) ` ."""
    return [
        (f"{tag}a", "oveq2", "", f"( x = {v} -> ( 0 ..^ x ) = ( 0 ..^ {v} ) )"),
        (f"{tag}b", "raleqdv", f"{tag}a", f"( x = {v} -> ( {NZA('x')} <-> "
         f"{NZA(v)} ) )"),
        (f"{tag}c", "fveq2", "", f"( x = {v} -> {IT('A', 'x')} = "
         f"{IT('A', v)} )"),
        (f"{tag}d", "eqeq2d", f"{tag}c", f"( x = {v} -> ( A = {IT('A', 'x')} "
         f"<-> A = {IT('A', v)} ) )"),
        (f"{tag}e", "breq2d", f"{tag}c", f"( x = {v} -> ( A {TR} "
         f"{IT('A', 'x')} <-> A {TR} {IT('A', v)} ) )"),
        (f"{tag}f", "orbi12d", f"{tag}d {tag}e"),
        (tag, "imbi12d", f"{tag}b {tag}f"),
    ]


Y1 = "( y + 1 )"
ITY, ITY1 = IT("A", "y"), IT("A", Y1)
ST = f"( ( ( {PH2} & y e. NN0 ) & {PHI('y')} ) & {NZA(Y1)} )"
RV = "( R e. _V & Rel R )"
priterlemrt2 = T(
    "priterlemrt2",
    "Lemma for ~ priterrtrcl :  if no iterate below ` K ` has halted, the "
    "` K ` -th iterate is ` A ` or reachable from ` A ` in the step "
    "relation.",
    f"( ( S : NN0 --> NN0 & A e. NN0 & K e. NN0 ) -> {PHI('K')} )",
    phieq("i1", "0") + phieq("i2", "y") + phieq("i3", Y1) + phieq("i4", "K")
    + [
        ("b1", "simpr", "", f"( {PH2} -> A e. NN0 )"),
        ("b2", "priterval0", "", f"( A e. NN0 -> {IT('A', '0')} = A )"),
        ("b3", "syl", "b1 b2"),
        ("b4", "eqcomd", "b3"),
        ("b5", "orcd", "b4", f"( {PH2} -> ( A = {IT('A', '0')} \\/ A {TR} "
         f"{IT('A', '0')} ) )"),
        ("b6", "a1d", "b5", f"( {PH2} -> {PHI('0')} )"),
        ("s1", "simpllr", "", f"( {ST} -> y e. NN0 )"),
        ("s2", "simplll", "", f"( {ST} -> {PH2} )"),
        ("s3", "simpld", "s2"),
        ("s4", "simprd", "s2"),
        ("s5", "priterlemsplit", "", f"( y e. NN0 -> ( {NZA(Y1)} <-> "
         f"( {NZA('y')} & ( H ` {ITY} ) =/= 0 ) ) )"),
        ("s6", "syl", "s1 s5"),
        ("s7", "simpr", "", f"( {ST} -> {NZA(Y1)} )"),
        ("s8", "mpbid", "s7 s6"),
        ("s9", "simpld", "s8"),
        ("s10", "simprd", "s8"),
        ("s11", "simplr", "", f"( {ST} -> {PHI('y')} )"),
        ("s12", "mpd", "s9 s11"),
        ("s13", "pritercl", "", f"( ( S : NN0 --> NN0 & A e. NN0 & y e. NN0 ) "
         f"-> {ITY} e. NN0 )"),
        ("s14", "syl3anc", "s3 s4 s1 s13"),
        ("s15", "peano2nn0", "", f"( y e. NN0 -> {Y1} e. NN0 )"),
        ("s16", "syl", "s1 s15"),
        ("s17", "pritercl", "", f"( ( S : NN0 --> NN0 & A e. NN0 & {Y1} e. "
         f"NN0 ) -> {ITY1} e. NN0 )"),
        ("s18", "syl3anc", "s3 s4 s16 s17"),
        ("s19", "pritervalsuc", "", f"( y e. NN0 -> {ITY1} = ( S ` {ITY} ) )"),
        ("s20", "syl", "s1 s19"),
        ("s21", "jca", "s14 s18"),
        ("s22", "jca", "s10 s20"),
        ("s23", "jca", "s21 s22"),
        ("s24", "priterlembr", "r", f"( {ITY} R {ITY1} <-> ( ( {ITY} e. NN0 & "
         f"{ITY1} e. NN0 ) & ( ( H ` {ITY} ) =/= 0 & {ITY1} = ( S ` {ITY} ) ) ) )"),
        ("s25", "sylibr", "s23 s24"),
        ("rl", "priterlemrel", "r"),
        ("s26", "a1i", "rl", f"( {ST} -> {RV} )"),
        ("d1", "rtrclbr1", "", f"( ( {RV} & A R {ITY1} ) -> A {TR} {ITY1} )"),
        ("d2a", "adantr", "s25", f"( ( {ST} & A = {ITY} ) -> {ITY} R {ITY1} )"),
        ("d2b", "simpr", "", f"( ( {ST} & A = {ITY} ) -> A = {ITY} )"),
        ("d2c", "breq1d", "d2b", f"( ( {ST} & A = {ITY} ) -> ( A R {ITY1} <-> "
         f"{ITY} R {ITY1} ) )"),
        ("d2", "mpbird", "d2a d2c"),
        ("d3", "adantr", "s26", f"( ( {ST} & A = {ITY} ) -> {RV} )"),
        ("d4", "syl2anc", "d3 d2 d1"),
        ("d5", "ex", "d4"),
        ("e1", "rtrclstepr", "", f"( ( {RV} & A {TR} {ITY} & {ITY} R {ITY1} ) "
         f"-> A {TR} {ITY1} )"),
        ("e2", "adantr", "s26", f"( ( {ST} & A {TR} {ITY} ) -> {RV} )"),
        ("e3", "simpr", "", f"( ( {ST} & A {TR} {ITY} ) -> A {TR} {ITY} )"),
        ("e4", "adantr", "s25", f"( ( {ST} & A {TR} {ITY} ) -> {ITY} R {ITY1} )"),
        ("e5", "syl3anc", "e2 e3 e4 e1"),
        ("e6", "ex", "e5"),
        ("s27", "jaod", "d5 e6"),
        ("s28", "mpd", "s12 s27"),
        ("s29", "olcd", "s28", f"( {ST} -> ( A = {ITY1} \\/ A {TR} {ITY1} ) )"),
        ("s30", "ex", "s29"),
        ("n", "nn0indd", "i1 i2 i3 i4 b6 s30"),
        ("qed", "3impa", "n"),
    ],
    hyps=HR,
    dv=DVR + dvs("x y j u v", "A H K R S") + ["$d a b x y $.", "$d a b A $.", "$d a b u v $."],
)

OR = f"( A = B \\/ A {TR} B )"
K5 = f"( ( {PH2} & k e. NN0 ) & {CJ('B', 'k')} )"
priterrtrcl = T(
    "priterrtrcl",
    "For a machine with step function ` S ` and halting test ` H ` , ` B ` "
    "is ` A ` or reachable from ` A ` in the step relation ` R ` exactly "
    "when ` B ` is an iterate of ` S ` at ` A ` and no earlier iterate has "
    "halted.",
    f"( {PH2} -> ( {OR} <-> {PSI('B')} ) )",
    [
        ("z1a", "priterlemrt0", "", f"( A e. NN0 -> {PSI('A')} )"),
        ("z1b", "simpr", "", f"( {PH2} -> A e. NN0 )"),
        ("z1", "syl", "z1b z1a"),
    ] + weq("z2", "A", "B") + [
        ("z3", "biimpcd", "z2"),
        ("z4", "syl", "z1 z3"),
        ("z5", "priterlemrt1", "r", f"( {CT} -> {PSI('B')} )"),
        ("z6", "ex", "z5"),
        ("fw", "jaod", "z4 z6"),
        ("y1", "simplll", "", f"( {K5} -> S : NN0 --> NN0 )"),
        ("y2", "simpllr", "", f"( {K5} -> A e. NN0 )"),
        ("y3", "simplr", "", f"( {K5} -> k e. NN0 )"),
        ("y4", "priterlemrt2", "r", f"( ( S : NN0 --> NN0 & A e. NN0 & "
         f"k e. NN0 ) -> {PHI('k')} )"),
        ("y5", "syl3anc", "y1 y2 y3 y4"),
        ("y6", "simpr", "", f"( {K5} -> {CJ('B', 'k')} )"),
        ("y7", "simprd", "y6"),
        ("y8", "mpd", "y7 y5"),
        ("y9", "simpld", "y6"),
        ("y10", "eqcomd", "y9"),
        ("y11", "eqeq2d", "y10", f"( {K5} -> ( A = {IT('A', 'k')} <-> "
         "A = B ) )"),
        ("y12", "breq2d", "y10", f"( {K5} -> ( A {TR} {IT('A', 'k')} <-> "
         f"A {TR} B ) )"),
        ("y13", "orbi12d", "y11 y12"),
        ("y14", "mpbid", "y8 y13"),
        ("y15", "ex", "y14"),
        ("bw", "rexlimdva", "y15"),
        ("qed", "impbid", "fw bw"),
    ],
    hyps=HR,
    dv=DVR + dvs("j k u v", "A B H R S") + ["$d a b j k $.", "$d a b A $.", "$d a b u v $."],
)

HB = "( H ` B ) = 0"
CJ3 = f"( B = {IT('A', 'k')} & {HB} & {NZA('k')} )"
priterhalt = T(
    "priterhalt",
    "For a machine with step function ` S ` and halting test ` H ` , ` B ` "
    "is a halted configuration that is ` A ` or reachable from ` A ` in the "
    "step relation ` R ` exactly when ` B ` is the iterate of ` S ` at "
    "` A ` at the first halting time.",
    f"( {PH2} -> ( ( {OR} & {HB} ) <-> E. k e. NN0 {CJ3} ) )",
    [
        ("a", "priterrtrcl", "r", f"( {PH2} -> ( {OR} <-> {PSI('B')} ) )"),
        ("b", "anbi1d", "a", f"( {PH2} -> ( ( {OR} & {HB} ) <-> "
         f"( {PSI('B')} & {HB} ) ) )"),
        ("c", "3anan32", "", f"( {CJ3} <-> ( {CJ('B', 'k')} & {HB} ) )"),
        ("d", "rexbii", "c", f"( E. k e. NN0 {CJ3} <-> E. k e. NN0 "
         f"( {CJ('B', 'k')} & {HB} ) )"),
        ("e", "r19.41v", "", f"( E. k e. NN0 ( {CJ('B', 'k')} & {HB} ) <-> "
         f"( {PSI('B')} & {HB} ) )"),
        ("f", "bitri", "d e"),
        ("qed", "bitr4di", "b f"),
    ],
    hyps=HR,
    dv=DVR + dvs("j k u v", "A B H R S") + ["$d a b j k $.", "$d a b A $.", "$d a b u v $."],
)

ALL = [priterlemov, priterval0, pritervalsuc, pritercl, priterlemfv,
       primreciter, primrecmptiter, priteradd, prminbr, prminfv, prmindmtot,
       prminpartrec, prmincobr, prmincoeq, prmincopartrec, priterlemfv2,
       primrecrun, priterlemrel, priterlembr, priterlemsplit, priterlemrt0,
       priterlemrt1, priterlemrt2, priterrtrcl, priterhalt]
