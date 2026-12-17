"""Course-of-values recursion:  the history of a function on ` NN0 ` as a
coded sequence, lookups in it, and the theorem that a function whose value at
` n ` is a primitive recursive function of ` n ` and its earlier values is
primitive recursive."""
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


def M(a, x="x"):
    """The mapping ` ( x e. NN0 |-> a ) ` ."""
    return f"( {x} e. NN0 |-> {a} )"


def PR(a, x="x"):
    return f"{M(a, x)} e. PrimRec"


OP = "( u e. _V , v e. _V |-> ( ( F ` ( v - 1 ) ) NCPair u ) )"
HS = f"seq 0 ( {OP} , ( _I |` NN0 ) )"
FF = "F : NN0 --> NN0"


def H(n):
    """The history of ` F ` below ` n ` ."""
    return f"( {HS} ` {n} )"


def P1(n):
    return f"( {n} + 1 )"


covhistlemov = T(
    "covhistlemov",
    "Lemma for ~ covhistsuc :  the operation of the sequence of histories "
    "pairs the value of ` F ` before its second argument with its first "
    "argument.",
    f"( ( X e. _V & Y e. _V ) -> ( X {OP} Y ) = "
    f"( ( F ` ( Y - 1 ) ) NCPair X ) )",
    [
        ("a", "oveq2", "", "( u = w -> ( ( F ` ( v - 1 ) ) NCPair u ) = "
         "( ( F ` ( v - 1 ) ) NCPair w ) )"),
        ("b1", "oveq1", "", "( v = z -> ( v - 1 ) = ( z - 1 ) )"),
        ("b2", "fveq2d", "b1", "( v = z -> ( F ` ( v - 1 ) ) = "
         "( F ` ( z - 1 ) ) )"),
        ("b", "oveq1d", "b2", "( v = z -> ( ( F ` ( v - 1 ) ) NCPair w ) = "
         "( ( F ` ( z - 1 ) ) NCPair w ) )"),
        ("c", "eqid", "", f"{OP} = {OP}"),
        ("d", "ovex", "", "( ( F ` ( z - 1 ) ) NCPair w ) e. _V"),
        ("e", "ovmpo", "a b c d", f"( ( w e. _V & z e. _V ) -> "
         f"( w {OP} z ) = ( ( F ` ( z - 1 ) ) NCPair w ) )"),
        ("f1", "oveq1", "", f"( w = X -> ( w {OP} z ) = ( X {OP} z ) )"),
        ("f2", "oveq2", "", "( w = X -> ( ( F ` ( z - 1 ) ) NCPair w ) = "
         "( ( F ` ( z - 1 ) ) NCPair X ) )"),
        ("f", "eqeq12d", "f1 f2", f"( w = X -> ( ( w {OP} z ) = "
         f"( ( F ` ( z - 1 ) ) NCPair w ) <-> ( X {OP} z ) = "
         f"( ( F ` ( z - 1 ) ) NCPair X ) ) )"),
        ("g1", "oveq2", "", f"( z = Y -> ( X {OP} z ) = ( X {OP} Y ) )"),
        ("g2", "oveq1", "", "( z = Y -> ( z - 1 ) = ( Y - 1 ) )"),
        ("g3", "fveq2d", "g2", "( z = Y -> ( F ` ( z - 1 ) ) = "
         "( F ` ( Y - 1 ) ) )"),
        ("g4", "oveq1d", "g3", "( z = Y -> ( ( F ` ( z - 1 ) ) NCPair X ) = "
         "( ( F ` ( Y - 1 ) ) NCPair X ) )"),
        ("g", "eqeq12d", "g1 g4"),
        ("qed", "vtocl2ga", "f g e"),
    ],
    dv=["$d u v w z $.", "$d u v F $.", "$d w z F $.", "$d w z X $.",
        "$d w z Y $."],
)

DUV = "$d u v F $."
covhist0 = T(
    "covhist0",
    "The history of a function ` F ` on ` NN0 ` :  the term "
    f"` ( {HS.replace('`', '``')} `` N ) ` codes the sequence of the values of ` F ` at "
    "` ( N - 1 ) ` , ... , ` 0 ` , followed by zeros.  The history before "
    "` 0 ` is ` 0 ` .",
    f"{H('0')} = 0",
    [
        ("z", "0z", ""),
        ("s", "seq1", "", f"( 0 e. ZZ -> {H('0')} = "
         "( ( _I |` NN0 ) ` 0 ) )"),
        ("s2", "ax-mp", "z s"),
        ("n", "0nn0", ""),
        ("f", "fvresi", "", "( 0 e. NN0 -> ( ( _I |` NN0 ) ` 0 ) = 0 )"),
        ("f2", "ax-mp", "n f"),
        ("qed", "eqtri", "s2 f2"),
    ],
    dv=[DUV],
)

N1 = P1("N")
covhistsuc = T(
    "covhistsuc",
    "The history of ` F ` before ` ( N + 1 ) ` is the pair of ` ( F `` N ) ` "
    "and the history before ` N ` , see ~ covhist0 .",
    f"( N e. NN0 -> {H(N1)} = ( ( F ` N ) NCPair {H('N')} ) )",
    [
        ("u", "elnn0uz", "", "( N e. NN0 <-> N e. ( ZZ>= ` 0 ) )"),
        ("u2", "biimpi", "u"),
        ("s", "seqp1", "", f"( N e. ( ZZ>= ` 0 ) -> {H(N1)} = "
         f"( {H('N')} {OP} ( ( _I |` NN0 ) ` {N1} ) ) )"),
        ("s2", "syl", "u2 s"),
        ("i1", "peano2nn0", "", f"( N e. NN0 -> {N1} e. NN0 )"),
        ("i2", "fvresi", "", f"( {N1} e. NN0 -> ( ( _I |` NN0 ) ` {N1} ) = "
         f"{N1} )"),
        ("i3", "syl", "i1 i2"),
        ("i4", "oveq2d", "i3", f"( N e. NN0 -> ( {H('N')} {OP} "
         f"( ( _I |` NN0 ) ` {N1} ) ) = ( {H('N')} {OP} {N1} ) )"),
        ("o1", "fvex", "", f"{H('N')} e. _V"),
        ("o2", "ovex", "", f"{N1} e. _V"),
        ("o3", "covhistlemov", "", f"( ( {H('N')} e. _V & {N1} e. _V ) -> "
         f"( {H('N')} {OP} {N1} ) = ( ( F ` ( {N1} - 1 ) ) NCPair "
         f"{H('N')} ) )"),
        ("o4", "mp2an", "o1 o2 o3"),
        ("p1", "nn0cn", "", "( N e. NN0 -> N e. CC )"),
        ("p2", "pncan1", "", f"( N e. CC -> ( {N1} - 1 ) = N )"),
        ("p3", "syl", "p1 p2"),
        ("p4", "fveq2d", "p3", f"( N e. NN0 -> ( F ` ( {N1} - 1 ) ) = "
         "( F ` N ) )"),
        ("p5", "oveq1d", "p4", f"( N e. NN0 -> ( ( F ` ( {N1} - 1 ) ) NCPair "
         f"{H('N')} ) = ( ( F ` N ) NCPair {H('N')} ) )"),
        ("q1", "eqtrd", "s2 i4"),
        ("q2", "eqtrdi", "q1 o4"),
        ("qed", "eqtrd", "q2 p5"),
    ],
    dv=[DUV],
)


def heq(tag, v, pre="x"):
    """Steps ` tag ` : ` ( x = v -> ( H(x) e. NN0 <-> H(v) e. NN0 ) ) `."""
    return [
        (f"{tag}1", "fveq2", "", f"( {pre} = {v} -> {H(pre)} = {H(v)} )"),
        (tag, "eleq1d", f"{tag}1", f"( {pre} = {v} -> ( {H(pre)} e. NN0 <-> "
         f"{H(v)} e. NN0 ) )"),
    ]


Y1 = P1("y")
HC = f"( ( {FF} & y e. NN0 ) & {H('y')} e. NN0 )"
covhistcl = T(
    "covhistcl",
    "The history of a function from ` NN0 ` to ` NN0 ` is a nonnegative "
    "integer.",
    f"( ( {FF} & N e. NN0 ) -> {H('N')} e. NN0 )",
    heq("hz", "0") + heq("hy", "y") + heq("hs", Y1) + heq("hn", "N") + [
        ("b1", "covhist0", "", f"{H('0')} = 0"),
        ("b2", "0nn0", ""),
        ("b3", "eqeltri", "b1 b2"),
        ("base", "a1i", "b3", f"( {FF} -> {H('0')} e. NN0 )"),
        ("s1", "simplr", "", f"( {HC} -> y e. NN0 )"),
        ("s2", "covhistsuc", "", f"( y e. NN0 -> {H(Y1)} = "
         f"( ( F ` y ) NCPair {H('y')} ) )"),
        ("s3", "syl", "s1 s2"),
        ("s4", "simpll", "", f"( {HC} -> {FF} )"),
        ("s5", "ffvelcdm", "", f"( ( {FF} & y e. NN0 ) -> ( F ` y ) e. NN0 )"),
        ("s6", "syl2anc", "s4 s1 s5"),
        ("s7", "simpr", "", f"( {HC} -> {H('y')} e. NN0 )"),
        ("s8", "ncpaircl", "", f"( ( ( F ` y ) e. NN0 & {H('y')} e. NN0 ) -> "
         f"( ( F ` y ) NCPair {H('y')} ) e. NN0 )"),
        ("s9", "syl2anc", "s6 s7 s8"),
        ("step", "eqeltrd", "s3 s9"),
        ("qed", "nn0indd", "hz hy hs hn base step"),
    ],
    dv=["$d x y F $.", "$d x y N $.", "$d x y u v $.", DUV],
)


def PN(x, i="i"):
    """All entries of the history before ` x ` ."""
    return (f"A. {i} e. ( 0 ..^ {x} ) ( {H(x)} NCNth ( ( {x} - 1 ) - {i} ) )"
            f" = ( F ` {i} )")


def pneq(tag, v):
    """Steps ` tag ` : ` ( x = v -> ( PN(x) <-> PN(v) ) ) ` ."""
    return [
        (f"{tag}1", "oveq2", "", f"( x = {v} -> ( 0 ..^ x ) = "
         f"( 0 ..^ {v} ) )"),
        (f"{tag}2", "fveq2", "", f"( x = {v} -> {H('x')} = {H(v)} )"),
        (f"{tag}3", "oveq1", "", f"( x = {v} -> ( x - 1 ) = ( {v} - 1 ) )"),
        (f"{tag}4", "oveq1d", f"{tag}3", f"( x = {v} -> ( ( x - 1 ) - i ) = "
         f"( ( {v} - 1 ) - i ) )"),
        (f"{tag}5", "oveq12d", f"{tag}2 {tag}4", f"( x = {v} -> ( {H('x')} "
         f"NCNth ( ( x - 1 ) - i ) ) = ( {H(v)} NCNth ( ( {v} - 1 ) - i ) ) )"),
        (f"{tag}6", "eqeq1d", f"{tag}5", f"( x = {v} -> ( ( {H('x')} "
         f"NCNth ( ( x - 1 ) - i ) ) = ( F ` i ) <-> ( {H(v)} NCNth "
         f"( ( {v} - 1 ) - i ) ) = ( F ` i ) ) )"),
        (tag, "raleqbidv", f"{tag}1 {tag}6", f"( x = {v} -> ( {PN('x')} <-> "
         f"{PN(v)} ) )"),
    ]


NC = f"( ( {FF} & y e. NN0 ) & {PN('y')} )"
ND = f"( {NC} & j e. ( 0 ..^ {Y1} ) )"
NE = f"( {ND} & j = y )"
NL = f"( {ND} & j e. ( 0 ..^ y ) )"
FY = "( F ` y )"
HY = H("y")
CONS = f"( {FY} NCPair {HY} )"
KJ = "( ( y - 1 ) - j )"
covhistnthlem = T(
    "covhistnthlem",
    "Lemma for ~ covhistnth .",
    f"( ( {FF} & N e. NN0 ) -> {PN('N')} )",
    pneq("hz", "0") + pneq("hy", "y") + pneq("hs", Y1) + pneq("hn", "N") + [
        ("b1", "fzo0", "", "( 0 ..^ 0 ) = (/)"),
        ("b2", "raleqi", "b1", f"( {PN('0')} <-> A. i e. (/) ( {H('0')} "
         "NCNth ( ( 0 - 1 ) - i ) ) = ( F ` i ) )"),
        ("b3", "ral0", "", f"A. i e. (/) ( {H('0')} NCNth ( ( 0 - 1 ) - i ) ) "
         "= ( F ` i )"),
        ("b4", "mpbir", "b3 b2"),
        ("base", "a1i", "b4", f"( {FF} -> {PN('0')} )"),
        # common facts in context ND
        ("c1", "simpr", "", f"( {ND} -> j e. ( 0 ..^ {Y1} ) )"),
        ("c2", "simplr", "", f"( {NC} -> y e. NN0 )"),
        ("c3", "adantr", "c2", f"( {ND} -> y e. NN0 )"),
        ("c4", "simpll", "", f"( {NC} -> {FF} )"),
        ("c5", "adantr", "c4", f"( {ND} -> {FF} )"),
        ("c6", "ffvelcdm", "", f"( ( {FF} & y e. NN0 ) -> {FY} e. NN0 )"),
        ("c7", "syl2anc", "c5 c3 c6"),
        ("c8", "covhistcl", "", f"( ( {FF} & y e. NN0 ) -> {HY} e. NN0 )"),
        ("c9", "syl2anc", "c5 c3 c8"),
        ("d1", "covhistsuc", "", f"( y e. NN0 -> {H(Y1)} = {CONS} )"),
        ("d2", "syl", "c3 d1"),
        ("d3", "nn0cnd", "c3"),
        ("d4", "pncan1", "", f"( y e. CC -> ( {Y1} - 1 ) = y )"),
        ("d5", "syl", "d3 d4"),
        ("d6", "oveq1d", "d5", f"( {ND} -> ( ( {Y1} - 1 ) - j ) = "
         "( y - j ) )"),
        ("d7", "oveq12d", "d2 d6", f"( {ND} -> ( {H(Y1)} NCNth "
         f"( ( {Y1} - 1 ) - j ) ) = ( {CONS} NCNth ( y - j ) ) )"),
        ("e1", "elfzonn0", "", f"( j e. ( 0 ..^ {Y1} ) -> j e. NN0 )"),
        ("e2", "syl", "c1 e1"),
        ("e3", "nn0cnd", "e2"),
        ("e4", "elnn0uz", "", "( y e. NN0 <-> y e. ( ZZ>= ` 0 ) )"),
        ("e5", "sylib", "c3 e4"),
        ("e6", "fzosplitsni", "", f"( y e. ( ZZ>= ` 0 ) -> ( j e. ( 0 ..^ "
         f"{Y1} ) <-> ( j e. ( 0 ..^ y ) \\/ j = y ) ) )"),
        ("e7", "syl", "e5 e6"),
        ("e8", "mpbid", "c1 e7"),
        # case j = y
        ("y1", "simpr", "", f"( {NE} -> j = y )"),
        ("y2", "oveq2d", "y1", f"( {NE} -> ( y - j ) = ( y - y ) )"),
        ("y3", "adantr", "d3", f"( {NE} -> y e. CC )"),
        ("y4", "subidd", "y3", f"( {NE} -> ( y - y ) = 0 )"),
        ("y5", "eqtrd", "y2 y4"),
        ("y6", "oveq2d", "y5", f"( {NE} -> ( {CONS} NCNth ( y - j ) ) = "
         f"( {CONS} NCNth 0 ) )"),
        ("y7", "ncnthcons0", "", f"( ( {FY} e. NN0 & {HY} e. NN0 ) -> "
         f"( {CONS} NCNth 0 ) = {FY} )"),
        ("y8", "syl2anc", "c7 c9 y7"),
        ("y9", "adantr", "y8", f"( {NE} -> ( {CONS} NCNth 0 ) = {FY} )"),
        ("y10", "fveq2d", "y1", f"( {NE} -> ( F ` j ) = {FY} )"),
        ("y11", "eqtr4d", "y9 y10"),
        ("yq", "eqtrd", "y6 y11"),
        # case j < y
        ("l1", "simpr", "", f"( {NL} -> j e. ( 0 ..^ y ) )"),
        ("l2", "fzonnsub", "", "( j e. ( 0 ..^ y ) -> ( y - j ) e. NN )"),
        ("l3", "syl", "l1 l2"),
        ("l4", "nnm1nn0", "", "( ( y - j ) e. NN -> ( ( y - j ) - 1 ) "
         "e. NN0 )"),
        ("l5", "syl", "l3 l4"),
        ("l6", "adantr", "d3", f"( {NL} -> y e. CC )"),
        ("l7", "1cnd", "", f"( {NL} -> 1 e. CC )"),
        ("l8", "adantr", "e3", f"( {NL} -> j e. CC )"),
        ("l9", "sub32d", "l6 l7 l8", f"( {NL} -> {KJ} = "
         "( ( y - j ) - 1 ) )"),
        ("l10", "eqeltrd", "l9 l5"),
        ("l11", "subcld", "l6 l8", f"( {NL} -> ( y - j ) e. CC )"),
        ("l12", "npcand", "l11 l7", f"( {NL} -> ( ( ( y - j ) - 1 ) + 1 ) "
         "= ( y - j ) )"),
        ("l13", "oveq1d", "l9", f"( {NL} -> ( {KJ} + 1 ) = "
         "( ( ( y - j ) - 1 ) + 1 ) )"),
        ("l14", "eqtrd", "l13 l12"),
        ("l15", "oveq2d", "l14", f"( {NL} -> ( {CONS} NCNth ( {KJ} + 1 ) ) "
         f"= ( {CONS} NCNth ( y - j ) ) )"),
        ("l16", "ncnthconssuc", "", f"( ( {FY} e. NN0 & {HY} e. NN0 & "
         f"{KJ} e. NN0 ) -> ( {CONS} NCNth ( {KJ} + 1 ) ) = "
         f"( {HY} NCNth {KJ} ) )"),
        ("l17", "adantr", "c7", f"( {NL} -> {FY} e. NN0 )"),
        ("l18", "adantr", "c9", f"( {NL} -> {HY} e. NN0 )"),
        ("l19", "syl3anc", "l17 l18 l10 l16"),
        ("l20", "eqtr3d", "l15 l19"),
        ("r1", "oveq2", "", f"( i = j -> ( ( y - 1 ) - i ) = {KJ} )"),
        ("r2", "oveq2d", "r1", f"( i = j -> ( {HY} NCNth ( ( y - 1 ) - i ) )"
         f" = ( {HY} NCNth {KJ} ) )"),
        ("r3", "fveq2", "", "( i = j -> ( F ` i ) = ( F ` j ) )"),
        ("r4", "eqeq12d", "r2 r3"),
        ("r5", "rspcv", "r4", f"( j e. ( 0 ..^ y ) -> ( {PN('y')} -> "
         f"( {HY} NCNth {KJ} ) = ( F ` j ) ) )"),
        ("r6", "simpllr", "", f"( {NL} -> {PN('y')} )"),
        ("r7", "sylc", "l1 r6 r5"),
        ("lq", "eqtrd", "l20 r7"),
        ("cs", "mpjaodan", "lq yq e8"),
        ("st1", "eqtrd", "d7 cs"),
        ("st2", "ralrimiva", "st1", f"( {NC} -> {PN(Y1, 'j')} )"),
        ("cv1", "oveq2", "", f"( j = i -> ( ( {Y1} - 1 ) - j ) = "
         f"( ( {Y1} - 1 ) - i ) )"),
        ("cv2", "oveq2d", "cv1", f"( j = i -> ( {H(Y1)} NCNth "
         f"( ( {Y1} - 1 ) - j ) ) = ( {H(Y1)} NCNth ( ( {Y1} - 1 ) - i ) ) )"),
        ("cv3", "fveq2", "", "( j = i -> ( F ` j ) = ( F ` i ) )"),
        ("cv4", "eqeq12d", "cv2 cv3"),
        ("cv", "cbvralvw", "cv4", f"( {PN(Y1, 'j')} <-> {PN(Y1)} )"),
        ("step", "sylib", "st2 cv"),
        ("qed", "nn0indd", "hz hy hs hn base step"),
    ],
    dv=["$d i j x y F $.", "$d i j x y N $.", "$d i j x y u v $.", DUV],
)

NI = f"( {FF} & N e. NN0 & I e. ( 0 ..^ N ) )"
covhistnth = T(
    "covhistnth",
    "Lookup in the history ~ covhist0 :  for ` I ` below ` N ` , the entry "
    "` ( ( N - 1 ) - I ) ` of the history of ` F ` before ` N ` is "
    "` ( F `` I ) ` .",
    f"( {NI} -> ( {H('N')} NCNth ( ( N - 1 ) - I ) ) = ( F ` I ) )",
    [
        ("a", "covhistnthlem", "", f"( ( {FF} & N e. NN0 ) -> {PN('N')} )"),
        ("r1", "oveq2", "", "( i = I -> ( ( N - 1 ) - i ) = "
         "( ( N - 1 ) - I ) )"),
        ("r2", "oveq2d", "r1", f"( i = I -> ( {H('N')} NCNth ( ( N - 1 ) - i ) )"
         f" = ( {H('N')} NCNth ( ( N - 1 ) - I ) ) )"),
        ("r3", "fveq2", "", "( i = I -> ( F ` i ) = ( F ` I ) )"),
        ("r4", "eqeq12d", "r2 r3"),
        ("b", "rspcv", "r4", f"( I e. ( 0 ..^ N ) -> ( {PN('N')} -> "
         f"( {H('N')} NCNth ( ( N - 1 ) - I ) ) = ( F ` I ) ) )"),
        ("c", "com12", "b"),
        ("d", "syl", "a c"),
        ("qed", "3impia", "d"),
    ],
    dv=["$d i F $.", "$d i N $.", "$d i I $.", "$d i u v $.", DUV],
)

PH = (f"( G e. PrimRec & {FF} & A. n e. NN0 ( F ` n ) = "
      f"( G ` ( n NCPair {H('n')} ) ) )")
HM = M(H("n"), "n")
GP = M("( ( G ` x ) NCPair ( NC2nd ` x ) )")
TK = f"( {PH} & k e. NN0 )"
PK = f"( k NCPair {H('k')} )"
K1 = P1("k")
primreccovhist = T(
    "primreccovhist",
    "The history ~ covhist0 of a function defined by course-of-values "
    "recursion from a primitive recursive ` G ` is primitive recursive, by "
    "primitive recursion ~ primrecmptrec1 with the step that pairs "
    "` ( G `` ( k NCPair h ) ) ` with ` h ` .",
    f"( {PH} -> {HM} e. PrimRec )",
    [
        ("s1a", "0nn0", ""),
        ("s1", "a1i", "s1a", f"( {PH} -> 0 e. NN0 )"),
        ("g1", "primrecmptid", "", PR("x")),
        ("g2a", "primrecmptco", "", f"( ( {PR('x')} & G e. PrimRec ) -> "
         f"{PR('( G ` x )')} )"),
        ("g2", "mpan", "g1 g2a"),
        ("g3a", "primrecmpt2nd", "", f"( {PR('x')} -> "
         f"{PR('( NC2nd ` x )')} )"),
        ("g3", "ax-mp", "g1 g3a"),
        ("g4a", "primrecmptpair", "", f"( ( {PR('( G ` x )')} & "
         f"{PR('( NC2nd ` x )')} ) -> {GP} e. PrimRec )"),
        ("g4", "mpan2", "g3 g4a"),
        ("g5", "syl", "g2 g4"),
        ("g6", "simp1", "", f"( {PH} -> G e. PrimRec )"),
        ("s2", "syl", "g6 g5"),
        ("f1", "covhistcl", "", f"( ( {FF} & n e. NN0 ) -> {H('n')} e. NN0 )"),
        ("f2", "ralrimiva", "f1", f"( {FF} -> A. n e. NN0 {H('n')} e. NN0 )"),
        ("f3", "eqid", "", f"{HM} = {HM}"),
        ("f4", "fmpt", "f3", f"( A. n e. NN0 {H('n')} e. NN0 <-> "
         f"{HM} : NN0 --> NN0 )"),
        ("f5", "sylib", "f2 f4"),
        ("f6", "simp2", "", f"( {PH} -> {FF} )"),
        ("s3", "syl", "f6 f5"),
        ("v1", "fveq2", "", f"( n = 0 -> {H('n')} = {H('0')} )"),
        ("v2a", "fvex", "", f"{H('0')} e. _V"),
        ("v2", "a1i", "v2a", f"( {PH} -> {H('0')} e. _V )"),
        ("v3", "fvmptd3", "f3 v1 s1 v2"),
        ("v4", "covhist0", "", f"{H('0')} = 0"),
        ("s4", "eqtrdi", "v3 v4"),
        ("k0", "simpr", "", f"( {TK} -> k e. NN0 )"),
        ("k1a", "peano2nn0", "", f"( k e. NN0 -> {K1} e. NN0 )"),
        ("k1", "syl", "k0 k1a"),
        ("w0", "fveq2", "", f"( n = {K1} -> {H('n')} = {H(K1)} )"),
        ("w1", "fvex", "", f"{H(K1)} e. _V"),
        ("w2", "a1i", "w1", f"( {TK} -> {H(K1)} e. _V )"),
        ("w3", "fvmptd3", "f3 w0 k1 w2"),
        ("w4", "covhistsuc", "", f"( k e. NN0 -> {H(K1)} = "
         f"( ( F ` k ) NCPair {H('k')} ) )"),
        ("w5", "syl", "k0 w4"),
        ("w6", "eqtrd", "w3 w5"),
        ("a1", "fveq2", "", "( n = k -> ( F ` n ) = ( F ` k ) )"),
        ("a2", "id", "", "( n = k -> n = k )"),
        ("a3", "fveq2", "", f"( n = k -> {H('n')} = {H('k')} )"),
        ("a4", "oveq12d", "a2 a3", f"( n = k -> ( n NCPair {H('n')} ) = "
         f"{PK} )"),
        ("a5", "fveq2d", "a4", f"( n = k -> ( G ` ( n NCPair {H('n')} ) ) = "
         f"( G ` {PK} ) )"),
        ("a6", "eqeq12d", "a1 a5"),
        ("a7", "rspcv", "a6", f"( k e. NN0 -> ( A. n e. NN0 ( F ` n ) = "
         f"( G ` ( n NCPair {H('n')} ) ) -> ( F ` k ) = ( G ` {PK} ) ) )"),
        ("a8", "simp3", "", f"( {PH} -> A. n e. NN0 ( F ` n ) = "
         f"( G ` ( n NCPair {H('n')} ) ) )"),
        ("a9", "adantr", "a8", f"( {TK} -> A. n e. NN0 ( F ` n ) = "
         f"( G ` ( n NCPair {H('n')} ) ) )"),
        ("a10", "sylc", "k0 a9 a7"),
        ("a11", "oveq1d", "a10", f"( {TK} -> ( ( F ` k ) NCPair {H('k')} ) = "
         f"( ( G ` {PK} ) NCPair {H('k')} ) )"),
        ("lhs", "eqtrd", "w6 a11"),
        ("x2a", "fvex", "", f"{H('k')} e. _V"),
        ("x2", "a1i", "x2a", f"( {TK} -> {H('k')} e. _V )"),
        ("x3", "fvmptd3", "f3 a3 k0 x2"),
        ("x4", "oveq2d", "x3", f"( {TK} -> ( k NCPair ( {HM} ` k ) ) = "
         f"{PK} )"),
        ("x5", "fveq2d", "x4", f"( {TK} -> ( {GP} ` ( k NCPair ( {HM} ` k ) "
         f") ) = ( {GP} ` {PK} ) )"),
        ("y0", "eqid", "", f"{GP} = {GP}"),
        ("y1", "fveq2", "", f"( x = {PK} -> ( G ` x ) = ( G ` {PK} ) )"),
        ("y1b", "fveq2", "", f"( x = {PK} -> ( NC2nd ` x ) = "
         f"( NC2nd ` {PK} ) )"),
        ("y2", "oveq12d", "y1 y1b", f"( x = {PK} -> ( ( G ` x ) NCPair "
         f"( NC2nd ` x ) ) = ( ( G ` {PK} ) NCPair ( NC2nd ` {PK} ) ) )"),
        ("y3a", "adantr", "f6", f"( {TK} -> {FF} )"),
        ("y3", "covhistcl", "", f"( ( {FF} & k e. NN0 ) -> {H('k')} e. NN0 )"),
        ("y4", "syl2anc", "y3a k0 y3"),
        ("y5", "ncpaircl", "", f"( ( k e. NN0 & {H('k')} e. NN0 ) -> "
         f"{PK} e. NN0 )"),
        ("y6", "syl2anc", "k0 y4 y5"),
        ("y7", "ovex", "", f"( ( G ` {PK} ) NCPair ( NC2nd ` {PK} ) ) e. _V"),
        ("y8", "a1i", "y7", f"( {TK} -> ( ( G ` {PK} ) NCPair "
         f"( NC2nd ` {PK} ) ) e. _V )"),
        ("y9", "fvmptd3", "y0 y2 y6 y8"),
        ("z0", "nc2ndpair", "", f"( ( k e. NN0 & {H('k')} e. NN0 ) -> "
         f"( NC2nd ` {PK} ) = {H('k')} )"),
        ("z1", "syl2anc", "k0 y4 z0"),
        ("z2", "oveq2d", "z1", f"( {TK} -> ( ( G ` {PK} ) NCPair "
         f"( NC2nd ` {PK} ) ) = ( ( G ` {PK} ) NCPair {H('k')} ) )"),
        ("rhs", "3eqtrd", "x5 y9 z2"),
        ("s5", "eqtr4d", "lhs rhs"),
        ("qed", "primrecmptrec1", "s1 s2 s3 s4 s5"),
    ],
    dv=["$d k n x F $.", "$d k n x G $.", "$d k n x u v $.", DUV],
)

HMM = M(H("m"), "m")
PM = f"( m NCPair {H('m')} )"
GM = M(f"( G ` {PM} )", "m")
PHM = f"( {PH} & m e. NN0 )"
primreccov = T(
    "primreccov",
    "Course-of-values recursion:  a function ` F ` from ` NN0 ` to ` NN0 ` "
    "whose value at ` n ` is a primitive recursive function ` G ` of ` n ` "
    "and the history of ` F ` before ` n ` (the code of the earlier values, "
    "see ~ covhist0 and ~ covhistnth ) is primitive recursive.",
    f"( {PH} -> F e. PrimRec )",
    [
        ("a", "primreccovhist", "", f"( {PH} -> {HM} e. PrimRec )"),
        ("b1", "fveq2", "", f"( m = n -> {H('m')} = {H('n')} )"),
        ("b", "cbvmptv", "b1", f"{HMM} = {HM}"),
        ("c", "eqeltrid", "b a"),
        ("d", "primrecmptid", "", PR("m", "m")),
        ("e1", "primrecmptpair", "", f"( ( {PR('m', 'm')} & {HMM} e. PrimRec )"
         f" -> {PR(PM, 'm')} )"),
        ("e2", "mpan", "d e1"),
        ("e", "syl", "c e2"),
        ("f1", "simp1", "", f"( {PH} -> G e. PrimRec )"),
        ("f2", "primrecmptco", "", f"( ( {PR(PM, 'm')} & G e. PrimRec ) -> "
         f"{GM} e. PrimRec )"),
        ("f", "syl2anc", "e f1 f2"),
        ("g1", "simp2", "", f"( {PH} -> {FF} )"),
        ("g2", "ffn", "", f"( {FF} -> F Fn NN0 )"),
        ("g3", "syl", "g1 g2"),
        ("g4", "dffn5", "", f"( F Fn NN0 <-> F = {M('( F ` m )', 'm')} )"),
        ("g", "sylib", "g3 g4"),
        ("h1", "fveq2", "", "( n = m -> ( F ` n ) = ( F ` m ) )"),
        ("h2", "id", "", "( n = m -> n = m )"),
        ("h3", "fveq2", "", f"( n = m -> {H('n')} = {H('m')} )"),
        ("h4", "oveq12d", "h2 h3", f"( n = m -> ( n NCPair {H('n')} ) = "
         f"{PM} )"),
        ("h5", "fveq2d", "h4", f"( n = m -> ( G ` ( n NCPair {H('n')} ) ) = "
         f"( G ` {PM} ) )"),
        ("h6", "eqeq12d", "h1 h5"),
        ("h7", "rspcv", "h6", f"( m e. NN0 -> ( A. n e. NN0 ( F ` n ) = "
         f"( G ` ( n NCPair {H('n')} ) ) -> ( F ` m ) = ( G ` {PM} ) ) )"),
        ("h8", "simpr", "", f"( {PHM} -> m e. NN0 )"),
        ("h9a", "simp3", "", f"( {PH} -> A. n e. NN0 ( F ` n ) = "
         f"( G ` ( n NCPair {H('n')} ) ) )"),
        ("h9", "adantr", "h9a", f"( {PHM} -> A. n e. NN0 ( F ` n ) = "
         f"( G ` ( n NCPair {H('n')} ) ) )"),
        ("h10", "sylc", "h8 h9 h7"),
        ("h", "mpteq2dva", "h10", f"( {PH} -> {M('( F ` m )', 'm')} = "
         f"{GM} )"),
        ("i", "eqtrd", "g h"),
        ("qed", "eqeltrd", "i f"),
    ],
    dv=["$d m n F $.", "$d m n G $.", "$d m n u v $.", DUV],
)

S3 = "( A e. NN0 & B e. NN0 & B <_ A )"
S4 = f"( {S3} & A <_ B )"
covlemsub = T(
    "covlemsub",
    "Truncated subtraction, as in ~ primrecmptsub , agrees with subtraction "
    "when the result is a nonnegative integer.",
    f"( {S3} -> if ( A <_ B , 0 , ( A - B ) ) = ( A - B ) )",
    [
        ("a1", "simp1", "", f"( {S3} -> A e. NN0 )"),
        ("a2", "adantr", "a1", f"( {S4} -> A e. NN0 )"),
        ("b1", "simp2", "", f"( {S3} -> B e. NN0 )"),
        ("b2", "adantr", "b1", f"( {S4} -> B e. NN0 )"),
        ("c1", "simp3", "", f"( {S3} -> B <_ A )"),
        ("c2", "adantr", "c1", f"( {S4} -> B <_ A )"),
        ("c3", "simpr", "", f"( {S4} -> A <_ B )"),
        ("d1", "nn0red", "a2"),
        ("d2", "nn0red", "b2"),
        ("d3", "letri3", "", "( ( A e. RR & B e. RR ) -> ( A = B <-> "
         "( A <_ B & B <_ A ) ) )"),
        ("d4", "syl2anc", "d1 d2 d3"),
        ("d5", "mpbir2and", "c3 c2 d4"),
        ("e1", "nn0cnd", "a2"),
        ("e2", "nn0cnd", "b2"),
        ("e3", "subeq0ad", "e1 e2", f"( {S4} -> ( ( A - B ) = 0 <-> A = B ) )"),
        ("e4", "mpbird", "d5 e3"),
        ("e5", "eqcomd", "e4"),
        ("f", "ifeq1da", "e5", f"( {S3} -> if ( A <_ B , 0 , ( A - B ) ) = "
         "if ( A <_ B , ( A - B ) , ( A - B ) ) )"),
        ("g", "ifid", "", "if ( A <_ B , ( A - B ) , ( A - B ) ) = ( A - B )"),
        ("qed", "eqtrdi", "f g"),
    ],
)

L3 = f"( {FF} & N e. NN0 & J e. NN0 )"
L4 = f"( {L3} & J < N )"
LK = f"( {H('N')} NCNth ( ( N - 1 ) - J ) )"
covlook = T(
    "covlook",
    "Lookup of an arbitrary index in the history ~ covhist0 :  the entry "
    "` ( ( N - 1 ) - J ) ` of the history of ` F ` before ` N ` , guarded "
    "by ` J < N ` , is ` ( F `` J ) ` guarded the same way.",
    f"( {L3} -> if ( J < N , {LK} , 0 ) = if ( J < N , ( F ` J ) , 0 ) )",
    [
        ("a1", "simp1", "", f"( {L3} -> {FF} )"),
        ("a2", "adantr", "a1", f"( {L4} -> {FF} )"),
        ("b1", "simp2", "", f"( {L3} -> N e. NN0 )"),
        ("b2", "adantr", "b1", f"( {L4} -> N e. NN0 )"),
        ("c1", "simp3", "", f"( {L3} -> J e. NN0 )"),
        ("c2", "adantr", "c1", f"( {L4} -> J e. NN0 )"),
        ("d1", "nn0zd", "b2"),
        ("d2", "simpr", "", f"( {L4} -> J < N )"),
        ("d3", "elfzo0z", "", "( J e. ( 0 ..^ N ) <-> ( J e. NN0 & N e. ZZ & "
         "J < N ) )"),
        ("d4", "syl3anbrc", "c2 d1 d2 d3"),
        ("e1", "covhistnth", "", f"( ( {FF} & N e. NN0 & J e. ( 0 ..^ N ) ) "
         f"-> {LK} = ( F ` J ) )"),
        ("e2", "syl3anc", "a2 b2 d4 e1"),
        ("qed", "ifeq1da", "e2", f"( {L3} -> if ( J < N , {LK} , 0 ) = "
         "if ( J < N , ( F ` J ) , 0 ) )"),
    ],
    dv=[DUV],
)

N1P, N2P = "( NC1st ` p )", "( NC2nd ` p )"
J1 = "( J + 1 )"
TS = f"if ( {N1P} <_ {J1} , 0 , ( {N1P} - {J1} ) )"
MJ = M("J", "p")
QJ = f"{MJ} e. PrimRec"
TB = f"if ( J < {N1P} , ( {N2P} NCNth ( ( {N1P} - 1 ) - J ) ) , 0 )"
UB = f"if ( J < {N1P} , ( {N2P} NCNth {TS} ) , 0 )"
QP = f"( {QJ} & p e. NN0 )"
QL = f"( {QP} & J < {N1P} )"
primreccovlook = T(
    "primreccovlook",
    "Lookup in a history is primitive recursive:  for a primitive "
    "recursive index ` J ` , the guarded lookup of ~ covlook in the history "
    "` ( NC2nd `` p ) ` of length ` ( NC1st `` p ) ` is primitive "
    "recursive in ` p ` .",
    f"( {QJ} -> {M(TB, 'p')} e. PrimRec )",
    [
        ("i0", "primrecmptid", "", PR("p", "p")),
        ("i1a", "primrecmpt1st", "", f"( {PR('p', 'p')} -> {PR(N1P, 'p')} )"),
        ("i1", "ax-mp", "i0 i1a"),
        ("i2a", "primrecmpt2nd", "", f"( {PR('p', 'p')} -> {PR(N2P, 'p')} )"),
        ("i2", "ax-mp", "i0 i2a"),
        ("i3", "primrecmptsuc", "", f"( {QJ} -> {PR(J1, 'p')} )"),
        ("i4a", "primrecmptsub", "", f"( ( {PR(N1P, 'p')} & {PR(J1, 'p')} ) "
         f"-> {PR(TS, 'p')} )"),
        ("i4b", "mpan", "i1 i4a"),
        ("i4", "syl", "i3 i4b"),
        ("i5a", "primrecmptncnth", "", f"( ( {PR(N2P, 'p')} & {PR(TS, 'p')} ) "
         f"-> {PR(f'( {N2P} NCNth {TS} )', 'p')} )"),
        ("i5b", "mpan", "i2 i5a"),
        ("i5", "syl", "i4 i5b"),
        ("i6a", "0nn0", ""),
        ("i6b", "primrecmptconst", "", f"( 0 e. NN0 -> {PR('0', 'p')} )"),
        ("i6c", "ax-mp", "i6a i6b"),
        ("i6", "a1i", "i6c", f"( {QJ} -> {PR('0', 'p')} )"),
        ("i7", "id", "", f"( {QJ} -> {QJ} )"),
        ("i8", "a1i", "i1", f"( {QJ} -> {PR(N1P, 'p')} )"),
        ("i9a", "primrecmptiflt", "", f"( ( ( {QJ} & {PR(N1P, 'p')} ) & "
         f"( {PR(f'( {N2P} NCNth {TS} )', 'p')} & {PR('0', 'p')} ) ) -> "
         f"{PR(UB, 'p')} )"),
        ("i9", "syl22anc", "i7 i8 i5 i6 i9a"),
        ("n1", "nfmpt1", "", f"F/_ p {MJ}"),
        ("n2", "nfel1", "n1", f"F/ p {QJ}"),
        ("j1", "primrecf", "", f"( {QJ} -> {MJ} : NN0 --> NN0 )"),
        ("j2", "eqid", "", f"{MJ} = {MJ}"),
        ("j3", "fmpt", "j2", f"( A. p e. NN0 J e. NN0 <-> {MJ} : NN0 --> NN0 )"),
        ("j4", "sylibr", "j1 j3"),
        ("j5", "r19.21bi", "j4", f"( {QP} -> J e. NN0 )"),
        ("k1", "simpr", "", f"( {QP} -> p e. NN0 )"),
        ("k2", "nc1stcl", "", f"( p e. NN0 -> {N1P} e. NN0 )"),
        ("k3", "syl", "k1 k2"),
        ("l1", "adantr", "j5", f"( {QL} -> J e. NN0 )"),
        ("l2", "adantr", "k3", f"( {QL} -> {N1P} e. NN0 )"),
        ("l3", "simpr", "", f"( {QL} -> J < {N1P} )"),
        ("l4", "nn0ltp1le", "", f"( ( J e. NN0 & {N1P} e. NN0 ) -> "
         f"( J < {N1P} <-> {J1} <_ {N1P} ) )"),
        ("l5", "syl2anc", "l1 l2 l4"),
        ("l6", "mpbid", "l3 l5"),
        ("l7a", "peano2nn0", "", f"( J e. NN0 -> {J1} e. NN0 )"),
        ("l7", "syl", "l1 l7a"),
        ("l8a", "covlemsub", "", f"( ( {N1P} e. NN0 & {J1} e. NN0 & "
         f"{J1} <_ {N1P} ) -> {TS} = ( {N1P} - {J1} ) )"),
        ("l8", "syl3anc", "l2 l7 l6 l8a"),
        ("m1", "nn0cnd", "l2"),
        ("m2", "1cnd", "", f"( {QL} -> 1 e. CC )"),
        ("m3", "nn0cnd", "l1"),
        ("m4", "subsub4d", "m1 m2 m3", f"( {QL} -> ( ( {N1P} - 1 ) - J ) = "
         f"( {N1P} - ( 1 + J ) ) )"),
        ("m5", "addcomd", "m2 m3", f"( {QL} -> ( 1 + J ) = {J1} )"),
        ("m6", "oveq2d", "m5", f"( {QL} -> ( {N1P} - ( 1 + J ) ) = "
         f"( {N1P} - {J1} ) )"),
        ("m7", "eqtrd", "m4 m6"),
        ("m8", "eqtr4d", "m7 l8"),
        ("m9", "oveq2d", "m8", f"( {QL} -> ( {N2P} NCNth ( ( {N1P} - 1 ) - J )"
         f" ) = ( {N2P} NCNth {TS} ) )"),
        ("m10", "ifeq1da", "m9", f"( {QP} -> {TB} = {UB} )"),
        ("m11", "mpteq2da", "n2 m10", f"( {QJ} -> {M(TB, 'p')} = "
         f"{M(UB, 'p')} )"),
        ("qed", "eqeltrd", "m11 i9"),
    ],
)

PNH = f"( n NCPair {H('n')} )"
MB = M("B", "p")
CN = "( ph & n e. NN0 )"
primreccov2 = T(
    "primreccov2",
    "Course-of-values recursion ~ primreccov in deduction form:  if the "
    "value of ` F ` at ` n ` is the value of a primitive recursive mapping "
    "at the pair of ` n ` and the history of ` F ` before ` n ` , then "
    "` F ` is primitive recursive.  Entries of the history are read with "
    "~ covlook and ~ primreccovlook .",
    "( ph -> F e. PrimRec )",
    [
        ("a1", "eqidd", "", f"( {CN} -> {MB} = {MB} )"),
        ("a2", "simpr", "", f"( {CN} -> n e. NN0 )"),
        ("a3", "adantr", "f", f"( {CN} -> {FF} )"),
        ("a4a", "covhistcl", "", f"( ( {FF} & n e. NN0 ) -> {H('n')} e. NN0 )"),
        ("a4", "syl2anc", "a3 a2 a4a"),
        ("a5a", "ncpaircl", "", f"( ( n e. NN0 & {H('n')} e. NN0 ) -> "
         f"{PNH} e. NN0 )"),
        ("a5", "syl2anc", "a2 a4 a5a"),
        ("a6a", "fvex", "", "( F ` n ) e. _V"),
        ("a6", "a1i", "a6a", f"( {CN} -> ( F ` n ) e. _V )"),
        ("a7", "eqeltrrd", "e a6"),
        ("a8s", "ancoms", "s", f"( ( {CN} & p = {PNH} ) -> B = C )"),
        ("a8", "fvmptd", "a1 a8s a5 a7", f"( {CN} -> ( {MB} ` {PNH} ) = C )"),
        ("a9", "eqtr4d", "e a8"),
        ("a10", "ralrimiva", "a9", f"( ph -> A. n e. NN0 ( F ` n ) = "
         f"( {MB} ` {PNH} ) )"),
        ("a11", "primreccov", "", f"( ( {MB} e. PrimRec & {FF} & "
         f"A. n e. NN0 ( F ` n ) = ( {MB} ` {PNH} ) ) -> F e. PrimRec )"),
        ("qed", "syl3anc", "g f a10 a11"),
    ],
    hyps=[
        ("f", f"( ph -> {FF} )"),
        ("g", f"( ph -> {MB} e. PrimRec )"),
        ("s", f"( ( p = {PNH} & {CN} ) -> B = C )"),
        ("e", f"( {CN} -> ( F ` n ) = C )"),
    ],
    dv=["$d n p ph $.", "$d n p F $.", "$d n p u v $.", "$d n B $.",
        "$d p C $.", DUV],
)

JD = "( NC2nd ` ( NC1st ` p ) )"
LB = (f"if ( {JD} < {N1P} , ( {N2P} NCNth ( ( {N1P} - 1 ) - {JD} ) ) , "
      "0 )")
BD = f"if ( {N1P} = 0 , 0 , ( {LB} + 1 ) )"
JK = "( NC2nd ` k )"
HK = H("k")
LC = f"if ( {JK} < k , ( {HK} NCNth ( ( k - 1 ) - {JK} ) ) , 0 )"
CD = f"if ( k = 0 , 0 , ( {LC} + 1 ) )"
PD = (f"( {FF} & ( F ` 0 ) = 0 & A. n e. NN ( F ` n ) = "
      "( ( F ` ( NC2nd ` n ) ) + 1 ) )")
PKH = f"( k NCPair {HK} )"
CK = f"( {PD} & k e. NN0 )"
XK = f"( p = {PKH} & {CK} )"
CZ = f"( {CK} & k = 0 )"
CN0 = f"( {CK} & -. k = 0 )"
FJ = f"( F ` {JK} )"
primrecnclen = T(
    "primrecnclen",
    "An example of course-of-values recursion ~ primreccov2 :  a function "
    "` F ` with ` ( F `` 0 ) = 0 ` and ` ( F `` n ) ` equal to "
    "` ( ( F `` ( NC2nd `` n ) ) + 1 ) ` for positive ` n ` (the number of "
    "right unpairings that reach ` 0 ` , that is the length of the sequence "
    "coded by ` n ` , see ~ df-ncnth ) is primitive recursive.  The value "
    "at ` ( NC2nd `` n ) ` , which is smaller than ` n ` by ~ nc2ndlt , is "
    "read from the history with ~ covlook .",
    f"( {PD} -> F e. PrimRec )",
    [
        ("f", "simp1", "", f"( {PD} -> {FF} )"),
        # primitive recursiveness of the step
        ("g1", "primrecmptid", "", PR("p", "p")),
        ("g2a", "primrecmpt1st", "", f"( {PR('p', 'p')} -> {PR(N1P, 'p')} )"),
        ("g2", "ax-mp", "g1 g2a"),
        ("g3a", "primrecmpt2nd", "", f"( {PR(N1P, 'p')} -> {PR(JD, 'p')} )"),
        ("g3", "ax-mp", "g2 g3a"),
        ("g4a", "primreccovlook", "", f"( {PR(JD, 'p')} -> {PR(LB, 'p')} )"),
        ("g4", "ax-mp", "g3 g4a"),
        ("g5a", "primrecmptsuc", "", f"( {PR(LB, 'p')} -> "
         f"{PR(f'( {LB} + 1 )', 'p')} )"),
        ("g5", "ax-mp", "g4 g5a"),
        ("g6a", "0nn0", ""),
        ("g6b", "primrecmptconst", "", f"( 0 e. NN0 -> {PR('0', 'p')} )"),
        ("g6", "ax-mp", "g6a g6b"),
        ("g7a", "primrecmptifeq", "", f"( ( ( {PR(N1P, 'p')} & {PR('0', 'p')} )"
         f" & ( {PR('0', 'p')} & {PR(f'( {LB} + 1 )', 'p')} ) ) -> "
         f"{PR(BD, 'p')} )"),
        ("g7", "mp4an", "g2 g6 g6 g5 g7a"),
        ("g", "a1i", "g7", f"( {PD} -> {PR(BD, 'p')} )"),
        # substitution
        ("s1", "simpl", "", f"( {XK} -> p = {PKH} )"),
        ("s2", "simprr", "", f"( {XK} -> k e. NN0 )"),
        ("s3a", "simprl", "", f"( {XK} -> {PD} )"),
        ("s3", "simp1d", "s3a", f"( {XK} -> {FF} )"),
        ("s4a", "covhistcl", "", f"( ( {FF} & k e. NN0 ) -> {HK} e. NN0 )"),
        ("s4", "syl2anc", "s3 s2 s4a"),
        ("s5", "fveq2d", "s1", f"( {XK} -> {N1P} = ( NC1st ` {PKH} ) )"),
        ("s6a", "nc1stpair", "", f"( ( k e. NN0 & {HK} e. NN0 ) -> "
         f"( NC1st ` {PKH} ) = k )"),
        ("s6", "syl2anc", "s2 s4 s6a"),
        ("e1", "eqtrd", "s5 s6"),
        ("s7", "fveq2d", "s1", f"( {XK} -> {N2P} = ( NC2nd ` {PKH} ) )"),
        ("s8a", "nc2ndpair", "", f"( ( k e. NN0 & {HK} e. NN0 ) -> "
         f"( NC2nd ` {PKH} ) = {HK} )"),
        ("s8", "syl2anc", "s2 s4 s8a"),
        ("e2", "eqtrd", "s7 s8"),
        ("c1", "fveq2d", "e1", f"( {XK} -> {JD} = {JK} )"),
        ("c2", "breq12d", "c1 e1", f"( {XK} -> ( {JD} < {N1P} <-> "
         f"{JK} < k ) )"),
        ("c3", "oveq1d", "e1", f"( {XK} -> ( {N1P} - 1 ) = ( k - 1 ) )"),
        ("c4", "oveq12d", "c3 c1", f"( {XK} -> ( ( {N1P} - 1 ) - {JD} ) = "
         f"( ( k - 1 ) - {JK} ) )"),
        ("c5", "oveq12d", "e2 c4", f"( {XK} -> ( {N2P} NCNth ( ( {N1P} - 1 ) "
         f"- {JD} ) ) = ( {HK} NCNth ( ( k - 1 ) - {JK} ) ) )"),
        ("c6", "ifbieq1d", "c2 c5", f"( {XK} -> {LB} = {LC} )"),
        ("c7", "oveq1d", "c6", f"( {XK} -> ( {LB} + 1 ) = ( {LC} + 1 ) )"),
        ("c8", "eqeq1d", "e1", f"( {XK} -> ( {N1P} = 0 <-> k = 0 ) )"),
        ("s", "ifbieq2d", "c8 c7", f"( {XK} -> {BD} = {CD} )"),
        # the value of F
        ("z1", "simpr", "", f"( {CZ} -> k = 0 )"),
        ("z2", "fveq2d", "z1", f"( {CZ} -> ( F ` k ) = ( F ` 0 ) )"),
        ("z3a", "simp2", "", f"( {PD} -> ( F ` 0 ) = 0 )"),
        ("z3", "ad2antrr", "z3a", f"( {CZ} -> ( F ` 0 ) = 0 )"),
        ("z4", "iftrued", "z1", f"( {CZ} -> {CD} = 0 )"),
        ("z5", "eqtr4d", "z3 z4"),
        ("zq", "eqtrd", "z2 z5"),
        ("n1", "simpr", "", f"( {CN0} -> -. k = 0 )"),
        ("n2", "iffalsed", "n1", f"( {CN0} -> {CD} = ( {LC} + 1 ) )"),
        ("n3", "simplr", "", f"( {CN0} -> k e. NN0 )"),
        ("n4", "neqned", "n1"),
        ("n5", "elnnne0", "", "( k e. NN <-> ( k e. NN0 & k =/= 0 ) )"),
        ("n6", "sylanbrc", "n3 n4 n5"),
        ("n7", "ad2antrr", "f", f"( {CN0} -> {FF} )"),
        ("n8a", "nc2ndcl", "", f"( k e. NN0 -> {JK} e. NN0 )"),
        ("n8", "syl", "n3 n8a"),
        ("n9a", "covlook", "", f"( ( {FF} & k e. NN0 & {JK} e. NN0 ) -> "
         f"{LC} = if ( {JK} < k , {FJ} , 0 ) )"),
        ("n9", "syl3anc", "n7 n3 n8 n9a"),
        ("n10a", "nc2ndlt", "", f"( k e. NN -> {JK} < k )"),
        ("n10", "syl", "n6 n10a"),
        ("n11", "iftrued", "n10", f"( {CN0} -> if ( {JK} < k , {FJ} , 0 ) = "
         f"{FJ} )"),
        ("n12", "eqtrd", "n9 n11"),
        ("n13", "oveq1d", "n12", f"( {CN0} -> ( {LC} + 1 ) = ( {FJ} + 1 ) )"),
        ("n14", "eqtrd", "n2 n13"),
        ("r1", "fveq2", "", "( n = k -> ( F ` n ) = ( F ` k ) )"),
        ("r2", "fveq2", "", f"( n = k -> ( NC2nd ` n ) = {JK} )"),
        ("r3", "fveq2d", "r2", f"( n = k -> ( F ` ( NC2nd ` n ) ) = {FJ} )"),
        ("r4", "oveq1d", "r3", f"( n = k -> ( ( F ` ( NC2nd ` n ) ) + 1 ) = "
         f"( {FJ} + 1 ) )"),
        ("r5", "eqeq12d", "r1 r4"),
        ("r6", "rspcv", "r5", f"( k e. NN -> ( A. n e. NN ( F ` n ) = "
         f"( ( F ` ( NC2nd ` n ) ) + 1 ) -> ( F ` k ) = ( {FJ} + 1 ) ) )"),
        ("r7a", "simp3", "", f"( {PD} -> A. n e. NN ( F ` n ) = "
         "( ( F ` ( NC2nd ` n ) ) + 1 ) )"),
        ("r7", "ad2antrr", "r7a", f"( {CN0} -> A. n e. NN ( F ` n ) = "
         "( ( F ` ( NC2nd ` n ) ) + 1 ) )"),
        ("r8", "sylc", "n6 r7 r6"),
        ("nq", "eqtr4d", "r8 n14"),
        ("e", "pm2.61dan", "zq nq"),
        ("qed", "primreccov2", "f g s e"),
    ],
    dv=["$d k n p F $.", "$d k p u v $.", DUV],
)

ALL = [covhistlemov, covhist0, covhistsuc, covhistcl, covhistnthlem,
       covhistnth, primreccovhist, primreccov, covlemsub, covlook,
       primreccovlook, primreccov2, primrecnclen]
