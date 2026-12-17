"""Sequences coded by nonnegative integers:  the entries ~ df-ncnth , finite
support, extensionality, primitive recursiveness, blocks of ones, counting
ones and finite tables."""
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
    if not any(d.startswith("$d u v") or d.startswith("$d i n u v")
               for d in dv):
        dv.append("$d u v $.")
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


MPO = "( u e. _V , v e. _V |-> ( NC2nd ` u ) )"


def SQ(a):
    return f"seq 0 ( {MPO} , ( NN0 X. {{ {a} }} ) )"


def IT(a, k):
    """The ` k ` -fold right unpairing of ` a ` ."""
    return f"( {SQ(a)} ` {k} )"


def iteq(tag, ctx, a1, k1, a2, k2, ea, ek):
    """Steps ` tag ` : ` ( ctx -> IT(a1, k1) = IT(a2, k2) ) ` ."""
    if ea is None:
        return [(tag, "fveq2d", ek, f"( {ctx} -> {IT(a1, k1)} = "
                 f"{IT(a2, k2)} )")]
    out = [
        (f"{tag}s", "sneqd", ea, f"( {ctx} -> {{ {a1} }} = {{ {a2} }} )"),
        (f"{tag}x", "xpeq2d", f"{tag}s", f"( {ctx} -> ( NN0 X. {{ {a1} }} ) = "
         f"( NN0 X. {{ {a2} }} ) )"),
        (f"{tag}q", "seqeq3d", f"{tag}x", f"( {ctx} -> {SQ(a1)} = "
         f"{SQ(a2)} )"),
    ]
    if ek is None:
        out.append((tag, "fveq1d", f"{tag}q", f"( {ctx} -> {IT(a1, k1)} = "
                    f"{IT(a2, k2)} )"))
    else:
        out.append((tag, "fveq12d", f"{tag}q {ek}", f"( {ctx} -> "
                    f"{IT(a1, k1)} = {IT(a2, k2)} )"))
    return out


NI = "( N e. NN0 & I e. NN0 )"
DVN = ["$d i n u v $.", "$d i n N $.", "$d i n I $."]
ncnthval = T(
    "ncnthval",
    "The value of ~ df-ncnth :  the entry ` I ` of the sequence coded by "
    "` N ` is the first component of the ` I ` -fold right unpairing of "
    "` N ` .",
    f"( {NI} -> ( N NCNth I ) = ( NC1st ` {IT('N', 'I')} ) )",
    [
        ("a0", "id", "", "( n = N -> n = N )"),
    ] + iteq("a1", "n = N", "n", "i", "N", "i", "a0", None) + [
        ("a", "fveq2d", "a1", f"( n = N -> ( NC1st ` {IT('n', 'i')} ) = "
         f"( NC1st ` {IT('N', 'i')} ) )"),
        ("b1", "fveq2", "", f"( i = I -> {IT('N', 'i')} = {IT('N', 'I')} )"),
        ("b", "fveq2d", "b1", f"( i = I -> ( NC1st ` {IT('N', 'i')} ) = "
         f"( NC1st ` {IT('N', 'I')} ) )"),
        ("c", "df-ncnth", "", f"NCNth = ( n e. NN0 , i e. NN0 |-> "
         f"( NC1st ` {IT('n', 'i')} ) )"),
        ("d", "fvex", "", f"( NC1st ` {IT('N', 'I')} ) e. _V"),
        ("qed", "ovmpo", "a b c d"),
    ],
    dv=DVN,
)

itcl = [
    ("itb", "nc2ndf", ""),
    ("itc", "pritercl", "", f"( ( NC2nd : NN0 --> NN0 & N e. NN0 & "
     f"I e. NN0 ) -> {IT('N', 'I')} e. NN0 )"),
    ("itd", "mp3an1", "itb itc"),
]

ncnthitcl = T(
    "ncnthitcl",
    "The right unpairings of a nonnegative integer, used in ~ df-ncnth , "
    "are nonnegative integers.",
    f"( {NI} -> {IT('N', 'I')} e. NN0 )",
    itcl[:-1] + [("qed", "mp3an1", "itb itc")],
)

ncnthcl = T(
    "ncnthcl",
    "The entries of the sequence coded by a nonnegative integer are "
    "nonnegative integers.",
    f"( {NI} -> ( N NCNth I ) e. NN0 )",
    [
        ("a", "ncnthval", "", f"( {NI} -> ( N NCNth I ) = "
         f"( NC1st ` {IT('N', 'I')} ) )"),
        ("d", "ncnthitcl", "", f"( {NI} -> {IT('N', 'I')} e. NN0 )"),
        ("e", "nc1stcl", "", f"( {IT('N', 'I')} e. NN0 -> "
         f"( NC1st ` {IT('N', 'I')} ) e. NN0 )"),
        ("f", "syl", "d e"),
        ("qed", "eqeltrd", "a f"),
    ],
)

ncnth0 = T(
    "ncnth0",
    "The first entry of the sequence coded by ` N ` is the first component "
    "of ` N ` .",
    "( N e. NN0 -> ( N NCNth 0 ) = ( NC1st ` N ) )",
    [
        ("z", "0nn0", ""),
        ("a", "ncnthval", "", f"( ( N e. NN0 & 0 e. NN0 ) -> ( N NCNth 0 ) = "
         f"( NC1st ` {IT('N', '0')} ) )"),
        ("b", "mpan2", "z a"),
        ("c", "priterval0", "", f"( N e. NN0 -> {IT('N', '0')} = N )"),
        ("d", "fveq2d", "c", f"( N e. NN0 -> ( NC1st ` {IT('N', '0')} ) = "
         "( NC1st ` N ) )"),
        ("qed", "eqtrd", "b d"),
    ],
)

I1 = "( I + 1 )"
ncnthitsuc = T(
    "ncnthitsuc",
    "The ` ( I + 1 ) ` -fold right unpairing of ` N ` is the ` I ` -fold "
    "right unpairing of the second component of ` N ` , by ~ priteradd .",
    f"( {NI} -> {IT('N', I1)} = {IT('( NC2nd ` N )', 'I')} )",
    [
        ("o", "1nn0", ""),
        ("a", "priteradd", "", f"( ( I e. NN0 & 1 e. NN0 ) -> {IT('N', I1)} = "
         f"{IT(IT('N', '1'), 'I')} )"),
        ("b", "mpan2", "o a"),
        ("c", "adantl", "b", f"( {NI} -> {IT('N', I1)} = "
         f"{IT(IT('N', '1'), 'I')} )"),
        ("d0", "0nn0", ""),
        ("d", "pritervalsuc", "", f"( 0 e. NN0 -> {IT('N', '( 0 + 1 )')} = "
         f"( NC2nd ` {IT('N', '0')} ) )"),
        ("e", "ax-mp", "d0 d"),
        ("f", "0p1e1", ""),
        ("g", "fveq2i", "f", f"{IT('N', '( 0 + 1 )')} = {IT('N', '1')}"),
        ("h", "eqtr3i", "g e"),
        ("i", "priterval0", "", f"( N e. NN0 -> {IT('N', '0')} = N )"),
        ("j", "fveq2d", "i", f"( N e. NN0 -> ( NC2nd ` {IT('N', '0')} ) = "
         "( NC2nd ` N ) )"),
        ("k", "eqtrid", "h j"),
        ("l", "adantr", "k", f"( {NI} -> {IT('N', '1')} = ( NC2nd ` N ) )"),
    ] + iteq("m", NI, IT('N', '1'), "I", "( NC2nd ` N )", "I", "l", None) + [
        ("qed", "eqtrd", "c m"),
    ],
)

ncnthsuc = T(
    "ncnthsuc",
    "The entry ` ( I + 1 ) ` of the sequence coded by ` N ` is the entry "
    "` I ` of the sequence coded by the second component of ` N ` .",
    f"( {NI} -> ( N NCNth {I1} ) = ( ( NC2nd ` N ) NCNth I ) )",
    [
        ("p1", "peano2nn0", "", f"( I e. NN0 -> {I1} e. NN0 )"),
        ("a", "ncnthval", "", f"( ( N e. NN0 & {I1} e. NN0 ) -> "
         f"( N NCNth {I1} ) = ( NC1st ` {IT('N', I1)} ) )"),
        ("b", "sylan2", "p1 a"),
        ("c", "ncnthitsuc", "", f"( {NI} -> {IT('N', I1)} = "
         f"{IT('( NC2nd ` N )', 'I')} )"),
        ("d", "fveq2d", "c", f"( {NI} -> ( NC1st ` {IT('N', I1)} ) = "
         f"( NC1st ` {IT('( NC2nd ` N )', 'I')} ) )"),
        ("e", "eqtrd", "b d"),
        ("f", "nc2ndcl", "", "( N e. NN0 -> ( NC2nd ` N ) e. NN0 )"),
        ("g", "ncnthval", "", f"( ( ( NC2nd ` N ) e. NN0 & I e. NN0 ) -> "
         f"( ( NC2nd ` N ) NCNth I ) = "
         f"( NC1st ` {IT('( NC2nd ` N )', 'I')} ) )"),
        ("h", "sylan", "f g"),
        ("qed", "eqtr4d", "e h"),
    ],
)

AL = "( A e. NN0 & L e. NN0 )"
PAL = "( A NCPair L )"
ncnthcons0 = T(
    "ncnthcons0",
    "The first entry of the sequence coded by the pair of ` A ` and ` L ` "
    "is ` A ` .",
    f"( {AL} -> ( {PAL} NCNth 0 ) = A )",
    [
        ("a", "ncpaircl", "", f"( {AL} -> {PAL} e. NN0 )"),
        ("b", "ncnth0", "", f"( {PAL} e. NN0 -> ( {PAL} NCNth 0 ) = "
         f"( NC1st ` {PAL} ) )"),
        ("c", "syl", "a b"),
        ("d", "nc1stpair", "", f"( {AL} -> ( NC1st ` {PAL} ) = A )"),
        ("qed", "eqtrd", "c d"),
    ],
)

ALI = "( A e. NN0 & L e. NN0 & I e. NN0 )"
ncnthconssuc = T(
    "ncnthconssuc",
    "The sequence coded by the pair of ` A ` and ` L ` continues after its "
    "first entry with the sequence coded by ` L ` .",
    f"( {ALI} -> ( {PAL} NCNth {I1} ) = ( L NCNth I ) )",
    [
        ("a1", "simp1", "", f"( {ALI} -> A e. NN0 )"),
        ("a2", "simp2", "", f"( {ALI} -> L e. NN0 )"),
        ("a3", "simp3", "", f"( {ALI} -> I e. NN0 )"),
        ("p0", "ncpaircl", "", f"( {AL} -> {PAL} e. NN0 )"),
        ("p", "syl2anc", "a1 a2 p0"),
        ("s0", "ncnthsuc", "", f"( ( {PAL} e. NN0 & I e. NN0 ) -> "
         f"( {PAL} NCNth {I1} ) = ( ( NC2nd ` {PAL} ) NCNth I ) )"),
        ("s", "syl2anc", "p a3 s0"),
        ("t0", "nc2ndpair", "", f"( {AL} -> ( NC2nd ` {PAL} ) = L )"),
        ("t1", "syl2anc", "a1 a2 t0"),
        ("t", "oveq1d", "t1", f"( {ALI} -> ( ( NC2nd ` {PAL} ) NCNth I ) = "
         "( L NCNth I ) )"),
        ("qed", "eqtrd", "s t"),
    ],
)

A1, B2 = "( NC1st ` N )", "( NC2nd ` N )"
MM = f"( {A1} + {B2} )"
NN = "N e. NN"
nc2ndlt = T(
    "nc2ndlt",
    "The second component of a positive integer is smaller than it.",
    f"( {NN} -> {B2} < N )",
    [
        ("n0", "nnnn0", "", f"( {NN} -> N e. NN0 )"),
        ("a0", "nc1stcl", "", f"( N e. NN0 -> {A1} e. NN0 )"),
        ("a", "syl", "n0 a0"),
        ("b0", "nc2ndcl", "", f"( N e. NN0 -> {B2} e. NN0 )"),
        ("b", "syl", "n0 b0"),
        ("e0", "ncpair1st2nd", "", f"( N e. NN0 -> ( {A1} NCPair {B2} ) = N )"),
        ("e1", "syl", "n0 e0"),
        ("e2a", "ncpairval", "", f"( ( {A1} e. NN0 & {B2} e. NN0 ) -> "
         f"( {A1} NCPair {B2} ) = ( ( ( {MM} + 1 ) _C 2 ) + {B2} ) )"),
        ("e2", "syl2anc", "a b e2a"),
        ("e3", "eqtr3d", "e1 e2"),
        ("m0", "nn0addcl", "", f"( ( {A1} e. NN0 & {B2} e. NN0 ) -> "
         f"{MM} e. NN0 )"),
        ("m", "syl2anc", "a b m0"),
        ("q1a", "ncpaireq0", "", f"( ( {A1} e. NN0 & {B2} e. NN0 ) -> "
         f"( ( {A1} NCPair {B2} ) = 0 <-> ( {A1} = 0 & {B2} = 0 ) ) )"),
        ("q1", "syl2anc", "a b q1a"),
        ("q2a", "nnne0", "", f"( {NN} -> N =/= 0 )"),
        ("q2", "eqnetrd", "e1 q2a"),
        ("q3", "neneqd", "q2"),
        ("q4", "mtbid", "q3 q1"),
        ("q5a", "nn0ge0d", "a", f"( {NN} -> 0 <_ {A1} )"),
        ("q5b", "nn0ge0d", "b", f"( {NN} -> 0 <_ {B2} )"),
        ("q5r", "nn0red", "a"),
        ("q5s", "nn0red", "b"),
        ("q5t", "jca", "q5r q5a"),
        ("q5u", "jca", "q5s q5b"),
        ("q5c", "add20", "", f"( ( ( {A1} e. RR & 0 <_ {A1} ) & ( {B2} e. RR & "
         f"0 <_ {B2} ) ) -> ( {MM} = 0 <-> ( {A1} = 0 & {B2} = 0 ) ) )"),
        ("q5", "syl2anc", "q5t q5u q5c"),
        ("q6", "mtbird", "q4 q5"),
        ("q7", "neqned", "q6"),
        ("q8", "elnnne0", "", f"( {MM} e. NN <-> ( {MM} e. NN0 & "
         f"{MM} =/= 0 ) )"),
        ("q9", "sylanbrc", "m q7 q8"),
        ("q10a", "nngt0", "", f"( {MM} e. NN -> 0 < {MM} )"),
        ("q10", "syl", "q9 q10a"),
        ("mr", "nn0red", "m"),
        ("br", "nn0red", "b"),
        ("r1a", "ltaddpos", "", f"( ( {MM} e. RR & {B2} e. RR ) -> "
         f"( 0 < {MM} <-> {B2} < ( {B2} + {MM} ) ) )"),
        ("r1b", "syl2anc", "mr br r1a"),
        ("r1", "mpbid", "q10 r1b"),
        ("mc", "nn0cnd", "m"),
        ("bc", "nn0cnd", "b"),
        ("r2a", "addcomd", "bc mc", f"( {NN} -> ( {B2} + {MM} ) = "
         f"( {MM} + {B2} ) )"),
        ("r2", "breqtrd", "r1 r2a"),
        ("z2", "2z", ""),
        ("z2a", "a1i", "z2", f"( {NN} -> 2 e. ZZ )"),
        ("r3a", "bccl", "", f"( ( {MM} e. NN0 & 2 e. ZZ ) -> ( {MM} _C 2 ) "
         "e. NN0 )"),
        ("r3", "syl2anc", "m z2a r3a"),
        ("r4a", "nn0addge2", "", f"( ( {MM} e. RR & ( {MM} _C 2 ) e. NN0 ) -> "
         f"{MM} <_ ( ( {MM} _C 2 ) + {MM} ) )"),
        ("r4", "syl2anc", "mr r3 r4a"),
        ("r5a", "nn0addcl", "", f"( ( ( {MM} _C 2 ) e. NN0 & {MM} e. NN0 ) -> "
         f"( ( {MM} _C 2 ) + {MM} ) e. NN0 )"),
        ("r5b", "syl2anc", "r3 m r5a"),
        ("r5c", "nn0red", "r5b"),
        ("r5d", "leadd1d", "mr r5c br", f"( {NN} -> ( {MM} <_ ( ( {MM} _C 2 ) "
         f"+ {MM} ) <-> ( {MM} + {B2} ) <_ ( ( ( {MM} _C 2 ) + {MM} ) + "
         f"{B2} ) ) )"),
        ("r5", "mpbid", "r4 r5d"),
        ("r6a", "ncpairtri", "", f"( {MM} e. NN0 -> ( ( {MM} + 1 ) _C 2 ) = "
         f"( ( {MM} _C 2 ) + {MM} ) )"),
        ("r6b", "syl", "m r6a"),
        ("r6", "oveq1d", "r6b", f"( {NN} -> ( ( ( {MM} + 1 ) _C 2 ) + {B2} ) "
         f"= ( ( ( {MM} _C 2 ) + {MM} ) + {B2} ) )"),
        ("r7", "eqtrd", "e3 r6"),
        ("r8", "breqtrrd", "r5 r7"),
        ("r9a", "nn0addcl", "", f"( ( {MM} e. NN0 & {B2} e. NN0 ) -> "
         f"( {MM} + {B2} ) e. NN0 )"),
        ("r9b", "syl2anc", "m b r9a"),
        ("r9", "nn0red", "r9b"),
        ("nr", "nnre", "", f"( {NN} -> N e. RR )"),
        ("qed", "ltletrd", "br r9 nr r2 r8"),
    ],
)


def PS(v):
    """The motive of ~ ncnthitle at ` v ` ."""
    return f"( {IT('N', v)} =/= 0 -> ( {v} + {IT('N', v)} ) <_ N )"


def sbit(tag, v):
    """Steps ` tag ` : ` ( x = v -> ( PS(x) <-> PS(v) ) ) ` ."""
    return [
        (f"{tag}1", "fveq2", "", f"( x = {v} -> {IT('N', 'x')} = "
         f"{IT('N', v)} )"),
        (f"{tag}2", "neeq1d", f"{tag}1", f"( x = {v} -> ( {IT('N', 'x')} "
         f"=/= 0 <-> {IT('N', v)} =/= 0 ) )"),
        (f"{tag}3", "id", "", f"( x = {v} -> x = {v} )"),
        (f"{tag}4", "oveq12d", f"{tag}3 {tag}1", f"( x = {v} -> "
         f"( x + {IT('N', 'x')} ) = ( {v} + {IT('N', v)} ) )"),
        (f"{tag}5", "breq1d", f"{tag}4", f"( x = {v} -> ( ( x + "
         f"{IT('N', 'x')} ) <_ N <-> ( {v} + {IT('N', v)} ) <_ N ) )"),
        (tag, "imbi12d", f"{tag}2 {tag}5"),
    ]


Y1 = "( y + 1 )"
PY, QY = IT("N", "y"), IT("N", Y1)
CY = f"( ( N e. NN0 & y e. NN0 ) & {PS('y')} )"
DY = f"( {CY} & {QY} =/= 0 )"
ncnthitle = T(
    "ncnthitle",
    "Lemma for ~ ncnthit0 :  while the ` I ` -fold right unpairing of "
    "` N ` is not zero, its sum with ` I ` is at most ` N ` , because each "
    "unpairing of a positive integer decreases it, see ~ nc2ndlt .",
    f"( {NI} -> {PS('I')} )",
    sbit("hz", "0") + sbit("hy", "y") + sbit("hs", Y1) + sbit("hn", "I") + [
        ("b1", "priterval0", "", f"( N e. NN0 -> {IT('N', '0')} = N )"),
        ("b2", "oveq2d", "b1", f"( N e. NN0 -> ( 0 + {IT('N', '0')} ) = "
         "( 0 + N ) )"),
        ("b3", "nn0cn", "", "( N e. NN0 -> N e. CC )"),
        ("b4", "addlid", "", "( N e. CC -> ( 0 + N ) = N )"),
        ("b5", "syl", "b3 b4"),
        ("b6", "eqtrd", "b2 b5"),
        ("b7", "nn0re", "", "( N e. NN0 -> N e. RR )"),
        ("b8", "leidd", "b7"),
        ("b9", "eqbrtrd", "b6 b8"),
        ("base", "a1d", "b9", f"( N e. NN0 -> {PS('0')} )"),
        ("s1", "simpll", "", f"( {CY} -> N e. NN0 )"),
        ("s2", "simplr", "", f"( {CY} -> y e. NN0 )"),
        ("s3", "simpr", "", f"( {CY} -> {PS('y')} )"),
        ("e1a", "pritervalsuc", "", f"( y e. NN0 -> {QY} = ( NC2nd ` {PY} ) )"),
        ("e1", "syl", "s2 e1a"),
        ("e2a", "fveq2", "", f"( {PY} = 0 -> ( NC2nd ` {PY} ) = "
         "( NC2nd ` 0 ) )"),
        ("e2b", "nc2nd0", ""),
        ("e2", "eqtrdi", "e2a e2b"),
        ("e3", "eqeq1d", "e1", f"( {CY} -> ( {QY} = 0 <-> ( NC2nd ` {PY} ) "
         "= 0 ) )"),
        ("e4", "imbitrrid", "e2 e3"),
        ("e5", "necon3d", "e4"),
        ("e6", "imp", "e5"),
        ("f1", "adantr", "s3", f"( {DY} -> {PS('y')} )"),
        ("f2", "mpd", "e6 f1"),
        ("g1", "ncnthitcl", "", f"( ( N e. NN0 & y e. NN0 ) -> {PY} e. NN0 )"),
        ("g2", "syl2anc", "s1 s2 g1"),
        ("g3", "adantr", "g2", f"( {DY} -> {PY} e. NN0 )"),
        ("h1", "elnnne0", "", f"( {PY} e. NN <-> ( {PY} e. NN0 & "
         f"{PY} =/= 0 ) )"),
        ("h2", "sylanbrc", "g3 e6 h1"),
        ("h3", "nc2ndlt", "", f"( {PY} e. NN -> ( NC2nd ` {PY} ) < {PY} )"),
        ("h4", "syl", "h2 h3"),
        ("h5", "adantr", "e1", f"( {DY} -> {QY} = ( NC2nd ` {PY} ) )"),
        ("h6", "eqbrtrd", "h5 h4"),
        ("k1a", "peano2nn0", "", f"( y e. NN0 -> {Y1} e. NN0 )"),
        ("k1", "syl", "s2 k1a"),
        ("q1", "ncnthitcl", "", f"( ( N e. NN0 & {Y1} e. NN0 ) -> {QY} "
         "e. NN0 )"),
        ("q2", "syl2anc", "s1 k1 q1"),
        ("q3", "adantr", "q2", f"( {DY} -> {QY} e. NN0 )"),
        ("h7", "nn0ltp1le", "", f"( ( {QY} e. NN0 & {PY} e. NN0 ) -> "
         f"( {QY} < {PY} <-> ( {QY} + 1 ) <_ {PY} ) )"),
        ("h8", "syl2anc", "q3 g3 h7"),
        ("h9", "mpbid", "h6 h8"),
        ("r1", "nn0red", "q3"),
        ("r2", "1red", "", f"( {DY} -> 1 e. RR )"),
        ("r3", "readdcld", "r1 r2"),
        ("r4", "nn0red", "g3"),
        ("r5a", "adantr", "s2", f"( {DY} -> y e. NN0 )"),
        ("r5", "nn0red", "r5a"),
        ("h10", "leadd2d", "r3 r4 r5", f"( {DY} -> ( ( {QY} + 1 ) <_ {PY} "
         f"<-> ( y + ( {QY} + 1 ) ) <_ ( y + {PY} ) ) )"),
        ("h11", "mpbid", "h9 h10"),
        ("c1", "nn0cnd", "r5a"),
        ("c2", "1cnd", "", f"( {DY} -> 1 e. CC )"),
        ("c3", "nn0cnd", "q3"),
        ("c4", "add32d", "c1 c2 c3", f"( {DY} -> ( {Y1} + {QY} ) = "
         f"( ( y + {QY} ) + 1 ) )"),
        ("c5", "addassd", "c1 c3 c2", f"( {DY} -> ( ( y + {QY} ) + 1 ) = "
         f"( y + ( {QY} + 1 ) ) )"),
        ("c6", "eqtrd", "c4 c5"),
        ("c7", "eqbrtrd", "c6 h11"),
        ("r6", "readdcld", "r5 r1"),
        ("r6b", "readdcld", "r5 r2"),
        ("r7", "readdcld", "r6b r1", f"( {DY} -> ( {Y1} + {QY} ) e. RR )"),
        ("r8", "readdcld", "r5 r4"),
        ("r9a", "adantr", "s1", f"( {DY} -> N e. NN0 )"),
        ("r9", "nn0red", "r9a"),
        ("c8", "letrd", "r7 r8 r9 c7 f2"),
        ("step", "ex", "c8"),
        ("ind", "nn0indd", "hz hy hs hn base step"),
    ],
    dv=["$d x y N $.", "$d x y I $.", "$d x y u v $."],
)

E3 = "( N e. NN0 & I e. NN0 & N <_ I )"
ITI = IT("N", "I")
E4 = f"( {E3} & {ITI} =/= 0 )"
ncnthit0 = T(
    "ncnthit0",
    "The ` I ` -fold right unpairing of ` N ` is zero when ` N <_ I ` .",
    f"( {E3} -> {ITI} = 0 )",
    [
        ("a0", "ncnthitle", "", f"( {NI} -> {PS('I')} )"),
        ("a", "3adant3", "a0", f"( {E3} -> {PS('I')} )"),
        ("b", "imp", "a"),
        ("c", "simp3", "", f"( {E3} -> N <_ I )"),
        ("c2", "adantr", "c", f"( {E4} -> N <_ I )"),
        ("i1", "simp2", "", f"( {E3} -> I e. NN0 )"),
        ("i2", "adantr", "i1", f"( {E4} -> I e. NN0 )"),
        ("ir", "nn0red", "i2"),
        ("n1", "simp1", "", f"( {E3} -> N e. NN0 )"),
        ("n2", "adantr", "n1", f"( {E4} -> N e. NN0 )"),
        ("nr", "nn0red", "n2"),
        ("t0", "ncnthitcl", "", f"( {NI} -> {ITI} e. NN0 )"),
        ("t1", "3adant3", "t0", f"( {E3} -> {ITI} e. NN0 )"),
        ("t2", "adantr", "t1", f"( {E4} -> {ITI} e. NN0 )"),
        ("tr", "nn0red", "t2"),
        ("sr", "readdcld", "ir tr"),
        ("d", "letrd", "sr nr ir b c2"),
        ("e1", "leaddle0", "", f"( ( I e. RR & {ITI} e. RR ) -> ( ( I + {ITI} )"
         f" <_ I <-> {ITI} <_ 0 ) )"),
        ("e2", "syl2anc", "ir tr e1"),
        ("e3", "mpbid", "d e2"),
        ("f1", "nn0le0eq0", "", f"( {ITI} e. NN0 -> ( {ITI} <_ 0 <-> "
         f"{ITI} = 0 ) )"),
        ("f2", "syl", "t2 f1"),
        ("f3", "mpbid", "e3 f2"),
        ("g", "ex", "f3"),
        ("h", "idd", "", f"( {E3} -> ( {ITI} = 0 -> {ITI} = 0 ) )"),
        ("qed", "pm2.61dne", "h g"),
    ],
)

ncnthfs = T(
    "ncnthfs",
    "The sequence coded by ` N ` has finite support:  its entries from "
    "` N ` on are zero.",
    f"( {E3} -> ( N NCNth I ) = 0 )",
    [
        ("a0", "ncnthval", "", f"( {NI} -> ( N NCNth I ) = "
         f"( NC1st ` {ITI} ) )"),
        ("a", "3adant3", "a0", f"( {E3} -> ( N NCNth I ) = "
         f"( NC1st ` {ITI} ) )"),
        ("b", "ncnthit0", "", f"( {E3} -> {ITI} = 0 )"),
        ("c", "fveq2d", "b", f"( {E3} -> ( NC1st ` {ITI} ) = "
         "( NC1st ` 0 ) )"),
        ("d", "nc1st0", ""),
        ("e", "eqtrdi", "c d"),
        ("qed", "eqtrd", "a e"),
    ],
)

ncnthz = T(
    "ncnthz",
    "Zero codes the sequence of zeros.",
    "( I e. NN0 -> ( 0 NCNth I ) = 0 )",
    [
        ("z", "0nn0", ""),
        ("a", "ncnthfs", "", "( ( 0 e. NN0 & I e. NN0 & 0 <_ I ) -> "
         "( 0 NCNth I ) = 0 )"),
        ("b", "mp3an1", "z a"),
        ("c", "nn0ge0", "", "( I e. NN0 -> 0 <_ I )"),
        ("qed", "mpdan", "c b"),
    ],
)

K1 = "( K + 1 )"
MNK = "( M e. NN0 & N e. NN0 & K e. NN0 )"
EQK = (f"( ( M NCNth K ) = ( N NCNth K ) & {IT('M', K1)} = "
       f"{IT('N', K1)} )")
CK = f"( {MNK} & {EQK} )"


def pairit(tag, X):
    """Steps for ~ ncntheqlem about the code ` X ` ."""
    I = IT(X, "K")
    return [
        (f"{tag}c0", "ncnthitcl", "", f"( ( {X} e. NN0 & K e. NN0 ) -> {I} "
         "e. NN0 )"),
        (f"{tag}c", "syl2anc", f"{tag}x k {tag}c0"),
        (f"{tag}p0", "ncpair1st2nd", "", f"( {I} e. NN0 -> ( ( NC1st ` {I} ) "
         f"NCPair ( NC2nd ` {I} ) ) = {I} )"),
        (f"{tag}p", "syl", f"{tag}c {tag}p0"),
        (f"{tag}v0", "ncnthval", "", f"( ( {X} e. NN0 & K e. NN0 ) -> "
         f"( {X} NCNth K ) = ( NC1st ` {I} ) )"),
        (f"{tag}v", "syl2anc", f"{tag}x k {tag}v0"),
        (f"{tag}s0", "pritervalsuc", "", f"( K e. NN0 -> {IT(X, K1)} = "
         f"( NC2nd ` {I} ) )"),
        (f"{tag}s", "syl", f"k {tag}s0"),
    ]


IM, IN = IT("M", "K"), IT("N", "K")
ncntheqlem = T(
    "ncntheqlem",
    "Lemma for ~ ncntheq :  two right unpairings agree when the next ones "
    "agree and the sequences agree at the current entry.",
    f"( {CK} -> {IM} = {IN} )",
    [
        ("mx", "simpl1", "", f"( {CK} -> M e. NN0 )"),
        ("nx", "simpl2", "", f"( {CK} -> N e. NN0 )"),
        ("k", "simpl3", "", f"( {CK} -> K e. NN0 )"),
        ("e1", "simprl", "", f"( {CK} -> ( M NCNth K ) = ( N NCNth K ) )"),
        ("e2", "simprr", "", f"( {CK} -> {IT('M', K1)} = {IT('N', K1)} )"),
    ] + pairit("m", "M") + pairit("n", "N") + [
        ("f1", "eqtr3d", "mv e1"),
        ("f2", "eqtrd", "f1 nv"),
        ("g1", "eqtr3d", "ms e2"),
        ("g2", "eqtrd", "g1 ns"),
        ("h", "oveq12d", "f2 g2", f"( {CK} -> ( ( NC1st ` {IM} ) NCPair "
         f"( NC2nd ` {IM} ) ) = ( ( NC1st ` {IN} ) NCPair "
         f"( NC2nd ` {IN} ) ) )"),
        ("qed", "3eqtr3d", "h mp np"),
    ],
)

MN = "( M e. NN0 & N e. NN0 )"
ALLI = "A. i e. NN0 ( M NCNth i ) = ( N NCNth i )"
HH = f"( {MN} & {ALLI} )"
SMN = "( M + N )"


def DK(k):
    return f"{IT('M', k)} = {IT('N', k)}"


def QQ(j, k="k"):
    return f"A. {k} e. NN0 ( {SMN} <_ ( {k} + {j} ) -> {DK(k)} )"


def sbq(tag, v):
    """Steps ` tag ` : ` ( x = v -> ( QQ(x) <-> QQ(v) ) ) ` ."""
    return [
        (f"{tag}1", "oveq2", "", f"( x = {v} -> ( k + x ) = ( k + {v} ) )"),
        (f"{tag}2", "breq2d", f"{tag}1", f"( x = {v} -> ( {SMN} <_ ( k + x ) "
         f"<-> {SMN} <_ ( k + {v} ) ) )"),
        (f"{tag}3", "imbi1d", f"{tag}2", f"( x = {v} -> ( ( {SMN} <_ ( k + x ) "
         f"-> {DK('k')} ) <-> ( {SMN} <_ ( k + {v} ) -> {DK('k')} ) ) )"),
        (tag, "ralbidv", f"{tag}3", f"( x = {v} -> ( {QQ('x')} <-> "
         f"{QQ(v)} ) )"),
    ]


def dkeq(tag, a, b, j):
    """Steps ` tag ` : ` ( a = b -> ( ( SMN <_ ( a + j ) -> DK(a) ) <->
    ( SMN <_ ( b + j ) -> DK(b) ) ) ) ` ."""
    return [
        (f"{tag}1", "oveq1", "", f"( {a} = {b} -> ( {a} + {j} ) = "
         f"( {b} + {j} ) )"),
        (f"{tag}2", "breq2d", f"{tag}1", f"( {a} = {b} -> ( {SMN} <_ ( {a} + "
         f"{j} ) <-> {SMN} <_ ( {b} + {j} ) ) )"),
        (f"{tag}3", "fveq2", "", f"( {a} = {b} -> {IT('M', a)} = "
         f"{IT('M', b)} )"),
        (f"{tag}4", "fveq2", "", f"( {a} = {b} -> {IT('N', a)} = "
         f"{IT('N', b)} )"),
        (f"{tag}5", "eqeq12d", f"{tag}3 {tag}4"),
        (tag, "imbi12d", f"{tag}2 {tag}5"),
    ]


GB = f"( ( {HH} & k e. NN0 ) & {SMN} <_ ( k + 0 ) )"
CS = f"( ( {HH} & y e. NN0 ) & {QQ('y')} )"
GS = f"( ( {CS} & w e. NN0 ) & {SMN} <_ ( w + {Y1} ) )"
K1k = "( w + 1 )"
ncntheq = T(
    "ncntheq",
    "Two nonnegative integers are equal exactly when the sequences they "
    "code are equal, see ~ df-ncnth .",
    f"( {MN} -> ( M = N <-> {ALLI} ) )",
    [
        ("w1", "oveq1", "", "( M = N -> ( M NCNth i ) = ( N NCNth i ) )"),
        ("w2", "ralrimivw", "w1", f"( M = N -> {ALLI} )"),
        ("fw", "a1i", "w2", f"( {MN} -> ( M = N -> {ALLI} ) )"),
    ] + sbq("hz", "0") + sbq("hy", "y") + sbq("hs", Y1) + sbq("hn", SMN) + [
        # base
        ("bm", "simp-4l", "", f"( {GB} -> M e. NN0 )"),
        ("bn", "simp-4r", "", f"( {GB} -> N e. NN0 )"),
        ("bk", "simplr", "", f"( {GB} -> k e. NN0 )"),
        ("bl", "simpr", "", f"( {GB} -> {SMN} <_ ( k + 0 ) )"),
        ("bkc", "nn0cnd", "bk"),
        ("bka", "addrid", "", "( k e. CC -> ( k + 0 ) = k )"),
        ("bkb", "syl", "bkc bka"),
        ("bl2", "breqtrd", "bl bkb"),
        ("bmr", "nn0red", "bm"),
        ("bnr", "nn0red", "bn"),
        ("bkr", "nn0red", "bk"),
        ("bsr", "readdcld", "bmr bnr"),
        ("bm1a", "nn0addge1", "", f"( ( M e. RR & N e. NN0 ) -> M <_ {SMN} )"),
        ("bm1", "syl2anc", "bmr bn bm1a"),
        ("bm2", "letrd", "bmr bsr bkr bm1 bl2"),
        ("bm3", "ncnthit0", "", f"( ( M e. NN0 & k e. NN0 & M <_ k ) -> "
         f"{IT('M', 'k')} = 0 )"),
        ("bm4", "syl3anc", "bm bk bm2 bm3"),
        ("bn1a", "nn0addge2", "", f"( ( N e. RR & M e. NN0 ) -> N <_ {SMN} )"),
        ("bn1", "syl2anc", "bnr bm bn1a"),
        ("bn2", "letrd", "bnr bsr bkr bn1 bl2"),
        ("bn3", "ncnthit0", "", f"( ( N e. NN0 & k e. NN0 & N <_ k ) -> "
         f"{IT('N', 'k')} = 0 )"),
        ("bn4", "syl3anc", "bn bk bn2 bn3"),
        ("bq", "eqtr4d", "bm4 bn4"),
        ("bq2", "ex", "bq"),
        ("base", "ralrimiva", "bq2", f"( {HH} -> {QQ('0')} )"),
        # step
        ("sy0", "simp-4l", "", f"( {GS} -> {HH} )"),
        ("sm", "simpld", "sy0", f"( {GS} -> {MN} )"),
        ("sm1", "simpld", "sm"),
        ("sn1", "simprd", "sm"),
        ("sk", "simplr", "", f"( {GS} -> w e. NN0 )"),
        ("sy", "simp-4r", "", f"( {GS} -> y e. NN0 )"),
        ("sq", "simpllr", "", f"( {GS} -> {QQ('y')} )"),
        ("sl", "simpr", "", f"( {GS} -> {SMN} <_ ( w + {Y1} ) )"),
        ("skc", "nn0cnd", "sk"),
        ("syc", "nn0cnd", "sy"),
        ("s1c", "1cnd", "", f"( {GS} -> 1 e. CC )"),
        ("sa1", "addassd", "skc syc s1c", f"( {GS} -> ( ( w + y ) + 1 ) = "
         f"( w + {Y1} ) )"),
        ("sa2", "add32d", "skc s1c syc", f"( {GS} -> ( {K1k} + y ) = "
         "( ( w + y ) + 1 ) )"),
        ("sa3", "eqtrd", "sa2 sa1"),
        ("sl2", "breqtrrd", "sl sa3"),
    ] + dkeq("rw", "k", K1k, "y") + [
        ("rk1a", "peano2nn0", "", f"( w e. NN0 -> {K1k} e. NN0 )"),
        ("rk1", "syl", "sk rk1a"),
        ("rr", "rspcv", "rw", f"( {K1k} e. NN0 -> ( {QQ('y')} -> "
         f"( {SMN} <_ ( {K1k} + y ) -> {DK(K1k)} ) ) )"),
        ("rr2", "sylc", "rk1 sq rr"),
        ("rr3", "mpd", "sl2 rr2"),
        ("ti1", "oveq2", "", "( i = w -> ( M NCNth i ) = ( M NCNth w ) )"),
        ("ti2", "oveq2", "", "( i = w -> ( N NCNth i ) = ( N NCNth w ) )"),
        ("ti3", "eqeq12d", "ti1 ti2"),
        ("ti4", "rspcv", "ti3", f"( w e. NN0 -> ( {ALLI} -> "
         "( M NCNth w ) = ( N NCNth w ) ) )"),
        ("ti5", "simprd", "sy0"),
        ("ti6", "sylc", "sk ti5 ti4"),
        ("u1", "3jca", "sm1 sn1 sk"),
        ("u2", "jca", "ti6 rr3"),
        ("u3", "ncntheqlem", "", f"( ( ( M e. NN0 & N e. NN0 & w e. NN0 ) & "
         f"( ( M NCNth w ) = ( N NCNth w ) & {DK(K1k)} ) ) -> {DK('w')} )"),
        ("u4", "syl2anc", "u1 u2 u3"),
        ("u5", "ex", "u4"),
        ("u6", "ralrimiva", "u5", f"( {CS} -> {QQ(Y1, 'w')} )"),
    ] + dkeq("cw", "w", "k", Y1) + [
        ("cv", "cbvralvw", "cw", f"( {QQ(Y1, 'w')} <-> {QQ(Y1)} )"),
        ("step", "sylib", "u6 cv"),
        ("ind", "nn0indd", "hz hy hs hn base step"),
        ("v1", "simpl", "", f"( {HH} -> {MN} )"),
        ("v2", "nn0addcl", "", f"( {MN} -> {SMN} e. NN0 )"),
        ("v3", "syl", "v1 v2"),
        ("v4", "mpdan", "v3 ind"),
    ] + dkeq("zw", "k", "0", SMN) + [
        ("z0", "0nn0", ""),
        ("z1", "rspcv", "zw", f"( 0 e. NN0 -> ( {QQ(SMN)} -> ( {SMN} <_ "
         f"( 0 + {SMN} ) -> {DK('0')} ) ) )"),
        ("z2", "ax-mp", "z0 z1"),
        ("z3", "syl", "v4 z2"),
        ("z4a", "nn0cn", "", f"( {SMN} e. NN0 -> {SMN} e. CC )"),
        ("z4b", "syl", "v3 z4a"),
        ("z4c", "addlid", "", f"( {SMN} e. CC -> ( 0 + {SMN} ) = {SMN} )"),
        ("z4", "syl", "z4b z4c"),
        ("z5a", "nn0red", "v3"),
        ("z5", "leidd", "z5a"),
        ("z6", "breqtrrd", "z5 z4"),
        ("z7", "mpd", "z6 z3"),
        ("y1", "simpl", "", f"( {MN} -> M e. NN0 )"),
        ("y2", "priterval0", "", f"( M e. NN0 -> {IT('M', '0')} = M )"),
        ("y3", "syl", "y1 y2"),
        ("y3b", "adantr", "y3", f"( {HH} -> {IT('M', '0')} = M )"),
        ("y4", "simpr", "", f"( {MN} -> N e. NN0 )"),
        ("y5", "priterval0", "", f"( N e. NN0 -> {IT('N', '0')} = N )"),
        ("y6", "syl", "y4 y5"),
        ("y6b", "adantr", "y6", f"( {HH} -> {IT('N', '0')} = N )"),
        ("y7", "3eqtr3d", "z7 y3b y6b"),
        ("bw", "ex", "y7"),
        ("qed", "impbid", "fw bw"),
    ],
    dv=["$d i k w x y M $.", "$d i k w x y N $.", "$d i k w x y u v $."],
)


C1N, C2N = "( NC1st ` n )", "( NC2nd ` n )"
NTH = f"( {C1N} NCNth {C2N} )"
ITN = IT(C1N, C2N)
primrecncnth = T(
    "primrecncnth",
    "The entries of coded sequences, see ~ df-ncnth , as a function of the "
    "Cantor pair of the code and the index, are primitive recursive.",
    PR(NTH, "n"),
    [
        ("a", "primrec2nd", ""),
        ("b", "primreciter", "", f"( NC2nd e. PrimRec -> {PR(ITN, 'n')} )"),
        ("c", "ax-mp", "a b"),
        ("d", "primrec1st", ""),
        ("e", "primrecmptco", "", f"( ( {PR(ITN, 'n')} & NC1st e. PrimRec ) "
         f"-> {PR('( NC1st ` ' + ITN + ' )', 'n')} )"),
        ("f", "mp2an", "c d e"),
        ("g1", "nc1stcl", "", f"( n e. NN0 -> {C1N} e. NN0 )"),
        ("g2", "nc2ndcl", "", f"( n e. NN0 -> {C2N} e. NN0 )"),
        ("g3", "ncnthval", "", f"( ( {C1N} e. NN0 & {C2N} e. NN0 ) -> "
         f"{NTH} = ( NC1st ` {ITN} ) )"),
        ("g", "syl2anc", "g1 g2 g3"),
        ("h", "mpteq2ia", "g", f"{M(NTH, 'n')} = "
         f"{M('( NC1st ` ' + ITN + ' )', 'n')}"),
        ("qed", "eqeltri", "h f"),
    ],
    dv=["$d n u v $."],
)

MA, MB = M("A"), M("B")
CTX2 = "( ( A e. NN0 & B e. NN0 ) & n = ( A NCPair B ) )"


def proj(tag, ctx=CTX2, a="A", b="B"):
    """Steps ` tag1 ` : ` ( ctx -> ( NC1st ` n ) = a ) ` and ` tag2 ` ."""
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


primrecmptncnth = T(
    "primrecmptncnth",
    "Substitution form of ~ primrecncnth :  an entry of a coded sequence, "
    "with code and index given by primitive recursive mappings, is "
    "primitive recursive.",
    f"( ( {MA} e. PrimRec & {MB} e. PrimRec ) -> {PR('( A NCNth B )')} )",
    proj("p") + [
        ("e", "oveq12d", "p1 p2", f"( {CTX2} -> {NTH} = ( A NCNth B ) )"),
        ("s", "primrecmptsb2", "e", f"( ( {PR(NTH, 'n')} & {MA} e. PrimRec & "
         f"{MB} e. PrimRec ) -> {PR('( A NCNth B )')} )"),
        ("a", "primrecncnth", "", PR(NTH, "n")),
        ("qed", "mp3an1", "a s"),
    ],
    dv=["$d n x $.", "$d n A $.", "$d n B $.", "$d n u v $."],
)

OMPO = "( u e. _V , v e. _V |-> ( 1 NCPair u ) )"
F0 = "( NN0 X. { 0 } )"
OSQ = f"seq 0 ( {OMPO} , {F0} )"


def ONES(k):
    """The code of ` k ` ones followed by zeros."""
    return f"( {OSQ} ` {k} )"


nconeslemov = T(
    "nconeslemov",
    "Lemma for ~ nconessuc :  the operation of the sequence of codes of "
    "blocks of ones pairs ` 1 ` with its first argument.",
    f"( ( X e. _V & Y e. _V ) -> ( X {OMPO} Y ) = ( 1 NCPair X ) )",
    [
        ("a", "oveq2", "", "( u = w -> ( 1 NCPair u ) = ( 1 NCPair w ) )"),
        ("b", "eqidd", "", "( v = z -> ( 1 NCPair w ) = ( 1 NCPair w ) )"),
        ("c", "eqid", "", f"{OMPO} = {OMPO}"),
        ("d", "ovex", "", "( 1 NCPair w ) e. _V"),
        ("e", "ovmpo", "a b c d", f"( ( w e. _V & z e. _V ) -> "
         f"( w {OMPO} z ) = ( 1 NCPair w ) )"),
        ("f1", "oveq1", "", f"( w = X -> ( w {OMPO} z ) = ( X {OMPO} z ) )"),
        ("f2", "oveq2", "", "( w = X -> ( 1 NCPair w ) = ( 1 NCPair X ) )"),
        ("f", "eqeq12d", "f1 f2", f"( w = X -> ( ( w {OMPO} z ) = "
         f"( 1 NCPair w ) <-> ( X {OMPO} z ) = ( 1 NCPair X ) ) )"),
        ("g1", "oveq2", "", f"( z = Y -> ( X {OMPO} z ) = ( X {OMPO} Y ) )"),
        ("g", "eqeq1d", "g1", f"( z = Y -> ( ( X {OMPO} z ) = "
         f"( 1 NCPair X ) <-> ( X {OMPO} Y ) = ( 1 NCPair X ) ) )"),
        ("qed", "vtocl2ga", "f g e"),
    ],
    dv=["$d u v w z $.", "$d w z X $.", "$d w z Y $."],
)

ncones0 = T(
    "ncones0",
    "The code of a block of zero ones is ` 0 ` .  The code of a block of "
    "` K ` ones followed by zeros is written as a sequence ~ df-seq whose "
    "operation pairs ` 1 ` with the previous value.",
    f"{ONES('0')} = 0",
    [
        ("z", "0z", ""),
        ("s", "seq1", "", f"( 0 e. ZZ -> {ONES('0')} = ( {F0} ` 0 ) )"),
        ("s2", "ax-mp", "z s"),
        ("n", "0nn0", ""),
        ("f", "fvconst2g", "", f"( ( 0 e. NN0 & 0 e. NN0 ) -> ( {F0} ` 0 ) "
         "= 0 )"),
        ("f2", "mp2an", "n n f"),
        ("qed", "eqtri", "s2 f2"),
    ],
)

nconessuc = T(
    "nconessuc",
    "The code of a block of ` ( K + 1 ) ` ones is the pair of ` 1 ` and the "
    "code of a block of ` K ` ones.",
    f"( K e. NN0 -> {ONES(K1)} = ( 1 NCPair {ONES('K')} ) )",
    [
        ("u", "elnn0uz", "", "( K e. NN0 <-> K e. ( ZZ>= ` 0 ) )"),
        ("u2", "biimpi", "u"),
        ("s", "seqp1", "", f"( K e. ( ZZ>= ` 0 ) -> {ONES(K1)} = "
         f"( {ONES('K')} {OMPO} ( {F0} ` {K1} ) ) )"),
        ("s2", "syl", "u2 s"),
        ("o1", "fvex", "", f"{ONES('K')} e. _V"),
        ("o2", "fvex", "", f"( {F0} ` {K1} ) e. _V"),
        ("o3", "nconeslemov", "", f"( ( {ONES('K')} e. _V & "
         f"( {F0} ` {K1} ) e. _V ) -> ( {ONES('K')} {OMPO} ( {F0} ` {K1} ) )"
         f" = ( 1 NCPair {ONES('K')} ) )"),
        ("o4", "mp2an", "o1 o2 o3"),
        ("qed", "eqtrdi", "s2 o4"),
    ],
)


def oeq(tag, v):
    """Steps ` tag ` : ` ( x = v -> ( ONES(x) e. NN0 <-> ONES(v) e. NN0 ) ) `."""
    return [
        (f"{tag}1", "fveq2", "", f"( x = {v} -> {ONES('x')} = {ONES(v)} )"),
        (tag, "eleq1d", f"{tag}1", f"( x = {v} -> ( {ONES('x')} e. NN0 <-> "
         f"{ONES(v)} e. NN0 ) )"),
    ]


OC = f"( ( T. & y e. NN0 ) & {ONES('y')} e. NN0 )"
nconescl = T(
    "nconescl",
    "The code of a block of ones is a nonnegative integer.",
    f"( K e. NN0 -> {ONES('K')} e. NN0 )",
    oeq("hz", "0") + oeq("hy", "y") + oeq("hs", Y1) + oeq("hn", "K") + [
        ("b1", "ncones0", "", f"{ONES('0')} = 0"),
        ("b2", "0nn0", ""),
        ("b3", "eqeltri", "b1 b2"),
        ("base", "a1i", "b3", f"( T. -> {ONES('0')} e. NN0 )"),
        ("s1", "simplr", "", f"( {OC} -> y e. NN0 )"),
        ("s2", "nconessuc", "", f"( y e. NN0 -> {ONES(Y1)} = "
         f"( 1 NCPair {ONES('y')} ) )"),
        ("s3", "syl", "s1 s2"),
        ("s4", "1nn0", ""),
        ("s5", "a1i", "s4", f"( {OC} -> 1 e. NN0 )"),
        ("s6", "simpr", "", f"( {OC} -> {ONES('y')} e. NN0 )"),
        ("s7", "ncpaircl", "", f"( ( 1 e. NN0 & {ONES('y')} e. NN0 ) -> "
         f"( 1 NCPair {ONES('y')} ) e. NN0 )"),
        ("s8", "syl2anc", "s5 s6 s7"),
        ("step", "eqeltrd", "s3 s8"),
        ("ind", "nn0indd", "hz hy hs hn base step"),
        ("t", "tru", ""),
        ("qed", "mpan", "t ind"),
    ],
    dv=["$d x y K $.", "$d x y u v $."],
)


def PO(x, i="i"):
    return (f"A. {i} e. NN0 ( {ONES(x)} NCNth {i} ) = "
            f"if ( {i} < {x} , 1 , 0 )")


def poeq(tag, v):
    """Steps ` tag ` : ` ( x = v -> ( PO(x) <-> PO(v) ) ) ` ."""
    return [
        (f"{tag}1", "fveq2", "", f"( x = {v} -> {ONES('x')} = {ONES(v)} )"),
        (f"{tag}2", "oveq1d", f"{tag}1", f"( x = {v} -> ( {ONES('x')} NCNth "
         f"i ) = ( {ONES(v)} NCNth i ) )"),
        (f"{tag}3", "breq2", "", f"( x = {v} -> ( i < x <-> i < {v} ) )"),
        (f"{tag}4", "ifbid", f"{tag}3", f"( x = {v} -> if ( i < x , 1 , 0 ) = "
         f"if ( i < {v} , 1 , 0 ) )"),
        (f"{tag}5", "eqeq12d", f"{tag}2 {tag}4"),
        (tag, "ralbidv", f"{tag}5", f"( x = {v} -> ( {PO('x')} <-> "
         f"{PO(v)} ) )"),
    ]


OL = ONES("y")
PC5 = f"( ( T. & y e. NN0 ) & {PO('y')} )"
PD5 = f"( {PC5} & j e. NN0 )"
PZ = f"( {PD5} & j = 0 )"
PN5 = f"( {PD5} & -. j = 0 )"
JM = "( j - 1 )"
nconesnthlem = T(
    "nconesnthlem",
    "Lemma for ~ nconesnth .",
    f"( K e. NN0 -> {PO('K')} )",
    poeq("hz", "0") + poeq("hy", "y") + poeq("hs", Y1) + poeq("hn", "K") + [
        ("b1", "ncones0", "", f"{ONES('0')} = 0"),
        ("b2", "oveq1i", "b1", f"( {ONES('0')} NCNth i ) = ( 0 NCNth i )"),
        ("b3", "ncnthz", "", "( i e. NN0 -> ( 0 NCNth i ) = 0 )"),
        ("b4", "eqtrid", "b2 b3"),
        ("b5", "nn0nlt0", "", "( i e. NN0 -> -. i < 0 )"),
        ("b6", "iffalse", "", "( -. i < 0 -> if ( i < 0 , 1 , 0 ) = 0 )"),
        ("b7", "syl", "b5 b6"),
        ("b8", "eqtr4d", "b4 b7"),
        ("b9", "rgen", "b8", PO("0")),
        ("base", "a1i", "b9", f"( T. -> {PO('0')} )"),
        # common
        ("c1", "simpr", "", f"( {PD5} -> j e. NN0 )"),
        ("c2", "simplr", "", f"( {PC5} -> y e. NN0 )"),
        ("c3", "adantr", "c2", f"( {PD5} -> y e. NN0 )"),
        ("c4", "nconessuc", "", f"( y e. NN0 -> {ONES(Y1)} = "
         f"( 1 NCPair {OL} ) )"),
        ("c5", "syl", "c3 c4"),
        ("c6", "oveq1d", "c5", f"( {PD5} -> ( {ONES(Y1)} NCNth j ) = "
         f"( ( 1 NCPair {OL} ) NCNth j ) )"),
        ("c7", "nconescl", "", f"( y e. NN0 -> {OL} e. NN0 )"),
        ("c8", "syl", "c3 c7"),
        ("c9", "1nn0", ""),
        # case j = 0
        ("z1", "simpr", "", f"( {PZ} -> j = 0 )"),
        ("z2", "oveq2d", "z1", f"( {PZ} -> ( ( 1 NCPair {OL} ) NCNth j ) = "
         f"( ( 1 NCPair {OL} ) NCNth 0 ) )"),
        ("z3", "ncnthcons0", "", f"( ( 1 e. NN0 & {OL} e. NN0 ) -> "
         f"( ( 1 NCPair {OL} ) NCNth 0 ) = 1 )"),
        ("z4", "mpan", "c9 z3"),
        ("z5", "syl", "c8 z4"),
        ("z6", "adantr", "z5", f"( {PZ} -> ( ( 1 NCPair {OL} ) NCNth 0 ) "
         "= 1 )"),
        ("z7", "adantr", "c6", f"( {PZ} -> ( {ONES(Y1)} NCNth j ) = "
         f"( ( 1 NCPair {OL} ) NCNth j ) )"),
        ("z8", "3eqtrd", "z7 z2 z6"),
        ("z9a", "nn0p1nn", "", f"( y e. NN0 -> {Y1} e. NN )"),
        ("z9b", "nngt0", "", f"( {Y1} e. NN -> 0 < {Y1} )"),
        ("z9c", "syl", "z9a z9b"),
        ("z9d", "syl", "c3 z9c"),
        ("z9e", "adantr", "z9d", f"( {PZ} -> 0 < {Y1} )"),
        ("z9f", "breq1d", "z1", f"( {PZ} -> ( j < {Y1} <-> 0 < {Y1} ) )"),
        ("z9", "mpbird", "z9e z9f"),
        ("z10", "iftrued", "z9", f"( {PZ} -> if ( j < {Y1} , 1 , 0 ) = 1 )"),
        ("zq", "eqtr4d", "z8 z10"),
        # case j =/= 0
        ("n0", "simpr", "", f"( {PN5} -> -. j = 0 )"),
        ("n1", "neqned", "n0"),
        ("n2", "adantr", "c1", f"( {PN5} -> j e. NN0 )"),
        ("n3", "elnnne0", "", "( j e. NN <-> ( j e. NN0 & j =/= 0 ) )"),
        ("n4", "sylanbrc", "n2 n1 n3"),
        ("n5a", "nnm1nn0", "", f"( j e. NN -> {JM} e. NN0 )"),
        ("n5", "syl", "n4 n5a"),
        ("n6a", "nn0cnd", "n2"),
        ("n6b", "1cnd", "", f"( {PN5} -> 1 e. CC )"),
        ("n6", "npcand", "n6a n6b", f"( {PN5} -> ( {JM} + 1 ) = j )"),
        ("n7", "oveq2d", "n6", f"( {PN5} -> ( ( 1 NCPair {OL} ) NCNth "
         f"( {JM} + 1 ) ) = ( ( 1 NCPair {OL} ) NCNth j ) )"),
        ("n8a", "ncnthconssuc", "", f"( ( 1 e. NN0 & {OL} e. NN0 & {JM} e. NN0 )"
         f" -> ( ( 1 NCPair {OL} ) NCNth ( {JM} + 1 ) ) = ( {OL} NCNth "
         f"{JM} ) )"),
        ("n8b", "mp3an1", "c9 n8a"),
        ("n8c", "adantr", "c8", f"( {PN5} -> {OL} e. NN0 )"),
        ("n8", "syl2anc", "n8c n5 n8b"),
        ("n9", "eqtr3d", "n7 n8"),
        ("r1", "oveq2", "", f"( i = {JM} -> ( {OL} NCNth i ) = "
         f"( {OL} NCNth {JM} ) )"),
        ("r2", "breq1", "", f"( i = {JM} -> ( i < y <-> {JM} < y ) )"),
        ("r3", "ifbid", "r2", f"( i = {JM} -> if ( i < y , 1 , 0 ) = "
         f"if ( {JM} < y , 1 , 0 ) )"),
        ("r4", "eqeq12d", "r1 r3"),
        ("r5", "rspcv", "r4", f"( {JM} e. NN0 -> ( {PO('y')} -> "
         f"( {OL} NCNth {JM} ) = if ( {JM} < y , 1 , 0 ) ) )"),
        ("r6", "simpllr", "", f"( {PN5} -> {PO('y')} )"),
        ("r7", "sylc", "n5 r6 r5"),
        ("l1", "nn0red", "n2"),
        ("l2", "1red", "", f"( {PN5} -> 1 e. RR )"),
        ("l3a", "adantr", "c3", f"( {PN5} -> y e. NN0 )"),
        ("l3", "nn0red", "l3a"),
        ("l4", "ltsubadd", "", f"( ( j e. RR & 1 e. RR & y e. RR ) -> "
         f"( {JM} < y <-> j < {Y1} ) )"),
        ("l5", "syl3anc", "l1 l2 l3 l4"),
        ("l6", "ifbid", "l5", f"( {PN5} -> if ( {JM} < y , 1 , 0 ) = "
         f"if ( j < {Y1} , 1 , 0 ) )"),
        ("n10", "adantr", "c6", f"( {PN5} -> ( {ONES(Y1)} NCNth j ) = "
         f"( ( 1 NCPair {OL} ) NCNth j ) )"),
        ("nq", "3eqtrd", "n10 n9 r7"),
        ("nq2", "eqtrd", "nq l6"),
        ("cs", "pm2.61dan", "zq nq2"),
        ("st1", "ralrimiva", "cs", f"( {PC5} -> {PO(Y1, 'j')} )"),
        ("cv1", "oveq2", "", f"( j = i -> ( {ONES(Y1)} NCNth j ) = "
         f"( {ONES(Y1)} NCNth i ) )"),
        ("cv2", "breq1", "", f"( j = i -> ( j < {Y1} <-> i < {Y1} ) )"),
        ("cv3", "ifbid", "cv2", f"( j = i -> if ( j < {Y1} , 1 , 0 ) = "
         f"if ( i < {Y1} , 1 , 0 ) )"),
        ("cv4", "eqeq12d", "cv1 cv3"),
        ("cv", "cbvralvw", "cv4", f"( {PO(Y1, 'j')} <-> {PO(Y1)} )"),
        ("step", "sylib", "st1 cv"),
        ("ind", "nn0indd", "hz hy hs hn base step"),
        ("t", "tru", ""),
        ("qed", "mpan", "t ind"),
    ],
    dv=["$d i j x y K $.", "$d i j x y u v $."],
)

KI = "( K e. NN0 & I e. NN0 )"
nconesnth = T(
    "nconesnth",
    "The entries of the code of a block of ` K ` ones:  ` 1 ` below ` K ` "
    "and ` 0 ` from ` K ` on.",
    f"( {KI} -> ( {ONES('K')} NCNth I ) = if ( I < K , 1 , 0 ) )",
    [
        ("a", "nconesnthlem", "", f"( K e. NN0 -> {PO('K')} )"),
        ("r1", "oveq2", "", f"( i = I -> ( {ONES('K')} NCNth i ) = "
         f"( {ONES('K')} NCNth I ) )"),
        ("r2", "breq1", "", "( i = I -> ( i < K <-> I < K ) )"),
        ("r3", "ifbid", "r2", "( i = I -> if ( i < K , 1 , 0 ) = "
         "if ( I < K , 1 , 0 ) )"),
        ("r4", "eqeq12d", "r1 r3"),
        ("b", "rspcv", "r4", f"( I e. NN0 -> ( {PO('K')} -> ( {ONES('K')} "
         "NCNth I ) = if ( I < K , 1 , 0 ) ) )"),
        ("c", "com12", "b"),
        ("d", "syl", "a c"),
        ("qed", "imp", "d"),
    ],
    dv=["$d i K $.", "$d i I $.", "$d i u v $."],
)

GO = M("( 1 NCPair ( NC2nd ` x ) )")
HO = M(ONES("m"), "m")
TK = "( T. & k e. NN0 )"
primrecncones = T(
    "primrecncones",
    "The code of a block of ` k ` ones, as a function of ` k ` , is "
    "primitive recursive.",
    PR(ONES("k"), "k"),
    [
        ("s1a", "0nn0", ""),
        ("s1", "a1i", "s1a", "( T. -> 0 e. NN0 )"),
        ("g1", "1nn0", ""),
        ("g2", "primrecmptconst", "", f"( 1 e. NN0 -> {PR('1')} )"),
        ("g3", "ax-mp", "g1 g2"),
        ("g4", "primrecmptid", "", PR("x")),
        ("g5", "primrecmpt2nd", "", f"( {PR('x')} -> {PR('( NC2nd ` x )')} )"),
        ("g6", "ax-mp", "g4 g5"),
        ("g7", "primrecmptpair", "", f"( ( {PR('1')} & "
         f"{PR('( NC2nd ` x )')} ) -> {GO} e. PrimRec )"),
        ("g8", "mp2an", "g3 g6 g7"),
        ("s2", "a1i", "g8", f"( T. -> {GO} e. PrimRec )"),
        ("f0", "eqid", "", f"{HO} = {HO}"),
        ("f1", "nconescl", "", f"( m e. NN0 -> {ONES('m')} e. NN0 )"),
        ("f2", "fmpti", "f0 f1", f"{HO} : NN0 --> NN0"),
        ("s3", "a1i", "f2", f"( T. -> {HO} : NN0 --> NN0 )"),
        ("v0", "fveq2", "", f"( m = 0 -> {ONES('m')} = {ONES('0')} )"),
        ("v1", "fvex", "", f"{ONES('0')} e. _V"),
        ("v2", "a1i", "v1", f"( T. -> {ONES('0')} e. _V )"),
        ("v3", "fvmptd3", "f0 v0 s1 v2"),
        ("v4", "ncones0", "", f"{ONES('0')} = 0"),
        ("s4", "eqtrdi", "v3 v4"),
        ("k0", "simpr", "", f"( {TK} -> k e. NN0 )"),
        ("k1a", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("k1", "syl", "k0 k1a"),
        ("w0", "fveq2", "", f"( m = ( k + 1 ) -> {ONES('m')} = "
         f"{ONES('( k + 1 )')} )"),
        ("w1", "fvex", "", f"{ONES('( k + 1 )')} e. _V"),
        ("w2", "a1i", "w1", f"( {TK} -> {ONES('( k + 1 )')} e. _V )"),
        ("w3", "fvmptd3", "f0 w0 k1 w2"),
        ("w4", "nconessuc", "", f"( k e. NN0 -> {ONES('( k + 1 )')} = "
         f"( 1 NCPair {ONES('k')} ) )"),
        ("w5", "syl", "k0 w4"),
        ("w6", "eqtrd", "w3 w5"),
        ("x0", "fveq2", "", f"( m = k -> {ONES('m')} = {ONES('k')} )"),
        ("x1", "fvex", "", f"{ONES('k')} e. _V"),
        ("x2", "a1i", "x1", f"( {TK} -> {ONES('k')} e. _V )"),
        ("x3", "fvmptd3", "f0 x0 k0 x2"),
        ("x4", "oveq2d", "x3", f"( {TK} -> ( k NCPair ( {HO} ` k ) ) = "
         f"( k NCPair {ONES('k')} ) )"),
        ("x5", "fveq2d", "x4", f"( {TK} -> ( {GO} ` ( k NCPair ( {HO} ` k ) "
         f") ) = ( {GO} ` ( k NCPair {ONES('k')} ) ) )"),
        ("y0", "eqid", "", f"{GO} = {GO}"),
        ("y1", "fveq2", "", f"( x = ( k NCPair {ONES('k')} ) -> ( NC2nd ` x )"
         f" = ( NC2nd ` ( k NCPair {ONES('k')} ) ) )"),
        ("y2", "oveq2d", "y1", f"( x = ( k NCPair {ONES('k')} ) -> "
         f"( 1 NCPair ( NC2nd ` x ) ) = ( 1 NCPair ( NC2nd ` ( k NCPair "
         f"{ONES('k')} ) ) ) )"),
        ("y3", "nconescl", "", f"( k e. NN0 -> {ONES('k')} e. NN0 )"),
        ("y4", "syl", "k0 y3"),
        ("y5", "ncpaircl", "", f"( ( k e. NN0 & {ONES('k')} e. NN0 ) -> "
         f"( k NCPair {ONES('k')} ) e. NN0 )"),
        ("y6", "syl2anc", "k0 y4 y5"),
        ("y7", "ovex", "", f"( 1 NCPair ( NC2nd ` ( k NCPair {ONES('k')} ) ) )"
         " e. _V"),
        ("y8", "a1i", "y7", f"( {TK} -> ( 1 NCPair ( NC2nd ` ( k NCPair "
         f"{ONES('k')} ) ) ) e. _V )"),
        ("y9", "fvmptd3", "y0 y2 y6 y8"),
        ("z0", "nc2ndpair", "", f"( ( k e. NN0 & {ONES('k')} e. NN0 ) -> "
         f"( NC2nd ` ( k NCPair {ONES('k')} ) ) = {ONES('k')} )"),
        ("z1", "syl2anc", "k0 y4 z0"),
        ("z2", "oveq2d", "z1", f"( {TK} -> ( 1 NCPair ( NC2nd ` ( k NCPair "
         f"{ONES('k')} ) ) ) = ( 1 NCPair {ONES('k')} ) )"),
        ("z3", "3eqtrd", "x5 y9 z2"),
        ("s5", "eqtr4d", "w6 z3"),
        ("r", "primrecmptrec1", "s1 s2 s3 s4 s5"),
        ("r2", "mptru", "r"),
        ("c0", "fveq2", "", f"( k = m -> {ONES('k')} = {ONES('m')} )"),
        ("c1", "cbvmptv", "c0", f"{M(ONES('k'), 'k')} = {HO}"),
        ("qed", "eqeltri", "c1 r2"),
    ],
    dv=["$d k m x u v $."],
)


P0 = "( ( Fun T & ran T C_ NN0 ) & K e. NN0 )"


def EF(v):
    """The table ` T ` restricted below ` v ` , with default ` K ` ."""
    return f"if ( n e. ( dom T i^i ( 0 ..^ {v} ) ) , ( T ` n ) , K )"


def tbeq(tag, v):
    """Steps ` tag ` : ` ( x = v -> ( PR(EF(x)) <-> PR(EF(v)) ) ) ` ."""
    return [
        (f"{tag}1", "oveq2", "", f"( x = {v} -> ( 0 ..^ x ) = ( 0 ..^ {v} ) )"),
        (f"{tag}2", "ineq2d", f"{tag}1", f"( x = {v} -> ( dom T i^i ( 0 ..^ x ) )"
         f" = ( dom T i^i ( 0 ..^ {v} ) ) )"),
        (f"{tag}3", "eleq2d", f"{tag}2", f"( x = {v} -> ( n e. ( dom T i^i "
         f"( 0 ..^ x ) ) <-> n e. ( dom T i^i ( 0 ..^ {v} ) ) ) )"),
        (f"{tag}4", "ifbid", f"{tag}3", f"( x = {v} -> {EF('x')} = {EF(v)} )"),
        (f"{tag}5", "mpteq2dv", f"{tag}4", f"( x = {v} -> {M(EF('x'), 'n')} = "
         f"{M(EF(v), 'n')} )"),
        (tag, "eleq1d", f"{tag}5", f"( x = {v} -> ( {PR(EF('x'), 'n')} <-> "
         f"{PR(EF(v), 'n')} ) )"),
    ]


VY = "if ( y e. dom T , ( T ` y ) , K )"
SY = f"( {P0} & y e. NN0 )"
SN = f"( {SY} & n e. NN0 )"
SZ = f"( {SN} & n = y )"
SW = f"( {SN} & -. n = y )"
IFY = f"if ( n = y , {VY} , {EF('y')} )"
CT = f"( {SY} & {PR(EF('y'), 'n')} )"
FZY = "( 0 ..^ ( y + 1 ) )"
primrecfinfnlem = T(
    "primrecfinfnlem",
    "Lemma for ~ primrecfinfn :  a function ` T ` with values in ` NN0 ` , "
    "restricted to ` ( 0 ..^ B ) ` and extended by the default ` K ` , is "
    "primitive recursive, by induction on ` B ` with ~ primrecmptifeq .",
    f"( ( {P0} & B e. NN0 ) -> {PR(EF('B'), 'n')} )",
    tbeq("hz", "0") + tbeq("hy", "y") + tbeq("hs", Y1) + tbeq("hn", "B") + [
        # base
        ("b1", "fzo0", "", "( 0 ..^ 0 ) = (/)"),
        ("b2", "ineq2i", "b1", "( dom T i^i ( 0 ..^ 0 ) ) = ( dom T i^i (/) )"),
        ("b3", "in0", "", "( dom T i^i (/) ) = (/)"),
        ("b4", "eqtri", "b2 b3"),
        ("b5", "eleq2i", "b4", "( n e. ( dom T i^i ( 0 ..^ 0 ) ) <-> "
         "n e. (/) )"),
        ("b6", "noel", "", "-. n e. (/)"),
        ("b7", "mtbir", "b6 b5"),
        ("b8", "iffalse", "", f"( -. n e. ( dom T i^i ( 0 ..^ 0 ) ) -> "
         f"{EF('0')} = K )"),
        ("b9", "ax-mp", "b7 b8"),
        ("b10", "a1i", "b9", f"( n e. NN0 -> {EF('0')} = K )"),
        ("b11", "mpteq2ia", "b10", f"{M(EF('0'), 'n')} = {M('K', 'n')}"),
        ("b12", "simpr", "", f"( {P0} -> K e. NN0 )"),
        ("b13", "primrecmptconst", "", f"( K e. NN0 -> {PR('K', 'n')} )"),
        ("b14", "syl", "b12 b13"),
        ("base", "eqeltrid", "b11 b14"),
        # value at y
        ("v1", "simpr", "", f"( {SY} -> y e. NN0 )"),
        ("v2", "simp-4l", "", f"( ( {SY} & y e. dom T ) -> Fun T )"),
        ("v3", "simpr", "", f"( ( {SY} & y e. dom T ) -> y e. dom T )"),
        ("v4", "fvelrn", "", "( ( Fun T & y e. dom T ) -> ( T ` y ) e. ran T )"),
        ("v5", "syl2anc", "v2 v3 v4"),
        ("v6", "simp-4r", "", f"( ( {SY} & y e. dom T ) -> ran T C_ NN0 )"),
        ("v7", "sseldd", "v6 v5"),
        ("v8", "simpllr", "", f"( ( {SY} & -. y e. dom T ) -> K e. NN0 )"),
        ("v9", "ifclda", "v7 v8", f"( {SY} -> {VY} e. NN0 )"),
        # case n = y
        ("q1", "simpr", "", f"( {SZ} -> n = y )"),
        ("q2a", "iftrue", "", f"( n = y -> {IFY} = {VY} )"),
        ("q2", "syl", "q1 q2a"),
        ("q3a", "simpllr", "", f"( {SZ} -> y e. NN0 )"),
        ("q3b", "fzonn0p1", "", f"( y e. NN0 -> y e. {FZY} )"),
        ("q3", "syl", "q3a q3b"),
        ("q4", "eqeltrd", "q1 q3"),
        ("q5", "biantrud", "q4", f"( {SZ} -> ( n e. dom T <-> ( n e. dom T & "
         f"n e. {FZY} ) ) )"),
        ("q6a", "elin", "", f"( n e. ( dom T i^i {FZY} ) <-> ( n e. dom T & "
         f"n e. {FZY} ) )"),
        ("q6", "bitr4di", "q5 q6a"),
        ("q7", "eleq1d", "q1", f"( {SZ} -> ( n e. dom T <-> y e. dom T ) )"),
        ("q8", "fveq2d", "q1", f"( {SZ} -> ( T ` n ) = ( T ` y ) )"),
        ("q9a", "bicomd", "q6"),
        ("q9", "bitrd", "q9a q7"),
        ("q10", "ifbieq1d", "q9 q8", f"( {SZ} -> {EF(Y1)} = {VY} )"),
        ("qz", "eqtr4d", "q2 q10"),
        # case n =/= y
        ("w1", "simpr", "", f"( {SW} -> -. n = y )"),
        ("w2a", "iffalse", "", f"( -. n = y -> {IFY} = {EF('y')} )"),
        ("w2", "syl", "w1 w2a"),
        ("w3a", "simpllr", "", f"( {SW} -> y e. NN0 )"),
        ("w3b", "elnn0uz", "", "( y e. NN0 <-> y e. ( ZZ>= ` 0 ) )"),
        ("w3c", "sylib", "w3a w3b"),
        ("w3d", "fzosplitsn", "", f"( y e. ( ZZ>= ` 0 ) -> {FZY} = "
         "( ( 0 ..^ y ) u. { y } ) )"),
        ("w3e", "syl", "w3c w3d"),
        ("w3", "eleq2d", "w3e", f"( {SW} -> ( n e. {FZY} <-> n e. "
         "( ( 0 ..^ y ) u. { y } ) ) )"),
        ("w4", "elun", "", "( n e. ( ( 0 ..^ y ) u. { y } ) <-> "
         "( n e. ( 0 ..^ y ) \\/ n e. { y } ) )"),
        ("w5a", "velsn", "", "( n e. { y } <-> n = y )"),
        ("w5", "orbi2i", "w5a", "( ( n e. ( 0 ..^ y ) \\/ n e. { y } ) <-> "
         "( n e. ( 0 ..^ y ) \\/ n = y ) )"),
        ("w6", "bitrdi", "w3 w4"),
        ("w7", "bitrdi", "w6 w5"),
        ("w8a", "biorf", "", "( -. n = y -> ( n e. ( 0 ..^ y ) <-> "
         "( n = y \\/ n e. ( 0 ..^ y ) ) ) )"),
        ("w8b", "orcom", "", "( ( n = y \\/ n e. ( 0 ..^ y ) ) <-> "
         "( n e. ( 0 ..^ y ) \\/ n = y ) )"),
        ("w8c", "bitrdi", "w8a w8b"),
        ("w8", "syl", "w1 w8c"),
        ("w9", "bitr4d", "w7 w8"),
        ("w10", "anbi2d", "w9", f"( {SW} -> ( ( n e. dom T & n e. {FZY} ) <-> "
         "( n e. dom T & n e. ( 0 ..^ y ) ) ) )"),
        ("w11a", "elin", "", f"( n e. ( dom T i^i ( 0 ..^ y ) ) <-> "
         "( n e. dom T & n e. ( 0 ..^ y ) ) )"),
        ("w11", "3bitr4g", "w10 q6a w11a"),
        ("w12", "ifbid", "w11", f"( {SW} -> {EF(Y1)} = {EF('y')} )"),
        ("qw", "eqtr4d", "w2 w12"),
        ("cs", "pm2.61dan", "qz qw"),
        ("mq", "mpteq2dva", "cs", f"( {SY} -> {M(IFY, 'n')} = "
         f"{M(EF(Y1), 'n')} )"),
        # primitive recursive
        ("p1", "primrecmptid", "", PR("n", "n")),
        ("p1a", "a1i", "p1", f"( {SY} -> {PR('n', 'n')} )"),
        ("p2a", "primrecmptconst", "", f"( y e. NN0 -> {PR('y', 'n')} )"),
        ("p2", "syl", "v1 p2a"),
        ("p3a", "primrecmptconst", "", f"( {VY} e. NN0 -> {PR(VY, 'n')} )"),
        ("p3", "syl", "v9 p3a"),
        ("p4", "jca", "p1a p2"),
        ("p5", "adantr", "p4", f"( {CT} -> ( {PR('n', 'n')} & "
         f"{PR('y', 'n')} ) )"),
        ("p6", "adantr", "p3", f"( {CT} -> {PR(VY, 'n')} )"),
        ("p7", "simpr", "", f"( {CT} -> {PR(EF('y'), 'n')} )"),
        ("p8", "jca", "p6 p7"),
        ("p9", "primrecmptifeq", "", f"( ( ( {PR('n', 'n')} & "
         f"{PR('y', 'n')} ) & ( {PR(VY, 'n')} & {PR(EF('y'), 'n')} ) ) -> "
         f"{PR(IFY, 'n')} )"),
        ("p10", "syl2anc", "p5 p8 p9"),
        ("p11", "adantr", "mq", f"( {CT} -> {M(IFY, 'n')} = "
         f"{M(EF(Y1), 'n')} )"),
        ("step", "eqeltrrd", "p11 p10", f"( {CT} -> {PR(EF(Y1), 'n')} )"),
        ("ind", "nn0indd", "hz hy hs hn base step"),
    ],
    dv=["$d n x y $.", "$d n x y T $.", "$d n x y K $.", "$d n x y B $."],
)

H0 = "( ( Fun T & T e. Fin ) & ( dom T C_ NN0 & ran T C_ NN0 ) & K e. NN0 )"
GOAL = "if ( n e. dom T , ( T ` n ) , K )"
EX0 = "A. x e. NN0 ( s < x -> x e/ dom T )"
DS = f"( ( {H0} & s e. NN0 ) & {EX0} )"
FS = f"( {DS} & z e. dom T )"
S1 = "( s + 1 )"
primrecfinfn = T(
    "primrecfinfn",
    "A finite function ` T ` from a set of nonnegative integers to "
    "nonnegative integers, extended by a default value ` K ` outside its "
    "domain, is primitive recursive.  This is used for transition tables "
    "of Turing machines.",
    f"( {H0} -> {PR(GOAL, 'n')} )",
    [
        ("a1", "simp1", "", f"( {H0} -> ( Fun T & T e. Fin ) )"),
        ("a2", "simpld", "a1"),
        ("a3", "simprd", "a1"),
        ("a4a", "dmfi", "", "( T e. Fin -> dom T e. Fin )"),
        ("a4", "syl", "a3 a4a"),
        ("b1", "simp2", "", f"( {H0} -> ( dom T C_ NN0 & ran T C_ NN0 ) )"),
        ("b2", "simpld", "b1"),
        ("b3", "simprd", "b1"),
        ("k", "simp3", "", f"( {H0} -> K e. NN0 )"),
        ("c1", "ssnn0fi", "", f"( dom T C_ NN0 -> ( dom T e. Fin <-> "
         f"E. s e. NN0 {EX0} ) )"),
        ("c2", "syl", "b2 c1"),
        ("c3", "mpbid", "a4 c2"),
        # dom T C_ ( 0 ..^ ( s + 1 ) )
        ("f1", "simpr", "", f"( {FS} -> z e. dom T )"),
        ("f2a", "ad3antrrr", "b2", f"( {FS} -> dom T C_ NN0 )"),
        ("f2", "sseldd", "f2a f1"),
        ("f3a", "breq2", "", "( x = z -> ( s < x <-> s < z ) )"),
        ("f3b", "neleq1", "", "( x = z -> ( x e/ dom T <-> z e/ dom T ) )"),
        ("f3c", "imbi12d", "f3a f3b"),
        ("f3d", "rspcv", "f3c", f"( z e. NN0 -> ( {EX0} -> ( s < z -> "
         "z e/ dom T ) ) )"),
        ("f3e", "simplr", "", f"( {FS} -> {EX0} )"),
        ("f3", "sylc", "f2 f3e f3d"),
        ("f4a", "df-nel", "", "( z e/ dom T <-> -. z e. dom T )"),
        ("f4b", "imbitrdi", "f3 f4a"),
        ("f4c", "con2d", "f4b"),
        ("f4", "mpd", "f1 f4c"),
        ("f5a", "nn0red", "f2"),
        ("f5b", "simpllr", "", f"( {FS} -> s e. NN0 )"),
        ("f5c", "nn0red", "f5b"),
        ("f5d", "lenltd", "f5a f5c", f"( {FS} -> ( z <_ s <-> -. s < z ) )"),
        ("f5", "mpbird", "f4 f5d"),
        ("f6a", "elfz2nn0", "", "( z e. ( 0 ... s ) <-> ( z e. NN0 & "
         "s e. NN0 & z <_ s ) )"),
        ("f6", "syl3anbrc", "f2 f5b f5 f6a"),
        ("f7a", "nn0zd", "f5b"),
        ("f7b", "fzval3", "", f"( s e. ZZ -> ( 0 ... s ) = ( 0 ..^ {S1} ) )"),
        ("f7c", "syl", "f7a f7b"),
        ("f7", "eleqtrd", "f6 f7c"),
        ("f8", "ex", "f7"),
        ("ss", "ssrdv", "f8", f"( {DS} -> dom T C_ ( 0 ..^ {S1} ) )"),
        ("g1", "dfss2", "", f"( dom T C_ ( 0 ..^ {S1} ) <-> ( dom T i^i "
         f"( 0 ..^ {S1} ) ) = dom T )"),
        ("g2", "sylib", "ss g1"),
        ("g3", "eleq2d", "g2", f"( {DS} -> ( n e. ( dom T i^i ( 0 ..^ {S1} ) ) "
         "<-> n e. dom T ) )"),
        ("g4", "ifbid", "g3", f"( {DS} -> {EF(S1)} = {GOAL} )"),
        ("g5", "mpteq2dv", "g4", f"( {DS} -> {M(EF(S1), 'n')} = "
         f"{M(GOAL, 'n')} )"),
        ("l1", "simpll", "", f"( {DS} -> {H0} )"),
        ("l2", "syl", "l1 a2"),
        ("l3", "syl", "l1 b3"),
        ("l4", "jca", "l2 l3"),
        ("l5", "syl", "l1 k"),
        ("l6", "jca", "l4 l5"),
        ("l7a", "simplr", "", f"( {DS} -> s e. NN0 )"),
        ("l7b", "peano2nn0", "", f"( s e. NN0 -> {S1} e. NN0 )"),
        ("l7", "syl", "l7a l7b"),
        ("l8", "primrecfinfnlem", "", f"( ( {P0} & {S1} e. NN0 ) -> "
         f"{PR(EF(S1), 'n')} )"),
        ("l9", "syl2anc", "l6 l7 l8"),
        ("l10", "eqeltrrd", "g5 l9"),
        ("l11", "ex", "l10"),
        ("l12", "rexlimdva", "l11"),
        ("qed", "mpd", "c3 l12"),
    ],
    dv=["$d n s x z $.", "$d n s x z T $.", "$d n s x z K $."],
)


def RB(n, i="i"):
    """The set of indices of entries equal to ` 1 ` ."""
    return f"{{ {i} e. NN0 | ( {n} NCNth {i} ) = 1 }}"


def CNT(n):
    return f"( # ` {RB(n)} )"


NIc = "( N e. NN0 & i e. NN0 )"
GC = f"( {NIc} & ( N NCNth i ) = 1 )"
ncnthcntss = T(
    "ncnthcntss",
    "The entries equal to ` 1 ` of the sequence coded by ` N ` have "
    "indices below ` N ` , see ~ ncnthfs .",
    f"( N e. NN0 -> {RB('N')} C_ ( 0 ..^ N ) )",
    [
        ("h1a", "ncnthfs", "", "( ( N e. NN0 & i e. NN0 & N <_ i ) -> "
         "( N NCNth i ) = 0 )"),
        ("h1", "3expa", "h1a"),
        ("h2a", "0ne1", ""),
        ("h2b", "a1i", "h2a", f"( ( {NIc} & N <_ i ) -> 0 =/= 1 )"),
        ("h2", "eqnetrd", "h1 h2b"),
        ("h3", "ex", "h2"),
        ("h4", "necon2bd", "h3"),
        ("i1", "simpr", "", f"( {NIc} -> i e. NN0 )"),
        ("i2", "nn0red", "i1"),
        ("n1", "simpl", "", f"( {NIc} -> N e. NN0 )"),
        ("n2", "nn0red", "n1"),
        ("h5", "ltnled", "i2 n2", f"( {NIc} -> ( i < N <-> -. N <_ i ) )"),
        ("h6", "sylibrd", "h4 h5"),
        ("h7", "imp", "h6"),
        ("j1", "adantr", "i1", f"( {GC} -> i e. NN0 )"),
        ("j2a", "nn0zd", "n1"),
        ("j2", "adantr", "j2a", f"( {GC} -> N e. ZZ )"),
        ("j3", "elfzo0z", "", "( i e. ( 0 ..^ N ) <-> ( i e. NN0 & N e. ZZ & "
         "i < N ) )"),
        ("j4", "syl3anbrc", "j1 j2 h7 j3"),
        ("j5", "ex", "j4"),
        ("j6", "ralrimiva", "j5", "( N e. NN0 -> A. i e. NN0 ( ( N NCNth i ) "
         "= 1 -> i e. ( 0 ..^ N ) ) )"),
        ("j7", "rabss", "", f"( {RB('N')} C_ ( 0 ..^ N ) <-> A. i e. NN0 "
         "( ( N NCNth i ) = 1 -> i e. ( 0 ..^ N ) ) )"),
        ("qed", "sylibr", "j6 j7"),
    ],
    dv=["$d i N $."],
)

ncnthcntfi = T(
    "ncnthcntfi",
    "The sequence coded by ` N ` has finitely many entries equal to ` 1 ` .",
    f"( N e. NN0 -> {RB('N')} e. Fin )",
    [
        ("a", "fzofi", "", "( 0 ..^ N ) e. Fin"),
        ("b", "ncnthcntss", "", f"( N e. NN0 -> {RB('N')} C_ ( 0 ..^ N ) )"),
        ("c", "ssfi", "", f"( ( ( 0 ..^ N ) e. Fin & {RB('N')} C_ ( 0 ..^ N ) )"
         f" -> {RB('N')} e. Fin )"),
        ("qed", "sylancr", "a b c"),
    ],
    dv=["$d i N $."],
)


def IF1(n, i):
    return f"if ( ( {n} NCNth {i} ) = 1 , 1 , 0 )"


NK = "( N e. NN0 & k e. ( 0 ..^ N ) )"
ncnthcnt = T(
    "ncnthcnt",
    "The number of entries equal to ` 1 ` of the sequence coded by ` N ` "
    "is a sum over the indices below ` N ` .",
    f"( N e. NN0 -> {CNT('N')} = sum_ i e. ( 0 ..^ N ) {IF1('N', 'i')} )",
    [
        ("a", "fzofi", "", "( 0 ..^ N ) e. Fin"),
        ("b", "ncnthcntss", "", f"( N e. NN0 -> {RB('N')} C_ ( 0 ..^ N ) )"),
        ("c", "sumhash", "", f"( ( ( 0 ..^ N ) e. Fin & {RB('N')} C_ "
         f"( 0 ..^ N ) ) -> sum_ k e. ( 0 ..^ N ) if ( k e. {RB('N')} , 1 , 0 )"
         f" = {CNT('N')} )"),
        ("d", "sylancr", "a b c"),
        ("e1", "oveq2", "", "( i = k -> ( N NCNth i ) = ( N NCNth k ) )"),
        ("e2", "eqeq1d", "e1", "( i = k -> ( ( N NCNth i ) = 1 <-> "
         "( N NCNth k ) = 1 ) )"),
        ("e3", "elrab", "e2", f"( k e. {RB('N')} <-> ( k e. NN0 & "
         "( N NCNth k ) = 1 ) )"),
        ("e4", "baib", "e3"),
        ("e5", "elfzonn0", "", "( k e. ( 0 ..^ N ) -> k e. NN0 )"),
        ("e6", "syl", "e5 e4"),
        ("e7", "ifbid", "e6", f"( k e. ( 0 ..^ N ) -> if ( k e. {RB('N')} , "
         f"1 , 0 ) = {IF1('N', 'k')} )"),
        ("e8", "sumeq2i", "e7", f"sum_ k e. ( 0 ..^ N ) if ( k e. {RB('N')} , "
         f"1 , 0 ) = sum_ k e. ( 0 ..^ N ) {IF1('N', 'k')}"),
        ("f1", "oveq2", "", "( k = i -> ( N NCNth k ) = ( N NCNth i ) )"),
        ("f2", "eqeq1d", "f1", "( k = i -> ( ( N NCNth k ) = 1 <-> "
         "( N NCNth i ) = 1 ) )"),
        ("f3", "ifbid", "f2", f"( k = i -> {IF1('N', 'k')} = "
         f"{IF1('N', 'i')} )"),
        ("f4", "cbvsumv", "f3", f"sum_ k e. ( 0 ..^ N ) {IF1('N', 'k')} = "
         f"sum_ i e. ( 0 ..^ N ) {IF1('N', 'i')}"),
        ("g", "eqtri", "e8 f4"),
        ("qed", "eqtr3di", "d g"),
    ],
    dv=["$d i k N $."],
)

FM = M(IF1("( NC1st ` m )", "( NC2nd ` m )"), "m")
XM = "( ( NC1st ` m ) NCNth ( NC2nd ` m ) )"
ES = f"sum_ i e. ( 0 ..^ {C2N} ) ( {FM} ` ( {C1N} NCPair i ) )"
X2 = "( ( x e. NN0 & x e. NN0 ) & n = ( x NCPair x ) )"
XI = f"( {X2} & i e. ( 0 ..^ x ) )"
PXI = "( x NCPair i )"
primrecncnt = T(
    "primrecncnt",
    "The number of entries equal to ` 1 ` of a coded sequence, as a "
    "function of the code, is primitive recursive, by ~ ncnthcnt and "
    "~ primrecbsum .",
    PR(CNT("n"), "n"),
    [
        ("a1", "primrecmptid", "", PR("m", "m")),
        ("a2a", "primrecmpt1st", "", f"( {PR('m', 'm')} -> "
         f"{PR('( NC1st ` m )', 'm')} )"),
        ("a2", "ax-mp", "a1 a2a"),
        ("a3a", "primrecmpt2nd", "", f"( {PR('m', 'm')} -> "
         f"{PR('( NC2nd ` m )', 'm')} )"),
        ("a3", "ax-mp", "a1 a3a"),
        ("a4a", "primrecmptncnth", "", f"( ( {PR('( NC1st ` m )', 'm')} & "
         f"{PR('( NC2nd ` m )', 'm')} ) -> {PR(XM, 'm')} )"),
        ("a4", "mp2an", "a2 a3 a4a"),
        ("a5a", "1nn0", ""),
        ("a5b", "primrecmptconst", "", f"( 1 e. NN0 -> {PR('1', 'm')} )"),
        ("a5", "ax-mp", "a5a a5b"),
        ("a6a", "0nn0", ""),
        ("a6b", "primrecmptconst", "", f"( 0 e. NN0 -> {PR('0', 'm')} )"),
        ("a6", "ax-mp", "a6a a6b"),
        ("a7", "primrecmptifeq", "", f"( ( ( {PR(XM, 'm')} & {PR('1', 'm')} ) "
         f"& ( {PR('1', 'm')} & {PR('0', 'm')} ) ) -> {FM} e. PrimRec )"),
        ("a8", "pm3.2i", "a4 a5"),
        ("a9", "pm3.2i", "a5 a6"),
        ("a10", "mp2an", "a8 a9 a7"),
        ("b1", "primrecbsum", "", f"( {FM} e. PrimRec -> {M(ES, 'n')} e. "
         "PrimRec )"),
        ("b", "ax-mp", "a10 b1"),
    ] + proj("p", X2, "x", "x") + [
        ("s1", "oveq2d", "p2", f"( {X2} -> ( 0 ..^ {C2N} ) = ( 0 ..^ x ) )"),
        ("s2", "sumeq1d", "s1", f"( {X2} -> {ES} = sum_ i e. ( 0 ..^ x ) "
         f"( {FM} ` ( {C1N} NCPair i ) ) )"),
        ("s3", "oveq1d", "p1", f"( {X2} -> ( {C1N} NCPair i ) = {PXI} )"),
        ("s4", "fveq2d", "s3", f"( {X2} -> ( {FM} ` ( {C1N} NCPair i ) ) = "
         f"( {FM} ` {PXI} ) )"),
        ("s5", "adantr", "s4", f"( {XI} -> ( {FM} ` ( {C1N} NCPair i ) ) = "
         f"( {FM} ` {PXI} ) )"),
        ("s6", "sumeq2dv", "s5", f"( {X2} -> sum_ i e. ( 0 ..^ x ) "
         f"( {FM} ` ( {C1N} NCPair i ) ) = sum_ i e. ( 0 ..^ x ) "
         f"( {FM} ` {PXI} ) )"),
        ("s7", "eqtrd", "s2 s6"),
        ("t0", "eqid", "", f"{FM} = {FM}"),
        ("t1", "fveq2", "", f"( m = {PXI} -> ( NC1st ` m ) = "
         f"( NC1st ` {PXI} ) )"),
        ("t2", "fveq2", "", f"( m = {PXI} -> ( NC2nd ` m ) = "
         f"( NC2nd ` {PXI} ) )"),
        ("t3", "oveq12d", "t1 t2", f"( m = {PXI} -> {XM} = ( ( NC1st ` {PXI} )"
         f" NCNth ( NC2nd ` {PXI} ) ) )"),
        ("t4", "eqeq1d", "t3", f"( m = {PXI} -> ( {XM} = 1 <-> "
         f"( ( NC1st ` {PXI} ) NCNth ( NC2nd ` {PXI} ) ) = 1 ) )"),
        ("t5", "ifbid", "t4", f"( m = {PXI} -> {IF1('( NC1st ` m )', '( NC2nd ` m )')} = "
         f"{IF1('( NC1st ` ' + PXI + ' )', '( NC2nd ` ' + PXI + ' )')} )"),
        ("t6", "simplll", "", f"( {XI} -> x e. NN0 )"),
        ("t7a", "simpr", "", f"( {XI} -> i e. ( 0 ..^ x ) )"),
        ("t7b", "elfzonn0", "", "( i e. ( 0 ..^ x ) -> i e. NN0 )"),
        ("t7", "syl", "t7a t7b"),
        ("t8a", "ncpaircl", "", f"( ( x e. NN0 & i e. NN0 ) -> {PXI} e. NN0 )"),
        ("t8", "syl2anc", "t6 t7 t8a"),
        ("t9a", "1nn0", ""),
        ("t9b", "0nn0", ""),
        ("t9c", "ifcli", "t9a t9b", f"{IF1('( NC1st ` ' + PXI + ' )', '( NC2nd ` ' + PXI + ' )')} e. NN0"),
        ("t9", "a1i", "t9c", f"( {XI} -> {IF1('( NC1st ` ' + PXI + ' )', '( NC2nd ` ' + PXI + ' )')} e. NN0 )"),
        ("t10", "fvmptd3", "t0 t5 t8 t9"),
        ("u1a", "nc1stpair", "", f"( ( x e. NN0 & i e. NN0 ) -> "
         f"( NC1st ` {PXI} ) = x )"),
        ("u1", "syl2anc", "t6 t7 u1a"),
        ("u2a", "nc2ndpair", "", f"( ( x e. NN0 & i e. NN0 ) -> "
         f"( NC2nd ` {PXI} ) = i )"),
        ("u2", "syl2anc", "t6 t7 u2a"),
        ("u3", "oveq12d", "u1 u2", f"( {XI} -> ( ( NC1st ` {PXI} ) NCNth "
         f"( NC2nd ` {PXI} ) ) = ( x NCNth i ) )"),
        ("u4", "eqeq1d", "u3", f"( {XI} -> ( ( ( NC1st ` {PXI} ) NCNth "
         f"( NC2nd ` {PXI} ) ) = 1 <-> ( x NCNth i ) = 1 ) )"),
        ("u5", "ifbid", "u4", f"( {XI} -> {IF1('( NC1st ` ' + PXI + ' )', '( NC2nd ` ' + PXI + ' )')} = "
         f"{IF1('x', 'i')} )"),
        ("u6", "eqtrd", "t10 u5"),
        ("u7", "sumeq2dv", "u6", f"( {X2} -> sum_ i e. ( 0 ..^ x ) "
         f"( {FM} ` {PXI} ) = sum_ i e. ( 0 ..^ x ) {IF1('x', 'i')} )"),
        ("u8", "eqtrd", "s7 u7"),
        ("v1", "simpll", "", f"( {X2} -> x e. NN0 )"),
        ("v2", "ncnthcnt", "", f"( x e. NN0 -> {CNT('x')} = sum_ i e. "
         f"( 0 ..^ x ) {IF1('x', 'i')} )"),
        ("v3", "syl", "v1 v2"),
        ("hq", "eqtr4d", "u8 v3"),
        ("w1", "primrecmptsb2", "hq", f"( ( {M(ES, 'n')} e. PrimRec & "
         f"{PR('x')} & {PR('x')} ) -> {PR(CNT('x'))} )"),
        ("w2", "primrecmptid", "", PR("x")),
        ("w3", "mp3an", "b w2 w2 w1"),
        ("c1", "oveq1", "", "( n = x -> ( n NCNth i ) = ( x NCNth i ) )"),
        ("c2", "eqeq1d", "c1", "( n = x -> ( ( n NCNth i ) = 1 <-> "
         "( x NCNth i ) = 1 ) )"),
        ("c3", "rabbidv", "c2", f"( n = x -> {RB('n')} = {RB('x')} )"),
        ("c4", "fveq2d", "c3", f"( n = x -> {CNT('n')} = {CNT('x')} )"),
        ("c5", "cbvmptv", "c4", f"{M(CNT('n'), 'n')} = {M(CNT('x'))}"),
        ("qed", "eqeltri", "c5 w3"),
    ],
    dv=["$d i m n x $."],
)

if10eq1 = T(
    "if10eq1",
    "A conditional of ` 1 ` and ` 0 ` is ` 1 ` exactly when its condition "
    "holds.",
    "( if ( ph , 1 , 0 ) = 1 <-> ph )",
    [
        ("a", "iffalse", "", "( -. ph -> if ( ph , 1 , 0 ) = 0 )"),
        ("b0", "0ne1", ""),
        ("b", "a1i", "b0", "( -. ph -> 0 =/= 1 )"),
        ("c", "eqnetrd", "a b"),
        ("d", "neneqd", "c"),
        ("e", "con4i", "d"),
        ("f", "iftrue", "", "( ph -> if ( ph , 1 , 0 ) = 1 )"),
        ("qed", "impbii", "e f"),
    ],
)

OK_ = ONES("K")
KZ = "( K e. NN0 & z e. NN0 )"
nconescnt = T(
    "nconescnt",
    "The code of a block of ` K ` ones has exactly ` K ` entries equal to "
    "` 1 ` .",
    f"( K e. NN0 -> {CNT(OK_)} = K )",
    [
        ("e0a", "oveq2", "", f"( i = z -> ( {OK_} NCNth i ) = "
         f"( {OK_} NCNth z ) )"),
        ("e0", "eqeq1d", "e0a", f"( i = z -> ( ( {OK_} NCNth i ) = 1 <-> "
         f"( {OK_} NCNth z ) = 1 ) )"),
        ("e1", "elrab", "e0", f"( z e. {RB(OK_)} <-> ( z e. NN0 & "
         f"( {OK_} NCNth z ) = 1 ) )"),
        ("e2a", "nconesnth", "", f"( {KZ} -> ( {OK_} NCNth z ) = "
         "if ( z < K , 1 , 0 ) )"),
        ("e2b", "eqeq1d", "e2a", f"( {KZ} -> ( ( {OK_} NCNth z ) = 1 <-> "
         "if ( z < K , 1 , 0 ) = 1 ) )"),
        ("e2c", "if10eq1", "", "( if ( z < K , 1 , 0 ) = 1 <-> z < K )"),
        ("e2", "bitrdi", "e2b e2c"),
        ("e3", "pm5.32da", "e2", f"( K e. NN0 -> ( ( z e. NN0 & ( {OK_} NCNth "
         "z ) = 1 ) <-> ( z e. NN0 & z < K ) ) )"),
        ("e4a", "nn0z", "", "( K e. NN0 -> K e. ZZ )"),
        ("e4b", "biantrurd", "e4a", "( K e. NN0 -> ( z < K <-> ( K e. ZZ & "
         "z < K ) ) )"),
        ("e4c", "anbi2d", "e4b", "( K e. NN0 -> ( ( z e. NN0 & z < K ) <-> "
         "( z e. NN0 & ( K e. ZZ & z < K ) ) ) )"),
        ("e4d", "elfzo0z", "", "( z e. ( 0 ..^ K ) <-> ( z e. NN0 & K e. ZZ & "
         "z < K ) )"),
        ("e4e", "3anass", "", "( ( z e. NN0 & K e. ZZ & z < K ) <-> "
         "( z e. NN0 & ( K e. ZZ & z < K ) ) )"),
        ("e4f", "bitri", "e4d e4e"),
        ("e4", "bitr4di", "e4c e4f"),
        ("e5", "bitrd", "e3 e4"),
        ("e6", "bitrid", "e1 e5", f"( K e. NN0 -> ( z e. {RB(OK_)} <-> "
         "z e. ( 0 ..^ K ) ) )"),
        ("e7", "eqrdv", "e6"),
        ("e8", "fveq2d", "e7", f"( K e. NN0 -> {CNT(OK_)} = "
         "( # ` ( 0 ..^ K ) ) )"),
        ("e9", "hashfzo0", "", "( K e. NN0 -> ( # ` ( 0 ..^ K ) ) = K )"),
        ("qed", "eqtrd", "e8 e9"),
    ],
    dv=["$d i z K $.", "$d i z u v $."],
)

ALL = [ncnthval, ncnthitcl, ncnthcl, ncnth0, ncnthitsuc, ncnthsuc,
       ncnthcons0, ncnthconssuc, nc2ndlt, ncnthitle, ncnthit0, ncnthfs,
       ncnthz, ncntheqlem, ncntheq, primrecncnth, primrecmptncnth,
       nconeslemov, ncones0, nconessuc, nconescl, nconesnthlem, nconesnth,
       primrecncones, primrecfinfnlem, primrecfinfn, ncnthcntss, ncnthcntfi,
       ncnthcnt, primrecncnt, if10eq1, nconescnt]
