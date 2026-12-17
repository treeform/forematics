"""A library for primitive recursive functions: substitution forms,
definition by cases, comparisons, primitive recursion in a convenient form,
bounded sums and bounded search."""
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


SUC = "( n e. NN0 |-> ( n + 1 ) )"
C1N, C2N = "( NC1st ` n )", "( NC2nd ` n )"
MA, MB, MC, MD = M("A"), M("B"), M("C"), M("D")


def inn0(tag, ph, px, a, src):
    """Steps ` tag ` : ` ( px -> a e. NN0 ) ` from ` src ` :
    ` ( ph -> ( x e. NN0 |-> a ) e. PrimRec ) ` ."""
    m = M(a)
    return [
        (f"{tag}p", "primrecf", "", f"( {m} e. PrimRec -> {m} : NN0 --> NN0 )"),
        (f"{tag}q", "syl", f"{src} {tag}p"),
        (f"{tag}0", "eqid", "", f"{m} = {m}"),
        (f"{tag}1", "fmpt", f"{tag}0", f"( A. x e. NN0 {a} e. NN0 <-> "
         f"{m} : NN0 --> NN0 )"),
        (f"{tag}2", "sylibr", f"{tag}q {tag}1"),
        (tag, "r19.21bi", f"{tag}2", f"( {px} -> {a} e. NN0 )"),
    ]


def nfs(tag, maps):
    """Steps proving ` F/ x ` of the conjunction of ` m e. PrimRec ` for the
    mappings in ` maps ` (1, 2 or 3 of them, or a pair of pairs)."""
    out = []
    names = []
    for i, m in enumerate(maps):
        out += [
            (f"{tag}m{i}", "nfmpt1", "", f"F/_ x {m}"),
            (f"{tag}e{i}", "nfel1", f"{tag}m{i}", f"F/ x {m} e. PrimRec"),
        ]
        names.append(f"{tag}e{i}")
    if len(maps) == 1:
        out.append((tag, "nfel1", f"{tag}m0", f"F/ x {maps[0]} e. PrimRec"))
    elif len(maps) == 2:
        out.append((tag, "nfan", " ".join(names)))
    elif len(maps) == 3:
        out.append((tag, "nf3an", " ".join(names)))
    else:
        out += [
            (f"{tag}l", "nfan", f"{names[0]} {names[1]}"),
            (f"{tag}r", "nfan", f"{names[2]} {names[3]}"),
            (tag, "nfan", f"{tag}l {tag}r"),
        ]
    return out


def conv(tag, ph, maps, src, eq, lhs, rhs):
    """Steps ` tag ` : ` ( ph -> ( x e. NN0 |-> rhs ) e. PrimRec ) ` from
    ` src ` : ` ( ph -> ( x e. NN0 |-> lhs ) e. PrimRec ) ` and ` eq ` :
    ` ( ( ph /\\ x e. NN0 ) -> lhs = rhs ) ` ."""
    return nfs(f"{tag}n", maps) + [
        (f"{tag}w", "mpteq2da", f"{tag}n {eq}", f"( {ph} -> {M(lhs)} = "
         f"{M(rhs)} )"),
        (tag, "eqeltrrd", f"{tag}w {src}"),
    ]


primrecmptid = T(
    "primrecmptid",
    "The identity function on ` NN0 ` , written as a mapping, is primitive "
    "recursive.",
    PR("x"),
    [
        ("a", "primrecid", ""),
        ("b", "mptresid", "", f"( _I |` NN0 ) = {M('x')}"),
        ("qed", "eqeltrri", "b a"),
    ],
)

primrecmptconst = T(
    "primrecmptconst",
    "A constant function on ` NN0 ` , written as a mapping, is primitive "
    "recursive.",
    f"( K e. NN0 -> {PR('K')} )",
    [
        ("a", "primrecconst", "", "( K e. NN0 -> ( NN0 X. { K } ) e. PrimRec )"),
        ("b", "fconstmpt", "", f"( NN0 X. {{ K }} ) = {M('K')}"),
        ("c", "eleq1i", "b", f"( ( NN0 X. {{ K }} ) e. PrimRec <-> {PR('K')} )"),
        ("qed", "sylib", "a c"),
    ],
    dv=["$d x K $."],
)

FE = M("E", "n")
PH1 = f"( {FE} e. PrimRec & {MA} e. PrimRec )"
PX1 = f"( {PH1} & x e. NN0 )"
Q1 = "( A e. NN0 & C e. _V )"
primrecmptsb1 = T(
    "primrecmptsb1",
    "Substitution of a primitive recursive function given by a mapping into "
    "a primitive recursive function given by a mapping.  This is the "
    "workhorse for showing that mappings are primitive recursive.  The "
    "hypothesis may use that ` A ` is a nonnegative integer.",
    f"( {PH1} -> {PR('C')} )",
    [
        ("c0", "primrecmptco", "", f"( ( {MA} e. PrimRec & {FE} e. PrimRec ) -> "
         f"{M('( ' + FE + ' ` A )')} e. PrimRec )"),
        ("c1", "ancoms", "c0"),
        ("q1", "eqidd", "", f"( {Q1} -> {FE} = {FE} )"),
        ("q2", "adantlr", "h", f"( ( {Q1} & n = A ) -> E = C )"),
        ("q3", "simpl", "", f"( {Q1} -> A e. NN0 )"),
        ("q4", "simpr", "", f"( {Q1} -> C e. _V )"),
        ("fv", "fvmptd", "q1 q2 q3 q4"),
        ("m1", "simpr", "", f"( {PH1} -> {MA} e. PrimRec )"),
    ] + inn0("v", PH1, PX1, "A", "m1") + [
        ("f1", "simpl", "", f"( {PH1} -> {FE} e. PrimRec )"),
        ("f2", "primrecf", "", f"( {FE} e. PrimRec -> {FE} : NN0 --> NN0 )"),
        ("f3", "syl", "f1 f2"),
        ("f4", "eqid", "", f"{FE} = {FE}"),
        ("f5", "fmpt", "f4", f"( A. n e. NN0 E e. NN0 <-> {FE} : NN0 --> NN0 )"),
        ("f6", "sylibr", "f3 f5"),
        ("f7", "adantr", "f6", f"( {PX1} -> A. n e. NN0 E e. NN0 )"),
        ("r0", "id", "", "( A e. NN0 -> A e. NN0 )"),
        ("r1", "eleq1d", "h", "( ( A e. NN0 & n = A ) -> ( E e. NN0 <-> "
         "C e. NN0 ) )"),
        ("r2", "rspcdv", "r0 r1"),
        ("r3", "syl", "v r2"),
        ("r4", "mpd", "f7 r3"),
        ("r5", "elex", "", "( C e. NN0 -> C e. _V )"),
        ("r6", "syl", "r4 r5"),
        ("q5", "jca", "v r6"),
        ("q6", "syl", "q5 fv"),
        ("n1", "nfmpt1", "", f"F/_ x {MA}"),
        ("n2", "nfel1", "n1", f"F/ x {MA} e. PrimRec"),
        ("n3", "nfv", "", f"F/ x {FE} e. PrimRec"),
        ("n4", "nfan", "n3 n2"),
        ("w", "mpteq2da", "n4 q6", f"( {PH1} -> {M('( ' + FE + ' ` A )')} = "
         f"{MC} )"),
        ("qed", "eqeltrrd", "w c1"),
    ],
    hyps=[("h", "( ( A e. NN0 & n = A ) -> E = C )")],
    dv=["$d n x $.", "$d n A $.", "$d n C $.", "$d x E $."],
)

CTX2 = "( ( A e. NN0 & B e. NN0 ) & n = ( A NCPair B ) )"
PH2 = f"( {FE} e. PrimRec & {MA} e. PrimRec & {MB} e. PrimRec )"
primrecmptsb2 = T(
    "primrecmptsb2",
    "Substitution of two primitive recursive functions given by mappings "
    "into a primitive recursive function of a pair, see ~ primrecmptsb1 .  "
    "The hypothesis may use that ` A ` and ` B ` are nonnegative integers.",
    f"( {PH2} -> {PR('C')} )",
    [
        ("a1", "ncpairnn0b", "", "( ( A NCPair B ) e. NN0 <-> "
         "( A e. NN0 & B e. NN0 ) )"),
        ("h2", "sylanb", "a1 h"),
        ("s", "primrecmptsb1", "h2", f"( ( {FE} e. PrimRec & "
         f"{PR('( A NCPair B )')} ) -> {PR('C')} )"),
        ("p", "primrecmptpair", "", f"( ( {MA} e. PrimRec & {MB} e. PrimRec ) "
         f"-> {PR('( A NCPair B )')} )"),
        ("t", "sylan2", "p s"),
        ("qed", "3impb", "t"),
    ],
    hyps=[("h", f"( {CTX2} -> E = C )")],
    dv=["$d n x $.", "$d n A $.", "$d n B $.", "$d n C $.", "$d x E $."],
)


def proj(tag, ctx=CTX2, a="A", b="B"):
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


def opn(o):
    return f"( {M('( ' + C1N + ' ' + o + ' ' + C2N + ' )', 'n')} e. PrimRec )"


DVOP = ["$d n x $.", "$d n A $.", "$d n B $."]
primrecmptop = T(
    "primrecmptop",
    "Substitution of two primitive recursive functions given by mappings "
    "into a primitive recursive binary operation, read as a function of the "
    "Cantor pair of its arguments.",
    f"( ( {M('( ' + C1N + ' F ' + C2N + ' )', 'n')} e. PrimRec & "
    f"{MA} e. PrimRec & {MB} e. PrimRec ) -> {PR('( A F B )')} )",
    proj("p") + [
        ("e", "oveq12d", "p1 p2", f"( {CTX2} -> ( {C1N} F {C2N} ) = "
         "( A F B ) )"),
        ("qed", "primrecmptsb2", "e", f"( ( {M('( ' + C1N + ' F ' + C2N + ' )', 'n')} "
         f"e. PrimRec & {MA} e. PrimRec & {MB} e. PrimRec ) -> "
         f"{PR('( A F B )')} )"),
    ],
    dv=DVOP + ["$d n F $.", "$d x F $."],
)


def binop(label, o, src, text):
    e = M('( ' + C1N + ' ' + o + ' ' + C2N + ' )', 'n')
    return T(
        label, text,
        f"( ( {MA} e. PrimRec & {MB} e. PrimRec ) -> {PR('( A ' + o + ' B )')} )",
        [
            ("a", src, "", f"{e} e. PrimRec"),
            ("b", "primrecmptop", "", f"( ( {e} e. PrimRec & {MA} e. PrimRec & "
             f"{MB} e. PrimRec ) -> {PR('( A ' + o + ' B )')} )"),
            ("qed", "mp3an1", "a b"),
        ],
        dv=DVOP,
    )


primrecmptadd = binop(
    "primrecmptadd", "+", "primrecadd",
    "The sum of two primitive recursive functions given by mappings is "
    "primitive recursive.")
primrecmptmul = binop(
    "primrecmptmul", "x.", "primrecmul",
    "The product of two primitive recursive functions given by mappings is "
    "primitive recursive.")


def sbn(a, b):
    return f"if ( {a} <_ {b} , 0 , ( {a} - {b} ) )"


SBN = sbn(C1N, C2N)
SAB = sbn("A", "B")
primrecmptsub = T(
    "primrecmptsub",
    "The truncated difference of two primitive recursive functions given by "
    "mappings is primitive recursive.",
    f"( ( {MA} e. PrimRec & {MB} e. PrimRec ) -> {PR(SAB)} )",
    proj("p") + [
        ("e1", "breq12d", "p1 p2", f"( {CTX2} -> ( {C1N} <_ {C2N} <-> "
         "A <_ B ) )"),
        ("e2", "oveq12d", "p1 p2", f"( {CTX2} -> ( {C1N} - {C2N} ) = "
         "( A - B ) )"),
        ("e", "ifbieq2d", "e1 e2", f"( {CTX2} -> {SBN} = {SAB} )"),
        ("b", "primrecmptsb2", "e", f"( ( {M(SBN, 'n')} e. PrimRec & "
         f"{MA} e. PrimRec & {MB} e. PrimRec ) -> {PR(SAB)} )"),
        ("a", "primrecsub", "", f"{M(SBN, 'n')} e. PrimRec"),
        ("qed", "mp3an1", "a b"),
    ],
    dv=DVOP,
)

primrecmptsuc = T(
    "primrecmptsuc",
    "The successor of a primitive recursive function given by a mapping is "
    "primitive recursive.",
    f"( {MA} e. PrimRec -> {PR('( A + 1 )')} )",
    [
        ("a", "oveq1", "", "( n = A -> ( n + 1 ) = ( A + 1 ) )"),
        ("b", "adantl", "a", "( ( A e. NN0 & n = A ) -> ( n + 1 ) = "
         "( A + 1 ) )"),
        ("c", "primrecmptsb1", "b", f"( ( {SUC} e. PrimRec & {MA} e. PrimRec ) "
         f"-> {PR('( A + 1 )')} )"),
        ("d", "primrecsuc", "", f"{SUC} e. PrimRec"),
        ("qed", "mpan", "d c"),
    ],
    dv=["$d n x $.", "$d n A $."],
)


def unp(label, f, src, which):
    return T(
        label,
        f"The {which} component of the unpairing of a primitive recursive "
        "function given by a mapping is primitive recursive.",
        f"( {MA} e. PrimRec -> {PR('( ' + f + ' ` A )')} )",
        [
            ("a", src, ""),
            ("b", "primrecmptco", "", f"( ( {MA} e. PrimRec & {f} e. PrimRec ) "
             f"-> {PR('( ' + f + ' ` A )')} )"),
            ("qed", "mpan2", "a b"),
        ],
    )


primrecmpt1st = unp("primrecmpt1st", "NC1st", "primrec1st", "first")
primrecmpt2nd = unp("primrecmpt2nd", "NC2nd", "primrec2nd", "second")


RR = "( F prRec G )"
primrecmptrec = T(
    "primrecmptrec",
    "Primitive recursion in a convenient form:  a function from ` NN0 ` to "
    "` NN0 ` that satisfies the recursion equations of ~ df-prrec for two "
    "primitive recursive functions ` F ` and ` G ` is primitive recursive, "
    "by ~ prrecuniq and ~ primrecrec .",
    "( ph -> H e. PrimRec )",
    [
        ("f0", "primrecf", "", "( F e. PrimRec -> F : NN0 --> NN0 )"),
        ("f1", "syl", "r1 f0"),
        ("g0", "primrecf", "", "( G e. PrimRec -> G : NN0 --> NN0 )"),
        ("g1", "syl", "r2 g0"),
        ("u", "prrecuniq", "f1 g1 r3 r4 successorrecursion"),
        ("p", "primrecrec", "", f"( ( F e. PrimRec & G e. PrimRec ) -> "
         f"{RR} e. PrimRec )"),
        ("p2", "syl2anc", "r1 r2 p"),
        ("qed", "eqeltrrd", "u p2"),
    ],
    hyps=[
        ("r1", "( ph -> F e. PrimRec )"),
        ("r2", "( ph -> G e. PrimRec )"),
        ("r3", "( ph -> H : NN0 --> NN0 )"),
        ("r4", "( ( ph & a e. NN0 ) -> ( H ` ( a NCPair 0 ) ) = ( F ` a ) )"),
        ("successorrecursion", "( ( ph & a e. NN0 & k e. NN0 ) -> ( H ` ( a NCPair "
         "( k + 1 ) ) ) = ( G ` ( a NCPair ( k NCPair ( H ` ( a NCPair k ) ) "
         ") ) ) )"),
    ],
    dv=["$d a k $.", "$d a k ph $.", "$d a k F $.", "$d a k G $.",
        "$d a k H $."],
)

H2 = "( H o. NC2nd )"
G2 = "( G o. NC2nd )"
F0 = "( NN0 X. { C } )"
PA = "( ph & a e. NN0 )"
XK = "( ph & a e. NN0 & k e. NN0 )"
P0 = M("( 0 NCPair x )")
HAK2 = f"( {H2} ` ( a NCPair k ) )"
W2 = f"( k NCPair {HAK2} )"
Z2 = f"( a NCPair {W2} )"
PK1 = "( a NCPair ( k + 1 ) )"
GK = "( G ` ( k NCPair ( H ` k ) ) )"
PX = "( ph & x e. NN0 )"
primrecmptrec1 = T(
    "primrecmptrec1",
    "Primitive recursion of one argument:  a function ` H ` from ` NN0 ` to "
    "` NN0 ` with ` ( H `` 0 ) = C ` and ` ( H `` ( k + 1 ) ) ` equal to ` G ` "
    "at the pair of ` k ` and ` ( H `` k ) ` , for a primitive recursive "
    "` G ` , is primitive recursive.",
    "( ph -> H e. PrimRec )",
    [
        ("c2f", "nc2ndf", ""),
        ("t1a", "primrecconst", "", f"( C e. NN0 -> {F0} e. PrimRec )"),
        ("t1", "syl", "s1 t1a"),
        ("t2a", "primrecco", "", f"( ( G e. PrimRec & NC2nd e. PrimRec ) -> "
         f"{G2} e. PrimRec )"),
        ("t2b", "primrec2nd", ""),
        ("t2c", "mpan2", "t2b t2a"),
        ("t2", "syl", "s2 t2c"),
        ("t3a", "fco", "", f"( ( H : NN0 --> NN0 & NC2nd : NN0 --> NN0 ) -> "
         f"{H2} : NN0 --> NN0 )"),
        ("t3b", "mpan2", "c2f t3a"),
        ("t3", "syl", "s3 t3b"),
        # base case
        ("a0", "simpr", "", f"( {PA} -> a e. NN0 )"),
        ("az", "0nn0", ""),
        ("az1", "a1i", "az", f"( {PA} -> 0 e. NN0 )"),
        ("ap0", "ncpaircl", "", "( ( a e. NN0 & 0 e. NN0 ) -> ( a NCPair 0 ) "
         "e. NN0 )"),
        ("ap", "syl2anc", "a0 az1 ap0"),
        ("ac", "a1i", "c2f", f"( {PA} -> NC2nd : NN0 --> NN0 )"),
        ("av0", "fvco3", "", f"( ( NC2nd : NN0 --> NN0 & ( a NCPair 0 ) e. NN0 )"
         f" -> ( {H2} ` ( a NCPair 0 ) ) = ( H ` ( NC2nd ` ( a NCPair 0 ) ) ) )"),
        ("av1", "syl2anc", "ac ap av0"),
        ("av2", "nc2ndpair", "", "( ( a e. NN0 & 0 e. NN0 ) -> "
         "( NC2nd ` ( a NCPair 0 ) ) = 0 )"),
        ("av3", "syl2anc", "a0 az1 av2"),
        ("av4", "fveq2d", "av3", f"( {PA} -> ( H ` ( NC2nd ` ( a NCPair 0 ) ) )"
         " = ( H ` 0 ) )"),
        ("av5", "adantr", "s4", f"( {PA} -> ( H ` 0 ) = C )"),
        ("av6", "3eqtrd", "av1 av4 av5"),
        ("av7", "adantr", "s1", f"( {PA} -> C e. NN0 )"),
        ("av8", "fvconst2g", "", f"( ( C e. NN0 & a e. NN0 ) -> ( {F0} ` a ) "
         "= C )"),
        ("av9", "syl2anc", "av7 a0 av8"),
        ("t4", "eqtr4d", "av6 av9"),
        # step
        ("x1", "simp1", "", f"( {XK} -> ph )"),
        ("x2", "simp2", "", f"( {XK} -> a e. NN0 )"),
        ("x3", "simp3", "", f"( {XK} -> k e. NN0 )"),
        ("xc", "a1i", "c2f", f"( {XK} -> NC2nd : NN0 --> NN0 )"),
        ("k1a", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("k1", "syl", "x3 k1a"),
        ("y1a", "ncpaircl", "", "( ( a e. NN0 & k e. NN0 ) -> ( a NCPair k ) "
         "e. NN0 )"),
        ("y1", "syl2anc", "x2 x3 y1a"),
        ("y2a", "fvco3", "", f"( ( NC2nd : NN0 --> NN0 & ( a NCPair k ) e. NN0 )"
         f" -> {HAK2} = ( H ` ( NC2nd ` ( a NCPair k ) ) ) )"),
        ("y2", "syl2anc", "xc y1 y2a"),
        ("y3a", "nc2ndpair", "", "( ( a e. NN0 & k e. NN0 ) -> "
         "( NC2nd ` ( a NCPair k ) ) = k )"),
        ("y3", "syl2anc", "x2 x3 y3a"),
        ("y3b", "fveq2d", "y3", f"( {XK} -> ( H ` ( NC2nd ` ( a NCPair k ) ) )"
         " = ( H ` k ) )"),
        ("y4", "eqtrd", "y2 y3b"),
        ("y5a", "syl", "x1 s3"),
        ("y5b", "ffvelcdm", "", "( ( H : NN0 --> NN0 & k e. NN0 ) -> "
         "( H ` k ) e. NN0 )"),
        ("y5", "syl2anc", "y5a x3 y5b"),
        ("y6", "eqeltrd", "y4 y5"),
        ("y7a", "ncpaircl", "", f"( ( k e. NN0 & {HAK2} e. NN0 ) -> {W2} "
         "e. NN0 )"),
        ("y7", "syl2anc", "x3 y6 y7a"),
        ("y8a", "ncpaircl", "", f"( ( a e. NN0 & {W2} e. NN0 ) -> {Z2} "
         "e. NN0 )"),
        ("y8", "syl2anc", "x2 y7 y8a"),
        ("y9a", "fvco3", "", f"( ( NC2nd : NN0 --> NN0 & {Z2} e. NN0 ) -> "
         f"( {G2} ` {Z2} ) = ( G ` ( NC2nd ` {Z2} ) ) )"),
        ("y9", "syl2anc", "xc y8 y9a"),
        ("y10a", "nc2ndpair", "", f"( ( a e. NN0 & {W2} e. NN0 ) -> "
         f"( NC2nd ` {Z2} ) = {W2} )"),
        ("y10", "syl2anc", "x2 y7 y10a"),
        ("y11", "oveq2d", "y4", f"( {XK} -> {W2} = ( k NCPair ( H ` k ) ) )"),
        ("y12", "eqtrd", "y10 y11"),
        ("y13", "fveq2d", "y12", f"( {XK} -> ( G ` ( NC2nd ` {Z2} ) ) = {GK} )"),
        ("y14", "eqtrd", "y9 y13"),
        ("l1a", "ncpaircl", "", f"( ( a e. NN0 & ( k + 1 ) e. NN0 ) -> {PK1} "
         "e. NN0 )"),
        ("l1", "syl2anc", "x2 k1 l1a"),
        ("l2a", "fvco3", "", f"( ( NC2nd : NN0 --> NN0 & {PK1} e. NN0 ) -> "
         f"( {H2} ` {PK1} ) = ( H ` ( NC2nd ` {PK1} ) ) )"),
        ("l2", "syl2anc", "xc l1 l2a"),
        ("l3a", "nc2ndpair", "", f"( ( a e. NN0 & ( k + 1 ) e. NN0 ) -> "
         f"( NC2nd ` {PK1} ) = ( k + 1 ) )"),
        ("l3", "syl2anc", "x2 k1 l3a"),
        ("l4", "fveq2d", "l3", f"( {XK} -> ( H ` ( NC2nd ` {PK1} ) ) = "
         "( H ` ( k + 1 ) ) )"),
        ("l5", "syl2anc", "x1 x3 s5"),
        ("l6", "3eqtrd", "l2 l4 l5"),
        ("t5", "eqtr4d", "l6 y14"),
        ("r", "primrecmptrec", "t1 t2 t3 t4 t5"),
        # back to one argument
        ("e0a", "primrecmptpair", "", f"( ( {M('0')} e. PrimRec & {M('x')} e. "
         f"PrimRec ) -> {P0} e. PrimRec )"),
        ("e0b", "primrecmptconst", "", f"( 0 e. NN0 -> {M('0')} e. PrimRec )"),
        ("e0c", "ax-mp", "az e0b"),
        ("e0d", "primrecmptid", "", f"{M('x')} e. PrimRec"),
        ("e0", "mp2an", "e0c e0d e0a"),
        ("e1a", "primrecmptco", "", f"( ( {P0} e. PrimRec & {H2} e. PrimRec ) "
         f"-> {M('( ' + H2 + ' ` ( 0 NCPair x ) )')} e. PrimRec )"),
        ("e1b", "mpan", "e0 e1a"),
        ("e1", "syl", "r e1b"),
        ("e2a", "ffn", "", "( H : NN0 --> NN0 -> H Fn NN0 )"),
        ("e2b", "syl", "s3 e2a"),
        ("e2c", "dffn5", "", f"( H Fn NN0 <-> H = {M('( H ` x )')} )"),
        ("e2", "sylib", "e2b e2c"),
        ("z0", "a1i", "az", f"( {PX} -> 0 e. NN0 )"),
        ("z1", "simpr", "", f"( {PX} -> x e. NN0 )"),
        ("zc", "a1i", "c2f", f"( {PX} -> NC2nd : NN0 --> NN0 )"),
        ("z2a", "ncpaircl", "", "( ( 0 e. NN0 & x e. NN0 ) -> ( 0 NCPair x ) "
         "e. NN0 )"),
        ("z2", "syl2anc", "z0 z1 z2a"),
        ("z3a", "fvco3", "", f"( ( NC2nd : NN0 --> NN0 & ( 0 NCPair x ) e. NN0 )"
         f" -> ( {H2} ` ( 0 NCPair x ) ) = ( H ` ( NC2nd ` ( 0 NCPair x ) ) ) )"),
        ("z3", "syl2anc", "zc z2 z3a"),
        ("z4a", "nc2ndpair", "", "( ( 0 e. NN0 & x e. NN0 ) -> "
         "( NC2nd ` ( 0 NCPair x ) ) = x )"),
        ("z4", "syl2anc", "z0 z1 z4a"),
        ("z5", "fveq2d", "z4", f"( {PX} -> ( H ` ( NC2nd ` ( 0 NCPair x ) ) ) "
         "= ( H ` x ) )"),
        ("z6", "eqtrd", "z3 z5"),
        ("z7", "eqcomd", "z6"),
        ("z8", "mpteq2dva", "z7", f"( ph -> {M('( H ` x )')} = "
         f"{M('( ' + H2 + ' ` ( 0 NCPair x ) )')} )"),
        ("e3", "eqtrd", "e2 z8"),
        ("qed", "eqeltrd", "e3 e1"),
    ],
    hyps=[
        ("s1", "( ph -> C e. NN0 )"),
        ("s2", "( ph -> G e. PrimRec )"),
        ("s3", "( ph -> H : NN0 --> NN0 )"),
        ("s4", "( ph -> ( H ` 0 ) = C )"),
        ("s5", f"( ( ph & k e. NN0 ) -> ( H ` ( k + 1 ) ) = {GK} )"),
    ],
    dv=["$d a k $.", "$d a k ph $.", "$d a k C $.", "$d a k G $.",
        "$d a k H $.", "$d x ph $.", "$d x H $."],
)


def sgn(label, v0, v1, ex, text):
    h = M(f"if ( n = 0 , {v0} , {v1} )", "n")
    hv = lambda t: f"if ( {t} = 0 , {v0} , {v1} )"
    KX = "( T. & k e. NN0 )"
    WK = "( k NCPair ( H ` k ) )".replace("H", h)
    gc = f"( NN0 X. {{ {v1} }} )"
    nn = {"0": "0nn0", "1": "1nn0"}
    return T(
        label, text, f"{h} e. PrimRec",
        [
            ("ex0", "c0ex", ""),
            ("ex1", "1ex", ""),
            ("c0", nn[v0], ""),
            ("c1", nn[v1], ""),
            ("s1", "a1i", "c0", f"( T. -> {v0} e. NN0 )"),
            ("g0", "primrecconst", "", f"( {v1} e. NN0 -> {gc} e. PrimRec )"),
            ("g1", "ax-mp", "c1 g0"),
            ("s2", "a1i", "g1", f"( T. -> {gc} e. PrimRec )"),
            ("f0", "eqid", "", f"{h} = {h}"),
            ("f1", "ifcl", "", f"( ( {v0} e. NN0 & {v1} e. NN0 ) -> {hv('n')} "
             "e. NN0 )"),
            ("f2", "mp2an", "c0 c1 f1"),
            ("f3", "a1i", "f2", f"( n e. NN0 -> {hv('n')} e. NN0 )"),
            ("f4", "fmpti", "f0 f3", f"{h} : NN0 --> NN0"),
            ("s3", "a1i", "f4", f"( T. -> {h} : NN0 --> NN0 )"),
            ("v0a", "eqeq1", "", "( n = 0 -> ( n = 0 <-> 0 = 0 ) )"),
            ("v0b", "ifbid", "v0a", f"( n = 0 -> {hv('n')} = {hv('0')} )"),
            ("v0c", "ifex", f"{ex[v0]} {ex[v1]}", f"{hv('0')} e. _V"),
            ("v0d", "fvmpt", "v0b f0 v0c", f"( 0 e. NN0 -> ( {h} ` 0 ) = "
             f"{hv('0')} )"),
            ("z", "0nn0", ""),
            ("v0f", "ax-mp", "z v0d"),
            ("v0g", "eqid", "", "0 = 0"),
            ("v0h", "iftrue", "", f"( 0 = 0 -> {hv('0')} = {v0} )"),
            ("v0i", "ax-mp", "v0g v0h"),
            ("v0j", "eqtri", "v0f v0i"),
            ("s4", "a1i", "v0j", f"( T. -> ( {h} ` 0 ) = {v0} )"),
            ("k0", "simpr", "", f"( {KX} -> k e. NN0 )"),
            ("k1a", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
            ("k1", "syl", "k0 k1a"),
            ("w0", "eqeq1", "", "( n = ( k + 1 ) -> ( n = 0 <-> ( k + 1 ) = 0 ) )"),
            ("w1", "ifbid", "w0", f"( n = ( k + 1 ) -> {hv('n')} = "
             f"{hv('( k + 1 )')} )"),
            ("w2", "ifex", f"{ex[v0]} {ex[v1]}", f"{hv('( k + 1 )')} e. _V"),
            ("w3", "fvmpt", "w1 f0 w2", f"( ( k + 1 ) e. NN0 -> ( {h} ` "
             f"( k + 1 ) ) = {hv('( k + 1 )')} )"),
            ("w4", "syl", "k1 w3"),
            ("w5a", "nn0p1nn", "", "( k e. NN0 -> ( k + 1 ) e. NN )"),
            ("w5b", "syl", "k0 w5a"),
            ("w5c", "nnne0", "", "( ( k + 1 ) e. NN -> ( k + 1 ) =/= 0 )"),
            ("w5d", "syl", "w5b w5c"),
            ("w5", "neneqd", "w5d"),
            ("w6a", "iffalse", "", f"( -. ( k + 1 ) = 0 -> {hv('( k + 1 )')} = "
             f"{v1} )"),
            ("w6", "syl", "w5 w6a"),
            ("w7", "eqtrd", "w4 w6"),
            ("u0", "a1i", "f4", f"( {KX} -> {h} : NN0 --> NN0 )"),
            ("u1a", "ffvelcdm", "", f"( ( {h} : NN0 --> NN0 & k e. NN0 ) -> "
             f"( {h} ` k ) e. NN0 )"),
            ("u1", "syl2anc", "u0 k0 u1a"),
            ("u2a", "ncpaircl", "", f"( ( k e. NN0 & ( {h} ` k ) e. NN0 ) -> "
             f"{WK} e. NN0 )"),
            ("u2", "syl2anc", "k0 u1 u2a"),
            ("u3a", "fvconst2", ex[v1], f"( {WK} e. NN0 -> ( {gc} ` {WK} ) = "
             f"{v1} )"),
            ("u3", "syl", "u2 u3a"),
            ("s5", "eqtr4d", "w7 u3"),
            ("r", "primrecmptrec1", "s1 s2 s3 s4 s5"),
            ("qed", "mptru", "r"),
        ],
        dv=["$d k n $."],
    )


EX = {"0": "ex0", "1": "ex1"}
primreclemsgbar = sgn(
    "primreclemsgbar", "1", "0", EX,
    "The function that is ` 1 ` at zero and ` 0 ` elsewhere is primitive "
    "recursive, by ~ primrecmptrec1 .")
primreclemsg = sgn(
    "primreclemsg", "0", "1", EX,
    "The function that is ` 0 ` at zero and ` 1 ` elsewhere is primitive "
    "recursive, by ~ primrecmptrec1 .")



def dvn(vs):
    return ["$d n x $."] + [f"$d n {v} $." for v in vs]


SGB = M("if ( n = 0 , 1 , 0 )", "n")
SG = M("if ( n = 0 , 0 , 1 )", "n")


def sgsub(tag, a, v0, v1, lem, mapsrc):
    """Steps ` tag ` : ` ( ph -> ( x e. NN0 |-> if ( a = 0 , v0 , v1 ) ) e.
    PrimRec ) ` from ` mapsrc ` : ` ( ph -> ( x e. NN0 |-> a ) e. PrimRec ) ` ,
    using ~ primreclemsgbar or ~ primreclemsg ( ` lem ` )."""
    e = M(f"if ( n = 0 , {v0} , {v1} )", "n")
    c = f"if ( {a} = 0 , {v0} , {v1} )"
    return [
        (f"{tag}a", "eqeq1", "", f"( n = {a} -> ( n = 0 <-> {a} = 0 ) )"),
        (f"{tag}b", "ifbid", f"{tag}a", f"( n = {a} -> if ( n = 0 , {v0} , {v1} )"
         f" = {c} )"),
        (f"{tag}c", "adantl", f"{tag}b", f"( ( {a} e. NN0 & n = {a} ) -> "
         f"if ( n = 0 , {v0} , {v1} ) = {c} )"),
        (f"{tag}d", "primrecmptsb1", f"{tag}c", f"( ( {e} e. PrimRec & "
         f"{PR(a)} ) -> {PR(c)} )"),
        (f"{tag}e", lem, "", f"{e} e. PrimRec"),
        (f"{tag}f", "mpan", f"{tag}e {tag}d"),
        (tag, "syl", f"{mapsrc} {tag}f"),
    ]


S10 = "if ( C = 0 , 1 , 0 )"
S01 = "if ( C = 0 , 0 , 1 )"
SUMIF = f"( ( A x. {S10} ) + ( B x. {S01} ) )"
PH3 = f"( {MC} e. PrimRec & {MA} e. PrimRec & {MB} e. PrimRec )"
PX3 = f"( {PH3} & x e. NN0 )"
X1 = "( ( A x. 1 ) + ( B x. 0 ) )"
X2 = "( ( A x. 0 ) + ( B x. 1 ) )"
primrecmptif0 = T(
    "primrecmptif0",
    "Definition by cases is primitive recursive:  if ` C ` , ` A ` and ` B ` "
    "are given by primitive recursive mappings, then so is the function that "
    "is ` A ` where ` C ` is zero and ` B ` elsewhere.  It is the sum of "
    "the products of ` A ` and ` B ` with the two functions of ~ "
    "primreclemsgbar and ~ primreclemsg .",
    f"( {PH3} -> {PR('if ( C = 0 , A , B )')} )",
    [
        ("p1", "simp1", "", f"( {PH3} -> {MC} e. PrimRec )"),
        ("p2", "simp2", "", f"( {PH3} -> {MA} e. PrimRec )"),
        ("p3", "simp3", "", f"( {PH3} -> {MB} e. PrimRec )"),
    ] + sgsub("s1", "C", "1", "0", "primreclemsgbar", "p1")
    + sgsub("s2", "C", "0", "1", "primreclemsg", "p1") + [
        ("m1a", "primrecmptmul", "", f"( ( {MA} e. PrimRec & {PR(S10)} ) -> "
         f"{PR('( A x. ' + S10 + ' )')} )"),
        ("m1", "syl2anc", "p2 s1 m1a"),
        ("m2a", "primrecmptmul", "", f"( ( {MB} e. PrimRec & {PR(S01)} ) -> "
         f"{PR('( B x. ' + S01 + ' )')} )"),
        ("m2", "syl2anc", "p3 s2 m2a"),
        ("m3a", "primrecmptadd", "", f"( ( {PR('( A x. ' + S10 + ' )')} & "
         f"{PR('( B x. ' + S01 + ' )')} ) -> {PR(SUMIF)} )"),
        ("m3", "syl2anc", "m1 m2 m3a"),
    ] + inn0("a", PH3, PX3, "A", "p2") + inn0("b", PH3, PX3, "B", "p3") + [
        ("ac", "nn0cnd", "a"),
        ("bc", "nn0cnd", "b"),
        ("o1", "ovif2", "", f"( A x. {S10} ) = if ( C = 0 , ( A x. 1 ) , "
         "( A x. 0 ) )"),
        ("o2", "ovif2", "", f"( B x. {S01} ) = if ( C = 0 , ( B x. 0 ) , "
         "( B x. 1 ) )"),
        ("o3", "oveq12i", "o1 o2", f"{SUMIF} = ( if ( C = 0 , ( A x. 1 ) , "
         "( A x. 0 ) ) + if ( C = 0 , ( B x. 0 ) , ( B x. 1 ) ) )"),
        ("o4", "ovif12", "", "( if ( C = 0 , ( A x. 1 ) , ( A x. 0 ) ) + "
         "if ( C = 0 , ( B x. 0 ) , ( B x. 1 ) ) ) = "
         f"if ( C = 0 , {X1} , {X2} )"),
        ("o5", "eqtri", "o3 o4"),
        ("d1", "mulridd", "ac"),
        ("d2", "mul01d", "bc"),
        ("d3", "oveq12d", "d1 d2", f"( {PX3} -> {X1} = ( A + 0 ) )"),
        ("d4", "addridd", "ac"),
        ("d5", "eqtrd", "d3 d4"),
        ("d6", "mul01d", "ac"),
        ("d7", "mulridd", "bc"),
        ("d8", "oveq12d", "d6 d7", f"( {PX3} -> {X2} = ( 0 + B ) )"),
        ("d9", "addlidd", "bc"),
        ("d10", "eqtrd", "d8 d9"),
        ("d11", "ifeq12d", "d5 d10", f"( {PX3} -> if ( C = 0 , {X1} , {X2} ) "
         "= if ( C = 0 , A , B ) )"),
        ("eq", "eqtrid", "o5 d11"),
    ] + conv("qed", PH3, [MC, MA, MB], "m3", "eq", SUMIF,
             "if ( C = 0 , A , B )"),
    dv=dvn("ABC"),
)

SAB0 = "if ( A <_ B , 0 , ( A - B ) ) = 0"
C2 = "( ( A e. NN0 & B e. NN0 ) & A <_ B )"
D2 = "( ( A e. NN0 & B e. NN0 ) & -. A <_ B )"
prlemsubeq0 = T(
    "prlemsubeq0",
    "The truncated difference of two nonnegative integers is zero exactly "
    "when the first is at most the second.",
    f"( ( A e. NN0 & B e. NN0 ) -> ( {SAB0} <-> A <_ B ) )",
    [
        ("t1", "simpr", "", f"( {C2} -> A <_ B )"),
        ("t2", "iftrue", "", f"( A <_ B -> {SAB} = 0 )"),
        ("t3", "syl", "t1 t2"),
        ("t4", "2thd", "t3 t1"),
        ("u1", "simpr", "", f"( {D2} -> -. A <_ B )"),
        ("u2", "iffalse", "", f"( -. A <_ B -> {SAB} = ( A - B ) )"),
        ("u3", "syl", "u1 u2"),
        ("a0", "simpll", "", f"( {D2} -> A e. NN0 )"),
        ("b0", "simplr", "", f"( {D2} -> B e. NN0 )"),
        ("ar", "nn0red", "a0"),
        ("br", "nn0red", "b0"),
        ("ac", "nn0cnd", "a0"),
        ("bc", "nn0cnd", "b0"),
        ("l1", "ltnled", "br ar", f"( {D2} -> ( B < A <-> -. A <_ B ) )"),
        ("l2", "mpbird", "u1 l1"),
        ("l3", "gtned", "br l2"),
        ("l4", "neneqd", "l3"),
        ("l5", "subeq0ad", "ac bc"),
        ("l6", "mtbird", "l4 l5"),
        ("l7", "eqeq1d", "u3", f"( {D2} -> ( {SAB0} <-> ( A - B ) = 0 ) )"),
        ("l8", "mtbird", "l6 l7"),
        ("u4", "2falsed", "l8 u1"),
        ("qed", "pm2.61dan", "t4 u4"),
    ],
)

IF01 = "if ( ph , 0 , 1 )"
prlemifz01 = T(
    "prlemifz01",
    "A conditional with values ` 0 ` for true and ` 1 ` for false is zero "
    "exactly when the condition holds.",
    f"( {IF01} = 0 <-> ph )",
    [
        ("a1", "iftrue", "", f"( ph -> {IF01} = 0 )"),
        ("a2", "id", "", "( ph -> ph )"),
        ("a3", "2thd", "a1 a2"),
        ("b1", "iffalse", "", f"( -. ph -> {IF01} = 1 )"),
        ("b2", "eqeq1d", "b1", f"( -. ph -> ( {IF01} = 0 <-> 1 = 0 ) )"),
        ("b3", "ax-1ne0", ""),
        ("b4", "neii", "b3"),
        ("b5", "mtbiri", "b4 b2"),
        ("b6", "id", "", "( -. ph -> -. ph )"),
        ("b7", "2falsed", "b5 b6"),
        ("qed", "pm2.61i", "a3 b7"),
    ],
)

PH2B = f"( {MA} e. PrimRec & {MB} e. PrimRec )"
PX2B = f"( {PH2B} & x e. NN0 )"
LE = "if ( A <_ B , 0 , 1 )"
primrecmptle = T(
    "primrecmptle",
    "The comparison ` A <_ B ` of two primitive recursive functions given by "
    "mappings is primitive recursive, as a characteristic function with "
    "value ` 0 ` for true and ` 1 ` for false.",
    f"( {PH2B} -> {PR(LE)} )",
    [
        ("s1", "primrecmptsub", "", f"( {PH2B} -> {PR(SAB)} )"),
    ] + sgsub("s2", SAB, "0", "1", "primreclemsg", "s1") + [
        ("p1", "simpl", "", f"( {PH2B} -> {MA} e. PrimRec )"),
        ("p2", "simpr", "", f"( {PH2B} -> {MB} e. PrimRec )"),
    ] + inn0("a", PH2B, PX2B, "A", "p1") + inn0("b", PH2B, PX2B, "B", "p2") + [
        ("e1", "prlemsubeq0", "", f"( ( A e. NN0 & B e. NN0 ) -> ( {SAB0} <-> "
         "A <_ B ) )"),
        ("e2", "syl2anc", "a b e1"),
        ("eq", "ifbid", "e2", f"( {PX2B} -> if ( {SAB0} , 0 , 1 ) = {LE} )"),
    ] + conv("qed", PH2B, [MA, MB], "s2", "eq", f"if ( {SAB0} , 0 , 1 )", LE),
    dv=dvn("AB"),
)

PH4 = f"( {PH2B} & ( {MC} e. PrimRec & {MD} e. PrimRec ) )"


def ifcmp(label, cmp, src, text):
    ch = f"if ( {cmp} , 0 , 1 )"
    res = f"if ( {cmp} , C , D )"
    old = f"if ( {ch} = 0 , C , D )"
    return T(
        label, text, f"( {PH4} -> {PR(res)} )",
        [
            ("l0", src, "", f"( {PH2B} -> {PR(ch)} )"),
            ("l1", "simpl", "", f"( {PH4} -> {PH2B} )"),
            ("l", "syl", "l1 l0"),
            ("c", "simprl", "", f"( {PH4} -> {MC} e. PrimRec )"),
            ("d", "simprr", "", f"( {PH4} -> {MD} e. PrimRec )"),
            ("i0", "primrecmptif0", "", f"( ( {PR(ch)} & {MC} e. PrimRec & "
             f"{MD} e. PrimRec ) -> {PR(old)} )"),
            ("i", "syl3anc", "l c d i0"),
            ("e0", "prlemifz01", "", f"( {ch} = 0 <-> {cmp} )"),
            ("e1", "ifbi", "", f"( ( {ch} = 0 <-> {cmp} ) -> {old} = {res} )"),
            ("e2", "ax-mp", "e0 e1"),
            ("e3", "mpteq2i", "e2", f"{M(old)} = {M(res)}"),
            ("e4", "eleq1i", "e3", f"( {PR(old)} <-> {PR(res)} )"),
            ("qed", "sylib", "i e4"),
        ],
        dv=dvn("ABCD"),
    )


primrecmptifle = ifcmp(
    "primrecmptifle", "A <_ B", "primrecmptle",
    "Definition by the cases ` A <_ B ` and ` B < A ` is primitive recursive "
    "for primitive recursive functions given by mappings.")

LT = "if ( A < B , 0 , 1 )"
primrecmptlt = T(
    "primrecmptlt",
    "The comparison ` A < B ` of two primitive recursive functions given by "
    "mappings is primitive recursive, as a characteristic function with "
    "value ` 0 ` for true and ` 1 ` for false.",
    f"( {PH2B} -> {PR(LT)} )",
    [
        ("p1", "simpl", "", f"( {PH2B} -> {MA} e. PrimRec )"),
        ("p2", "simpr", "", f"( {PH2B} -> {MB} e. PrimRec )"),
        ("s0", "primrecmptsuc", "", f"( {MA} e. PrimRec -> {PR('( A + 1 )')} )"),
        ("s1", "syl", "p1 s0"),
        ("s2", "primrecmptle", "", f"( ( {PR('( A + 1 )')} & {MB} e. PrimRec ) "
         f"-> {PR('if ( ( A + 1 ) <_ B , 0 , 1 )')} )"),
        ("s3", "syl2anc", "s1 p2 s2"),
    ] + inn0("a", PH2B, PX2B, "A", "p1") + inn0("b", PH2B, PX2B, "B", "p2") + [
        ("e1", "nn0ltp1le", "", "( ( A e. NN0 & B e. NN0 ) -> ( A < B <-> "
         "( A + 1 ) <_ B ) )"),
        ("e2", "syl2anc", "a b e1"),
        ("e3", "bicomd", "e2"),
        ("eq", "ifbid", "e3", f"( {PX2B} -> if ( ( A + 1 ) <_ B , 0 , 1 ) = "
         f"{LT} )"),
    ] + conv("qed", PH2B, [MA, MB], "s3", "eq",
             "if ( ( A + 1 ) <_ B , 0 , 1 )", LT),
    dv=dvn("AB"),
)

primrecmptiflt = ifcmp(
    "primrecmptiflt", "A < B", "primrecmptlt",
    "Definition by the cases ` A < B ` and ` B <_ A ` is primitive recursive "
    "for primitive recursive functions given by mappings.")

EQ = "if ( A = B , 0 , 1 )"
LE2 = "if ( B <_ A , 0 , 1 )"
NEST = f"if ( A <_ B , {LE2} , 1 )"
primrecmpteq = T(
    "primrecmpteq",
    "The equality ` A = B ` of two primitive recursive functions given by "
    "mappings is primitive recursive, as a characteristic function with "
    "value ` 0 ` for true and ` 1 ` for false.",
    f"( {PH2B} -> {PR(EQ)} )",
    [
        ("p1", "simpl", "", f"( {PH2B} -> {MA} e. PrimRec )"),
        ("p2", "simpr", "", f"( {PH2B} -> {MB} e. PrimRec )"),
        ("l0", "primrecmptle", "", f"( ( {MB} e. PrimRec & {MA} e. PrimRec ) -> "
         f"{PR(LE2)} )"),
        ("l1", "syl2anc", "p2 p1 l0"),
        ("k0", "primrecmptconst", "", f"( 1 e. NN0 -> {PR('1')} )"),
        ("k1", "1nn0", ""),
        ("k2", "ax-mp", "k1 k0"),
        ("k3", "a1i", "k2", f"( {PH2B} -> {PR('1')} )"),
        ("j1", "jca", "l1 k3"),
        ("j0", "id", "", f"( {PH2B} -> {PH2B} )"),
        ("j2", "jca", "j0 j1"),
        ("i0", "primrecmptifle", "", f"( ( {PH2B} & ( {PR(LE2)} & {PR('1')} ) )"
         f" -> {PR(NEST)} )"),
        ("i", "syl", "j2 i0"),
    ] + inn0("a", PH2B, PX2B, "A", "p1") + inn0("b", PH2B, PX2B, "B", "p2") + [
        ("ar", "nn0red", "a"),
        ("br", "nn0red", "b"),
        ("e1", "letri3", "", "( ( A e. RR & B e. RR ) -> ( A = B <-> "
         "( A <_ B & B <_ A ) ) )"),
        ("e2", "syl2anc", "ar br e1"),
        ("e3", "ifbid", "e2", f"( {PX2B} -> {EQ} = if ( ( A <_ B & B <_ A ) , "
         "0 , 1 ) )"),
        ("e4", "ifan", "", f"if ( ( A <_ B & B <_ A ) , 0 , 1 ) = {NEST}"),
        ("e5", "eqtrdi", "e3 e4"),
        ("eq", "eqcomd", "e5"),
    ] + conv("qed", PH2B, [MA, MB], "i", "eq", NEST, EQ),
    dv=dvn("AB"),
)

primrecmptifeq = ifcmp(
    "primrecmptifeq", "A = B", "primrecmpteq",
    "Definition by the cases ` A = B ` and ` A =/= B ` is primitive "
    "recursive for primitive recursive functions given by mappings.")


def maxmin(label, c, d, text):
    res = f"if ( A <_ B , {c} , {d} )"
    second = f"( {M(c)} e. PrimRec & {M(d)} e. PrimRec )"
    return T(
        label, text, f"( {PH2B} -> {PR(res)} )",
        [
            ("a", "id", "", f"( {PH2B} -> {PH2B} )"),
            ("b", "pm3.22" if c == "B" else "id", "",
             f"( {PH2B} -> {second} )"),
            ("c", "jca", "a b"),
            ("d", "primrecmptifle", "", f"( ( {PH2B} & {second} ) -> "
             f"{PR(res)} )"),
            ("qed", "syl", "c d"),
        ],
        dv=dvn("AB"),
    )


primrecmptmax = maxmin(
    "primrecmptmax", "B", "A",
    "The maximum of two primitive recursive functions given by mappings is "
    "primitive recursive.")
primrecmptmin = maxmin(
    "primrecmptmin", "A", "B",
    "The minimum of two primitive recursive functions given by mappings is "
    "primitive recursive.")



def SK(a, b):
    return f"sum_ i e. ( 0 ..^ {b} ) ( F ` ( {a} NCPair i ) )"


BSN = SK(C1N, C2N)
BS = M(BSN, "n")


def sumeq(tag, ctx, a1, b1, a2, b2, ea, eb):
    """Steps ` tag ` : ` ( ctx -> SK(a1, b1) = SK(a2, b2) ) ` from ` ea ` :
    ` ( ctx -> a1 = a2 ) ` and ` eb ` : ` ( ctx -> b1 = b2 ) ` ."""
    return [
        (f"{tag}a", "oveq2d", eb, f"( {ctx} -> ( 0 ..^ {b1} ) = ( 0 ..^ {b2} ) )"),
        (f"{tag}b", "oveq1d", ea, f"( {ctx} -> ( {a1} NCPair i ) = "
         f"( {a2} NCPair i ) )"),
        (f"{tag}c", "fveq2d", f"{tag}b", f"( {ctx} -> ( F ` ( {a1} NCPair i ) )"
         f" = ( F ` ( {a2} NCPair i ) ) )"),
        (f"{tag}d", "adantr", f"{tag}c", f"( ( {ctx} & i e. ( 0 ..^ {b1} ) ) -> "
         f"( F ` ( {a1} NCPair i ) ) = ( F ` ( {a2} NCPair i ) ) )"),
        (tag, "sumeq12dv", f"{tag}a {tag}d", f"( {ctx} -> {SK(a1, b1)} = "
         f"{SK(a2, b2)} )"),
    ]


AKC = "( A e. NN0 & K e. NN0 )"
PAK = "( A NCPair K )"
prlembsumval = T(
    "prlembsumval",
    "Value of the bounded sum of ~ primrecbsum at a pair.",
    f"( {AKC} -> ( {BS} ` {PAK} ) = {SK('A', 'K')} )",
    [
        ("p0", "ncpaircl", "", f"( {AKC} -> {PAK} e. NN0 )"),
        ("p1", "id", "", f"( {AKC} -> {AKC} )"),
        ("p", "syl", "p1 p0"),
        ("h1", "fveq2", "", f"( n = {PAK} -> {C2N} = ( NC2nd ` {PAK} ) )"),
        ("h3", "fveq2", "", f"( n = {PAK} -> {C1N} = ( NC1st ` {PAK} ) )"),
    ] + sumeq("h", f"n = {PAK}", C1N, C2N, f"( NC1st ` {PAK} )",
              f"( NC2nd ` {PAK} )", "h3", "h1") + [
        ("b0", "eqid", "", f"{BS} = {BS}"),
        ("b1", "sumex", "", f"{SK('( NC1st ` ' + PAK + ' )', '( NC2nd ` ' + PAK + ' )')} e. _V"),
        ("b2", "a1i", "b1", f"( {AKC} -> {SK('( NC1st ` ' + PAK + ' )', '( NC2nd ` ' + PAK + ' )')} e. _V )"),
        ("v", "fvmptd3", "b0 h p b2"),
        ("c1", "nc1stpair", "", f"( {AKC} -> ( NC1st ` {PAK} ) = A )"),
        ("c2", "nc2ndpair", "", f"( {AKC} -> ( NC2nd ` {PAK} ) = K )"),
    ] + sumeq("e", AKC, f"( NC1st ` {PAK} )", f"( NC2nd ` {PAK} )", "A", "K",
              "c1", "c2") + [
        ("qed", "eqtrd", "v e"),
    ],
    dv=["$d i n $.", "$d i n A $.", "$d i n K $.", "$d i n F $."],
)

GX = ("( ( F ` ( ( NC1st ` x ) NCPair ( NC1st ` ( NC2nd ` x ) ) ) ) + "
      "( NC2nd ` ( NC2nd ` x ) ) )")
GM = M(GX)
PFR = "F e. PrimRec"
PN = f"( {PFR} & n e. NN0 )"
PNI = f"( {PN} & i e. ( 0 ..^ {C2N} ) )"
PA6 = f"( {PFR} & a e. NN0 )"
XK6 = f"( {PFR} & a e. NN0 & k e. NN0 )"
V6 = f"( {BS} ` ( a NCPair k ) )"
W6 = f"( k NCPair {V6} )"
Z6 = f"( a NCPair {W6} )"
FK = "( F ` ( a NCPair k ) )"
SAK = SK("a", "k")
XI6 = f"( {XK6} & i e. ( 0 ... k ) )"


def gz(t):
    return (f"( ( F ` ( ( NC1st ` {t} ) NCPair ( NC1st ` ( NC2nd ` {t} ) ) ) ) "
            f"+ ( NC2nd ` ( NC2nd ` {t} ) ) )")


C1X, C2X = "( NC1st ` x )", "( NC2nd ` x )"
C12X, C22X = f"( NC1st ` {C2X} )", f"( NC2nd ` {C2X} )"
PRX = f"( {C1X} NCPair {C12X} )"
primrecbsum = T(
    "primrecbsum",
    "Bounded sums of primitive recursive functions are primitive recursive:  "
    "for ` F ` read as a function of the pair of ` a ` and ` i ` , the sum "
    "of its values for ` i ` below a bound, as a function of the pair of "
    "` a ` and the bound.",
    f"( {PFR} -> {BS} e. PrimRec )",
    [
        ("r1a", "primrec0", ""),
        ("r1", "a1i", "r1a", f"( {PFR} -> ( NN0 X. {{ 0 }} ) e. PrimRec )"),
        ("gi", "primrecmptid", "", f"{PR('x')}"),
        ("g1a", "primrecmpt1st", "", f"( {PR('x')} -> {PR(C1X)} )"),
        ("g1", "ax-mp", "gi g1a"),
        ("g2a", "primrecmpt2nd", "", f"( {PR('x')} -> {PR(C2X)} )"),
        ("g2", "ax-mp", "gi g2a"),
        ("g3a", "primrecmpt1st", "", f"( {PR(C2X)} -> {PR(C12X)} )"),
        ("g3", "ax-mp", "g2 g3a"),
        ("g4a", "primrecmpt2nd", "", f"( {PR(C2X)} -> {PR(C22X)} )"),
        ("g4", "ax-mp", "g2 g4a"),
        ("g5a", "primrecmptpair", "", f"( ( {PR(C1X)} & {PR(C12X)} ) -> "
         f"{PR(PRX)} )"),
        ("g5", "mp2an", "g1 g3 g5a"),
        ("g6a", "primrecmptco", "", f"( ( {PR(PRX)} & {PFR} ) -> "
         f"{PR('( F ` ' + PRX + ' )')} )"),
        ("g6", "mpan", "g5 g6a"),
        ("g7a", "primrecmptadd", "", f"( ( {PR('( F ` ' + PRX + ' )')} & "
         f"{PR(C22X)} ) -> {PR(GX)} )"),
        ("g7", "mpan2", "g4 g7a"),
        ("r2", "syl", "g6 g7"),
        # typing
        ("q1a", "fzofi", "", f"( 0 ..^ {C2N} ) e. Fin"),
        ("q1", "a1i", "q1a", f"( {PN} -> ( 0 ..^ {C2N} ) e. Fin )"),
        ("q2a", "simpll", "", f"( {PNI} -> {PFR} )"),
        ("q2b", "simplr", "", f"( {PNI} -> n e. NN0 )"),
        ("q2c", "nc1stcl", "", f"( n e. NN0 -> {C1N} e. NN0 )"),
        ("q2d", "syl", "q2b q2c"),
        ("q2e", "simpr", "", f"( {PNI} -> i e. ( 0 ..^ {C2N} ) )"),
        ("q2f", "elfzonn0", "", f"( i e. ( 0 ..^ {C2N} ) -> i e. NN0 )"),
        ("q2g", "syl", "q2e q2f"),
        ("q2h", "ncpaircl", "", f"( ( {C1N} e. NN0 & i e. NN0 ) -> "
         f"( {C1N} NCPair i ) e. NN0 )"),
        ("q2i", "syl2anc", "q2d q2g q2h"),
        ("q2j", "primrecfvcl", "", f"( ( {PFR} & ( {C1N} NCPair i ) e. NN0 ) -> "
         f"( F ` ( {C1N} NCPair i ) ) e. NN0 )"),
        ("q2", "syl2anc", "q2a q2i q2j"),
        ("q3", "fsumnn0cl", "q1 q2"),
        ("q4", "eqid", "", f"{BS} = {BS}"),
        ("r3", "fmptd", "q3 q4", f"( {PFR} -> {BS} : NN0 --> NN0 )"),
        # base
        ("a0", "simpr", "", f"( {PA6} -> a e. NN0 )"),
        ("z0", "0nn0", ""),
        ("z1", "a1i", "z0", f"( {PA6} -> 0 e. NN0 )"),
        ("v0", "prlembsumval", "", f"( ( a e. NN0 & 0 e. NN0 ) -> "
         f"( {BS} ` ( a NCPair 0 ) ) = {SK('a', '0')} )"),
        ("v1", "syl2anc", "a0 z1 v0"),
        ("w1", "fzo0", "", "( 0 ..^ 0 ) = (/)"),
        ("w2", "sumeq1i", "w1", f"{SK('a', '0')} = sum_ i e. (/) "
         "( F ` ( a NCPair i ) )"),
        ("w3", "sum0", "", "sum_ i e. (/) ( F ` ( a NCPair i ) ) = 0"),
        ("w4", "eqtri", "w2 w3"),
        ("w5", "eqtrdi", "v1 w4"),
        ("w6a", "c0ex", ""),
        ("w6b", "fvconst2", "w6a", "( a e. NN0 -> ( ( NN0 X. { 0 } ) ` a ) = 0 )"),
        ("w6", "syl", "a0 w6b"),
        ("r4", "eqtr4d", "w5 w6"),
        # step
        ("x1", "simp1", "", f"( {XK6} -> {PFR} )"),
        ("x2", "simp2", "", f"( {XK6} -> a e. NN0 )"),
        ("x3", "simp3", "", f"( {XK6} -> k e. NN0 )"),
        ("y1a", "prlembsumval", "", f"( ( a e. NN0 & k e. NN0 ) -> {V6} = {SAK} )"),
        ("y1", "syl2anc", "x2 x3 y1a"),
        ("y2a", "syl", "x1 r3"),
        ("y2b", "ncpaircl", "", "( ( a e. NN0 & k e. NN0 ) -> ( a NCPair k ) "
         "e. NN0 )"),
        ("y2c", "syl2anc", "x2 x3 y2b"),
        ("y2d", "ffvelcdm", "", f"( ( {BS} : NN0 --> NN0 & ( a NCPair k ) e. NN0 )"
         f" -> {V6} e. NN0 )"),
        ("y2", "syl2anc", "y2a y2c y2d"),
        ("y3a", "ncpaircl", "", f"( ( k e. NN0 & {V6} e. NN0 ) -> {W6} e. NN0 )"),
        ("y3", "syl2anc", "x3 y2 y3a"),
        ("y4a", "ncpaircl", "", f"( ( a e. NN0 & {W6} e. NN0 ) -> {Z6} e. NN0 )"),
        ("y4", "syl2anc", "x2 y3 y4a"),
        ("f1", "fveq2", "", f"( x = {Z6} -> {C1X} = ( NC1st ` {Z6} ) )"),
        ("f2", "fveq2", "", f"( x = {Z6} -> {C2X} = ( NC2nd ` {Z6} ) )"),
        ("f3", "fveq2d", "f2", f"( x = {Z6} -> {C12X} = ( NC1st ` ( NC2nd ` "
         f"{Z6} ) ) )"),
        ("f4", "oveq12d", "f1 f3", f"( x = {Z6} -> {PRX} = ( ( NC1st ` {Z6} ) "
         f"NCPair ( NC1st ` ( NC2nd ` {Z6} ) ) ) )"),
        ("f5", "fveq2d", "f4", f"( x = {Z6} -> ( F ` {PRX} ) = ( F ` ( "
         f"( NC1st ` {Z6} ) NCPair ( NC1st ` ( NC2nd ` {Z6} ) ) ) ) )"),
        ("f6", "fveq2d", "f2", f"( x = {Z6} -> {C22X} = ( NC2nd ` ( NC2nd ` "
         f"{Z6} ) ) )"),
        ("f7", "oveq12d", "f5 f6", f"( x = {Z6} -> {GX} = {gz(Z6)} )"),
        ("f8", "eqid", "", f"{GM} = {GM}"),
        ("f9", "ovex", "", f"{gz(Z6)} e. _V"),
        ("f10", "a1i", "f9", f"( {XK6} -> {gz(Z6)} e. _V )"),
        ("f11", "fvmptd3", "f8 f7 y4 f10"),
        ("z1a", "nc1stpair", "", f"( ( a e. NN0 & {W6} e. NN0 ) -> "
         f"( NC1st ` {Z6} ) = a )"),
        ("zz1", "syl2anc", "x2 y3 z1a"),
        ("z2a", "nc2ndpair", "", f"( ( a e. NN0 & {W6} e. NN0 ) -> "
         f"( NC2nd ` {Z6} ) = {W6} )"),
        ("zz2", "syl2anc", "x2 y3 z2a"),
        ("zz3", "fveq2d", "zz2", f"( {XK6} -> ( NC1st ` ( NC2nd ` {Z6} ) ) = "
         f"( NC1st ` {W6} ) )"),
        ("z4a", "nc1stpair", "", f"( ( k e. NN0 & {V6} e. NN0 ) -> "
         f"( NC1st ` {W6} ) = k )"),
        ("zz4", "syl2anc", "x3 y2 z4a"),
        ("zz5", "eqtrd", "zz3 zz4"),
        ("zz6", "fveq2d", "zz2", f"( {XK6} -> ( NC2nd ` ( NC2nd ` {Z6} ) ) = "
         f"( NC2nd ` {W6} ) )"),
        ("z7a", "nc2ndpair", "", f"( ( k e. NN0 & {V6} e. NN0 ) -> "
         f"( NC2nd ` {W6} ) = {V6} )"),
        ("zz7", "syl2anc", "x3 y2 z7a"),
        ("zz8", "eqtrd", "zz6 zz7"),
        ("zz9", "oveq12d", "zz1 zz5", f"( {XK6} -> ( ( NC1st ` {Z6} ) NCPair "
         f"( NC1st ` ( NC2nd ` {Z6} ) ) ) = ( a NCPair k ) )"),
        ("zz10", "fveq2d", "zz9", f"( {XK6} -> ( F ` ( ( NC1st ` {Z6} ) NCPair "
         f"( NC1st ` ( NC2nd ` {Z6} ) ) ) ) = {FK} )"),
        ("zz11", "oveq12d", "zz10 zz8", f"( {XK6} -> {gz(Z6)} = ( {FK} + {V6} ) )"),
        ("g", "eqtrd", "f11 zz11"),
        ("l1a", "prlembsumval", "", f"( ( a e. NN0 & ( k + 1 ) e. NN0 ) -> "
         f"( {BS} ` ( a NCPair ( k + 1 ) ) ) = {SK('a', '( k + 1 )')} )"),
        ("k1a", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("k1", "syl", "x3 k1a"),
        ("l1", "syl2anc", "x2 k1 l1a"),
        ("u1a", "elnn0uz", "", "( k e. NN0 <-> k e. ( ZZ>= ` 0 ) )"),
        ("u1", "sylib", "x3 u1a"),
        ("u2a", "simpr", "", f"( {XI6} -> i e. ( 0 ... k ) )"),
        ("u2b", "elfznn0", "", "( i e. ( 0 ... k ) -> i e. NN0 )"),
        ("u2c", "syl", "u2a u2b"),
        ("u2d", "adantr", "x2", f"( {XI6} -> a e. NN0 )"),
        ("u2e", "adantr", "x1", f"( {XI6} -> {PFR} )"),
        ("u2f", "ncpaircl", "", "( ( a e. NN0 & i e. NN0 ) -> ( a NCPair i ) "
         "e. NN0 )"),
        ("u2g", "syl2anc", "u2d u2c u2f"),
        ("u2h", "primrecfvcl", "", f"( ( {PFR} & ( a NCPair i ) e. NN0 ) -> "
         "( F ` ( a NCPair i ) ) e. NN0 )"),
        ("u2i", "syl2anc", "u2e u2g u2h"),
        ("u2", "nn0cnd", "u2i"),
        ("u3a", "oveq2", "", "( i = k -> ( a NCPair i ) = ( a NCPair k ) )"),
        ("u3", "fveq2d", "u3a", f"( i = k -> ( F ` ( a NCPair i ) ) = {FK} )"),
        ("l2", "fzosump1", "u1 u2 u3", f"( {XK6} -> {SK('a', '( k + 1 )')} = "
         f"( {SAK} + {FK} ) )"),
        ("m1", "eqtrd", "l1 l2"),
        ("m2a", "oveq2d", "y1", f"( {XK6} -> ( {FK} + {V6} ) = ( {FK} + {SAK} ) )"),
        ("m2", "eqtrd", "g m2a"),
        ("fk0", "primrecfvcl", "", f"( ( {PFR} & ( a NCPair k ) e. NN0 ) -> "
         f"{FK} e. NN0 )"),
        ("fk1", "syl2anc", "x1 y2c fk0"),
        ("fk", "nn0cnd", "fk1"),
        ("sk1", "eqeltrrd", "y1 y2"),
        ("sk", "nn0cnd", "sk1"),
        ("m3", "addcomd", "fk sk"),
        ("m4", "eqtrd", "m2 m3"),
        ("r5", "eqtr4d", "m1 m4"),
        ("qed", "primrecmptrec", "r1 r2 r3 r4 r5"),
    ],
    dv=["$d a i k n x F $."],
)



def PIs(t, a="A"):
    return f"( F ` ( {a} NCPair {t} ) ) = 0"


def Rk(K, a="A"):
    return f"{{ i e. ( 0 ..^ {K} ) | {PIs('i', a)} }}"


def Sk(K, a="A"):
    return f"( {Rk(K, a)} u. {{ {K} }} )"


def BMk(K, a="A"):
    return f"inf ( {Sk(K, a)} , RR , < )"


def pisub(tag, v, X, neg=False):
    """Steps ` tag ` : ` ( v = X -> ( PI(v) <-> PI(X) ) ) ` (negated if
    ` neg ` )."""
    out = [
        (f"{tag}a", "oveq2", "", f"( {v} = {X} -> ( A NCPair {v} ) = "
         f"( A NCPair {X} ) )"),
        (f"{tag}b", "fveq2d", f"{tag}a", f"( {v} = {X} -> ( F ` ( A NCPair {v} ) )"
         f" = ( F ` ( A NCPair {X} ) ) )"),
    ]
    if neg:
        out += [
            (f"{tag}c", "eqeq1d", f"{tag}b", f"( {v} = {X} -> ( {PIs(v)} <-> "
             f"{PIs(X)} ) )"),
            (tag, "notbid", f"{tag}c"),
        ]
    else:
        out.append((tag, "eqeq1d", f"{tag}b", f"( {v} = {X} -> ( {PIs(v)} <-> "
                    f"{PIs(X)} ) )"))
    return out


RK = Rk("K")
SKK = Sk("K")
BMK = BMk("K")
U0 = "( ZZ>= ` 0 )"
DVI = ["$d i A $.", "$d i F $.", "$d i K $."]
DVJ = ["$d i j $.", "$d j A $.", "$d j F $.", "$d j K $."]
TXT = ("Lemma for ~ primrecbmin :  the least ` i ` below ` K ` with "
       "` ( F `` ( A NCPair i ) ) = 0 ` , or ` K ` if there is none.  ")

prlembminpi = T(
    "prlembminpi",
    TXT + "An element of the set of zeros is a zero.",
    f"( J e. {RK} -> {PIs('J')} )",
    pisub("s", "i", "j") + [
        ("e", "elrab", "s", f"( j e. {RK} <-> ( j e. ( 0 ..^ K ) & {PIs('j')} ) )"),
        ("e1", "simprbi", "e"),
        ("e2", "rgen", "e1", f"A. j e. {RK} {PIs('j')}"),
    ] + pisub("t", "j", "J") + [
        ("e3", "rspcv", "t", f"( J e. {RK} -> ( A. j e. {RK} {PIs('j')} -> "
         f"{PIs('J')} ) )"),
        ("qed", "mpi", "e2 e3"),
    ],
    dv=DVI + DVJ + ["$d j J $."],
)

prlembminel = T(
    "prlembminel",
    TXT + "A zero below ` K ` is in the set of zeros.",
    f"( ( J e. ( 0 ..^ K ) & {PIs('J')} ) -> J e. {RK} )",
    pisub("s", "i", "j") + [
        ("e", "elrab", "s", f"( j e. {RK} <-> ( j e. ( 0 ..^ K ) & {PIs('j')} ) )"),
        ("e1", "biimpri", "e"),
        ("e1b", "ex", "e1"),
        ("e2", "rgen", "e1b", f"A. j e. ( 0 ..^ K ) ( {PIs('j')} -> j e. {RK} )"),
    ] + pisub("t", "j", "J") + [
        ("t2", "eleq1", "", f"( j = J -> ( j e. {RK} <-> J e. {RK} ) )"),
        ("t3", "imbi12d", "t t2", f"( j = J -> ( ( {PIs('j')} -> j e. {RK} ) <-> "
         f"( {PIs('J')} -> J e. {RK} ) ) )"),
        ("e3", "rspcv", "t3", f"( J e. ( 0 ..^ K ) -> ( A. j e. ( 0 ..^ K ) "
         f"( {PIs('j')} -> j e. {RK} ) -> ( {PIs('J')} -> J e. {RK} ) ) )"),
        ("e4", "mpi", "e2 e3"),
        ("qed", "imp", "e4"),
    ],
    dv=DVI + DVJ + ["$d j J $."],
)

prlembminss = T(
    "prlembminss",
    TXT + "The set of candidates consists of nonnegative integers.",
    f"( K e. NN0 -> {SKK} C_ NN0 )",
    [
        ("a", "ssrab2", "", f"{RK} C_ ( 0 ..^ K )"),
        ("b", "fzossnn0", "", "( 0 e. NN0 -> ( 0 ..^ K ) C_ NN0 )"),
        ("z", "0nn0", ""),
        ("c", "ax-mp", "z b"),
        ("d", "sstri", "a c"),
        ("e", "a1i", "d", f"( K e. NN0 -> {RK} C_ NN0 )"),
        ("f", "snssi", "", "( K e. NN0 -> { K } C_ NN0 )"),
        ("qed", "unssd", "e f"),
    ],
    dv=DVI,
)


def ssu(tag, ctx, src):
    """Steps ` tag ` : ` ( ctx -> SKK C_ U0 ) ` and ` tag ` k : ` ( ctx -> K e.
    SKK ) ` from ` src ` : ` ( ctx -> K e. NN0 ) ` ."""
    return [
        (f"{tag}a", "prlembminss", "", f"( K e. NN0 -> {SKK} C_ NN0 )"),
        (f"{tag}b", "syl", f"{src} {tag}a"),
        (f"{tag}c", "nn0uz", ""),
        (tag, "sseqtrdi", f"{tag}b {tag}c"),
        (f"{tag}d", "snidg", "", "( K e. NN0 -> K e. { K } )"),
        (f"{tag}e", "elun2", "", f"( K e. {{ K }} -> K e. {SKK} )"),
        (f"{tag}f", "syl", f"{src} {tag}d"),
        (f"{tag}k", "syl", f"{tag}f {tag}e"),
    ]


prlembmincl = T(
    "prlembmincl",
    TXT + "The least candidate is a candidate.",
    f"( K e. NN0 -> {BMK} e. {SKK} )",
    [("i", "id", "", "( K e. NN0 -> K e. NN0 )")] + ssu("u", "K e. NN0", "i") + [
        ("g", "ne0i", "", f"( K e. {SKK} -> {SKK} =/= (/) )"),
        ("h", "syl", "uk g"),
        ("c", "infssuzcl", "", f"( ( {SKK} C_ {U0} & {SKK} =/= (/) ) -> "
         f"{BMK} e. {SKK} )"),
        ("qed", "syl2anc", "u h c"),
    ],
    dv=DVI,
)

prlembminnn0 = T(
    "prlembminnn0",
    TXT + "It is a nonnegative integer.",
    f"( K e. NN0 -> {BMK} e. NN0 )",
    [
        ("a", "prlembminss", "", f"( K e. NN0 -> {SKK} C_ NN0 )"),
        ("b", "prlembmincl", "", f"( K e. NN0 -> {BMK} e. {SKK} )"),
        ("qed", "sseldd", "a b"),
    ],
    dv=DVI,
)

prlembminle = T(
    "prlembminle",
    TXT + "It is at most ` K ` .",
    f"( K e. NN0 -> {BMK} <_ K )",
    [("i", "id", "", "( K e. NN0 -> K e. NN0 )")] + ssu("u", "K e. NN0", "i") + [
        ("c", "infssuzle", "", f"( ( {SKK} C_ {U0} & K e. {SKK} ) -> "
         f"{BMK} <_ K )"),
        ("qed", "syl2anc", "u uk c"),
    ],
    dv=DVI,
)

CZ = f"( K e. NN0 & {BMK} < K )"
prlembminz = T(
    "prlembminz",
    TXT + "If it is below ` K ` , it is a zero.",
    f"( {CZ} -> {PIs(BMK)} )",
    [
        ("a1", "simpl", "", f"( {CZ} -> K e. NN0 )"),
        ("a2", "simpr", "", f"( {CZ} -> {BMK} < K )"),
        ("b0", "prlembmincl", "", f"( K e. NN0 -> {BMK} e. {SKK} )"),
        ("b1", "syl", "a1 b0"),
        ("b2", "elun", "", f"( {BMK} e. {SKK} <-> ( {BMK} e. {RK} \\/ "
         f"{BMK} e. {{ K }} ) )"),
        ("b3", "sylib", "b1 b2"),
        ("m0", "prlembminnn0", "", f"( K e. NN0 -> {BMK} e. NN0 )"),
        ("m1", "syl", "a1 m0"),
        ("mr", "nn0red", "m1"),
        ("n1", "ltned", "mr a2"),
        ("n2", "nelsn", "", f"( {BMK} =/= K -> -. {BMK} e. {{ K }} )"),
        ("n3", "syl", "n1 n2"),
        ("n4", "orel2", "", f"( -. {BMK} e. {{ K }} -> ( ( {BMK} e. {RK} \\/ "
         f"{BMK} e. {{ K }} ) -> {BMK} e. {RK} ) )"),
        ("n5", "syl", "n3 n4"),
        ("n6", "mpd", "b3 n5"),
        ("p", "prlembminpi", "", f"( {BMK} e. {RK} -> {PIs(BMK)} )"),
        ("qed", "syl", "n6 p"),
    ],
    dv=DVI,
)

CN = f"( K e. NN0 & I e. ( 0 ..^ {BMK} ) )"
prlembminnz = T(
    "prlembminnz",
    TXT + "Below it there is no zero.",
    f"( {CN} -> -. {PIs('I')} )",
    [
        ("a1", "simpl", "", f"( {CN} -> K e. NN0 )"),
        ("a2", "simpr", "", f"( {CN} -> I e. ( 0 ..^ {BMK} ) )"),
        ("i0", "elfzonn0", "", f"( I e. ( 0 ..^ {BMK} ) -> I e. NN0 )"),
        ("i1", "syl", "a2 i0"),
        ("ir", "nn0red", "i1"),
        ("i2", "elfzolt2", "", f"( I e. ( 0 ..^ {BMK} ) -> I < {BMK} )"),
        ("i3", "syl", "a2 i2"),
        ("m0", "prlembminnn0", "", f"( K e. NN0 -> {BMK} e. NN0 )"),
        ("m1", "syl", "a1 m0"),
        ("mr", "nn0red", "m1"),
        ("kr", "nn0red", "a1"),
        ("l0", "prlembminle", "", f"( K e. NN0 -> {BMK} <_ K )"),
        ("l1", "syl", "a1 l0"),
        ("l2", "ltletrd", "ir mr kr i3 l1"),
        ("kz", "nn0zd", "a1"),
        ("l3", "3jca", "i1 kz l2"),
        ("l4", "elfzo0z", "", "( I e. ( 0 ..^ K ) <-> ( I e. NN0 & K e. ZZ & "
         "I < K ) )"),
        ("l5", "sylibr", "l3 l4"),
        ("e0", "prlembminel", "", f"( ( I e. ( 0 ..^ K ) & {PIs('I')} ) -> "
         f"I e. {RK} )"),
        ("e1", "sylan", "l5 e0", f"( ( {CN} & {PIs('I')} ) -> I e. {RK} )"),
        ("e2", "elun1", "", f"( I e. {RK} -> I e. {SKK} )"),
        ("e3", "syl", "e1 e2"),
    ] + ssu("u", CN, "a1") + [
        ("e4", "adantr", "u", f"( ( {CN} & {PIs('I')} ) -> {SKK} C_ {U0} )"),
        ("e5", "infssuzle", "", f"( ( {SKK} C_ {U0} & I e. {SKK} ) -> "
         f"{BMK} <_ I )"),
        ("e6", "syl2anc", "e4 e3 e5"),
        ("f1", "ltnled", "ir mr", f"( {CN} -> ( I < {BMK} <-> -. {BMK} <_ I ) )"),
        ("f2", "mpbid", "i3 f1"),
        ("f3", "adantr", "f2", f"( ( {CN} & {PIs('I')} ) -> -. {BMK} <_ I )"),
        ("qed", "pm2.65da", "e6 f3"),
    ],
    dv=DVI,
)

P1 = f"( ph & {BMK} < C )"
P2 = "( ph & C < K )"
P3 = "( ph & -. C < K )"
prlembmineq = T(
    "prlembmineq",
    TXT + "It is characterized as a number ` C ` at most ` K ` that is a "
    "zero if it is below ` K ` and has no zero below it.",
    f"( ph -> {BMK} = C )",
    [
        ("mn0", "prlembminnn0", "", f"( K e. NN0 -> {BMK} e. NN0 )"),
        ("mn", "syl", "q1 mn0"),
        ("mr", "nn0red", "mn"),
        ("cr", "nn0red", "q2"),
        ("kr", "nn0red", "q1"),
        # C <_ m
        ("a1", "simpr", "", f"( {P1} -> {BMK} < C )"),
        ("a2", "adantr", "mn", f"( {P1} -> {BMK} e. NN0 )"),
        ("a3a", "nn0zd", "q2"),
        ("a3", "adantr", "a3a", f"( {P1} -> C e. ZZ )"),
        ("a4", "3jca", "a2 a3 a1"),
        ("a5", "elfzo0z", "", f"( {BMK} e. ( 0 ..^ C ) <-> ( {BMK} e. NN0 & "
         f"C e. ZZ & {BMK} < C ) )"),
        ("a6", "sylibr", "a4 a5"),
        ("a7", "ralrimiva", "q5", f"( ph -> A. j e. ( 0 ..^ C ) -. {PIs('j')} )"),
        ("a8", "adantr", "a7", f"( {P1} -> A. j e. ( 0 ..^ C ) -. {PIs('j')} )"),
    ] + pisub("a9", "j", BMK, neg=True) + [
        ("a10", "rspcdva", "a9 a8 a6"),
        ("b0", "adantr", "mr", f"( {P1} -> {BMK} e. RR )"),
        ("b0c", "adantr", "cr", f"( {P1} -> C e. RR )"),
        ("b0k", "adantr", "kr", f"( {P1} -> K e. RR )"),
        ("b0q", "adantr", "q3", f"( {P1} -> C <_ K )"),
        ("b1", "ltletrd", "b0 b0c b0k a1 b0q"),
        ("b2", "adantr", "q1", f"( {P1} -> K e. NN0 )"),
        ("b3", "prlembminz", "", f"( {CZ} -> {PIs(BMK)} )"),
        ("b4", "syl2anc", "b2 b1 b3"),
        ("b5", "pm2.65da", "b4 a10"),
        ("b6", "nltled", "cr mr b5"),
        # m <_ C
        ("c1", "simpr", "", f"( {P2} -> C < K )"),
        ("c2a", "adantr", "q2", f"( {P2} -> C e. NN0 )"),
        ("c2b", "nn0zd", "q1"),
        ("c2c", "adantr", "c2b", f"( {P2} -> K e. ZZ )"),
        ("c2d", "3jca", "c2a c2c c1"),
        ("c2e", "elfzo0z", "", "( C e. ( 0 ..^ K ) <-> ( C e. NN0 & K e. ZZ & "
         "C < K ) )"),
        ("c2", "sylibr", "c2d c2e"),
        ("c3a", "adantr", "q4", f"( {P2} -> ( C < K -> {PIs('C')} ) )"),
        ("c3", "mpd", "c1 c3a"),
        ("c4", "prlembminel", "", f"( ( C e. ( 0 ..^ K ) & {PIs('C')} ) -> "
         f"C e. {RK} )"),
        ("c5", "syl2anc", "c2 c3 c4"),
        ("c6", "elun1", "", f"( C e. {RK} -> C e. {SKK} )"),
        ("c7", "syl", "c5 c6"),
        ("d1", "simpr", "", f"( {P3} -> -. C < K )"),
        ("d2a", "adantr", "kr", f"( {P3} -> K e. RR )"),
        ("d2b", "adantr", "cr", f"( {P3} -> C e. RR )"),
        ("d2", "lenltd", "d2a d2b", f"( {P3} -> ( K <_ C <-> -. C < K ) )"),
        ("d3", "mpbird", "d1 d2"),
        ("d4", "letri3d", "d2b d2a", f"( {P3} -> ( C = K <-> ( C <_ K & "
         "K <_ C ) ) )"),
        ("d4q", "adantr", "q3", f"( {P3} -> C <_ K )"),
        ("d5", "mpbir2and", "d4q d3 d4"),
    ] + ssu("u", "ph", "q1") + [
        ("d6", "adantr", "uk", f"( {P3} -> K e. {SKK} )"),
        ("d7", "eqeltrd", "d5 d6"),
        ("e1", "pm2.61dan", "c7 d7"),
        ("e2", "infssuzle", "", f"( ( {SKK} C_ {U0} & C e. {SKK} ) -> "
         f"{BMK} <_ C )"),
        ("e3", "syl2anc", "u e1 e2"),
        ("f", "letri3d", "mr cr", f"( ph -> ( {BMK} = C <-> ( {BMK} <_ C & "
         f"C <_ {BMK} ) ) )"),
        ("qed", "mpbir2and", "e3 b6 f"),
    ],
    hyps=[
        ("q1", "( ph -> K e. NN0 )"),
        ("q2", "( ph -> C e. NN0 )"),
        ("q3", "( ph -> C <_ K )"),
        ("q4", f"( ph -> ( C < K -> {PIs('C')} ) )"),
        ("q5", f"( ( ph & j e. ( 0 ..^ C ) ) -> -. {PIs('j')} )"),
    ],
    dv=DVI + DVJ + ["$d j C $.", "$d j ph $."],
)



prlembmin0 = T(
    "prlembmin0",
    TXT + "For ` K = 0 ` it is ` 0 ` .",
    f"{BMk('0')} = 0",
    [
        ("z", "0nn0", ""),
        ("q1", "a1i", "z", "( T. -> 0 e. NN0 )"),
        ("l", "0le0", ""),
        ("q3", "a1i", "l", "( T. -> 0 <_ 0 )"),
        ("r", "0re", ""),
        ("n0", "ltnr", "", "( 0 e. RR -> -. 0 < 0 )"),
        ("n1", "ax-mp", "r n0"),
        ("n2", "pm2.21i", "n1", f"( 0 < 0 -> {PIs('0')} )"),
        ("q4", "a1i", "n2", f"( T. -> ( 0 < 0 -> {PIs('0')} ) )"),
        ("e0", "fzo0", "", "( 0 ..^ 0 ) = (/)"),
        ("e1", "eleq2i", "e0", "( j e. ( 0 ..^ 0 ) <-> j e. (/) )"),
        ("e2", "noel", "", "-. j e. (/)"),
        ("e3", "mtbir", "e2 e1"),
        ("e4", "pm2.21i", "e3", f"( j e. ( 0 ..^ 0 ) -> -. {PIs('j')} )"),
        ("q5", "adantl", "e4", f"( ( T. & j e. ( 0 ..^ 0 ) ) -> -. {PIs('j')} )"),
        ("m", "prlembmineq", "q1 q1 q3 q4 q5", f"( T. -> {BMk('0')} = 0 )"),
        ("qed", "mptru", "m"),
    ],
    dv=["$d i A $.", "$d i F $.", "$d i j $.", "$d j A $.", "$d j F $."],
)

BM1 = BMk("( K + 1 )")
INN = f"if ( {PIs('K')} , K , ( K + 1 ) )"
IFX = f"if ( {BMK} < K , {BMK} , {INN} )"
CA = f"( K e. NN0 & {BMK} < K )"
CB = f"( K e. NN0 & -. {BMK} < K )"
CB1 = f"( {CB} & {PIs('K')} )"
CB2 = f"( {CB} & -. {PIs('K')} )"
J1 = f"( {CB1} & j e. ( 0 ..^ K ) )"
J2 = f"( {CB2} & j e. ( 0 ..^ ( K + 1 ) ) )"
NZJ = f"( ( K e. NN0 & j e. ( 0 ..^ {BMK} ) ) -> -. {PIs('j')} )"
prlembminsuc = T(
    "prlembminsuc",
    TXT + "Its recursion equation:  for ` ( K + 1 ) ` it stays the same if "
    "it is below ` K ` , and otherwise it is ` K ` or ` ( K + 1 ) ` "
    "depending on whether ` K ` is a zero.",
    f"( K e. NN0 -> {BM1} = {IFX} )",
    [
        ("A1", "simpl", "", f"( {CA} -> K e. NN0 )"),
        ("A2", "simpr", "", f"( {CA} -> {BMK} < K )"),
        ("pa", "peano2nn0", "", "( K e. NN0 -> ( K + 1 ) e. NN0 )"),
        ("Ak1", "syl", "A1 pa"),
        ("mn0", "prlembminnn0", "", f"( K e. NN0 -> {BMK} e. NN0 )"),
        ("Am", "syl", "A1 mn0"),
        ("Amr", "nn0red", "Am"),
        ("Akr", "nn0red", "A1"),
        ("Ak1r", "nn0red", "Ak1"),
        ("le0", "prlembminle", "", f"( K e. NN0 -> {BMK} <_ K )"),
        ("Ale", "syl", "A1 le0"),
        ("Alep", "lep1d", "Akr"),
        ("Aq3", "letrd", "Amr Akr Ak1r Ale Alep"),
        ("Az", "prlembminz", "", f"( {CA} -> {PIs(BMK)} )"),
        ("Aq4", "a1d", "Az", f"( {CA} -> ( {BMK} < ( K + 1 ) -> {PIs(BMK)} ) )"),
        ("nz", "prlembminnz", "", NZJ),
        ("Aq5", "adantlr", "nz", f"( ( {CA} & j e. ( 0 ..^ {BMK} ) ) -> "
         f"-. {PIs('j')} )"),
        ("Aeq", "prlembmineq", "Ak1 Am Aq3 Aq4 Aq5", f"( {CA} -> {BM1} = {BMK} )"),
        ("Aif0", "iftrue", "", f"( {BMK} < K -> {IFX} = {BMK} )"),
        ("Aif", "syl", "A2 Aif0"),
        ("Ares", "eqtr4d", "Aeq Aif"),
        # case B
        ("B1", "simpl", "", f"( {CB} -> K e. NN0 )"),
        ("B2", "simpr", "", f"( {CB} -> -. {BMK} < K )"),
        ("Bm", "syl", "B1 mn0"),
        ("Bmr", "nn0red", "Bm"),
        ("Bkr", "nn0red", "B1"),
        ("Ble", "syl", "B1 le0"),
        ("Bge0", "lenltd", "Bkr Bmr", f"( {CB} -> ( K <_ {BMK} <-> -. {BMK} < K ) )"),
        ("Bge", "mpbird", "B2 Bge0"),
        ("Beq0", "letri3d", "Bmr Bkr", f"( {CB} -> ( {BMK} = K <-> ( {BMK} <_ K & "
         f"K <_ {BMK} ) ) )"),
        ("Beq", "mpbir2and", "Ble Bge Beq0"),
        ("Bif0", "iffalse", "", f"( -. {BMK} < K -> {IFX} = {INN} )"),
        ("Bif", "syl", "B2 Bif0"),
        # case B1
        ("b1", "simpll", "", f"( {CB1} -> K e. NN0 )"),
        ("b1k1", "syl", "b1 pa"),
        ("b1kr", "nn0red", "b1"),
        ("b1q3", "lep1d", "b1kr"),
        ("b1p", "simpr", "", f"( {CB1} -> {PIs('K')} )"),
        ("b1q4", "a1d", "b1p", f"( {CB1} -> ( K < ( K + 1 ) -> {PIs('K')} ) )"),
        ("j1a", "simpr", "", f"( {J1} -> j e. ( 0 ..^ K ) )"),
        ("j1b", "adantr", "Beq", f"( {CB1} -> {BMK} = K )"),
        ("j1c", "adantr", "j1b", f"( {J1} -> {BMK} = K )"),
        ("j1d", "oveq2d", "j1c", f"( {J1} -> ( 0 ..^ {BMK} ) = ( 0 ..^ K ) )"),
        ("j1e", "eleqtrrd", "j1a j1d"),
        ("j1f", "adantr", "b1", f"( {J1} -> K e. NN0 )"),
        ("b1q5", "syl2anc", "j1f j1e nz"),
        ("b1eq", "prlembmineq", "b1k1 b1 b1q3 b1q4 b1q5", f"( {CB1} -> {BM1} = K )"),
        ("b1i0", "iftrue", "", f"( {PIs('K')} -> {INN} = K )"),
        ("b1i1", "syl", "b1p b1i0"),
        ("b1i2", "adantr", "Bif", f"( {CB1} -> {IFX} = {INN} )"),
        ("b1i", "eqtrd", "b1i2 b1i1"),
        ("b1res", "eqtr4d", "b1eq b1i"),
        # case B2
        ("b2", "simpll", "", f"( {CB2} -> K e. NN0 )"),
        ("b2k1", "syl", "b2 pa"),
        ("b2r", "nn0red", "b2k1"),
        ("b2q3", "leidd", "b2r"),
        ("b2n", "ltnrd", "b2r"),
        ("b2q4", "pm2.21d", "b2n", f"( {CB2} -> ( ( K + 1 ) < ( K + 1 ) -> "
         f"{PIs('( K + 1 )')} ) )"),
        ("u1a", "elnn0uz", "", f"( K e. NN0 <-> K e. {U0} )"),
        ("u1b", "fzosplitsn", "", f"( K e. {U0} -> ( 0 ..^ ( K + 1 ) ) = "
         "( ( 0 ..^ K ) u. { K } ) )"),
        ("u1c", "sylbi", "u1a u1b"),
        ("u1d", "syl", "b2 u1c"),
        ("u1e", "adantr", "u1d", f"( {J2} -> ( 0 ..^ ( K + 1 ) ) = "
         "( ( 0 ..^ K ) u. { K } ) )"),
        ("u1f", "simpr", "", f"( {J2} -> j e. ( 0 ..^ ( K + 1 ) ) )"),
        ("u1g", "eleqtrd", "u1f u1e"),
        ("u1h", "elun", "", "( j e. ( ( 0 ..^ K ) u. { K } ) <-> "
         "( j e. ( 0 ..^ K ) \\/ j e. { K } ) )"),
        ("u1", "sylib", "u1g u1h"),
        ("v0", "adantr", "Beq", f"( {CB2} -> {BMK} = K )"),
        ("v1", "adantr", "v0", f"( {J2} -> {BMK} = K )"),
        ("v2", "oveq2d", "v1", f"( {J2} -> ( 0 ..^ {BMK} ) = ( 0 ..^ K ) )"),
        ("v3", "eleq2d", "v2", f"( {J2} -> ( j e. ( 0 ..^ {BMK} ) <-> "
         "j e. ( 0 ..^ K ) ) )"),
        ("v4", "ex", "nz"),
        ("v5", "adantr", "b2", f"( {J2} -> K e. NN0 )"),
        ("v6", "syl", "v5 v4"),
        ("v7", "sylbird", "v3 v6"),
    ] + pisub("w0", "j", "K", neg=True) + [
        ("w1", "biimprd", "w0"),
        ("w2", "com12", "w1"),
        ("w3a", "simpr", "", f"( {CB2} -> -. {PIs('K')} )"),
        ("w3b", "adantr", "w3a", f"( {J2} -> -. {PIs('K')} )"),
        ("w3", "syl", "w3b w2"),
        ("w4a", "elsni", "", "( j e. { K } -> j = K )"),
        ("w4", "syl5", "w4a w3"),
        ("w5", "jaod", "v7 w4"),
        ("b2q5", "mpd", "u1 w5"),
        ("b2eq", "prlembmineq", "b2k1 b2k1 b2q3 b2q4 b2q5", f"( {CB2} -> {BM1} = ( K + 1 ) )"),
        ("b2i0", "iffalse", "", f"( -. {PIs('K')} -> {INN} = ( K + 1 ) )"),
        ("b2i1", "syl", "w3a b2i0"),
        ("b2i2", "adantr", "Bif", f"( {CB2} -> {IFX} = {INN} )"),
        ("b2i", "eqtrd", "b2i2 b2i1"),
        ("b2res", "eqtr4d", "b2eq b2i"),
        ("Bres", "pm2.61dan", "b1res b2res"),
        ("qed", "pm2.61dan", "Ares Bres"),
    ],
    dv=DVI + DVJ,
)



def bmeq(tag, ctx, a1, b1, a2, b2, ea, eb):
    """Steps ` tag ` : ` ( ctx -> BMk(b1, a1) = BMk(b2, a2) ) ` ."""
    return [
        (f"{tag}a", "oveq2d", eb, f"( {ctx} -> ( 0 ..^ {b1} ) = ( 0 ..^ {b2} ) )"),
        (f"{tag}b", "oveq1d", ea, f"( {ctx} -> ( {a1} NCPair i ) = "
         f"( {a2} NCPair i ) )"),
        (f"{tag}c", "fveq2d", f"{tag}b", f"( {ctx} -> ( F ` ( {a1} NCPair i ) )"
         f" = ( F ` ( {a2} NCPair i ) ) )"),
        (f"{tag}d", "eqeq1d", f"{tag}c", f"( {ctx} -> ( {PIs('i', a1)} <-> "
         f"{PIs('i', a2)} ) )"),
        (f"{tag}e", "rabeqbidv", f"{tag}a {tag}d", f"( {ctx} -> {Rk(b1, a1)} = "
         f"{Rk(b2, a2)} )"),
        (f"{tag}f", "sneqd", eb, f"( {ctx} -> {{ {b1} }} = {{ {b2} }} )"),
        (f"{tag}g", "uneq12d", f"{tag}e {tag}f", f"( {ctx} -> {Sk(b1, a1)} = "
         f"{Sk(b2, a2)} )"),
        (tag, "infeq1d", f"{tag}g", f"( {ctx} -> {BMk(b1, a1)} = "
         f"{BMk(b2, a2)} )"),
    ]


BMN = BMk(C2N, C1N)
BMM = M(BMN, "n")
N1P, N2P = f"( NC1st ` {PAK} )", f"( NC2nd ` {PAK} )"
prlembminval = T(
    "prlembminval",
    "Value of the bounded minimization of ~ primrecbmin at a pair.",
    f"( {AKC} -> ( {BMM} ` {PAK} ) = {BMK} )",
    [
        ("p0", "ncpaircl", "", f"( {AKC} -> {PAK} e. NN0 )"),
        ("p1", "id", "", f"( {AKC} -> {AKC} )"),
        ("p", "syl", "p1 p0"),
        ("h1", "fveq2", "", f"( n = {PAK} -> {C2N} = {N2P} )"),
        ("h3", "fveq2", "", f"( n = {PAK} -> {C1N} = {N1P} )"),
    ] + bmeq("h", f"n = {PAK}", C1N, C2N, N1P, N2P, "h3", "h1") + [
        ("b0", "eqid", "", f"{BMM} = {BMM}"),
        ("lt", "ltso", ""),
        ("b1", "infex", "lt", f"{BMk(N2P, N1P)} e. _V"),
        ("b2", "a1i", "b1", f"( {AKC} -> {BMk(N2P, N1P)} e. _V )"),
        ("v", "fvmptd3", "b0 h p b2"),
        ("c1", "nc1stpair", "", f"( {AKC} -> {N1P} = A )"),
        ("c2", "nc2ndpair", "", f"( {AKC} -> {N2P} = K )"),
    ] + bmeq("e", AKC, N1P, N2P, "A", "K", "c1", "c2") + [
        ("qed", "eqtrd", "v e"),
    ],
    dv=["$d i n $.", "$d i n A $.", "$d i n K $.", "$d i n F $."],
)


def gb(c1, c12, c22):
    return (f"if ( {c22} < {c12} , {c22} , if ( ( F ` ( {c1} NCPair {c12} ) ) "
            f"= 0 , {c12} , ( {c12} + 1 ) ) )")


def gsub(tag, ctx, x, y, e1, e12, e22):
    """Steps ` tag ` : ` ( ctx -> gb(x) = gb(y) ) ` ."""
    px, py = f"( {x[0]} NCPair {x[1]} )", f"( {y[0]} NCPair {y[1]} )"
    ix = f"if ( ( F ` {px} ) = 0 , {x[1]} , ( {x[1]} + 1 ) )"
    iy = f"if ( ( F ` {py} ) = 0 , {y[1]} , ( {y[1]} + 1 ) )"
    return [
        (f"{tag}p", "oveq12d", f"{e1} {e12}", f"( {ctx} -> {px} = {py} )"),
        (f"{tag}f", "fveq2d", f"{tag}p", f"( {ctx} -> ( F ` {px} ) = "
         f"( F ` {py} ) )"),
        (f"{tag}q", "eqeq1d", f"{tag}f", f"( {ctx} -> ( ( F ` {px} ) = 0 <-> "
         f"( F ` {py} ) = 0 ) )"),
        (f"{tag}s", "oveq1d", e12, f"( {ctx} -> ( {x[1]} + 1 ) = "
         f"( {y[1]} + 1 ) )"),
        (f"{tag}i", "ifbieq12d", f"{tag}q {e12} {tag}s", f"( {ctx} -> {ix} = "
         f"{iy} )"),
        (f"{tag}c", "breq12d", f"{e22} {e12}", f"( {ctx} -> ( {x[2]} < {x[1]} "
         f"<-> {y[2]} < {y[1]} ) )"),
        (tag, "ifbieq12d", f"{tag}c {e22} {tag}i", f"( {ctx} -> {gb(*x)} = "
         f"{gb(*y)} )"),
    ]


GBX = gb(C1X, C12X, C22X)
GBM = M(GBX)
INX = f"if ( ( F ` {PRX} ) = 0 , {C12X} , ( {C12X} + 1 ) )"
V7 = f"( {BMM} ` ( a NCPair k ) )"
W7 = f"( k NCPair {V7} )"
Z7 = f"( a NCPair {W7} )"
ZT = (f"( NC1st ` {Z7} )", f"( NC1st ` ( NC2nd ` {Z7} ) )",
      f"( NC2nd ` ( NC2nd ` {Z7} ) )")
MK7 = BMk("k", "a")
PNB = f"( {PFR} & n e. NN0 )"
primrecbmin = T(
    "primrecbmin",
    "Bounded minimization of a primitive recursive function is primitive "
    "recursive:  for ` F ` read as a function of the pair of ` a ` and "
    "` i ` , the least ` i ` below a bound ` K ` with value zero, or ` K ` "
    "if there is none, as a function of the pair of ` a ` and ` K ` .  The "
    "recursion equations are ~ prlembmin0 and ~ prlembminsuc .",
    f"( {PFR} -> {BMM} e. PrimRec )",
    [
        ("r1a", "primrec0", ""),
        ("r1", "a1i", "r1a", f"( {PFR} -> ( NN0 X. {{ 0 }} ) e. PrimRec )"),
        ("gi", "primrecmptid", "", f"{PR('x')}"),
        ("g1a", "primrecmpt1st", "", f"( {PR('x')} -> {PR(C1X)} )"),
        ("g1", "ax-mp", "gi g1a"),
        ("g2a", "primrecmpt2nd", "", f"( {PR('x')} -> {PR(C2X)} )"),
        ("g2", "ax-mp", "gi g2a"),
        ("g3a", "primrecmpt1st", "", f"( {PR(C2X)} -> {PR(C12X)} )"),
        ("g3", "ax-mp", "g2 g3a"),
        ("g4a", "primrecmpt2nd", "", f"( {PR(C2X)} -> {PR(C22X)} )"),
        ("g4", "ax-mp", "g2 g4a"),
        ("g5a", "primrecmptpair", "", f"( ( {PR(C1X)} & {PR(C12X)} ) -> "
         f"{PR(PRX)} )"),
        ("g5", "mp2an", "g1 g3 g5a"),
        ("g6a", "primrecmptco", "", f"( ( {PR(PRX)} & {PFR} ) -> "
         f"{PR('( F ` ' + PRX + ' )')} )"),
        ("g6", "mpan", "g5 g6a"),
        ("g8a", "primrecmptsuc", "", f"( {PR(C12X)} -> "
         f"{PR('( ' + C12X + ' + 1 )')} )"),
        ("g8", "ax-mp", "g3 g8a"),
        ("g9a", "primrecmptif0", "", f"( ( {PR('( F ` ' + PRX + ' )')} & "
         f"{PR(C12X)} & {PR('( ' + C12X + ' + 1 )')} ) -> {PR(INX)} )"),
        ("g9b", "mp3an23", "g3 g8 g9a"),
        ("g9", "syl", "g6 g9b"),
        ("g10a", "primrecmptiflt", "", f"( ( ( {PR(C22X)} & {PR(C12X)} ) & "
         f"( {PR(C22X)} & {PR(INX)} ) ) -> {PR(GBX)} )"),
        ("h1", "pm3.2i", "g4 g3", f"( {PR(C22X)} & {PR(C12X)} )"),
        ("h2", "a1i", "h1", f"( {PFR} -> ( {PR(C22X)} & {PR(C12X)} ) )"),
        ("h3", "a1i", "g4", f"( {PFR} -> {PR(C22X)} )"),
        ("h4", "jca", "h3 g9"),
        ("h5", "jca", "h2 h4"),
        ("r2", "syl", "h5 g10a"),
        # typing
        ("q0", "prlembminnn0", "", f"( {C2N} e. NN0 -> {BMN} e. NN0 )"),
        ("q1", "nc2ndcl", "", f"( n e. NN0 -> {C2N} e. NN0 )"),
        ("q2", "syl", "q1 q0"),
        ("q3", "adantl", "q2", f"( {PNB} -> {BMN} e. NN0 )"),
        ("q4", "eqid", "", f"{BMM} = {BMM}"),
        ("r3", "fmptd", "q3 q4", f"( {PFR} -> {BMM} : NN0 --> NN0 )"),
        # base
        ("a0", "simpr", "", f"( {PA6} -> a e. NN0 )"),
        ("z0", "0nn0", ""),
        ("z1", "a1i", "z0", f"( {PA6} -> 0 e. NN0 )"),
        ("v0", "prlembminval", "", f"( ( a e. NN0 & 0 e. NN0 ) -> "
         f"( {BMM} ` ( a NCPair 0 ) ) = {BMk('0', 'a')} )"),
        ("v1", "syl2anc", "a0 z1 v0"),
        ("w4", "prlembmin0", "", f"{BMk('0', 'a')} = 0"),
        ("w5", "eqtrdi", "v1 w4"),
        ("w6a", "c0ex", ""),
        ("w6b", "fvconst2", "w6a", "( a e. NN0 -> ( ( NN0 X. { 0 } ) ` a ) = 0 )"),
        ("w6", "syl", "a0 w6b"),
        ("r4", "eqtr4d", "w5 w6"),
        # step
        ("x1", "simp1", "", f"( {XK6} -> {PFR} )"),
        ("x2", "simp2", "", f"( {XK6} -> a e. NN0 )"),
        ("x3", "simp3", "", f"( {XK6} -> k e. NN0 )"),
        ("y1a", "prlembminval", "", f"( ( a e. NN0 & k e. NN0 ) -> {V7} = {MK7} )"),
        ("y1", "syl2anc", "x2 x3 y1a"),
        ("y2a", "syl", "x1 r3"),
        ("y2b", "ncpaircl", "", "( ( a e. NN0 & k e. NN0 ) -> ( a NCPair k ) "
         "e. NN0 )"),
        ("y2c", "syl2anc", "x2 x3 y2b"),
        ("y2d", "ffvelcdm", "", f"( ( {BMM} : NN0 --> NN0 & ( a NCPair k ) e. NN0 )"
         f" -> {V7} e. NN0 )"),
        ("y2", "syl2anc", "y2a y2c y2d"),
        ("y3a", "ncpaircl", "", f"( ( k e. NN0 & {V7} e. NN0 ) -> {W7} e. NN0 )"),
        ("y3", "syl2anc", "x3 y2 y3a"),
        ("y4a", "ncpaircl", "", f"( ( a e. NN0 & {W7} e. NN0 ) -> {Z7} e. NN0 )"),
        ("y4", "syl2anc", "x2 y3 y4a"),
        ("f1", "fveq2", "", f"( x = {Z7} -> {C1X} = {ZT[0]} )"),
        ("f2", "fveq2", "", f"( x = {Z7} -> {C2X} = ( NC2nd ` {Z7} ) )"),
        ("f3", "fveq2d", "f2", f"( x = {Z7} -> {C12X} = {ZT[1]} )"),
        ("f6", "fveq2d", "f2", f"( x = {Z7} -> {C22X} = {ZT[2]} )"),
    ] + gsub("f7", f"x = {Z7}", (C1X, C12X, C22X), ZT, "f1", "f3", "f6") + [
        ("f8", "eqid", "", f"{GBM} = {GBM}"),
        ("f9", "elex", "", f"( {gb(*ZT)} e. NN0 -> {gb(*ZT)} e. _V )"),
    ] + [
        ("z1a", "nc1stpair", "", f"( ( a e. NN0 & {W7} e. NN0 ) -> "
         f"{ZT[0]} = a )"),
        ("zz1", "syl2anc", "x2 y3 z1a"),
        ("z2a", "nc2ndpair", "", f"( ( a e. NN0 & {W7} e. NN0 ) -> "
         f"( NC2nd ` {Z7} ) = {W7} )"),
        ("zz2", "syl2anc", "x2 y3 z2a"),
        ("zz3", "fveq2d", "zz2", f"( {XK6} -> {ZT[1]} = ( NC1st ` {W7} ) )"),
        ("z4a", "nc1stpair", "", f"( ( k e. NN0 & {V7} e. NN0 ) -> "
         f"( NC1st ` {W7} ) = k )"),
        ("zz4", "syl2anc", "x3 y2 z4a"),
        ("zz5", "eqtrd", "zz3 zz4"),
        ("zz6", "fveq2d", "zz2", f"( {XK6} -> {ZT[2]} = ( NC2nd ` {W7} ) )"),
        ("z7a", "nc2ndpair", "", f"( ( k e. NN0 & {V7} e. NN0 ) -> "
         f"( NC2nd ` {W7} ) = {V7} )"),
        ("zz7", "syl2anc", "x3 y2 z7a"),
        ("zz8", "eqtrd", "zz6 zz7"),
    ] + gsub("t1", XK6, ZT, ("a", "k", V7), "zz1", "zz5", "zz8") + [
        ("ea", "eqidd", "", f"( {XK6} -> a = a )"),
        ("ek", "eqidd", "", f"( {XK6} -> k = k )"),
    ] + gsub("t2", XK6, ("a", "k", V7), ("a", "k", MK7), "ea", "ek", "y1") + [
        ("t3", "eqtrd", "t1 t2"),
        # value of G at Z is a nonnegative integer since it equals t3's rhs
        ("s0", "prlembminsuc", "", f"( k e. NN0 -> {BMk('( k + 1 )', 'a')} = "
         f"{gb('a', 'k', MK7)} )"),
        ("s1", "syl", "x3 s0"),
        ("s2a", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("s2b", "syl", "x3 s2a"),
        ("s2c", "prlembminnn0", "", f"( ( k + 1 ) e. NN0 -> "
         f"{BMk('( k + 1 )', 'a')} e. NN0 )"),
        ("s2", "syl", "s2b s2c"),
        ("s3", "eqeltrrd", "s1 s2"),
        ("s4", "eqeltrd", "t3 s3"),
        ("f10", "syl", "s4 f9"),
        ("f11", "fvmptd3", "f8 f7 y4 f10"),
        ("g", "eqtrd", "f11 t3"),
        ("l1a", "prlembminval", "", f"( ( a e. NN0 & ( k + 1 ) e. NN0 ) -> "
         f"( {BMM} ` ( a NCPair ( k + 1 ) ) ) = {BMk('( k + 1 )', 'a')} )"),
        ("l1", "syl2anc", "x2 s2b l1a"),
        ("m1", "eqtrd", "l1 s1"),
        ("r5", "eqtr4d", "m1 g"),
        ("qed", "primrecmptrec", "r1 r2 r3 r4 r5"),
    ],
    dv=["$d a i k n x F $."],
)



DK = "( D e. NN0 & K e. NN0 )"
ND = "( D + 1 )"
RD = f"( K mod {ND} )"
MIF = f"if ( {RD} = D , 0 , ( {RD} + 1 ) )"
DK1 = f"( {DK} & {RD} = D )"
DK2 = f"( {DK} & -. {RD} = D )"
prlemmodsuc = T(
    "prlemmodsuc",
    "Recursion for the remainder modulo ` ( D + 1 ) ` :  the remainder of "
    "` ( K + 1 ) ` is zero after the remainder ` D ` , and the successor of "
    "the remainder of ` K ` otherwise.",
    f"( {DK} -> ( ( K + 1 ) mod {ND} ) = {MIF} )",
    [
        ("d0", "simpl", "", f"( {DK} -> D e. NN0 )"),
        ("k0", "simpr", "", f"( {DK} -> K e. NN0 )"),
        ("n0", "nn0p1nn", "", f"( D e. NN0 -> {ND} e. NN )"),
        ("n1", "syl", "d0 n0"),
        ("np", "nnrpd", "n1"),
        ("kz", "nn0zd", "k0"),
        ("kr", "nn0red", "k0"),
        ("r0", "zmodcl", "", f"( ( K e. ZZ & {ND} e. NN ) -> {RD} e. NN0 )"),
        ("r1", "syl2anc", "kz n1 r0"),
        ("rr", "nn0red", "r1"),
        ("dc", "nn0cnd", "d0"),
        ("oc", "1cnd", "", f"( {DK} -> 1 e. CC )"),
        ("dn", "pncand", "dc oc"),
        # case R = D
        ("a1", "simpr", "", f"( {DK1} -> {RD} = D )"),
        ("a2", "adantr", "dn", f"( {DK1} -> ( {ND} - 1 ) = D )"),
        ("a3", "eqtr4d", "a1 a2"),
        ("a4", "modm1p1mod0", "", f"( ( K e. RR & {ND} e. RR+ ) -> ( {RD} = "
         f"( {ND} - 1 ) -> ( ( K + 1 ) mod {ND} ) = 0 ) )"),
        ("a5", "syl2anc", "kr np a4"),
        ("a6", "adantr", "a5", f"( {DK1} -> ( {RD} = ( {ND} - 1 ) -> "
         f"( ( K + 1 ) mod {ND} ) = 0 ) )"),
        ("a7", "mpd", "a3 a6"),
        ("a8", "iftrue", "", f"( {RD} = D -> {MIF} = 0 )"),
        ("a9", "syl", "a1 a8"),
        ("ares", "eqtr4d", "a7 a9"),
        # case R =/= D
        ("b1", "simpr", "", f"( {DK2} -> -. {RD} = D )"),
        ("b2", "neqned", "b1"),
        ("b3", "necomd", "b2"),
        ("b4a", "modlt", "", f"( ( K e. RR & {ND} e. RR+ ) -> {RD} < {ND} )"),
        ("b4b", "syl2anc", "kr np b4a"),
        ("b4", "adantr", "b4b", f"( {DK2} -> {RD} < {ND} )"),
        ("b5a", "nn0leltp1", "", f"( ( {RD} e. NN0 & D e. NN0 ) -> ( {RD} <_ D "
         f"<-> {RD} < {ND} ) )"),
        ("b5b", "syl2anc", "r1 d0 b5a"),
        ("b5c", "adantr", "b5b", f"( {DK2} -> ( {RD} <_ D <-> {RD} < {ND} ) )"),
        ("b5", "mpbird", "b4 b5c"),
        ("b6a", "ltlen", "", f"( ( {RD} e. RR & D e. RR ) -> ( {RD} < D <-> "
         f"( {RD} <_ D & D =/= {RD} ) ) )"),
        ("dr", "nn0red", "d0"),
        ("b6b", "syl2anc", "rr dr b6a"),
        ("b6c", "adantr", "b6b", f"( {DK2} -> ( {RD} < D <-> ( {RD} <_ D & "
         f"D =/= {RD} ) ) )"),
        ("b6", "mpbir2and", "b5 b3 b6c"),
        ("b7a", "adantr", "dn", f"( {DK2} -> ( {ND} - 1 ) = D )"),
        ("b7", "breqtrrd", "b6 b7a"),
        ("b8a", "modltm1p1mod", "", f"( ( K e. RR & {ND} e. RR+ & {RD} < "
         f"( {ND} - 1 ) ) -> ( ( K + 1 ) mod {ND} ) = ( {RD} + 1 ) )"),
        ("b8b", "adantr", "kr", f"( {DK2} -> K e. RR )"),
        ("b8c", "adantr", "np", f"( {DK2} -> {ND} e. RR+ )"),
        ("b8", "syl3anc", "b8b b8c b7 b8a"),
        ("b9", "iffalse", "", f"( -. {RD} = D -> {MIF} = ( {RD} + 1 ) )"),
        ("b10", "syl", "b1 b9"),
        ("bres", "eqtr4d", "b8 b10"),
        ("qed", "pm2.61dan", "ares bres"),
    ],
)

FLK = f"( |_ ` ( K / {ND} ) )"
FLK1 = f"( |_ ` ( ( K + 1 ) / {ND} ) )"
DIF = f"if ( ( ( K + 1 ) mod {ND} ) = 0 , 1 , 0 )"
prlemdivsuc = T(
    "prlemdivsuc",
    "Recursion for the integer quotient by ` ( D + 1 ) ` :  it grows by one "
    "exactly when the remainder of ` ( K + 1 ) ` is zero, by ~ fldivp1 .",
    f"( {DK} -> {FLK1} = ( {DIF} + {FLK} ) )",
    [
        ("d0", "simpl", "", f"( {DK} -> D e. NN0 )"),
        ("k0", "simpr", "", f"( {DK} -> K e. NN0 )"),
        ("n0", "nn0p1nn", "", f"( D e. NN0 -> {ND} e. NN )"),
        ("n1", "syl", "d0 n0"),
        ("kz", "nn0zd", "k0"),
        ("f0", "fldivp1", "", f"( ( K e. ZZ & {ND} e. NN ) -> ( {FLK1} - {FLK} ) "
         f"= if ( {ND} || ( K + 1 ) , 1 , 0 ) )"),
        ("f", "syl2anc", "kz n1 f0"),
        ("k1z", "peano2zd", "kz"),
        ("g0", "dvdsval3", "", f"( ( {ND} e. NN & ( K + 1 ) e. ZZ ) -> ( {ND} || "
         f"( K + 1 ) <-> ( ( K + 1 ) mod {ND} ) = 0 ) )"),
        ("g1", "syl2anc", "n1 k1z g0"),
        ("g2", "ifbid", "g1", f"( {DK} -> if ( {ND} || ( K + 1 ) , 1 , 0 ) = "
         f"{DIF} )"),
        ("h", "eqtrd", "f g2"),
        ("k1a", "peano2nn0", "", "( K e. NN0 -> ( K + 1 ) e. NN0 )"),
        ("k1", "syl", "k0 k1a"),
        ("x0", "fldivnn0", "", f"( ( ( K + 1 ) e. NN0 & {ND} e. NN ) -> "
         f"{FLK1} e. NN0 )"),
        ("x1", "syl2anc", "k1 n1 x0"),
        ("xc", "nn0cnd", "x1"),
        ("y0", "fldivnn0", "", f"( ( K e. NN0 & {ND} e. NN ) -> {FLK} e. NN0 )"),
        ("y1", "syl2anc", "k0 n1 y0"),
        ("yc", "nn0cnd", "y1"),
        ("p", "npcand", "xc yc"),
        ("q", "oveq1d", "h", f"( {DK} -> ( ( {FLK1} - {FLK} ) + {FLK} ) = "
         f"( {DIF} + {FLK} ) )"),
        ("qed", "eqtr3d", "p q"),
    ],
)


def mb(t):
    return f"( ( NC2nd ` {t} ) mod ( ( NC1st ` {t} ) + 1 ) )"


def db(t):
    return f"( |_ ` ( ( NC2nd ` {t} ) / ( ( NC1st ` {t} ) + 1 ) ) )"


MODH = M(mb("m"), "m")
DIVH = M(db("m"), "m")


def valthm(label, h, body, res, text):
    p1, p2 = f"( NC1st ` {PAK} )", f"( NC2nd ` {PAK} )"
    return T(
        label, text, f"( {AKC} -> ( {h} ` {PAK} ) = {res('A', 'K')} )",
        [
            ("p0", "ncpaircl", "", f"( {AKC} -> {PAK} e. NN0 )"),
            ("p1", "id", "", f"( {AKC} -> {AKC} )"),
            ("p", "syl", "p1 p0"),
            ("h1", "fveq2", "", f"( m = {PAK} -> ( NC1st ` m ) = {p1} )"),
            ("h2", "fveq2", "", f"( m = {PAK} -> ( NC2nd ` m ) = {p2} )"),
        ] + res.sub("h", f"m = {PAK}", "( NC1st ` m )", "( NC2nd ` m )", p1,
                    p2, "h1", "h2") + [
            ("b0", "eqid", "", f"{h} = {h}"),
            ("b1", res.ex, "", f"{res(p1, p2)} e. _V"),
            ("b2", "a1i", "b1", f"( {AKC} -> {res(p1, p2)} e. _V )"),
            ("v", "fvmptd3", "b0 h p b2"),
            ("c1", "nc1stpair", "", f"( {AKC} -> {p1} = A )"),
            ("c2", "nc2ndpair", "", f"( {AKC} -> {p2} = K )"),
        ] + res.sub("e", AKC, p1, p2, "A", "K", "c1", "c2") + [
            ("qed", "eqtrd", "v e"),
        ],
        dv=["$d m A $.", "$d m K $."],
    )


class Res:
    """A binary expression ` f(a, k) ` with its substitution steps."""

    def __init__(self, f, outer, ex):
        self.f, self.outer, self.ex = f, outer, ex

    def __call__(self, a, k):
        return self.f(a, k)

    def sub(self, tag, ctx, a1, k1, a2, k2, ea, ek):
        inner1, inner2 = f"( {a1} + 1 )", f"( {a2} + 1 )"
        out = [
            (f"{tag}a", "oveq1d", ea, f"( {ctx} -> {inner1} = {inner2} )"),
        ]
        if self.outer == "mod":
            out.append((tag, "oveq12d", f"{ek} {tag}a", f"( {ctx} -> "
                        f"{self(a1, k1)} = {self(a2, k2)} )"))
        else:
            out += [
                (f"{tag}b", "oveq12d", f"{ek} {tag}a", f"( {ctx} -> "
                 f"( {k1} / {inner1} ) = ( {k2} / {inner2} ) )"),
                (tag, "fveq2d", f"{tag}b", f"( {ctx} -> {self(a1, k1)} = "
                 f"{self(a2, k2)} )"),
            ]
        return out


RMOD = Res(lambda a, k: f"( {k} mod ( {a} + 1 ) )", "mod", "ovex")
RDIV = Res(lambda a, k: f"( |_ ` ( {k} / ( {a} + 1 ) ) )", "div", "fvex")
prlemmodval = valthm(
    "prlemmodval", MODH, mb, RMOD,
    "Lemma for ~ primrecmod :  value of the remainder with swapped "
    "arguments at a pair.")
prlemdivval = valthm(
    "prlemdivval", DIVH, db, RDIV,
    "Lemma for ~ primrecdiv :  value of the integer quotient with swapped "
    "arguments at a pair.")


def proj3(tag, ctx, h, ss):
    """Projection steps for ` Z = ( a NCPair ( k NCPair V ) ) ` with
    ` V = ( h ` ( a NCPair k ) ) ` ; uses steps ` x2 ` , ` x3 ` (a, k) and
    ` ss ` : ` ( ctx -> h : NN0 --> NN0 ) ` .  Gives ` tagv ` (V e. NN0),
    ` tagz ` (Z e. NN0), ` tag1 ` , ` tag5 ` , ` tag8 ` ."""
    V = f"( {h} ` ( a NCPair k ) )"
    W = f"( k NCPair {V} )"
    Z = f"( a NCPair {W} )"
    return [
        (f"{tag}a", "ncpaircl", "", "( ( a e. NN0 & k e. NN0 ) -> ( a NCPair k ) "
         "e. NN0 )"),
        (f"{tag}b", "syl2anc", f"x2 x3 {tag}a"),
        (f"{tag}c", "ffvelcdm", "", f"( ( {h} : NN0 --> NN0 & ( a NCPair k ) e. "
         f"NN0 ) -> {V} e. NN0 )"),
        (f"{tag}v", "syl2anc", f"{ss} {tag}b {tag}c"),
        (f"{tag}d", "ncpaircl", "", f"( ( k e. NN0 & {V} e. NN0 ) -> {W} e. NN0 )"),
        (f"{tag}w", "syl2anc", f"x3 {tag}v {tag}d"),
        (f"{tag}e", "ncpaircl", "", f"( ( a e. NN0 & {W} e. NN0 ) -> {Z} e. NN0 )"),
        (f"{tag}z", "syl2anc", f"x2 {tag}w {tag}e"),
        (f"{tag}f", "nc1stpair", "", f"( ( a e. NN0 & {W} e. NN0 ) -> "
         f"( NC1st ` {Z} ) = a )"),
        (f"{tag}1", "syl2anc", f"x2 {tag}w {tag}f"),
        (f"{tag}g", "nc2ndpair", "", f"( ( a e. NN0 & {W} e. NN0 ) -> "
         f"( NC2nd ` {Z} ) = {W} )"),
        (f"{tag}2", "syl2anc", f"x2 {tag}w {tag}g"),
        (f"{tag}3", "fveq2d", f"{tag}2", f"( {ctx} -> ( NC1st ` ( NC2nd ` {Z} ) ) "
         f"= ( NC1st ` {W} ) )"),
        (f"{tag}h", "nc1stpair", "", f"( ( k e. NN0 & {V} e. NN0 ) -> "
         f"( NC1st ` {W} ) = k )"),
        (f"{tag}4", "syl2anc", f"x3 {tag}v {tag}h"),
        (f"{tag}5", "eqtrd", f"{tag}3 {tag}4"),
        (f"{tag}6", "fveq2d", f"{tag}2", f"( {ctx} -> ( NC2nd ` ( NC2nd ` {Z} ) ) "
         f"= ( NC2nd ` {W} ) )"),
        (f"{tag}i", "nc2ndpair", "", f"( ( k e. NN0 & {V} e. NN0 ) -> "
         f"( NC2nd ` {W} ) = {V} )"),
        (f"{tag}7", "syl2anc", f"x3 {tag}v {tag}i"),
        (f"{tag}8", "eqtrd", f"{tag}6 {tag}7"),
    ]


def zt(h):
    V = f"( {h} ` ( a NCPair k ) )"
    Z = f"( a NCPair ( k NCPair {V} ) )"
    return Z, (f"( NC1st ` {Z} )", f"( NC1st ` ( NC2nd ` {Z} ) )",
               f"( NC2nd ` ( NC2nd ` {Z} ) )"), V


XT = "( T. & a e. NN0 & k e. NN0 )"
PT = "( T. & a e. NN0 )"


def mg(c1, c22):
    return f"if ( {c22} = {c1} , 0 , ( {c22} + 1 ) )"


def mgsub(tag, ctx, x, y, e1, e22):
    return [
        (f"{tag}c", "eqeq12d", f"{e22} {e1}", f"( {ctx} -> ( {x[1]} = {x[0]} <-> "
         f"{y[1]} = {y[0]} ) )"),
        (f"{tag}s", "oveq1d", e22, f"( {ctx} -> ( {x[1]} + 1 ) = ( {y[1]} + 1 ) )"),
        (tag, "ifbieq2d", f"{tag}c {tag}s", f"( {ctx} -> {mg(*x)} = {mg(*y)} )"),
    ]


ZM, ZMT, VM = zt(MODH)
GMX = mg(C1X, C22X)
prlemmodrec = T(
    "prlemmodrec",
    "Lemma for ~ primrecmod :  the remainder with swapped arguments is "
    "primitive recursive, by primitive recursion ~ primrecmptrec with "
    "~ prlemmodsuc .",
    f"{MODH} e. PrimRec",
    [
        ("r1a", "primrec0", ""),
        ("r1", "a1i", "r1a", "( T. -> ( NN0 X. { 0 } ) e. PrimRec )"),
        ("gi", "primrecmptid", "", f"{PR('x')}"),
        ("g1a", "primrecmpt1st", "", f"( {PR('x')} -> {PR(C1X)} )"),
        ("g1", "ax-mp", "gi g1a"),
        ("g2a", "primrecmpt2nd", "", f"( {PR('x')} -> {PR(C2X)} )"),
        ("g2", "ax-mp", "gi g2a"),
        ("g4a", "primrecmpt2nd", "", f"( {PR(C2X)} -> {PR(C22X)} )"),
        ("g4", "ax-mp", "g2 g4a"),
        ("g5a", "primrecmptsuc", "", f"( {PR(C22X)} -> "
         f"{PR('( ' + C22X + ' + 1 )')} )"),
        ("g5", "ax-mp", "g4 g5a"),
        ("g6a", "primrecmptconst", "", f"( 0 e. NN0 -> {PR('0')} )"),
        ("z0", "0nn0", ""),
        ("g6", "ax-mp", "z0 g6a"),
        ("g7", "pm3.2i", "g4 g1", f"( {PR(C22X)} & {PR(C1X)} )"),
        ("g8", "pm3.2i", "g6 g5", f"( {PR('0')} & {PR('( ' + C22X + ' + 1 )')} )"),
        ("g9", "pm3.2i", "g7 g8"),
        ("g10", "primrecmptifeq", "", f"( ( ( {PR(C22X)} & {PR(C1X)} ) & "
         f"( {PR('0')} & {PR('( ' + C22X + ' + 1 )')} ) ) -> {PR(GMX)} )"),
        ("g11", "ax-mp", "g9 g10"),
        ("r2", "a1i", "g11", f"( T. -> {PR(GMX)} )"),
        # typing
        ("t1", "nc2ndcl", "", "( m e. NN0 -> ( NC2nd ` m ) e. NN0 )"),
        ("t2", "nn0zd", "t1"),
        ("t3", "nc1stcl", "", "( m e. NN0 -> ( NC1st ` m ) e. NN0 )"),
        ("t4", "nn0p1nn", "", "( ( NC1st ` m ) e. NN0 -> ( ( NC1st ` m ) + 1 ) "
         "e. NN )"),
        ("t5", "syl", "t3 t4"),
        ("t6", "zmodcl", "", f"( ( ( NC2nd ` m ) e. ZZ & ( ( NC1st ` m ) + 1 ) e. "
         f"NN ) -> {mb('m')} e. NN0 )"),
        ("t7", "syl2anc", "t2 t5 t6"),
        ("t8", "eqid", "", f"{MODH} = {MODH}"),
        ("t9", "fmpti", "t8 t7", f"{MODH} : NN0 --> NN0"),
        ("r3", "a1i", "t9", f"( T. -> {MODH} : NN0 --> NN0 )"),
        # base
        ("a0", "simpr", "", f"( {PT} -> a e. NN0 )"),
        ("az", "a1i", "z0", f"( {PT} -> 0 e. NN0 )"),
        ("v0", "prlemmodval", "", f"( ( a e. NN0 & 0 e. NN0 ) -> ( {MODH} ` "
         "( a NCPair 0 ) ) = ( 0 mod ( a + 1 ) ) )"),
        ("v1", "syl2anc", "a0 az v0"),
        ("v2a", "nn0p1nn", "", "( a e. NN0 -> ( a + 1 ) e. NN )"),
        ("v2b", "syl", "a0 v2a"),
        ("v2c", "nnrpd", "v2b"),
        ("v2d", "0mod", "", "( ( a + 1 ) e. RR+ -> ( 0 mod ( a + 1 ) ) = 0 )"),
        ("v2", "syl", "v2c v2d"),
        ("v3", "eqtrd", "v1 v2"),
        ("w6a", "c0ex", ""),
        ("w6b", "fvconst2", "w6a", "( a e. NN0 -> ( ( NN0 X. { 0 } ) ` a ) = 0 )"),
        ("w6", "syl", "a0 w6b"),
        ("r4", "eqtr4d", "v3 w6"),
        # step
        ("x2", "simp2", "", f"( {XT} -> a e. NN0 )"),
        ("x3", "simp3", "", f"( {XT} -> k e. NN0 )"),
        ("xs", "a1i", "t9", f"( {XT} -> {MODH} : NN0 --> NN0 )"),
    ] + proj3("y", XT, MODH, "xs") + [
        ("f1", "fveq2", "", f"( x = {ZM} -> {C1X} = {ZMT[0]} )"),
        ("f2", "fveq2", "", f"( x = {ZM} -> {C2X} = ( NC2nd ` {ZM} ) )"),
        ("f6", "fveq2d", "f2", f"( x = {ZM} -> {C22X} = {ZMT[2]} )"),
    ] + mgsub("f7", f"x = {ZM}", (C1X, C22X), (ZMT[0], ZMT[2]), "f1", "f6") + [
        ("f8", "eqid", "", f"{M(GMX)} = {M(GMX)}"),
        ("f9a", "c0ex", ""),
        ("f9b", "ovex", "", f"( {ZMT[2]} + 1 ) e. _V"),
        ("f9", "ifex", "f9a f9b", f"{mg(ZMT[0], ZMT[2])} e. _V"),
        ("f10", "a1i", "f9", f"( {XT} -> {mg(ZMT[0], ZMT[2])} e. _V )"),
        ("f11", "fvmptd3", "f8 f7 yz f10"),
    ] + mgsub("t1s", XT, (ZMT[0], ZMT[2]), ("a", VM), "y1", "y8") + [
        ("u0", "prlemmodval", "", f"( ( a e. NN0 & k e. NN0 ) -> {VM} = "
         "( k mod ( a + 1 ) ) )"),
        ("u1", "syl2anc", "x2 x3 u0"),
        ("ua", "eqidd", "", f"( {XT} -> a = a )"),
    ] + mgsub("t2s", XT, ("a", VM), ("a", "( k mod ( a + 1 ) )"), "ua", "u1") + [
        ("g", "3eqtrd", "f11 t1s t2s"),
        ("l0", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("l1", "syl", "x3 l0"),
        ("l2a", "prlemmodval", "", f"( ( a e. NN0 & ( k + 1 ) e. NN0 ) -> "
         f"( {MODH} ` ( a NCPair ( k + 1 ) ) ) = ( ( k + 1 ) mod ( a + 1 ) ) )"),
        ("l2", "syl2anc", "x2 l1 l2a"),
        ("l3a", "prlemmodsuc", "", "( ( a e. NN0 & k e. NN0 ) -> ( ( k + 1 ) mod "
         f"( a + 1 ) ) = {mg('a', '( k mod ( a + 1 ) )')} )"),
        ("l3", "syl2anc", "x2 x3 l3a"),
        ("l4", "eqtrd", "l2 l3"),
        ("r5", "eqtr4d", "l4 g"),
        ("e", "primrecmptrec", "r1 r2 r3 r4 r5"),
        ("qed", "mptru", "e"),
    ],
    dv=["$d a k m x $."],
)


def swapthm(label, h, hlem, vlem, res, text):
    sw = "( ( NC2nd ` n ) NCPair ( NC1st ` n ) )"
    tgt = res("( NC2nd ` n )", "( NC1st ` n )")
    return T(
        label, text, f"{M(tgt, 'n')} e. PrimRec",
        [
            ("a", "primrecmptid", "", f"{PR('n', 'n')}"),
            ("b0", "primrecmpt2nd", "", f"( {PR('n', 'n')} -> "
             f"{PR('( NC2nd ` n )', 'n')} )"),
            ("b", "ax-mp", "a b0"),
            ("c0", "primrecmpt1st", "", f"( {PR('n', 'n')} -> "
             f"{PR('( NC1st ` n )', 'n')} )"),
            ("c", "ax-mp", "a c0"),
            ("d0", "primrecmptpair", "", f"( ( {PR('( NC2nd ` n )', 'n')} & "
             f"{PR('( NC1st ` n )', 'n')} ) -> {PR(sw, 'n')} )"),
            ("d", "mp2an", "b c d0"),
            ("e0", hlem, "", f"{h} e. PrimRec"),
            ("f0", "primrecmptco", "", f"( ( {PR(sw, 'n')} & {h} e. PrimRec ) -> "
             f"{PR('( ' + h + ' ` ' + sw + ' )', 'n')} )"),
            ("f", "mp2an", "d e0 f0"),
            ("g1", "nc2ndcl", "", "( n e. NN0 -> ( NC2nd ` n ) e. NN0 )"),
            ("g2", "nc1stcl", "", "( n e. NN0 -> ( NC1st ` n ) e. NN0 )"),
            ("g3", vlem, "", f"( ( ( NC2nd ` n ) e. NN0 & ( NC1st ` n ) e. NN0 ) "
             f"-> ( {h} ` {sw} ) = {tgt} )"),
            ("g4", "syl2anc", "g1 g2 g3"),
            ("g5", "mpteq2ia", "g4", f"{M('( ' + h + ' ` ' + sw + ' )', 'n')} = "
             f"{M(tgt, 'n')}"),
            ("g6", "eleq1i", "g5", f"( {PR('( ' + h + ' ` ' + sw + ' )', 'n')} "
             f"<-> {M(tgt, 'n')} e. PrimRec )"),
            ("qed", "mpbi", "f g6"),
        ],
        dv=["$d m n $."],
    )


primrecmod = swapthm(
    "primrecmod", MODH, "prlemmodrec", "prlemmodval", RMOD,
    "The remainder ` ( a mod ( b + 1 ) ) ` is primitive recursive as a "
    "function of the pair of ` a ` and ` b ` .")



def dg(c1, c12, c22):
    return (f"( if ( ( {MODH} ` ( {c1} NCPair ( {c12} + 1 ) ) ) = 0 , 1 , 0 ) "
            f"+ {c22} )")


def dgsub(tag, ctx, x, y, e1, e12, e22):
    px, py = f"( {x[0]} NCPair ( {x[1]} + 1 ) )", f"( {y[0]} NCPair ( {y[1]} + 1 ) )"
    return [
        (f"{tag}s", "oveq1d", e12, f"( {ctx} -> ( {x[1]} + 1 ) = ( {y[1]} + 1 ) )"),
        (f"{tag}p", "oveq12d", f"{e1} {tag}s", f"( {ctx} -> {px} = {py} )"),
        (f"{tag}f", "fveq2d", f"{tag}p", f"( {ctx} -> ( {MODH} ` {px} ) = "
         f"( {MODH} ` {py} ) )"),
        (f"{tag}q", "eqeq1d", f"{tag}f", f"( {ctx} -> ( ( {MODH} ` {px} ) = 0 "
         f"<-> ( {MODH} ` {py} ) = 0 ) )"),
        (f"{tag}i", "ifbid", f"{tag}q", f"( {ctx} -> if ( ( {MODH} ` {px} ) = 0 "
         f", 1 , 0 ) = if ( ( {MODH} ` {py} ) = 0 , 1 , 0 ) )"),
        (tag, "oveq12d", f"{tag}i {e22}", f"( {ctx} -> {dg(*x)} = {dg(*y)} )"),
    ]


ZD, ZDT, VD = zt(DIVH)
GDX = dg(C1X, C12X, C22X)
P1X = f"( {C1X} NCPair ( {C12X} + 1 ) )"
P2X = f"( {MODH} ` {P1X} )"
IF2X = f"if ( {P2X} = 0 , 1 , 0 )"
FLA = "( |_ ` ( k / ( a + 1 ) ) )"
MA1 = "( ( k + 1 ) mod ( a + 1 ) )"
prlemdivrec = T(
    "prlemdivrec",
    "Lemma for ~ primrecdiv :  the integer quotient with swapped arguments "
    "is primitive recursive, by primitive recursion ~ primrecmptrec with "
    "~ prlemdivsuc and ~ prlemmodrec .",
    f"{DIVH} e. PrimRec",
    [
        ("r1a", "primrec0", ""),
        ("r1", "a1i", "r1a", "( T. -> ( NN0 X. { 0 } ) e. PrimRec )"),
        ("gi", "primrecmptid", "", f"{PR('x')}"),
        ("g1a", "primrecmpt1st", "", f"( {PR('x')} -> {PR(C1X)} )"),
        ("g1", "ax-mp", "gi g1a"),
        ("g2a", "primrecmpt2nd", "", f"( {PR('x')} -> {PR(C2X)} )"),
        ("g2", "ax-mp", "gi g2a"),
        ("g3a", "primrecmpt1st", "", f"( {PR(C2X)} -> {PR(C12X)} )"),
        ("g3", "ax-mp", "g2 g3a"),
        ("g4a", "primrecmpt2nd", "", f"( {PR(C2X)} -> {PR(C22X)} )"),
        ("g4", "ax-mp", "g2 g4a"),
        ("g5a", "primrecmptsuc", "", f"( {PR(C12X)} -> "
         f"{PR('( ' + C12X + ' + 1 )')} )"),
        ("g5", "ax-mp", "g3 g5a"),
        ("g6a", "primrecmptpair", "", f"( ( {PR(C1X)} & "
         f"{PR('( ' + C12X + ' + 1 )')} ) -> {PR(P1X)} )"),
        ("g6", "mp2an", "g1 g5 g6a"),
        ("g7a", "prlemmodrec", "", f"{MODH} e. PrimRec"),
        ("g7b", "primrecmptco", "", f"( ( {PR(P1X)} & {MODH} e. PrimRec ) -> "
         f"{PR(P2X)} )"),
        ("g7", "mp2an", "g6 g7a g7b"),
        ("c0a", "primrecmptconst", "", f"( 0 e. NN0 -> {PR('0')} )"),
        ("z0", "0nn0", ""),
        ("c0", "ax-mp", "z0 c0a"),
        ("c1a", "primrecmptconst", "", f"( 1 e. NN0 -> {PR('1')} )"),
        ("o1", "1nn0", ""),
        ("c1", "ax-mp", "o1 c1a"),
        ("g8a", "primrecmptif0", "", f"( ( {PR(P2X)} & {PR('1')} & {PR('0')} ) -> "
         f"{PR(IF2X)} )"),
        ("g8", "mp3an", "g7 c1 c0 g8a"),
        ("g9a", "primrecmptadd", "", f"( ( {PR(IF2X)} & {PR(C22X)} ) -> "
         f"{PR(GDX)} )"),
        ("g9", "mp2an", "g8 g4 g9a"),
        ("r2", "a1i", "g9", f"( T. -> {PR(GDX)} )"),
        # typing
        ("t1", "nc2ndcl", "", "( m e. NN0 -> ( NC2nd ` m ) e. NN0 )"),
        ("t3", "nc1stcl", "", "( m e. NN0 -> ( NC1st ` m ) e. NN0 )"),
        ("t4", "nn0p1nn", "", "( ( NC1st ` m ) e. NN0 -> ( ( NC1st ` m ) + 1 ) "
         "e. NN )"),
        ("t5", "syl", "t3 t4"),
        ("t6", "fldivnn0", "", f"( ( ( NC2nd ` m ) e. NN0 & ( ( NC1st ` m ) + 1 ) "
         f"e. NN ) -> {db('m')} e. NN0 )"),
        ("t7", "syl2anc", "t1 t5 t6"),
        ("t8", "eqid", "", f"{DIVH} = {DIVH}"),
        ("t9", "fmpti", "t8 t7", f"{DIVH} : NN0 --> NN0"),
        ("r3", "a1i", "t9", f"( T. -> {DIVH} : NN0 --> NN0 )"),
        # base
        ("a0", "simpr", "", f"( {PT} -> a e. NN0 )"),
        ("az", "a1i", "z0", f"( {PT} -> 0 e. NN0 )"),
        ("v0", "prlemdivval", "", f"( ( a e. NN0 & 0 e. NN0 ) -> ( {DIVH} ` "
         "( a NCPair 0 ) ) = ( |_ ` ( 0 / ( a + 1 ) ) ) )"),
        ("v1", "syl2anc", "a0 az v0"),
        ("v2a", "nn0p1nn", "", "( a e. NN0 -> ( a + 1 ) e. NN )"),
        ("v2b", "syl", "a0 v2a"),
        ("v2c", "nncnd", "v2b"),
        ("v2d", "nnne0d", "v2b"),
        ("v2", "div0d", "v2c v2d"),
        ("v3", "fveq2d", "v2", f"( {PT} -> ( |_ ` ( 0 / ( a + 1 ) ) ) = "
         "( |_ ` 0 ) )"),
        ("v4a", "0z", ""),
        ("v4b", "flid", "", "( 0 e. ZZ -> ( |_ ` 0 ) = 0 )"),
        ("v4c", "ax-mp", "v4a v4b"),
        ("v5", "eqtrdi", "v3 v4c"),
        ("v6", "eqtrd", "v1 v5"),
        ("w6a", "c0ex", ""),
        ("w6b", "fvconst2", "w6a", "( a e. NN0 -> ( ( NN0 X. { 0 } ) ` a ) = 0 )"),
        ("w6", "syl", "a0 w6b"),
        ("r4", "eqtr4d", "v6 w6"),
        # step
        ("x2", "simp2", "", f"( {XT} -> a e. NN0 )"),
        ("x3", "simp3", "", f"( {XT} -> k e. NN0 )"),
        ("xs", "a1i", "t9", f"( {XT} -> {DIVH} : NN0 --> NN0 )"),
    ] + proj3("y", XT, DIVH, "xs") + [
        ("f1", "fveq2", "", f"( x = {ZD} -> {C1X} = {ZDT[0]} )"),
        ("f2", "fveq2", "", f"( x = {ZD} -> {C2X} = ( NC2nd ` {ZD} ) )"),
        ("f3", "fveq2d", "f2", f"( x = {ZD} -> {C12X} = {ZDT[1]} )"),
        ("f6", "fveq2d", "f2", f"( x = {ZD} -> {C22X} = {ZDT[2]} )"),
    ] + dgsub("f7", f"x = {ZD}", (C1X, C12X, C22X), ZDT, "f1", "f3", "f6") + [
        ("f8", "eqid", "", f"{M(GDX)} = {M(GDX)}"),
        ("f9", "ovex", "", f"{dg(*ZDT)} e. _V"),
        ("f10", "a1i", "f9", f"( {XT} -> {dg(*ZDT)} e. _V )"),
        ("f11", "fvmptd3", "f8 f7 yz f10"),
    ] + dgsub("t1s", XT, ZDT, ("a", "k", VD), "y1", "y5", "y8") + [
        ("l0", "peano2nn0", "", "( k e. NN0 -> ( k + 1 ) e. NN0 )"),
        ("l1", "syl", "x3 l0"),
        ("e1a", "prlemmodval", "", f"( ( a e. NN0 & ( k + 1 ) e. NN0 ) -> "
         f"( {MODH} ` ( a NCPair ( k + 1 ) ) ) = {MA1} )"),
        ("e1", "syl2anc", "x2 l1 e1a"),
        ("e2", "eqeq1d", "e1", f"( {XT} -> ( ( {MODH} ` ( a NCPair ( k + 1 ) ) ) "
         f"= 0 <-> {MA1} = 0 ) )"),
        ("e3", "ifbid", "e2", f"( {XT} -> if ( ( {MODH} ` ( a NCPair ( k + 1 ) ) "
         f") = 0 , 1 , 0 ) = if ( {MA1} = 0 , 1 , 0 ) )"),
        ("e4a", "prlemdivval", "", f"( ( a e. NN0 & k e. NN0 ) -> {VD} = {FLA} )"),
        ("e4", "syl2anc", "x2 x3 e4a"),
        ("e5", "oveq12d", "e3 e4", f"( {XT} -> {dg('a', 'k', VD)} = "
         f"( if ( {MA1} = 0 , 1 , 0 ) + {FLA} ) )"),
        ("g", "3eqtrd", "f11 t1s e5"),
        ("l2a", "prlemdivval", "", f"( ( a e. NN0 & ( k + 1 ) e. NN0 ) -> "
         f"( {DIVH} ` ( a NCPair ( k + 1 ) ) ) = "
         "( |_ ` ( ( k + 1 ) / ( a + 1 ) ) ) )"),
        ("l2", "syl2anc", "x2 l1 l2a"),
        ("l3a", "prlemdivsuc", "", "( ( a e. NN0 & k e. NN0 ) -> ( |_ ` ( ( k + 1 "
         f") / ( a + 1 ) ) ) = ( if ( {MA1} = 0 , 1 , 0 ) + {FLA} ) )"),
        ("l3", "syl2anc", "x2 x3 l3a"),
        ("l4", "eqtrd", "l2 l3"),
        ("r5", "eqtr4d", "l4 g"),
        ("e", "primrecmptrec", "r1 r2 r3 r4 r5"),
        ("qed", "mptru", "e"),
    ],
    dv=["$d a k m x $."],
)

primrecdiv = swapthm(
    "primrecdiv", DIVH, "prlemdivrec", "prlemdivval", RDIV,
    "The integer quotient ` ( |_ `` ( a / ( b + 1 ) ) ) ` is primitive "
    "recursive as a function of the pair of ` a ` and ` b ` .")

MODN = "( ( NC1st ` n ) mod ( ( NC2nd ` n ) + 1 ) )"
DVN = "( ( NC2nd ` n ) + 1 ) || ( NC1st ` n )"
primrecdvds = T(
    "primrecdvds",
    "Divisibility of ` a ` by ` ( b + 1 ) ` is primitive recursive as a "
    "function of the pair of ` a ` and ` b ` , as a characteristic function "
    "with value ` 0 ` for true and ` 1 ` for false.",
    f"{M('if ( ' + DVN + ' , 0 , 1 )', 'n')} e. PrimRec",
    [
        ("a", "primrecmod", "", f"{PR(MODN, 'n')}"),
        ("b0", "primrecmptconst", "", f"( 0 e. NN0 -> {PR('0', 'n')} )"),
        ("z0", "0nn0", ""),
        ("b", "ax-mp", "z0 b0"),
        ("c0", "primrecmptconst", "", f"( 1 e. NN0 -> {PR('1', 'n')} )"),
        ("o1", "1nn0", ""),
        ("c", "ax-mp", "o1 c0"),
        ("d0", "primrecmptif0", "", f"( ( {PR(MODN, 'n')} & {PR('0', 'n')} & "
         f"{PR('1', 'n')} ) -> {PR('if ( ' + MODN + ' = 0 , 0 , 1 )', 'n')} )"),
        ("d", "mp3an", "a b c d0"),
        ("e1", "nc2ndcl", "", "( n e. NN0 -> ( NC2nd ` n ) e. NN0 )"),
        ("e2", "nn0p1nn", "", "( ( NC2nd ` n ) e. NN0 -> ( ( NC2nd ` n ) + 1 ) "
         "e. NN )"),
        ("e3", "syl", "e1 e2"),
        ("e4", "nc1stcl", "", "( n e. NN0 -> ( NC1st ` n ) e. NN0 )"),
        ("e5", "nn0zd", "e4"),
        ("e6", "dvdsval3", "", f"( ( ( ( NC2nd ` n ) + 1 ) e. NN & ( NC1st ` n ) "
         f"e. ZZ ) -> ( {DVN} <-> {MODN} = 0 ) )"),
        ("e7", "syl2anc", "e3 e5 e6"),
        ("e8", "bicomd", "e7"),
        ("e9", "ifbid", "e8", f"( n e. NN0 -> if ( {MODN} = 0 , 0 , 1 ) = "
         f"if ( {DVN} , 0 , 1 ) )"),
        ("f", "mpteq2ia", "e9", f"{M('if ( ' + MODN + ' = 0 , 0 , 1 )', 'n')} = "
         f"{M('if ( ' + DVN + ' , 0 , 1 )', 'n')}"),
        ("g", "eleq1i", "f", f"( {PR('if ( ' + MODN + ' = 0 , 0 , 1 )', 'n')} <-> "
         f"{M('if ( ' + DVN + ' , 0 , 1 )', 'n')} e. PrimRec )"),
        ("qed", "mpbi", "d g"),
    ],
)

ALL = [primrecmptid, primrecmptconst, primrecmptsb1, primrecmptsb2,
       primrecmptop, primrecmptadd, primrecmptmul, primrecmptsub,
       primrecmptsuc, primrecmpt1st, primrecmpt2nd, primrecmptrec,
       primrecmptrec1, primreclemsgbar, primreclemsg, primrecmptif0,
       prlemsubeq0, prlemifz01, primrecmptle, primrecmptifle, primrecmptlt,
       primrecmptiflt, primrecmpteq, primrecmptifeq, primrecmptmax,
       primrecmptmin, prlembsumval, primrecbsum, prlembminpi, prlembminel,
       prlembminss, prlembmincl, prlembminnn0, prlembminle, prlembminz,
       prlembminnz, prlembmineq, prlembmin0, prlembminsuc, prlembminval,
       primrecbmin, prlemmodsuc, prlemdivsuc, prlemmodval, prlemdivval,
       prlemmodrec, primrecmod, prlemdivrec, primrecdiv, primrecdvds]
