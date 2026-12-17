"""Undecidability of the halting problem in diagonal form:  zero tests,
the domain of a minimization and the diagonal argument."""
AUTHOR = "opus"


def norm(s):
    """Normalizes spacing and writes conjunctions."""
    return " ".join(s.replace("&", "/\\").split())


def T(label, text, concl, steps, dv=(), hyps=(), lean=None, module=None):
    """Packs one theorem, adding ` |- ` to formulas."""
    out = []
    for st in steps:
        if len(st) > 3:
            out.append((st[0], st[1], st[2], "|- " + norm(st[3])))
        else:
            out.append(st)
    d = dict(
        label=label, lean=lean, text=text,
        hyps=[(n, "|- " + norm(h)) for n, h in hyps],
        concl="|- " + norm(concl), steps=out, dvlines=list(dv),
    )
    if module:
        d["module"] = module
    return d


def ax(*labels):
    """Steps that state closed theorems under their own names."""
    return [(l, l, "") for l in labels]


def sgb(v):
    """The zero test ` if ( v = 0 , 1 , 0 ) ` as a mapping in ` v ` ."""
    return f"( {v} e. NN0 |-> if ( {v} = 0 , 1 , 0 ) )"


SGBN = sgb("n")
SGBM = sgb("m")
SGBX = sgb("x")
SUBB = ("if ( ( NC1st ` n ) <_ ( NC2nd ` n ) , 0 , "
        "( ( NC1st ` n ) - ( NC2nd ` n ) ) )")
SUB = f"( n e. NN0 |-> {SUBB} )"


def subb(p):
    return (f"if ( ( NC1st ` {p} ) <_ ( NC2nd ` {p} ) , 0 , "
            f"( ( NC1st ` {p} ) - ( NC2nd ` {p} ) ) )")


def cbvsgb(tag, a, b):
    """Steps for ` sgb(a) = sgb(b) ` ."""
    return [
        (f"{tag}1", "eqeq1", "", f"( {a} = {b} -> ( {a} = 0 <-> {b} = 0 ) )"),
        (f"{tag}2", "ifbid", f"{tag}1", f"( {a} = {b} -> if ( {a} = 0 , 1 , 0 )"
         f" = if ( {b} = 0 , 1 , 0 ) )"),
        (tag, "cbvmptv", f"{tag}2", f"{sgb(a)} = {sgb(b)}"),
    ]


L1 = "if ( 1 <_ x , 0 , ( 1 - x ) )"
R1 = "if ( x = 0 , 1 , 0 )"
prlemsgbar = T(
    "prlemsgbar",
    "Lemma for ~ primrecsgbar :  truncated subtraction of a nonnegative "
    "integer from 1 is 1 at zero and 0 elsewhere.",
    f"( x e. NN0 -> {L1} = {R1} )",
    [
        ("a1", "nnge1", "", "( x e. NN -> 1 <_ x )"),
        ("a2", "iftrue", "", f"( 1 <_ x -> {L1} = 0 )"),
        ("a3", "syl", "a1 a2"),
        ("a4", "nnne0", "", "( x e. NN -> x =/= 0 )"),
        ("a5", "ifnefalse", "", f"( x =/= 0 -> {R1} = 0 )"),
        ("a6", "syl", "a4 a5"),
        ("a7", "eqtr4d", "a3 a6"),
        ("0re", "0re", ""),
        ("1re", "1re", ""),
        ("1m0e1", "1m0e1", ""),
        ("b0", "0lt1", ""),
        ("b1", "ltnlei", "0re 1re", "( 0 < 1 <-> -. 1 <_ 0 )"),
        ("b2", "mpbi", "b0 b1"),
        ("b3", "breq2", "", "( x = 0 -> ( 1 <_ x <-> 1 <_ 0 ) )"),
        ("b4", "mtbiri", "b2 b3"),
        ("b5", "iffalse", "", f"( -. 1 <_ x -> {L1} = ( 1 - x ) )"),
        ("b6", "syl", "b4 b5"),
        ("b7", "oveq2", "", "( x = 0 -> ( 1 - x ) = ( 1 - 0 ) )"),
        ("b8", "eqtrdi", "b7 1m0e1"),
        ("b9", "eqtrd", "b6 b8"),
        ("b10", "iftrue", "", f"( x = 0 -> {R1} = 1 )"),
        ("b11", "eqtr4d", "b9 b10"),
        ("c1", "jaoi", "a7 b11"),
        ("c2", "elnn0", "", "( x e. NN0 <-> ( x e. NN \\/ x = 0 ) )"),
        ("qed", "sylbi", "c2 c1"),
    ],
)

P1 = "( 1 NCPair x )"
primrecsgbar = T(
    "primrecsgbar",
    "The zero test, which is 1 at zero and 0 elsewhere, is primitive "
    "recursive:  it is the truncated subtraction ~ primrecsub of the "
    "argument from 1.",
    f"{SGBN} e. PrimRec",
    ax("1nn0", "primrecid", "c0ex") + [
        ("primrecsub", "primrecsub", "", f"{SUB} e. PrimRec"),
        ("ovex", "ovex", "", f"( ( NC1st ` {P1} ) - ( NC2nd ` {P1} ) ) e. _V"),
        ("c1", "primrecconst", "", "( 1 e. NN0 -> ( NN0 X. { 1 } ) e. PrimRec )"),
        ("c2", "ax-mp", "1nn0 c1"),
        ("c3", "fconstmpt", "", "( NN0 X. { 1 } ) = ( x e. NN0 |-> 1 )"),
        ("c4", "eqeltrri", "c3 c2"),
        ("c5", "mptresid", "", "( _I |` NN0 ) = ( x e. NN0 |-> x )"),
        ("c6", "eqeltrri", "c5 primrecid"),
        ("c7", "primrecmptpair", "", "( ( ( x e. NN0 |-> 1 ) e. PrimRec & "
         f"( x e. NN0 |-> x ) e. PrimRec ) -> ( x e. NN0 |-> {P1} ) e. PrimRec )"),
        ("c8", "mp2an", "c4 c6 c7"),
        ("c9", "primrecmptco", "", f"( ( ( x e. NN0 |-> {P1} ) e. PrimRec & "
         f"{SUB} e. PrimRec ) -> ( x e. NN0 |-> ( {SUB} ` {P1} ) ) e. PrimRec )"),
        ("c10", "mp2an", "c8 primrecsub c9"),
        # Value of the subtraction at the pair.
        ("d1", "fveq2", "", f"( n = {P1} -> ( NC1st ` n ) = ( NC1st ` {P1} ) )"),
        ("d2", "fveq2", "", f"( n = {P1} -> ( NC2nd ` n ) = ( NC2nd ` {P1} ) )"),
        ("d3", "breq12d", "d1 d2", f"( n = {P1} -> ( ( NC1st ` n ) <_ "
         f"( NC2nd ` n ) <-> ( NC1st ` {P1} ) <_ ( NC2nd ` {P1} ) ) )"),
        ("d4", "oveq12d", "d1 d2", f"( n = {P1} -> ( ( NC1st ` n ) - "
         f"( NC2nd ` n ) ) = ( ( NC1st ` {P1} ) - ( NC2nd ` {P1} ) ) )"),
        ("d5", "ifbieq2d", "d3 d4", f"( n = {P1} -> {SUBB} = {subb(P1)} )"),
        ("d6", "eqid", "", f"{SUB} = {SUB}"),
        ("d7", "ifex", "c0ex ovex", f"{subb(P1)} e. _V"),
        ("d8", "fvmpt", "d5 d6 d7", f"( {P1} e. NN0 -> ( {SUB} ` {P1} ) = "
         f"{subb(P1)} )"),
        ("d9", "ncpaircl", "", f"( ( 1 e. NN0 & x e. NN0 ) -> {P1} e. NN0 )"),
        ("d10", "mpan", "1nn0 d9"),
        ("d11", "syl", "d10 d8"),
        ("e1", "nc1stpair", "", f"( ( 1 e. NN0 & x e. NN0 ) -> "
         f"( NC1st ` {P1} ) = 1 )"),
        ("e2", "mpan", "1nn0 e1"),
        ("e3", "nc2ndpair", "", f"( ( 1 e. NN0 & x e. NN0 ) -> "
         f"( NC2nd ` {P1} ) = x )"),
        ("e4", "mpan", "1nn0 e3"),
        ("e5", "breq12d", "e2 e4", f"( x e. NN0 -> ( ( NC1st ` {P1} ) <_ "
         f"( NC2nd ` {P1} ) <-> 1 <_ x ) )"),
        ("e6", "oveq12d", "e2 e4", f"( x e. NN0 -> ( ( NC1st ` {P1} ) - "
         f"( NC2nd ` {P1} ) ) = ( 1 - x ) )"),
        ("e7", "ifbieq2d", "e5 e6", f"( x e. NN0 -> {subb(P1)} = {L1} )"),
        ("e8", "eqtrd", "d11 e7"),
        ("e9", "prlemsgbar", "", f"( x e. NN0 -> {L1} = {R1} )"),
        ("e10", "eqtrd", "e8 e9"),
        ("e11", "mpteq2ia", "e10", f"( x e. NN0 |-> ( {SUB} ` {P1} ) ) = "
         f"{SGBX}"),
        ("e12", "eqeltrri", "e11 c10"),
    ] + cbvsgb("f", "x", "n") + [
        ("qed", "eqeltrri", "f e12"),
    ],
    dv=["$d n x $."],
)

IFX = "if ( x = 0 , 1 , 0 )"
LL = f"if ( {IFX} = 0 , 1 , 0 )"
R2 = "if ( x = 0 , 0 , 1 )"
IFP = "if ( ph , 1 , 0 )"
LLP = f"if ( {IFP} = 0 , 1 , 0 )"
R2P = "if ( ph , 0 , 1 )"
prlemsg = T(
    "prlemsg",
    "Lemma for ~ primrecsg :  the zero test applied twice to a value 1 or 0 "
    "of a condition gives the value 0 or 1.",
    f"{LLP} = {R2P}",
    ax("ax-1ne0") + [
        ("a1", "iftrue", "", f"( ph -> {IFP} = 1 )"),
        ("a2", "eqeq1d", "a1", f"( ph -> ( {IFP} = 0 <-> 1 = 0 ) )"),
        ("a3", "ifbid", "a2", f"( ph -> {LLP} = if ( 1 = 0 , 1 , 0 ) )"),
        ("a4", "ifnefalse", "", "( 1 =/= 0 -> if ( 1 = 0 , 1 , 0 ) = 0 )"),
        ("a5", "ax-mp", "ax-1ne0 a4"),
        ("a6", "eqtrdi", "a3 a5"),
        ("a7", "iftrue", "", f"( ph -> {R2P} = 0 )"),
        ("a8", "eqtr4d", "a6 a7"),
        ("b1", "iffalse", "", f"( -. ph -> {IFP} = 0 )"),
        ("b2", "eqeq1d", "b1", f"( -. ph -> ( {IFP} = 0 <-> 0 = 0 ) )"),
        ("b3", "ifbid", "b2", f"( -. ph -> {LLP} = if ( 0 = 0 , 1 , 0 ) )"),
        ("b4", "eqid", "", "0 = 0"),
        ("b5", "iftrue", "", "( 0 = 0 -> if ( 0 = 0 , 1 , 0 ) = 1 )"),
        ("b6", "ax-mp", "b4 b5"),
        ("b7", "eqtrdi", "b3 b6"),
        ("b8", "iffalse", "", f"( -. ph -> {R2P} = 1 )"),
        ("b9", "eqtr4d", "b7 b8"),
        ("qed", "pm2.61i", "a8 b9"),
    ],
)

primrecsg = T(
    "primrecsg",
    "The sign function, which is 0 at zero and 1 elsewhere, is primitive "
    "recursive:  it is the zero test ~ primrecsgbar applied twice.",
    "( n e. NN0 |-> if ( n = 0 , 0 , 1 ) ) e. PrimRec",
    ax("1ex", "c0ex", "1nn0", "0nn0")
    + [("primrecsgbar", "primrecsgbar", "", f"{SGBN} e. PrimRec")]
    + cbvsgb("c", "n", "x") + [
        ("c1", "eqeltrri", "c primrecsgbar"),
        ("c2", "primrecmptco", "", f"( ( {SGBX} e. PrimRec & {SGBN} e. "
         f"PrimRec ) -> ( x e. NN0 |-> ( {SGBN} ` {IFX} ) ) e. PrimRec )"),
        ("c3", "mp2an", "c1 primrecsgbar c2"),
        ("d1", "eqeq1", "", f"( n = {IFX} -> ( n = 0 <-> {IFX} = 0 ) )"),
        ("d2", "ifbid", "d1", f"( n = {IFX} -> if ( n = 0 , 1 , 0 ) = {LL} )"),
        ("d3", "eqid", "", f"{SGBN} = {SGBN}"),
        ("d4", "ifex", "1ex c0ex", f"{LL} e. _V"),
        ("d5", "fvmpt", "d2 d3 d4", f"( {IFX} e. NN0 -> ( {SGBN} ` {IFX} ) "
         f"= {LL} )"),
        ("d6", "ifcl", "", f"( ( 1 e. NN0 & 0 e. NN0 ) -> {IFX} e. NN0 )"),
        ("d7", "mp2an", "1nn0 0nn0 d6"),
        ("d8", "ax-mp", "d7 d5"),
        ("prlemsg", "prlemsg", "", f"{LL} = {R2}"),
        ("d9", "eqtri", "d8 prlemsg", f"( {SGBN} ` {IFX} ) = {R2}"),
        ("d10", "a1i", "d9", f"( x e. NN0 -> ( {SGBN} ` {IFX} ) = {R2} )"),
        ("d11", "mpteq2ia", "d10", f"( x e. NN0 |-> ( {SGBN} ` {IFX} ) ) = "
         f"( x e. NN0 |-> {R2} )"),
        ("d12", "eqeltrri", "d11 c3"),
        ("e1", "eqeq1", "", "( x = n -> ( x = 0 <-> n = 0 ) )"),
        ("e2", "ifbid", "e1", f"( x = n -> {R2} = if ( n = 0 , 0 , 1 ) )"),
        ("e3", "cbvmptv", "e2", f"( x e. NN0 |-> {R2} ) = "
         "( n e. NN0 |-> if ( n = 0 , 0 , 1 ) )"),
        ("qed", "eqeltrri", "e3 d12"),
    ],
    dv=["$d n x $."],
)

FN = "( F ` ( NC1st ` n ) )"
HB = f"if ( {FN} = 0 , 1 , 0 )"
HN = f"( n e. NN0 |-> {HB} )"
CO = "( F o. NC1st )"
partrecsgbarco = T(
    "partrecsgbarco",
    "The zero test ~ primrecsgbar of a total partial recursive function, "
    "applied to the first component of a pair, is partial recursive.",
    f"( ( F e. PartRec & F : NN0 --> NN0 ) -> {HN} e. PartRec )",
    ax("partrec1st", "nc1stf", "1ex", "c0ex")
    + [("primrecsgbar", "primrecsgbar", "", f"{SGBN} e. PrimRec")]
    + cbvsgb("c", "n", "m") + [
        ("c1", "eqeltrri", "c primrecsgbar"),
        ("c2", "primrecpartrec", "", f"( {SGBM} e. PrimRec -> {SGBM} e. "
         "PartRec )"),
        ("c3", "ax-mp", "c1 c2"),
        ("c4", "partrecco", "", f"( ( F e. PartRec & NC1st e. PartRec ) -> "
         f"{CO} e. PartRec )"),
        ("c5", "mpan2", "partrec1st c4"),
        ("c6", "partrecco", "", f"( ( {SGBM} e. PartRec & {CO} e. PartRec ) "
         f"-> ( {SGBM} o. {CO} ) e. PartRec )"),
        ("c7", "mpan", "c3 c6"),
        ("c8", "syl", "c5 c7"),
        ("c9", "adantr", "c8", f"( ( F e. PartRec & F : NN0 --> NN0 ) -> "
         f"( {SGBM} o. {CO} ) e. PartRec )"),
        ("q1", "primrecf", "", f"( {SGBM} e. PrimRec -> {SGBM} : NN0 --> NN0 )"),
        ("q2", "ax-mp", "c1 q1"),
        ("q3", "fco", "", f"( ( F : NN0 --> NN0 & NC1st : NN0 --> NN0 ) -> "
         f"{CO} : NN0 --> NN0 )"),
        ("q4", "mpan2", "nc1stf q3"),
        ("q5", "fcompt", "", f"( ( {SGBM} : NN0 --> NN0 & {CO} : NN0 --> NN0 )"
         f" -> ( {SGBM} o. {CO} ) = ( n e. NN0 |-> ( {SGBM} ` ( {CO} ` n ) ) ) )"),
        ("q6", "mpan", "q2 q5"),
        ("q7", "syl", "q4 q6"),
        ("r1", "fvco3", "", f"( ( NC1st : NN0 --> NN0 & n e. NN0 ) -> "
         f"( {CO} ` n ) = {FN} )"),
        ("r2", "mpan", "nc1stf r1"),
        ("r3", "adantl", "r2", f"( ( F : NN0 --> NN0 & n e. NN0 ) -> "
         f"( {CO} ` n ) = {FN} )"),
        ("r4", "fveq2d", "r3", f"( ( F : NN0 --> NN0 & n e. NN0 ) -> "
         f"( {SGBM} ` ( {CO} ` n ) ) = ( {SGBM} ` {FN} ) )"),
        ("r5", "eqeq1", "", f"( m = {FN} -> ( m = 0 <-> {FN} = 0 ) )"),
        ("r6", "ifbid", "r5", f"( m = {FN} -> if ( m = 0 , 1 , 0 ) = {HB} )"),
        ("r7", "eqid", "", f"{SGBM} = {SGBM}"),
        ("r8", "ifex", "1ex c0ex", f"{HB} e. _V"),
        ("r9", "fvmpt", "r6 r7 r8", f"( {FN} e. NN0 -> ( {SGBM} ` {FN} ) = "
         f"{HB} )"),
        ("r10", "nc1stcl", "", "( n e. NN0 -> ( NC1st ` n ) e. NN0 )"),
        ("r11", "ffvelcdm", "", f"( ( F : NN0 --> NN0 & ( NC1st ` n ) e. NN0 )"
         f" -> {FN} e. NN0 )"),
        ("r12", "sylan2", "r10 r11", f"( ( F : NN0 --> NN0 & n e. NN0 ) -> "
         f"{FN} e. NN0 )"),
        ("r13", "syl", "r12 r9"),
        ("r14", "eqtrd", "r4 r13"),
        ("r15", "mpteq2dva", "r14", f"( F : NN0 --> NN0 -> ( n e. NN0 |-> "
         f"( {SGBM} ` ( {CO} ` n ) ) ) = {HN} )"),
        ("r16", "eqtrd", "q7 r15"),
        ("r17", "adantl", "r16", f"( ( F e. PartRec & F : NN0 --> NN0 ) -> "
         f"( {SGBM} o. {CO} ) = {HN} )"),
        ("qed", "eqeltrrd", "r17 c9"),
    ],
    dv=["$d m n F $.", "$d m n $."],
)


def ps(h, n, x="x", m="m"):
    return (f"( ( {h} ` ( {x} NCPair {n} ) ) = 0 & A. {m} e. ( 0 ..^ {n} ) "
            f"( {h} ` ( {x} NCPair {m} ) ) e. NN )")


PS = ps("H", "n")
OP = f"{{ <. x , n >. | ( ( x e. NN0 & n e. NN0 ) & {PS} ) }}"
prmindm = T(
    "prmindm",
    "The domain of a minimization ~ df-prmin :  ` x ` is in it exactly when "
    "the function has a zero at a pair ` ( x NCPair n ) ` and is defined and "
    "nonzero at the pairs ` ( x NCPair m ) ` with ` m ` below ` n ` .",
    f"( H e. V -> ( x e. dom ( prMin ` H ) <-> ( x e. NN0 & "
    f"E. n e. NN0 {PS} ) ) )",
    [
        ("a", "prminval", "", f"( H e. V -> ( prMin ` H ) = {OP} )"),
        ("b", "dmeqd", "a"),
        ("c", "dmopab", "", f"dom {OP} = {{ x | E. n ( ( x e. NN0 & n e. NN0 )"
         f" & {PS} ) }}"),
        ("d", "eqtrdi", "b c"),
        ("e", "eleq2d", "d", f"( H e. V -> ( x e. dom ( prMin ` H ) <-> x e. "
         f"{{ x | E. n ( ( x e. NN0 & n e. NN0 ) & {PS} ) }} ) )"),
        ("f", "abid", "", f"( x e. {{ x | E. n ( ( x e. NN0 & n e. NN0 ) & "
         f"{PS} ) }} <-> E. n ( ( x e. NN0 & n e. NN0 ) & {PS} ) )"),
        ("g", "anass", "", f"( ( ( x e. NN0 & n e. NN0 ) & {PS} ) <-> "
         f"( x e. NN0 & ( n e. NN0 & {PS} ) ) )"),
        ("h", "exbii", "g", f"( E. n ( ( x e. NN0 & n e. NN0 ) & {PS} ) <-> "
         f"E. n ( x e. NN0 & ( n e. NN0 & {PS} ) ) )"),
        ("i", "19.42v", "", f"( E. n ( x e. NN0 & ( n e. NN0 & {PS} ) ) <-> "
         f"( x e. NN0 & E. n ( n e. NN0 & {PS} ) ) )"),
        ("j", "df-rex", "", f"( E. n e. NN0 {PS} <-> E. n ( n e. NN0 & {PS} ) )"),
        ("k", "anbi2i", "j", f"( ( x e. NN0 & E. n e. NN0 {PS} ) <-> "
         f"( x e. NN0 & E. n ( n e. NN0 & {PS} ) ) )"),
        ("l", "bitri", "f h"),
        ("l2", "bitri", "l i"),
        ("l3", "bitr4i", "l2 k"),
        ("qed", "bitrdi", "e l3"),
    ],
    dv=["$d m n x H $."],
)

PS0 = ps("H", "0")
prmindm0 = T(
    "prmindm0",
    "A minimization ~ df-prmin is defined at ` x ` when the function is "
    "zero at ` ( x NCPair 0 ) ` .",
    "( ( H e. V & x e. NN0 & ( H ` ( x NCPair 0 ) ) = 0 ) -> "
    "x e. dom ( prMin ` H ) )",
    ax("0nn0") + [
        ("fzo0", "fzo0", "", "( 0 ..^ 0 ) = (/)"),
        ("s1", "oveq2", "", "( n = 0 -> ( x NCPair n ) = ( x NCPair 0 ) )"),
        ("s2", "fveq2d", "s1", "( n = 0 -> ( H ` ( x NCPair n ) ) = "
         "( H ` ( x NCPair 0 ) ) )"),
        ("s3", "eqeq1d", "s2", "( n = 0 -> ( ( H ` ( x NCPair n ) ) = 0 <-> "
         "( H ` ( x NCPair 0 ) ) = 0 ) )"),
        ("s4", "oveq2", "", "( n = 0 -> ( 0 ..^ n ) = ( 0 ..^ 0 ) )"),
        ("s5", "raleqdv", "s4", "( n = 0 -> ( A. m e. ( 0 ..^ n ) ( H ` "
         "( x NCPair m ) ) e. NN <-> A. m e. ( 0 ..^ 0 ) ( H ` ( x NCPair m ) )"
         " e. NN ) )"),
        ("s6", "anbi12d", "s3 s5", f"( n = 0 -> ( {PS} <-> {PS0} ) )"),
        ("s7", "rspcev", "s6", f"( ( 0 e. NN0 & {PS0} ) -> E. n e. NN0 {PS} )"),
        ("s8", "mpan", "0nn0 s7"),
        ("t1", "ral0", "", "A. m e. (/) ( H ` ( x NCPair m ) ) e. NN"),
        ("t2", "raleqi", "fzo0", "( A. m e. ( 0 ..^ 0 ) ( H ` ( x NCPair m ) )"
         " e. NN <-> A. m e. (/) ( H ` ( x NCPair m ) ) e. NN )"),
        ("t3", "mpbir", "t1 t2"),
        ("t4", "jctr", "t3", f"( ( H ` ( x NCPair 0 ) ) = 0 -> {PS0} )"),
        ("t5", "syl", "t4 s8"),
        ("u1", "simp2", "", "( ( H e. V & x e. NN0 & ( H ` ( x NCPair 0 ) ) = "
         "0 ) -> x e. NN0 )"),
        ("u2", "simp3", "", "( ( H e. V & x e. NN0 & ( H ` ( x NCPair 0 ) ) = "
         "0 ) -> ( H ` ( x NCPair 0 ) ) = 0 )"),
        ("u3", "syl", "u2 t5"),
        ("u4", "jca", "u1 u3"),
        ("u5", "prmindm", "", f"( H e. V -> ( x e. dom ( prMin ` H ) <-> "
         f"( x e. NN0 & E. n e. NN0 {PS} ) ) )"),
        ("u6", "simp1", "", "( ( H e. V & x e. NN0 & ( H ` ( x NCPair 0 ) ) = "
         "0 ) -> H e. V )"),
        ("u7", "syl", "u6 u5"),
        ("qed", "mpbird", "u4 u7"),
    ],
    dv=["$d m n x H $."],
)

HX = "( H ` ( x NCPair n ) )"
prminndm = T(
    "prminndm",
    "A minimization ~ df-prmin is not defined at ` x ` when the function is "
    "nonzero at every pair ` ( x NCPair n ) ` .",
    f"( ( H e. V & A. n e. NN0 {HX} =/= 0 ) -> -. x e. dom ( prMin ` H ) )",
    [
        ("p1", "simpl", "", f"( {PS} -> {HX} = 0 )"),
        ("p2", "con3i", "p1", f"( -. {HX} = 0 -> -. {PS} )"),
        ("p3", "df-ne", "", f"( {HX} =/= 0 <-> -. {HX} = 0 )"),
        ("p4", "sylbi", "p3 p2"),
        ("p5", "ralimi", "p4", f"( A. n e. NN0 {HX} =/= 0 -> "
         f"A. n e. NN0 -. {PS} )"),
        ("p6", "ralnex", "", f"( A. n e. NN0 -. {PS} <-> -. E. n e. NN0 {PS} )"),
        ("p7", "sylib", "p5 p6"),
        ("p8", "prmindm", "", f"( H e. V -> ( x e. dom ( prMin ` H ) <-> "
         f"( x e. NN0 & E. n e. NN0 {PS} ) ) )"),
        ("p9", "biimpd", "p8"),
        ("p10", "simpr", "", f"( ( x e. NN0 & E. n e. NN0 {PS} ) -> "
         f"E. n e. NN0 {PS} )"),
        ("p11", "syl6", "p9 p10"),
        ("p12", "con3d", "p11"),
        ("p13", "syl5", "p7 p12"),
        ("qed", "imp", "p13"),
    ],
    dv=["$d m n x H $."],
)

H = f"( n e. NN0 |-> if ( ( F ` ( NC1st ` n ) ) = 0 , 1 , 0 ) )"
HXK = f"( {H} ` ( x NCPair k ) )"
HXKK = f"( {H} ` ( x NCPair K ) )"
IFF = "if ( ( F ` x ) = 0 , 1 , 0 )"
PK = "( x NCPair K )"
prlemhalt = T(
    "prlemhalt",
    "Lemma for ~ halting :  the zero test of a function at the first "
    "component, evaluated at a pair.",
    f"( ( x e. NN0 & K e. NN0 ) -> {HXKK} = {IFF} )",
    ax("1ex", "c0ex") + [
        ("a1", "fveq2", "", f"( n = {PK} -> ( NC1st ` n ) = ( NC1st ` {PK} ) )"),
        ("a2", "fveq2d", "a1", f"( n = {PK} -> ( F ` ( NC1st ` n ) ) = "
         f"( F ` ( NC1st ` {PK} ) ) )"),
        ("a3", "eqeq1d", "a2", f"( n = {PK} -> ( ( F ` ( NC1st ` n ) ) = 0 <-> "
         f"( F ` ( NC1st ` {PK} ) ) = 0 ) )"),
        ("a4", "ifbid", "a3", f"( n = {PK} -> if ( ( F ` ( NC1st ` n ) ) = 0 , "
         f"1 , 0 ) = if ( ( F ` ( NC1st ` {PK} ) ) = 0 , 1 , 0 ) )"),
        ("a5", "eqid", "", f"{H} = {H}"),
        ("a6", "ifex", "1ex c0ex", f"if ( ( F ` ( NC1st ` {PK} ) ) = 0 , 1 , 0 )"
         " e. _V"),
        ("a7", "fvmpt", "a4 a5 a6", f"( {PK} e. NN0 -> {HXKK} = if ( ( F ` "
         f"( NC1st ` {PK} ) ) = 0 , 1 , 0 ) )"),
        ("a8", "ncpaircl", "", f"( ( x e. NN0 & K e. NN0 ) -> {PK} e. NN0 )"),
        ("a9", "syl", "a8 a7"),
        ("b1", "nc1stpair", "", f"( ( x e. NN0 & K e. NN0 ) -> "
         f"( NC1st ` {PK} ) = x )"),
        ("b2", "fveq2d", "b1", f"( ( x e. NN0 & K e. NN0 ) -> "
         f"( F ` ( NC1st ` {PK} ) ) = ( F ` x ) )"),
        ("b3", "eqeq1d", "b2", f"( ( x e. NN0 & K e. NN0 ) -> "
         f"( ( F ` ( NC1st ` {PK} ) ) = 0 <-> ( F ` x ) = 0 ) )"),
        ("b4", "ifbid", "b3", f"( ( x e. NN0 & K e. NN0 ) -> "
         f"if ( ( F ` ( NC1st ` {PK} ) ) = 0 , 1 , 0 ) = {IFF} )"),
        ("qed", "eqtrd", "a9 b4"),
    ],
    dv=["$d n x $.", "$d n K $.", "$d n F $."],
)

DOM = f"x e. dom ( prMin ` {H} )"
PSK = ps(H, "k", m="j")
HX0 = f"( {H} ` ( x NCPair 0 ) )"
prlemhalt2 = T(
    "prlemhalt2",
    "Lemma for ~ halting :  the minimization of the zero test of ` F ` at "
    "the first component is defined at ` x ` exactly when ` ( F `` x ) ` "
    "is not zero.",
    f"( x e. NN0 -> ( {DOM} <-> ( F ` x ) =/= 0 ) )",
    ax("nn0ex", "0nn0", "ax-1ne0") + [
        ("v", "mptex", "nn0ex", f"{H} e. _V"),
        ("a1", "prlemhalt", "", f"( ( x e. NN0 & 0 e. NN0 ) -> {HX0} = {IFF} )"),
        ("a2", "mpan2", "0nn0 a1"),
        ("a3", "ifnefalse", "", f"( ( F ` x ) =/= 0 -> {IFF} = 0 )"),
        ("a4", "sylan9eq", "a2 a3", f"( ( x e. NN0 & ( F ` x ) =/= 0 ) -> "
         f"{HX0} = 0 )"),
        ("a5", "prmindm0", "", f"( ( {H} e. _V & x e. NN0 & {HX0} = 0 ) -> "
         f"{DOM} )"),
        ("a6", "mp3an1", "v a5"),
        ("a7", "simpl", "", "( ( x e. NN0 & ( F ` x ) =/= 0 ) -> x e. NN0 )"),
        ("a8", "syl2anc", "a7 a4 a6"),
        ("a9", "ex", "a8"),
        ("b1", "prlemhalt", "", f"( ( x e. NN0 & k e. NN0 ) -> {HXK} = {IFF} )"),
        ("b2", "adantlr", "b1", f"( ( ( x e. NN0 & ( F ` x ) = 0 ) & k e. NN0 )"
         f" -> {HXK} = {IFF} )"),
        ("b3", "iftrue", "", f"( ( F ` x ) = 0 -> {IFF} = 1 )"),
        ("b4", "ad2antlr", "b3", f"( ( ( x e. NN0 & ( F ` x ) = 0 ) & "
         f"k e. NN0 ) -> {IFF} = 1 )"),
        ("b5", "eqtrd", "b2 b4"),
        ("b6", "a1i", "ax-1ne0", f"( ( ( x e. NN0 & ( F ` x ) = 0 ) & "
         f"k e. NN0 ) -> 1 =/= 0 )"),
        ("b7", "eqnetrd", "b5 b6"),
        ("b8", "ralrimiva", "b7", f"( ( x e. NN0 & ( F ` x ) = 0 ) -> "
         f"A. k e. NN0 {HXK} =/= 0 )"),
        ("b9", "prminndm", "", f"( ( {H} e. _V & A. k e. NN0 {HXK} =/= 0 ) -> "
         f"-. {DOM} )"),
        ("b10", "mpan", "v b9"),
        ("b11", "syl", "b8 b10"),
        ("b12", "ex", "b11"),
        ("b13", "con2d", "b12", f"( x e. NN0 -> ( {DOM} -> -. ( F ` x ) = 0 ) )"),
        ("b14", "df-ne", "", "( ( F ` x ) =/= 0 <-> -. ( F ` x ) = 0 )"),
        ("b15", "imbitrrdi", "b13 b14"),
        ("qed", "impbid", "b15 a9"),
    ],
    dv=["$d j k n x $.", "$d j k n x F $."],
)

HF = "( n e. NN0 |-> if ( ( f ` ( NC1st ` n ) ) = 0 , 1 , 0 ) )"
G = f"( prMin ` {HF} )"
AN = "A. n e. NN0 ( ( f ` n ) = 0 <-> n e. dom ( PREval ` n ) )"
PH = f"( f e. PartRec & ( f : NN0 --> NN0 & {AN} ) )"
PC = f"( {PH} & c e. NN0 )"
DP = "c e. dom ( PREval ` c )"
DG = f"c e. dom {G}"
EQ = f"{G} = ( PREval ` c )"
halting = T(
    "halting",
    "The halting problem is undecidable, in diagonal form:  no total "
    "partial recursive function ` f ` decides whether the function with "
    "code ` n ` is defined at ` n ` .  Otherwise the minimization of the "
    "zero test of ` f ` would be a partial recursive function defined "
    "exactly where the diagonal is not, and its own code would give a "
    "contradiction.  Lean's Mathlib states the undecidability for a fixed "
    "argument as ComputablePred.halting__problem "
    "(Mathlib.Computability.Halting), proved with Rice's theorem.",
    f"-. E. f e. PartRec ( f : NN0 --> NN0 & {AN} )",
    [
        ("h1", "partrecsgbarco", "", f"( ( f e. PartRec & f : NN0 --> NN0 ) -> "
         f"{HF} e. PartRec )"),
        ("h2", "adantrr", "h1", f"( {PH} -> {HF} e. PartRec )"),
        ("h3", "partrecmin1", "", f"( {HF} e. PartRec -> {G} e. PartRec )"),
        ("h4", "syl", "h2 h3"),
        ("h5", "partreccode", "", f"( {G} e. PartRec -> E. c e. NN0 {EQ} )"),
        ("h6", "syl", "h4 h5"),
        ("i1", "prlemhalt2", "", f"( c e. NN0 -> ( {DG} <-> ( f ` c ) =/= 0 ) )"),
        ("i2", "adantl", "i1", f"( {PC} -> ( {DG} <-> ( f ` c ) =/= 0 ) )"),
        ("j1", "fveq2", "", "( n = c -> ( f ` n ) = ( f ` c ) )"),
        ("j2", "eqeq1d", "j1", "( n = c -> ( ( f ` n ) = 0 <-> ( f ` c ) = 0 ) )"),
        ("j3", "id", "", "( n = c -> n = c )"),
        ("j4", "fveq2", "", "( n = c -> ( PREval ` n ) = ( PREval ` c ) )"),
        ("j5", "dmeqd", "j4", "( n = c -> dom ( PREval ` n ) = "
         "dom ( PREval ` c ) )"),
        ("j6", "eleq12d", "j3 j5", f"( n = c -> ( n e. dom ( PREval ` n ) <-> "
         f"{DP} ) )"),
        ("j7", "bibi12d", "j2 j6", f"( n = c -> ( ( ( f ` n ) = 0 <-> "
         f"n e. dom ( PREval ` n ) ) <-> ( ( f ` c ) = 0 <-> {DP} ) ) )"),
        ("j8", "rspcv", "j7", f"( c e. NN0 -> ( {AN} -> ( ( f ` c ) = 0 <-> "
         f"{DP} ) ) )"),
        ("j9", "simpr", "", f"( {PC} -> c e. NN0 )"),
        ("j10", "syl", "j9 j8"),
        ("j11", "simprr", "", f"( {PH} -> {AN} )"),
        ("j12", "adantr", "j11", f"( {PC} -> {AN} )"),
        ("j13", "mpd", "j12 j10"),
        ("j14", "notbid", "j13"),
        ("j15", "df-ne", "", "( ( f ` c ) =/= 0 <-> -. ( f ` c ) = 0 )"),
        ("j16", "bitrid", "j15 j14", f"( {PC} -> ( ( f ` c ) =/= 0 <-> "
         f"-. {DP} ) )"),
        ("j17", "bitrd", "i2 j16"),
        ("k1", "dmeq", "", f"( {EQ} -> dom {G} = dom ( PREval ` c ) )"),
        ("k2", "eleq2d", "k1", f"( {EQ} -> ( {DG} <-> {DP} ) )"),
        ("k3", "adantl", "k2", f"( ( {PC} & {EQ} ) -> ( {DG} <-> {DP} ) )"),
        ("k4", "adantr", "j17", f"( ( {PC} & {EQ} ) -> ( {DG} <-> -. {DP} ) )"),
        ("k5", "bitr3d", "k3 k4"),
        ("k6", "ex", "k5"),
        ("k7", "pm5.19", "", f"-. ( {DP} <-> -. {DP} )"),
        ("k8", "mtoi", "k7 k6"),
        ("k9", "ralrimiva", "k8", f"( {PH} -> A. c e. NN0 -. {EQ} )"),
        ("k10", "ralnex", "", f"( A. c e. NN0 -. {EQ} <-> "
         f"-. E. c e. NN0 {EQ} )"),
        ("k11", "sylib", "k9 k10"),
        ("k12", "pm2.65i", "h6 k11"),
        ("k13", "imnan", "", f"( ( f e. PartRec -> -. ( f : NN0 --> NN0 & {AN} "
         f") ) <-> -. {PH} )"),
        ("k14", "mpbir", "k12 k13"),
        ("qed", "nrex", "k14"),
    ],
    dv=["$d c f n $."],
)

R01 = "if ( ph , 0 , 1 )"
prlemif01 = T(
    "prlemif01",
    "Lemma for ~ haltingchr :  a conditional with values 0 and 1 is 0 "
    "exactly when the condition holds.",
    f"( {R01} = 0 <-> ph )",
    ax("ax-1ne0") + [
        ("a1", "iffalse", "", f"( -. ph -> {R01} = 1 )"),
        ("a2", "a1i", "ax-1ne0", "( -. ph -> 1 =/= 0 )"),
        ("a3", "eqnetrd", "a1 a2"),
        ("a4", "neneqd", "a3"),
        ("a5", "con4i", "a4"),
        ("a6", "iftrue", "", f"( ph -> {R01} = 0 )"),
        ("qed", "impbii", "a5 a6"),
    ],
)

C1 = "( NN0 X. { 1 } )"
P1M = f"( prMin ` {C1} )"
C1X = f"( {C1} ` ( x NCPair n ) )"
partrecempty = T(
    "partrecempty",
    "The empty function, which is defined nowhere, is partial recursive:  "
    "it is the minimization of the constant function 1.",
    "(/) e. PartRec",
    ax("1nn0", "ax-1ne0") + [
        ("c1", "primrecconst", "", f"( 1 e. NN0 -> {C1} e. PrimRec )"),
        ("c2", "ax-mp", "1nn0 c1"),
        ("c3", "primrecpartrec", "", f"( {C1} e. PrimRec -> {C1} e. PartRec )"),
        ("c4", "ax-mp", "c2 c3"),
        ("c5", "partrecmin1", "", f"( {C1} e. PartRec -> {P1M} e. PartRec )"),
        ("c6", "ax-mp", "c4 c5"),
        ("v1", "elex", "", f"( {C1} e. PrimRec -> {C1} e. _V )"),
        ("v2", "ax-mp", "c2 v1"),
        ("d1", "ncpaircl", "", "( ( x e. NN0 & n e. NN0 ) -> "
         "( x NCPair n ) e. NN0 )"),
        ("d2", "fvconst2g", "", f"( ( 1 e. NN0 & ( x NCPair n ) e. NN0 ) -> "
         f"{C1X} = 1 )"),
        ("d3", "mpan", "1nn0 d2"),
        ("d4", "syl", "d1 d3"),
        ("d5", "a1i", "ax-1ne0", "( ( x e. NN0 & n e. NN0 ) -> 1 =/= 0 )"),
        ("d6", "eqnetrd", "d4 d5"),
        ("d7", "ralrimiva", "d6", f"( x e. NN0 -> A. n e. NN0 {C1X} =/= 0 )"),
        ("d8", "prminndm", "", f"( ( {C1} e. _V & A. n e. NN0 {C1X} =/= 0 ) "
         f"-> -. x e. dom {P1M} )"),
        ("d9", "mpan", "v2 d8"),
        ("d10", "syl", "d7 d9"),
        ("e1", "prmindmss", "", f"dom {P1M} C_ NN0"),
        ("e2", "ssel", "", f"( dom {P1M} C_ NN0 -> ( x e. dom {P1M} -> "
         "x e. NN0 ) )"),
        ("e3", "ax-mp", "e1 e2"),
        ("e4", "con3i", "e3"),
        ("e5", "pm2.61i", "d10 e4"),
        ("e6", "ax-gen", "e5", f"A. x -. x e. dom {P1M}"),
        ("e7", "eq0", "", f"( dom {P1M} = (/) <-> A. x -. x e. dom {P1M} )"),
        ("e8", "mpbir", "e6 e7"),
        ("r1", "prminss", "", f"{P1M} C_ ( NN0 X. NN0 )"),
        ("r2", "relxp", "", "Rel ( NN0 X. NN0 )"),
        ("r3", "relss", "", f"( {P1M} C_ ( NN0 X. NN0 ) -> "
         f"( Rel ( NN0 X. NN0 ) -> Rel {P1M} ) )"),
        ("r4", "mp2", "r1 r2 r3"),
        ("r5", "reldm0", "", f"( Rel {P1M} -> ( {P1M} = (/) <-> "
         f"dom {P1M} = (/) ) )"),
        ("r6", "ax-mp", "r4 r5"),
        ("r7", "mpbir", "e8 r6"),
        ("qed", "eqeltrri", "r7 c6"),
    ],
    dv=["$d m n x $."],
)

partrecnprimrec = T(
    "partrecnprimrec",
    "Not every partial recursive function is primitive recursive:  the "
    "empty function ~ partrecempty is partial recursive but not total.",
    "-. PartRec C_ PrimRec",
    ax("partrecempty", "0nn0") + [
        ("a1", "ssel", "", "( PartRec C_ PrimRec -> ( (/) e. PartRec -> "
         "(/) e. PrimRec ) )"),
        ("a2", "mpi", "partrecempty a1"),
        ("a3", "primrecf", "", "( (/) e. PrimRec -> (/) : NN0 --> NN0 )"),
        ("a4", "fdm", "", "( (/) : NN0 --> NN0 -> dom (/) = NN0 )"),
        ("a5", "syl", "a3 a4"),
        ("a6", "syl", "a2 a5"),
        ("a7", "dm0", ""),
        ("a8", "eqtr3id", "a7 a6", "( PartRec C_ PrimRec -> (/) = NN0 )"),
        ("b1", "ne0i", "", "( 0 e. NN0 -> NN0 =/= (/) )"),
        ("b2", "ax-mp", "0nn0 b1"),
        ("b3", "necomi", "b2"),
        ("b4", "neii", "b3"),
        ("qed", "mto", "b4 a8"),
    ],
)


def ifd(v):
    return f"if ( {v} e. dom ( PREval ` {v} ) , 1 , 0 )"


def ifdeq(tag, a, b):
    """Steps for ` ( a = b -> ifd(a) = ifd(b) ) ` ."""
    return [
        (f"{tag}1", "id", "", f"( {a} = {b} -> {a} = {b} )"),
        (f"{tag}2", "fveq2", "", f"( {a} = {b} -> ( PREval ` {a} ) = "
         f"( PREval ` {b} ) )"),
        (f"{tag}3", "dmeqd", f"{tag}2", f"( {a} = {b} -> dom ( PREval ` {a} )"
         f" = dom ( PREval ` {b} ) )"),
        (f"{tag}4", "eleq12d", f"{tag}1 {tag}3", f"( {a} = {b} -> ( {a} e. "
         f"dom ( PREval ` {a} ) <-> {b} e. dom ( PREval ` {b} ) ) )"),
        (tag, "ifbid", f"{tag}4", f"( {a} = {b} -> {ifd(a)} = {ifd(b)} )"),
    ]


CHN = f"( n e. NN0 |-> {ifd('n')} )"
CHK = f"( k e. NN0 |-> {ifd('k')} )"
SC = f"( {SGBM} o. {CHK} )"
DN = "n e. dom ( PREval ` n )"
ANG = lambda g: f"A. n e. NN0 ( ( {g} ` n ) = 0 <-> {DN} )"
haltingchr = T(
    "haltingchr",
    "The halting set is not recursive:  its characteristic function, which "
    "is 1 at the codes ` n ` of functions defined at ` n ` and 0 elsewhere, "
    "is not partial recursive.  Otherwise its zero test would decide the "
    "halting problem, against ~ halting .",
    f"-. {CHN} e. PartRec",
    ax("1nn0", "0nn0", "1ex", "c0ex")
    + [("halting", "halting", "", f"-. E. f e. PartRec ( f : NN0 --> NN0 & "
        f"{ANG('f')} )")]
    + [("primrecsgbar", "primrecsgbar", "", f"{SGBN} e. PrimRec")]
    + cbvsgb("c", "n", "m") + ifdeq("r", "n", "k") + ifdeq("q", "k", "n") + [
        ("r0", "cbvmptv", "r", f"{CHN} = {CHK}"),
        ("r01", "eleq1i", "r0", f"( {CHN} e. PartRec <-> {CHK} e. PartRec )"),
        ("s1", "eqeltrri", "c primrecsgbar"),
        ("s2", "primrecpartrec", "", f"( {SGBM} e. PrimRec -> {SGBM} e. "
         "PartRec )"),
        ("s3", "ax-mp", "s1 s2"),
        ("s4", "partrecco", "", f"( ( {SGBM} e. PartRec & {CHK} e. PartRec ) "
         f"-> {SC} e. PartRec )"),
        ("s5", "mpan", "s3 s4"),
        ("f0", "eqid", "", f"{CHK} = {CHK}"),
        ("f01", "ifcl", "", f"( ( 1 e. NN0 & 0 e. NN0 ) -> {ifd('k')} e. NN0 )"),
        ("f02", "mp2an", "1nn0 0nn0 f01"),
        ("f03", "a1i", "f02", f"( k e. NN0 -> {ifd('k')} e. NN0 )"),
        ("f1", "fmpti", "f0 f03", f"{CHK} : NN0 --> NN0"),
        ("f2", "primrecf", "", f"( {SGBM} e. PrimRec -> {SGBM} : NN0 --> NN0 )"),
        ("f22", "ax-mp", "s1 f2"),
        ("f3", "fco", "", f"( ( {SGBM} : NN0 --> NN0 & {CHK} : NN0 --> NN0 ) "
         f"-> {SC} : NN0 --> NN0 )"),
        ("f4", "mp2an", "f22 f1 f3"),
        ("v1", "fvco3", "", f"( ( {CHK} : NN0 --> NN0 & n e. NN0 ) -> "
         f"( {SC} ` n ) = ( {SGBM} ` ( {CHK} ` n ) ) )"),
        ("v2", "mpan", "f1 v1"),
        ("v3", "ifex", "1ex c0ex", f"{ifd('n')} e. _V"),
        ("v4", "fvmpt", "q f0 v3", f"( n e. NN0 -> ( {CHK} ` n ) = "
         f"{ifd('n')} )"),
        ("v5", "fveq2d", "v4", f"( n e. NN0 -> ( {SGBM} ` ( {CHK} ` n ) ) = "
         f"( {SGBM} ` {ifd('n')} ) )"),
        ("v6", "eqtrd", "v2 v5"),
        ("w1", "eqeq1", "", f"( m = {ifd('n')} -> ( m = 0 <-> {ifd('n')} = 0 "
         ") )"),
        ("w2", "ifbid", "w1", f"( m = {ifd('n')} -> if ( m = 0 , 1 , 0 ) = "
         f"if ( {ifd('n')} = 0 , 1 , 0 ) )"),
        ("w3", "eqid", "", f"{SGBM} = {SGBM}"),
        ("w4", "ifex", "1ex c0ex", f"if ( {ifd('n')} = 0 , 1 , 0 ) e. _V"),
        ("w5", "fvmpt", "w2 w3 w4", f"( {ifd('n')} e. NN0 -> ( {SGBM} ` "
         f"{ifd('n')} ) = if ( {ifd('n')} = 0 , 1 , 0 ) )"),
        ("w6", "ifcl", "", f"( ( 1 e. NN0 & 0 e. NN0 ) -> {ifd('n')} e. NN0 )"),
        ("w7", "mp2an", "1nn0 0nn0 w6"),
        ("w8", "ax-mp", "w7 w5"),
        ("w9", "prlemsg", "", f"if ( {ifd('n')} = 0 , 1 , 0 ) = "
         f"if ( {DN} , 0 , 1 )"),
        ("w10", "eqtri", "w8 w9"),
        ("w11", "eqtrdi", "v6 w10", f"( n e. NN0 -> ( {SC} ` n ) = "
         f"if ( {DN} , 0 , 1 ) )"),
        ("w12", "eqeq1d", "w11", f"( n e. NN0 -> ( ( {SC} ` n ) = 0 <-> "
         f"if ( {DN} , 0 , 1 ) = 0 ) )"),
        ("w13", "prlemif01", "", f"( if ( {DN} , 0 , 1 ) = 0 <-> {DN} )"),
        ("w14", "bitrdi", "w12 w13"),
        ("w15", "rgen", "w14", ANG(SC)),
        ("x1", "feq1", "", f"( f = {SC} -> ( f : NN0 --> NN0 <-> "
         f"{SC} : NN0 --> NN0 ) )"),
        ("x2", "fveq1", "", f"( f = {SC} -> ( f ` n ) = ( {SC} ` n ) )"),
        ("x3", "eqeq1d", "x2", f"( f = {SC} -> ( ( f ` n ) = 0 <-> "
         f"( {SC} ` n ) = 0 ) )"),
        ("x4", "bibi1d", "x3", f"( f = {SC} -> ( ( ( f ` n ) = 0 <-> {DN} ) "
         f"<-> ( ( {SC} ` n ) = 0 <-> {DN} ) ) )"),
        ("x5", "ralbidv", "x4", f"( f = {SC} -> ( {ANG('f')} <-> "
         f"{ANG(SC)} ) )"),
        ("x6", "anbi12d", "x1 x5"),
        ("x7", "rspcev", "x6", f"( ( {SC} e. PartRec & ( {SC} : NN0 --> NN0 "
         f"& {ANG(SC)} ) ) -> E. f e. PartRec ( f : NN0 --> NN0 & "
         f"{ANG('f')} ) )"),
        ("x8", "pm3.2i", "f4 w15"),
        ("x9", "mpan2", "x8 x7"),
        ("x10", "syl", "s5 x9"),
        ("x11", "mto", "halting x10"),
        ("qed", "mtbir", "x11 r01"),
    ],
    dv=["$d f k m n $."],
)

ALL = [prlemsgbar, primrecsgbar, prlemsg, primrecsg, partrecsgbarco,
       prmindm, prmindm0, prminndm, prlemhalt, prlemhalt2, halting,
       prlemif01, partrecempty, partrecnprimrec, haltingchr]
