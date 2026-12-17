"""Church numerals and the functions computed by lambda terms."""
AUTHOR = "opus"


def thm(label, text, concl, steps, hyps=(), dv=None):
    """Packs one theorem without a Lean counterpart."""
    out = dict(
        label=label, lean=None, module=None, text=text, hyps=list(hyps),
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


FX = "( x e. _V , y e. _V |-> ( ( LVar ` 1 ) LApp x ) )"
FA = "( a e. _V , b e. _V |-> ( ( LVar ` 1 ) LApp a ) )"
C0 = "( NN0 X. { ( LVar ` 0 ) } )"
SEQ = f"seq 0 ( {FX} , {C0} )"
HS = ("h", f"|- S = {SEQ}")
V0 = "( LVar ` 0 )"
V1 = "( LVar ` 1 )"


def at(f, n):
    """Returns the value of ` f ` at ` n ` ."""
    return f"( {f} ` {n} )"


def ap(a, b):
    """Returns the application of ` a ` to ` b ` ."""
    return f"( {a} LApp {b} )"


def ab2(a):
    """Returns the double abstraction of ` a ` ."""
    return f"( LAbs ` ( LAbs ` {a} ) )"


lnumbody0 = thm(
    "lnumbody0",
    "The body of the Church numeral of zero is the variable with index "
    "zero, see ~ df-lnum .",
    f"|- {at('S', '0')} = {V0}",
    [
        ("z", "0z", ""),
        ("s1", "seq1", "", f"|- ( 0 e. ZZ -> {at(SEQ, '0')} = "
         f"{at(C0, '0')} )"),
        ("s2", "ax-mp", "z s1"),
        ("vx", "fvex", "", f"|- {V0} e. _V"),
        ("c1", "fvconst2", "vx", f"|- ( 0 e. NN0 -> {at(C0, '0')} = {V0} )"),
        ("zn", "0nn0", ""),
        ("c2", "ax-mp", "zn c1"),
        ("f", "fveq1i", "h", f"|- {at('S', '0')} = {at(SEQ, '0')}"),
        ("e", "eqtri", "f s2"),
        ("qed", "eqtri", "e c2"),
    ],
    hyps=[HS],
)

NP1 = "( N + 1 )"
SN = at(SEQ, "N")
CN = at(C0, NP1)

lnumbodysuc = thm(
    "lnumbodysuc",
    "The body of the Church numeral of a successor applies the variable "
    "with index one to the body of the numeral, see ~ df-lnum .",
    f"|- ( N e. NN0 -> {at('S', NP1)} = {ap(V1, at('S', 'N'))} )",
    [
        ("i", "id", "", "|- ( N e. NN0 -> N e. NN0 )"),
        ("u0", "nn0uz", ""),
        ("u", "eleqtrdi", "i u0"),
        ("p1", "seqp1", "", f"|- ( N e. ( ZZ>= ` 0 ) -> {at(SEQ, NP1)} = "
         f"( {SN} {FX} {CN} ) )"),
        ("p", "syl", "u p1"),
        ("c1", "oveq2", "", f"|- ( x = a -> {ap(V1, 'x')} = "
         f"{ap(V1, 'a')} )"),
        ("c2", "eqidd", "", f"|- ( y = b -> {ap(V1, 'a')} = "
         f"{ap(V1, 'a')} )"),
        ("c", "cbvmpov", "c1 c2", f"|- {FX} = {FA}"),
        ("o1", "oveqi", "c", f"|- ( {SN} {FX} {CN} ) = ( {SN} {FA} {CN} )"),
        ("v1", "oveq2", "", f"|- ( a = {SN} -> {ap(V1, 'a')} = "
         f"{ap(V1, SN)} )"),
        ("v2", "eqidd", "", f"|- ( b = {CN} -> {ap(V1, SN)} = "
         f"{ap(V1, SN)} )"),
        ("v3", "eqid", "", f"|- {FA} = {FA}"),
        ("v4", "ovex", "", f"|- {ap(V1, SN)} e. _V"),
        ("v5", "ovmpo", "v1 v2 v3 v4"),
        ("x1", "fvex", "", f"|- {SN} e. _V"),
        ("x2", "fvex", "", f"|- {CN} e. _V"),
        ("o2", "mp2an", "x1 x2 v5"),
        ("o", "eqtri", "o1 o2"),
        ("q", "eqtrdi", "p o"),
        ("f1", "fveq1i", "h", f"|- {at('S', NP1)} = {at(SEQ, NP1)}"),
        ("f2", "fveq1i", "h", f"|- {at('S', 'N')} = {SN}"),
        ("f3", "oveq2i", "f2", f"|- {ap(V1, at('S', 'N'))} = "
         f"{ap(V1, SN)}"),
        ("qed", "3eqtr4g", "q f1 f3"),
    ],
    hyps=[HS],
    dv=["$d a b x y $.", "$d a b N $.", "$d a b S $."],
)

LNV = f"( N e. NN0 -> ( LNum ` N ) = {ab2(at(SEQ, 'N'))} )"

lnumval = thm(
    "lnumval",
    "The value of the Church numerals, see ~ df-lnum .",
    f"|- {LNV}",
    [
        ("e1", "fveq2", "", f"|- ( n = N -> {at(SEQ, 'n')} = "
         f"{at(SEQ, 'N')} )"),
        ("e2", "fveq2d", "e1", f"|- ( n = N -> ( LAbs ` {at(SEQ, 'n')} ) "
         f"= ( LAbs ` {at(SEQ, 'N')} ) )"),
        ("e", "fveq2d", "e2", f"|- ( n = N -> {ab2(at(SEQ, 'n'))} = "
         f"{ab2(at(SEQ, 'N'))} )"),
        ("d", "df-lnum", "", f"|- LNum = ( n e. NN0 |-> "
         f"{ab2(at(SEQ, 'n'))} )"),
        ("v", "fvex", "", f"|- {ab2(at(SEQ, 'N'))} e. _V"),
        ("qed", "fvmpt", "e d v"),
    ],
    dv=["$d n x y $.", "$d n N $."],
)

lnum0 = thm(
    "lnum0",
    "The Church numeral of zero.",
    f"|- ( LNum ` 0 ) = {ab2(V0)}",
    [
        ("z", "0nn0", ""),
        ("vi", "lnumval", "", f"|- ( 0 e. NN0 -> ( LNum ` 0 ) = "
         f"{ab2(at(SEQ, '0'))} )"),
        ("v", "ax-mp", "z vi"),
        ("q", "eqid", "", f"|- {SEQ} = {SEQ}"),
        ("b", "lnumbody0", "q"),
        ("b1", "fveq2i", "b", f"|- ( LAbs ` {at(SEQ, '0')} ) = "
         f"( LAbs ` {V0} )"),
        ("b2", "fveq2i", "b1", f"|- {ab2(at(SEQ, '0'))} = {ab2(V0)}"),
        ("qed", "eqtri", "v b2"),
    ],
    dv=["$d x y $."],
)

A10 = ap(V1, V0)

lnum1 = thm(
    "lnum1",
    "The Church numeral of one.",
    f"|- ( LNum ` 1 ) = {ab2(A10)}",
    [
        ("z", "1nn0", ""),
        ("vi", "lnumval", "", f"|- ( 1 e. NN0 -> ( LNum ` 1 ) = "
         f"{ab2(at(SEQ, '1'))} )"),
        ("v", "ax-mp", "z vi"),
        ("q", "eqid", "", f"|- {SEQ} = {SEQ}"),
        ("b", "lnumbody0", "q"),
        ("ki", "lnumbodysuc", "q", f"|- ( 0 e. NN0 -> "
         f"{at(SEQ, '( 0 + 1 )')} = {ap(V1, at(SEQ, '0'))} )"),
        ("zz", "0nn0", ""),
        ("k1", "ax-mp", "zz ki"),
        ("o", "0p1e1", ""),
        ("k2", "fveq2i", "o", f"|- {at(SEQ, '( 0 + 1 )')} = "
         f"{at(SEQ, '1')}"),
        ("k3", "oveq2i", "b", f"|- {ap(V1, at(SEQ, '0'))} = {A10}"),
        ("k4", "eqtr3i", "k2 k1"),
        ("k5", "eqtri", "k4 k3"),
        ("b1", "fveq2i", "k5", f"|- ( LAbs ` {at(SEQ, '1')} ) = "
         f"( LAbs ` {A10} )"),
        ("b2", "fveq2i", "b1", f"|- {ab2(at(SEQ, '1'))} = {ab2(A10)}"),
        ("qed", "eqtri", "v b2"),
    ],
    dv=["$d x y $."],
)


def red(t, n, m):
    """Returns ` ( t LApp ( LNum ` n ) ) ( t* ` LBeta ) ( LNum ` m ) ` ."""
    return f"{ap(t, f'( LNum ` {n} )')} ( t* ` LBeta ) ( LNum ` {m} )"


def opab(t):
    """Returns the graph computed by the term ` t ` , see ~ df-lamfn ."""
    return (f"{{ <. n , m >. | ( ( n e. NN0 /\\ m e. NN0 ) /\\ "
            f"{red(t, 'n', 'm')} ) }}")


DFL = f"|- LamFn = ( t e. NN0 |-> {opab('t')} )"


def setsteps(t):
    """Steps proving that the graph of ` t ` is a set, ending in ` ex ` ."""
    return [
        ("n0", "nn0ex", ""),
        ("xp", "xpex", "n0 n0", "|- ( NN0 X. NN0 ) e. _V"),
        ("ss", "opabssxp", "", f"|- {opab(t)} C_ ( NN0 X. NN0 )"),
        ("ex", "ssexi", "xp ss"),
    ]


LFT = "( LamFn ` T )"

lamfnval = thm(
    "lamfnval",
    "The value of ` LamFn ` :  the graph of the partial function computed "
    "by the lambda term ` T ` , see ~ df-lamfn .",
    f"|- ( T e. NN0 -> {LFT} = {opab('T')} )",
    [
        ("e1", "oveq1", "", f"|- ( t = T -> ( t LApp ( LNum ` n ) ) = "
         "( T LApp ( LNum ` n ) ) )"),
        ("e2", "breq1d", "e1", f"|- ( t = T -> ( {red('t', 'n', 'm')} <-> "
         f"{red('T', 'n', 'm')} ) )"),
        ("e3", "anbi2d", "e2", f"|- ( t = T -> ( ( ( n e. NN0 /\\ "
         f"m e. NN0 ) /\\ {red('t', 'n', 'm')} ) <-> ( ( n e. NN0 /\\ "
         f"m e. NN0 ) /\\ {red('T', 'n', 'm')} ) ) )"),
        ("e", "opabbidv", "e3", f"|- ( t = T -> {opab('t')} = "
         f"{opab('T')} )"),
        ("d", "df-lamfn", "", DFL),
    ] + setsteps("T") + [
        ("qed", "fvmpt", "e d ex"),
    ],
    dv=["$d m n t $.", "$d m n t T $."],
)

PT = "T e. NN0"

lamfnbr = thm(
    "lamfnbr",
    "The binary relation of the partial function computed by a lambda "
    "term.",
    f"|- ( {PT} -> ( N {LFT} M <-> ( ( N e. NN0 /\\ M e. NN0 ) /\\ "
    f"{red('T', 'N', 'M')} ) ) )",
    [
        ("v", "lamfnval", "", f"|- ( {PT} -> {LFT} = {opab('T')} )"),
        ("b", "breqd", "v", f"|- ( {PT} -> ( N {LFT} M <-> "
         f"N {opab('T')} M ) )"),
        ("a1", "simpl", "", "|- ( ( n = N /\\ m = M ) -> n = N )"),
        ("a2", "fveq2d", "a1", "|- ( ( n = N /\\ m = M ) -> "
         "( LNum ` n ) = ( LNum ` N ) )"),
        ("a3", "oveq2d", "a2", "|- ( ( n = N /\\ m = M ) -> "
         "( T LApp ( LNum ` n ) ) = ( T LApp ( LNum ` N ) ) )"),
        ("a4", "simpr", "", "|- ( ( n = N /\\ m = M ) -> m = M )"),
        ("a5", "fveq2d", "a4", "|- ( ( n = N /\\ m = M ) -> "
         "( LNum ` m ) = ( LNum ` M ) )"),
        ("a", "breq12d", "a3 a5", f"|- ( ( n = N /\\ m = M ) -> ( "
         f"{red('T', 'n', 'm')} <-> {red('T', 'N', 'M')} ) )"),
        ("q", "eqid", "", f"|- {opab('T')} = {opab('T')}"),
        ("c", "brab2a", "a q"),
        ("qed", "bitrdi", "b c"),
    ],
    dv=["$d m n N $.", "$d m n M $.", "$d m n T $."],
)

lamfnss = thm(
    "lamfnss",
    "The partial function computed by a lambda term is a relation on the "
    "nonnegative integers.",
    f"|- ( {PT} -> {LFT} C_ ( NN0 X. NN0 ) )",
    [
        ("v", "lamfnval", "", f"|- ( {PT} -> {LFT} = {opab('T')} )"),
        ("s0", "opabssxp", "", f"|- {opab('T')} C_ ( NN0 X. NN0 )"),
        ("s", "a1i", "s0", f"|- ( {PT} -> {opab('T')} C_ "
         "( NN0 X. NN0 ) )"),
        ("qed", "eqsstrd", "v s"),
    ],
    dv=["$d m n T $."],
)

ellamdef = thm(
    "ellamdef",
    "Membership in the class of lambda definable functions:  the functions "
    "computed by some lambda term.",
    "|- ( F e. LamDef <-> E. t e. NN0 F = ( LamFn ` t ) )",
    [
        ("d", "df-lamdef", ""),
        ("b1", "eleq2i", "d", "|- ( F e. LamDef <-> F e. ran LamFn )"),
    ] + setsteps("t") + [
        ("dl", "df-lamfn", "", DFL),
        ("fn", "fnmpti", "ex dl"),
        ("b2", "fvelrnb", "", "|- ( LamFn Fn NN0 -> ( F e. ran LamFn <-> "
         "E. t e. NN0 ( LamFn ` t ) = F ) )"),
        ("b3", "ax-mp", "fn b2"),
        ("c", "eqcom", "", "|- ( ( LamFn ` t ) = F <-> F = ( LamFn ` t ) )"),
        ("c2", "rexbii", "c", "|- ( E. t e. NN0 ( LamFn ` t ) = F <-> "
         "E. t e. NN0 F = ( LamFn ` t ) )"),
        ("b4", "bitri", "b1 b3"),
        ("qed", "bitri", "b4 c2"),
    ],
    dv=["$d m n t $.", "$d t F $."],
)

ALL = [
    lnumbody0, lnumbodysuc, lnumval, lnum0, lnum1, lamfnval, lamfnbr,
    lamfnss, ellamdef,
]
