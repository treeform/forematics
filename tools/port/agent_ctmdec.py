"""Coded tapes:  the tape ` ( TMDec `` C ) ` decoded from a nonnegative
integer, and the operations on codes that mirror one step of a Turing
machine (writing at the head and moving the head)."""

AUTHOR = "opus"
MOD = None
TP = "{ -u 1 , 0 , 1 }"
NN = "( NN0 X. NN0 )"
OUT = f"( {NN} X. {TP} )"
TAPES = "( NN0 ^m ZZ )"
F2 = "( u e. _V , v e. _V |-> ( NC2nd ` u ) )"


def thm(label, text, concl, steps, dv=(), hyps=()):
    """Packs one theorem.  A hypothesis name that is not an earlier step is
    taken to be a closed set.mm theorem and gets a step of its own."""
    names = set(h[0] for h in hyps)
    full = []
    for st in steps:
        for r in st[2].split():
            if r not in names:
                full.append((r, r, ""))
                names.add(r)
        full.append(st)
        names.add(st[0])
    return dict(
        label=label, lean=None, module=MOD, text=text, hyps=list(hyps),
        concl=f"|- {concl}", steps=full,
        dvlines=list(dv) if dv else ["$d u v $."],
    )


def imp(a, b):
    """Returns an implication."""
    return f"|- ( {a} -> {b} )"


def it(n, k):
    """Returns the ` k ` -fold iterate of ` NC2nd ` at ` n ` ."""
    return f"( seq 0 ( {F2} , ( NN0 X. {{ {n} }} ) ) ` {k} )"


def nth(n, k):
    """Returns entry ` k ` of the sequence coded by ` n ` ."""
    return f"( {n} NCNth {k} )"


def dec(c):
    """Returns the tape decoded from ` c ` ."""
    return f"( TMDec ` {c} )"


def fv(c, k):
    """Returns cell ` k ` of the tape decoded from ` c ` ."""
    return f"( {dec(c)} ` {k} )"


def ng(k):
    """Returns the index into the left sequence for the cell ` k ` ."""
    return f"( -u {k} - 1 )"


def ifv(c, k):
    """Returns the value of cell ` k ` as given by ~ df-tmdec ."""
    return (f"if ( 0 <_ {k} , {nth(f'( NC2nd ` {c} )', k)} , "
            f"{nth(f'( NC1st ` {c} )', ng(k))} )")


def pr(a, b):
    """Returns a Cantor pair."""
    return f"( {a} NCPair {b} )"


A2 = "( N e. NN0 /\\ I e. NN0 )"

tmdeclemval = thm(
    "tmdeclemval",
    "Lemma for ~ tmdecval :  value of the entries ~ df-ncnth of a coded "
    "sequence, as the first component of an iterate of ` NC2nd ` .",
    f"( {A2} -> {nth('N', 'I')} = ( NC1st ` {it('N', 'I')} ) )",
    [
        ("a1", "sneq", "", "|- ( n = N -> { n } = { N } )"),
        ("a2", "xpeq2d", "a1", "|- ( n = N -> ( NN0 X. { n } ) = "
         "( NN0 X. { N } ) )"),
        ("a3", "seqeq3d", "a2", f"|- ( n = N -> seq 0 ( {F2} , ( NN0 X. "
         f"{{ n }} ) ) = seq 0 ( {F2} , ( NN0 X. {{ N }} ) ) )"),
        ("a4", "fveq1d", "a3", f"|- ( n = N -> {it('n', 'i')} = "
         f"{it('N', 'i')} )"),
        ("a5", "fveq2d", "a4", f"|- ( n = N -> ( NC1st ` {it('n', 'i')} ) "
         f"= ( NC1st ` {it('N', 'i')} ) )"),
        ("b1", "fveq2", "", f"|- ( i = I -> {it('N', 'i')} = "
         f"{it('N', 'I')} )"),
        ("b2", "fveq2d", "b1", f"|- ( i = I -> ( NC1st ` {it('N', 'i')} ) "
         f"= ( NC1st ` {it('N', 'I')} ) )"),
        ("d", "df-ncnth", "", f"|- NCNth = ( n e. NN0 , i e. NN0 |-> "
         f"( NC1st ` {it('n', 'i')} ) )"),
        ("e", "fvex", "", f"|- ( NC1st ` {it('N', 'I')} ) e. _V"),
        ("qed", "ovmpo", "a5 b2 d e", imp(A2, f"{nth('N', 'I')} = "
                                          f"( NC1st ` {it('N', 'I')} )")),
    ],
    ["$d i n u v $.", "$d i n N $.", "$d i n I $."],
)

tmdeclemcl = thm(
    "tmdeclemcl",
    "Lemma for ~ tmdeccl :  the entries of a coded sequence are nonnegative "
    "integers.",
    f"( {A2} -> {nth('N', 'I')} e. NN0 )",
    [
        ("v", "tmdeclemval", "", imp(A2, f"{nth('N', 'I')} = "
                                     f"( NC1st ` {it('N', 'I')} )")),
        ("f", "a1i", "nc2ndf", imp(A2, "NC2nd : NN0 --> NN0")),
        ("s1", "simpl", "", imp(A2, "N e. NN0")),
        ("s2", "simpr", "", imp(A2, "I e. NN0")),
        ("p", "pritercl", "", imp("( NC2nd : NN0 --> NN0 /\\ N e. NN0 /\\ "
                                  "I e. NN0 )", f"{it('N', 'I')} e. NN0")),
        ("c", "syl3anc", "f s1 s2 p"),
        ("c2", "nc1stcl", "", imp(f"{it('N', 'I')} e. NN0",
                                  f"( NC1st ` {it('N', 'I')} ) e. NN0")),
        ("c3", "syl", "c c2"),
        ("qed", "eqeltrd", "v c3"),
    ],
)

tmdeclem0 = thm(
    "tmdeclem0",
    "Lemma for ~ tmdecfv0 :  entry ` 0 ` of the sequence coded by ` N ` is "
    "the first component of ` N ` .",
    f"( N e. NN0 -> {nth('N', '0')} = ( NC1st ` N ) )",
    [
        ("v", "tmdeclemval", "", imp("( N e. NN0 /\\ 0 e. NN0 )",
                                     f"{nth('N', '0')} = ( NC1st ` "
                                     f"{it('N', '0')} )")),
        ("v2", "mpan2", "0nn0 v"),
        ("p", "priterval0", "", imp("N e. NN0", f"{it('N', '0')} = N")),
        ("p2", "fveq2d", "p", imp("N e. NN0", f"( NC1st ` {it('N', '0')} ) "
                                  "= ( NC1st ` N )")),
        ("qed", "eqtrd", "v2 p2"),
    ],
)

I1 = "( I + 1 )"
SUC = f"( NC2nd ` N )"

tmdeclemsuc = thm(
    "tmdeclemsuc",
    "Lemma for ~ tmdecmovr :  entry ` ( I + 1 ) ` of the sequence coded by "
    "` N ` is entry ` I ` of the sequence coded by the second component of "
    "` N ` .",
    f"( {A2} -> {nth('N', I1)} = {nth(SUC, 'I')} )",
    [
        ("s1", "simpl", "", imp(A2, "N e. NN0")),
        ("s2", "simpr", "", imp(A2, "I e. NN0")),
        ("s3", "peano2nn0", "", imp("I e. NN0", f"{I1} e. NN0")),
        ("s4", "syl", "s2 s3"),
        ("v", "tmdeclemval", "", imp(f"( N e. NN0 /\\ {I1} e. NN0 )",
                                     f"{nth('N', I1)} = ( NC1st ` "
                                     f"{it('N', I1)} )")),
        ("v1", "syl2anc", "s1 s4 v"),
        ("a", "priteradd", "", imp("( I e. NN0 /\\ 1 e. NN0 )",
                                   f"{it('N', I1)} = "
                                   f"{it(it('N', '1'), 'I')}")),
        ("a1", "mpan2", "1nn0 a"),
        ("a2", "syl", "s2 a1"),
        ("b1", "pritervalsuc", "", imp("0 e. NN0", f"{it('N', '( 0 + 1 )')} "
                                       f"= ( NC2nd ` {it('N', '0')} )")),
        ("b2", "ax-mp", "0nn0 b1"),
        ("b3", "fveq2", "", f"|- ( ( 0 + 1 ) = 1 -> "
         f"{it('N', '( 0 + 1 )')} = {it('N', '1')} )"),
        ("b4", "ax-mp", "0p1e1 b3"),
        ("b5", "eqtr3i", "b4 b2"),
        ("b6", "priterval0", "", imp("N e. NN0", f"{it('N', '0')} = N")),
        ("b7", "fveq2d", "b6", imp("N e. NN0", f"( NC2nd ` {it('N', '0')} ) "
                                   f"= {SUC}")),
        ("b8", "eqtrid", "b5 b7"),
        ("b9", "syl", "s1 b8"),
        ("c1", "sneqd", "b9", imp(A2, f"{{ {it('N', '1')} }} = "
                                      f"{{ {SUC} }}")),
        ("c2", "xpeq2d", "c1", imp(A2, f"( NN0 X. {{ {it('N', '1')} }} ) = "
                                       f"( NN0 X. {{ {SUC} }} )")),
        ("c3", "seqeq3d", "c2", imp(A2, f"seq 0 ( {F2} , ( NN0 X. "
                                        f"{{ {it('N', '1')} }} ) ) = "
                                        f"seq 0 ( {F2} , ( NN0 X. "
                                        f"{{ {SUC} }} ) )")),
        ("c4", "fveq1d", "c3", imp(A2, f"{it(it('N', '1'), 'I')} = "
                                       f"{it(SUC, 'I')}")),
        ("c5", "eqtrd", "a2 c4"),
        ("c6", "fveq2d", "c5", imp(A2, f"( NC1st ` {it('N', I1)} ) = "
                                       f"( NC1st ` {it(SUC, 'I')} )")),
        ("d1", "nc2ndcl", "", imp("N e. NN0", f"{SUC} e. NN0")),
        ("d2", "syl", "s1 d1"),
        ("d3", "tmdeclemval", "", imp(f"( {SUC} e. NN0 /\\ I e. NN0 )",
                                      f"{nth(SUC, 'I')} = ( NC1st ` "
                                      f"{it(SUC, 'I')} )")),
        ("d4", "syl2anc", "d2 s2 d3"),
        ("e", "eqtr4d", "c6 d4"),
        ("qed", "eqtrd", "v1 e"),
    ],
)

AL = "( A e. NN0 /\\ L e. NN0 )"
AL3 = "( A e. NN0 /\\ L e. NN0 /\\ I e. NN0 )"
AP = pr("A", "L")

tmdeclemcons0 = thm(
    "tmdeclemcons0",
    "Lemma for ~ tmdecwrite :  entry ` 0 ` of the sequence coded by the pair "
    "of ` A ` and ` L ` is ` A ` .",
    f"( {AL} -> {nth(AP, '0')} = A )",
    [
        ("c", "ncpaircl", "", imp(AL, f"{AP} e. NN0")),
        ("z", "tmdeclem0", "", imp(f"{AP} e. NN0", f"{nth(AP, '0')} = "
                                   f"( NC1st ` {AP} )")),
        ("z1", "syl", "c z"),
        ("p", "nc1stpair", "", imp(AL, f"( NC1st ` {AP} ) = A")),
        ("qed", "eqtrd", "z1 p"),
    ],
)

tmdeclemconssuc = thm(
    "tmdeclemconssuc",
    "Lemma for ~ tmdecwrite :  entry ` ( I + 1 ) ` of the sequence coded by "
    "the pair of ` A ` and ` L ` is entry ` I ` of the sequence coded by "
    "` L ` .",
    f"( {AL3} -> {nth(AP, I1)} = {nth('L', 'I')} )",
    [
        ("s1", "simp1", "", imp(AL3, "A e. NN0")),
        ("s2", "simp2", "", imp(AL3, "L e. NN0")),
        ("s3", "simp3", "", imp(AL3, "I e. NN0")),
        ("c", "ncpaircl", "", imp(AL, f"{AP} e. NN0")),
        ("c1", "syl2anc", "s1 s2 c"),
        ("v", "tmdeclemsuc", "", imp(f"( {AP} e. NN0 /\\ I e. NN0 )",
                                     f"{nth(AP, I1)} = "
                                     f"{nth(f'( NC2nd ` {AP} )', 'I')}")),
        ("v1", "syl2anc", "c1 s3 v"),
        ("p", "nc2ndpair", "", imp(AL, f"( NC2nd ` {AP} ) = L")),
        ("p1", "syl2anc", "s1 s2 p"),
        ("p2", "oveq1d", "p1", imp(AL3, f"{nth(f'( NC2nd ` {AP} )', 'I')} = "
                                        f"{nth('L', 'I')}")),
        ("qed", "eqtrd", "v1 p2"),
    ],
)

NI = "( N e. NN0 /\\ I e. NN )"
IM1 = "( I - 1 )"

tmdeclemsucnn = thm(
    "tmdeclemsucnn",
    "Lemma for ~ tmdecmovl :  a positive entry of the sequence coded by "
    "` N ` is the previous entry of the sequence coded by the second "
    "component of ` N ` .",
    f"( {NI} -> {nth('N', 'I')} = {nth(SUC, IM1)} )",
    [
        ("s1", "simpl", "", imp(NI, "N e. NN0")),
        ("s2", "simpr", "", imp(NI, "I e. NN")),
        ("m", "nnm1nn0", "", imp("I e. NN", f"{IM1} e. NN0")),
        ("m1", "syl", "s2 m"),
        ("v", "tmdeclemsuc", "", imp(f"( N e. NN0 /\\ {IM1} e. NN0 )",
                                     f"{nth('N', f'( {IM1} + 1 )')} = "
                                     f"{nth(SUC, IM1)}")),
        ("v1", "syl2anc", "s1 m1 v"),
        ("n1", "nncn", "", imp("I e. NN", "I e. CC")),
        ("n2", "syl", "s2 n1"),
        ("n3", "1cnd", "", imp(NI, "1 e. CC")),
        ("n4", "npcan", "", imp("( I e. CC /\\ 1 e. CC )",
                                f"( {IM1} + 1 ) = I")),
        ("n5", "syl2anc", "n2 n3 n4"),
        ("n6", "oveq2d", "n5", imp(NI, f"{nth('N', f'( {IM1} + 1 )')} = "
                                       f"{nth('N', 'I')}")),
        ("qed", "eqtr3d", "n6 v1"),
    ],
)

ALN = "( A e. NN0 /\\ L e. NN0 /\\ I e. NN )"

tmdeclemconsnn = thm(
    "tmdeclemconsnn",
    "Lemma for ~ tmdecwrite :  a positive entry of the sequence coded by the "
    "pair of ` A ` and ` L ` is the previous entry of the sequence coded by "
    "` L ` .",
    f"( {ALN} -> {nth(AP, 'I')} = {nth('L', IM1)} )",
    [
        ("s1", "simp1", "", imp(ALN, "A e. NN0")),
        ("s2", "simp2", "", imp(ALN, "L e. NN0")),
        ("s3", "simp3", "", imp(ALN, "I e. NN")),
        ("c", "ncpaircl", "", imp(AL, f"{AP} e. NN0")),
        ("c1", "syl2anc", "s1 s2 c"),
        ("v", "tmdeclemsucnn", "", imp(f"( {AP} e. NN0 /\\ I e. NN )",
                                       f"{nth(AP, 'I')} = "
                                       f"{nth(f'( NC2nd ` {AP} )', IM1)}")),
        ("v1", "syl2anc", "c1 s3 v"),
        ("p", "nc2ndpair", "", imp(AL, f"( NC2nd ` {AP} ) = L")),
        ("p1", "syl2anc", "s1 s2 p"),
        ("p2", "oveq1d", "p1", imp(ALN, f"{nth(f'( NC2nd ` {AP} )', IM1)} = "
                                        f"{nth('L', IM1)}")),
        ("qed", "eqtrd", "v1 p2"),
    ],
)

IZ = "( I e. ZZ /\\ -. 0 <_ I )"

tmdeclemneg = thm(
    "tmdeclemneg",
    "Lemma for ~ tmdeccl :  the index into the left sequence of a cell left "
    "of the head is a nonnegative integer.",
    f"( {IZ} -> {ng('I')} e. NN0 )",
    [
        ("s1", "simpl", "", imp(IZ, "I e. ZZ")),
        ("s2", "simpr", "", imp(IZ, "-. 0 <_ I")),
        ("g", "nn0ge0", "", imp("I e. NN0", "0 <_ I")),
        ("g1", "a1i", "g", imp(IZ, "( I e. NN0 -> 0 <_ I )")),
        ("g2", "mtod", "s2 g1"),
        ("z", "znnn0nn", "", imp("( I e. ZZ /\\ -. I e. NN0 )",
                                 "-u I e. NN")),
        ("z1", "syl2anc", "s1 g2 z"),
        ("m", "nnm1nn0", "", imp("-u I e. NN", f"{ng('I')} e. NN0")),
        ("qed", "syl", "z1 m"),
    ],
)

IFC = ifv("c", "i")
IFCC = ifv("C", "i")
MC = f"( i e. ZZ |-> {IFCC} )"

tmdecval = thm(
    "tmdecval",
    "Value of the tape decoding ~ df-tmdec :  cell ` i ` is entry ` i ` of "
    "the right sequence for ` 0 <_ i ` and entry ` ( -u i - 1 ) ` of the "
    "left sequence for ` i < 0 ` .",
    f"( C e. NN0 -> {dec('C')} = {MC} )",
    [
        ("a1", "fveq2", "", "|- ( c = C -> ( NC2nd ` c ) = ( NC2nd ` C ) )"),
        ("a2", "oveq1d", "a1", f"|- ( c = C -> {nth('( NC2nd ` c )', 'i')} "
         f"= {nth('( NC2nd ` C )', 'i')} )"),
        ("a3", "fveq2", "", "|- ( c = C -> ( NC1st ` c ) = ( NC1st ` C ) )"),
        ("a4", "oveq1d", "a3", f"|- ( c = C -> "
         f"{nth('( NC1st ` c )', ng('i'))} = "
         f"{nth('( NC1st ` C )', ng('i'))} )"),
        ("a5", "ifeq12d", "a2 a4", f"|- ( c = C -> {IFC} = {IFCC} )"),
        ("a6", "mpteq2dv", "a5", f"|- ( c = C -> ( i e. ZZ |-> {IFC} ) = "
         f"{MC} )"),
        ("d", "df-tmdec", "", f"|- TMDec = ( c e. NN0 |-> "
         f"( i e. ZZ |-> {IFC} ) )"),
        ("e", "mptex", "zex", f"|- {MC} e. _V"),
        ("qed", "fvmpt", "a6 d e"),
    ],
    ["$d c i $.", "$d c i C $."],
)

CI = "( C e. NN0 /\\ I e. ZZ )"
EI = f"( {CI} /\\ i = I )"
C2 = "( NC2nd ` C )"
C1 = "( NC1st ` C )"

tmdecfv = thm(
    "tmdecfv",
    "The symbol at cell ` I ` of the tape decoded from ` C ` , see "
    "~ df-tmdec .",
    f"( {CI} -> {fv('C', 'I')} = {ifv('C', 'I')} )",
    [
        ("v", "tmdecval", "", imp("C e. NN0", f"{dec('C')} = {MC}")),
        ("v1", "adantr", "v", imp(CI, f"{dec('C')} = {MC}")),
        ("e1", "simpr", "", imp(EI, "i = I")),
        ("e2", "breq2d", "e1", imp(EI, "( 0 <_ i <-> 0 <_ I )")),
        ("e3", "oveq2d", "e1", imp(EI, f"{nth(C2, 'i')} = {nth(C2, 'I')}")),
        ("e4", "negeqd", "e1", imp(EI, "-u i = -u I")),
        ("e5", "oveq1d", "e4", imp(EI, f"{ng('i')} = {ng('I')}")),
        ("e6", "oveq2d", "e5", imp(EI, f"{nth(C1, ng('i'))} = "
                                       f"{nth(C1, ng('I'))}")),
        ("e7", "ifbieq12d", "e2 e3 e6"),
        ("s", "simpr", "", imp(CI, "I e. ZZ")),
        ("o1", "ovex", "", f"|- {nth(C2, 'I')} e. _V"),
        ("o2", "ovex", "", f"|- {nth(C1, ng('I'))} e. _V"),
        ("x0", "ifex", "o1 o2", f"|- {ifv('C', 'I')} e. _V"),
        ("x", "a1i", "x0", imp(CI, f"{ifv('C', 'I')} e. _V")),
        ("qed", "fvmptd", "v1 e7 s x"),
    ],
    ["$d u v $.", "$d i C $.", "$d i I $."],
)

XC = "( C e. NN0 /\\ i e. ZZ )"
XP = f"( {XC} /\\ 0 <_ i )"
XN = f"( {XC} /\\ -. 0 <_ i )"

tmdeccl = thm(
    "tmdeccl",
    "The tape decoded from a nonnegative integer is a tape.",
    f"( C e. NN0 -> {dec('C')} e. {TAPES} )",
    [
        ("p0", "simplr", "", imp(XP, "i e. ZZ")),
        ("p1", "simpr", "", imp(XP, "0 <_ i")),
        ("p2", "elnn0z", "", "|- ( i e. NN0 <-> ( i e. ZZ /\\ 0 <_ i ) )"),
        ("p3", "sylanbrc", "p0 p1 p2"),
        ("p4", "simpll", "", imp(XP, "C e. NN0")),
        ("p5", "nc2ndcl", "", imp("C e. NN0", f"{C2} e. NN0")),
        ("p6", "syl", "p4 p5"),
        ("p7", "tmdeclemcl", "", imp(f"( {C2} e. NN0 /\\ i e. NN0 )",
                                     f"{nth(C2, 'i')} e. NN0")),
        ("p8", "syl2anc", "p6 p3 p7"),
        ("q0", "simplr", "", imp(XN, "i e. ZZ")),
        ("q1", "simpr", "", imp(XN, "-. 0 <_ i")),
        ("q2", "tmdeclemneg", "", imp("( i e. ZZ /\\ -. 0 <_ i )",
                                      f"{ng('i')} e. NN0")),
        ("q3", "syl2anc", "q0 q1 q2"),
        ("q4", "simpll", "", imp(XN, "C e. NN0")),
        ("q5", "nc1stcl", "", imp("C e. NN0", f"{C1} e. NN0")),
        ("q6", "syl", "q4 q5"),
        ("q7", "tmdeclemcl", "", imp(f"( {C1} e. NN0 /\\ {ng('i')} e. NN0 )",
                                     f"{nth(C1, ng('i'))} e. NN0")),
        ("q8", "syl2anc", "q6 q3 q7"),
        ("r", "ifclda", "p8 q8", imp(XC, f"{IFCC} e. NN0")),
        ("r1", "eqid", "", f"|- {MC} = {MC}"),
        ("f", "fmptd", "r r1"),
        ("el", "elmap", "nn0ex zex", f"|- ( {MC} e. {TAPES} <-> "
         f"{MC} : ZZ --> NN0 )"),
        ("f2", "sylibr", "f el"),
        ("v", "tmdecval", "", imp("C e. NN0", f"{dec('C')} = {MC}")),
        ("qed", "eqeltrd", "v f2"),
    ],
    ["$d u v $.", "$d i C $."],
)

CN = "( C e. NN0 /\\ I e. NN0 )"

tmdecfvnn0 = thm(
    "tmdecfvnn0",
    "The symbol at a cell ` I ` right of the head, or at the head, of the "
    "tape decoded from ` C ` is entry ` I ` of the sequence coded by the "
    "second component of ` C ` .",
    f"( {CN} -> {fv('C', 'I')} = {nth(C2, 'I')} )",
    [
        ("s1", "simpl", "", imp(CN, "C e. NN0")),
        ("s2", "simpr", "", imp(CN, "I e. NN0")),
        ("z", "nn0z", "", imp("I e. NN0", "I e. ZZ")),
        ("z1", "syl", "s2 z"),
        ("v", "tmdecfv", "", imp(CI, f"{fv('C', 'I')} = {ifv('C', 'I')}")),
        ("v1", "syl2anc", "s1 z1 v"),
        ("g", "nn0ge0", "", imp("I e. NN0", "0 <_ I")),
        ("g1", "syl", "s2 g"),
        ("t", "iftrue", "", imp("0 <_ I", f"{ifv('C', 'I')} = "
                                f"{nth(C2, 'I')}")),
        ("t1", "syl", "g1 t"),
        ("qed", "eqtrd", "v1 t1"),
    ],
)

CNG = "( C e. NN0 /\\ I e. ZZ /\\ I < 0 )"

tmdecfvneg = thm(
    "tmdecfvneg",
    "The symbol at a cell ` I ` left of the head of the tape decoded from "
    "` C ` is entry ` ( -u I - 1 ) ` of the sequence coded by the first "
    "component of ` C ` .",
    f"( {CNG} -> {fv('C', 'I')} = {nth(C1, ng('I'))} )",
    [
        ("s1", "simp1", "", imp(CNG, "C e. NN0")),
        ("s2", "simp2", "", imp(CNG, "I e. ZZ")),
        ("s3", "simp3", "", imp(CNG, "I < 0")),
        ("v", "tmdecfv", "", imp(CI, f"{fv('C', 'I')} = {ifv('C', 'I')}")),
        ("v1", "syl2anc", "s1 s2 v"),
        ("r", "zred", "s2"),
        ("r0", "a1i", "0re", imp(CNG, "0 e. RR")),
        ("n", "ltnled", "r r0", imp(CNG, "( I < 0 <-> -. 0 <_ I )")),
        ("n1", "mpbid", "s3 n"),
        ("t", "iffalse", "", imp("-. 0 <_ I", f"{ifv('C', 'I')} = "
                                 f"{nth(C1, ng('I'))}")),
        ("t1", "syl", "n1 t"),
        ("qed", "eqtrd", "v1 t1"),
    ],
)

tmdecfv0 = thm(
    "tmdecfv0",
    "The scanned symbol of the tape decoded from ` C ` is the first "
    "component of the second component of ` C ` .",
    f"( C e. NN0 -> {fv('C', '0')} = ( NC1st ` {C2} ) )",
    [
        ("v", "tmdecfvnn0", "", imp("( C e. NN0 /\\ 0 e. NN0 )",
                                    f"{fv('C', '0')} = {nth(C2, '0')}")),
        ("v1", "mpan2", "0nn0 v"),
        ("c", "nc2ndcl", "", imp("C e. NN0", f"{C2} e. NN0")),
        ("z", "tmdeclem0", "", imp(f"{C2} e. NN0", f"{nth(C2, '0')} = "
                                   f"( NC1st ` {C2} )")),
        ("z1", "syl", "c z"),
        ("qed", "eqtrd", "v1 z1"),
    ],
)

LR = pr("L", "R")
LRA = "( L e. NN0 /\\ R e. NN0 )"


def lr3(x):
    """Returns ` ( L e. NN0 /\\ R e. NN0 /\\ x ) ` ."""
    return f"( L e. NN0 /\\ R e. NN0 /\\ {x} )"


def pairc(h):
    """Steps proving that ` ( L NCPair R ) ` is in ` NN0 ` under ` h ` ."""
    return [
        ("s1", "simp1", "", imp(h, "L e. NN0")),
        ("s2", "simp2", "", imp(h, "R e. NN0")),
        ("c", "ncpaircl", "", imp(LRA, f"{LR} e. NN0")),
        ("c1", "syl2anc", "s1 s2 c"),
        ("p1", "nc2ndpair", "", imp(LRA, f"( NC2nd ` {LR} ) = R")),
        ("p2", "syl2anc", "s1 s2 p1"),
        ("p3", "nc1stpair", "", imp(LRA, f"( NC1st ` {LR} ) = L")),
        ("p4", "syl2anc", "s1 s2 p3"),
    ]


H1 = lr3("I e. ZZ")

tmdecpair = thm(
    "tmdecpair",
    "The tape decoded from the pair of two codes ` L ` and ` R ` of "
    "sequences:  ` R ` gives the cells from the head to the right and ` L ` "
    "the cells to the left of the head.",
    f"( {H1} -> {fv(LR, 'I')} = if ( 0 <_ I , {nth('R', 'I')} , "
    f"{nth('L', ng('I'))} ) )",
    pairc(H1) + [
        ("s3", "simp3", "", imp(H1, "I e. ZZ")),
        ("v", "tmdecfv", "", imp(f"( {LR} e. NN0 /\\ I e. ZZ )",
                                 f"{fv(LR, 'I')} = {ifv(LR, 'I')}")),
        ("v1", "syl2anc", "c1 s3 v"),
        ("q1", "oveq1d", "p2", imp(H1, f"{nth(f'( NC2nd ` {LR} )', 'I')} = "
                                       f"{nth('R', 'I')}")),
        ("q2", "oveq1d", "p4", imp(H1, f"{nth(f'( NC1st ` {LR} )', ng('I'))}"
                                       f" = {nth('L', ng('I'))}")),
        ("q3", "ifeq12d", "q1 q2", imp(H1, f"{ifv(LR, 'I')} = if ( 0 <_ I , "
                                           f"{nth('R', 'I')} , "
                                           f"{nth('L', ng('I'))} )")),
        ("qed", "eqtrd", "v1 q3"),
    ],
)

H2 = lr3("I e. NN0")

tmdecpairnn0 = thm(
    "tmdecpairnn0",
    "The cells from the head to the right of the tape decoded from the pair "
    "of ` L ` and ` R ` are the entries of the sequence coded by ` R ` .",
    f"( {H2} -> {fv(LR, 'I')} = {nth('R', 'I')} )",
    pairc(H2) + [
        ("s3", "simp3", "", imp(H2, "I e. NN0")),
        ("v", "tmdecfvnn0", "", imp(f"( {LR} e. NN0 /\\ I e. NN0 )",
                                    f"{fv(LR, 'I')} = "
                                    f"{nth(f'( NC2nd ` {LR} )', 'I')}")),
        ("v1", "syl2anc", "c1 s3 v"),
        ("q1", "oveq1d", "p2", imp(H2, f"{nth(f'( NC2nd ` {LR} )', 'I')} = "
                                       f"{nth('R', 'I')}")),
        ("qed", "eqtrd", "v1 q1"),
    ],
)

H3 = lr3("( I e. ZZ /\\ I < 0 )")

tmdecpairneg = thm(
    "tmdecpairneg",
    "The cells left of the head of the tape decoded from the pair of ` L ` "
    "and ` R ` are the entries of the sequence coded by ` L ` , nearest "
    "first.",
    f"( {H3} -> {fv(LR, 'I')} = {nth('L', ng('I'))} )",
    pairc(H3) + [
        ("s3", "simp3l", "", imp(H3, "I e. ZZ")),
        ("s4", "simp3r", "", imp(H3, "I < 0")),
        ("v", "tmdecfvneg", "", imp(f"( {LR} e. NN0 /\\ I e. ZZ /\\ I < 0 )",
                                    f"{fv(LR, 'I')} = "
                                    f"{nth(f'( NC1st ` {LR} )', ng('I'))}")),
        ("v1", "syl3anc", "c1 s3 s4 v"),
        ("q1", "oveq1d", "p4", imp(H3, f"{nth(f'( NC1st ` {LR} )', ng('I'))}"
                                       f" = {nth('L', ng('I'))}")),
        ("qed", "eqtrd", "v1 q1"),
    ],
)

MPT = f"( i e. ZZ |-> {fv('C', 'i')} )"

tmdeclemmpt = thm(
    "tmdeclemmpt",
    "Lemma for ~ tmdecwrite :  the tape decoded from ` C ` as a mapping of "
    "its cells.",
    f"( C e. NN0 -> {dec('C')} = {MPT} )",
    [
        ("c", "tmdeccl", "", imp("C e. NN0", f"{dec('C')} e. {TAPES}")),
        ("m", "elmapi", "", imp(f"{dec('C')} e. {TAPES}",
                                f"{dec('C')} : ZZ --> NN0")),
        ("m1", "syl", "c m"),
        ("f", "ffn", "", imp(f"{dec('C')} : ZZ --> NN0", f"{dec('C')} Fn ZZ")),
        ("f1", "syl", "m1 f"),
        ("d", "dffn5", "", f"|- ( {dec('C')} Fn ZZ <-> {dec('C')} = {MPT} )"),
        ("qed", "sylib", "f1 d"),
    ],
    ["$d u v $.", "$d i C $."],
)

R2 = "( NC2nd ` R )"
W2 = pr("S", R2)
W = pr("L", W2)
LRS = "( L e. NN0 /\\ R e. NN0 /\\ S e. NN0 )"
X3 = f"( {LRS} /\\ i e. ZZ )"
IFW = f"if ( i = 0 , S , {fv(LR, 'i')} )"


def ctx(h, x):
    """Returns the context ` ( h /\\ x ) ` ."""
    return f"( {h} /\\ {x} )"


def trisplit(h, a):
    """Steps proving the trichotomy of ` a ` and ` 0 ` under ` h ` , from a
    step ` za ` proving ` a e. ZZ ` ."""
    return [
        ("ra", "zred", "za", imp(h, f"{a} e. RR")),
        ("r0", "a1i", "0re", imp(h, "0 e. RR")),
        ("tri", "lttri4", "", imp(f"( {a} e. RR /\\ 0 e. RR )",
                                  f"( {a} < 0 \\/ {a} = 0 \\/ 0 < {a} )")),
        ("tr", "syl2anc", "ra r0 tri"),
    ]


XA = ctx(X3, "i < 0")
XB = ctx(X3, "i = 0")
XD = ctx(X3, "0 < i")
IM = "( i - 1 )"

tmdecwrite = thm(
    "tmdecwrite",
    "Writing the symbol ` S ` at the head of a coded tape:  replacing the "
    "first entry of the right sequence ` R ` by ` S ` gives the code of the "
    "tape with ` S ` at cell ` 0 ` and unchanged elsewhere.",
    f"( {LRS} -> {dec(W)} = ( i e. ZZ |-> {IFW} ) )",
    [
        ("za", "simpr", "", imp(X3, "i e. ZZ")),
        ("xl", "simpl1", "", imp(X3, "L e. NN0")),
        ("xr", "simpl2", "", imp(X3, "R e. NN0")),
        ("xs", "simpl3", "", imp(X3, "S e. NN0")),
        ("x5", "nc2ndcl", "", imp("R e. NN0", f"{R2} e. NN0")),
        ("x6", "syl", "xr x5"),
        ("x7", "ncpaircl", "", imp(f"( S e. NN0 /\\ {R2} e. NN0 )",
                                   f"{W2} e. NN0")),
        ("x8", "syl2anc", "xs x6 x7"),
    ] + trisplit(X3, "i") + [
        # Case i < 0.
        ("a1", "adantr", "xl", imp(XA, "L e. NN0")),
        ("a2", "adantr", "x8", imp(XA, f"{W2} e. NN0")),
        ("a3", "adantr", "za", imp(XA, "i e. ZZ")),
        ("a4", "simpr", "", imp(XA, "i < 0")),
        ("a5", "jca", "a3 a4"),
        ("a6p", "tmdecpairneg", "", imp(f"( L e. NN0 /\\ {W2} e. NN0 /\\ "
                                        "( i e. ZZ /\\ i < 0 ) )",
                                        f"{fv(W, 'i')} = "
                                        f"{nth('L', ng('i'))}")),
        ("a6", "syl3anc", "a1 a2 a5 a6p"),
        ("a7", "adantr", "xr", imp(XA, "R e. NN0")),
        ("a8p", "tmdecpairneg", "", imp(lr3("( i e. ZZ /\\ i < 0 )"),
                                        f"{fv(LR, 'i')} = "
                                        f"{nth('L', ng('i'))}")),
        ("a8", "syl3anc", "a1 a7 a5 a8p"),
        ("a9a", "adantr", "ra", imp(XA, "i e. RR")),
        ("a9", "ltned", "a9a a4", imp(XA, "i =/= 0")),
        ("a10p", "ifnefalse", "", imp("i =/= 0", f"{IFW} = {fv(LR, 'i')}")),
        ("a10", "syl", "a9 a10p"),
        ("a11", "eqtrd", "a10 a8"),
        ("a12", "eqtr4d", "a6 a11"),
        # Case i = 0.
        ("b1", "simpr", "", imp(XB, "i = 0")),
        ("b2", "fveq2d", "b1", imp(XB, f"{fv(W, 'i')} = {fv(W, '0')}")),
        ("b3a", "adantr", "xl", imp(XB, "L e. NN0")),
        ("b3b", "adantr", "x8", imp(XB, f"{W2} e. NN0")),
        ("b3c", "a1i", "0nn0", imp(XB, "0 e. NN0")),
        ("b3p", "tmdecpairnn0", "", imp(f"( L e. NN0 /\\ {W2} e. NN0 /\\ "
                                        "0 e. NN0 )", f"{fv(W, '0')} = "
                                        f"{nth(W2, '0')}")),
        ("b3", "syl3anc", "b3a b3b b3c b3p"),
        ("b4a", "adantr", "xs", imp(XB, "S e. NN0")),
        ("b4b", "adantr", "x6", imp(XB, f"{R2} e. NN0")),
        ("b4p", "tmdeclemcons0", "", imp(f"( S e. NN0 /\\ {R2} e. NN0 )",
                                         f"{nth(W2, '0')} = S")),
        ("b4", "syl2anc", "b4a b4b b4p"),
        ("b5", "eqtrd", "b2 b3"),
        ("b6", "eqtrd", "b5 b4"),
        ("b7p", "iftrue", "", imp("i = 0", f"{IFW} = S")),
        ("b7", "syl", "b1 b7p"),
        ("b8", "eqtr4d", "b6 b7"),
        # Case 0 < i.
        ("c0a", "adantr", "za", imp(XD, "i e. ZZ")),
        ("c0b", "simpr", "", imp(XD, "0 < i")),
        ("c0c", "elnnz", "", "|- ( i e. NN <-> ( i e. ZZ /\\ 0 < i ) )"),
        ("c1", "sylanbrc", "c0a c0b c0c"),
        ("c2p", "nnnn0", "", imp("i e. NN", "i e. NN0")),
        ("c2", "syl", "c1 c2p"),
        ("c3a", "adantr", "xl", imp(XD, "L e. NN0")),
        ("c3b", "adantr", "x8", imp(XD, f"{W2} e. NN0")),
        ("c3p", "tmdecpairnn0", "", imp(f"( L e. NN0 /\\ {W2} e. NN0 /\\ "
                                        "i e. NN0 )", f"{fv(W, 'i')} = "
                                        f"{nth(W2, 'i')}")),
        ("c3", "syl3anc", "c3a c3b c2 c3p"),
        ("c4a", "adantr", "xs", imp(XD, "S e. NN0")),
        ("c4b", "adantr", "x6", imp(XD, f"{R2} e. NN0")),
        ("c4p", "tmdeclemconsnn", "", imp(f"( S e. NN0 /\\ {R2} e. NN0 /\\ "
                                          "i e. NN )", f"{nth(W2, 'i')} = "
                                          f"{nth(R2, IM)}")),
        ("c4", "syl3anc", "c4a c4b c1 c4p"),
        ("c5a", "adantr", "xr", imp(XD, "R e. NN0")),
        ("c5p", "tmdecpairnn0", "", imp(lr3("i e. NN0"), f"{fv(LR, 'i')} = "
                                        f"{nth('R', 'i')}")),
        ("c5", "syl3anc", "c3a c5a c2 c5p"),
        ("c6p", "tmdeclemsucnn", "", imp("( R e. NN0 /\\ i e. NN )",
                                         f"{nth('R', 'i')} = "
                                         f"{nth(R2, IM)}")),
        ("c6", "syl2anc", "c5a c1 c6p"),
        ("c7p", "nnne0", "", imp("i e. NN", "i =/= 0")),
        ("c7", "syl", "c1 c7p"),
        ("c8p", "ifnefalse", "", imp("i =/= 0", f"{IFW} = {fv(LR, 'i')}")),
        ("c8", "syl", "c7 c8p"),
        ("c9", "eqtrd", "c3 c4"),
        ("c10", "eqtrd", "c8 c5"),
        ("c11", "eqtrd", "c10 c6"),
        ("c12", "eqtr4d", "c9 c11"),
        ("m", "mpjao3dan", "a12 b8 c12 tr"),
        ("mp", "mpteq2dva", "m", imp(LRS, f"( i e. ZZ |-> {fv(W, 'i')} ) = "
                                          f"( i e. ZZ |-> {IFW} )")),
        ("w1", "simp1", "", imp(LRS, "L e. NN0")),
        ("w2", "simp2", "", imp(LRS, "R e. NN0")),
        ("w3", "simp3", "", imp(LRS, "S e. NN0")),
        ("w4", "syl", "w2 x5"),
        ("w5", "syl2anc", "w3 w4 x7"),
        ("w6p", "ncpaircl", "", imp(f"( L e. NN0 /\\ {W2} e. NN0 )",
                                    f"{W} e. NN0")),
        ("w6", "syl2anc", "w1 w5 w6p"),
        ("lmp", "tmdeclemmpt", "", imp(f"{W} e. NN0", f"{dec(W)} = "
                                       f"( i e. ZZ |-> {fv(W, 'i')} )")),
        ("lm", "syl", "w6 lmp"),
        ("qed", "eqtrd", "lm mp"),
    ],
    ["$d u v $.", "$d i L $.", "$d i R $.", "$d i S $."],
)

X2 = f"( {LRA} /\\ i e. ZZ )"
R1 = "( NC1st ` R )"
LP = pr(R1, "L")
MR = pr(LP, R2)
J1 = "( i + 1 )"
YA = ctx(X2, f"{J1} < 0")
YB = ctx(X2, f"{J1} = 0")
YD = ctx(X2, f"0 < {J1}")
KN = f"-u {J1}"


def tri(h, a, z, p):
    """Steps proving the trichotomy of ` a ` and ` 0 ` under ` h ` , from a
    step ` z ` proving ` a e. ZZ ` , with step names prefixed by ` p ` ."""
    return [
        (p + "ra", "zred", z, imp(h, f"{a} e. RR")),
        (p + "r0", "a1i", "0re", imp(h, "0 e. RR")),
        (p + "tri", "lttri4", "", imp(f"( {a} e. RR /\\ 0 e. RR )",
                                      f"( {a} < 0 \\/ {a} = 0 \\/ 0 < {a} )")),
        (p + "tr", "syl2anc", f"{p}ra {p}r0 {p}tri"),
    ]


tmdecmovr = thm(
    "tmdecmovr",
    "Moving the head of a coded tape one cell to the right:  the first entry "
    "of the right sequence is put in front of the left sequence, which gives "
    "the code of the tape shifted by ` 1 ` .",
    f"( {LRA} -> {dec(MR)} = ( i e. ZZ |-> {fv(LR, J1)} ) )",
    [
        ("za", "simpr", "", imp(X2, "i e. ZZ")),
        ("xl", "simpll", "", imp(X2, "L e. NN0")),
        ("xr", "simplr", "", imp(X2, "R e. NN0")),
        ("x1p", "nc1stcl", "", imp("R e. NN0", f"{R1} e. NN0")),
        ("x1", "syl", "xr x1p"),
        ("x2p", "nc2ndcl", "", imp("R e. NN0", f"{R2} e. NN0")),
        ("x2", "syl", "xr x2p"),
        ("x3p", "ncpaircl", "", imp(f"( {R1} e. NN0 /\\ L e. NN0 )",
                                    f"{LP} e. NN0")),
        ("x3", "syl2anc", "x1 xl x3p"),
        ("zb", "peano2zd", "za", imp(X2, f"{J1} e. ZZ")),
        ("ri", "zred", "za", imp(X2, "i e. RR")),
        ("lt", "ltp1d", "ri", imp(X2, f"i < {J1}")),
        ("ic", "zcnd", "za", imp(X2, "i e. CC")),
        ("oc", "1cnd", "", imp(X2, "1 e. CC")),
        ("nd", "negdi2", "", imp("( i e. CC /\\ 1 e. CC )",
                                 f"{KN} = {ng('i')}")),
        ("nd1", "syl2anc", "ic oc nd"),
    ] + tri(X2, J1, "zb", "t") + [
        # Case ( i + 1 ) < 0.
        ("a0", "simpr", "", imp(YA, f"{J1} < 0")),
        ("a1a", "adantr", "ri", imp(YA, "i e. RR")),
        ("a1b", "adantr", "tra", imp(YA, f"{J1} e. RR")),
        ("a1c", "adantr", "tr0", imp(YA, "0 e. RR")),
        ("a1d", "adantr", "lt", imp(YA, f"i < {J1}")),
        ("a2", "lttrd", "a1a a1b a1c a1d a0"),
        ("a3a", "adantr", "x3", imp(YA, f"{LP} e. NN0")),
        ("a3b", "adantr", "x2", imp(YA, f"{R2} e. NN0")),
        ("a3c", "adantr", "za", imp(YA, "i e. ZZ")),
        ("a3d", "jca", "a3c a2"),
        ("a3p", "tmdecpairneg", "", imp(f"( {LP} e. NN0 /\\ {R2} e. NN0 /\\ "
                                        "( i e. ZZ /\\ i < 0 ) )",
                                        f"{fv(MR, 'i')} = "
                                        f"{nth(LP, ng('i'))}")),
        ("a3", "syl3anc", "a3a a3b a3d a3p"),
        ("a4", "adantr", "nd1", imp(YA, f"{KN} = {ng('i')}")),
        ("a4b", "eqcomd", "a4"),
        ("a5", "oveq2d", "a4b", imp(YA, f"{nth(LP, ng('i'))} = "
                                        f"{nth(LP, KN)}")),
        ("a6p", "lt0neg1", "", imp(f"{J1} e. RR", f"( {J1} < 0 <-> "
                                   f"0 < {KN} )")),
        ("a6a", "syl", "a1b a6p"),
        ("a6", "mpbid", "a0 a6a"),
        ("a7a", "adantr", "zb", imp(YA, f"{J1} e. ZZ")),
        ("a7", "znegcld", "a7a"),
        ("a8p", "elnnz", "", f"|- ( {KN} e. NN <-> ( {KN} e. ZZ /\\ "
         f"0 < {KN} ) )"),
        ("a8", "sylanbrc", "a7 a6 a8p"),
        ("a9a", "adantr", "x1", imp(YA, f"{R1} e. NN0")),
        ("a9b", "adantr", "xl", imp(YA, "L e. NN0")),
        ("a9p", "tmdeclemconsnn", "", imp(f"( {R1} e. NN0 /\\ L e. NN0 /\\ "
                                          f"{KN} e. NN )", f"{nth(LP, KN)} = "
                                          f"{nth('L', f'( {KN} - 1 )')}")),
        ("a9", "syl3anc", "a9a a9b a8 a9p"),
        ("a10a", "adantr", "xr", imp(YA, "R e. NN0")),
        ("a10b", "jca", "a7a a0"),
        ("a10p", "tmdecpairneg", "", imp(lr3(f"( {J1} e. ZZ /\\ {J1} < 0 )"),
                                         f"{fv(LR, J1)} = "
                                         f"{nth('L', ng(J1))}")),
        ("a10", "syl3anc", "a9b a10a a10b a10p"),
        ("a11", "eqtrd", "a3 a5"),
        ("a12", "eqtrd", "a11 a9"),
        ("a13", "eqtr4d", "a12 a10"),
        # Case ( i + 1 ) = 0.
        ("b0", "simpr", "", imp(YB, f"{J1} = 0")),
        ("b1a", "adantr", "lt", imp(YB, f"i < {J1}")),
        ("b1", "breqtrd", "b1a b0"),
        ("b2a", "adantr", "x3", imp(YB, f"{LP} e. NN0")),
        ("b2b", "adantr", "x2", imp(YB, f"{R2} e. NN0")),
        ("b2c", "adantr", "za", imp(YB, "i e. ZZ")),
        ("b2d", "jca", "b2c b1"),
        ("b2", "syl3anc", "b2a b2b b2d a3p"),
        ("b3a", "adantr", "nd1", imp(YB, f"{KN} = {ng('i')}")),
        ("b3b", "eqcomd", "b3a"),
        ("b3c", "negeqd", "b0", imp(YB, f"{KN} = -u 0")),
        ("b3d", "eqtrd", "b3b b3c"),
        ("b3", "eqtrdi", "b3d neg0"),
        ("b4", "oveq2d", "b3", imp(YB, f"{nth(LP, ng('i'))} = "
                                       f"{nth(LP, '0')}")),
        ("b5a", "adantr", "x1", imp(YB, f"{R1} e. NN0")),
        ("b5b", "adantr", "xl", imp(YB, "L e. NN0")),
        ("b5p", "tmdeclemcons0", "", imp(f"( {R1} e. NN0 /\\ L e. NN0 )",
                                         f"{nth(LP, '0')} = {R1}")),
        ("b5", "syl2anc", "b5a b5b b5p"),
        ("b6", "eqtrd", "b2 b4"),
        ("b7", "eqtrd", "b6 b5"),
        ("b8", "fveq2d", "b0", imp(YB, f"{fv(LR, J1)} = {fv(LR, '0')}")),
        ("b9a", "adantr", "xr", imp(YB, "R e. NN0")),
        ("b9c", "a1i", "0nn0", imp(YB, "0 e. NN0")),
        ("b9p", "tmdecpairnn0", "", imp(lr3("0 e. NN0"), f"{fv(LR, '0')} = "
                                        f"{nth('R', '0')}")),
        ("b9", "syl3anc", "b5b b9a b9c b9p"),
        ("b10p", "tmdeclem0", "", imp("R e. NN0", f"{nth('R', '0')} = {R1}")),
        ("b10", "syl", "b9a b10p"),
        ("b11", "eqtrd", "b8 b9"),
        ("b12", "eqtrd", "b11 b10"),
        ("b13", "eqtr4d", "b7 b12"),
        # Case 0 < ( i + 1 ).
        ("d0", "simpr", "", imp(YD, f"0 < {J1}")),
        ("d1a", "adantr", "za", imp(YD, "i e. ZZ")),
        ("d1b", "a1i", "0z", imp(YD, "0 e. ZZ")),
        ("d1p", "zleltp1", "", imp("( 0 e. ZZ /\\ i e. ZZ )",
                                   f"( 0 <_ i <-> 0 < {J1} )")),
        ("d1c", "syl2anc", "d1b d1a d1p"),
        ("d1", "mpbird", "d0 d1c"),
        ("d2p", "elnn0z", "", "|- ( i e. NN0 <-> ( i e. ZZ /\\ 0 <_ i ) )"),
        ("d2", "sylanbrc", "d1a d1 d2p"),
        ("d3a", "adantr", "x3", imp(YD, f"{LP} e. NN0")),
        ("d3b", "adantr", "x2", imp(YD, f"{R2} e. NN0")),
        ("d3p", "tmdecpairnn0", "", imp(f"( {LP} e. NN0 /\\ {R2} e. NN0 /\\ "
                                        "i e. NN0 )", f"{fv(MR, 'i')} = "
                                        f"{nth(R2, 'i')}")),
        ("d3", "syl3anc", "d3a d3b d2 d3p"),
        ("d4a", "adantr", "xl", imp(YD, "L e. NN0")),
        ("d4b", "adantr", "xr", imp(YD, "R e. NN0")),
        ("d4c", "peano2nn0", "", imp("i e. NN0", f"{J1} e. NN0")),
        ("d4d", "syl", "d2 d4c"),
        ("d4p", "tmdecpairnn0", "", imp(lr3(f"{J1} e. NN0"),
                                        f"{fv(LR, J1)} = "
                                        f"{nth('R', J1)}")),
        ("d4", "syl3anc", "d4a d4b d4d d4p"),
        ("d5p", "tmdeclemsuc", "", imp("( R e. NN0 /\\ i e. NN0 )",
                                       f"{nth('R', J1)} = "
                                       f"{nth(R2, 'i')}")),
        ("d5", "syl2anc", "d4b d2 d5p"),
        ("d6", "eqtrd", "d4 d5"),
        ("d7", "eqtr4d", "d3 d6"),
        ("m", "mpjao3dan", "a13 b13 d7 ttr"),
        ("mp", "mpteq2dva", "m", imp(LRA, f"( i e. ZZ |-> {fv(MR, 'i')} ) = "
                                          f"( i e. ZZ |-> {fv(LR, J1)} )")),
        ("w1", "simpl", "", imp(LRA, "L e. NN0")),
        ("w2", "simpr", "", imp(LRA, "R e. NN0")),
        ("w3", "syl", "w2 x1p"),
        ("w4", "syl", "w2 x2p"),
        ("w5", "syl2anc", "w3 w1 x3p"),
        ("w6p", "ncpaircl", "", imp(f"( {LP} e. NN0 /\\ {R2} e. NN0 )",
                                    f"{MR} e. NN0")),
        ("w6", "syl2anc", "w5 w4 w6p"),
        ("lmp", "tmdeclemmpt", "", imp(f"{MR} e. NN0", f"{dec(MR)} = "
                                       f"( i e. ZZ |-> {fv(MR, 'i')} )")),
        ("lm", "syl", "w6 lmp"),
        ("qed", "eqtrd", "lm mp"),
    ],
    ["$d u v $.", "$d i L $.", "$d i R $."],
)

IN1 = "( I + -u 1 )"

tmdeclemar = thm(
    "tmdeclemar",
    "Lemma for ~ tmdecmovl :  the index into the left sequence of the cell "
    "` ( I + -u 1 ) ` .",
    f"( I e. CC -> {ng(IN1)} = -u I )",
    [
        ("n1p", "negdi", "", imp("( I e. CC /\\ -u 1 e. CC )",
                                 f"-u {IN1} = ( -u I + -u -u 1 )")),
        ("n1", "mpan2", "neg1cn n1p"),
        ("n2p", "negneg", "", imp("1 e. CC", "-u -u 1 = 1")),
        ("n2", "ax-mp", "ax-1cn n2p"),
        ("n3", "oveq2i", "n2", "|- ( -u I + -u -u 1 ) = ( -u I + 1 )"),
        ("n4", "eqtrdi", "n1 n3"),
        ("n5", "oveq1d", "n4", imp("I e. CC", f"{ng(IN1)} = "
                                   "( ( -u I + 1 ) - 1 )")),
        ("n6p", "pncan", "", imp("( -u I e. CC /\\ 1 e. CC )",
                                 "( ( -u I + 1 ) - 1 ) = -u I")),
        ("n6a", "mpan2", "ax-1cn n6p"),
        ("n6b", "negcl", "", imp("I e. CC", "-u I e. CC")),
        ("n6", "syl", "n6b n6a"),
        ("qed", "eqtrd", "n5 n6"),
    ],
)

H4 = lr3(f"( I e. ZZ /\\ {IN1} < 0 )")

tmdeclemmovl = thm(
    "tmdeclemmovl",
    "Lemma for ~ tmdecmovl :  a cell left of the head of the tape decoded "
    "from the pair of ` L ` and ` R ` , written with ` ( I + -u 1 ) ` .",
    f"( {H4} -> {fv(LR, IN1)} = {nth('L', '-u I')} )",
    [
        ("s1", "simp1", "", imp(H4, "L e. NN0")),
        ("s2", "simp2", "", imp(H4, "R e. NN0")),
        ("s3", "simp3l", "", imp(H4, "I e. ZZ")),
        ("s4", "simp3r", "", imp(H4, f"{IN1} < 0")),
        ("n", "a1i", "neg1z", imp(H4, "-u 1 e. ZZ")),
        ("z", "zaddcld", "s3 n", imp(H4, f"{IN1} e. ZZ")),
        ("z1", "jca", "z s4"),
        ("v", "tmdecpairneg", "", imp(lr3(f"( {IN1} e. ZZ /\\ {IN1} < 0 )"),
                                      f"{fv(LR, IN1)} = "
                                      f"{nth('L', ng(IN1))}")),
        ("v1", "syl3anc", "s1 s2 z1 v"),
        ("c", "zcnd", "s3", imp(H4, "I e. CC")),
        ("a", "tmdeclemar", "", imp("I e. CC", f"{ng(IN1)} = -u I")),
        ("a1", "syl", "c a"),
        ("a2", "oveq2d", "a1", imp(H4, f"{nth('L', ng(IN1))} = "
                                       f"{nth('L', '-u I')}")),
        ("qed", "eqtrd", "v1 a2"),
    ],
)

L1 = "( NC1st ` L )"
L2 = "( NC2nd ` L )"
RP = pr(L1, "R")
ML = pr(L2, RP)
JN = "( i + -u 1 )"
ZA = ctx(X2, "i < 0")
ZB = ctx(X2, "i = 0")
ZD = ctx(X2, "0 < i")

tmdecmovl = thm(
    "tmdecmovl",
    "Moving the head of a coded tape one cell to the left:  the first entry "
    "of the left sequence is put in front of the right sequence, which "
    "gives the code of the tape shifted by ` -u 1 ` .",
    f"( {LRA} -> {dec(ML)} = ( i e. ZZ |-> {fv(LR, JN)} ) )",
    [
        ("za", "simpr", "", imp(X2, "i e. ZZ")),
        ("xl", "simpll", "", imp(X2, "L e. NN0")),
        ("xr", "simplr", "", imp(X2, "R e. NN0")),
        ("x1p", "nc1stcl", "", imp("L e. NN0", f"{L1} e. NN0")),
        ("x1", "syl", "xl x1p"),
        ("x2p", "nc2ndcl", "", imp("L e. NN0", f"{L2} e. NN0")),
        ("x2", "syl", "xl x2p"),
        ("x3p", "ncpaircl", "", imp(f"( {L1} e. NN0 /\\ R e. NN0 )",
                                    f"{RP} e. NN0")),
        ("x3", "syl2anc", "x1 xr x3p"),
        ("ri", "zred", "za", imp(X2, "i e. RR")),
        ("n1", "a1i", "neg1z", imp(X2, "-u 1 e. ZZ")),
        ("zn", "zaddcld", "za n1", imp(X2, f"{JN} e. ZZ")),
        ("rn", "zred", "zn", imp(X2, f"{JN} e. RR")),
        ("ic", "zcnd", "za", imp(X2, "i e. CC")),
        ("oc", "1cnd", "", imp(X2, "1 e. CC")),
        ("ns", "negsubd", "ic oc", imp(X2, f"{JN} = {IM}")),
        ("lm1", "ltm1d", "ri", imp(X2, f"{IM} < i")),
        ("lt", "eqbrtrd", "ns lm1", imp(X2, f"{JN} < i")),
    ] + tri(X2, "i", "za", "t") + [
        # Case i < 0.
        ("a0", "simpr", "", imp(ZA, "i < 0")),
        ("a1a", "adantr", "rn", imp(ZA, f"{JN} e. RR")),
        ("a1b", "adantr", "ri", imp(ZA, "i e. RR")),
        ("a1c", "adantr", "tr0", imp(ZA, "0 e. RR")),
        ("a1d", "adantr", "lt", imp(ZA, f"{JN} < i")),
        ("a2", "lttrd", "a1a a1b a1c a1d a0"),
        ("a3a", "adantr", "x2", imp(ZA, f"{L2} e. NN0")),
        ("a3b", "adantr", "x3", imp(ZA, f"{RP} e. NN0")),
        ("a3c", "adantr", "za", imp(ZA, "i e. ZZ")),
        ("a3d", "jca", "a3c a0"),
        ("a3p", "tmdecpairneg", "", imp(f"( {L2} e. NN0 /\\ {RP} e. NN0 /\\ "
                                        "( i e. ZZ /\\ i < 0 ) )",
                                        f"{fv(ML, 'i')} = "
                                        f"{nth(L2, ng('i'))}")),
        ("a3", "syl3anc", "a3a a3b a3d a3p"),
        ("a4a", "adantr", "xl", imp(ZA, "L e. NN0")),
        ("a4b", "adantr", "xr", imp(ZA, "R e. NN0")),
        ("a4c", "jca", "a3c a2"),
        ("a4p", "tmdeclemmovl", "", imp(lr3(f"( i e. ZZ /\\ {JN} < 0 )"),
                                        f"{fv(LR, JN)} = "
                                        f"{nth('L', '-u i')}")),
        ("a4", "syl3anc", "a4a a4b a4c a4p"),
        ("a5p", "lt0neg1", "", imp("i e. RR", "( i < 0 <-> 0 < -u i )")),
        ("a5a", "syl", "a1b a5p"),
        ("a5", "mpbid", "a0 a5a"),
        ("a6", "znegcld", "a3c", imp(ZA, "-u i e. ZZ")),
        ("a7p", "elnnz", "", "|- ( -u i e. NN <-> ( -u i e. ZZ /\\ "
         "0 < -u i ) )"),
        ("a7", "sylanbrc", "a6 a5 a7p"),
        ("a8p", "tmdeclemsucnn", "", imp("( L e. NN0 /\\ -u i e. NN )",
                                         f"{nth('L', '-u i')} = "
                                         f"{nth(L2, ng('i'))}")),
        ("a8", "syl2anc", "a4a a7 a8p"),
        ("a9", "eqtrd", "a4 a8"),
        ("a10", "eqtr4d", "a3 a9"),
        # Case i = 0.
        ("b0", "simpr", "", imp(ZB, "i = 0")),
        ("b1", "fveq2d", "b0", imp(ZB, f"{fv(ML, 'i')} = {fv(ML, '0')}")),
        ("b2a", "adantr", "x2", imp(ZB, f"{L2} e. NN0")),
        ("b2b", "adantr", "x3", imp(ZB, f"{RP} e. NN0")),
        ("b2c", "a1i", "0nn0", imp(ZB, "0 e. NN0")),
        ("b2p", "tmdecpairnn0", "", imp(f"( {L2} e. NN0 /\\ {RP} e. NN0 /\\ "
                                        "0 e. NN0 )", f"{fv(ML, '0')} = "
                                        f"{nth(RP, '0')}")),
        ("b2", "syl3anc", "b2a b2b b2c b2p"),
        ("b3a", "adantr", "x1", imp(ZB, f"{L1} e. NN0")),
        ("b3b", "adantr", "xr", imp(ZB, "R e. NN0")),
        ("b3p", "tmdeclemcons0", "", imp(f"( {L1} e. NN0 /\\ R e. NN0 )",
                                         f"{nth(RP, '0')} = {L1}")),
        ("b3", "syl2anc", "b3a b3b b3p"),
        ("b4", "eqtrd", "b1 b2"),
        ("b5", "eqtrd", "b4 b3"),
        ("b6a", "adantr", "lt", imp(ZB, f"{JN} < i")),
        ("b6", "breqtrd", "b6a b0"),
        ("b7a", "adantr", "xl", imp(ZB, "L e. NN0")),
        ("b7b", "adantr", "za", imp(ZB, "i e. ZZ")),
        ("b7c", "jca", "b7b b6"),
        ("b7p", "tmdeclemmovl", "", imp(lr3(f"( i e. ZZ /\\ {JN} < 0 )"),
                                        f"{fv(LR, JN)} = "
                                        f"{nth('L', '-u i')}")),
        ("b7", "syl3anc", "b7a b3b b7c b7p"),
        ("b8a", "negeqd", "b0", imp(ZB, "-u i = -u 0")),
        ("b8b", "eqtrdi", "b8a neg0"),
        ("b8", "oveq2d", "b8b", imp(ZB, f"{nth('L', '-u i')} = "
                                        f"{nth('L', '0')}")),
        ("b9p", "tmdeclem0", "", imp("L e. NN0", f"{nth('L', '0')} = {L1}")),
        ("b9", "syl", "b7a b9p"),
        ("b10", "eqtrd", "b7 b8"),
        ("b11", "eqtrd", "b10 b9"),
        ("b12", "eqtr4d", "b5 b11"),
        # Case 0 < i.
        ("d0a", "adantr", "za", imp(ZD, "i e. ZZ")),
        ("d0b", "simpr", "", imp(ZD, "0 < i")),
        ("d0p", "elnnz", "", "|- ( i e. NN <-> ( i e. ZZ /\\ 0 < i ) )"),
        ("d1", "sylanbrc", "d0a d0b d0p"),
        ("d2p", "nnnn0", "", imp("i e. NN", "i e. NN0")),
        ("d2", "syl", "d1 d2p"),
        ("d3a", "adantr", "x2", imp(ZD, f"{L2} e. NN0")),
        ("d3b", "adantr", "x3", imp(ZD, f"{RP} e. NN0")),
        ("d3p", "tmdecpairnn0", "", imp(f"( {L2} e. NN0 /\\ {RP} e. NN0 /\\ "
                                        "i e. NN0 )", f"{fv(ML, 'i')} = "
                                        f"{nth(RP, 'i')}")),
        ("d3", "syl3anc", "d3a d3b d2 d3p"),
        ("d4a", "adantr", "x1", imp(ZD, f"{L1} e. NN0")),
        ("d4b", "adantr", "xr", imp(ZD, "R e. NN0")),
        ("d4p", "tmdeclemconsnn", "", imp(f"( {L1} e. NN0 /\\ R e. NN0 /\\ "
                                          "i e. NN )", f"{nth(RP, 'i')} = "
                                          f"{nth('R', IM)}")),
        ("d4", "syl3anc", "d4a d4b d1 d4p"),
        ("d5a", "adantr", "ns", imp(ZD, f"{JN} = {IM}")),
        ("d5", "fveq2d", "d5a", imp(ZD, f"{fv(LR, JN)} = {fv(LR, IM)}")),
        ("d6a", "adantr", "xl", imp(ZD, "L e. NN0")),
        ("d6b", "nnm1nn0", "", imp("i e. NN", f"{IM} e. NN0")),
        ("d6c", "syl", "d1 d6b"),
        ("d6p", "tmdecpairnn0", "", imp(lr3(f"{IM} e. NN0"),
                                        f"{fv(LR, IM)} = {nth('R', IM)}")),
        ("d6", "syl3anc", "d6a d4b d6c d6p"),
        ("d7", "eqtrd", "d3 d4"),
        ("d8", "eqtrd", "d5 d6"),
        ("d9", "eqtr4d", "d7 d8"),
        ("m", "mpjao3dan", "a10 b12 d9 ttr"),
        ("mp", "mpteq2dva", "m", imp(LRA, f"( i e. ZZ |-> {fv(ML, 'i')} ) = "
                                          f"( i e. ZZ |-> {fv(LR, JN)} )")),
        ("w1", "simpl", "", imp(LRA, "L e. NN0")),
        ("w2", "simpr", "", imp(LRA, "R e. NN0")),
        ("w3", "syl", "w1 x1p"),
        ("w4", "syl", "w1 x2p"),
        ("w5", "syl2anc", "w3 w2 x3p"),
        ("w6p", "ncpaircl", "", imp(f"( {L2} e. NN0 /\\ {RP} e. NN0 )",
                                    f"{ML} e. NN0")),
        ("w6", "syl2anc", "w4 w5 w6p"),
        ("lmp", "tmdeclemmpt", "", imp(f"{ML} e. NN0", f"{dec(ML)} = "
                                       f"( i e. ZZ |-> {fv(ML, 'i')} )")),
        ("lm", "syl", "w6 lmp"),
        ("qed", "eqtrd", "lm mp"),
    ],
    ["$d u v $.", "$d i L $.", "$d i R $."],
)

CR2 = f"( NC2nd ` {C2} )"
WC = pr("S", CR2)
CODE0 = pr(C1, WC)
CODE1 = pr(pr("S", C1), CR2)
CL1 = f"( NC1st ` {C1} )"
CL2 = f"( NC2nd ` {C1} )"
CODEN = pr(CL2, pr(CL1, WC))
STEP = f"if ( M = 1 , {CODE1} , if ( M = 0 , {CODE0} , {CODEN} ) )"
CS = "( C e. NN0 /\\ S e. NN0 )"
IFS = f"if ( i = 0 , S , {fv('C', 'i')} )"
XS = f"( {CS} /\\ i e. ZZ )"


def ifk(k):
    """Returns the symbol at cell ` k ` after writing ` S ` at the head."""
    return f"if ( {k} = 0 , S , {fv('C', k)} )"


def tt(m):
    """Returns the tape after writing ` S ` and shifting by ` m ` ."""
    return f"( i e. ZZ |-> {ifk(f'( i + {m} )')} )"


def csteps():
    """Steps proving closure facts under ` ( C e. NN0 /\\ S e. NN0 ) ` ."""
    return [
        ("k1", "simpl", "", imp(CS, "C e. NN0")),
        ("k2", "simpr", "", imp(CS, "S e. NN0")),
        ("k3p", "nc1stcl", "", imp("C e. NN0", f"{C1} e. NN0")),
        ("k3", "syl", "k1 k3p"),
        ("k4p", "nc2ndcl", "", imp("C e. NN0", f"{C2} e. NN0")),
        ("k4", "syl", "k1 k4p"),
        ("k5p", "nc2ndcl", "", imp(f"{C2} e. NN0", f"{CR2} e. NN0")),
        ("k5", "syl", "k4 k5p"),
        ("k6p", "ncpaircl", "", imp(f"( S e. NN0 /\\ {CR2} e. NN0 )",
                                    f"{WC} e. NN0")),
        ("k6", "syl2anc", "k2 k5 k6p"),
        ("k7p", "ncpaircl", "", imp(f"( {C1} e. NN0 /\\ {WC} e. NN0 )",
                                    f"{CODE0} e. NN0")),
        ("k7", "syl2anc", "k3 k6 k7p"),
    ]


tmdeclemw = thm(
    "tmdeclemw",
    "Lemma for ~ tmdecstep :  writing ` S ` at the head of the tape decoded "
    "from ` C ` , see ~ tmdecwrite .",
    f"( {CS} -> {dec(CODE0)} = ( i e. ZZ |-> {IFS} ) )",
    csteps() + [
        ("w", "tmdecwrite", "", imp(f"( {C1} e. NN0 /\\ {C2} e. NN0 /\\ "
                                    "S e. NN0 )", f"{dec(CODE0)} = "
                                    f"( i e. ZZ |-> if ( i = 0 , S , "
                                    f"{fv(pr(C1, C2), 'i')} ) )")),
        ("w1", "syl3anc", "k3 k4 k2 w"),
        ("p", "ncpair1st2nd", "", imp("C e. NN0", f"{pr(C1, C2)} = C")),
        ("p1", "syl", "k1 p"),
        ("p2", "fveq2d", "p1", imp(CS, f"{dec(pr(C1, C2))} = {dec('C')}")),
        ("p3", "fveq1d", "p2", imp(CS, f"{fv(pr(C1, C2), 'i')} = "
                                       f"{fv('C', 'i')}")),
        ("p4", "ifeq2d", "p3", imp(CS, f"if ( i = 0 , S , "
                                       f"{fv(pr(C1, C2), 'i')} ) = {IFS}")),
        ("p5", "mpteq2dv", "p4", imp(CS, f"( i e. ZZ |-> if ( i = 0 , S , "
                                         f"{fv(pr(C1, C2), 'i')} ) ) = "
                                         f"( i e. ZZ |-> {IFS} )")),
        ("qed", "eqtrd", "w1 p5"),
    ],
    ["$d u v $.", "$d i C $.", "$d i S $."],
)

CSK = "( C e. NN0 /\\ S e. NN0 /\\ K e. ZZ )"
EK = f"( {CSK} /\\ i = K )"

tmdeclemwfv = thm(
    "tmdeclemwfv",
    "Lemma for ~ tmdecstep :  the cells of the tape after writing ` S ` at "
    "the head.",
    f"( {CSK} -> {fv(CODE0, 'K')} = {ifk('K')} )",
    [
        ("s1", "simp1", "", imp(CSK, "C e. NN0")),
        ("s2", "simp2", "", imp(CSK, "S e. NN0")),
        ("s3", "simp3", "", imp(CSK, "K e. ZZ")),
        ("w", "tmdeclemw", "", imp(CS, f"{dec(CODE0)} = "
                                   f"( i e. ZZ |-> {IFS} )")),
        ("w1", "syl2anc", "s1 s2 w"),
        ("e1", "simpr", "", imp(EK, "i = K")),
        ("e2", "eqeq1d", "e1", imp(EK, "( i = 0 <-> K = 0 )")),
        ("e3", "eqidd", "", imp(EK, "S = S")),
        ("e4", "fveq2d", "e1", imp(EK, f"{fv('C', 'i')} = {fv('C', 'K')}")),
        ("e5", "ifbieq12d", "e2 e3 e4"),
        ("x1", "elexd", "s2", imp(CSK, "S e. _V")),
        ("x2p", "fvex", "", f"|- {fv('C', 'K')} e. _V"),
        ("x2", "a1i", "x2p", imp(CSK, f"{fv('C', 'K')} e. _V")),
        ("x3p", "ifcl", "", imp(f"( S e. _V /\\ {fv('C', 'K')} e. _V )",
                                f"{ifk('K')} e. _V")),
        ("x3", "syl2anc", "x1 x2 x3p"),
        ("qed", "fvmptd", "w1 e5 s3 x3"),
    ],
    ["$d u v $.", "$d i C $.", "$d i S $.", "$d i K $."],
)


def shiftfv(m):
    """Steps proving ` ( XS -> ( ( TMDec `` CODE0 ) `` ( i + m ) ) = ...` ,
    then the mapping form ` mp ` ."""
    j = f"( i + {m} )"
    lit = {"0": [("mz", "a1i", "0z", imp(XS, "0 e. ZZ"))],
           "1": [("mz", "a1i", "1z", imp(XS, "1 e. ZZ"))],
           "-u 1": [("mz", "a1i", "neg1z", imp(XS, "-u 1 e. ZZ"))]}[m]
    return [
        ("y1", "simpr", "", imp(XS, "i e. ZZ")),
    ] + lit + [
        ("y2", "zaddcld", "y1 mz", imp(XS, f"{j} e. ZZ")),
        ("y3", "simpll", "", imp(XS, "C e. NN0")),
        ("y4", "simplr", "", imp(XS, "S e. NN0")),
        ("y5", "tmdeclemwfv", "", imp(f"( C e. NN0 /\\ S e. NN0 /\\ "
                                      f"{j} e. ZZ )", f"{fv(CODE0, j)} = "
                                      f"{ifk(j)}")),
        ("y6", "syl3anc", "y3 y4 y2 y5"),
        ("mp", "mpteq2dva", "y6", imp(CS, f"( i e. ZZ |-> {fv(CODE0, j)} ) "
                                          f"= {tt(m)}")),
    ]


tmdecstep0 = thm(
    "tmdecstep0",
    "Writing ` S ` at the head of the tape decoded from ` C ` without "
    "moving, in the form of ~ tmstepfv .",
    f"( {CS} -> {dec(CODE0)} = {tt('0')} )",
    csteps() + shiftfv("0") + [
        ("u1", "zcnd", "y1", imp(XS, "i e. CC")),
        ("u2", "addridd", "u1", imp(XS, "( i + 0 ) = i")),
        ("u3", "fveq2d", "u2", imp(XS, f"{fv(CODE0, '( i + 0 )')} = "
                                       f"{fv(CODE0, 'i')}")),
        ("u4", "eqcomd", "u3"),
        ("u5", "mpteq2dva", "u4", imp(CS, f"( i e. ZZ |-> {fv(CODE0, 'i')} ) "
                                          f"= ( i e. ZZ |-> "
                                          f"{fv(CODE0, '( i + 0 )')} )")),
        ("l", "tmdeclemmpt", "", imp(f"{CODE0} e. NN0", f"{dec(CODE0)} = "
                                     f"( i e. ZZ |-> {fv(CODE0, 'i')} )")),
        ("l1", "syl", "k7 l"),
        ("l2", "eqtrd", "l1 u5"),
        ("qed", "eqtrd", "l2 mp"),
    ],
    ["$d u v $.", "$d i C $.", "$d i S $."],
)

tmdecstep1 = thm(
    "tmdecstep1",
    "Writing ` S ` at the head of the tape decoded from ` C ` and moving "
    "right, in the form of ~ tmstepfv .",
    f"( {CS} -> {dec(CODE1)} = {tt('1')} )",
    csteps() + shiftfv("1") + [
        ("v", "tmdecmovr", "", imp(f"( {C1} e. NN0 /\\ {WC} e. NN0 )",
                                   f"{dec(pr(pr(f'( NC1st ` {WC} )', C1), f'( NC2nd ` {WC} )'))}"
                                   f" = ( i e. ZZ |-> "
                                   f"{fv(CODE0, '( i + 1 )')} )")),
        ("v1", "syl2anc", "k3 k6 v"),
        ("q1p", "nc1stpair", "", imp(f"( S e. NN0 /\\ {CR2} e. NN0 )",
                                     f"( NC1st ` {WC} ) = S")),
        ("q1", "syl2anc", "k2 k5 q1p"),
        ("q2p", "nc2ndpair", "", imp(f"( S e. NN0 /\\ {CR2} e. NN0 )",
                                     f"( NC2nd ` {WC} ) = {CR2}")),
        ("q2", "syl2anc", "k2 k5 q2p"),
        ("q3", "oveq1d", "q1", imp(CS, f"{pr(f'( NC1st ` {WC} )', C1)} = "
                                       f"{pr('S', C1)}")),
        ("q4", "oveq12d", "q3 q2", imp(CS, f"{pr(pr(f'( NC1st ` {WC} )', C1), f'( NC2nd ` {WC} )')}"
                                           f" = {CODE1}")),
        ("q5", "fveq2d", "q4", imp(CS, f"{dec(pr(pr(f'( NC1st ` {WC} )', C1), f'( NC2nd ` {WC} )'))}"
                                       f" = {dec(CODE1)}")),
        ("q6", "eqtr3d", "q5 v1"),
        ("qed", "eqtrd", "q6 mp"),
    ],
    ["$d u v $.", "$d i C $.", "$d i S $."],
)

tmdecstepn1 = thm(
    "tmdecstepn1",
    "Writing ` S ` at the head of the tape decoded from ` C ` and moving "
    "left, in the form of ~ tmstepfv .",
    f"( {CS} -> {dec(CODEN)} = {tt('-u 1')} )",
    csteps() + shiftfv("-u 1") + [
        ("v", "tmdecmovl", "", imp(f"( {C1} e. NN0 /\\ {WC} e. NN0 )",
                                   f"{dec(CODEN)} = ( i e. ZZ |-> "
                                   f"{fv(CODE0, '( i + -u 1 )')} )")),
        ("v1", "syl2anc", "k3 k6 v"),
        ("qed", "eqtrd", "v1 mp"),
    ],
    ["$d u v $.", "$d i C $.", "$d i S $."],
)

tmdecstepcl = thm(
    "tmdecstepcl",
    "The code of the tape after writing ` S ` and moving by ` M ` , see "
    "~ tmdecstep , is a nonnegative integer.",
    f"( {CS} -> {STEP} e. NN0 )",
    csteps() + [
        ("a1p", "ncpaircl", "", imp(f"( S e. NN0 /\\ {C1} e. NN0 )",
                                    f"{pr('S', C1)} e. NN0")),
        ("a1", "syl2anc", "k2 k3 a1p"),
        ("a2p", "ncpaircl", "", imp(f"( {pr('S', C1)} e. NN0 /\\ "
                                    f"{CR2} e. NN0 )", f"{CODE1} e. NN0")),
        ("a2", "syl2anc", "a1 k5 a2p"),
        ("b1p", "nc1stcl", "", imp(f"{C1} e. NN0", f"{CL1} e. NN0")),
        ("b1", "syl", "k3 b1p"),
        ("b2p", "nc2ndcl", "", imp(f"{C1} e. NN0", f"{CL2} e. NN0")),
        ("b2", "syl", "k3 b2p"),
        ("b3p", "ncpaircl", "", imp(f"( {CL1} e. NN0 /\\ {WC} e. NN0 )",
                                    f"{pr(CL1, WC)} e. NN0")),
        ("b3", "syl2anc", "b1 k6 b3p"),
        ("b4p", "ncpaircl", "", imp(f"( {CL2} e. NN0 /\\ {pr(CL1, WC)} e. "
                                    "NN0 )", f"{CODEN} e. NN0")),
        ("b4", "syl2anc", "b2 b3 b4p"),
        ("c1", "ifcld", "k7 b4", imp(CS, f"if ( M = 0 , {CODE0} , {CODEN} ) "
                                         "e. NN0")),
        ("qed", "ifcld", "a2 c1", imp(CS, f"{STEP} e. NN0")),
    ],
)

P3 = f"( C e. NN0 /\\ S e. NN0 /\\ M e. {TP} )"


def mcase(p, m, ifs, code, lem):
    """Steps for the case ` M = m ` of ~ tmdecstep ."""
    q = ctx(P3, f"M = {m}")
    out = [
        (p + "0", "simpr", "", imp(q, f"M = {m}")),
    ] + [(p + n, r, h.replace("@", p), imp(q, f)) for n, r, h, f in ifs] + [
        (p + "s", "fveq2d", p + "e", imp(q, f"{dec(STEP)} = {dec(code)}")),
        (p + "t", "adantr", "kcs", imp(q, CS)),
        (p + "L", lem, "", imp(CS, f"{dec(code)} = {tt(m)}")),
        (p + "u", "syl", f"{p}t {p}L", imp(q, f"{dec(code)} = {tt(m)}")),
        (p + "v", "eqcomd", p + "0", imp(q, f"{m} = M")),
        (p + "w", "oveq2d", p + "v", imp(q, f"( i + {m} ) = ( i + M )")),
        (p + "x", "eqeq1d", p + "w", imp(q, f"( ( i + {m} ) = 0 <-> "
                                            "( i + M ) = 0 )")),
        (p + "y", "eqidd", "", imp(q, "S = S")),
        (p + "z", "fveq2d", p + "w", imp(q, f"{fv('C', f'( i + {m} )')} = "
                                            f"{fv('C', '( i + M )')}")),
        (p + "z1", "ifbieq12d", f"{p}x {p}y {p}z"),
        (p + "z2", "mpteq2dv", p + "z1", imp(q, f"{tt(m)} = {tt('M')}")),
        (p + "z3", "eqtrd", f"{p}s {p}u"),
        (p + "z4", "eqtrd", f"{p}z3 {p}z2"),
    ]
    return out


IF0 = f"if ( M = 0 , {CODE0} , {CODEN} )"

tmdecstep = thm(
    "tmdecstep",
    "Writing the symbol ` S ` and moving by ` M ` on coded tapes:  the code "
    "built from ` C ` decodes to the tape of the next configuration in "
    "~ tmstepfv .",
    f"( {P3} -> {dec(STEP)} = {tt('M')} )",
    [
        ("s1", "simp1", "", imp(P3, "C e. NN0")),
        ("s2", "simp2", "", imp(P3, "S e. NN0")),
        ("s3", "simp3", "", imp(P3, f"M e. {TP}")),
        ("kcs", "jca", "s1 s2"),
        ("ep", "eltpi", "", imp(f"M e. {TP}", "( M = -u 1 \\/ M = 0 \\/ "
                                "M = 1 )")),
        ("e", "syl", "s3 ep"),
        ("n1a", "lttri", "neg1rr 0re 1re", "|- ( ( -u 1 < 0 /\\ 0 < 1 ) -> "
         "-u 1 < 1 )"),
        ("n1b", "mp2an", "neg1lt0 0lt1 n1a"),
        ("n1", "ltneii", "neg1rr n1b", "|- -u 1 =/= 1"),
        ("n2p", "ifnefalse", "", imp("M =/= 1", f"{STEP} = {IF0}")),
        ("n3p", "ifnefalse", "", imp("M =/= 0", f"{IF0} = {CODEN}")),
        ("n4p", "iftrue", "", imp("M = 0", f"{IF0} = {CODE0}")),
        ("n5p", "iftrue", "", imp("M = 1", f"{STEP} = {CODE1}")),
    ] + mcase("a", "-u 1", [
        ("1", "a1i", "n1", "-u 1 =/= 1"),
        ("2", "eqnetrd", "@0 @1", "M =/= 1"),
        ("3", "syl", "@2 n2p", f"{STEP} = {IF0}"),
        ("4", "a1i", "neg1ne0", "-u 1 =/= 0"),
        ("5", "eqnetrd", "@0 @4", "M =/= 0"),
        ("6", "syl", "@5 n3p", f"{IF0} = {CODEN}"),
        ("e", "eqtrd", "@3 @6", f"{STEP} = {CODEN}"),
    ], CODEN, "tmdecstepn1") + mcase("b", "0", [
        ("1", "a1i", "0ne1", "0 =/= 1"),
        ("2", "eqnetrd", "@0 @1", "M =/= 1"),
        ("3", "syl", "@2 n2p", f"{STEP} = {IF0}"),
        ("6", "syl", "@0 n4p", f"{IF0} = {CODE0}"),
        ("e", "eqtrd", "@3 @6", f"{STEP} = {CODE0}"),
    ], CODE0, "tmdecstep0") + mcase("c", "1", [
        ("e", "syl", "@0 n5p", f"{STEP} = {CODE1}"),
    ], CODE1, "tmdecstep1") + [
        ("qed", "mpjao3dan", "az4 bz4 cz4 e"),
    ],
    ["$d u v $.", "$d i C $.", "$d i S $.", "$d i M $."],
)

KQ = f"<. Q , ( NC1st ` {C2} ) >."
TR = "<. <. R , S >. , M >."
DQC = "( D e. TM /\\ Q e. NN0 /\\ C e. NN0 )"
PP = f"( {DQC} /\\ ( {KQ} e. dom D /\\ ( D ` {KQ} ) = {TR} ) )"
QT = f"<. Q , {dec('C')} >."
K0 = f"<. Q , {fv('C', '0')} >."
TS = "( TMStep ` D )"

tmdecstepfv = thm(
    "tmdecstepfv",
    "One step of a Turing machine on a configuration with a coded tape:  "
    "the next tape is decoded from the code of ~ tmdecstep , so that the "
    "steps of a machine can be followed on nonnegative integers.",
    f"( {PP} -> ( {TS} ` {QT} ) = <. R , {dec(STEP)} >. )",
    [
        ("p1", "simpl1", "", imp(PP, "D e. TM")),
        ("p2", "simpl2", "", imp(PP, "Q e. NN0")),
        ("p3", "simpl3", "", imp(PP, "C e. NN0")),
        ("p4", "simprl", "", imp(PP, f"{KQ} e. dom D")),
        ("p5", "simprr", "", imp(PP, f"( D ` {KQ} ) = {TR}")),
        ("t1p", "tmdeccl", "", imp("C e. NN0", f"{dec('C')} e. {TAPES}")),
        ("t1", "syl", "p3 t1p"),
        ("t0p", "tmdecfv0", "", imp("C e. NN0", f"{fv('C', '0')} = "
                                    f"( NC1st ` {C2} )")),
        ("t0", "syl", "p3 t0p"),
        ("k1", "opeq2d", "t0", imp(PP, f"{K0} = {KQ}")),
        ("k2", "eqeltrd", "k1 p4"),
        ("k3", "fveq2d", "k1", imp(PP, f"( D ` {K0} ) = ( D ` {KQ} )")),
        ("k4", "eqtrd", "k3 p5"),
        ("k5", "jca", "k2 k4"),
        ("f1p", "tmf", "", imp("D e. TM", f"D : dom D --> {OUT}")),
        ("f1", "syl", "p1 f1p"),
        ("f2", "ffvelcdmd", "f1 p4"),
        ("f3", "eqeltrrd", "p5 f2"),
        ("f4", "opelxp", "", f"|- ( {TR} e. {OUT} <-> ( <. R , S >. e. {NN} "
         f"/\\ M e. {TP} ) )"),
        ("f5", "sylib", "f3 f4"),
        ("f6", "simpld", "f5"),
        ("f7p", "opelxp", "", f"|- ( <. R , S >. e. {NN} <-> ( R e. NN0 "
         "/\\ S e. NN0 ) )"),
        ("f7", "sylib", "f6 f7p"),
        ("f8", "simpld", "f7"),
        ("f9", "simprd", "f7"),
        ("f10", "simprd", "f5"),
        ("g1", "3pm3.2i", "neg1z 0z 1z", "|- ( -u 1 e. ZZ /\\ 0 e. ZZ /\\ "
         "1 e. ZZ )"),
        ("g2", "negex", "", "|- -u 1 e. _V"),
        ("g3", "tpss", "g2 c0ex 1ex", f"|- ( ( -u 1 e. ZZ /\\ 0 e. ZZ /\\ "
         f"1 e. ZZ ) <-> {TP} C_ ZZ )"),
        ("g4", "mpbi", "g1 g3"),
        ("g5", "sselid", "g4 f10"),
        ("h1", "3jca", "p1 p2 t1"),
        ("h2", "3jca", "f8 f9 g5"),
        ("h3", "tmstepfv", "", imp(f"( ( D e. TM /\\ Q e. NN0 /\\ "
                                   f"{dec('C')} e. {TAPES} ) /\\ ( R e. NN0 "
                                   "/\\ S e. NN0 /\\ M e. ZZ ) /\\ "
                                   f"( {K0} e. dom D /\\ ( D ` {K0} ) = "
                                   f"{TR} ) )", f"( {TS} ` {QT} ) = "
                                   f"<. R , {tt('M')} >.")),
        ("h4", "syl3anc", "h1 h2 k5 h3"),
        ("j1p", "tmdecstep", "", imp(P3, f"{dec(STEP)} = {tt('M')}")),
        ("j1", "syl3anc", "p3 f9 f10 j1p"),
        ("j2", "opeq2d", "j1", imp(PP, f"<. R , {dec(STEP)} >. = "
                                       f"<. R , {tt('M')} >.")),
        ("qed", "eqtr4d", "h4 j2"),
    ],
    ["$d u v $.", "$d i C $.", "$d i D $.", "$d i M $.", "$d i Q $.",
     "$d i R $.", "$d i S $."],
)

tmdecstepdm = thm(
    "tmdecstepdm",
    "A configuration with a coded tape is in the domain of the step "
    "function if and only if the machine has a transition for its state "
    "and the scanned symbol read off the code, see ~ tmdecfv0 .",
    f"( {DQC} -> ( {QT} e. dom {TS} <-> {KQ} e. dom D ) )",
    [
        ("p1", "simp1", "", imp(DQC, "D e. TM")),
        ("p2", "simp2", "", imp(DQC, "Q e. NN0")),
        ("p3", "simp3", "", imp(DQC, "C e. NN0")),
        ("t1p", "tmdeccl", "", imp("C e. NN0", f"{dec('C')} e. {TAPES}")),
        ("t1", "syl", "p3 t1p"),
        ("d", "tmstepdmel", "", imp(f"( D e. TM /\\ Q e. NN0 /\\ "
                                    f"{dec('C')} e. {TAPES} )",
                                    f"( {QT} e. dom {TS} <-> "
                                    f"{K0} e. dom D )")),
        ("d1", "syl3anc", "p1 p2 t1 d"),
        ("t0p", "tmdecfv0", "", imp("C e. NN0", f"{fv('C', '0')} = "
                                    f"( NC1st ` {C2} )")),
        ("t0", "syl", "p3 t0p"),
        ("k1", "opeq2d", "t0", imp(DQC, f"{K0} = {KQ}")),
        ("k2", "eleq1d", "k1", imp(DQC, f"( {K0} e. dom D <-> "
                                        f"{KQ} e. dom D )")),
        ("qed", "bitrd", "d1 k2"),
    ],
)

NA = "( NC1st ` N )"
NB = "( NC2nd ` N )"
NS = f"( {NA} + {NB} )"
BC = f"( ( {NS} + 1 ) _C 2 )"
B0 = "( N e. NN /\\ ( NC2nd ` N ) = 0 )"
B1 = "( N e. NN /\\ ( NC2nd ` N ) e. NN )"

tmdeclemlt = thm(
    "tmdeclemlt",
    "Lemma for ~ tmdeclemsupp :  the second component of a positive integer "
    "is smaller than the integer.",
    f"( N e. NN -> {NB} < N )",
    [
        ("n0", "nnnn0", "", imp("N e. NN", "N e. NN0")),
        ("ap", "nc1stcl", "", imp("N e. NN0", f"{NA} e. NN0")),
        ("a", "syl", "n0 ap"),
        ("bp", "nc2ndcl", "", imp("N e. NN0", f"{NB} e. NN0")),
        ("b", "syl", "n0 bp"),
        ("s", "nn0addcld", "a b", imp("N e. NN", f"{NS} e. NN0")),
        ("vp", "ncpairval", "", imp(f"( {NA} e. NN0 /\\ {NB} e. NN0 )",
                                    f"{pr(NA, NB)} = ( {BC} + {NB} )")),
        ("v", "syl2anc", "a b vp"),
        ("ep", "ncpair1st2nd", "", imp("N e. NN0", f"{pr(NA, NB)} = N")),
        ("e", "syl", "n0 ep"),
        ("ve", "eqtr3d", "v e", imp("N e. NN", f"( {BC} + {NB} ) = N")),
        ("tp", "ncpairtri", "", imp(f"{NS} e. NN0", f"{BC} = "
                                    f"( ( {NS} _C 2 ) + {NS} )")),
        ("t", "syl", "s tp"),
        ("c0", "a1i", "2z", imp("N e. NN", "2 e. ZZ")),
        ("cp", "bccl", "", imp(f"( {NS} e. NN0 /\\ 2 e. ZZ )",
                               f"( {NS} _C 2 ) e. NN0")),
        ("c", "syl2anc", "s c0 cp"),
        ("sr", "nn0red", "s", imp("N e. NN", f"{NS} e. RR")),
        ("gp", "nn0addge2", "", imp(f"( {NS} e. RR /\\ ( {NS} _C 2 ) e. "
                                    "NN0 )", f"{NS} <_ ( ( {NS} _C 2 ) + "
                                    f"{NS} )")),
        ("g", "syl2anc", "sr c gp"),
        ("g2", "breqtrrd", "g t"),
        ("bcc", "nn0red", "c", imp("N e. NN", f"( {NS} _C 2 ) e. RR")),
        ("bcr", "readdcld", "bcc sr", imp("N e. NN", f"( ( {NS} _C 2 ) + "
                                          f"{NS} ) e. RR")),
        ("bcr2", "eqeltrd", "t bcr"),
        ("br", "nn0red", "b", imp("N e. NN", f"{NB} e. RR")),
        ("g3p", "leadd1d", "sr bcr2 br", imp("N e. NN", f"( {NS} <_ {BC} "
                                             f"<-> ( {NS} + {NB} ) <_ "
                                             f"( {BC} + {NB} ) )")),
        ("g3", "mpbid", "g2 g3p"),
        ("g4", "breqtrd", "g3 ve", imp("N e. NN", f"( {NS} + {NB} ) <_ N")),
        ("el", "elnn0", "", f"|- ( {NB} e. NN0 <-> ( {NB} e. NN \\/ "
         f"{NB} = 0 ) )"),
        ("el1", "sylib", "b el"),
        # Case ( NC2nd ` N ) e. NN.
        ("p1", "simpr", "", imp(B1, f"{NB} e. NN")),
        ("p2", "nngt0d", "p1", imp(B1, f"0 < {NB}")),
        ("p3", "adantr", "br", imp(B1, f"{NB} e. RR")),
        ("p4", "ltaddposd", "p3 p3", imp(B1, f"( 0 < {NB} <-> {NB} < "
                                             f"( {NB} + {NB} ) )")),
        ("p5", "mpbid", "p2 p4"),
        ("p6a", "adantr", "a", imp(B1, f"{NA} e. NN0")),
        ("p6p", "nn0addge2", "", imp(f"( {NB} e. RR /\\ {NA} e. NN0 )",
                                     f"{NB} <_ {NS}")),
        ("p6", "syl2anc", "p3 p6a p6p"),
        ("p7a", "adantr", "sr", imp(B1, f"{NS} e. RR")),
        ("p7p", "leadd1d", "p3 p7a p3", imp(B1, f"( {NB} <_ {NS} <-> "
                                                f"( {NB} + {NB} ) <_ "
                                                f"( {NS} + {NB} ) )")),
        ("p7", "mpbid", "p6 p7p"),
        ("p8a", "adantr", "g4", imp(B1, f"( {NS} + {NB} ) <_ N")),
        ("p9a", "readdcld", "p3 p3", imp(B1, f"( {NB} + {NB} ) e. RR")),
        ("p9b", "readdcld", "p7a p3", imp(B1, f"( {NS} + {NB} ) e. RR")),
        ("p9c", "simpl", "", imp(B1, "N e. NN")),
        ("p9d", "nnred", "p9c", imp(B1, "N e. RR")),
        ("p9", "letrd", "p9a p9b p9d p7 p8a"),
        ("p10", "ltletrd", "p3 p9a p9d p5 p9"),
        # Case ( NC2nd ` N ) = 0.
        ("q1", "simpr", "", imp(B0, f"{NB} = 0")),
        ("q2", "simpl", "", imp(B0, "N e. NN")),
        ("q3", "nngt0d", "q2", imp(B0, "0 < N")),
        ("q4", "eqbrtrd", "q1 q3"),
        ("qed", "mpjaodan", "p10 q4 el1"),
    ],
)

MK = "( M e. NN0 /\\ K e. NN0 /\\ M <_ ( K + 1 ) )"
MB = "( NC2nd ` M )"
C0 = ctx(MK, "M e. NN")
C00 = ctx(MK, "M = 0")

tmdeclemle = thm(
    "tmdeclemle",
    "Lemma for ~ tmdeclemsupp :  the second component of a nonnegative "
    "integer at most ` ( K + 1 ) ` is at most ` K ` .",
    f"( {MK} -> {MB} <_ K )",
    [
        ("s1", "simp1", "", imp(MK, "M e. NN0")),
        ("s2", "simp2", "", imp(MK, "K e. NN0")),
        ("s3", "simp3", "", imp(MK, "M <_ ( K + 1 )")),
        ("el", "elnn0", "", "|- ( M e. NN0 <-> ( M e. NN \\/ M = 0 ) )"),
        ("el1", "sylib", "s1 el"),
        ("a1", "simpr", "", imp(C0, "M e. NN")),
        ("a2p", "tmdeclemlt", "", imp("M e. NN", f"{MB} < M")),
        ("a2", "syl", "a1 a2p"),
        ("a3a", "adantr", "s1", imp(C0, "M e. NN0")),
        ("a3b", "nc2ndcl", "", imp("M e. NN0", f"{MB} e. NN0")),
        ("a3", "syl", "a3a a3b"),
        ("a4", "nn0red", "a3", imp(C0, f"{MB} e. RR")),
        ("a5", "nn0red", "a3a", imp(C0, "M e. RR")),
        ("a6a", "adantr", "s2", imp(C0, "K e. NN0")),
        ("a6b", "peano2nn0", "", imp("K e. NN0", "( K + 1 ) e. NN0")),
        ("a6c", "syl", "a6a a6b"),
        ("a6", "nn0red", "a6c", imp(C0, "( K + 1 ) e. RR")),
        ("a7", "adantr", "s3", imp(C0, "M <_ ( K + 1 )")),
        ("a8", "ltletrd", "a4 a5 a6 a2 a7"),
        ("a9p", "nn0leltp1", "", imp(f"( {MB} e. NN0 /\\ K e. NN0 )",
                                     f"( {MB} <_ K <-> {MB} < ( K + 1 ) )")),
        ("a9", "syl2anc", "a3 a6a a9p"),
        ("a10", "mpbird", "a8 a9"),
        ("b1", "simpr", "", imp(C00, "M = 0")),
        ("b2", "fveq2d", "b1", imp(C00, f"{MB} = ( NC2nd ` 0 )")),
        ("b3", "eqtrdi", "b2 nc2nd0"),
        ("b4a", "adantr", "s2", imp(C00, "K e. NN0")),
        ("b4", "nn0ge0d", "b4a", imp(C00, "0 <_ K")),
        ("b5", "eqbrtrd", "b3 b4"),
        ("qed", "mpjaodan", "a10 b5 el1"),
    ],
)


def psi(m, j):
    """Returns ` ( m <_ j -> ( m NCNth j ) = 0 ) ` ."""
    return f"( {m} <_ {j} -> {nth(m, j)} = 0 )"


def phi(j):
    """Returns the induction statement for ~ tmdeclemsupp ."""
    return f"A. m e. NN0 {psi('m', j)}"


def subst(p, v):
    """Steps proving ` ( j = v -> ( phi(j) <-> phi(v) ) ) ` ."""
    h = f"j = {v}"
    return [
        (p + "1", "breq2", "", imp(h, f"( m <_ j <-> m <_ {v} )")),
        (p + "2", "oveq2", "", imp(h, f"{nth('m', 'j')} = {nth('m', v)}")),
        (p + "3", "eqeq1d", p + "2", imp(h, f"( {nth('m', 'j')} = 0 <-> "
                                            f"{nth('m', v)} = 0 )")),
        (p + "4", "imbi12d", f"{p}1 {p}3"),
        (p + "5", "ralbidv", p + "4", imp(h, f"( {phi('j')} <-> "
                                            f"{phi(v)} )")),
    ]


NIL = "( N e. NN0 /\\ I e. NN0 /\\ N <_ I )"
K1 = "( k + 1 )"
GK = f"( k e. NN0 /\\ {phi('k')} )"
GG = f"( {GK} /\\ ( n e. NN0 /\\ n <_ {K1} ) )"
NN2 = "( NC2nd ` n )"

tmdeclemsupp = thm(
    "tmdeclemsupp",
    "Lemma for ~ tmdecones :  a coded sequence has finite support, entry "
    "` I ` of the sequence coded by ` N ` is ` 0 ` when ` N <_ I ` .",
    f"( {NIL} -> {nth('N', 'I')} = 0 )",
    subst("h0", "0") + subst("hk", "k") + subst("hs", K1) +
    subst("hi", "I") + [
        ("z1p", "nn0le0eq0", "", imp("m e. NN0", "( m <_ 0 <-> m = 0 )")),
        ("z1", "biimpa", "z1p"),
        ("z2", "oveq1d", "z1", imp("( m e. NN0 /\\ m <_ 0 )",
                                   f"{nth('m', '0')} = {nth('0', '0')}")),
        ("z3p", "tmdeclem0", "", imp("0 e. NN0", f"{nth('0', '0')} = "
                                     "( NC1st ` 0 )")),
        ("z3", "ax-mp", "0nn0 z3p"),
        ("z4", "eqtri", "z3 nc1st0"),
        ("z5", "eqtrdi", "z2 z4"),
        ("z6", "ex", "z5"),
        ("z7", "rgen", "z6", f"|- {phi('0')}"),
        ("g1", "simpll", "", imp(GG, "k e. NN0")),
        ("g2", "simplr", "", imp(GG, phi("k"))),
        ("g3", "simprl", "", imp(GG, "n e. NN0")),
        ("g4", "simprr", "", imp(GG, f"n <_ {K1}")),
        ("g5p", "tmdeclemle", "", imp(f"( n e. NN0 /\\ k e. NN0 /\\ "
                                      f"n <_ {K1} )", f"{NN2} <_ k")),
        ("g5", "syl3anc", "g3 g1 g4 g5p"),
        ("g6p", "nc2ndcl", "", imp("n e. NN0", f"{NN2} e. NN0")),
        ("g6", "syl", "g3 g6p"),
        ("r1", "breq1", "", imp(f"m = {NN2}", f"( m <_ k <-> {NN2} <_ k )")),
        ("r2", "oveq1", "", imp(f"m = {NN2}", f"{nth('m', 'k')} = "
                                f"{nth(NN2, 'k')}")),
        ("r3", "eqeq1d", "r2", imp(f"m = {NN2}", f"( {nth('m', 'k')} = 0 "
                                   f"<-> {nth(NN2, 'k')} = 0 )")),
        ("r4", "imbi12d", "r1 r3"),
        ("r5", "rspcv", "r4", imp(f"{NN2} e. NN0", f"( {phi('k')} -> "
                                  f"{psi(NN2, 'k')} )")),
        ("g7", "syl", "g6 r5"),
        ("g8", "mpd", "g2 g7"),
        ("g9", "mpd", "g5 g8"),
        ("g10p", "tmdeclemsuc", "", imp("( n e. NN0 /\\ k e. NN0 )",
                                        f"{nth('n', K1)} = "
                                        f"{nth(NN2, 'k')}")),
        ("g10", "syl2anc", "g3 g1 g10p"),
        ("g11", "eqtrd", "g10 g9"),
        ("g12", "expr", "g11"),
        ("g13", "ralrimiva", "g12", imp(GK, f"A. n e. NN0 "
                                        f"{psi('n', K1)}")),
        ("c1", "breq1", "", imp("n = m", f"( n <_ {K1} <-> m <_ {K1} )")),
        ("c2", "oveq1", "", imp("n = m", f"{nth('n', K1)} = "
                                f"{nth('m', K1)}")),
        ("c3", "eqeq1d", "c2", imp("n = m", f"( {nth('n', K1)} = 0 <-> "
                                   f"{nth('m', K1)} = 0 )")),
        ("c4", "imbi12d", "c1 c3"),
        ("c5", "cbvralvw", "c4", f"|- ( A. n e. NN0 {psi('n', K1)} <-> "
         f"{phi(K1)} )"),
        ("g14", "sylib", "g13 c5"),
        ("g15", "ex", "g14"),
        ("ind", "nn0ind", "h05 hk5 hs5 hi5 z7 g15",
         imp("I e. NN0", phi("I"))),
        ("s1", "simp1", "", imp(NIL, "N e. NN0")),
        ("s2", "simp2", "", imp(NIL, "I e. NN0")),
        ("s3", "simp3", "", imp(NIL, "N <_ I")),
        ("t1", "breq1", "", imp("m = N", "( m <_ I <-> N <_ I )")),
        ("t2", "oveq1", "", imp("m = N", f"{nth('m', 'I')} = "
                                f"{nth('N', 'I')}")),
        ("t3", "eqeq1d", "t2", imp("m = N", f"( {nth('m', 'I')} = 0 <-> "
                                   f"{nth('N', 'I')} = 0 )")),
        ("t4", "imbi12d", "t1 t3"),
        ("t5", "rspcv", "t4", imp("N e. NN0", f"( {phi('I')} -> "
                                  f"{psi('N', 'I')} )")),
        ("u1", "syl", "s2 ind"),
        ("u2", "syl", "s1 t5"),
        ("u3", "mpd", "u1 u2"),
        ("qed", "mpd", "s3 u3"),
    ],
    ["$d u v $.", "$d j k m n $.", "$d j k m n I $.", "$d j k m n N $."],
)

G1 = "( u e. _V , v e. _V |-> ( 1 NCPair u ) )"
Z0 = "( NN0 X. { 0 } )"


def ones(k):
    """Returns the code of the sequence of ` k ` ones."""
    return f"( seq 0 ( {G1} , {Z0} ) ` {k} )"


tmdeclemonesov = thm(
    "tmdeclemonesov",
    "Lemma for ~ tmdecones :  the operation of the sequence of codes of "
    "ones puts ` 1 ` in front of its first argument.",
    f"( ( X e. _V /\\ Y e. _V ) -> ( X {G1} Y ) = ( 1 NCPair X ) )",
    [
        ("a", "oveq2", "", "|- ( u = w -> ( 1 NCPair u ) = ( 1 NCPair w ) )"),
        ("b", "eqidd", "", "|- ( v = z -> ( 1 NCPair w ) = "
         "( 1 NCPair w ) )"),
        ("c", "eqid", "", f"|- {G1} = {G1}"),
        ("d", "ovex", "", "|- ( 1 NCPair w ) e. _V"),
        ("e", "ovmpo", "a b c d", imp("( w e. _V /\\ z e. _V )",
                                      f"( w {G1} z ) = ( 1 NCPair w )")),
        ("f1", "oveq1", "", imp("w = X", f"( w {G1} z ) = ( X {G1} z )")),
        ("f2", "oveq2", "", imp("w = X", "( 1 NCPair w ) = ( 1 NCPair X )")),
        ("f", "eqeq12d", "f1 f2"),
        ("g1", "oveq2", "", imp("z = Y", f"( X {G1} z ) = ( X {G1} Y )")),
        ("g", "eqeq1d", "g1", imp("z = Y", f"( ( X {G1} z ) = "
                                  f"( 1 NCPair X ) <-> ( X {G1} Y ) = "
                                  "( 1 NCPair X ) )")),
        ("qed", "vtocl2ga", "f g e"),
    ],
    ["$d u v w z $.", "$d w z X $.", "$d w z Y $."],
)

tmdeclemones0 = thm(
    "tmdeclemones0",
    "Lemma for ~ tmdecones :  the code of no ones is ` 0 ` .",
    f"{ones('0')} = 0",
    [
        ("s", "seq1", "", imp("0 e. ZZ", f"{ones('0')} = ( {Z0} ` 0 )")),
        ("s2", "ax-mp", "0z s"),
        ("f", "fvconst2g", "", imp("( 0 e. NN0 /\\ 0 e. NN0 )",
                                   f"( {Z0} ` 0 ) = 0")),
        ("f2", "mp2an", "0nn0 0nn0 f"),
        ("qed", "eqtri", "s2 f2"),
    ],
)

tmdeclemonessuc = thm(
    "tmdeclemonessuc",
    "Lemma for ~ tmdecones :  the code of ` ( K + 1 ) ` ones is the pair of "
    "` 1 ` and the code of ` K ` ones.",
    f"( K e. NN0 -> {ones('( K + 1 )')} = ( 1 NCPair {ones('K')} ) )",
    [
        ("u", "elnn0uz", "", "|- ( K e. NN0 <-> K e. ( ZZ>= ` 0 ) )"),
        ("u1", "biimpi", "u"),
        ("s", "seqp1", "", imp("K e. ( ZZ>= ` 0 )", f"{ones('( K + 1 )')} = "
                               f"( {ones('K')} {G1} ( {Z0} ` ( K + 1 ) ) )")),
        ("s2", "syl", "u1 s"),
        ("o1", "fvex", "", f"|- {ones('K')} e. _V"),
        ("o2", "fvex", "", f"|- ( {Z0} ` ( K + 1 ) ) e. _V"),
        ("o3", "tmdeclemonesov", "", imp(f"( {ones('K')} e. _V /\\ "
                                         f"( {Z0} ` ( K + 1 ) ) e. _V )",
                                         f"( {ones('K')} {G1} ( {Z0} ` "
                                         f"( K + 1 ) ) ) = ( 1 NCPair "
                                         f"{ones('K')} )")),
        ("o4", "mp2an", "o1 o2 o3"),
        ("qed", "eqtrdi", "s2 o4"),
    ],
)


def osub(p, v):
    """Steps proving ` ( j = v -> ( ONES(j) e. NN0 <-> ONES(v) e. NN0 ) ) ` ."""
    return [
        (p + "1", "fveq2", "", imp(f"j = {v}", f"{ones('j')} = {ones(v)}")),
        (p + "2", "eleq1d", p + "1", imp(f"j = {v}", f"( {ones('j')} e. NN0 "
                                         f"<-> {ones(v)} e. NN0 )")),
    ]


tmdeclemonescl = thm(
    "tmdeclemonescl",
    "Lemma for ~ tmdecones :  the code of ` K ` ones is a nonnegative "
    "integer.",
    f"( K e. NN0 -> {ones('K')} e. NN0 )",
    osub("a", "0") + osub("b", "k") + osub("c", "( k + 1 )") +
    osub("d", "K") + [
        ("z0", "tmdeclemones0", "", f"|- {ones('0')} = 0"),
        ("z", "eqeltri", "z0 0nn0", f"|- {ones('0')} e. NN0"),
        ("s1", "tmdeclemonessuc", "", imp("k e. NN0", f"{ones('( k + 1 )')} "
                                          f"= ( 1 NCPair {ones('k')} )")),
        ("s2p", "ncpaircl", "", imp(f"( 1 e. NN0 /\\ {ones('k')} e. NN0 )",
                                    f"( 1 NCPair {ones('k')} ) e. NN0")),
        ("s2", "mpan", "1nn0 s2p"),
        ("s1a", "adantr", "s1", imp(f"( k e. NN0 /\\ {ones('k')} e. NN0 )",
                                    f"{ones('( k + 1 )')} = "
                                    f"( 1 NCPair {ones('k')} )")),
        ("s2a", "adantl", "s2", imp(f"( k e. NN0 /\\ {ones('k')} e. NN0 )",
                                    f"( 1 NCPair {ones('k')} ) e. NN0")),
        ("s3", "eqeltrd", "s1a s2a", imp(f"( k e. NN0 /\\ {ones('k')} e. NN0 )",
                                       f"{ones('( k + 1 )')} e. NN0")),
        ("s4", "ex", "s3"),
        ("qed", "nn0ind", "a2 b2 c2 d2 z s4"),
    ],
    ["$d j k u v $.", "$d j k K $."],
)


def ifo(m, n):
    """Returns ` if ( m e. ( 0 ..^ n ) , 1 , 0 ) ` ."""
    return f"if ( {m} e. ( 0 ..^ {n} ) , 1 , 0 )"


def eqo(m, j):
    """Returns entry ` m ` of the ones code equation."""
    return f"{nth(ones(j), m)} = {ifo(m, j)}"


def Phi(j):
    """Returns the induction statement for ~ tmdeclemones ."""
    return f"A. m e. NN0 {eqo('m', j)}"


def phsub(p, v):
    """Steps proving ` ( j = v -> ( Phi(j) <-> Phi(v) ) ) ` ."""
    h = f"j = {v}"
    return [
        (p + "1", "fveq2", "", imp(h, f"{ones('j')} = {ones(v)}")),
        (p + "2", "oveq1d", p + "1", imp(h, f"{nth(ones('j'), 'm')} = "
                                            f"{nth(ones(v), 'm')}")),
        (p + "3", "oveq2", "", imp(h, f"( 0 ..^ j ) = ( 0 ..^ {v} )")),
        (p + "4", "eleq2d", p + "3", imp(h, f"( m e. ( 0 ..^ j ) <-> "
                                            f"m e. ( 0 ..^ {v} ) )")),
        (p + "5", "ifbid", p + "4", imp(h, f"{ifo('m', 'j')} = "
                                           f"{ifo('m', v)}")),
        (p + "6", "eqeq12d", f"{p}2 {p}5"),
        (p + "7", "ralbidv", p + "6", imp(h, f"( {Phi('j')} <-> "
                                            f"{Phi(v)} )")),
    ]


OK = ones("k")
OK1 = ones(K1)
HK = f"( k e. NN0 /\\ {Phi('k')} )"
HG = f"( {HK} /\\ n e. NN0 )"
HZ = ctx(HG, "n = 0")
HN = ctx(HG, "n e. NN")
N1 = "( n - 1 )"
NO = "( N e. NN0 /\\ I e. NN0 )"

tmdeclemones = thm(
    "tmdeclemones",
    "Lemma for ~ tmdecones :  the entries of the code of ` N ` ones.",
    f"( {NO} -> {eqo('I', 'N')} )",
    phsub("h0", "0") + phsub("hk", "k") + phsub("hs", K1) +
    phsub("hn", "N") + [
        ("z0", "tmdeclemones0", "", f"|- {ones('0')} = 0"),
        ("z1", "oveq1i", "z0", f"|- {nth(ones('0'), 'm')} = "
         f"{nth('0', 'm')}"),
        ("z2a", "a1i", "0nn0", imp("m e. NN0", "0 e. NN0")),
        ("z2b", "id", "", imp("m e. NN0", "m e. NN0")),
        ("z2c", "nn0ge0", "", imp("m e. NN0", "0 <_ m")),
        ("z2p", "tmdeclemsupp", "", imp("( 0 e. NN0 /\\ m e. NN0 /\\ "
                                        "0 <_ m )", f"{nth('0', 'm')} = 0")),
        ("z2", "syl3anc", "z2a z2b z2c z2p"),
        ("z3", "eqtrid", "z1 z2"),
        ("fz0", "fzo0", "", "|- ( 0 ..^ 0 ) = (/)"),
        ("z4a", "eleq2i", "fz0", "|- ( m e. ( 0 ..^ 0 ) <-> m e. (/) )"),
        ("nl", "noel", "", "|- -. m e. (/)"),
        ("z4b", "mtbir", "nl z4a", "|- -. m e. ( 0 ..^ 0 )"),
        ("z4p", "iffalse", "", imp("-. m e. ( 0 ..^ 0 )",
                                   f"{ifo('m', '0')} = 0")),
        ("z4", "ax-mp", "z4b z4p"),
        ("z5", "eqtr4di", "z3 z4"),
        ("z6", "rgen", "z5", f"|- {Phi('0')}"),
        ("g1", "simpll", "", imp(HG, "k e. NN0")),
        ("g2", "simplr", "", imp(HG, Phi("k"))),
        ("g3", "simpr", "", imp(HG, "n e. NN0")),
        ("g4p", "tmdeclemonessuc", "", imp("k e. NN0", f"{OK1} = "
                                           f"( 1 NCPair {OK} )")),
        ("g4", "syl", "g1 g4p"),
        ("g5", "oveq1d", "g4", imp(HG, f"{nth(OK1, 'n')} = "
                                       f"{nth(pr('1', OK), 'n')}")),
        ("g6p", "tmdeclemonescl", "", imp("k e. NN0", f"{OK} e. NN0")),
        ("g6", "syl", "g1 g6p"),
        ("g7", "a1i", "1nn0", imp(HG, "1 e. NN0")),
        ("el", "elnn0", "", "|- ( n e. NN0 <-> ( n e. NN \\/ n = 0 ) )"),
        ("el1", "sylib", "g3 el"),
        # Case n = 0.
        ("a1", "simpr", "", imp(HZ, "n = 0")),
        ("a2", "oveq2d", "a1", imp(HZ, f"{nth(pr('1', OK), 'n')} = "
                                       f"{nth(pr('1', OK), '0')}")),
        ("a3a", "adantr", "g7", imp(HZ, "1 e. NN0")),
        ("a3b", "adantr", "g6", imp(HZ, f"{OK} e. NN0")),
        ("a3p", "tmdeclemcons0", "", imp(f"( 1 e. NN0 /\\ {OK} e. NN0 )",
                                         f"{nth(pr('1', OK), '0')} = 1")),
        ("a3", "syl2anc", "a3a a3b a3p"),
        ("a4a", "adantr", "g1", imp(HZ, "k e. NN0")),
        ("a4b", "nn0p1nn", "", imp("k e. NN0", f"{K1} e. NN")),
        ("a4c", "syl", "a4a a4b"),
        ("a4d", "lbfzo0", "", f"|- ( 0 e. ( 0 ..^ {K1} ) <-> {K1} e. NN )"),
        ("a4", "sylibr", "a4c a4d"),
        ("a5", "eleq1d", "a1", imp(HZ, f"( n e. ( 0 ..^ {K1} ) <-> "
                                       f"0 e. ( 0 ..^ {K1} ) )")),
        ("a6", "mpbird", "a4 a5"),
        ("a7p", "iftrue", "", imp(f"n e. ( 0 ..^ {K1} )",
                                  f"{ifo('n', K1)} = 1")),
        ("a7", "syl", "a6 a7p"),
        ("a8", "eqtrd", "a2 a3"),
        ("a9", "eqtr4d", "a8 a7"),
        # Case n e. NN.
        ("b1", "simpr", "", imp(HN, "n e. NN")),
        ("b2a", "adantr", "g7", imp(HN, "1 e. NN0")),
        ("b2b", "adantr", "g6", imp(HN, f"{OK} e. NN0")),
        ("b2p", "tmdeclemconsnn", "", imp(f"( 1 e. NN0 /\\ {OK} e. NN0 /\\ "
                                          "n e. NN )",
                                          f"{nth(pr('1', OK), 'n')} = "
                                          f"{nth(OK, N1)}")),
        ("b2", "syl3anc", "b2a b2b b1 b2p"),
        ("b3p", "nnm1nn0", "", imp("n e. NN", f"{N1} e. NN0")),
        ("b3", "syl", "b1 b3p"),
        ("r1", "oveq2", "", imp(f"m = {N1}", f"{nth(OK, 'm')} = "
                                f"{nth(OK, N1)}")),
        ("r2", "eleq1", "", imp(f"m = {N1}", f"( m e. ( 0 ..^ k ) <-> "
                                f"{N1} e. ( 0 ..^ k ) )")),
        ("r3", "ifbid", "r2", imp(f"m = {N1}", f"{ifo('m', 'k')} = "
                                  f"{ifo(N1, 'k')}")),
        ("r4", "eqeq12d", "r1 r3"),
        ("r5", "rspcv", "r4", imp(f"{N1} e. NN0", f"( {Phi('k')} -> "
                                  f"{eqo(N1, 'k')} )")),
        ("b4", "syl", "b3 r5"),
        ("b5a", "adantr", "g2", imp(HN, Phi("k"))),
        ("b5", "mpd", "b5a b4"),
        ("c1a", "adantr", "g1", imp(HN, "k e. NN0")),
        ("c1", "nn0zd", "c1a", imp(HN, "k e. ZZ")),
        ("c2", "jca", "b3 c1"),
        ("c3", "biantrurd", "c2", imp(HN, f"( {N1} < k <-> ( ( {N1} e. NN0 "
                                          f"/\\ k e. ZZ ) /\\ {N1} < k ) )")),
        ("c4a", "elfzo0z", "", f"|- ( {N1} e. ( 0 ..^ k ) <-> ( {N1} e. NN0 "
         f"/\\ k e. ZZ /\\ {N1} < k ) )"),
        ("c4b", "df-3an", "", f"|- ( ( {N1} e. NN0 /\\ k e. ZZ /\\ {N1} < k )"
         f" <-> ( ( {N1} e. NN0 /\\ k e. ZZ ) /\\ {N1} < k ) )"),
        ("c4", "bitri", "c4a c4b"),
        ("c5", "bitr4id", "c4 c3", imp(HN, f"( {N1} e. ( 0 ..^ k ) <-> "
                                           f"{N1} < k )")),
        ("d1a", "adantr", "g3", imp(HN, "n e. NN0")),
        ("d1b", "peano2zd", "c1", imp(HN, f"{K1} e. ZZ")),
        ("d1c", "jca", "d1a d1b"),
        ("d2", "biantrurd", "d1c", imp(HN, f"( n < {K1} <-> ( ( n e. NN0 "
                                           f"/\\ {K1} e. ZZ ) /\\ "
                                           f"n < {K1} ) )")),
        ("d3a", "elfzo0z", "", f"|- ( n e. ( 0 ..^ {K1} ) <-> ( n e. NN0 "
         f"/\\ {K1} e. ZZ /\\ n < {K1} ) )"),
        ("d3b", "df-3an", "", f"|- ( ( n e. NN0 /\\ {K1} e. ZZ /\\ "
         f"n < {K1} ) <-> ( ( n e. NN0 /\\ {K1} e. ZZ ) /\\ n < {K1} ) )"),
        ("d3", "bitri", "d3a d3b"),
        ("d4", "bitr4id", "d3 d2", imp(HN, f"( n e. ( 0 ..^ {K1} ) <-> "
                                           f"n < {K1} )")),
        ("e1", "nnred", "b1", imp(HN, "n e. RR")),
        ("e2", "a1i", "1re", imp(HN, "1 e. RR")),
        ("e3", "nn0red", "c1a", imp(HN, "k e. RR")),
        ("e4p", "ltsubadd", "", imp("( n e. RR /\\ 1 e. RR /\\ k e. RR )",
                                    f"( {N1} < k <-> n < {K1} )")),
        ("e4", "syl3anc", "e1 e2 e3 e4p"),
        ("e5", "3bitr4d", "e4 c5 d4"),
        ("e6", "ifbid", "e5", imp(HN, f"{ifo(N1, 'k')} = {ifo('n', K1)}")),
        ("b6", "eqtrd", "b2 b5"),
        ("b7", "eqtrd", "b6 e6"),
        ("m", "mpjaodan", "b7 a9 el1"),
        ("m1", "eqtrd", "g5 m", imp(HG, eqo("n", K1))),
        ("m2", "ralrimiva", "m1", imp(HK, f"A. n e. NN0 {eqo('n', K1)}")),
        ("q1", "oveq2", "", imp("n = m", f"{nth(OK1, 'n')} = "
                                f"{nth(OK1, 'm')}")),
        ("q2", "eleq1", "", imp("n = m", f"( n e. ( 0 ..^ {K1} ) <-> "
                                f"m e. ( 0 ..^ {K1} ) )")),
        ("q3", "ifbid", "q2", imp("n = m", f"{ifo('n', K1)} = "
                                  f"{ifo('m', K1)}")),
        ("q4", "eqeq12d", "q1 q3"),
        ("q5", "cbvralvw", "q4", f"|- ( A. n e. NN0 {eqo('n', K1)} <-> "
         f"{Phi(K1)} )"),
        ("m3", "sylib", "m2 q5"),
        ("m4", "ex", "m3"),
        ("ind", "nn0ind", "h07 hk7 hs7 hn7 z6 m4",
         imp("N e. NN0", Phi("N"))),
        ("t1", "oveq2", "", imp("m = I", f"{nth(ones('N'), 'm')} = "
                                f"{nth(ones('N'), 'I')}")),
        ("t2", "eleq1", "", imp("m = I", "( m e. ( 0 ..^ N ) <-> "
                                "I e. ( 0 ..^ N ) )")),
        ("t3", "ifbid", "t2", imp("m = I", f"{ifo('m', 'N')} = "
                                  f"{ifo('I', 'N')}")),
        ("t4", "eqeq12d", "t1 t3"),
        ("t5", "rspcv", "t4", imp("I e. NN0", f"( {Phi('N')} -> "
                                  f"{eqo('I', 'N')} )")),
        ("t6", "impcom", "t5"),
        ("qed", "sylan", "ind t6", imp(NO, eqo("I", "N"))),
    ],
    ["$d j k m n u v $.", "$d j k m n I $.", "$d j k m n N $."],
)

ON = ones("N")
TO = pr("0", ON)
YN = "( N e. NN0 /\\ i e. ZZ )"
YP = ctx(YN, "0 <_ i")
YM = ctx(YN, "-. 0 <_ i")

tmdecones = thm(
    "tmdecones",
    "The initial tape of a Turing machine with ` N ` ones, see ~ df-tmfn , "
    "is decoded from the pair of ` 0 ` and the code of ` N ` ones.",
    f"( N e. NN0 -> {dec(TO)} = ( i e. ZZ |-> {ifo('i', 'N')} ) )",
    [
        ("x1", "simpl", "", imp(YN, "N e. NN0")),
        ("x2", "simpr", "", imp(YN, "i e. ZZ")),
        ("x3p", "tmdeclemonescl", "", imp("N e. NN0", f"{ON} e. NN0")),
        ("x3", "syl", "x1 x3p"),
        ("x4", "a1i", "0nn0", imp(YN, "0 e. NN0")),
        # Case 0 <_ i.
        ("a1", "adantr", "x2", imp(YP, "i e. ZZ")),
        ("a2", "simpr", "", imp(YP, "0 <_ i")),
        ("a3p", "elnn0z", "", "|- ( i e. NN0 <-> ( i e. ZZ /\\ 0 <_ i ) )"),
        ("a3", "sylanbrc", "a1 a2 a3p"),
        ("a4a", "adantr", "x4", imp(YP, "0 e. NN0")),
        ("a4b", "adantr", "x3", imp(YP, f"{ON} e. NN0")),
        ("a4p", "tmdecpairnn0", "", imp(f"( 0 e. NN0 /\\ {ON} e. NN0 /\\ "
                                        "i e. NN0 )", f"{fv(TO, 'i')} = "
                                        f"{nth(ON, 'i')}")),
        ("a4", "syl3anc", "a4a a4b a3 a4p"),
        ("a5a", "adantr", "x1", imp(YP, "N e. NN0")),
        ("a5p", "tmdeclemones", "", imp("( N e. NN0 /\\ i e. NN0 )",
                                        eqo("i", "N"))),
        ("a5", "syl2anc", "a5a a3 a5p"),
        ("a6", "eqtrd", "a4 a5"),
        # Case -. 0 <_ i.
        ("b1", "adantr", "x2", imp(YM, "i e. ZZ")),
        ("b2", "simpr", "", imp(YM, "-. 0 <_ i")),
        ("b3a", "zred", "b1", imp(YM, "i e. RR")),
        ("b3b", "a1i", "0re", imp(YM, "0 e. RR")),
        ("b3c", "ltnled", "b3a b3b", imp(YM, "( i < 0 <-> -. 0 <_ i )")),
        ("b3", "mpbird", "b2 b3c"),
        ("b4", "jca", "b1 b3"),
        ("b5a", "adantr", "x4", imp(YM, "0 e. NN0")),
        ("b5b", "adantr", "x3", imp(YM, f"{ON} e. NN0")),
        ("b5p", "tmdecpairneg", "", imp(f"( 0 e. NN0 /\\ {ON} e. NN0 /\\ "
                                        "( i e. ZZ /\\ i < 0 ) )",
                                        f"{fv(TO, 'i')} = "
                                        f"{nth('0', ng('i'))}")),
        ("b5", "syl3anc", "b5a b5b b4 b5p"),
        ("b6p", "tmdeclemneg", "", imp("( i e. ZZ /\\ -. 0 <_ i )",
                                       f"{ng('i')} e. NN0")),
        ("b6", "syl2anc", "b1 b2 b6p"),
        ("b7", "nn0ge0d", "b6", imp(YM, f"0 <_ {ng('i')}")),
        ("b8p", "tmdeclemsupp", "", imp(f"( 0 e. NN0 /\\ {ng('i')} e. NN0 "
                                        f"/\\ 0 <_ {ng('i')} )",
                                        f"{nth('0', ng('i'))} = 0")),
        ("b8", "syl3anc", "b5a b6 b7 b8p"),
        ("b9", "eqtrd", "b5 b8"),
        ("c1p", "elfzole1", "", imp("i e. ( 0 ..^ N )", "0 <_ i")),
        ("c1", "a1i", "c1p", imp(YM, "( i e. ( 0 ..^ N ) -> 0 <_ i )")),
        ("c2", "mtod", "b2 c1"),
        ("c3p", "iffalse", "", imp("-. i e. ( 0 ..^ N )",
                                   f"{ifo('i', 'N')} = 0")),
        ("c3", "syl", "c2 c3p"),
        ("b10", "eqtr4d", "b9 c3"),
        ("m", "pm2.61dan", "a6 b10"),
        ("mp", "mpteq2dva", "m", imp("N e. NN0", f"( i e. ZZ |-> "
                                     f"{fv(TO, 'i')} ) = ( i e. ZZ |-> "
                                     f"{ifo('i', 'N')} )")),
        ("w1", "a1i", "0nn0", imp("N e. NN0", "0 e. NN0")),
        ("w2p", "ncpaircl", "", imp(f"( 0 e. NN0 /\\ {ON} e. NN0 )",
                                    f"{TO} e. NN0")),
        ("w2", "syl2anc", "w1 x3p w2p"),
        ("l", "tmdeclemmpt", "", imp(f"{TO} e. NN0", f"{dec(TO)} = "
                                     f"( i e. ZZ |-> {fv(TO, 'i')} )")),
        ("l1", "syl", "w2 l"),
        ("qed", "eqtrd", "l1 mp"),
    ],
    ["$d u v $.", "$d i N $.", "$d i u $.", "$d i v $."],
)

XF = "( N e. NN0 /\\ i e. NN0 )"
XFL = ctx(XF, "N <_ i")
EQ1 = f"{nth('N', 'i')} = 1"
XF1 = ctx(XF, EQ1)
SN = f"{{ i e. NN0 | {EQ1} }}"

tmdeclemfin = thm(
    "tmdeclemfin",
    "Lemma for ~ tmdecout :  a coded sequence has finitely many entries "
    "equal to ` 1 ` .",
    f"( N e. NN0 -> {SN} e. Fin )",
    [
        ("a1", "simpll", "", imp(XFL, "N e. NN0")),
        ("a2", "simplr", "", imp(XFL, "i e. NN0")),
        ("a3", "simpr", "", imp(XFL, "N <_ i")),
        ("a4p", "tmdeclemsupp", "", imp("( N e. NN0 /\\ i e. NN0 /\\ "
                                        "N <_ i )", f"{nth('N', 'i')} = 0")),
        ("a4", "syl3anc", "a1 a2 a3 a4p"),
        ("a5", "a1i", "0ne1", imp(XFL, "0 =/= 1")),
        ("a6", "eqnetrd", "a4 a5"),
        ("a7", "neneqd", "a6", imp(XFL, f"-. {EQ1}")),
        ("a8", "ex", "a7"),
        ("a9", "con2d", "a8", imp(XF, f"( {EQ1} -> -. N <_ i )")),
        ("b1", "simpr", "", imp(XF, "i e. NN0")),
        ("b2", "simpl", "", imp(XF, "N e. NN0")),
        ("b3", "nn0red", "b1", imp(XF, "i e. RR")),
        ("b4", "nn0red", "b2", imp(XF, "N e. RR")),
        ("b5", "ltnled", "b3 b4", imp(XF, "( i < N <-> -. N <_ i )")),
        ("b6", "sylibrd", "a9 b5"),
        ("b7", "imp", "b6", imp(XF1, "i < N")),
        ("c1", "adantr", "b1", imp(XF1, "i e. NN0")),
        ("c2a", "nn0zd", "b2", imp(XF, "N e. ZZ")),
        ("c2", "adantr", "c2a", imp(XF1, "N e. ZZ")),
        ("c3", "3jca", "c1 c2 b7"),
        ("c4", "elfzo0z", "", "|- ( i e. ( 0 ..^ N ) <-> ( i e. NN0 /\\ "
         "N e. ZZ /\\ i < N ) )"),
        ("c5", "sylibr", "c3 c4"),
        ("c6", "ex", "c5"),
        ("c7", "ralrimiva", "c6", imp("N e. NN0", f"A. i e. NN0 ( {EQ1} -> "
                                      "i e. ( 0 ..^ N ) )")),
        ("c8", "rabss", "", f"|- ( {SN} C_ ( 0 ..^ N ) <-> A. i e. NN0 "
         f"( {EQ1} -> i e. ( 0 ..^ N ) ) )"),
        ("c9", "sylibr", "c7 c8"),
        ("d0", "fzofi", "", "|- ( 0 ..^ N ) e. Fin"),
        ("d1", "ssfi", "", imp(f"( ( 0 ..^ N ) e. Fin /\\ {SN} C_ "
                               "( 0 ..^ N ) )", f"{SN} e. Fin")),
        ("d2", "mpan", "d0 d1"),
        ("qed", "syl", "c9 d2"),
    ],
    ["$d u v $.", "$d i N $."],
)

tmdeclemngng = thm(
    "tmdeclemngng",
    "Lemma for ~ tmdecout :  the map from cells left of the head to "
    "indices into the left sequence is an involution.",
    f"( X e. CC -> {ng(ng('X'))} = X )",
    [
        ("a1", "negcl", "", imp("X e. CC", "-u X e. CC")),
        ("a2", "1cnd", "", imp("X e. CC", "1 e. CC")),
        ("a3p", "negsubdi2", "", imp("( -u X e. CC /\\ 1 e. CC )",
                                     f"-u {ng('X')} = ( 1 - -u X )")),
        ("a3", "syl2anc", "a1 a2 a3p"),
        ("a4", "id", "", imp("X e. CC", "X e. CC")),
        ("a5p", "subneg", "", imp("( 1 e. CC /\\ X e. CC )",
                                  "( 1 - -u X ) = ( 1 + X )")),
        ("a5", "syl2anc", "a2 a4 a5p"),
        ("a6", "eqtrd", "a3 a5"),
        ("a7", "oveq1d", "a6", imp("X e. CC", f"{ng(ng('X'))} = "
                                   "( ( 1 + X ) - 1 )")),
        ("a8p", "pncan2", "", imp("( 1 e. CC /\\ X e. CC )",
                                  "( ( 1 + X ) - 1 ) = X")),
        ("a8", "syl2anc", "a2 a4 a8p"),
        ("qed", "eqtrd", "a7 a8"),
    ],
)

A1 = f"{nth(C1, ng('i'))} = 1"
A2 = f"{nth(C2, 'i')} = 1"
NL = f"{{ i e. ZZ | ( -. 0 <_ i /\\ {A1} ) }}"
RPS = f"{{ i e. ZZ | ( 0 <_ i /\\ {A2} ) }}"
LSK = f"{{ k e. NN0 | {nth(C1, 'k')} = 1 }}"
LS = f"{{ i e. NN0 | {nth(C1, 'i')} = 1 }}"
RS = f"{{ i e. NN0 | {A2} }}"
A1N = f"{nth(C1, ng('n'))} = 1"
FN = f"( n e. {NL} |-> {ng('n')} )"
QI = f"( C e. NN0 /\\ n e. {NL} )"
QJ = f"( C e. NN0 /\\ j e. {LSK} )"
QQ = f"( C e. NN0 /\\ ( n e. {NL} /\\ j e. {LSK} ) )"
QF = ctx(QQ, f"n = {ng('j')}")
QB = ctx(QQ, f"j = {ng('n')}")

tmdeclemnl = thm(
    "tmdeclemnl",
    "Lemma for ~ tmdecout :  the cells left of the head with a ` 1 ` "
    "correspond to the entries ` 1 ` of the left sequence.",
    f"( C e. NN0 -> ( {NL} e. Fin /\\ ( # ` {NL} ) = ( # ` {LSK} ) ) )",
    [
        ("f0", "eqid", "", f"|- {FN} = {FN}"),
        # Forward map.
        ("a1", "simpr", "", imp(QI, f"n e. {NL}")),
        ("a2a", "breq2", "", imp("i = n", "( 0 <_ i <-> 0 <_ n )")),
        ("a2b", "notbid", "a2a"),
        ("a2x", "id", "", imp("i = n", "i = n")),
        ("a2c", "negeqd", "a2x", imp("i = n", "-u i = -u n")),
        ("a2d", "oveq1d", "a2c", imp("i = n", f"{ng('i')} = {ng('n')}")),
        ("a2e", "oveq2d", "a2d", imp("i = n", f"{nth(C1, ng('i'))} = "
                                     f"{nth(C1, ng('n'))}")),
        ("a2f", "eqeq1d", "a2e", imp("i = n", f"( {A1} <-> {A1N} )")),
        ("a2g", "anbi12d", "a2b a2f"),
        ("a2", "elrab", "a2g", f"|- ( n e. {NL} <-> ( n e. ZZ /\\ "
         f"( -. 0 <_ n /\\ {A1N} ) ) )"),
        ("a3", "sylib", "a1 a2"),
        ("a4", "simpld", "a3"),
        ("a5", "simprd", "a3"),
        ("a6", "simpld", "a5"),
        ("a7", "simprd", "a5"),
        ("a8p", "tmdeclemneg", "", imp("( n e. ZZ /\\ -. 0 <_ n )",
                                       f"{ng('n')} e. NN0")),
        ("a8", "syl2anc", "a4 a6 a8p"),
        ("a9a", "oveq2", "", imp(f"k = {ng('n')}", f"{nth(C1, 'k')} = "
                                 f"{nth(C1, ng('n'))}")),
        ("a9b", "eqeq1d", "a9a", imp(f"k = {ng('n')}", f"( {nth(C1, 'k')} = "
                                     f"1 <-> {A1N} )")),
        ("a9", "elrab", "a9b", f"|- ( {ng('n')} e. {LSK} <-> ( {ng('n')} e. "
         f"NN0 /\\ {A1N} ) )"),
        ("a10", "sylanbrc", "a8 a7 a9"),
        # Backward map.
        ("b1", "simpr", "", imp(QJ, f"j e. {LSK}")),
        ("b2a", "oveq2", "", imp("k = j", f"{nth(C1, 'k')} = "
                                 f"{nth(C1, 'j')}")),
        ("b2b", "eqeq1d", "b2a", imp("k = j", f"( {nth(C1, 'k')} = 1 <-> "
                                     f"{nth(C1, 'j')} = 1 )")),
        ("b2", "elrab", "b2b", f"|- ( j e. {LSK} <-> ( j e. NN0 /\\ "
         f"{nth(C1, 'j')} = 1 ) )"),
        ("b3", "sylib", "b1 b2"),
        ("b4", "simpld", "b3"),
        ("b5", "simprd", "b3"),
        ("b6", "nn0zd", "b4", imp(QJ, "j e. ZZ")),
        ("b7", "znegcld", "b6", imp(QJ, "-u j e. ZZ")),
        ("b8", "peano2zm", "", imp("-u j e. ZZ", f"{ng('j')} e. ZZ")),
        ("b9", "syl", "b7 b8"),
        ("c1", "nn0red", "b4", imp(QJ, "j e. RR")),
        ("c2", "nn0ge0d", "b4", imp(QJ, "0 <_ j")),
        ("c3p", "le0neg2", "", imp("j e. RR", "( 0 <_ j <-> -u j <_ 0 )")),
        ("c3a", "syl", "c1 c3p"),
        ("c3", "mpbid", "c2 c3a"),
        ("c4", "renegcld", "c1", imp(QJ, "-u j e. RR")),
        ("c5", "ltm1d", "c4", imp(QJ, f"{ng('j')} < -u j")),
        ("c6", "zred", "b9", imp(QJ, f"{ng('j')} e. RR")),
        ("c7", "a1i", "0re", imp(QJ, "0 e. RR")),
        ("c8", "ltletrd", "c6 c4 c7 c5 c3"),
        ("c9", "ltnled", "c6 c7", imp(QJ, f"( {ng('j')} < 0 <-> -. 0 <_ "
                                          f"{ng('j')} )")),
        ("c10", "mpbid", "c8 c9"),
        ("d1", "nn0cnd", "b4", imp(QJ, "j e. CC")),
        ("d2p", "tmdeclemngng", "", imp("j e. CC", f"{ng(ng('j'))} = j")),
        ("d2", "syl", "d1 d2p"),
        ("d3", "oveq2d", "d2", imp(QJ, f"{nth(C1, ng(ng('j')))} = "
                                       f"{nth(C1, 'j')}")),
        ("d4", "eqtrd", "d3 b5"),
        ("d5", "jca", "c10 d4"),
        ("e1", "breq2", "", imp(f"i = {ng('j')}", f"( 0 <_ i <-> 0 <_ "
                                f"{ng('j')} )")),
        ("e2", "notbid", "e1"),
        ("e3a", "id", "", imp(f"i = {ng('j')}", f"i = {ng('j')}")),
        ("e3b", "negeqd", "e3a", imp(f"i = {ng('j')}",
                                     f"-u i = -u {ng('j')}")),
        ("e4", "oveq1d", "e3b", imp(f"i = {ng('j')}", f"{ng('i')} = "
                                    f"{ng(ng('j'))}")),
        ("e5", "oveq2d", "e4", imp(f"i = {ng('j')}", f"{nth(C1, ng('i'))} = "
                                   f"{nth(C1, ng(ng('j')))}")),
        ("e6", "eqeq1d", "e5", imp(f"i = {ng('j')}", f"( {A1} <-> "
                                   f"{nth(C1, ng(ng('j')))} = 1 )")),
        ("e7", "anbi12d", "e2 e6"),
        ("e8", "elrab", "e7", f"|- ( {ng('j')} e. {NL} <-> ( {ng('j')} e. ZZ "
         f"/\\ ( -. 0 <_ {ng('j')} /\\ {nth(C1, ng(ng('j')))} = 1 ) ) )"),
        ("e9", "sylanbrc", "b9 d5 e8"),
        # Inverse.
        ("g0a", "simprl", "", imp(QQ, f"n e. {NL}")),
        ("g0b", "elrabi", "", imp(f"n e. {NL}", "n e. ZZ")),
        ("g0c", "syl", "g0a g0b"),
        ("g0", "zcnd", "g0c", imp(QQ, "n e. CC")),
        ("g1a", "simprr", "", imp(QQ, f"j e. {LSK}")),
        ("g1b", "elrabi", "", imp(f"j e. {LSK}", "j e. NN0")),
        ("g1c", "syl", "g1a g1b"),
        ("g1", "nn0cnd", "g1c", imp(QQ, "j e. CC")),
        ("h1", "simpr", "", imp(QF, f"n = {ng('j')}")),
        ("h2", "negeqd", "h1", imp(QF, f"-u n = -u {ng('j')}")),
        ("h3", "oveq1d", "h2", imp(QF, f"{ng('n')} = {ng(ng('j'))}")),
        ("h4a", "adantr", "g1", imp(QF, "j e. CC")),
        ("h4", "syl", "h4a d2p"),
        ("h5", "eqtrd", "h3 h4"),
        ("h6", "eqcomd", "h5"),
        ("h7", "ex", "h6"),
        ("k1", "simpr", "", imp(QB, f"j = {ng('n')}")),
        ("k2", "negeqd", "k1", imp(QB, f"-u j = -u {ng('n')}")),
        ("k3", "oveq1d", "k2", imp(QB, f"{ng('j')} = {ng(ng('n'))}")),
        ("k4a", "adantr", "g0", imp(QB, "n e. CC")),
        ("k4p", "tmdeclemngng", "", imp("n e. CC", f"{ng(ng('n'))} = n")),
        ("k4", "syl", "k4a k4p"),
        ("k5", "eqtrd", "k3 k4"),
        ("k6", "eqcomd", "k5"),
        ("k7", "ex", "k6"),
        ("k8", "impbid", "h7 k7"),
        ("f1", "f1o2d", "f0 a10 e9 k8", imp("C e. NN0", f"{FN} : {NL} "
                                         f"-1-1-onto-> {LSK}")),
        ("m1", "rabex", "zex", f"|- {NL} e. _V"),
        ("m2p", "f1oeng", "", imp(f"( {NL} e. _V /\\ {FN} : {NL} "
                                  f"-1-1-onto-> {LSK} )", f"{NL} ~~ {LSK}")),
        ("m2", "mpan", "m1 m2p"),
        ("m3", "syl", "f1 m2"),
        ("m4p", "enfi", "", imp(f"{NL} ~~ {LSK}", f"( {NL} e. Fin <-> "
                                f"{LSK} e. Fin )")),
        ("m4", "syl", "m3 m4p"),
        ("n1p", "nc1stcl", "", imp("C e. NN0", f"{C1} e. NN0")),
        ("n2p", "tmdeclemfin", "", imp(f"{C1} e. NN0", f"{LS} e. Fin")),
        ("n2", "syl", "n1p n2p"),
        ("n3a", "oveq2", "", imp("i = k", f"{nth(C1, 'i')} = "
                                 f"{nth(C1, 'k')}")),
        ("n3b", "eqeq1d", "n3a", imp("i = k", f"( {nth(C1, 'i')} = 1 <-> "
                                     f"{nth(C1, 'k')} = 1 )")),
        ("n3", "cbvrabv", "n3b", f"|- {LS} = {LSK}"),
        ("n4", "eqeltrrid", "n3 n2"),
        ("n5", "mpbird", "n4 m4"),
        ("n6p", "hashen", "", imp(f"( {NL} e. Fin /\\ {LSK} e. Fin )",
                                  f"( ( # ` {NL} ) = ( # ` {LSK} ) <-> "
                                  f"{NL} ~~ {LSK} )")),
        ("n6", "syl2anc", "n5 n4 n6p"),
        ("n7", "mpbird", "m3 n6"),
        ("qed", "jca", "n5 n7"),
    ],
    ["$d u v $.", "$d i j k n C $.", "$d i j k n $."],
)

PRE = f"( `' {dec('C')} \" {{ 1 }} )"

tmdecout = thm(
    "tmdecout",
    "The number of ones on the tape decoded from ` C ` , the output of a "
    "Turing machine in ~ df-tmfn , is the number of entries ` 1 ` of the "
    "left sequence plus the number of entries ` 1 ` of the right sequence.",
    f"( C e. NN0 -> ( # ` {PRE} ) = ( ( # ` {LS} ) + ( # ` {RS} ) ) )",
    [
        ("v", "tmdecval", "", imp("C e. NN0", f"{dec('C')} = {MC}")),
        ("v1", "cnveqd", "v", imp("C e. NN0", f"`' {dec('C')} = `' {MC}")),
        ("v2", "imaeq1d", "v1", imp("C e. NN0", f"{PRE} = "
                                    f"( `' {MC} \" {{ 1 }} )")),
        ("e0", "eqid", "", f"|- {MC} = {MC}"),
        ("e1", "mptpreima", "e0", f"|- ( `' {MC} \" {{ 1 }} ) = "
         f"{{ i e. ZZ | {IFCC} e. {{ 1 }} }}"),
        ("p1", "elsn2", "1ex", f"|- ( {IFCC} e. {{ 1 }} <-> {IFCC} = 1 )"),
        ("p2", "eqcom", "", f"|- ( {IFCC} = 1 <-> 1 = {IFCC} )"),
        ("p3", "eqif", "", f"|- ( 1 = {IFCC} <-> ( ( 0 <_ i /\\ 1 = "
         f"{nth(C2, 'i')} ) \\/ ( -. 0 <_ i /\\ 1 = {nth(C1, ng('i'))} ) ) )"),
        ("p4a", "eqcom", "", f"|- ( 1 = {nth(C2, 'i')} <-> {A2} )"),
        ("p4b", "anbi2i", "p4a", f"|- ( ( 0 <_ i /\\ 1 = {nth(C2, 'i')} ) "
         f"<-> ( 0 <_ i /\\ {A2} ) )"),
        ("p4c", "eqcom", "", f"|- ( 1 = {nth(C1, ng('i'))} <-> {A1} )"),
        ("p4d", "anbi2i", "p4c", f"|- ( ( -. 0 <_ i /\\ 1 = "
         f"{nth(C1, ng('i'))} ) <-> ( -. 0 <_ i /\\ {A1} ) )"),
        ("p4", "orbi12i", "p4b p4d"),
        ("p5", "3bitri", "p1 p2 p3"),
        ("p6", "bitri", "p5 p4"),
        ("p7", "rabbii", "p6", f"|- {{ i e. ZZ | {IFCC} e. {{ 1 }} }} = "
         f"{{ i e. ZZ | ( ( 0 <_ i /\\ {A2} ) \\/ ( -. 0 <_ i /\\ {A1} ) ) }}"),
        ("p8", "unrab", "", f"|- ( {RPS} u. {NL} ) = {{ i e. ZZ | ( ( 0 <_ i "
         f"/\\ {A2} ) \\/ ( -. 0 <_ i /\\ {A1} ) ) }}"),
        ("p9", "eqtr4i", "p7 p8"),
        ("p10", "eqtri", "e1 p9"),
        ("p11", "eqtrdi", "v2 p10"),
        ("p12", "fveq2d", "p11", imp("C e. NN0", f"( # ` {PRE} ) = "
                                     f"( # ` ( {RPS} u. {NL} ) )")),
        ("r1", "elnn0z", "", "|- ( i e. NN0 <-> ( i e. ZZ /\\ 0 <_ i ) )"),
        ("r2", "anbi1i", "r1", f"|- ( ( i e. NN0 /\\ {A2} ) <-> ( ( i e. ZZ "
         f"/\\ 0 <_ i ) /\\ {A2} ) )"),
        ("r3", "anass", "", f"|- ( ( ( i e. ZZ /\\ 0 <_ i ) /\\ {A2} ) <-> "
         f"( i e. ZZ /\\ ( 0 <_ i /\\ {A2} ) ) )"),
        ("r4", "bitr2i", "r2 r3"),
        ("r5", "rabbia2", "r4", f"|- {RPS} = {RS}"),
        ("f1p", "nc2ndcl", "", imp("C e. NN0", f"{C2} e. NN0")),
        ("f2p", "tmdeclemfin", "", imp(f"{C2} e. NN0", f"{RS} e. Fin")),
        ("f2", "syl", "f1p f2p"),
        ("f3", "eqeltrid", "r5 f2"),
        ("g1", "tmdeclemnl", "", imp("C e. NN0", f"( {NL} e. Fin /\\ "
                                     f"( # ` {NL} ) = ( # ` {LSK} ) )")),
        ("g2", "simpld", "g1"),
        ("g3", "simprd", "g1"),
        ("d1", "inrab", "", f"|- ( {RPS} i^i {NL} ) = {{ i e. ZZ | ( ( 0 <_ i "
         f"/\\ {A2} ) /\\ ( -. 0 <_ i /\\ {A1} ) ) }}"),
        ("d2", "simpll", "", f"|- ( ( ( 0 <_ i /\\ {A2} ) /\\ ( -. 0 <_ i "
         f"/\\ {A1} ) ) -> 0 <_ i )"),
        ("d3", "simprl", "", f"|- ( ( ( 0 <_ i /\\ {A2} ) /\\ ( -. 0 <_ i "
         f"/\\ {A1} ) ) -> -. 0 <_ i )"),
        ("d4", "pm2.65i", "d2 d3"),
        ("d5", "rgenw", "d4", f"|- A. i e. ZZ -. ( ( 0 <_ i /\\ {A2} ) /\\ "
         f"( -. 0 <_ i /\\ {A1} ) )"),
        ("d6", "rabeq0", "", f"|- ( {{ i e. ZZ | ( ( 0 <_ i /\\ {A2} ) /\\ "
         f"( -. 0 <_ i /\\ {A1} ) ) }} = (/) <-> A. i e. ZZ -. ( ( 0 <_ i "
         f"/\\ {A2} ) /\\ ( -. 0 <_ i /\\ {A1} ) ) )"),
        ("d7", "mpbir", "d5 d6"),
        ("d8", "eqtri", "d1 d7"),
        ("d9", "a1i", "d8", imp("C e. NN0", f"( {RPS} i^i {NL} ) = (/)")),
        ("h1p", "hashun", "", imp(f"( {RPS} e. Fin /\\ {NL} e. Fin /\\ "
                                  f"( {RPS} i^i {NL} ) = (/) )",
                                  f"( # ` ( {RPS} u. {NL} ) ) = "
                                  f"( ( # ` {RPS} ) + ( # ` {NL} ) )")),
        ("h1", "syl3anc", "f3 g2 d9 h1p"),
        ("h2", "fveq2i", "r5", f"|- ( # ` {RPS} ) = ( # ` {RS} )"),
        ("h3a", "oveq2", "", imp("i = k", f"{nth(C1, 'i')} = "
                                 f"{nth(C1, 'k')}")),
        ("h3b", "eqeq1d", "h3a", imp("i = k", f"( {nth(C1, 'i')} = 1 <-> "
                                     f"{nth(C1, 'k')} = 1 )")),
        ("h3c", "cbvrabv", "h3b", f"|- {LS} = {LSK}"),
        ("h3", "fveq2i", "h3c", f"|- ( # ` {LS} ) = ( # ` {LSK} )"),
        ("h4", "eqtr4di", "g3 h3", imp("C e. NN0", f"( # ` {NL} ) = "
                                       f"( # ` {LS} )")),
        ("h5a", "a1i", "h2", imp("C e. NN0", f"( # ` {RPS} ) = "
                                 f"( # ` {RS} )")),
        ("h5", "oveq12d", "h5a h4", imp("C e. NN0", f"( ( # ` {RPS} ) + "
                                        f"( # ` {NL} ) ) = ( ( # ` {RS} ) + "
                                        f"( # ` {LS} ) )")),
        ("k1p", "hashcl", "", imp(f"{RS} e. Fin", f"( # ` {RS} ) e. NN0")),
        ("k1", "syl", "f2 k1p"),
        ("k2", "nn0cnd", "k1", imp("C e. NN0", f"( # ` {RS} ) e. CC")),
        ("k3a", "nc1stcl", "", imp("C e. NN0", f"{C1} e. NN0")),
        ("k3b", "tmdeclemfin", "", imp(f"{C1} e. NN0", f"{LS} e. Fin")),
        ("k3c", "syl", "k3a k3b"),
        ("k3p", "hashcl", "", imp(f"{LS} e. Fin", f"( # ` {LS} ) e. NN0")),
        ("k3d", "syl", "k3c k3p"),
        ("k3", "nn0cnd", "k3d", imp("C e. NN0", f"( # ` {LS} ) e. CC")),
        ("k4", "addcomd", "k2 k3", imp("C e. NN0", f"( ( # ` {RS} ) + "
                                       f"( # ` {LS} ) ) = ( ( # ` {LS} ) + "
                                       f"( # ` {RS} ) )")),
        ("m1", "eqtrd", "p12 h1"),
        ("m2", "eqtrd", "m1 h5"),
        ("qed", "eqtrd", "m2 k4"),
    ],
    ["$d u v $.", "$d i k C $.", "$d i k $."],
)

ALL = [
    tmdeclemval, tmdeclemcl, tmdeclem0, tmdeclemsuc, tmdeclemcons0,
    tmdeclemconssuc, tmdeclemsucnn, tmdeclemconsnn, tmdeclemneg, tmdecval,
    tmdecfv, tmdeccl, tmdecfvnn0, tmdecfvneg, tmdecfv0, tmdecpair,
    tmdecpairnn0, tmdecpairneg, tmdeclemmpt, tmdecwrite, tmdecmovr,
    tmdeclemar, tmdeclemmovl, tmdecmovl, tmdeclemw, tmdeclemwfv,
    tmdecstep0, tmdecstep1, tmdecstepn1, tmdecstepcl, tmdecstep,
    tmdecstepfv, tmdecstepdm, tmdeclemlt, tmdeclemle, tmdeclemsupp,
    tmdeclemonesov, tmdeclemones0, tmdeclemonessuc, tmdeclemonescl,
    tmdeclemones, tmdecones, tmdeclemfin, tmdeclemngng, tmdeclemnl,
    tmdecout,
]
