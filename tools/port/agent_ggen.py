"""Goedel's first incompleteness theorem for theories that prove R0.

` godel1 ` assumes ` R0n C_ T ` .  Here that hypothesis is replaced by
` A. p e. R0n T |-n p ` .  The cut lemma ~ prvncut discharges provable
extra axioms; with it ` ( T u. R0n ) ` and ` T ` have the same theorems
( ~ prvncutunrz ), and ` godel1 ` , ` godel1true ` and ` gincinst ` are
applied to ` ( T u. R0n ) ` , which contains R0 and is decidable when
` T ` is ( ~ godel1wdec ).
"""

AUTHOR = "opus"
LIBRARY = "the Foundation library for Lean"
FIRST = "Foundation.FirstOrder.Incompleteness.First"
LK = "Foundation.FirstOrder.LK.Basic"

S0 = "( SForm ` 0 )"
W0 = "( CCfld |`s NN0 )"
TU = "( T u. R0n )"
H0 = f"( A. p e. R0n T |-n p /\\ T C_ {S0} )"
SG0 = "( 0 Sigma1n A /\\ ( FSh ` A ) = A )"
SG1 = "( 1 Sigma1n A /\\ ( FSh ` A ) = A )"
INS = "( 0 ( FSubst ` A ) ( Numn ` K ) )"
SAT = ("( NN0 X. { K } ) ( ( Satn ` ( CCfld |`s NN0 ) ) ` A ) "
       "( NN0 X. { 0 } )")


def snd(t):
    return (f"A. a ( ( ( 0 Sigma1n a /\\ ( FSh ` a ) = a ) /\\ {t} |-n a ) "
            f"-> {W0} |=n a )")


def dec(t, v="t"):
    return (f"E. {v} e. PrimRec A. p e. NN0 ( {v} ` p ) = "
            f"if ( p e. {t} , 1 , 0 )")


def inc(t):
    return f"E. g e. Sentn ( -. {t} |-n g /\\ -. {t} |-n ( FNeg ` g ) )"


def imp(a, b):
    return f"( {a} -> {b} )"


def th(label, text, concl, steps, dv, hyps=(), lean=None, module=FIRST):
    return dict(label=label, lean=lean, module=module, text=text,
                hyps=list(hyps), concl="|- " + concl, dvlines=dv,
                steps=[(s[0], s[1], s[2], "|- " + s[3]) if len(s) > 3
                       else s for s in steps])


ALL = []

# 1. Cut for theories.
P = "( T e. V /\\ A. p e. U T |-n p /\\ U |-n A )"
X = "( ( FNeg \" s ) u. { A } ) e. LKn"
XR = "( ( FNeg \" r ) u. { A } ) e. LKn"
B = "( ~P U i^i Fin )"
BT = "( ~P ( T u. s ) i^i Fin )"
Q = f"( {P} /\\ s e. {B} )"
ALL.append(th(
    "prvncut",
    "Cut for theories:  if ` T ` proves every axiom of ` U ` , then ` T ` "
    "proves every theorem of ` U ` .  A proof from ` U ` uses a finite "
    "set ` s ` of axioms ( ~ prvnbr ), so it is a proof from "
    "` ( T u. s ) ` , and ~ prvnledis discharges ` s ` .",
    imp(P, "T |-n A"),
    [
        ("s1", "simp3", "", imp(P, "U |-n A")),
        ("s2", "prvnrel", "", "Rel |-n"),
        ("s3", "brrelex12", "", "( ( Rel |-n /\\ U |-n A ) -> "
         "( U e. _V /\\ A e. _V ) )"),
        ("s4", "sylancr", "s2 s1 s3", imp(P, "( U e. _V /\\ A e. _V )")),
        ("s5", "prvnbr", "", "( ( U e. _V /\\ A e. _V ) -> ( U |-n A <-> "
         f"E. s e. {B} {X} ) )"),
        ("s6", "syl", "s4 s5"),
        ("s7", "mpbid", "s1 s6", imp(P, f"E. s e. {B} {X}")),
        ("i1", "simpr", "", imp(Q, f"s e. {B}")),
        ("i2a", "elinel2", "", f"( s e. {B} -> s e. Fin )"),
        ("i2", "syl", "i1 i2a"),
        ("i3a", "elinel1", "", f"( s e. {B} -> s e. ~P U )"),
        ("i3b", "elpwi", "", "( s e. ~P U -> s C_ U )"),
        ("i3c", "syl", "i1 i3a"),
        ("i3", "syl", "i3c i3b"),
        ("i4a", "simp2", "", imp(P, "A. p e. U T |-n p")),
        ("i4", "adantr", "i4a", imp(Q, "A. p e. U T |-n p")),
        ("i5a", "ssralv", "", "( s C_ U -> ( A. p e. U T |-n p -> "
         "A. p e. s T |-n p ) )"),
        ("i5", "sylc", "i3 i4 i5a"),
        ("i6", "prvnledis", "", "( ( s e. Fin /\\ A. p e. s T |-n p ) -> "
         "( ( T u. s ) |-n A -> T |-n A ) )"),
        ("i7", "syl2anc", "i2 i5 i6"),
        ("j1a", "simp1", "", imp(P, "T e. V")),
        ("j1", "adantr", "j1a", imp(Q, "T e. V")),
        ("j2", "vex", "", "s e. _V"),
        ("j3", "unexg", "", "( ( T e. V /\\ s e. _V ) -> "
         "( T u. s ) e. _V )"),
        ("j4", "sylancl", "j1 j2 j3"),
        ("j5a", "simprd", "s4", imp(P, "A e. _V")),
        ("j5", "adantr", "j5a", imp(Q, "A e. _V")),
        ("j6", "prvnbr", "", "( ( ( T u. s ) e. _V /\\ A e. _V ) -> "
         f"( ( T u. s ) |-n A <-> E. r e. {BT} {XR} ) )"),
        ("j7", "syl2anc", "j4 j5 j6"),
        ("k1", "ssun2", "", "s C_ ( T u. s )"),
        ("k2", "elpw", "j2", "( s e. ~P ( T u. s ) <-> s C_ ( T u. s ) )"),
        ("k3", "mpbir", "k1 k2"),
        ("k4", "a1i", "k3", imp(Q, "s e. ~P ( T u. s )")),
        ("k5", "elind", "k4 i2", imp(Q, f"s e. {BT}")),
        ("k6", "imaeq2", "", "( r = s -> ( FNeg \" r ) = ( FNeg \" s ) )"),
        ("k7", "uneq1d", "k6", "( r = s -> ( ( FNeg \" r ) u. { A } ) = "
         "( ( FNeg \" s ) u. { A } ) )"),
        ("k8", "eleq1d", "k7", f"( r = s -> ( {XR} <-> {X} ) )"),
        ("k9", "rspcev", "k8", f"( ( s e. {BT} /\\ {X} ) -> "
         f"E. r e. {BT} {XR} )"),
        ("k10", "sylan", "k5 k9", f"( ( {Q} /\\ {X} ) -> "
         f"E. r e. {BT} {XR} )"),
        ("k11", "ex", "k10"),
        ("k12", "sylibrd", "k11 j7", imp(Q, f"( {X} -> ( T u. s ) |-n A )")),
        ("k13", "syld", "k12 i7", imp(Q, f"( {X} -> T |-n A )")),
        ("f1", "rexlimdva", "k13", imp(P, f"( E. s e. {B} {X} -> "
                                          "T |-n A )")),
        ("f2", "mpd", "s7 f1"),
    ],
    ["$d p r s $.", "$d p r s A $.", "$d p r s T $.", "$d p r s U $.",
     "$d r s V $."],
    module=LK))

# Every theory proves its axioms.
C = f"( T C_ {S0} /\\ p e. T )"
ALL.append(th(
    "prvncutax",
    "A theory proves each of its axioms, by ~ prvnax .",
    imp(f"T C_ {S0}", "A. p e. T T |-n p"),
    [
        ("a1", "simpl", "", imp(C, f"T C_ {S0}")),
        ("a2", "fvex", "", f"{S0} e. _V"),
        ("a3", "ssex", "a2", imp(f"T C_ {S0}", "T e. _V")),
        ("a4", "adantr", "a3", imp(C, "T e. _V")),
        ("a5", "simpr", "", imp(C, "p e. T")),
        ("a6", "prvnax", "", f"( ( T C_ {S0} /\\ T e. _V /\\ p e. T ) -> "
         "T |-n p )"),
        ("a7", "syl3anc", "a1 a4 a5 a6"),
        ("a8", "ralrimiva", "a7", imp(f"T C_ {S0}", "A. p e. T T |-n p")),
    ],
    ["$d p T $."], module=LK))

# Adding provable axioms does not change the theorems.
P2 = f"( A. p e. U T |-n p /\\ T C_ {S0} /\\ U e. W )"
AU = "A. p e. ( T u. U ) T |-n p"
ALL.append(th(
    "prvncutun",
    "If ` T ` proves every axiom of ` U ` , then ` ( T u. U ) ` and ` T ` "
    "prove the same formulas:  one direction is ~ prvncut , the other is "
    "monotonicity ~ prvnss .",
    imp(P2, "( ( T u. U ) |-n A <-> T |-n A )"),
    [
        ("b1", "simp2", "", imp(P2, f"T C_ {S0}")),
        ("b2a", "prvncutax", "", imp(f"T C_ {S0}", "A. p e. T T |-n p")),
        ("b2", "syl", "b1 b2a"),
        ("b3", "simp1", "", imp(P2, "A. p e. U T |-n p")),
        ("b4a", "jca", "b2 b3"),
        ("b4b", "ralunb", "", f"( {AU} <-> ( A. p e. T T |-n p /\\ "
         "A. p e. U T |-n p ) )"),
        ("b4", "sylibr", "b4a b4b"),
        ("b5a", "fvex", "", f"{S0} e. _V"),
        ("b5b", "ssex", "b5a", imp(f"T C_ {S0}", "T e. _V")),
        ("b5", "syl", "b1 b5b"),
        ("b6", "prvncut", "", f"( ( T e. _V /\\ {AU} /\\ ( T u. U ) |-n A "
         ") -> T |-n A )"),
        ("b7", "3expia", "b6"),
        ("b8", "syl2anc", "b5 b4 b7"),
        ("c1", "simp3", "", imp(P2, "U e. W")),
        ("c2", "unexg", "", "( ( T e. _V /\\ U e. W ) -> ( T u. U ) e. _V )"),
        ("c3", "syl2anc", "b5 c1 c2"),
        ("c4", "prvnss", "", "( ( T C_ ( T u. U ) /\\ ( T u. U ) e. _V /\\ "
         "T |-n A ) -> ( T u. U ) |-n A )"),
        ("c5", "3expia", "c4"),
        ("c6", "ssun1", "", "T C_ ( T u. U )"),
        ("c7", "mpan", "c6 c5"),
        ("c8", "syl", "c3 c7"),
        ("d", "impbid", "b8 c8"),
    ],
    ["$d A T U p $."], module=LK))

ALL.append(th(
    "prvncutunrz",
    "A theory ` T ` that proves the axioms of R0 has the same theorems as "
    "` ( T u. R0n ) ` , by ~ prvncutun .",
    imp(H0, f"( {TU} |-n A <-> T |-n A )"),
    [
        ("a1", "rznex", "", "R0n e. _V"),
        ("a2", "prvncutun", "", f"( ( A. p e. R0n T |-n p /\\ T C_ {S0} "
         f"/\\ R0n e. _V ) -> ( {TU} |-n A <-> T |-n A ) )"),
        ("a3", "mp3an3", "a1 a2"),
    ],
    ["$d A T p $."], module=LK))

ALL.append(th(
    "prvncutrz",
    "A theory that proves the axioms of R0 proves every theorem of R0, "
    "by ~ prvncut .",
    imp(H0, "( R0n |-n A -> T |-n A )"),
    [
        ("e1", "simpr", "", imp(H0, f"T C_ {S0}")),
        ("e2a", "fvex", "", f"{S0} e. _V"),
        ("e2", "ssex", "e2a", imp(f"T C_ {S0}", "T e. _V")),
        ("e3", "syl", "e1 e2"),
        ("e4", "simpl", "", imp(H0, "A. p e. R0n T |-n p")),
        ("e5a", "prvncut", "", "( ( T e. _V /\\ A. p e. R0n T |-n p /\\ "
         "R0n |-n A ) -> T |-n A )"),
        ("e5", "3expia", "e5a"),
        ("e6", "syl2anc", "e3 e4 e5"),
    ],
    ["$d A T p $."], module=LK))

# 2. Sigma-1 completeness.
ALL.append(th(
    "prvncutsg",
    "Sigma-1 completeness for theories that prove the axioms of R0:  such "
    "a theory proves every Sigma-1 sentence true in the standard model.  "
    "This is ~ rznsgsnt with ~ prvncutrz .",
    imp(f"( {H0} /\\ {SG0} )", f"( {W0} |=n A -> T |-n A )"),
    [
        ("f1a", "rznsgsnt", "", imp(SG0, f"( {W0} |=n A -> R0n |-n A )")),
        ("f1", "adantl", "f1a", imp(f"( {H0} /\\ {SG0} )",
                                    f"( {W0} |=n A -> R0n |-n A )")),
        ("f2a", "prvncutrz", "", imp(H0, "( R0n |-n A -> T |-n A )")),
        ("f2", "adantr", "f2a", imp(f"( {H0} /\\ {SG0} )",
                                    "( R0n |-n A -> T |-n A )")),
        ("f3", "syld", "f1 f2"),
    ],
    ["$d A T p $."]))

C3 = f"( {H0} /\\ {SG1} /\\ K e. NN0 )"
ALL.append(th(
    "prvncutsgi",
    "Sigma-1 completeness at numerals for theories that prove the axioms "
    "of R0:  if a Sigma-1 formula of level 1 without free variables holds "
    "at the numeral of ` K ` , the theory proves that instance.  This is "
    "~ rznsginst with ~ prvncutrz .",
    imp(C3, f"( {W0} |=n {INS} -> T |-n {INS} )"),
    [
        ("g1a", "rznsginst", "", f"( ( {SG1} /\\ K e. NN0 ) -> "
         f"( {W0} |=n {INS} <-> R0n |-n {INS} ) )"),
        ("g1b", "biimpd", "g1a"),
        ("g1c", "3simpc", "", imp(C3, f"( {SG1} /\\ K e. NN0 )")),
        ("g1", "syl", "g1c g1b"),
        ("g2a", "simp1", "", imp(C3, H0)),
        ("g2b", "prvncutrz", "", imp(H0, f"( R0n |-n {INS} -> "
                                         f"T |-n {INS} )")),
        ("g2", "syl", "g2a g2b"),
        ("g3", "syld", "g1 g2"),
    ],
    ["$d A K T p $."]))

# Decidability of a union of decidable sets.
DF = "A. p e. NN0 ( F ` p ) = if ( p e. T , 1 , 0 )"
CF = f"( F e. PrimRec /\\ {DF} )"
CX = f"( {CF} /\\ x e. NN0 )"


def mx(t):
    return f"( x e. NN0 |-> if ( x e. {t} , 1 , 0 ) )"


ALL.append(th(
    "godel1wdecmpt",
    "A characteristic function given by a primitive recursive ` F ` is "
    "primitive recursive as a mapping, since ` F ` is a function on "
    "` NN0 ` ( ~ primrecf ).",
    imp(CF, f"{mx('T')} e. PrimRec"),
    [
        ("m1", "primrecf", "", "( F e. PrimRec -> F : NN0 --> NN0 )"),
        ("m2", "ffn", "", "( F : NN0 --> NN0 -> F Fn NN0 )"),
        ("m3", "dffn5", "", "( F Fn NN0 <-> F = ( x e. NN0 |-> "
         "( F ` x ) ) )"),
        ("m4", "syl", "m1 m2"),
        ("m5", "sylib", "m4 m3"),
        ("m6", "adantr", "m5", imp(CF, "F = ( x e. NN0 |-> ( F ` x ) )")),
        ("n1", "simpr", "", imp(CX, "x e. NN0")),
        ("n2", "simplr", "", imp(CX, DF)),
        ("n3", "fveq2", "", "( p = x -> ( F ` p ) = ( F ` x ) )"),
        ("n4", "eleq1", "", "( p = x -> ( p e. T <-> x e. T ) )"),
        ("n5", "ifbid", "n4", "( p = x -> if ( p e. T , 1 , 0 ) = "
         "if ( x e. T , 1 , 0 ) )"),
        ("n6", "eqeq12d", "n3 n5"),
        ("n7", "rspcv", "n6", f"( x e. NN0 -> ( {DF} -> ( F ` x ) = "
         "if ( x e. T , 1 , 0 ) ) )"),
        ("n8", "sylc", "n1 n2 n7"),
        ("n9", "mpteq2dva", "n8"),
        ("n10", "eqtrd", "m6 n9"),
        ("n11", "simpl", "", imp(CF, "F e. PrimRec")),
        ("n12", "eqeltrrd", "n10 n11"),
    ],
    ["$d x p $.", "$d x F $.", "$d x T $.", "$d p F $.", "$d p T $."]))

MW = mx("( T u. U )")
MO = "( x e. NN0 |-> if ( ( x e. T \\/ x e. U ) , 1 , 0 ) )"
HU = f"( {mx('T')} e. PrimRec /\\ {mx('U')} e. PrimRec )"
IW = "if ( p e. ( T u. U ) , 1 , 0 )"
ALL.append(th(
    "godel1wdecun",
    "The union of two sets with primitive recursive characteristic "
    "functions has a primitive recursive characteristic function, by "
    "~ lsetpor .",
    imp(HU, dec("( T u. U )")),
    [
        ("u1", "lsetpor", "", imp(HU, f"{MO} e. PrimRec")),
        ("u2", "elun", "", "( x e. ( T u. U ) <-> ( x e. T \\/ x e. U ) )"),
        ("u3a", "ifbi", "", "( ( x e. ( T u. U ) <-> ( x e. T \\/ "
         "x e. U ) ) -> if ( x e. ( T u. U ) , 1 , 0 ) = "
         "if ( ( x e. T \\/ x e. U ) , 1 , 0 ) )"),
        ("u3", "ax-mp", "u2 u3a"),
        ("u4", "mpteq2i", "u3", f"{MW} = {MO}"),
        ("u5", "eleq1i", "u4", f"( {MW} e. PrimRec <-> {MO} e. PrimRec )"),
        ("u6", "sylibr", "u1 u5"),
        ("v1", "eleq1", "", "( x = p -> ( x e. ( T u. U ) <-> "
         "p e. ( T u. U ) ) )"),
        ("v2", "ifbid", "v1", f"( x = p -> if ( x e. ( T u. U ) , 1 , 0 ) "
         f"= {IW} )"),
        ("v3", "eqid", "", f"{MW} = {MW}"),
        ("v4", "1ex", ""),
        ("v5", "c0ex", ""),
        ("v6", "ifex", "v4 v5", f"{IW} e. _V"),
        ("v7", "fvmpt", "v2 v3 v6", f"( p e. NN0 -> ( {MW} ` p ) = {IW} )"),
        ("v8", "rgen", "v7"),
        ("w1", "fveq1", "", f"( t = {MW} -> ( t ` p ) = ( {MW} ` p ) )"),
        ("w2", "eqeq1d", "w1", f"( t = {MW} -> ( ( t ` p ) = {IW} <-> "
         f"( {MW} ` p ) = {IW} ) )"),
        ("w3", "ralbidv", "w2", f"( t = {MW} -> ( A. p e. NN0 ( t ` p ) = "
         f"{IW} <-> A. p e. NN0 ( {MW} ` p ) = {IW} ) )"),
        ("w4", "rspcev", "w3", f"( ( {MW} e. PrimRec /\\ A. p e. NN0 "
         f"( {MW} ` p ) = {IW} ) -> {dec('( T u. U )')} )"),
        ("w5", "mpan2", "v8 w4"),
        ("w6", "syl", "u6 w5"),
    ],
    ["$d p t x $.", "$d p t x T $.", "$d p t x U $."]))

DFT = "A. p e. NN0 ( t ` p ) = if ( p e. T , 1 , 0 )"
DFU = "A. p e. NN0 ( t ` p ) = if ( p e. U , 1 , 0 )"
ALL.append(th(
    "godel1wdec",
    "The union of two decidable sets (sets with a primitive recursive "
    "characteristic function) is decidable, by ~ godel1wdecmpt and "
    "~ godel1wdecun .",
    imp(f"( {dec('T')} /\\ {dec('U')} )", dec("( T u. U )")),
    [
        ("z1", "godel1wdecmpt", "", f"( ( t e. PrimRec /\\ {DFT} ) -> "
         f"{mx('T')} e. PrimRec )"),
        ("z2", "rexlimiva", "z1"),
        ("z3", "godel1wdecmpt", "", f"( ( t e. PrimRec /\\ {DFU} ) -> "
         f"{mx('U')} e. PrimRec )"),
        ("z4", "rexlimiva", "z3"),
        ("z5", "anim12i", "z2 z4"),
        ("z6", "godel1wdecun", "", imp(HU, dec("( T u. U )"))),
        ("z7", "syl", "z5 z6"),
    ],
    ["$d p t x $.", "$d p t x T $.", "$d p t x U $."]))

ALL.append(th(
    "godel1wdecrz",
    "If a theory ` T ` is decidable, so is ` ( T u. R0n ) ` , by "
    "~ godel1wdec and ~ rzndecex .",
    imp(dec("T"), dec(TU)),
    [
        ("a1", "rzndecex", "", dec("R0n")),
        ("a2", "godel1wdec", "", imp(f"( {dec('T')} /\\ {dec('R0n')} )",
                                     dec(TU))),
        ("a3", "mpan2", "a1 a2"),
    ],
    ["$d p t T $."]))

SGA = "( 0 Sigma1n a /\\ ( FSh ` a ) = a )"
HW = f"( A. p e. R0n T |-n p /\\ T C_ {S0} /\\ {snd('T')} )"
HTU = f"( R0n C_ {TU} /\\ {TU} C_ {S0} /\\ {snd(TU)} )"
ALL.append(th(
    "godel1whyp",
    "A theory ` T ` that proves the axioms of R0 and is sound on Sigma-1 "
    "sentences gives a theory ` ( T u. R0n ) ` that contains them and is "
    "sound on Sigma-1 sentences, since both prove the same formulas "
    "( ~ prvncutunrz ).",
    imp(HW, HTU),
    [
        ("h1a", "ssun2", "", f"R0n C_ {TU}"),
        ("h1", "a1i", "h1a", imp(HW, f"R0n C_ {TU}")),
        ("h2a", "simp2", "", imp(HW, f"T C_ {S0}")),
        ("h2b", "rznss", "", f"R0n C_ {S0}"),
        ("h2c", "a1i", "h2b", imp(HW, f"R0n C_ {S0}")),
        ("h2", "unssd", "h2a h2c"),
        ("k1", "prvncutunrz", "", imp(H0, f"( {TU} |-n a <-> T |-n a )")),
        ("k2", "anbi2d", "k1", imp(H0, f"( ( {SGA} /\\ {TU} |-n a ) <-> "
                                       f"( {SGA} /\\ T |-n a ) )")),
        ("k3", "imbi1d", "k2", imp(H0, f"( ( ( {SGA} /\\ {TU} |-n a ) -> "
                                       f"{W0} |=n a ) <-> ( ( {SGA} /\\ "
                                       f"T |-n a ) -> {W0} |=n a ) )")),
        ("k4", "albidv", "k3", imp(H0, f"( {snd(TU)} <-> {snd('T')} )")),
        ("k5", "3simpa", "", imp(HW, H0)),
        ("k6", "syl", "k5 k4"),
        ("k7", "simp3", "", imp(HW, snd("T"))),
        ("h3", "mpbird", "k7 k6"),
        ("h4", "3jca", "h1 h2 h3"),
    ],
    ["$d a p T $."]))

ALL.append(th(
    "godel1winc",
    "A theory ` T ` that proves the axioms of R0 is incomplete exactly when "
    "` ( T u. R0n ) ` is, by ~ prvncutunrz .",
    imp(H0, f"( {inc(TU)} <-> {inc('T')} )"),
    [
        ("a1", "prvncutunrz", "", imp(H0, f"( {TU} |-n g <-> T |-n g )")),
        ("a2", "notbid", "a1"),
        ("a3", "prvncutunrz", "", imp(H0, f"( {TU} |-n ( FNeg ` g ) <-> "
                                          "T |-n ( FNeg ` g ) )")),
        ("a4", "notbid", "a3"),
        ("a5", "anbi12d", "a2 a4"),
        ("a6", "rexbidv", "a5", imp(H0, f"( {inc(TU)} <-> {inc('T')} )")),
    ],
    ["$d g p T $."]))

ALL.append(th(
    "godel1w",
    "Goedel's first incompleteness theorem:  a theory ` T ` (a set of codes "
    "of formulas) that proves the axioms ` R0n ` of Cobham's theory R0, is "
    "Sigma-1 sound for the standard model and is decidable (has a primitive "
    "recursive characteristic function) is incomplete:  some sentence "
    "` g ` is neither provable nor refutable in ` T ` .  This is ~ godel1 "
    "applied to ` ( T u. R0n ) ` , which contains R0, is sound "
    "( ~ godel1whyp ) and decidable ( ~ godel1wdecrz ) and is incomplete "
    "exactly when ` T ` is ( ~ godel1winc ).  The Lean theorem assumes a "
    "Delta-1 definable theory and soundness on Sigma-1 sentences in the "
    "sense of the hierarchy of Foundation; here decidability is a "
    "primitive recursive characteristic function and soundness is stated "
    "for the codes ` 0 Sigma1n a ` .",
    imp(f"( {HW} /\\ {dec('T')} )", inc("T")),
    [
        ("a1", "godel1whyp", "", imp(HW, HTU)),
        ("a2", "godel1wdecrz", "", imp(dec("T"), dec(TU))),
        ("a3", "anim12i", "a1 a2"),
        ("a4", "godel1", "", imp(f"( {HTU} /\\ {dec(TU)} )", inc(TU))),
        ("a5", "syl", "a3 a4"),
        ("a6", "3simpa", "", imp(HW, H0)),
        ("a7", "godel1winc", "", imp(H0, f"( {inc(TU)} <-> {inc('T')} )")),
        ("a8", "syl", "a6 a7"),
        ("a9", "adantr", "a8", imp(f"( {HW} /\\ {dec('T')} )",
                                   f"( {inc(TU)} <-> {inc('T')} )")),
        ("a10", "mpbid", "a5 a9"),
    ],
    ["$d a g p t T $."], lean="incomplete"))

C4 = f"( {HW} /\\ {SG1} /\\ K e. NN0 )"
ALL.append(th(
    "godel1winst",
    "For a Sigma-1 formula ` A ` of level 1 without free variables and a "
    "theory ` T ` that proves the axioms of R0 and is sound for Sigma-1 "
    "sentences, ` T ` proves the instance of ` A ` at the numeral of ` K ` "
    "exactly when ` A ` holds in the standard model with ` K ` for its "
    "bound variable.  This is ~ gincinst for ` ( T u. R0n ) ` with "
    "~ godel1whyp and ~ prvncutunrz .",
    imp(C4, f"( T |-n {INS} <-> {SAT} )"),
    [
        ("a1", "gincinst", "", imp(f"( {HTU} /\\ {SG1} /\\ K e. NN0 )",
                                   f"( {TU} |-n {INS} <-> {SAT} )")),
        ("a2", "godel1whyp", "", imp(HW, HTU)),
        ("a3", "syl3an1", "a2 a1"),
        ("a4", "prvncutunrz", "", imp(H0, f"( {TU} |-n {INS} <-> "
                                          f"T |-n {INS} )")),
        ("a5", "3simpa", "", imp(HW, H0)),
        ("a6", "simp1", "", imp(C4, HW)),
        ("a7", "syl", "a6 a5"),
        ("a8", "syl", "a7 a4"),
        ("a9", "bitr3d", "a8 a3"),
    ],
    ["$d a p A K T $."]))

# 4. The true-but-unprovable form.
TRU = f"A. p e. T {W0} |=n p"
HV = f"( A. p e. R0n T |-n p /\\ T C_ {S0} /\\ {TRU} )"
HVU = f"( R0n C_ {TU} /\\ {TU} C_ {S0} /\\ A. p e. {TU} {W0} |=n p )"


def eg(t):
    return f"E. g e. Sentn ( {W0} |=n g /\\ -. {t} |-n g )"


ALL.append(th(
    "godel1wtrue",
    "A true theory that proves the axioms ` R0n ` of R0 and is decidable "
    "(has a primitive recursive characteristic function) does not prove "
    "some true sentence.  This is ~ godel1true applied to "
    "` ( T u. R0n ) ` , which is true by ~ rznmstd , decidable by "
    "~ godel1wdecrz and has the same theorems as ` T ` by ~ prvncutunrz .  "
    "The Lean theorem exists__true__but__unprovable__sentence__of__RE__of"
    "__sigma1sound assumes only soundness on Sigma-1 sentences.",
    imp(f"( {HV} /\\ {dec('T')} )", eg("T")),
    [
        ("h1a", "ssun2", "", f"R0n C_ {TU}"),
        ("h1", "a1i", "h1a", imp(HV, f"R0n C_ {TU}")),
        ("h2a", "simp2", "", imp(HV, f"T C_ {S0}")),
        ("h2b", "rznss", "", f"R0n C_ {S0}"),
        ("h2c", "a1i", "h2b", imp(HV, f"R0n C_ {S0}")),
        ("h2", "unssd", "h2a h2c"),
        ("h3a", "simp3", "", imp(HV, TRU)),
        ("h3b", "rznmstd", "", f"A. p e. R0n {W0} |=n p"),
        ("h3c", "a1i", "h3b", imp(HV, f"A. p e. R0n {W0} |=n p")),
        ("h3d", "jca", "h3a h3c"),
        ("h3e", "ralunb", "", f"( A. p e. {TU} {W0} |=n p <-> ( {TRU} /\\ "
         f"A. p e. R0n {W0} |=n p ) )"),
        ("h3", "sylibr", "h3d h3e"),
        ("h4", "3jca", "h1 h2 h3"),
        ("a2", "godel1wdecrz", "", imp(dec("T"), dec(TU))),
        ("a3", "anim12i", "h4 a2"),
        ("a4", "godel1true", "", imp(f"( {HVU} /\\ {dec(TU)} )", eg(TU))),
        ("a5", "syl", "a3 a4"),
        ("b1", "prvncutunrz", "", imp(H0, f"( {TU} |-n g <-> T |-n g )")),
        ("b2", "notbid", "b1"),
        ("b3", "anbi2d", "b2", imp(H0, f"( ( {W0} |=n g /\\ -. {TU} |-n g "
                                       f") <-> ( {W0} |=n g /\\ -. T |-n g "
                                       ") )")),
        ("b4", "rexbidv", "b3", imp(H0, f"( {eg(TU)} <-> {eg('T')} )")),
        ("b5", "3simpa", "", imp(HV, H0)),
        ("b6", "syl", "b5 b4"),
        ("b7", "adantr", "b6", imp(f"( {HV} /\\ {dec('T')} )",
                                   f"( {eg(TU)} <-> {eg('T')} )")),
        ("b8", "mpbid", "a5 b7"),
    ],
    ["$d g p t T $."]))
