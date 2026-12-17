"""Ordinal addition: bounded-quantifier forms and limits, from Mathlib."""
AUTHOR = "opus"
ARI = "Mathlib.SetTheory.Ordinal.Arithmetic"

P0 = "( A e. On /\\ B e. On /\\ C e. On )"
P = f"( {P0} /\\ (/) e. C )"
BC = "( B +o C )"
BX = "( B +o x )"
G = f"E. x e. C A C_ {BX}"
Q = f"( {P} /\\ A e. {BC} )"
P1 = f"( {P} /\\ A e. B )"
N = f"( {Q} /\\ -. A e. B )"
R = f"( {N} /\\ ( x e. On /\\ {BX} = A ) )"

oaelrex = dict(
    label="oaelrex", lean="Ordinal.lt__add__iff", module=ARI,
    text="An ordinal is less than a sum with a nonzero right summand iff it "
    "is at most the sum with some smaller right summand.  Compare "
    "~ oaordi and ~ oawordex .",
    hyps=[],
    concl=f"|- ( {P} -> ( A e. {BC} <-> {G} ) )",
    steps=[
        ("b1", "simpl3", "", f"|- ( {P} -> C e. On )"),
        ("b2", "simpl2", "", f"|- ( {P} -> B e. On )"),
        ("b3", "simpl1", "", f"|- ( {P} -> A e. On )"),
        ("b4", "oaordi", "", "|- ( ( C e. On /\\ B e. On ) -> "
         f"( x e. C -> {BX} e. {BC} ) )"),
        ("b5", "syl2anc", "b1 b2 b4"),
        ("b7", "oacl", "", f"|- ( ( B e. On /\\ C e. On ) -> {BC} e. On )"),
        ("b8", "syl2anc", "b2 b1 b7"),
        ("b9", "ontr2", "", f"|- ( ( A e. On /\\ {BC} e. On ) -> "
         f"( ( A C_ {BX} /\\ {BX} e. {BC} ) -> A e. {BC} ) )"),
        ("b10", "syl2anc", "b3 b8 b9"),
        ("b11", "expcomd", "b10"),
        ("b12", "syld", "b5 b11"),
        ("b13", "rexlimdv", "b12"),
        ("c5", "simplr", "", f"|- ( {P1} -> (/) e. C )"),
        ("c6", "onelss", "", "|- ( B e. On -> ( A e. B -> A C_ B ) )"),
        ("c7", "syl", "b2 c6"),
        ("c9", "imp", "c7"),
        ("c10", "oa0", "", "|- ( B e. On -> ( B +o (/) ) = B )"),
        ("c11", "syl", "b2 c10"),
        ("c12", "adantr", "c11", f"|- ( {P1} -> ( B +o (/) ) = B )"),
        ("c13", "sseqtrrd", "c9 c12"),
        ("c14", "oveq2", "", f"|- ( x = (/) -> {BX} = ( B +o (/) ) )"),
        ("c15", "sseq2d", "c14", f"|- ( x = (/) -> ( A C_ {BX} <-> "
         "A C_ ( B +o (/) ) ) )"),
        ("c16", "rspcev", "c15", "|- ( ( (/) e. C /\\ A C_ ( B +o (/) ) ) "
         f"-> {G} )"),
        ("c17", "syl2anc", "c5 c13 c16"),
        ("c19", "adantlr", "c17", f"|- ( ( {Q} /\\ A e. B ) -> {G} )"),
        ("d5", "oawordex", "", "|- ( ( B e. On /\\ A e. On ) -> "
         f"( B C_ A <-> E. x e. On {BX} = A ) )"),
        ("d6", "syl2anc", "b2 b3 d5"),
        ("d1", "ontri1", "", "|- ( ( B e. On /\\ A e. On ) -> "
         "( B C_ A <-> -. A e. B ) )"),
        ("d2", "syl2anc", "b2 b3 d1"),
        ("d3", "bitr3d", "d2 d6"),
        ("d4", "biimpd", "d3"),
        ("d7a", "imp", "d4"),
        ("d7", "adantlr", "d7a", f"|- ( {N} -> E. x e. On {BX} = A )"),
        ("e1", "simprr", "", f"|- ( {R} -> {BX} = A )"),
        ("e3", "simpllr", "", f"|- ( {R} -> A e. {BC} )"),
        ("e4", "eqeltrd", "e1 e3"),
        ("e5", "simprl", "", f"|- ( {R} -> x e. On )"),
        ("e6", "ad3antrrr", "b1", f"|- ( {R} -> C e. On )"),
        ("e7", "ad3antrrr", "b2", f"|- ( {R} -> B e. On )"),
        ("e8", "oaord", "", "|- ( ( x e. On /\\ C e. On /\\ B e. On ) -> "
         f"( x e. C <-> {BX} e. {BC} ) )"),
        ("e9", "syl3anc", "e5 e6 e7 e8"),
        ("e10", "mpbird", "e4 e9"),
        ("e11", "eqimsscd", "e1"),
        ("e12", "reximssdv", "d7 e10 e11"),
        ("f9", "pm2.61dan", "c19 e12"),
        ("f10", "ex", "f9"),
        ("qed", "impbid", "f10 b13"),
    ],
    dvlines=["$d x A $.", "$d x B $.", "$d x C $."],
)

P2 = f"( {P0} /\\ (/) e. B )"
AB = "( A +o B )"
AX = "( A +o x )"
P2X = f"( {P2} /\\ x e. B )"
oassral = dict(
    label="oassral", lean="Ordinal.add__le__iff", module=ARI,
    text="A sum with a nonzero right summand is at most an ordinal iff the "
    "sum with every smaller right summand is less than it.  Compare "
    "~ oaelrex .",
    hyps=[],
    concl=f"|- ( {P2} -> ( {AB} C_ C <-> A. x e. B {AX} e. C ) )",
    steps=[
        ("s1", "simpl1", "", f"|- ( {P2} -> A e. On )"),
        ("s2", "simpl2", "", f"|- ( {P2} -> B e. On )"),
        ("s3", "simpl3", "", f"|- ( {P2} -> C e. On )"),
        ("s4", "simpr", "", f"|- ( {P2} -> (/) e. B )"),
        ("s5", "3jca", "s3 s1 s2"),
        ("s6", "jca", "s5 s4"),
        ("s7", "oaelrex", "", "|- ( ( ( C e. On /\\ A e. On /\\ B e. On ) "
         f"/\\ (/) e. B ) -> ( C e. {AB} <-> E. x e. B C C_ {AX} ) )"),
        ("s8", "syl", "s6 s7"),
        ("s9", "notbid", "s8"),
        ("s10a", "oacl", "", f"|- ( ( A e. On /\\ B e. On ) -> {AB} e. On )"),
        ("s10", "syl2anc", "s1 s2 s10a"),
        ("s11", "ontri1", "", f"|- ( ( {AB} e. On /\\ C e. On ) -> "
         f"( {AB} C_ C <-> -. C e. {AB} ) )"),
        ("s12", "syl2anc", "s10 s3 s11"),
        ("s13", "bitrd", "s12 s9"),
        ("s14", "ralnex", "", f"|- ( A. x e. B -. C C_ {AX} <-> "
         f"-. E. x e. B C C_ {AX} )"),
        ("s15", "bitr4di", "s13 s14"),
        ("t1", "adantr", "s2", f"|- ( {P2X} -> B e. On )"),
        ("t2", "simpr", "", f"|- ( {P2X} -> x e. B )"),
        ("t3a", "onelon", "", "|- ( ( B e. On /\\ x e. B ) -> x e. On )"),
        ("t3", "syl2anc", "t1 t2 t3a"),
        ("t4", "adantr", "s1", f"|- ( {P2X} -> A e. On )"),
        ("t5", "oacl", "", f"|- ( ( A e. On /\\ x e. On ) -> {AX} e. On )"),
        ("t6", "syl2anc", "t4 t3 t5"),
        ("t7", "adantr", "s3", f"|- ( {P2X} -> C e. On )"),
        ("t8", "ontri1", "", f"|- ( ( C e. On /\\ {AX} e. On ) -> "
         f"( C C_ {AX} <-> -. {AX} e. C ) )"),
        ("t9", "syl2anc", "t7 t6 t8"),
        ("t10", "con2bid", "t9"),
        ("t12", "ralbidva", "t10"),
        ("qed", "bitr4d", "s15 t12"),
    ],
    dvlines=["$d x A $.", "$d x B $.", "$d x C $."],
)

PH = "( A e. On /\\ B e. On )"
LAB = f"Lim {AB}"
GG = "( Lim B \\/ ( B = (/) /\\ Lim A ) )"
K = f"( {PH} /\\ {LAB} )"
K0 = f"( {K} /\\ B = (/) )"
SX = "( ( A e. On /\\ x e. On ) /\\ B = suc x )"
EX = "E. x e. On B = suc x"
VL = "( B e. _V /\\ Lim B )"
oalimb = dict(
    label="oalimb", lean="Ordinal.isSuccLimit__add__iff", module=ARI,
    text="An ordinal sum is a limit ordinal iff the right summand is a limit "
    "ordinal, or it is zero and the left summand is a limit ordinal.  "
    "Compare ~ oalimcl .",
    hyps=[],
    concl=f"|- ( {PH} -> ( {LAB} <-> {GG} ) )",
    steps=[
        ("a1", "oveq2", "", f"|- ( B = (/) -> {AB} = ( A +o (/) ) )"),
        ("a2", "oa0", "", "|- ( A e. On -> ( A +o (/) ) = A )"),
        ("a3", "sylan9eqr", "a1 a2"),
        ("a4", "limeq", "", f"|- ( {AB} = A -> ( {LAB} <-> Lim A ) )"),
        ("a5", "syl", "a3 a4"),
        ("p1", "simplll", "", f"|- ( {K0} -> A e. On )"),
        ("p2", "simpr", "", f"|- ( {K0} -> B = (/) )"),
        ("p3", "syl2anc", "p1 p2 a5"),
        ("p4", "simplr", "", f"|- ( {K0} -> {LAB} )"),
        ("p5", "mpbid", "p4 p3"),
        ("p6", "jca", "p2 p5"),
        ("p7", "olcd", "p6", f"|- ( {K0} -> {GG} )"),
        ("p8", "ex", "p7"),
        ("q1", "oveq2", "", f"|- ( B = suc x -> {AB} = ( A +o suc x ) )"),
        ("q2", "oasuc", "", "|- ( ( A e. On /\\ x e. On ) -> "
         "( A +o suc x ) = suc ( A +o x ) )"),
        ("q3", "sylan9eqr", "q1 q2"),
        ("q4", "limeq", "", f"|- ( {AB} = suc {AX} -> "
         f"( {LAB} <-> Lim suc {AX} ) )"),
        ("q5", "syl", "q3 q4"),
        ("q6", "ovex", "", f"|- {AX} e. _V"),
        ("q7a", "nlimsucg", "", f"|- ( {AX} e. _V -> -. Lim suc {AX} )"),
        ("q7", "ax-mp", "q6 q7a"),
        ("q8", "mtbiri", "q7 q5"),
        ("q9", "exp31", "q8"),
        ("q10", "rexlimdv", "q9"),
        ("q11", "con2d", "q10"),
        ("q12", "imp", "q11"),
        ("q13", "adantlr", "q12", f"|- ( {K} -> -. {EX} )"),
        ("q14", "pm2.21d", "q13", f"|- ( {K} -> ( {EX} -> {GG} ) )"),
        ("r1", "simpr", "", f"|- ( {VL} -> Lim B )"),
        ("r2", "orcd", "r1", f"|- ( {VL} -> {GG} )"),
        ("r3", "a1i", "r2", f"|- ( {K} -> ( {VL} -> {GG} ) )"),
        ("s1", "onzsl", "", f"|- ( B e. On <-> ( B = (/) \\/ {EX} \\/ {VL} ) )"),
        ("s2", "biimpi", "s1"),
        ("s3", "simplr", "", f"|- ( {K} -> B e. On )"),
        ("s4", "syl", "s3 s2"),
        ("s5", "3jaod", "p8 q14 r3"),
        ("s6", "mpd", "s4 s5"),
        ("s7", "ex", "s6"),
        ("u1", "oalimcl", "", "|- ( ( A e. On /\\ ( B e. On /\\ Lim B ) ) "
         f"-> {LAB} )"),
        ("u2", "anassrs", "u1"),
        ("u3", "ex", "u2"),
        ("u4", "biimprd", "a5"),
        ("u5", "expimpd", "u4"),
        ("u6", "adantr", "u5", f"|- ( {PH} -> ( ( B = (/) /\\ Lim A ) -> "
         f"{LAB} ) )"),
        ("u7", "jaod", "u3 u6"),
        ("qed", "impbid", "s7 u7"),
    ],
    dvlines=["$d x A $.", "$d x B $."],
)

ALL = [oaelrex, oassral, oalimb]
