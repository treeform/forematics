"""Ordinal exponentiation and addition facts, from Mathlib.SetTheory."""
AUTHOR = "opus"
EXP = "Mathlib.SetTheory.Ordinal.Exponential"
ARI = "Mathlib.SetTheory.Ordinal.Arithmetic"
SUCC = "Mathlib.Order.SuccPred.Basic"
PH = "( A e. On /\\ B e. On )"
X = "( A ^o B )"


FIX = {"ondif2": ("|- ( A e. ( On \\ 2o ) <-> ( A e. On /\\ 1o e. A ) )",)}


def T(label, lean, module, text, concl, steps, dvlines=()):
    """Packs one theorem; refs to set.mm labels without hyps become steps."""
    out, names = [], set()
    for s in steps:
        for r in s[2].split():
            if r not in names:
                out.append((r, r, "", *FIX.get(r, ())))
                names.add(r)
        out.append(s)
        names.add(s[0])
    steps = out
    return dict(label=label, lean=lean, module=module, text=text, hyps=[],
                concl=concl, steps=steps, dvlines=list(dvlines))


ss1o = T(
    "ss1o", "Order.le__succ__bot__iff", SUCC,
    "A class is a subclass of ordinal one iff it is zero or one.  "
    "Compare ~ sssn and ~ el1o .",
    "|- ( A C_ 1o <-> ( A = (/) \\/ A = 1o ) )",
    [
        ("a", "df1o2", ""),
        ("b", "sseq2i", "a", "|- ( A C_ 1o <-> A C_ { (/) } )"),
        ("c", "sssn", "", "|- ( A C_ { (/) } <-> "
         "( A = (/) \\/ A = { (/) } ) )"),
        ("d", "eqeq2i", "a", "|- ( A = 1o <-> A = { (/) } )"),
        ("e", "orbi2i", "d", "|- ( ( A = (/) \\/ A = 1o ) <-> "
         "( A = (/) \\/ A = { (/) } ) )"),
        ("f", "bitri", "b c"),
        ("qed", "bitr4i", "f e"),
    ],
)

oe0mss = T(
    "oe0mss", "Ordinal.zero__opow__le", EXP,
    "Ordinal exponentiation with zero base is at most one.  Compare "
    "~ oe0m .",
    "|- ( A e. On -> ( (/) ^o A ) C_ 1o )",
    [
        ("a", "oe0m", "", "|- ( A e. On -> ( (/) ^o A ) = ( 1o \\ A ) )"),
        ("b", "difss", "", "|- ( 1o \\ A ) C_ 1o"),
        ("qed", "eqsstrdi", "a b"),
    ],
)

oess1o = T(
    "oess1o", "Ordinal.opow__le__one", EXP,
    "An ordinal power with base at most one is at most one.  Compare "
    "~ oe0mss and ~ oe1m .",
    f"|- ( B e. On -> ( A C_ 1o -> {X} C_ 1o ) )",
    [
        ("u1", "oveq1", "", f"|- ( A = (/) -> {X} = ( (/) ^o B ) )"),
        ("u3", "sseq1d", "u1", f"|- ( A = (/) -> ( {X} C_ 1o <-> "
         "( (/) ^o B ) C_ 1o ) )"),
        ("u4", "biimprcd", "u3"),
        ("u2", "oe0mss", "", "|- ( B e. On -> ( (/) ^o B ) C_ 1o )"),
        ("u5", "syl", "u2 u4"),
        ("v1", "oveq1", "", f"|- ( A = 1o -> {X} = ( 1o ^o B ) )"),
        ("v3", "sseq1d", "v1", f"|- ( A = 1o -> ( {X} C_ 1o <-> "
         "( 1o ^o B ) C_ 1o ) )"),
        ("v4", "biimprcd", "v3"),
        ("v2", "oe1m", "", "|- ( B e. On -> ( 1o ^o B ) = 1o )"),
        ("v2b", "eqimssd", "v2"),
        ("v5", "syl", "v2b v4"),
        ("w", "jaod", "u5 v5"),
        ("x0", "ss1o", "", "|- ( A C_ 1o <-> ( A = (/) \\/ A = 1o ) )"),
        ("x", "biimpi", "x0"),
        ("qed", "syl5", "x w"),
    ],
)

C1 = "( 1o e. A /\\ B =/= (/) )"
P1 = f"( {PH} /\\ {C1} )"
oe1elb = T(
    "oe1elb", "Ordinal.one__lt__opow", EXP,
    "An ordinal power is greater than one iff the base is greater than "
    "one and the exponent is nonzero.  Compare ~ oeordi and ~ oess1o .",
    f"|- ( {PH} -> ( 1o e. {X} <-> {C1} ) )",
    [
        ("p1", "ontri1", "", "|- ( ( A e. On /\\ 1o e. On ) -> "
         "( A C_ 1o <-> -. 1o e. A ) )"),
        ("p1b", "mpan2", "1on p1"),
        ("p1c", "adantr", "p1b", f"|- ( {PH} -> ( A C_ 1o <-> "
         "-. 1o e. A ) )"),
        ("p2", "ontri1", "", f"|- ( ( {X} e. On /\\ 1o e. On ) -> "
         f"( {X} C_ 1o <-> -. 1o e. {X} ) )"),
        ("p2b", "mpan2", "1on p2"),
        ("p2c", "oecl", "", f"|- ( {PH} -> {X} e. On )"),
        ("p2d", "syl", "p2c p2b"),
        ("p3", "oess1o", "", f"|- ( B e. On -> ( A C_ 1o -> "
         f"{X} C_ 1o ) )"),
        ("p3b", "adantl", "p3", f"|- ( {PH} -> ( A C_ 1o -> "
         f"{X} C_ 1o ) )"),
        ("p4", "sylibd", "p3b p2d"),
        ("p5", "sylbird", "p1c p4"),
        ("p6", "con4d", "p5"),
        ("q1", "oveq2", "", f"|- ( B = (/) -> {X} = ( A ^o (/) ) )"),
        ("q2", "oe0", "", "|- ( A e. On -> ( A ^o (/) ) = 1o )"),
        ("q3", "sylan9eqr", "q1 q2"),
        ("q4", "eleq2d", "q3", f"|- ( ( A e. On /\\ B = (/) ) -> "
         f"( 1o e. {X} <-> 1o e. 1o ) )"),
        ("q5", "onirri", "1on", "|- -. 1o e. 1o"),
        ("q6", "mtbiri", "q5 q4"),
        ("q7", "ex", "q6"),
        ("q8", "necon2ad", "q7"),
        ("q9", "adantr", "q8", f"|- ( {PH} -> ( 1o e. {X} -> "
         "B =/= (/) ) )"),
        ("fw", "jcad", "p6 q9"),
        ("r1", "simplr", "", f"|- ( {P1} -> B e. On )"),
        ("r1a", "simpll", "", f"|- ( {P1} -> A e. On )"),
        ("r1b", "simprl", "", f"|- ( {P1} -> 1o e. A )"),
        ("r2", "sylanbrc", "r1a r1b ondif2"),
        ("r3a", "on0eln0", "", "|- ( B e. On -> ( (/) e. B <-> "
         "B =/= (/) ) )"),
        ("r3b", "syl", "r1 r3a"),
        ("r3c", "simprr", "", f"|- ( {P1} -> B =/= (/) )"),
        ("r3", "mpbird", "r3c r3b"),
        ("r4a", "oeordi", "", "|- ( ( B e. On /\\ A e. ( On \\ 2o ) ) -> "
         f"( (/) e. B -> ( A ^o (/) ) e. {X} ) )"),
        ("r4b", "syl2anc", "r1 r2 r4a"),
        ("r4", "mpd", "r3 r4b"),
        ("r5a", "oe0", "", "|- ( A e. On -> ( A ^o (/) ) = 1o )"),
        ("r5", "syl", "r1a r5a"),
        ("r6", "eqeltrrd", "r5 r4"),
        ("r7", "ex", "r6"),
        ("qed", "impbid", "fw r7"),
    ],
)

Z1 = f"( {PH} /\\ A = (/) )"
Z2 = f"( {PH} /\\ A =/= (/) )"
C0 = "( A = (/) /\\ B =/= (/) )"
oe00 = T(
    "oe00", "Ordinal.opow__eq__zero", EXP,
    "An ordinal power is zero iff the base is zero and the exponent is "
    "nonzero.  Compare ~ oa00 , ~ om00 and ~ oe0m1 .",
    f"|- ( {PH} -> ( {X} = (/) <-> {C0} ) )",
    [
        ("a1", "simpr", "", f"|- ( {Z1} -> A = (/) )"),
        ("a2", "oveq1d", "a1", f"|- ( {Z1} -> {X} = ( (/) ^o B ) )"),
        ("a3", "eqeq1d", "a2", f"|- ( {Z1} -> ( {X} = (/) <-> "
         "( (/) ^o B ) = (/) ) )"),
        ("a4a", "oe0m1", "", "|- ( B e. On -> ( (/) e. B <-> "
         "( (/) ^o B ) = (/) ) )"),
        ("a4b", "on0eln0", "", "|- ( B e. On -> ( (/) e. B <-> "
         "B =/= (/) ) )"),
        ("a4c", "bitr3d", "a4a a4b"),
        ("a4d", "simplr", "", f"|- ( {Z1} -> B e. On )"),
        ("a4", "syl", "a4d a4c"),
        ("a5", "bitrd", "a3 a4"),
        ("a6", "biantrurd", "a1", f"|- ( {Z1} -> ( B =/= (/) <-> "
         f"{C0} ) )"),
        ("a7", "bitrd", "a5 a6"),
        ("b1a", "simpll", "", f"|- ( {Z2} -> A e. On )"),
        ("b1b", "on0eln0", "", "|- ( A e. On -> ( (/) e. A <-> "
         "A =/= (/) ) )"),
        ("b1c", "syl", "b1a b1b"),
        ("b1d", "simpr", "", f"|- ( {Z2} -> A =/= (/) )"),
        ("b1", "mpbird", "b1d b1c"),
        ("b2a", "simpl", "", f"|- ( {Z2} -> {PH} )"),
        ("b2b", "oen0", "", f"|- ( ( {PH} /\\ (/) e. A ) -> "
         f"(/) e. {X} )"),
        ("b2", "syl2anc", "b2a b1 b2b"),
        ("b3a", "ne0i", "", f"|- ( (/) e. {X} -> {X} =/= (/) )"),
        ("b3b", "syl", "b2 b3a"),
        ("b3", "neneqd", "b3b"),
        ("b4a", "neneqd", "b1d"),
        ("b4", "intnanrd", "b4a", f"|- ( {Z2} -> -. {C0} )"),
        ("b5", "2falsed", "b3 b4"),
        ("qed", "pm2.61dane", "a7 b5"),
    ],
)

E1 = f"( {PH} /\\ {X} = 1o )"
E3 = f"( {E1} /\\ B = (/) )"
E4 = f"( {E1} /\\ B =/= (/) )"
D1 = "( A = 1o \\/ B = (/) )"
oeeq1b = T(
    "oeeq1b", "Ordinal.opow__eq__one__iff", EXP,
    "An ordinal power is one iff the base is one or the exponent is "
    "zero.  Compare ~ oe1m , ~ oe0 and ~ oe1elb .",
    f"|- ( {PH} -> ( {X} = 1o <-> {D1} ) )",
    [
        ("c1a", "simpr", "", f"|- ( {E1} -> {X} = 1o )"),
        ("c1b", "eleq2d", "c1a", f"|- ( {E1} -> ( 1o e. {X} <-> "
         "1o e. 1o ) )"),
        ("c1c", "onirri", "1on", "|- -. 1o e. 1o"),
        ("c1", "mtbiri", "c1c c1b"),
        ("c2a", "oe1elb", "", f"|- ( {PH} -> ( 1o e. {X} <-> {C1} ) )"),
        ("c2b", "adantr", "c2a", f"|- ( {E1} -> ( 1o e. {X} <-> "
         f"{C1} ) )"),
        ("c2", "mtbid", "c1 c2b"),
        ("c3a", "neeq1d", "c1a", f"|- ( {E1} -> ( {X} =/= (/) <-> "
         "1o =/= (/) ) )"),
        ("c3b", "mpbiri", "1n0 c3a"),
        ("c3c", "neneqd", "c3b"),
        ("c3d", "oe00", "", f"|- ( {PH} -> ( {X} = (/) <-> {C0} ) )"),
        ("c3e", "adantr", "c3d", f"|- ( {E1} -> ( {X} = (/) <-> "
         f"{C0} ) )"),
        ("c3", "mtbid", "c3c c3e"),
        ("d1", "simpr", "", f"|- ( {E3} -> B = (/) )"),
        ("d2", "olcd", "d1", f"|- ( {E3} -> {D1} )"),
        ("e1", "simpr", "", f"|- ( {E4} -> B =/= (/) )"),
        ("e2", "idd", "", f"|- ( {E4} -> ( 1o e. A -> 1o e. A ) )"),
        ("e3", "jctird", "e2 e1"),
        ("e4", "adantr", "c2", f"|- ( {E4} -> -. {C1} )"),
        ("e5", "mtod", "e4 e3"),
        ("f2", "idd", "", f"|- ( {E4} -> ( A = (/) -> A = (/) ) )"),
        ("f3", "jctird", "f2 e1"),
        ("f4", "adantr", "c3", f"|- ( {E4} -> -. {C0} )"),
        ("f5", "mtod", "f4 f3"),
        ("g1", "ontri1", "", "|- ( ( A e. On /\\ 1o e. On ) -> "
         "( A C_ 1o <-> -. 1o e. A ) )"),
        ("g1b", "mpan2", "1on g1"),
        ("g2", "simplll", "", f"|- ( {E4} -> A e. On )"),
        ("g3", "syl", "g2 g1b"),
        ("g4", "mpbird", "e5 g3"),
        ("g5", "ss1o", "", "|- ( A C_ 1o <-> ( A = (/) \\/ A = 1o ) )"),
        ("g6", "sylib", "g4 g5"),
        ("g7", "ord", "g6"),
        ("g8", "mpd", "f5 g7"),
        ("g9", "orcd", "g8", f"|- ( {E4} -> {D1} )"),
        ("h", "pm2.61dane", "d2 g9"),
        ("h2", "ex", "h"),
        ("f1a", "oveq1", "", f"|- ( A = 1o -> {X} = ( 1o ^o B ) )"),
        ("f1b", "oe1m", "", "|- ( B e. On -> ( 1o ^o B ) = 1o )"),
        ("f1c", "sylan9eqr", "f1a f1b"),
        ("f1d", "ex", "f1c"),
        ("f1", "adantl", "f1d", f"|- ( {PH} -> ( A = 1o -> {X} = 1o ) )"),
        ("k1a", "oveq2", "", f"|- ( B = (/) -> {X} = ( A ^o (/) ) )"),
        ("k1b", "oe0", "", "|- ( A e. On -> ( A ^o (/) ) = 1o )"),
        ("k1c", "sylan9eqr", "k1a k1b"),
        ("k1d", "ex", "k1c"),
        ("k1", "adantr", "k1d", f"|- ( {PH} -> ( B = (/) -> {X} = 1o ) )"),
        ("k2", "jaod", "f1 k1"),
        ("qed", "impbid", "h2 k2"),
    ],
)

P3 = "( A e. On /\\ B e. On /\\ C e. On )"
AC = "( A ^o C )"
BC = "( B ^o C )"
oewordri2 = T(
    "oewordri2", "Ordinal.opow__le__opow__left", EXP,
    "Weak ordering property of ordinal exponentiation in the base.  "
    "Compare ~ oewordri , which has a strict hypothesis.",
    f"|- ( {P3} -> ( A C_ B -> {AC} C_ {BC} ) )",
    [
        ("g1a", "onsseleq", "", f"|- ( {PH} -> ( A C_ B <-> "
         "( A e. B \\/ A = B ) ) )"),
        ("g1", "3adant3", "g1a", f"|- ( {P3} -> ( A C_ B <-> "
         "( A e. B \\/ A = B ) ) )"),
        ("g2a", "oewordri", "", "|- ( ( B e. On /\\ C e. On ) -> "
         f"( A e. B -> {AC} C_ {BC} ) )"),
        ("g2", "3adant1", "g2a", f"|- ( {P3} -> ( A e. B -> "
         f"{AC} C_ {BC} ) )"),
        ("g3a", "oveq1", "", f"|- ( A = B -> {AC} = {BC} )"),
        ("g3b", "eqimssd", "g3a"),
        ("g3", "a1i", "g3b", f"|- ( {P3} -> ( A = B -> {AC} C_ {BC} ) )"),
        ("g4", "jaod", "g2 g3"),
        ("qed", "sylbid", "g1 g4"),
    ],
)

P4 = ("( ( A e. On /\\ B e. On ) /\\ ( C e. On /\\ D e. On ) /\\ "
      "(/) e. C )")
CB = "( C ^o B )"
CD = "( C ^o D )"
oeword12 = T(
    "oeword12", "Ordinal.opow__le__opow", EXP,
    "Weak ordering property of ordinal exponentiation in both arguments.  "
    "Compare ~ oewordi and ~ oewordri2 .",
    f"|- ( {P4} -> ( ( A C_ C /\\ B C_ D ) -> {X} C_ {CD} ) )",
    [
        ("i1", "simp1l", "", f"|- ( {P4} -> A e. On )"),
        ("i2", "simp1r", "", f"|- ( {P4} -> B e. On )"),
        ("i3", "simp2l", "", f"|- ( {P4} -> C e. On )"),
        ("i4", "simp2r", "", f"|- ( {P4} -> D e. On )"),
        ("i5", "simp3", "", f"|- ( {P4} -> (/) e. C )"),
        ("j1", "oewordri2", "", "|- ( ( A e. On /\\ C e. On /\\ B e. On ) "
         f"-> ( A C_ C -> {X} C_ {CB} ) )"),
        ("j2", "syl3anc", "i1 i3 i2 j1"),
        ("k1", "oewordi", "", "|- ( ( ( B e. On /\\ D e. On /\\ C e. On ) "
         f"/\\ (/) e. C ) -> ( B C_ D -> {CB} C_ {CD} ) )"),
        ("k2", "syl31anc", "i2 i4 i3 i5 k1"),
        ("l1", "anim12d", "j2 k2"),
        ("l2", "sstr", "", f"|- ( ( {X} C_ {CB} /\\ {CB} C_ {CD} ) -> "
         f"{X} C_ {CD} )"),
        ("qed", "syl6", "l1 l2"),
    ],
)

C2 = "( 1o e. A /\\ 1o e. B )"
P2 = f"( {PH} /\\ {C2} )"
oeord1 = T(
    "oeord1", "Ordinal.left__lt__opow", EXP,
    "An ordinal greater than one is less than its power with an exponent "
    "greater than one.  Compare ~ oe1 and ~ oeordi .",
    f"|- ( {PH} -> ( {C2} -> A e. {X} ) )",
    [
        ("r1", "simplr", "", f"|- ( {P2} -> B e. On )"),
        ("r1a", "simpll", "", f"|- ( {P2} -> A e. On )"),
        ("r1b", "simprl", "", f"|- ( {P2} -> 1o e. A )"),
        ("r2", "sylanbrc", "r1a r1b ondif2"),
        ("r3", "simprr", "", f"|- ( {P2} -> 1o e. B )"),
        ("r4a", "oeordi", "", "|- ( ( B e. On /\\ A e. ( On \\ 2o ) ) -> "
         f"( 1o e. B -> ( A ^o 1o ) e. {X} ) )"),
        ("r4b", "syl2anc", "r1 r2 r4a"),
        ("r4", "mpd", "r3 r4b"),
        ("r5a", "oe1", "", "|- ( A e. On -> ( A ^o 1o ) = A )"),
        ("r5", "syl", "r1a r5a"),
        ("r6", "eqeltrrd", "r5 r4"),
        ("qed", "ex", "r6"),
    ],
)

oe1oa = T(
    "oe1oa", "Ordinal.opow__one__add", EXP,
    "Ordinal exponentiation to one plus an ordinal.  Compare ~ oeoa and "
    "~ oesuc .",
    f"|- ( {PH} -> ( A ^o ( 1o +o B ) ) = ( A .o {X} ) )",
    [
        ("a", "oeoa", "", "|- ( ( A e. On /\\ 1o e. On /\\ B e. On ) -> "
         f"( A ^o ( 1o +o B ) ) = ( ( A ^o 1o ) .o {X} ) )"),
        ("b", "mp3an2", "1on a"),
        ("c", "oe1", "", "|- ( A e. On -> ( A ^o 1o ) = A )"),
        ("d", "adantr", "c", f"|- ( {PH} -> ( A ^o 1o ) = A )"),
        ("e", "oveq1d", "d", f"|- ( {PH} -> ( ( A ^o 1o ) .o {X} ) = "
         f"( A .o {X} ) )"),
        ("qed", "eqtrd", "b e"),
    ],
)

L = "( ( A e. On /\\ Lim A ) /\\ ( B e. On /\\ B =/= (/) ) )"
L2 = f"( {L} /\\ x e. On )"
AX = "( A ^o x )"
AS = "( A ^o suc x )"
AXA = f"( {AX} .o A )"
ZSL = "( B = (/) \\/ E. x e. On B = suc x \\/ ( B e. _V /\\ Lim B ) )"
oelimcl2 = T(
    "oelimcl2", "Ordinal.isSuccLimit__opow__left", EXP,
    "An ordinal power with a limit base and a nonzero exponent is a limit "
    "ordinal.  Compare ~ oelimcl and ~ omlimcl .",
    f"|- ( {L} -> Lim {X} )",
    [
        ("m1", "simprr", "", f"|- ( {L} -> B =/= (/) )"),
        ("m2", "neneqd", "m1"),
        ("m3", "pm2.21d", "m2", f"|- ( {L} -> ( B = (/) -> Lim {X} ) )"),
        ("n1", "simplll", "", f"|- ( {L2} -> A e. On )"),
        ("n2", "simpllr", "", f"|- ( {L2} -> Lim A )"),
        ("n3", "simpr", "", f"|- ( {L2} -> x e. On )"),
        ("n3b", "simpll", "", f"|- ( {L2} -> ( A e. On /\\ Lim A ) )"),
        ("h1", "oesuc", "", f"|- ( ( A e. On /\\ x e. On ) -> {AS} = "
         f"{AXA} )"),
        ("h1b", "syl2anc", "n1 n3 h1"),
        ("o1", "oecl", "", f"|- ( ( A e. On /\\ x e. On ) -> {AX} e. On )"),
        ("o1b", "syl2anc", "n1 n3 o1"),
        ("o2", "0ellim", "", "|- ( Lim A -> (/) e. A )"),
        ("o2b", "syl", "n2 o2"),
        ("o3", "oen0", "", "|- ( ( ( A e. On /\\ x e. On ) /\\ (/) e. A ) "
         f"-> (/) e. {AX} )"),
        ("o3b", "syl21anc", "n1 n3 o2b o3"),
        ("h2", "omlimcl", "", f"|- ( ( ( {AX} e. On /\\ ( A e. On /\\ "
         f"Lim A ) ) /\\ (/) e. {AX} ) -> Lim {AXA} )"),
        ("h2b", "syl21anc", "o1b n3b o3b h2"),
        ("h4a", "limeq", "", f"|- ( {AS} = {AXA} -> ( Lim {AS} <-> "
         f"Lim {AXA} ) )"),
        ("h4b", "syl", "h1b h4a"),
        ("h4", "mpbird", "h2b h4b"),
        ("h3a", "oveq2", "", f"|- ( B = suc x -> {X} = {AS} )"),
        ("h3b", "limeq", "", f"|- ( {X} = {AS} -> ( Lim {X} <-> "
         f"Lim {AS} ) )"),
        ("h3", "syl", "h3a h3b"),
        ("h3c", "biimprcd", "h3"),
        ("h5", "syl", "h4 h3c"),
        ("m4", "rexlimdva", "h5"),
        ("p1", "simpll", "", f"|- ( {L} -> A e. On )"),
        ("p2", "simplr", "", f"|- ( {L} -> Lim A )"),
        ("p3a", "1ellim", "", "|- ( Lim A -> 1o e. A )"),
        ("p3", "syl", "p2 p3a"),
        ("p4", "sylanbrc", "p1 p3 ondif2"),
        ("p5", "oelimcl", "", "|- ( ( A e. ( On \\ 2o ) /\\ ( B e. _V /\\ "
         f"Lim B ) ) -> Lim {X} )"),
        ("p6", "ex", "p5"),
        ("p7", "syl", "p4 p6"),
        ("m5", "3jaod", "m3 m4 p7"),
        ("q1", "simprl", "", f"|- ( {L} -> B e. On )"),
        ("q2", "onzsl", "", f"|- ( B e. On <-> {ZSL} )"),
        ("q3", "sylib", "q1 q2"),
        ("qed", "mpd", "q3 m5"),
    ],
    dvlines=["$d x A $.", "$d x B $."],
)


def phi(v):
    """The induction statement for exponent v."""
    return (f"( {PH} -> ( A C_ B <-> ( A +o {v} ) C_ ( B +o {v} ) ) )")


def sub(tag, v):
    """Steps proving ( x = v -> ( phi(x) <-> phi(v) ) )."""
    return [
        (tag + "1", "oveq2", "", f"|- ( x = {v} -> ( A +o x ) = "
         f"( A +o {v} ) )"),
        (tag + "2", "oveq2", "", f"|- ( x = {v} -> ( B +o x ) = "
         f"( B +o {v} ) )"),
        (tag + "3", "sseq12d", f"{tag}1 {tag}2"),
        (tag + "4", "bibi2d", f"{tag}3",
         f"|- ( x = {v} -> ( ( A C_ B <-> ( A +o x ) C_ ( B +o x ) ) <-> "
         f"( A C_ B <-> ( A +o {v} ) C_ ( B +o {v} ) ) ) )"),
        (tag, "imbi2d", f"{tag}4", f"|- ( x = {v} -> ( {phi('x')} <-> "
         f"{phi(v)} ) )"),
    ]


S = f"( y e. _om /\\ {PH} )"
AY = "( A +o y )"
BY = "( B +o y )"
oawordrnn = T(
    "oawordrnn", "Ordinal.add__le__add__iff__right", ARI,
    "Adding a natural number on the right preserves and reflects the "
    "ordering of ordinals.  Compare ~ oawordri and ~ oaword .",
    "|- ( ( A e. On /\\ B e. On /\\ C e. _om ) -> "
    "( A C_ B <-> ( A +o C ) C_ ( B +o C ) ) )",
    sub("t0", "(/)") + sub("ty", "y") + sub("ts", "suc y")
    + sub("tc", "C") + [
        ("z1", "oa0", "", "|- ( A e. On -> ( A +o (/) ) = A )"),
        ("z1b", "adantr", "z1", f"|- ( {PH} -> ( A +o (/) ) = A )"),
        ("z2", "oa0", "", "|- ( B e. On -> ( B +o (/) ) = B )"),
        ("z2b", "adantl", "z2", f"|- ( {PH} -> ( B +o (/) ) = B )"),
        ("z3", "sseq12d", "z1b z2b"),
        ("z4", "bicomd", "z3"),
        ("s0", "simpl", "", f"|- ( {S} -> y e. _om )"),
        ("s1a", "nnon", "", "|- ( y e. _om -> y e. On )"),
        ("s1", "syl", "s0 s1a"),
        ("sa", "simprl", "", f"|- ( {S} -> A e. On )"),
        ("sb", "simprr", "", f"|- ( {S} -> B e. On )"),
        ("s2a", "oasuc", "", "|- ( ( A e. On /\\ y e. On ) -> "
         f"( A +o suc y ) = suc {AY} )"),
        ("s2", "syl2anc", "sa s1 s2a"),
        ("s3a", "oasuc", "", "|- ( ( B e. On /\\ y e. On ) -> "
         f"( B +o suc y ) = suc {BY} )"),
        ("s3", "syl2anc", "sb s1 s3a"),
        ("s4", "sseq12d", "s2 s3"),
        ("s5a", "oacl", "", f"|- ( ( A e. On /\\ y e. On ) -> {AY} e. On )"),
        ("s5b", "syl2anc", "sa s1 s5a"),
        ("s5", "eloni", "", f"|- ( {AY} e. On -> "
         f"Ord {AY} )"),
        ("s5c", "syl", "s5b s5"),
        ("s6a", "oacl", "", f"|- ( ( B e. On /\\ y e. On ) -> {BY} e. On )"),
        ("s6b", "syl2anc", "sb s1 s6a"),
        ("s6", "eloni", "", f"|- ( {BY} e. On -> Ord {BY} )"),
        ("s6c", "syl", "s6b s6"),
        ("s7a", "ordsucsssuc", "", f"|- ( ( Ord {AY} /\\ Ord {BY} ) -> "
         f"( {AY} C_ {BY} <-> suc {AY} C_ suc {BY} ) )"),
        ("s7", "syl2anc", "s5c s6c s7a"),
        ("s8", "bitr4d", "s7 s4"),
        ("s9", "bibi2d", "s8", f"|- ( {S} -> ( ( A C_ B <-> {AY} C_ {BY} ) "
         "<-> ( A C_ B <-> ( A +o suc y ) C_ ( B +o suc y ) ) ) )"),
        ("s10", "pm5.74da", "s9"),
        ("s11", "biimpd", "s10"),
        ("fin", "finds", "t0 ty ts tc z4 s11"),
        ("i", "impcom", "fin"),
        ("qed", "3impa", "i"),
    ],
    dvlines=["$d x y A $.", "$d x y B $.", "$d x y C $."],
)

P5 = "( A e. On /\\ B e. On /\\ C e. _om )"
AC2 = "( A +o C )"
BC2 = "( B +o C )"
oacanrnn = T(
    "oacanrnn", "Ordinal.add__right__cancel", ARI,
    "Right cancellation of a natural number in ordinal addition.  Compare "
    "~ oacan and ~ oawordrnn .",
    f"|- ( {P5} -> ( {AC2} = {BC2} <-> A = B ) )",
    [
        ("a", "oawordrnn", "", f"|- ( {P5} -> ( A C_ B <-> "
         f"{AC2} C_ {BC2} ) )"),
        ("b", "oawordrnn", "", "|- ( ( B e. On /\\ A e. On /\\ C e. _om ) "
         f"-> ( B C_ A <-> {BC2} C_ {AC2} ) )"),
        ("c", "3com12", "b"),
        ("d", "anbi12d", "a c"),
        ("e", "eqss", "", "|- ( A = B <-> ( A C_ B /\\ B C_ A ) )"),
        ("f", "eqss", "", f"|- ( {AC2} = {BC2} <-> ( {AC2} C_ {BC2} /\\ "
         f"{BC2} C_ {AC2} ) )"),
        ("g", "3bitr4g", "d e f"),
        ("qed", "bicomd", "g"),
    ],
)

ALL = [ss1o, oe0mss, oess1o, oe1elb, oe00, oeeq1b, oewordri2, oeword12,
       oeord1, oe1oa, oelimcl2, oawordrnn, oacanrnn]
