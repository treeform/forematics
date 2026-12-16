"""p-groups, second pass (Mathlib's GroupTheory.PGroup)."""
AUTHOR = "opus"
PG = "Mathlib.GroupTheory.PGroup"
HB = ("b", "|- X = ( Base ` G )")
HX = "( # ` X )"
PN = "( P ^ N )"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} {v} $." for v in names]
    if len(bound) > 1:
        lines.append(f"$d {' '.join(bound)} $.")
    return lines


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def hashnn(name, g, xf):
    """Returns steps giving ( # ` X ) e. NN from G e. Grp and X e. Fin."""
    return [
        (name + "0", "grpbn0", "b", "|- ( G e. Grp -> X =/= (/) )"),
        (name + "1", "syl", f"{g} {name}0"),
        (name + "2", "hashnncl", "", "|- ( X e. Fin -> ( ( # ` X ) e. NN "
         "<-> X =/= (/) ) )"),
        (name + "3", "syl", f"{xf} {name}2"),
        (name, "mpbird", f"{name}1 {name}3"),
    ]


A3 = "( G e. Grp /\\ P e. Prime /\\ N e. NN0 )"
C1 = f"( {A3} /\\ {HX} || {PN} )"
EG = "( gEx ` G )"
pgphashdvds = dict(
    label="pgphashdvds", lean="IsPGroup.of__card__dvd__pow", module=PG,
    text="A group whose order divides a power of a prime ` P ` is a "
    "` P ` -group.  Compare ~ pgpfi1 and ~ pgpgexdvds .",
    hyps=[HB],
    concl=f"|- ( {A3} -> ( {HX} || {PN} -> P pGrp G ) )",
    steps=[
        ("g", "simpl1", "", f"|- ( {C1} -> G e. Grp )"),
        ("p", "simpl2", "", f"|- ( {C1} -> P e. Prime )"),
        ("n", "simpl3", "", f"|- ( {C1} -> N e. NN0 )"),
        ("d", "simpr", "", f"|- ( {C1} -> {HX} || {PN} )"),
        ("z0", "dvdszrcl", "", f"|- ( {HX} || {PN} -> ( {HX} e. ZZ /\\ "
         f"{PN} e. ZZ ) )"),
        ("z", "syl", "d z0"),
        ("hz", "simpld", "z"),
        ("pz", "simprd", "z"),
        ("xv", "fvexi", "b", "|- X e. _V"),
        ("h0", "hashge0", "", f"|- ( X e. _V -> 0 <_ {HX} )"),
        ("h1", "ax-mp", "xv h0"),
        ("h", "a1i", "h1", f"|- ( {C1} -> 0 <_ {HX} )"),
        ("n0", "elnn0z", "", f"|- ( {HX} e. NN0 <-> ( {HX} e. ZZ /\\ "
         f"0 <_ {HX} ) )"),
        ("hn", "sylanbrc", "hz h n0"),
        ("f0", "hashclb", "", f"|- ( X e. _V -> ( X e. Fin <-> "
         f"{HX} e. NN0 ) )"),
        ("f1", "ax-mp", "xv f0"),
        ("xf", "sylibr", "hn f1"),
        eqid("ee", EG),
        ("e0", "gexdvds3", "b ee", f"|- ( ( G e. Grp /\\ X e. Fin ) -> "
         f"{EG} || {HX} )"),
        ("e", "syl2anc", "g xf e0"),
        ("ec0", "gexcl", "b ee", f"|- ( G e. Grp -> {EG} e. NN0 )"),
        ("ec", "syl", "g ec0"),
        ("ez", "nn0zd", "ec"),
        ("t", "dvdstrd", "ez hz pz e d"),
        ("q0", "pgpgexdvds", "ee", f"|- ( {A3} -> ( {EG} || {PN} -> "
         "P pGrp G ) )"),
        ("q", "syl3anc", "g p n q0"),
        ("r", "mpd", "t q"),
        ("qed", "ex", "r"),
    ],
)

C9 = "( P pGrp G /\\ X e. Fin )"
KX = f"( P pCnt {HX} )"
EXN = f"E. n e. NN {HX} = ( P ^ n )"
CF = f"( {C9} /\\ 1 < {HX} )"
CZ = f"( {C9} /\\ {KX} = 0 )"
CB = f"( ( {C9} /\\ n e. NN ) /\\ {HX} = ( P ^ n ) )"
pgpgt1b = dict(
    label="pgpgt1b", lean="IsPGroup.nontrivial__iff__card", module=PG,
    text="A finite ` P ` -group is nontrivial iff its order is a positive "
    "power of ` P ` .  Compare ~ pgphash1 .",
    hyps=[HB],
    concl=f"|- ( {C9} -> ( 1 < {HX} <-> {EXN} ) )",
    dvlines=dvs(("n",), ("G", "P", "X")),
    steps=[
        ("pg", "simpl", "", f"|- ( {C9} -> P pGrp G )"),
        ("xf", "simpr", "", f"|- ( {C9} -> X e. Fin )"),
        ("g0", "pgpgrp", "", "|- ( P pGrp G -> G e. Grp )"),
        ("g", "syl", "pg g0"),
        ("p0", "pgpprm", "", "|- ( P pGrp G -> P e. Prime )"),
        ("p", "syl", "pg p0"),
        ("hx", "pgphash", "b", f"|- ( {C9} -> {HX} = ( P ^ {KX} ) )"),
        *hashnn("hn", "g", "xf"),
        ("k0", "pccl", "", f"|- ( ( P e. Prime /\\ {HX} e. NN ) -> "
         f"{KX} e. NN0 )"),
        ("k", "syl2anc", "p hn k0"),
        ("pn0", "prmnn", "", "|- ( P e. Prime -> P e. NN )"),
        ("pn", "syl", "p pn0"),
        ("pc", "nncnd", "pn"),
        ("y1", "simpr", "", f"|- ( {CZ} -> {KX} = 0 )"),
        ("y2", "oveq2d", "y1", f"|- ( {CZ} -> ( P ^ {KX} ) = "
         "( P ^ 0 ) )"),
        ("y3", "adantr", "hx", f"|- ( {CZ} -> {HX} = ( P ^ {KX} ) )"),
        ("y4", "adantr", "pc", f"|- ( {CZ} -> P e. CC )"),
        ("y5", "exp0d", "y4"),
        ("y6", "eqtrd", "y3 y2"),
        ("y7", "eqtrd", "y6 y5"),
        ("y8", "ex", "y7", f"|- ( {C9} -> ( {KX} = 0 -> {HX} = 1 ) )"),
        ("y9", "necon3d", "y8"),
        ("f1", "simpr", "", f"|- ( {CF} -> 1 < {HX} )"),
        ("one", "1red", "", f"|- ( {CF} -> 1 e. RR )"),
        ("f2", "gtned", "one f1"),
        ("f3", "adantr", "y9", f"|- ( {CF} -> ( {HX} =/= 1 -> "
         f"{KX} =/= 0 ) )"),
        ("f4", "mpd", "f2 f3"),
        ("f5", "adantr", "k", f"|- ( {CF} -> {KX} e. NN0 )"),
        ("nb", "elnnne0", "", f"|- ( {KX} e. NN <-> ( {KX} e. NN0 /\\ "
         f"{KX} =/= 0 ) )"),
        ("f6", "sylanbrc", "f5 f4 nb"),
        ("f7", "adantr", "hx", f"|- ( {CF} -> {HX} = ( P ^ {KX} ) )"),
        ("r0", "oveq2", "", f"|- ( n = {KX} -> ( P ^ n ) = "
         f"( P ^ {KX} ) )"),
        ("r1", "eqeq2d", "r0", f"|- ( n = {KX} -> ( {HX} = ( P ^ n ) <-> "
         f"{HX} = ( P ^ {KX} ) ) )"),
        ("r2", "rspcev", "r1", f"|- ( ( {KX} e. NN /\\ "
         f"{HX} = ( P ^ {KX} ) ) -> {EXN} )"),
        ("f8", "syl2anc", "f6 f7 r2"),
        ("fw", "ex", "f8"),
        ("b1", "simpr", "", f"|- ( {CB} -> {HX} = ( P ^ n ) )"),
        ("b2", "simplr", "", f"|- ( {CB} -> n e. NN )"),
        ("b3", "simpll", "", f"|- ( {CB} -> {C9} )"),
        ("b4", "syl", "b3 p"),
        ("b5", "syl", "b4 pn0"),
        ("b6", "nnred", "b5"),
        ("g10", "prmgt1", "", "|- ( P e. Prime -> 1 < P )"),
        ("b7", "syl", "b4 g10"),
        ("e0", "expgt1", "", "|- ( ( P e. RR /\\ n e. NN /\\ 1 < P ) -> "
         "1 < ( P ^ n ) )"),
        ("b8", "syl3anc", "b6 b2 b7 e0"),
        ("b9", "breqtrrd", "b8 b1"),
        ("b10", "ex", "b9", f"|- ( ( {C9} /\\ n e. NN ) -> "
         f"( {HX} = ( P ^ n ) -> 1 < {HX} ) )"),
        ("bw", "rexlimdva", "b10"),
        ("qed", "impbid", "fw bw"),
    ],
)

SG, TG = "S e. ( SubGrp ` G )", "T e. ( SubGrp ` G )"
I = "( S i^i T )"
GI = f"( G |`s {I} )"
BH, OH = f"( Base ` {GI} )", f"( od ` {GI} )"
OX = f"( {OH} ` x )"
D = (f"( ( P pGrp ( G |`s S ) /\\ Q pGrp ( G |`s T ) /\\ P =/= Q ) /\\ "
     f"( {SG} /\\ {TG} ) )")
E = f"( {D} /\\ x e. {I} )"
W = f"( {E} /\\ ( n e. NN0 /\\ m e. NN0 ) )"
EQS = f"( {OX} = ( P ^ n ) /\\ {OX} = ( Q ^ m ) )"
V = f"( {W} /\\ {EQS} )"
EXP = f"E. n e. NN0 {OX} = ( P ^ n )"
EXQ = f"E. m e. NN0 {OX} = ( Q ^ m )"
ISP = f"( P e. Prime /\\ {GI} e. Grp /\\ A. x e. {BH} {EXP} )"
ISQ = (f"( Q e. Prime /\\ {GI} e. Grp /\\ A. x e. {BH} "
       f"{EXQ} )")
pgpdisj = dict(
    label="pgpdisj", lean="IsPGroup.disjoint__of__ne", module=PG,
    text="A ` P ` -subgroup and a ` Q ` -subgroup for distinct primes "
    "intersect only in the identity.  Compare ~ pgpcoprm .",
    hyps=[("z", "|- .0. = ( 0g ` G )")],
    concl=f"|- ( {D} -> {I} = {{ .0. }} )",
    dvlines=dvs(("m", "n", "x"), ("G", "P", "Q", "S", "T", ".0.")),
    steps=[
        ("ps", "simpl1", "", f"|- ( {D} -> P pGrp ( G |`s S ) )"),
        ("qt", "simpl2", "", f"|- ( {D} -> Q pGrp ( G |`s T ) )"),
        ("ne", "simpl3", "", f"|- ( {D} -> P =/= Q )"),
        ("s", "simprl", "", f"|- ( {D} -> {SG} )"),
        ("t", "simprr", "", f"|- ( {D} -> {TG} )"),
        ("g0", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", "s g0"),
        eqid("be", "( Base ` G )"),
        ("ac0", "subgacs", "be", "|- ( G e. Grp -> ( SubGrp ` G ) e. "
         "( ACS ` ( Base ` G ) ) )"),
        ("ac", "syl", "g ac0"),
        ("mr0", "acsmre", "", "|- ( ( SubGrp ` G ) e. ( ACS ` ( Base ` G ) ) "
         "-> ( SubGrp ` G ) e. ( Moore ` ( Base ` G ) ) )"),
        ("mr", "syl", "ac mr0"),
        ("in0", "mreincl", "", "|- ( ( ( SubGrp ` G ) e. ( Moore ` "
         f"( Base ` G ) ) /\\ {SG} /\\ {TG} ) -> {I} e. ( SubGrp ` G ) )"),
        ("in", "syl3anc", "mr s t in0"),
        ("hp0", "pgpin1", "", f"|- ( ( P pGrp ( G |`s S ) /\\ {SG} /\\ "
         f"{TG} ) -> P pGrp {GI} )"),
        ("hp", "syl3anc", "ps s t hp0"),
        ("hq0", "pgpin2", "", f"|- ( ( Q pGrp ( G |`s T ) /\\ {SG} /\\ "
         f"{TG} ) -> Q pGrp {GI} )"),
        ("hq", "syl3anc", "qt s t hq0"),
        eqid("bh", BH),
        eqid("oh", OH),
        eqid("gie", GI),
        ("ip", "ispgp", "bh oh", f"|- ( P pGrp {GI} <-> {ISP} )"),
        ("iq", "ispgp", "bh oh", f"|- ( Q pGrp {GI} <-> {ISQ} )"),
        ("ap", "sylib", "hp ip"),
        ("ap2", "simp3d", "ap"),
        ("aq", "sylib", "hq iq"),
        ("aq2", "simp3d", "aq"),
        ("hg", "simp2d", "ap"),
        ("bs0", "subgbas", "gie", f"|- ( {I} e. ( SubGrp ` G ) -> "
         f"{I} = {BH} )"),
        ("bs", "syl", "in bs0"),
        ("xe", "simpr", "", f"|- ( {E} -> x e. {I} )"),
        ("bse", "adantr", "bs", f"|- ( {E} -> {I} = {BH} )"),
        ("xh", "eleqtrd", "xe bse"),
        ("ape", "adantr", "ap2", f"|- ( {E} -> A. x e. {BH} {EXP} )"),
        ("aqe", "adantr", "aq2", f"|- ( {E} -> A. x e. {BH} {EXQ} )"),
        ("rp0", "rspa", "", f"|- ( ( A. x e. {BH} {EXP} /\\ "
         f"x e. {BH} ) -> {EXP} )"),
        ("rp", "syl2anc", "ape xh rp0"),
        ("rq0", "rspa", "", f"|- ( ( A. x e. {BH} {EXQ} /\\ "
         f"x e. {BH} ) -> {EXQ} )"),
        ("rq", "syl2anc", "aqe xh rq0"),
        ("rr", "jca", "rp rq"),
        ("re", "reeanv", "", f"|- ( E. n e. NN0 E. m e. NN0 {EQS} <-> "
         f"( {EXP} /\\ {EXQ} ) )"),
        ("rs", "sylibr", "rr re"),
        ("v1", "simprl", "", f"|- ( {V} -> {OX} = ( P ^ n ) )"),
        ("v2", "simprr", "", f"|- ( {V} -> {OX} = ( Q ^ m ) )"),
        ("v3", "oveq12d", "v1 v2", f"|- ( {V} -> ( {OX} gcd {OX} ) = "
         "( ( P ^ n ) gcd ( Q ^ m ) ) )"),
        ("vw", "simpl", "", f"|- ( {V} -> {W} )"),
        ("vd", "simplll", "", f"|- ( {V} -> {D} )"),
        ("vn", "simplrl", "", f"|- ( {V} -> n e. NN0 )"),
        ("vm", "simplrr", "", f"|- ( {V} -> m e. NN0 )"),
        ("vp0", "simp1d", "ap"),
        ("vp", "syl", "vd vp0"),
        ("vq0", "simp1d", "aq"),
        ("vq", "syl", "vd vq0"),
        ("vne", "syl", "vd ne"),
        ("pr0", "prmrp", "", "|- ( ( P e. Prime /\\ Q e. Prime ) -> "
         "( ( P gcd Q ) = 1 <-> P =/= Q ) )"),
        ("pr1", "syl2anc", "vp vq pr0"),
        ("pr", "mpbird", "vne pr1"),
        ("pz0", "prmz", "", "|- ( P e. Prime -> P e. ZZ )"),
        ("pz", "syl", "vp pz0"),
        ("qz0", "prmz", "", "|- ( Q e. Prime -> Q e. ZZ )"),
        ("qz", "syl", "vq qz0"),
        ("c0", "rpexp12i", "", "|- ( ( P e. ZZ /\\ Q e. ZZ /\\ "
         "( n e. NN0 /\\ m e. NN0 ) ) -> ( ( P gcd Q ) = 1 -> "
         "( ( P ^ n ) gcd ( Q ^ m ) ) = 1 ) )"),
        ("c1", "syl112anc", "pz qz vn vm c0"),
        ("c", "mpd", "pr c1"),
        ("c2", "eqtrd", "v3 c"),
        ("vx0", "simplr", "", f"|- ( {W} -> x e. {I} )"),
        ("vx1", "simpll", "", f"|- ( {W} -> {D} )"),
        ("vx2", "syl", "vx1 bs"),
        ("vx3", "eleqtrd", "vx0 vx2"),
        ("vx", "syl", "vw vx3"),
        ("oc0", "odcl", "bh oh", f"|- ( x e. {BH} -> {OX} e. NN0 )"),
        ("oc", "syl", "vx oc0"),
        ("oz", "nn0zd", "oc"),
        ("gi0", "gcdid", "", f"|- ( {OX} e. ZZ -> ( {OX} gcd {OX} ) = "
         f"( abs ` {OX} ) )"),
        ("gi", "syl", "oz gi0"),
        ("ab0", "nn0absid", "", f"|- ( {OX} e. NN0 -> ( abs ` {OX} ) = "
         f"{OX} )"),
        ("ab", "syl", "oc ab0"),
        ("o1", "eqtrd", "gi ab"),
        ("o2", "eqtr3d", "o1 c2"),
        ("vg", "syl", "vd hg"),
        eqid("zh", f"( 0g ` {GI} )"),
        ("q10", "odeq1", "oh zh bh", f"|- ( ( {GI} e. Grp /\\ x e. {BH} ) "
         f"-> ( {OX} = 1 <-> x = ( 0g ` {GI} ) ) )"),
        ("q1", "syl2anc", "vg vx q10"),
        ("q2", "mpbid", "o2 q1"),
        ("s00", "subg0", "gie z", f"|- ( {I} e. ( SubGrp ` G ) -> "
         f".0. = ( 0g ` {GI} ) )"),
        ("s0", "syl", "in s00"),
        ("s1", "syl", "vd s0"),
        ("q3", "eqtr4d", "q2 s1"),
        ("q4", "ex", "q3", f"|- ( {W} -> ( {EQS} -> x = .0. ) )"),
        ("q5", "rexlimdvva", "q4"),
        ("q6", "mpd", "rs q5"),
        ("zc0", "subg0cl", "z", f"|- ( {I} e. ( SubGrp ` G ) -> "
         f".0. e. {I} )"),
        ("zc", "syl", "in zc0"),
        ("qed", "eqsnd", "q6 zc"),
    ],
)

ALL = [pgphashdvds, pgpgt1b, pgpdisj]
