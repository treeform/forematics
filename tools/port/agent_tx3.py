"""Maps into and out of binary product topologies, from Mathlib's
Constructions.SumProd and Separation.Basic."""
AUTHOR = "opus"
SP = "Mathlib.Topology.Constructions.SumProd"
SEP = "Mathlib.Topology.Separation.Basic"
JX = ("j", "|- ( ph -> J e. ( TopOn ` X ) )")
KY = ("k", "|- ( ph -> K e. ( TopOn ` Y ) )")
LZ = ("l", "|- ( ph -> L e. ( TopOn ` Z ) )")
JK = "( J e. ( TopOn ` X ) /\\ K e. ( TopOn ` Y ) )"
KL = "( K e. ( TopOn ` Y ) /\\ L e. ( TopOn ` Z ) )"
YZ = "( Y X. Z )"


def dvs(bound, names):
    """Returns $d lines making each bound variable distinct from names."""
    return [f"$d {b} {n} $." for b in bound for n in names]


def proj(label, lean, which, op, cn):
    """Builds Continuous.fst or Continuous.snd in maps-to form."""
    p = f"( {which} |` {YZ} )"
    return dict(
        label=label, lean=lean, module=SP,
        text=f"The {op} coordinate of a continuous function into a product "
        "space is continuous.  Compare ~ cnmpt11f and ~ " + cn + " .",
        hyps=[JX, KY, LZ, ("a", "|- ( ph -> ( x e. X |-> A ) e. "
                           "( J Cn ( K tX L ) ) )")],
        concl=f"|- ( ph -> ( x e. X |-> ( {which} ` A ) ) e. ( J Cn "
        f"{'K' if which == '1st' else 'L'} ) )",
        steps=[
            ("kl", "jca", "k l", f"|- ( ph -> {KL} )"),
            ("c0", cn, "", f"|- ( {KL} -> {p} e. ( ( K tX L ) Cn "
             f"{'K' if which == '1st' else 'L'} ) )"),
            ("c", "syl", "kl c0"),
            ("g", "cnmpt11f", "j a c"),
            ("t0", "txtopon", "", f"|- ( {KL} -> ( K tX L ) e. "
             f"( TopOn ` {YZ} ) )"),
            ("t", "syl", "kl t0"),
            ("f0", "cnf2", "", f"|- ( ( J e. ( TopOn ` X ) /\\ ( K tX L ) "
             f"e. ( TopOn ` {YZ} ) /\\ ( x e. X |-> A ) e. ( J Cn "
             f"( K tX L ) ) ) -> ( x e. X |-> A ) : X --> {YZ} )"),
            ("f", "syl3anc", "j t a f0"),
            ("e", "fvmptelcdm", "f"),
            ("r0", "fvres", "", f"|- ( A e. {YZ} -> ( {p} ` A ) = "
             f"( {which} ` A ) )"),
            ("r", "syl", "e r0"),
            ("m", "mpteq2dva", "r"),
            ("qed", "eqeltrrd", "m g"),
        ],
        dvlines=dvs("x", ["J", "K", "L", "X", "Y", "Z", "ph"]),
    )


cnmpt1fst = proj("cnmpt1fst", "Continuous.fst", "1st", "first", "tx1cn")
cnmpt1snd = proj("cnmpt1snd", "Continuous.snd", "2nd", "second", "tx2cn")

FL = ("f", "|- ( ph -> F e. ( J Cn L ) )")
FM = ("f", "|- ( ph -> F e. ( K Cn L ) )")
cnmpt2fv1 = dict(
    label="cnmpt2fv1", lean="Continuous.fst'", module=SP,
    text="A continuous function of the first coordinate is continuous on "
    "the product space.  Compare ~ cnmpt1st .",
    hyps=[JX, KY, FL],
    concl="|- ( ph -> ( x e. X , y e. Y |-> ( F ` x ) ) e. "
    "( ( J tX K ) Cn L ) )",
    steps=[
        ("s", "cnmpt1st", "j k", "|- ( ph -> ( x e. X , y e. Y |-> x ) "
         "e. ( ( J tX K ) Cn J ) )"),
        ("qed", "cnmpt21f", "j k s f"),
    ],
    dvlines=["$d x y $."] + dvs("xy", ["F", "J", "K", "L", "X", "Y", "ph"]),
)
cnmpt2fv2 = dict(
    label="cnmpt2fv2", lean="Continuous.snd'", module=SP,
    text="A continuous function of the second coordinate is continuous on "
    "the product space.  Compare ~ cnmpt2nd .",
    hyps=[JX, KY, FM],
    concl="|- ( ph -> ( x e. X , y e. Y |-> ( F ` y ) ) e. "
    "( ( J tX K ) Cn L ) )",
    steps=[
        ("s", "cnmpt2nd", "j k", "|- ( ph -> ( x e. X , y e. Y |-> y ) "
         "e. ( ( J tX K ) Cn K ) )"),
        ("qed", "cnmpt21f", "j k s f"),
    ],
    dvlines=["$d x y $."] + dvs("xy", ["F", "J", "K", "L", "X", "Y", "ph"]),
)

cnmptopc1 = dict(
    label="cnmptopc1", lean="Continuous.prodMk__right", module=SP,
    text="Pairing a fixed point with the variable is a continuous map into "
    "the product space.  Compare ~ cnmpt1t .",
    hyps=[JX, KY, ("p", "|- ( ph -> P e. X )")],
    concl="|- ( ph -> ( y e. Y |-> <. P , y >. ) e. ( K Cn ( J tX K ) ) )",
    steps=[
        ("c", "cnmptc", "k j p", "|- ( ph -> ( y e. Y |-> P ) e. "
         "( K Cn J ) )"),
        ("i", "cnmptid", "k", "|- ( ph -> ( y e. Y |-> y ) e. ( K Cn K ) )"),
        ("qed", "cnmpt1t", "k c i"),
    ],
    dvlines=dvs("y", ["J", "K", "P", "X", "Y", "ph"]),
)
cnmptopc2 = dict(
    label="cnmptopc2", lean="Continuous.prodMk__left", module=SP,
    text="Pairing the variable with a fixed point is a continuous map into "
    "the product space.  Compare ~ cnmpt1t .",
    hyps=[JX, KY, ("p", "|- ( ph -> P e. Y )")],
    concl="|- ( ph -> ( x e. X |-> <. x , P >. ) e. ( J Cn ( J tX K ) ) )",
    steps=[
        ("i", "cnmptid", "j", "|- ( ph -> ( x e. X |-> x ) e. ( J Cn J ) )"),
        ("c", "cnmptc", "j k p", "|- ( ph -> ( x e. X |-> P ) e. "
         "( J Cn K ) )"),
        ("qed", "cnmpt1t", "j i c"),
    ],
    dvlines=dvs("x", ["J", "K", "P", "X", "Y", "ph"]),
)
cnmptdiag = dict(
    label="cnmptdiag", lean="continuous__diag", module=SP,
    text="The diagonal map of a space into its square is continuous.  "
    "Compare ~ hausdiag .",
    hyps=[JX],
    concl="|- ( ph -> ( x e. X |-> <. x , x >. ) e. ( J Cn ( J tX J ) ) )",
    steps=[
        ("i", "cnmptid", "j", "|- ( ph -> ( x e. X |-> x ) e. ( J Cn J ) )"),
        ("qed", "cnmpt1t", "j i i"),
    ],
    dvlines=dvs("x", ["J", "X", "ph"]),
)

FT = ("f", "|- ( ph -> F e. ( ( J tX K ) Cn L ) )")
cnmptov1 = dict(
    label="cnmptov1", lean="Continuous.curry__left", module=SP,
    text="A continuous function on a product space is continuous in its "
    "first argument.  Compare ~ cnmpt12f .",
    hyps=[JX, KY, FT, ("p", "|- ( ph -> P e. Y )")],
    concl="|- ( ph -> ( x e. X |-> ( x F P ) ) e. ( J Cn L ) )",
    steps=[
        ("i", "cnmptid", "j", "|- ( ph -> ( x e. X |-> x ) e. ( J Cn J ) )"),
        ("c", "cnmptc", "j k p", "|- ( ph -> ( x e. X |-> P ) e. "
         "( J Cn K ) )"),
        ("qed", "cnmpt12f", "j i c f"),
    ],
    dvlines=dvs("x", ["F", "J", "K", "L", "P", "X", "Y", "ph"]),
)
cnmptov2 = dict(
    label="cnmptov2", lean="Continuous.curry__right", module=SP,
    text="A continuous function on a product space is continuous in its "
    "second argument.  Compare ~ cnmpt12f .",
    hyps=[JX, KY, FT, ("p", "|- ( ph -> P e. X )")],
    concl="|- ( ph -> ( y e. Y |-> ( P F y ) ) e. ( K Cn L ) )",
    steps=[
        ("c", "cnmptc", "k j p", "|- ( ph -> ( y e. Y |-> P ) e. "
         "( K Cn J ) )"),
        ("i", "cnmptid", "k", "|- ( ph -> ( y e. Y |-> y ) e. ( K Cn K ) )"),
        ("qed", "cnmpt12f", "k c i f"),
    ],
    dvlines=dvs("y", ["F", "J", "K", "L", "P", "X", "Y", "ph"]),
)

MT = ("a", "|- ( ph -> ( x e. X , y e. Y |-> A ) e. ( ( J tX K ) Cn L ) )")
DV2 = (["$d x y $.", "$d x z $.", "$d y z $.", "$d z A $.", "$d x B $.",
        "$d y B $."]
       + dvs("xyz", ["J", "K", "L", "P", "X", "Y", "ph"]))
cnmpt2fix1 = dict(
    label="cnmpt2fix1", lean="Continuous.uncurry__left", module=SP,
    text="Fixing the first argument of a continuous function of two "
    "variables gives a continuous function.  Compare ~ cnmpt12 .",
    hyps=[JX, KY, MT, ("p", "|- ( ph -> P e. X )"),
          ("s", "|- ( ( x = P /\\ y = z ) -> A = B )")],
    concl="|- ( ph -> ( z e. Y |-> B ) e. ( K Cn L ) )",
    steps=[
        ("c", "cnmptc", "k j p", "|- ( ph -> ( z e. Y |-> P ) e. "
         "( K Cn J ) )"),
        ("i", "cnmptid", "k", "|- ( ph -> ( z e. Y |-> z ) e. ( K Cn K ) )"),
        ("qed", "cnmpt12", "k c i j k a s"),
    ],
    dvlines=DV2,
)
cnmpt2fix2 = dict(
    label="cnmpt2fix2", lean="Continuous.uncurry__right", module=SP,
    text="Fixing the second argument of a continuous function of two "
    "variables gives a continuous function.  Compare ~ cnmpt12 .",
    hyps=[JX, KY, MT, ("p", "|- ( ph -> P e. Y )"),
          ("s", "|- ( ( x = z /\\ y = P ) -> A = B )")],
    concl="|- ( ph -> ( z e. X |-> B ) e. ( J Cn L ) )",
    steps=[
        ("i", "cnmptid", "j", "|- ( ph -> ( z e. X |-> z ) e. ( J Cn J ) )"),
        ("c", "cnmptc", "j k p", "|- ( ph -> ( z e. X |-> P ) e. "
         "( J Cn K ) )"),
        ("qed", "cnmpt12", "j i c j k a s"),
    ],
    dvlines=DV2,
)

RS = "( R e. Fre /\\ S e. Fre )"
RT = "( R e. Top /\\ S e. Top )"
T = "( R tX S )"
UR = "U. R"
US = "U. S"
CT = f"( Clsd ` {T} )"
CD = f"( c e. {UR} /\\ d e. {US} )"
txt1 = dict(
    label="txt1", lean=None, module=SEP,
    text="The product of two T1 spaces is T1.  This is the unnamed "
    "instance for T1Space on a binary product type in Lean's Mathlib "
    f"({SEP}).  Compare ~ txhaus .",
    hyps=[],
    concl=f"|- ( {RS} -> {T} e. Fre )",
    steps=[
        ("ur", "eqid", "", f"|- {UR} = {UR}"),
        ("us", "eqid", "", f"|- {US} = {US}"),
        ("ut", "eqid", "", f"|- U. {T} = U. {T}"),
        ("r0", "t1top", "", "|- ( R e. Fre -> R e. Top )"),
        ("s0", "t1top", "", "|- ( S e. Fre -> S e. Top )"),
        ("rt", "anim12i", "r0 s0", f"|- ( {RS} -> {RT} )"),
        ("t0", "txtop", "", f"|- ( {RT} -> {T} e. Top )"),
        ("t", "syl", "rt t0"),
        # Each singleton of a pair is a product of closed singletons.
        ("c1", "t1sncld", "ur", f"|- ( ( R e. Fre /\\ c e. {UR} ) -> "
         "{ c } e. ( Clsd ` R ) )"),
        ("c2", "t1sncld", "us", f"|- ( ( S e. Fre /\\ d e. {US} ) -> "
         "{ d } e. ( Clsd ` S ) )"),
        ("c3", "txcld", "", "|- ( ( { c } e. ( Clsd ` R ) /\\ { d } e. "
         f"( Clsd ` S ) ) -> ( {{ c }} X. {{ d }} ) e. {CT} )"),
        ("c4", "syl2an", "c1 c2 c3", f"|- ( ( ( R e. Fre /\\ c e. {UR} ) "
         f"/\\ ( S e. Fre /\\ d e. {US} ) ) -> ( {{ c }} X. {{ d }} ) "
         f"e. {CT} )"),
        ("vc", "vex", "", "|- c e. _V"),
        ("vd", "vex", "", "|- d e. _V"),
        ("x1", "xpsn", "vc vd", "|- ( { c } X. { d } ) = { <. c , d >. }"),
        ("c5", "eqeltrrid", "x1 c4"),
        ("c6", "an4s", "c5", f"|- ( ( {RS} /\\ {CD} ) -> "
         f"{{ <. c , d >. }} e. {CT} )"),
        ("c7", "ralrimivva", "c6"),
        ("q0", "sneq", "", "|- ( a = <. c , d >. -> { a } = "
         "{ <. c , d >. } )"),
        ("q1", "eleq1d", "q0", f"|- ( a = <. c , d >. -> ( {{ a }} e. {CT} "
         f"<-> {{ <. c , d >. }} e. {CT} ) )"),
        ("q2", "ralxp", "q1", f"|- ( A. a e. ( {UR} X. {US} ) {{ a }} e. "
         f"{CT} <-> A. c e. {UR} A. d e. {US} {{ <. c , d >. }} e. {CT} )"),
        ("c8", "sylibr", "c7 q2"),
        ("u0", "txuni", "ur us", f"|- ( {RT} -> ( {UR} X. {US} ) = "
         f"U. {T} )"),
        ("u1", "syl", "rt u0"),
        ("u2", "raleqdv", "u1", f"|- ( {RS} -> ( A. a e. ( {UR} X. {US} ) "
         f"{{ a }} e. {CT} <-> A. a e. U. {T} {{ a }} e. {CT} ) )"),
        ("c9", "mpbid", "c8 u2"),
        ("w", "jca", "t c9"),
        ("i0", "ist1", "ut", f"|- ( {T} e. Fre <-> ( {T} e. Top /\\ "
         f"A. a e. U. {T} {{ a }} e. {CT} ) )"),
        ("qed", "sylibr", "w i0"),
    ],
    dvlines=["$d a c d $.", "$d a c d R $.", "$d a c d S $."],
)

CJ = "( ( cls ` J ) ` S )"
CK = "( ( cls ` K ) ` T )"
ST = "( S X. T )"
TT = "( J tX K )"
cnelcls2 = dict(
    label="cnelcls2", lean="map__mem__closure<HTML>&#8322;</HTML>",
    module=SP,
    text="If a continuous function of two variables maps a product of sets "
    "into a set, it maps each pair of closure points into the closure of "
    "that set.  Compare ~ cnelcls and ~ txcls .",
    hyps=[JX, KY, LZ, ("f", f"|- ( ph -> F e. ( {TT} Cn L ) )"),
          ("s", "|- ( ph -> S C_ X )"), ("t", "|- ( ph -> T C_ Y )"),
          ("u", "|- ( ph -> U C_ Z )"),
          ("m", f"|- ( ph -> ( F \" {ST} ) C_ U )"),
          ("a", f"|- ( ph -> A e. {CJ} )"),
          ("b", f"|- ( ph -> B e. {CK} )")],
    concl="|- ( ph -> ( A F B ) e. ( ( cls ` L ) ` U ) )",
    steps=[
        ("jk", "jca", "j k", f"|- ( ph -> {JK} )"),
        ("o0", "txtopon", "", f"|- ( {JK} -> {TT} e. ( TopOn ` "
         "( X X. Y ) ) )"),
        ("o", "syl", "jk o0"),
        ("n0", "toponuni", "", f"|- ( {TT} e. ( TopOn ` ( X X. Y ) ) -> "
         f"( X X. Y ) = U. {TT} )"),
        ("n", "syl", "o n0"),
        ("x0", "xpss12", "", f"|- ( ( S C_ X /\\ T C_ Y ) -> {ST} C_ "
         "( X X. Y ) )"),
        ("x1", "syl2anc", "s t x0"),
        ("x2", "sseqtrd", "x1 n"),
        ("z0", "toponuni", "", "|- ( L e. ( TopOn ` Z ) -> Z = U. L )"),
        ("z1", "syl", "l z0"),
        ("z2", "sseqtrd", "u z1"),
        ("st", "jca", "s t", "|- ( ph -> ( S C_ X /\\ T C_ Y ) )"),
        ("k0", "txcls", "", f"|- ( ( {JK} /\\ ( S C_ X /\\ T C_ Y ) ) -> "
         f"( ( cls ` {TT} ) ` {ST} ) = ( {CJ} X. {CK} ) )"),
        ("k1", "syl2anc", "jk st k0"),
        ("p0", "opelxpd", "a b"),
        ("p1", "eleqtrrd", "p0 k1"),
        ("e1", "jca", "x2 z2"),
        ("e2", "jca", "m p1"),
        ("eu", "eqid", "", f"|- U. {TT} = U. {TT}"),
        ("el", "eqid", "", "|- U. L = U. L"),
        ("c0", "cnelcls", "eu el", f"|- ( ( F e. ( {TT} Cn L ) /\\ "
         f"( {ST} C_ U. {TT} /\\ U C_ U. L ) /\\ ( ( F \" {ST} ) C_ U /\\ "
         f"<. A , B >. e. ( ( cls ` {TT} ) ` {ST} ) ) ) -> "
         "( F ` <. A , B >. ) e. ( ( cls ` L ) ` U ) )"),
        ("c1", "syl3anc", "f e1 e2 c0"),
        ("ov", "df-ov", "", "|- ( A F B ) = ( F ` <. A , B >. )"),
        ("qed", "eqeltrid", "ov c1"),
    ],
)

ALL = [cnmpt1fst, cnmpt1snd, cnmpt2fv1, cnmpt2fv2, cnmptopc1, cnmptopc2,
       cnmptdiag, cnmptov1, cnmptov2, cnmpt2fix1, cnmpt2fix2, txt1, cnelcls2]
