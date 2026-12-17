"""Group actions, second pass: fixed points, fixedBy sets, disjoint orbits,
the regular action, from Mathlib."""
AUTHOR = "opus"
GDEFS = "Mathlib.GroupTheory.GroupAction.Defs"
GBASIC = "Mathlib.GroupTheory.GroupAction.Basic"
GFIX = "Mathlib.GroupTheory.GroupAction.FixedPoints"
GBLOCKS = "Mathlib.GroupTheory.GroupAction.Blocks"
APRE = "Mathlib.Algebra.Group.Action.Pretransitive"
HB = ("b", "|- X = ( Base ` G )")
HN = ("n", "|- N = ( invg ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HZ0 = ("zero", "|- .0. = ( 0g ` G )")
HO = ("o", "|- .~ = { <. x , y >. | "
      "( { x , y } C_ Y /\\ E. g e. X ( g .(+) x ) = y ) }")
HZ = ("z", "|- Z = { u e. Y | A. h e. X ( h .(+) u ) = u }")
HH = ("h", "|- H = { u e. X | ( u .(+) A ) = A }")
GA = ".(+) e. ( G GrpAct Y )"
P = f"( {GA} /\\ A e. Y )"
OA = "[ A ] .~"
FIXA = "A. h e. X ( h .(+) A ) = A"
ZRAB = "{ u e. Y | A. h e. X ( h .(+) u ) = u }"
BOUND = ("g", "h", "k", "u", "w", "x", "y")
VARS = ("A", "B", "C", "F", "G", "H", "N", "S", "X", "Y", "Z", ".+", ".0.",
        ".(+)", ".~")


def dvs(names):
    """Returns distinct variable lines for the bound variables."""
    return [f"$d {' '.join(BOUND)} {v} $." for v in names]


def fb(b):
    """Returns the set of points fixed by the group element b."""
    return f"{{ u e. Y | ( {b} .(+) u ) = u }}"


def unfold(ctx):
    """Returns steps proving ( ctx -> ( A e. Z <-> FIXA ) ) as step zq."""
    return [
        ("zu1", "oveq2", "", "|- ( u = A -> ( h .(+) u ) = ( h .(+) A ) )"),
        ("zu2", "id", "", "|- ( u = A -> u = A )"),
        ("zu3", "eqeq12d", "zu1 zu2",
         "|- ( u = A -> ( ( h .(+) u ) = u <-> ( h .(+) A ) = A ) )"),
        ("zu4", "ralbidv", "zu3",
         f"|- ( u = A -> ( A. h e. X ( h .(+) u ) = u <-> {FIXA} ) )"),
        ("zu5", "elrab3", "zu4", f"|- ( A e. Y -> ( A e. {ZRAB} <-> {FIXA} ) )"),
        ("zu6", "eleq2i", "z", f"|- ( A e. Z <-> A e. {ZRAB} )"),
        ("zu7", "bitrid", "zu6 zu5", f"|- ( A e. Y -> ( A e. Z <-> {FIXA} ) )"),
        ("zay", "simpr", "", f"|- ( {ctx} -> A e. Y )"),
        ("zq", "syl", "zay zu7"),
    ]


ALLW = f"A. w e. {OA} w = A"
C1 = f"( {P} /\\ {FIXA} )"
C2 = f"( {P} /\\ {ALLW} )"
gafxorb = dict(
    label="gafxorb", lean="MulAction.mem__fixedPoints'", module=GDEFS,
    text="A point is fixed by every group element iff every point of its "
    "orbit equals it.  Here ` Z ` is the set of fixed points, written as in "
    "~ sylow2a .",
    hyps=[HO, HB, HZ],
    concl=f"|- ( {P} -> ( A e. Z <-> {ALLW} ) )",
    steps=[
        *unfold(P),
        ("s0", "oveq1", "", "|- ( h = k -> ( h .(+) A ) = ( k .(+) A ) )"),
        ("s0b", "eqeq1d", "s0",
         "|- ( h = k -> ( ( h .(+) A ) = A <-> ( k .(+) A ) = A ) )"),
        ("s1", "rspcv", "s0b",
         f"|- ( k e. X -> ( {FIXA} -> ( k .(+) A ) = A ) )"),
        ("s2", "impcom", "s1",
         f"|- ( ( {FIXA} /\\ k e. X ) -> ( k .(+) A ) = A )"),
        ("s3", "adantll", "s2",
         f"|- ( ( {C1} /\\ k e. X ) -> ( k .(+) A ) = A )"),
        ("s4", "eqeq1d", "s3",
         f"|- ( ( {C1} /\\ k e. X ) -> ( ( k .(+) A ) = w <-> A = w ) )"),
        ("s5", "eqcom", "", "|- ( A = w <-> w = A )"),
        ("s6", "bitrdi", "s4 s5",
         f"|- ( ( {C1} /\\ k e. X ) -> ( ( k .(+) A ) = w <-> w = A ) )"),
        ("s7", "biimpd", "s6"),
        ("s8", "rexlimdva", "s7",
         f"|- ( {C1} -> ( E. k e. X ( k .(+) A ) = w -> w = A ) )"),
        ("s9", "gaorbel", "o b",
         f"|- ( {P} -> ( w e. {OA} <-> E. h e. X ( h .(+) A ) = w ) )"),
        ("s9a", "eqeq1d", "s0",
         "|- ( h = k -> ( ( h .(+) A ) = w <-> ( k .(+) A ) = w ) )"),
        ("s9b", "cbvrexvw", "s9a",
         "|- ( E. h e. X ( h .(+) A ) = w <-> E. k e. X ( k .(+) A ) = w )"),
        ("s9c", "bitrdi", "s9 s9b",
         f"|- ( {P} -> ( w e. {OA} <-> E. k e. X ( k .(+) A ) = w ) )"),
        ("s10", "adantr", "s9c",
         f"|- ( {C1} -> ( w e. {OA} <-> E. k e. X ( k .(+) A ) = w ) )"),
        ("s11", "sylbid", "s10 s8", f"|- ( {C1} -> ( w e. {OA} -> w = A ) )"),
        ("s12", "ralrimiv", "s11", f"|- ( {C1} -> {ALLW} )"),
        ("s13", "ex", "s12", f"|- ( {P} -> ( {FIXA} -> {ALLW} ) )"),
        ("r1", "gaelorb", "o b",
         f"|- ( ( {P} /\\ h e. X ) -> ( h .(+) A ) e. {OA} )"),
        ("r2", "adantlr", "r1",
         f"|- ( ( {C2} /\\ h e. X ) -> ( h .(+) A ) e. {OA} )"),
        ("r3", "eqeq1", "",
         "|- ( w = ( h .(+) A ) -> ( w = A <-> ( h .(+) A ) = A ) )"),
        ("r4", "rspcv", "r3",
         f"|- ( ( h .(+) A ) e. {OA} -> ( {ALLW} -> ( h .(+) A ) = A ) )"),
        ("r5", "syl", "r2 r4"),
        ("r6", "simplr", "", f"|- ( ( {C2} /\\ h e. X ) -> {ALLW} )"),
        ("r7", "mpd", "r6 r5"),
        ("r8", "ralrimiva", "r7", f"|- ( {C2} -> {FIXA} )"),
        ("r9", "ex", "r8", f"|- ( {P} -> ( {ALLW} -> {FIXA} ) )"),
        ("t", "impbid", "s13 r9"),
        ("qed", "bitrd", "zq t"),
    ],
)

SN = f"{OA} = {{ A }}"
gafxsn = dict(
    label="gafxsn", lean="MulAction.subsingleton__orbit__iff__mem__fixedPoints",
    module=GBASIC,
    text="A point is fixed by every group element iff its orbit is the "
    "singleton of the point.  Lean states that the orbit is a subsingleton, "
    "which is the same since the orbit contains the point.  This "
    "generalizes ~ sylow2alem1 .",
    hyps=[HO, HB, HZ],
    concl=f"|- ( {P} -> ( A e. Z <-> {SN} ) )",
    steps=[
        ("a", "gafxorb", "o b z", f"|- ( {P} -> ( A e. Z <-> {ALLW} ) )"),
        ("n", "gaorbn0", "o b", f"|- ( {P} -> {OA} =/= (/) )"),
        ("ei", "eqsn", "", f"|- ( {OA} =/= (/) -> ( {SN} <-> {ALLW} ) )"),
        ("e", "syl", "n ei"),
        ("qed", "bitr4d", "a e"),
    ],
)

HA = f"( # ` {OA} )"
D1 = f"( {P} /\\ {SN} )"
D2 = f"( {P} /\\ {HA} = 1 )"
gafxhash = dict(
    label="gafxhash", lean="MulAction.mem__fixedPoints__iff__card__orbit__eq__one",
    module=GBASIC,
    text="A point is fixed by every group element iff its orbit has exactly "
    "one element.",
    hyps=[HO, HB, HZ],
    concl=f"|- ( {P} -> ( A e. Z <-> {HA} = 1 ) )",
    steps=[
        ("sn", "gafxsn", "o b z", f"|- ( {P} -> ( A e. Z <-> {SN} ) )"),
        ("h1", "simpr", "", f"|- ( {D1} -> {SN} )"),
        ("h2", "fveq2d", "h1", f"|- ( {D1} -> {HA} = ( # ` {{ A }} ) )"),
        ("h3", "hashsng", "", "|- ( A e. Y -> ( # ` { A } ) = 1 )"),
        ("h4", "simpr", "", f"|- ( {P} -> A e. Y )"),
        ("h5", "syl", "h4 h3"),
        ("h6", "adantr", "h5", f"|- ( {D1} -> ( # ` {{ A }} ) = 1 )"),
        ("h7", "eqtrd", "h2 h6"),
        ("h8", "ex", "h7", f"|- ( {P} -> ( {SN} -> {HA} = 1 ) )"),
        ("k1", "simpr", "", f"|- ( {D2} -> {HA} = 1 )"),
        ("k2", "gaorbself", "o b", f"|- ( {P} -> A e. {OA} )"),
        ("k3", "adantr", "k2", f"|- ( {D2} -> A e. {OA} )"),
        ("k4", "gaorber", "o b", f"|- ( {GA} -> .~ Er Y )"),
        ("k5", "adantr", "k4", f"|- ( {P} -> .~ Er Y )"),
        ("k6", "ecss", "k5", f"|- ( {P} -> {OA} C_ Y )"),
        ("k7", "gaset", "", f"|- ( {GA} -> Y e. _V )"),
        ("k8", "adantr", "k7", f"|- ( {P} -> Y e. _V )"),
        ("k9", "ssexd", "k8 k6", f"|- ( {P} -> {OA} e. _V )"),
        ("k10", "adantr", "k9", f"|- ( {D2} -> {OA} e. _V )"),
        ("k11", "hash1elsn", "k1 k3 k10", f"|- ( {D2} -> {SN} )"),
        ("k12", "ex", "k11", f"|- ( {P} -> ( {HA} = 1 -> {SN} ) )"),
        ("t", "impbid", "h8 k12"),
        ("qed", "bitrd", "sn t"),
    ],
)

HRAB = "{ u e. X | ( u .(+) A ) = A }"
gafxsta = dict(
    label="gafxsta", lean="MulAction.mem__fixedPoints__iff__le__stabilizer",
    module=GFIX,
    text="A point is fixed by every element of a subset ` S ` of the group, "
    "for example a subgroup, iff ` S ` is contained in the stabilizer ` H ` "
    "of the point, as in ~ gastacl .",
    hyps=[HH],
    concl="|- ( S C_ X -> ( A. h e. S ( h .(+) A ) = A <-> S C_ H ) )",
    steps=[
        ("e1", "sseq2i", "h", f"|- ( S C_ H <-> S C_ {HRAB} )"),
        ("e2", "ssrab", "",
         f"|- ( S C_ {HRAB} <-> ( S C_ X /\\ A. u e. S ( u .(+) A ) = A ) )"),
        ("c1", "oveq1", "", "|- ( u = h -> ( u .(+) A ) = ( h .(+) A ) )"),
        ("c2", "eqeq1d", "c1",
         "|- ( u = h -> ( ( u .(+) A ) = A <-> ( h .(+) A ) = A ) )"),
        ("c3", "cbvralvw", "c2",
         "|- ( A. u e. S ( u .(+) A ) = A <-> A. h e. S ( h .(+) A ) = A )"),
        ("c4", "anbi2i", "c3",
         "|- ( ( S C_ X /\\ A. u e. S ( u .(+) A ) = A ) <-> "
         "( S C_ X /\\ A. h e. S ( h .(+) A ) = A ) )"),
        ("e3", "3bitri", "e1 e2 c4",
         "|- ( S C_ H <-> ( S C_ X /\\ A. h e. S ( h .(+) A ) = A ) )"),
        ("qed", "baibr", "e3",
         "|- ( S C_ X -> ( A. h e. S ( h .(+) A ) = A <-> S C_ H ) )"),
    ],
)

gafxby1 = dict(
    label="gafxby1", lean="MulAction.fixedBy__one__eq__univ", module=GFIX,
    text="Every point is fixed by the identity element.",
    hyps=[HZ0],
    concl=f"|- ( {GA} -> {fb('.0.')} = Y )",
    steps=[
        ("a", "gagrpid", "zero",
         f"|- ( ( {GA} /\\ u e. Y ) -> ( .0. .(+) u ) = u )"),
        ("b1", "ralrimiva", "a", f"|- ( {GA} -> A. u e. Y ( .0. .(+) u ) = u )"),
        ("b2", "rabid2", "",
         f"|- ( Y = {fb('.0.')} <-> A. u e. Y ( .0. .(+) u ) = u )"),
        ("b3", "sylibr", "b1 b2", f"|- ( {GA} -> Y = {fb('.0.')} )"),
        ("qed", "eqcomd", "b3"),
    ],
)

PB = f"( {GA} /\\ B e. X )"
NBX = "( N ` B )"
gafxbyinv = dict(
    label="gafxbyinv", lean="MulAction.fixedBy__inv", module=GFIX,
    text="A group element and its inverse fix the same points.",
    hyps=[HB, HN],
    concl=f"|- ( {PB} -> {fb(NBX)} = {fb('B')} )",
    steps=[
        ("bx", "simplr", "", f"|- ( ( {PB} /\\ u e. Y ) -> B e. X )"),
        ("uy", "simpr", "", f"|- ( ( {PB} /\\ u e. Y ) -> u e. Y )"),
        ("ga2", "simpl", "", f"|- ( {PB} -> {GA} )"),
        ("ga3", "adantr", "ga2", f"|- ( ( {PB} /\\ u e. Y ) -> {GA} )"),
        ("ki", "gainveq", "b n",
         f"|- ( ( {GA} /\\ ( B e. X /\\ u e. Y /\\ u e. Y ) ) -> "
         f"( ( {NBX} .(+) u ) = u <-> u = ( B .(+) u ) ) )"),
        ("k", "syl13anc", "ga3 bx uy uy ki"),
        ("e", "eqcom", "", "|- ( u = ( B .(+) u ) <-> ( B .(+) u ) = u )"),
        ("k2", "bitrdi", "k e",
         f"|- ( ( {PB} /\\ u e. Y ) -> "
         f"( ( {NBX} .(+) u ) = u <-> ( B .(+) u ) = u ) )"),
        ("qed", "rabbidva", "k2"),
    ],
)

PBC = f"( {GA} /\\ B e. X /\\ C e. X )"
BC = "( B .+ C )"
CTX = f"( ( {PBC} /\\ u e. Y ) /\\ ( ( B .(+) u ) = u /\\ ( C .(+) u ) = u ) )"
gafxbymul = dict(
    label="gafxbymul", lean="MulAction.fixedBy__mul", module=GFIX,
    text="A point fixed by two group elements is fixed by their product.",
    hyps=[HB, HP],
    concl=f"|- ( {PBC} -> ( {fb('B')} i^i {fb('C')} ) C_ {fb(BC)} )",
    steps=[
        ("i", "inrab", "",
         f"|- ( {fb('B')} i^i {fb('C')} ) = "
         "{ u e. Y | ( ( B .(+) u ) = u /\\ ( C .(+) u ) = u ) }"),
        ("ga", "simpll1", "", f"|- ( {CTX} -> {GA} )"),
        ("bx", "simpll2", "", f"|- ( {CTX} -> B e. X )"),
        ("cx", "simpll3", "", f"|- ( {CTX} -> C e. X )"),
        ("uy", "simplr", "", f"|- ( {CTX} -> u e. Y )"),
        ("ai", "gaass", "b p",
         f"|- ( ( {GA} /\\ ( B e. X /\\ C e. X /\\ u e. Y ) ) -> "
         f"( {BC} .(+) u ) = ( B .(+) ( C .(+) u ) ) )"),
        ("a", "syl13anc", "ga bx cx uy ai"),
        ("c", "simprr", "", f"|- ( {CTX} -> ( C .(+) u ) = u )"),
        ("c2", "oveq2d", "c",
         f"|- ( {CTX} -> ( B .(+) ( C .(+) u ) ) = ( B .(+) u ) )"),
        ("bb", "simprl", "", f"|- ( {CTX} -> ( B .(+) u ) = u )"),
        ("e", "3eqtrd", "a c2 bb", f"|- ( {CTX} -> ( {BC} .(+) u ) = u )"),
        ("e2", "ex", "e"),
        ("s", "ss2rabdv", "e2",
         f"|- ( {PBC} -> {{ u e. Y | ( ( B .(+) u ) = u /\\ "
         f"( C .(+) u ) = u ) }} C_ {fb(BC)} )"),
        ("qed", "eqsstrid", "i s"),
    ],
)

BA = "( B .(+) A )"
PBA = f"( {GA} /\\ ( B e. X /\\ A e. Y ) )"
gafxbyga = dict(
    label="gafxbyga", lean="MulAction.smul__mem__fixedBy__iff__mem__fixedBy",
    module=GFIX,
    text="Acting with a group element keeps a point in the set of points "
    "fixed by that element, and only points of this set are mapped into it.",
    hyps=[HB],
    concl=f"|- ( {PBA} -> ( {BA} e. {fb('B')} <-> A e. {fb('B')} ) )",
    steps=[
        ("ga", "simpl", "", f"|- ( {PBA} -> {GA} )"),
        ("bx", "simprl", "", f"|- ( {PBA} -> B e. X )"),
        ("ay", "simprr", "", f"|- ( {PBA} -> A e. Y )"),
        ("fi", "gaf", "b", f"|- ( {GA} -> .(+) : ( X X. Y ) --> Y )"),
        ("f", "syl", "ga fi"),
        ("c", "fovcdmd", "f bx ay", f"|- ( {PBA} -> {BA} e. Y )"),
        ("l1", "oveq2", "", f"|- ( u = {BA} -> ( B .(+) u ) = ( B .(+) {BA} ) )"),
        ("l2", "id", "", f"|- ( u = {BA} -> u = {BA} )"),
        ("l3", "eqeq12d", "l1 l2",
         f"|- ( u = {BA} -> ( ( B .(+) u ) = u <-> "
         f"( B .(+) {BA} ) = {BA} ) )"),
        ("l4", "elrab3", "l3",
         f"|- ( {BA} e. Y -> ( {BA} e. {fb('B')} <-> "
         f"( B .(+) {BA} ) = {BA} ) )"),
        ("l", "syl", "c l4"),
        ("m1", "oveq2", "", "|- ( u = A -> ( B .(+) u ) = ( B .(+) A ) )"),
        ("m2", "id", "", "|- ( u = A -> u = A )"),
        ("m3", "eqeq12d", "m1 m2",
         "|- ( u = A -> ( ( B .(+) u ) = u <-> ( B .(+) A ) = A ) )"),
        ("m4", "elrab3", "m3",
         f"|- ( A e. Y -> ( A e. {fb('B')} <-> ( B .(+) A ) = A ) )"),
        ("m", "syl", "ay m4"),
        ("ki", "galcan", "b",
         f"|- ( ( {GA} /\\ ( B e. X /\\ {BA} e. Y /\\ A e. Y ) ) -> "
         f"( ( B .(+) {BA} ) = ( B .(+) A ) <-> {BA} = A ) )"),
        ("k", "syl13anc", "ga bx c ay ki"),
        ("qed", "3bitr4d", "k l m"),
    ],
)

NBA = f"( {NBX} .(+) A )"
gafxbyga2 = dict(
    label="gafxbyga2",
    lean="MulAction.smul__inv__mem__fixedBy__iff__mem__fixedBy", module=GFIX,
    text="Acting with the inverse of a group element keeps a point in the "
    "set of points fixed by that element, and only points of this set are "
    "mapped into it.",
    hyps=[HB, HN],
    concl=f"|- ( {PBA} -> ( {NBA} e. {fb('B')} <-> A e. {fb('B')} ) )",
    steps=[
        ("ga", "simpl", "", f"|- ( {PBA} -> {GA} )"),
        ("bx", "simprl", "", f"|- ( {PBA} -> B e. X )"),
        ("ay", "simprr", "", f"|- ( {PBA} -> A e. Y )"),
        ("gi", "gagrp", "", f"|- ( {GA} -> G e. Grp )"),
        ("g", "syl", "ga gi"),
        ("nxi", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ B e. X ) -> {NBX} e. X )"),
        ("nx", "syl2anc", "g bx nxi"),
        ("pa", "jca", "nx ay", f"|- ( {PBA} -> ( {NBX} e. X /\\ A e. Y ) )"),
        ("pb", "jca", "ga pa",
         f"|- ( {PBA} -> ( {GA} /\\ ( {NBX} e. X /\\ A e. Y ) ) )"),
        ("si", "gafxbyga", "b",
         f"|- ( ( {GA} /\\ ( {NBX} e. X /\\ A e. Y ) ) -> "
         f"( {NBA} e. {fb(NBX)} <-> A e. {fb(NBX)} ) )"),
        ("s", "syl", "pb si"),
        ("vi", "gafxbyinv", "b n", f"|- ( {PB} -> {fb(NBX)} = {fb('B')} )"),
        ("v", "syl2anc", "ga bx vi"),
        ("v1", "eleq2d", "v",
         f"|- ( {PBA} -> ( {NBA} e. {fb(NBX)} <-> {NBA} e. {fb('B')} ) )"),
        ("v2", "eleq2d", "v",
         f"|- ( {PBA} -> ( A e. {fb(NBX)} <-> A e. {fb('B')} ) )"),
        ("qed", "3bitr3d", "s v1 v2"),
    ],
)

IIN = f"|^|_ h e. X {fb('h')}"
gafxiin = dict(
    label="gafxiin", lean="MulAction.fixed__eq__iInter__fixedBy", module=GDEFS,
    text="The set ` Z ` of points fixed by every group element, written as "
    "in ~ sylow2a , is the intersection of the sets of points fixed by each "
    "group element.",
    hyps=[HB, HZ],
    concl=f"|- ( {GA} -> Z = {IIN} )",
    steps=[
        ("gi", "gagrp", "", f"|- ( {GA} -> G e. Grp )"),
        ("ni", "grpbn0", "b", "|- ( G e. Grp -> X =/= (/) )"),
        ("n", "syl", "gi ni"),
        ("ri", "iinrab", "", f"|- ( X =/= (/) -> {IIN} = {ZRAB} )"),
        ("r", "syl", "n ri"),
        ("qed", "eqtr4id", "z r"),
    ],
)

gaorbdisj = dict(
    label="gaorbdisj", lean="MulAction.orbit.eq__or__disjoint", module=GBLOCKS,
    text="Two orbits are either equal or disjoint.",
    hyps=[HO, HB],
    concl=f"|- ( {GA} -> ( {OA} = [ B ] .~ \\/ "
    f"( {OA} i^i [ B ] .~ ) = (/) ) )",
    steps=[
        ("e", "gaorber", "o b", f"|- ( {GA} -> .~ Er Y )"),
        ("di", "erdisj", "",
         f"|- ( .~ Er Y -> ( {OA} = [ B ] .~ \\/ "
         f"( {OA} i^i [ B ] .~ ) = (/) ) )"),
        ("qed", "syl", "e di"),
    ],
)

HF = ("f", "|- F = ( x e. X , y e. X |-> ( x .+ y ) )")
HOF = ("o", "|- .~ = { <. x , y >. | "
       "( { x , y } C_ X /\\ E. g e. X ( g F x ) = y ) }")
Q = "( G e. Grp /\\ A e. X )"
QW = f"( {Q} /\\ w e. X )"
MW = "( w ( -g ` G ) A )"
gaidorb = dict(
    label="gaidorb", lean="MulAction.Regular.isPretransitive", module=APRE,
    text="The left regular action of a group on itself, as in ~ gaid2 , is "
    "transitive: the orbit of every element is the whole group.",
    hyps=[HB, HP, HF, HOF],
    concl=f"|- ( {Q} -> {OA} = X )",
    steps=[
        ("gi", "gaid2", "b p f", "|- ( G e. Grp -> F e. ( G GrpAct X ) )"),
        ("ga", "adantr", "gi", f"|- ( {Q} -> F e. ( G GrpAct X ) )"),
        ("eri", "gaorber", "o b", "|- ( F e. ( G GrpAct X ) -> .~ Er X )"),
        ("er", "syl", "ga eri"),
        ("ss", "ecss", "er", f"|- ( {Q} -> {OA} C_ X )"),
        ("g1", "simpll", "", f"|- ( {QW} -> G e. Grp )"),
        ("a1", "simplr", "", f"|- ( {QW} -> A e. X )"),
        ("w1", "simpr", "", f"|- ( {QW} -> w e. X )"),
        ("meq", "eqid", "", "|- ( -g ` G ) = ( -g ` G )"),
        ("mi", "grpsubcl", "b meq",
         f"|- ( ( G e. Grp /\\ w e. X /\\ A e. X ) -> {MW} e. X )",
         ),
        ("m", "syl3anc", "g1 w1 a1 mi"),
        ("vo", "oveq12", "",
         f"|- ( ( x = {MW} /\\ y = A ) -> ( x .+ y ) = ( {MW} .+ A ) )"),
        ("vx", "ovex", "", f"|- ( {MW} .+ A ) e. _V"),
        ("vi", "ovmpoa", "vo f vx",
         f"|- ( ( {MW} e. X /\\ A e. X ) -> ( {MW} F A ) = ( {MW} .+ A ) )"),
        ("v", "syl2anc", "m a1 vi"),
        ("ni", "grpnpcan", "b p meq",
         f"|- ( ( G e. Grp /\\ w e. X /\\ A e. X ) -> ( {MW} .+ A ) = w )"),
        ("n", "syl3anc", "g1 w1 a1 ni"),
        ("vn", "eqtrd", "v n", f"|- ( {QW} -> ( {MW} F A ) = w )"),
        ("x1", "oveq1", "", f"|- ( h = {MW} -> ( h F A ) = ( {MW} F A ) )"),
        ("x2", "eqeq1d", "x1",
         f"|- ( h = {MW} -> ( ( h F A ) = w <-> ( {MW} F A ) = w ) )"),
        ("x3", "rspcev", "x2",
         f"|- ( ( {MW} e. X /\\ ( {MW} F A ) = w ) -> "
         "E. h e. X ( h F A ) = w )"),
        ("x", "syl2anc", "m vn x3"),
        ("oi", "gaorbel", "o b",
         f"|- ( ( F e. ( G GrpAct X ) /\\ A e. X ) -> "
         f"( w e. {OA} <-> E. h e. X ( h F A ) = w ) )"),
        ("ga2", "adantr", "ga", f"|- ( {QW} -> F e. ( G GrpAct X ) )"),
        ("o2", "syl2anc", "ga2 a1 oi"),
        ("e", "mpbird", "x o2", f"|- ( {QW} -> w e. {OA} )"),
        ("ss2", "ex", "e", f"|- ( {Q} -> ( w e. X -> w e. {OA} ) )"),
        ("ss3", "ssrdv", "ss2", f"|- ( {Q} -> X C_ {OA} )"),
        ("qed", "eqssd", "ss ss3"),
    ],
)

ALL = [gafxorb, gafxsn, gafxhash, gafxsta, gafxby1, gafxbyinv, gafxbymul,
       gafxbyga, gafxbyga2, gafxiin, gaorbdisj, gaidorb]


def used(theorem):
    """Returns distinct variable lines for the variables a theorem uses."""
    toks = set(theorem["concl"].split())
    for _, stmt in theorem["hyps"]:
        toks |= set(stmt.split())
    return dvs([v for v in VARS if v in toks])


for t in ALL:
    t["dvlines"] = used(t)
