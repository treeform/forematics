"""Dense sets in extended metric spaces as unions of balls, from Mathlib."""
AUTHOR = "opus"
PDEFS = "Mathlib.Topology.MetricSpace.Pseudo.Defs"
XM = "D e. ( *Met ` X )"
HD = f"( {XM} /\\ S C_ X )"
CLS = "( ( cls ` J ) ` S )"
BX = "( x ( ball ` D ) r )"
BC = "( c ( ball ` D ) r )"
U = f"U_ c e. S {BC}"
NE = f"( {BX} i^i S ) =/= (/)"
C1 = f"( {HD} /\\ r e. RR+ )"
C2 = f"( {C1} /\\ c e. S )"
C3 = f"( {C1} /\\ x e. X )"
C4 = f"( {C3} /\\ c e. S )"

metdensiun = dict(
    label="metdensiun", lean="Metric.dense__iff__iUnion__ball", module=PDEFS,
    text="A subset of a metric space is dense iff for every positive radius "
    "the balls around its points cover the space.  Compare ~ metdens .",
    hyps=[("1", "|- J = ( MetOpen ` D )")],
    dvlines=["$d c r x D $.  $d c r x J $.  $d c r x S $.  $d c r x X $.",
             "$d c r x $."],
    concl=f"|- ( {HD} -> ( {CLS} = X <-> A. r e. RR+ {U} = X ) )",
    steps=[
        ("m", "metdens", "1", f"|- ( {HD} -> ( {CLS} = X <-> "
         f"A. x e. X A. r e. RR+ {NE} ) )"),
        ("rc", "ralcom", "", f"|- ( A. x e. X A. r e. RR+ {NE} <-> "
         f"A. r e. RR+ A. x e. X {NE} )"),
        ("m2", "bitrdi", "m rc"),
        ("dd", "simpl", "", f"|- ( {HD} -> {XM} )"),
        ("sx", "simpr", "", f"|- ( {HD} -> S C_ X )"),
        ("d2", "ad2antrr", "dd", f"|- ( {C2} -> {XM} )"),
        ("s2", "ad2antrr", "sx", f"|- ( {C2} -> S C_ X )"),
        ("c2", "simpr", "", f"|- ( {C2} -> c e. S )"),
        ("cx2", "sseldd", "s2 c2"),
        ("r2", "simplr", "", f"|- ( {C2} -> r e. RR+ )"),
        ("rx2", "rpxrd", "r2"),
        ("bi", "blssm", "", f"|- ( ( {XM} /\\ c e. X /\\ r e. RR* ) -> "
         f"{BC} C_ X )"),
        ("b2", "syl3anc", "d2 cx2 rx2 bi"),
        ("ub", "ralrimiva", "b2"),
        ("ui", "iunss", "", f"|- ( {U} C_ X <-> A. c e. S {BC} C_ X )"),
        ("us", "sylibr", "ub ui"),
        ("bt", "biantrurd", "us", f"|- ( {C1} -> ( X C_ {U} <-> "
         f"( {U} C_ X /\\ X C_ {U} ) ) )"),
        ("eq", "eqss", "", f"|- ( {U} = X <-> ( {U} C_ X /\\ X C_ {U} ) )"),
        ("t1", "bitr4di", "bt eq"),
        ("d4", "ad3antrrr", "dd", f"|- ( {C4} -> {XM} )"),
        ("s4", "ad3antrrr", "sx", f"|- ( {C4} -> S C_ X )"),
        ("c4", "simpr", "", f"|- ( {C4} -> c e. S )"),
        ("cx4", "sseldd", "s4 c4"),
        ("r4", "simpllr", "", f"|- ( {C4} -> r e. RR+ )"),
        ("rx4", "rpxrd", "r4"),
        ("x4", "simplr", "", f"|- ( {C4} -> x e. X )"),
        ("ci", "blcom", "", f"|- ( ( ( {XM} /\\ r e. RR* ) /\\ ( x e. X /\\ "
         f"c e. X ) ) -> ( c e. {BX} <-> x e. {BC} ) )"),
        ("c5", "syl22anc", "d4 rx4 x4 cx4 ci"),
        ("re", "rexbidva", "c5"),
        ("in", "inn0", "", f"|- ( ( S i^i {BX} ) =/= (/) <-> "
         f"E. c e. S c e. {BX} )"),
        ("ic", "incom", "", f"|- ( {BX} i^i S ) = ( S i^i {BX} )"),
        ("icn", "neeq1i", "ic", f"|- ( {NE} <-> ( S i^i {BX} ) =/= (/) )"),
        ("bb", "bitri", "icn in"),
        ("e1", "bitrid", "bb re"),
        ("el", "eliun", "", f"|- ( x e. {U} <-> E. c e. S x e. {BC} )"),
        ("e2", "bitr4di", "e1 el"),
        ("ra", "ralbidva", "e2"),
        ("ds", "dfss3", "", f"|- ( X C_ {U} <-> A. x e. X x e. {U} )"),
        ("e3", "bitr4di", "ra ds"),
        ("e4", "bitrd", "e3 t1"),
        ("rr", "ralbidva", "e4"),
        ("qed", "bitrd", "m2 rr"),
    ],
)

ALL = [metdensiun]
