"""Conjugation and commuting rules for normal subgroups from Mathlib."""
AUTHOR = "opus"
SDEFS = "Mathlib.Algebra.Group.Subgroup.Defs"
SBASIC = "Mathlib.Algebra.Group.Subgroup.Basic"
NS = "S e. ( NrmSGrp ` G )"
NT = "T e. ( NrmSGrp ` G )"
BG = "( Base ` G )"
MG = "( -g ` G )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def sub(a, b):
    """Returns the group difference of two expressions."""
    return f"( {a} {MG} {b} )"


C1 = f"( {NS} /\\ A e. X /\\ B e. S )"
NA = "( N ` A )"
NAB = f"( {NA} .+ B )"
nsgconj2 = dict(
    label="nsgconj2", lean="Subgroup.Normal.conj__mem'", module=SDEFS,
    text="The conjugation of an element of a normal subgroup by the inverse "
    "of an element is in the subgroup.  Compare ~ nsgconj .",
    hyps=[("x", "|- X = ( Base ` G )"), ("p", "|- .+ = ( +g ` G )"),
          ("n", "|- N = ( invg ` G )")],
    concl=f"|- ( {C1} -> ( {NAB} .+ A ) e. S )",
    steps=[
        eqid("m", MG),
        ("s", "simp1", "", f"|- ( {C1} -> {NS} )"),
        ("a", "simp2", "", f"|- ( {C1} -> A e. X )"),
        ("b", "simp3", "", f"|- ( {C1} -> B e. S )"),
        ("sgi", "nsgsubg", "", f"|- ( {NS} -> S e. ( SubGrp ` G ) )"),
        ("sg", "syl", "s sgi"),
        ("gi", "subgrcl", "", "|- ( S e. ( SubGrp ` G ) -> G e. Grp )"),
        ("g", "syl", "sg gi"),
        ("nai", "grpinvcl", "x n",
         f"|- ( ( G e. Grp /\\ A e. X ) -> {NA} e. X )"),
        ("na", "syl2anc", "g a nai"),
        ("ci", "nsgconj", "x p m",
         f"|- ( ( {NS} /\\ {NA} e. X /\\ B e. S ) -> "
         f"{sub(NAB, NA)} e. S )"),
        ("c", "syl3anc", "s na b ci"),
        ("ssi", "subgss", "x", "|- ( S e. ( SubGrp ` G ) -> S C_ X )"),
        ("ss", "syl", "sg ssi"),
        ("bx", "sseldd", "ss b"),
        ("abi", "grpcl", "x p",
         f"|- ( ( G e. Grp /\\ {NA} e. X /\\ B e. X ) -> {NAB} e. X )"),
        ("ab", "syl3anc", "g na bx abi"),
        ("e", "grpsubinv", "x p m n g ab a",
         f"|- ( {C1} -> {sub(NAB, NA)} = ( {NAB} .+ A ) )"),
        ("qed", "eqeltrrd", "e c"),
    ],
)

DIS = "( S i^i T ) = { .0. }"
C2 = f"( ( {NS} /\\ {NT} /\\ {DIS} ) /\\ ( A e. S /\\ B e. T ) )"
AB = "( A .+ B )"
D1 = sub(AB, "A")
D = sub(D1, "B")
BA = sub("B", "A")
NG = "( ( invg ` G ) ` A )"
BNA = f"( B .+ {NG} )"
E = sub(BNA, "B")
nsgcom = dict(
    label="nsgcom", lean="Subgroup.commute__of__normal__of__disjoint",
    module=SBASIC,
    text="Elements of two normal subgroups which intersect only in the "
    "identity commute.",
    hyps=[("p", "|- .+ = ( +g ` G )"), ("z", "|- .0. = ( 0g ` G )")],
    concl=f"|- ( {C2} -> {AB} = ( B .+ A ) )",
    steps=[
        eqid("x", BG),
        eqid("m", MG),
        eqid("n", "( invg ` G )"),
        ("s", "simpl1", "", f"|- ( {C2} -> {NS} )"),
        ("t", "simpl2", "", f"|- ( {C2} -> {NT} )"),
        ("d", "simpl3", "", f"|- ( {C2} -> {DIS} )"),
        ("a", "simprl", "", f"|- ( {C2} -> A e. S )"),
        ("b", "simprr", "", f"|- ( {C2} -> B e. T )"),
        ("sgi", "nsgsubg", "", f"|- ( {NS} -> S e. ( SubGrp ` G ) )"),
        ("sg", "syl", "s sgi"),
        ("tgi", "nsgsubg", "", f"|- ( {NT} -> T e. ( SubGrp ` G ) )"),
        ("tg", "syl", "t tgi"),
        ("gi", "subgrcl", "", "|- ( S e. ( SubGrp ` G ) -> G e. Grp )"),
        ("g", "syl", "sg gi"),
        ("ssi", "subgss", "x", f"|- ( S e. ( SubGrp ` G ) -> S C_ {BG} )"),
        ("ss", "syl", "sg ssi"),
        ("tsi", "subgss", "x", f"|- ( T e. ( SubGrp ` G ) -> T C_ {BG} )"),
        ("ts", "syl", "tg tsi"),
        ("ax", "sseldd", "ss a"),
        ("bx", "sseldd", "ts b"),
        # The commutator lies in T.
        ("c1i", "nsgconj", "x p m",
         f"|- ( ( {NT} /\\ A e. {BG} /\\ B e. T ) -> {D1} e. T )"),
        ("c1", "syl3anc", "t ax b c1i"),
        ("c2i", "subgsubcl", "m",
         f"|- ( ( T e. ( SubGrp ` G ) /\\ {D1} e. T /\\ B e. T ) -> "
         f"{D} e. T )"),
        ("dt", "syl3anc", "tg c1 b c2i"),
        # The commutator lies in S.
        ("nsi", "subginvcl", "n",
         f"|- ( ( S e. ( SubGrp ` G ) /\\ A e. S ) -> {NG} e. S )"),
        ("ns", "syl2anc", "sg a nsi"),
        ("c3i", "nsgconj", "x p m",
         f"|- ( ( {NS} /\\ B e. {BG} /\\ {NG} e. S ) -> {E} e. S )"),
        ("c3", "syl3anc", "s bx ns c3i"),
        ("c4i", "subgcl", "p",
         f"|- ( ( S e. ( SubGrp ` G ) /\\ A e. S /\\ {E} e. S ) -> "
         f"( A .+ {E} ) e. S )"),
        ("c4", "syl3anc", "sg a c3 c4i"),
        ("e1i", "grpaddsubass", "x p m",
         f"|- ( ( G e. Grp /\\ ( A e. {BG} /\\ B e. {BG} /\\ A e. {BG} ) ) "
         f"-> {D1} = ( A .+ {BA} ) )"),
        ("e1", "syl13anc", "g ax bx ax e1i"),
        ("e2", "oveq1d", "e1", f"|- ( {C2} -> {D} = {sub(f'( A .+ {BA} )', 'B')} )"),
        ("bai", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ B e. {BG} /\\ A e. {BG} ) -> {BA} e. {BG} )"),
        ("ba", "syl3anc", "g bx ax bai"),
        ("e3i", "grpaddsubass", "x p m",
         f"|- ( ( G e. Grp /\\ ( A e. {BG} /\\ {BA} e. {BG} /\\ B e. {BG} ) ) "
         f"-> {sub(f'( A .+ {BA} )', 'B')} = ( A .+ {sub(BA, 'B')} ) )"),
        ("e3", "syl13anc", "g ax ba bx e3i"),
        ("e4i", "grpsubval", "x p n m",
         f"|- ( ( B e. {BG} /\\ A e. {BG} ) -> {BA} = {BNA} )"),
        ("e4", "syl2anc", "bx ax e4i"),
        ("e5", "oveq1d", "e4", f"|- ( {C2} -> {sub(BA, 'B')} = {E} )"),
        ("e6", "oveq2d", "e5",
         f"|- ( {C2} -> ( A .+ {sub(BA, 'B')} ) = ( A .+ {E} ) )"),
        ("e7", "3eqtrd", "e2 e3 e6"),
        ("ds", "eqeltrd", "e7 c4"),
        # So it is the identity.
        ("di", "elind", "ds dt", f"|- ( {C2} -> {D} e. ( S i^i T ) )"),
        ("dz", "eleqtrd", "di d"),
        ("d0i", "elsni", "", f"|- ( {D} e. {{ .0. }} -> {D} = .0. )"),
        ("d0", "syl", "dz d0i"),
        ("abx", "grpcl", "x p",
         f"|- ( ( G e. Grp /\\ A e. {BG} /\\ B e. {BG} ) -> {AB} e. {BG} )"),
        ("ab", "syl3anc", "g ax bx abx"),
        ("d1i", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ {AB} e. {BG} /\\ A e. {BG} ) -> "
         f"{D1} e. {BG} )"),
        ("d1x", "syl3anc", "g ab ax d1i"),
        ("f1i", "grpsubeq0", "x z m",
         f"|- ( ( G e. Grp /\\ {D1} e. {BG} /\\ B e. {BG} ) -> "
         f"( {D} = .0. <-> {D1} = B ) )"),
        ("f1", "syl3anc", "g d1x bx f1i"),
        ("f2", "mpbid", "d0 f1"),
        ("f3i", "grpsubadd", "x p m",
         f"|- ( ( G e. Grp /\\ ( {AB} e. {BG} /\\ A e. {BG} /\\ "
         f"B e. {BG} ) ) -> ( {D1} = B <-> ( B .+ A ) = {AB} ) )"),
        ("f3", "syl13anc", "g ab ax bx f3i"),
        ("f4", "mpbid", "f2 f3"),
        ("qed", "eqcomd", "f4"),
    ],
)

ALL = [nsgconj2, nsgcom]
