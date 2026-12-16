"""Normal subgroups as subgroups whose left and right cosets agree."""
AUTHOR = "opus"
CBASIC = "Mathlib.GroupTheory.Coset.Basic"
HB = ("b", "|- B = ( Base ` G )")
HS = ("s", "|- .(+) = ( LSSum ` G )")
SG = "S e. ( SubGrp ` G )"
NS = "S e. ( NrmSGrp ` G )"
PG = "( +g ` G )"
IG = "( invg ` G )"
AL = "A. x e. B ( { x } .(+) S ) = ( S .(+) { x } )"
PH = f"( {SG} /\\ {AL} )"
Q = f"( {PH} /\\ ( u e. B /\\ v e. B ) )"
NU = f"( {IG} ` u )"
NNU = f"( {IG} ` {NU} )"
LC = f"( {{ {NU} }} .(+) S )"
RC = f"( S .(+) {{ {NU} }} )"
UV = f"( u {PG} v )"
VU = f"( v {PG} u )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


lsmsnnsg = dict(
    label="lsmsnnsg", lean="normal__of__eq__cosets", module=CBASIC,
    text="A subgroup whose left and right cosets by every element agree is "
    "normal.  This is the converse of ~ lsmsncom .",
    dvlines=dvs(("u", "v", "x"), ("B", "G", "S", ".(+)")),
    hyps=[HB, HS],
    concl=f"|- ( {PH} -> {NS} )",
    steps=[
        eqid("p", PG),
        eqid("n", IG),
        ("sg", "simpll", "", f"|- ( {Q} -> {SG} )"),
        ("al", "simplr", "", f"|- ( {Q} -> {AL} )"),
        ("u", "simprl", "", f"|- ( {Q} -> u e. B )"),
        ("v", "simprr", "", f"|- ( {Q} -> v e. B )"),
        ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", "sg gi"),
        ("ssi", "subgss", "b", f"|- ( {SG} -> S C_ B )"),
        ("ss", "syl", "sg ssi"),
        ("nui", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ u e. B ) -> {NU} e. B )"),
        ("nu", "syl2anc", "g u nui"),
        ("x1", "sneq", "", f"|- ( x = {NU} -> {{ x }} = {{ {NU} }} )"),
        ("x2", "oveq1d", "x1",
         f"|- ( x = {NU} -> ( {{ x }} .(+) S ) = {LC} )"),
        ("x3", "oveq2d", "x1",
         f"|- ( x = {NU} -> ( S .(+) {{ x }} ) = {RC} )"),
        ("x4", "eqeq12d", "x2 x3"),
        ("eq", "rspcdva", "x4 al nu", f"|- ( {Q} -> {LC} = {RC} )"),
        ("el", "eleq2d", "eq", f"|- ( {Q} -> ( v e. {LC} <-> v e. {RC} ) )"),
        ("ii", "grpinvinv", "b n",
         f"|- ( ( G e. Grp /\\ u e. B ) -> {NNU} = u )"),
        ("i", "syl2anc", "g u ii"),
        ("l1i", "lsmsnel1", "b p n s",
         f"|- ( ( G e. Grp /\\ S C_ B /\\ {NU} e. B ) -> ( v e. {LC} <-> "
         f"( v e. B /\\ ( {NNU} {PG} v ) e. S ) ) )"),
        ("l1", "syl3anc", "g ss nu l1i"),
        ("l2", "oveq1d", "i", f"|- ( {Q} -> ( {NNU} {PG} v ) = {UV} )"),
        ("l3", "eleq1d", "l2",
         f"|- ( {Q} -> ( ( {NNU} {PG} v ) e. S <-> {UV} e. S ) )"),
        ("l4", "anbi2d", "l3",
         f"|- ( {Q} -> ( ( v e. B /\\ ( {NNU} {PG} v ) e. S ) <-> "
         f"( v e. B /\\ {UV} e. S ) ) )"),
        ("l5", "bitrd", "l1 l4"),
        ("l6", "biantrurd", "v",
         f"|- ( {Q} -> ( {UV} e. S <-> ( v e. B /\\ {UV} e. S ) ) )"),
        ("l7", "bitr4d", "l5 l6"),
        ("r1i", "lsmsnel2", "b p n s",
         f"|- ( ( G e. Grp /\\ S C_ B /\\ {NU} e. B ) -> ( v e. {RC} <-> "
         f"( v e. B /\\ ( v {PG} {NNU} ) e. S ) ) )"),
        ("r1", "syl3anc", "g ss nu r1i"),
        ("r2", "oveq2d", "i", f"|- ( {Q} -> ( v {PG} {NNU} ) = {VU} )"),
        ("r3", "eleq1d", "r2",
         f"|- ( {Q} -> ( ( v {PG} {NNU} ) e. S <-> {VU} e. S ) )"),
        ("r4", "anbi2d", "r3",
         f"|- ( {Q} -> ( ( v e. B /\\ ( v {PG} {NNU} ) e. S ) <-> "
         f"( v e. B /\\ {VU} e. S ) ) )"),
        ("r5", "bitrd", "r1 r4"),
        ("r6", "biantrurd", "v",
         f"|- ( {Q} -> ( {VU} e. S <-> ( v e. B /\\ {VU} e. S ) ) )"),
        ("r7", "bitr4d", "r5 r6"),
        ("c", "3bitr3d", "el l7 r7"),
        ("all", "ralrimivva", "c",
         f"|- ( {PH} -> A. u e. B A. v e. B ( {UV} e. S <-> {VU} e. S ) )"),
        ("sg0", "simpl", "", f"|- ( {PH} -> {SG} )"),
        ("j", "jca", "sg0 all"),
        ("isi", "isnsg", "b p",
         f"|- ( {NS} <-> ( {SG} /\\ "
         f"A. u e. B A. v e. B ( {UV} e. S <-> {VU} e. S ) ) )"),
        ("qed", "sylibr", "j isi"),
    ],
)

C1 = f"( {NS} /\\ x e. B )"
nsglsmsn = dict(
    label="nsglsmsn", lean="normal__iff__eq__cosets", module=CBASIC,
    text="A subgroup is normal iff its left and right cosets by every "
    "element agree.  Compare ~ isnsg .",
    dvlines=dvs(("x",), ("B", "G", "S", ".(+)")),
    hyps=[HB, HS],
    concl=f"|- ( {NS} <-> {PH} )",
    steps=[
        ("sg", "nsgsubg", "", f"|- ( {NS} -> {SG} )"),
        ("ci", "lsmsncom", "b s",
         f"|- ( {C1} -> ( {{ x }} .(+) S ) = ( S .(+) {{ x }} ) )"),
        ("c", "ralrimiva", "ci", f"|- ( {NS} -> {AL} )"),
        ("f", "jca", "sg c"),
        ("r", "lsmsnnsg", "b s", f"|- ( {PH} -> {NS} )"),
        ("qed", "impbii", "f r"),
    ],
)

ALL = [lsmsnnsg, nsglsmsn]
