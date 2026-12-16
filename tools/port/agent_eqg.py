"""Equality of left cosets and the quotient map from Mathlib."""
AUTHOR = "opus"
CDEFS = "Mathlib.GroupTheory.Coset.Defs"
QDEFS = "Mathlib.GroupTheory.QuotientGroup.Defs"
SG = "S e. ( SubGrp ` G )"
NS = "S e. ( NrmSGrp ` G )"
HB = ("b", "|- B = ( Base ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HN = ("n", "|- N = ( invg ` G )")
HR = ("r", "|- .~ = ( G ~QG S )")
PG = "( +g ` G )"
IG = "( invg ` G )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def ec(a):
    """Returns the left coset of an element."""
    return f"[ {a} ] .~"


def inv(a):
    """Returns the inverse of an element."""
    return f"( N ` {a} )"


def grp(ctx, sg):
    """Returns steps deriving the group and the subset from a subgroup."""
    return [
        ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", f"{sg} gi", f"|- ( {ctx} -> G e. Grp )"),
        ("ssi", "subgss", "b", f"|- ( {SG} -> S C_ B )"),
        ("ss", "syl", f"{sg} ssi", f"|- ( {ctx} -> S C_ B )"),
    ]


C3 = f"( {SG} /\\ X e. B /\\ Y e. B )"
T = f"( {inv('X')} .+ Y ) e. S"
eqgeq = dict(
    label="eqgeq", lean="QuotientGroup.eq", module=CDEFS,
    text="Two left cosets of a subgroup are equal iff the inverse of the "
    "first representative plus the second one is in the subgroup.  "
    "Compare ~ qusecsub for abelian groups.",
    hyps=[HB, HP, HN, HR],
    concl=f"|- ( {C3} -> ( {ec('X')} = {ec('Y')} <-> {T} ) )",
    steps=[
        ("s", "simp1", "", f"|- ( {C3} -> {SG} )"),
        ("x", "simp2", "", f"|- ( {C3} -> X e. B )"),
        ("xy", "3simpc", "", f"|- ( {C3} -> ( X e. B /\\ Y e. B ) )"),
        *grp(C3, "s"),
        ("eri", "eqger", "b r", f"|- ( {SG} -> .~ Er B )"),
        ("er", "syl", "s eri"),
        ("th", "erth", "er x",
         f"|- ( {C3} -> ( X .~ Y <-> {ec('X')} = {ec('Y')} ) )"),
        ("vi", "eqgval", "b n p r",
         f"|- ( ( G e. Grp /\\ S C_ B ) -> ( X .~ Y <-> "
         f"( X e. B /\\ Y e. B /\\ {T} ) ) )"),
        ("v", "syl2anc", "g ss vi"),
        ("an", "df-3an", "",
         f"|- ( ( X e. B /\\ Y e. B /\\ {T} ) <-> "
         f"( ( X e. B /\\ Y e. B ) /\\ {T} ) )"),
        ("v2", "bitrdi", "v an"),
        ("bt", "biantrurd", "xy",
         f"|- ( {C3} -> ( {T} <-> ( ( X e. B /\\ Y e. B ) /\\ {T} ) ) )"),
        ("v3", "bitr4d", "v2 bt"),
        ("qed", "bitr3d", "th v3"),
    ],
)

M3 = "( ( -g ` G ) ` X )"
eqgeqsub = dict(
    label="eqgeqsub", lean="QuotientGroup.eq__iff__div__mem", module=QDEFS,
    text="Two left cosets of a normal subgroup are equal iff the difference "
    "of their representatives is in the subgroup.  Compare ~ eqgeq and "
    "~ qusecsub .",
    hyps=[HB, ("m", "|- .- = ( -g ` G )"), HR],
    concl=f"|- ( ( {NS} /\\ X e. B /\\ Y e. B ) -> "
    f"( {ec('X')} = {ec('Y')} <-> ( X .- Y ) e. S ) )",
    steps=[
        eqid("p", PG),
        eqid("n", IG),
        ("s0", "simp1", "",
         f"|- ( ( {NS} /\\ X e. B /\\ Y e. B ) -> {NS} )"),
        ("si", "nsgsubg", "", f"|- ( {NS} -> {SG} )"),
        ("s", "syl", "s0 si"),
        ("x", "simp2", "", f"|- ( ( {NS} /\\ X e. B /\\ Y e. B ) -> X e. B )"),
        ("y", "simp3", "", f"|- ( ( {NS} /\\ X e. B /\\ Y e. B ) -> Y e. B )"),
        ("e1i", "eqgeq", "b p n r",
         f"|- ( ( {SG} /\\ Y e. B /\\ X e. B ) -> ( {ec('Y')} = {ec('X')} "
         f"<-> ( ( {IG} ` Y ) {PG} X ) e. S ) )"),
        ("e1", "syl3anc", "s y x e1i"),
        ("c", "eqcom", "",
         f"|- ( {ec('X')} = {ec('Y')} <-> {ec('Y')} = {ec('X')} )"),
        ("e2", "bitrid", "c e1"),
        ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", "s gi"),
        ("nyi", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ Y e. B ) -> ( {IG} ` Y ) e. B )"),
        ("ny", "syl2anc", "g y nyi"),
        ("e3i", "nsgbi", "b p",
         f"|- ( ( {NS} /\\ ( {IG} ` Y ) e. B /\\ X e. B ) -> "
         f"( ( ( {IG} ` Y ) {PG} X ) e. S <-> "
         f"( X {PG} ( {IG} ` Y ) ) e. S ) )"),
        ("e3", "syl3anc", "s0 ny x e3i"),
        ("e4i", "grpsubval", "b p n m",
         f"|- ( ( X e. B /\\ Y e. B ) -> ( X .- Y ) = "
         f"( X {PG} ( {IG} ` Y ) ) )"),
        ("e4", "syl2anc", "x y e4i"),
        ("e5", "eleq1d", "e4",
         f"|- ( ( {NS} /\\ X e. B /\\ Y e. B ) -> ( ( X .- Y ) e. S <-> "
         f"( X {PG} ( {IG} ` Y ) ) e. S ) )"),
        ("e6", "bitrd", "e2 e3"),
        ("qed", "bitr4d", "e6 e5"),
    ],
)

C3S = f"( {SG} /\\ X e. B /\\ Y e. S )"
XY = "( X .+ Y )"
eqgaddec = dict(
    label="eqgaddec", lean="QuotientGroup.mk__mul__of__mem", module=CDEFS,
    text="Adding an element of a subgroup to a representative does not "
    "change its left coset.",
    hyps=[HB, HP, HR],
    concl=f"|- ( {C3S} -> {ec(XY)} = {ec('X')} )",
    steps=[
        eqid("n", IG),
        ("s", "simp1", "", f"|- ( {C3S} -> {SG} )"),
        ("x", "simp2", "", f"|- ( {C3S} -> X e. B )"),
        ("y0", "simp3", "", f"|- ( {C3S} -> Y e. S )"),
        *grp(C3S, "s"),
        ("y", "sseldd", "ss y0", f"|- ( {C3S} -> Y e. B )"),
        ("xyi", "grpcl", "b p",
         f"|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> {XY} e. B )"),
        ("xy", "syl3anc", "g x y xyi"),
        ("e1i", "eqgeq", "b p n r",
         f"|- ( ( {SG} /\\ X e. B /\\ {XY} e. B ) -> "
         f"( {ec('X')} = {ec(XY)} <-> "
         f"( ( {IG} ` X ) .+ {XY} ) e. S ) )"),
        ("e1", "syl3anc", "s x xy e1i"),
        ("e2i", "grpinvmulcanl", "b p n",
         f"|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> "
         f"( ( {IG} ` X ) .+ {XY} ) = Y )"),
        ("e2", "syl3anc", "g x y e2i"),
        ("e3", "eqeltrd", "e2 y0",
         f"|- ( {C3S} -> ( ( {IG} ` X ) .+ {XY} ) e. S )"),
        ("e4", "mpbird", "e3 e1"),
        ("qed", "eqcomd", "e4"),
    ],
)

C4 = f"( {SG} /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"
NXZ = f"( {inv('X')} .+ Z )"
eqgaddecb = dict(
    label="eqgaddecb", lean="QuotientGroup.mk__mul__eq__iff", module=CDEFS,
    text="Move a summand from the representative of one left coset to the "
    "representative of another.",
    hyps=[HB, HP, HN, HR],
    concl=f"|- ( {C4} -> ( {ec(XY)} = {ec('Z')} <-> "
    f"{ec('Y')} = {ec(NXZ)} ) )",
    steps=[
        ("s", "simpl", "", f"|- ( {C4} -> {SG} )"),
        ("x", "simpr1", "", f"|- ( {C4} -> X e. B )"),
        ("y", "simpr2", "", f"|- ( {C4} -> Y e. B )"),
        ("z", "simpr3", "", f"|- ( {C4} -> Z e. B )"),
        *grp(C4, "s"),
        ("xyi", "grpcl", "b p",
         f"|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> {XY} e. B )"),
        ("xy", "syl3anc", "g x y xyi"),
        ("nxi", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ X e. B ) -> {inv('X')} e. B )"),
        ("nx", "syl2anc", "g x nxi"),
        ("nyi", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ Y e. B ) -> {inv('Y')} e. B )"),
        ("ny", "syl2anc", "g y nyi"),
        ("nxzi", "grpcl", "b p",
         f"|- ( ( G e. Grp /\\ {inv('X')} e. B /\\ Z e. B ) -> "
         f"{NXZ} e. B )"),
        ("nxz", "syl3anc", "g nx z nxzi"),
        ("li", "eqgeq", "b p n r",
         f"|- ( ( {SG} /\\ {XY} e. B /\\ Z e. B ) -> "
         f"( {ec(XY)} = {ec('Z')} <-> ( {inv(XY)} .+ Z ) e. S ) )"),
        ("l", "syl3anc", "s xy z li"),
        ("ri", "eqgeq", "b p n r",
         f"|- ( ( {SG} /\\ Y e. B /\\ {NXZ} e. B ) -> "
         f"( {ec('Y')} = {ec(NXZ)} <-> ( {inv('Y')} .+ {NXZ} ) e. S ) )"),
        ("r1", "syl3anc", "s y nxz ri"),
        ("e1i", "grpinvadd", "b p n",
         f"|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> "
         f"{inv(XY)} = ( {inv('Y')} .+ {inv('X')} ) )"),
        ("e1", "syl3anc", "g x y e1i"),
        ("e2", "oveq1d", "e1",
         f"|- ( {C4} -> ( {inv(XY)} .+ Z ) = "
         f"( ( {inv('Y')} .+ {inv('X')} ) .+ Z ) )"),
        ("e3i", "grpass", "b p",
         f"|- ( ( G e. Grp /\\ ( {inv('Y')} e. B /\\ {inv('X')} e. B /\\ "
         f"Z e. B ) ) -> ( ( {inv('Y')} .+ {inv('X')} ) .+ Z ) = "
         f"( {inv('Y')} .+ {NXZ} ) )"),
        ("e3", "syl13anc", "g ny nx z e3i"),
        ("e4", "eqtrd", "e2 e3"),
        ("e5", "eleq1d", "e4",
         f"|- ( {C4} -> ( ( {inv(XY)} .+ Z ) e. S <-> "
         f"( {inv('Y')} .+ {NXZ} ) e. S ) )"),
        ("qed", "3bitr4d", "e5 l r1"),
    ],
)

XZ = "( X .+ Z )"
eqgaddcan = dict(
    label="eqgaddcan", lean="QuotientGroup.mk__mul__left__cancel__iff",
    module=CDEFS,
    text="Cancel a common left summand in the representatives of two left "
    "cosets.",
    hyps=[HB, HP, HR],
    concl=f"|- ( {C4} -> ( {ec(XY)} = {ec(XZ)} <-> {ec('Y')} = {ec('Z')} ) )",
    steps=[
        eqid("n", IG),
        ("s", "simpl", "", f"|- ( {C4} -> {SG} )"),
        ("x", "simpr1", "", f"|- ( {C4} -> X e. B )"),
        ("y", "simpr2", "", f"|- ( {C4} -> Y e. B )"),
        ("z", "simpr3", "", f"|- ( {C4} -> Z e. B )"),
        *grp(C4, "s"),
        ("xzi", "grpcl", "b p",
         f"|- ( ( G e. Grp /\\ X e. B /\\ Z e. B ) -> {XZ} e. B )"),
        ("xz", "syl3anc", "g x z xzi"),
        ("e1i", "eqgaddecb", "b p n r",
         f"|- ( ( {SG} /\\ ( X e. B /\\ Y e. B /\\ {XZ} e. B ) ) -> "
         f"( {ec(XY)} = {ec(XZ)} <-> "
         f"{ec('Y')} = [ ( ( {IG} ` X ) .+ {XZ} ) ] .~ ) )"),
        ("e1", "syl13anc", "s x y xz e1i"),
        ("e2i", "grpinvmulcanl", "b p n",
         f"|- ( ( G e. Grp /\\ X e. B /\\ Z e. B ) -> "
         f"( ( {IG} ` X ) .+ {XZ} ) = Z )"),
        ("e2", "syl3anc", "g x z e2i"),
        ("e3", "eceq1d", "e2",
         f"|- ( {C4} -> [ ( ( {IG} ` X ) .+ {XZ} ) ] .~ = {ec('Z')} )"),
        ("e4", "eqeq2d", "e3",
         f"|- ( {C4} -> ( {ec('Y')} = [ ( ( {IG} ` X ) .+ {XZ} ) ] .~ <-> "
         f"{ec('Y')} = {ec('Z')} ) )"),
        ("qed", "bitrd", "e1 e4"),
    ],
)

XP = "( B X. B )"
C2A = f"( {SG} /\\ .~ = {XP} )"
C2B = f"( {SG} /\\ S = B )"
eqgxpb = dict(
    label="eqgxpb", lean="QuotientGroup.leftRel__eq__top", module=QDEFS,
    text="The left coset equivalence relation of a subgroup relates all "
    "elements iff the subgroup is the whole group.  Compare ~ qusxpid .",
    hyps=[HB, HR],
    concl=f"|- ( {SG} -> ( .~ = {XP} <-> S = B ) )",
    steps=[
        eqid("z", "( 0g ` G )"),
        ("h", "simpr", "", f"|- ( {C2A} -> .~ = {XP} )"),
        ("e1", "eceq2d", "h",
         f"|- ( {C2A} -> [ ( 0g ` G ) ] .~ = [ ( 0g ` G ) ] {XP} )"),
        ("e2i", "eqgid", "b r z",
         f"|- ( {SG} -> [ ( 0g ` G ) ] .~ = S )"),
        ("e2", "adantr", "e2i",
         f"|- ( {C2A} -> [ ( 0g ` G ) ] .~ = S )"),
        ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "adantr", "gi", f"|- ( {C2A} -> G e. Grp )"),
        ("zbi", "grpidcl", "b z", "|- ( G e. Grp -> ( 0g ` G ) e. B )"),
        ("zb", "syl", "g zbi"),
        ("e3i", "ecxpid", "",
         f"|- ( ( 0g ` G ) e. B -> [ ( 0g ` G ) ] {XP} = B )"),
        ("e3", "syl", "zb e3i"),
        ("d1", "3eqtr3d", "e1 e2 e3"),
        ("k", "simpr", "", f"|- ( {C2B} -> S = B )"),
        ("f1", "oveq2d", "k",
         f"|- ( {C2B} -> ( G ~QG S ) = ( G ~QG B ) )"),
        ("f2", "eqtrid", "r f1", f"|- ( {C2B} -> .~ = ( G ~QG B ) )"),
        ("g2", "adantr", "gi", f"|- ( {C2B} -> G e. Grp )"),
        ("f3i", "qusxpid", "b", f"|- ( G e. Grp -> ( G ~QG B ) = {XP} )"),
        ("f3", "syl", "g2 f3i"),
        ("d2", "eqtrd", "f2 f3"),
        ("qed", "impbida", "d1 d2"),
    ],
)

QS = "( G ~QG S )"
quseq0 = dict(
    label="quseq0", lean="QuotientGroup.eq__one__iff", module=QDEFS,
    text="The left coset of an element is the identity of the quotient group "
    "iff the element is in the normal subgroup.  Compare ~ eqg0el .",
    hyps=[("h", f"|- H = ( G /s {QS} )")],
    concl=f"|- ( {NS} -> ( [ X ] {QS} = ( 0g ` H ) <-> X e. S ) )",
    steps=[
        eqid("z", "( 0g ` G )"),
        eqid("b", "( Base ` G )"),
        eqid("r", QS),
        ("e1", "qus0", "h z",
         f"|- ( {NS} -> [ ( 0g ` G ) ] {QS} = ( 0g ` H ) )"),
        ("si", "nsgsubg", "", f"|- ( {NS} -> {SG} )"),
        ("e2i", "eqgid", "b r z", f"|- ( {SG} -> [ ( 0g ` G ) ] {QS} = S )"),
        ("e2", "syl", "si e2i"),
        ("e3", "eqtr3d", "e1 e2", f"|- ( {NS} -> ( 0g ` H ) = S )"),
        ("e4", "eqeq2d", "e3",
         f"|- ( {NS} -> ( [ X ] {QS} = ( 0g ` H ) <-> [ X ] {QS} = S ) )"),
        ("gi", "subgrcl", "", f"|- ( {SG} -> G e. Grp )"),
        ("g", "syl", "si gi"),
        ("e5i", "eqg0el", "r",
         f"|- ( ( G e. Grp /\\ {SG} ) -> ( [ X ] {QS} = S <-> X e. S ) )"),
        ("e5", "syl2anc", "g si e5i"),
        ("qed", "bitrd", "e4 e5"),
    ],
)

ZB = f"( {C3} /\\ z e. S )"
NXY = f"( ( {IG} ` X ) .+ Y )"
eqgeqex = dict(
    label="eqgeqex", lean="QuotientGroup.mk'__eq__mk'", module=QDEFS,
    text="Two left cosets of a subgroup are equal iff the second "
    "representative is the first one plus an element of the subgroup.  "
    "Mathlib states this for normal subgroups only.",
    dvlines=[f"$d z {v} $." for v in ("B", "G", "S", "X", "Y", ".+")],
    hyps=[HB, HP, HR],
    concl=f"|- ( {C3} -> ( {ec('X')} = {ec('Y')} <-> "
    f"E. z e. S ( X .+ z ) = Y ) )",
    steps=[
        eqid("n", IG),
        ("e1", "eqgeq", "b p n r",
         f"|- ( {C3} -> ( {ec('X')} = {ec('Y')} <-> {NXY} e. S ) )"),
        ("e2", "risset", "",
         f"|- ( {NXY} e. S <-> E. z e. S z = {NXY} )"),
        ("e3", "bitrdi", "e1 e2"),
        ("s", "simpl1", "", f"|- ( {ZB} -> {SG} )"),
        ("x", "simpl2", "", f"|- ( {ZB} -> X e. B )"),
        ("y", "simpl3", "", f"|- ( {ZB} -> Y e. B )"),
        ("z0", "simpr", "", f"|- ( {ZB} -> z e. S )"),
        *grp(ZB, "s"),
        ("z", "sseldd", "ss z0", f"|- ( {ZB} -> z e. B )"),
        ("nxi", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ X e. B ) -> ( {IG} ` X ) e. B )"),
        ("nx", "syl2anc", "g x nxi"),
        ("nxyi", "grpcl", "b p",
         f"|- ( ( G e. Grp /\\ ( {IG} ` X ) e. B /\\ Y e. B ) -> "
         f"{NXY} e. B )"),
        ("nxy", "syl3anc", "g nx y nxyi"),
        ("f1i", "grplcan", "b p",
         f"|- ( ( G e. Grp /\\ ( z e. B /\\ {NXY} e. B /\\ X e. B ) ) -> "
         f"( ( X .+ z ) = ( X .+ {NXY} ) <-> z = {NXY} ) )"),
        ("f1", "syl13anc", "g z nxy x f1i"),
        ("f2i", "grpasscan1", "b p n",
         f"|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) -> "
         f"( X .+ {NXY} ) = Y )"),
        ("f2", "syl3anc", "g x y f2i"),
        ("f3", "eqeq2d", "f2",
         f"|- ( {ZB} -> ( ( X .+ z ) = ( X .+ {NXY} ) <-> "
         f"( X .+ z ) = Y ) )"),
        ("f4", "bitr3d", "f3 f1"),
        ("f5", "rexbidva", "f4",
         f"|- ( {C3} -> ( E. z e. S ( X .+ z ) = Y <-> "
         f"E. z e. S z = {NXY} ) )"),
        ("qed", "bitr4d", "e3 f5"),
    ],
)

ALL = [eqgeq, eqgeqsub, eqgaddec, eqgaddecb, eqgaddcan, eqgeqex, eqgxpb,
       quseq0]
