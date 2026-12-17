"""Subgroup sums of subsets, disjoint subgroups, closures of sums and sums
of normal subgroups, from Mathlib's pointwise products and subgroup lattice
files."""
AUTHOR = "opus"
SPW = "Mathlib.Algebra.Group.Subgroup.Pointwise"
SLAT = "Mathlib.Algebra.Group.Subgroup.Lattice"
SETP = "Mathlib.Algebra.Group.Pointwise.Set.Basic"
SMB = "Mathlib.Algebra.Group.Submonoid.Basic"
BG = "( Base ` G )"
PG = "( +g ` G )"
NG = "( invg ` G )"
SGG = "( SubGrp ` G )"
SMG = "( SubMnd ` G )"
NSG = "( NrmSGrp ` G )"
HB = ("b", "|- B = ( Base ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HS = ("s", "|- .(+) = ( LSSum ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
HK = ("k", "|- K = ( mrCls ` ( SubGrp ` G ) )")


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    out = []
    for i, b in enumerate(bound):
        for c in bound[i + 1:]:
            out.append(f"$d {b} {c} $.")
        for v in names:
            out.append(f"$d {b} {v} $.")
    return out


# Sums of arbitrary subsets.
P1 = "( G e. V /\\ T C_ B /\\ U C_ B )"
MPO = "( x e. T , y e. U |-> ( x .+ y ) )"

lsmssral = dict(
    label="lsmssral", lean="Set.mul__subset__iff", module=SETP,
    text="The subgroup sum of two subsets is contained in a class exactly "
    "when every sum of an element of each lies in it.",
    dvlines=dvs(("x", "y", "z"), ("B", "G", "T", "U", "V", "W", ".+",
                                  ".(+)")),
    hyps=[HB, HP, HS],
    concl=f"|- ( {P1} -> ( ( T .(+) U ) C_ W <-> "
    "A. x e. T A. y e. U ( x .+ y ) e. W ) )",
    steps=[
        ("v", "lsmvalx", "b p s",
         f"|- ( {P1} -> ( T .(+) U ) = ran {MPO} )"),
        ("e1", "sseq1d", "v",
         f"|- ( {P1} -> ( ( T .(+) U ) C_ W <-> ran {MPO} C_ W ) )"),
        ("d", "dfss3", "", f"|- ( ran {MPO} C_ W <-> A. z e. ran {MPO} "
         "z e. W )"),
        ("o", "ovex", "", "|- ( x .+ y ) e. _V"),
        ("o1", "a1i", "o", "|- ( ( x e. T /\\ y e. U ) -> "
         "( x .+ y ) e. _V )"),
        ("o2", "rgen2", "o1", "|- A. x e. T A. y e. U ( x .+ y ) e. _V"),
        eqid("m", MPO),
        ("el", "eleq1", "", "|- ( z = ( x .+ y ) -> ( z e. W <-> "
         "( x .+ y ) e. W ) )"),
        ("r", "ralrnmpo", "m el",
         "|- ( A. x e. T A. y e. U ( x .+ y ) e. _V -> "
         f"( A. z e. ran {MPO} z e. W <-> "
         "A. x e. T A. y e. U ( x .+ y ) e. W ) )"),
        ("r2", "ax-mp", "o2 r"),
        ("d2", "bitri", "d r2"),
        ("qed", "bitrdi", "e1 d2"),
    ],
)

P2 = "( G e. V /\\ ( S C_ B /\\ T C_ B ) /\\ U C_ B )"


def mem(n, t, u):
    """Returns the membership step for a subgroup sum through lsmelvalx."""
    s = f"E. y e. {t} E. z e. {u} x = ( y {PG} z )"
    return [
        (f"{n}i", "lsmelvalx", "b pg s",
         f"|- ( ( G e. V /\\ {t} C_ B /\\ {u} C_ B ) -> "
         f"( x e. ( {t} .(+) {u} ) <-> {s} ) )"),
    ]


def ctx2():
    """Returns the steps splitting the antecedent of the union theorems."""
    return [
        eqid("pg", PG),
        ("g", "simp1", "", f"|- ( {P2} -> G e. V )"),
        ("sb", "simp2l", "", f"|- ( {P2} -> S C_ B )"),
        ("tb", "simp2r", "", f"|- ( {P2} -> T C_ B )"),
        ("ub", "simp3", "", f"|- ( {P2} -> U C_ B )"),
        ("stb", "unssd", "sb tb"),
    ]


def ex(t, u):
    """Returns the existential form of membership in a sum."""
    return f"E. y e. {t} E. z e. {u} x = ( y {PG} z )"


SU = "( S .(+) U )"
TU = "( T .(+) U )"
ST = "( S u. T )"
DV2 = dvs(("x", "y", "z"), ("B", "G", "S", "T", "U", "V", ".(+)"))

lsmundir = dict(
    label="lsmundir", lean="Set.union__mul", module=SETP,
    text="The subgroup sum distributes over union on the left.  Compare "
    "~ xpundir .",
    dvlines=DV2,
    hyps=[HB, HS],
    concl=f"|- ( {P2} -> ( {ST} .(+) U ) = ( {SU} u. {TU} ) )",
    steps=ctx2() + mem("e1", ST, "U") + [
        ("e1", "syl3anc", "g stb ub e1i"),
        ("r", "rexun", "",
         f"|- ( {ex(ST, 'U')} <-> ( {ex('S', 'U')} \\/ {ex('T', 'U')} ) )"),
        ("e1r", "bitrdi", "e1 r"),
    ] + mem("e2", "S", "U") + [
        ("e2", "syl3anc", "g sb ub e2i"),
    ] + mem("e3", "T", "U") + [
        ("e3", "syl3anc", "g tb ub e3i"),
        ("o", "orbi12d", "e2 e3",
         f"|- ( {P2} -> ( ( x e. {SU} \\/ x e. {TU} ) <-> "
         f"( {ex('S', 'U')} \\/ {ex('T', 'U')} ) ) )"),
        ("f", "bitr4d", "e1r o"),
        ("eu", "elun", "",
         f"|- ( x e. ( {SU} u. {TU} ) <-> ( x e. {SU} \\/ x e. {TU} ) )"),
        ("f2", "bitr4di", "f eu"),
        ("qed", "eqrdv", "f2"),
    ],
)

US = "( U .(+) S )"
UT = "( U .(+) T )"


def ez(t):
    """Returns the inner existential over the second summand."""
    return f"E. z e. {t} x = ( y {PG} z )"


lsmundi = dict(
    label="lsmundi", lean="Set.mul__union", module=SETP,
    text="The subgroup sum distributes over union on the right.  Compare "
    "~ xpundi .",
    dvlines=DV2,
    hyps=[HB, HS],
    concl=f"|- ( {P2} -> ( U .(+) {ST} ) = ( {US} u. {UT} ) )",
    steps=ctx2() + mem("e1", "U", ST) + [
        ("e1", "syl3anc", "g ub stb e1i"),
        ("r0", "rexun", "",
         f"|- ( {ez(ST)} <-> ( {ez('S')} \\/ {ez('T')} ) )"),
        ("r1", "rexbii", "r0",
         f"|- ( {ex('U', ST)} <-> E. y e. U ( {ez('S')} \\/ {ez('T')} ) )"),
        ("r2", "r19.43", "",
         f"|- ( E. y e. U ( {ez('S')} \\/ {ez('T')} ) <-> "
         f"( {ex('U', 'S')} \\/ {ex('U', 'T')} ) )"),
        ("r", "bitri", "r1 r2"),
        ("e1r", "bitrdi", "e1 r"),
    ] + mem("e2", "U", "S") + [
        ("e2", "syl3anc", "g ub sb e2i"),
    ] + mem("e3", "U", "T") + [
        ("e3", "syl3anc", "g ub tb e3i"),
        ("o", "orbi12d", "e2 e3",
         f"|- ( {P2} -> ( ( x e. {US} \\/ x e. {UT} ) <-> "
         f"( {ex('U', 'S')} \\/ {ex('U', 'T')} ) ) )"),
        ("f", "bitr4d", "e1r o"),
        ("eu", "elun", "",
         f"|- ( x e. ( {US} u. {UT} ) <-> ( x e. {US} \\/ x e. {UT} ) )"),
        ("f2", "bitr4di", "f eu"),
        ("qed", "eqrdv", "f2"),
    ],
)

SIT = "( S i^i T )"

lsmindirss = dict(
    label="lsmindirss", lean="Set.inter__mul__subset", module=SETP,
    text="The subgroup sum with an intersection on the left is contained in "
    "the intersection of the sums.",
    hyps=[HB, HS],
    concl=f"|- ( {P2} -> ( {SIT} .(+) U ) C_ ( {SU} i^i {TU} ) )",
    steps=ctx2()[1:] + [
        ("j1", "3jca", "g sb ub"),
        ("j2", "3jca", "g tb ub"),
        ("i1", "inss1", "", f"|- {SIT} C_ S"),
        ("i1d", "a1i", "i1", f"|- ( {P2} -> {SIT} C_ S )"),
        ("i2", "inss2", "", f"|- {SIT} C_ T"),
        ("i2d", "a1i", "i2", f"|- ( {P2} -> {SIT} C_ T )"),
        ("l1i", "lsmless1x", "b s",
         "|- ( ( ( G e. V /\\ S C_ B /\\ U C_ B ) /\\ "
         f"{SIT} C_ S ) -> ( {SIT} .(+) U ) C_ {SU} )"),
        ("l1", "syl2anc", "j1 i1d l1i"),
        ("l2i", "lsmless1x", "b s",
         "|- ( ( ( G e. V /\\ T C_ B /\\ U C_ B ) /\\ "
         f"{SIT} C_ T ) -> ( {SIT} .(+) U ) C_ {TU} )"),
        ("l2", "syl2anc", "j2 i2d l2i"),
        ("qed", "ssind", "l1 l2"),
    ],
)

lsmindiss = dict(
    label="lsmindiss", lean="Set.mul__inter__subset", module=SETP,
    text="The subgroup sum with an intersection on the right is contained in "
    "the intersection of the sums.",
    hyps=[HB, HS],
    concl=f"|- ( {P2} -> ( U .(+) {SIT} ) C_ ( {US} i^i {UT} ) )",
    steps=ctx2()[1:] + [
        ("j1", "3jca", "g ub sb"),
        ("j2", "3jca", "g ub tb"),
        ("i1", "inss1", "", f"|- {SIT} C_ S"),
        ("i1d", "a1i", "i1", f"|- ( {P2} -> {SIT} C_ S )"),
        ("i2", "inss2", "", f"|- {SIT} C_ T"),
        ("i2d", "a1i", "i2", f"|- ( {P2} -> {SIT} C_ T )"),
        ("l1i", "lsmless2x", "b s",
         "|- ( ( ( G e. V /\\ U C_ B /\\ S C_ B ) /\\ "
         f"{SIT} C_ S ) -> ( U .(+) {SIT} ) C_ {US} )"),
        ("l1", "syl2anc", "j1 i1d l1i"),
        ("l2i", "lsmless2x", "b s",
         "|- ( ( ( G e. V /\\ U C_ B /\\ T C_ B ) /\\ "
         f"{SIT} C_ T ) -> ( U .(+) {SIT} ) C_ {UT} )"),
        ("l2", "syl2anc", "j2 i2d l2i"),
        ("qed", "ssind", "l1 l2"),
    ],
)

# Disjoint submonoids and subgroups.
CM = f"( S e. {SMG} /\\ T e. {SMG} )"
CG = f"( S e. {SGG} /\\ T e. {SGG} )"
DJ = "( S i^i T ) = { .0. }"
RAL = "A. x e. S ( x e. T -> x = .0. )"

submdisjral = dict(
    label="submdisjral", lean="Submonoid.disjoint__def", module=SMB,
    text="Two submonoids meet only in the identity exactly when every "
    "element of both is the identity.",
    dvlines=dvs(("x",), ("G", "S", "T", ".0.")),
    hyps=[HZ],
    concl=f"|- ( {CM} -> ( {DJ} <-> {RAL} ) )",
    steps=[
        ("s", "simpl", "", f"|- ( {CM} -> S e. {SMG} )"),
        ("t", "simpr", "", f"|- ( {CM} -> T e. {SMG} )"),
        ("zsi", "subm0cl", "z", f"|- ( S e. {SMG} -> .0. e. S )"),
        ("zs", "syl", "s zsi"),
        ("zti", "subm0cl", "z", f"|- ( T e. {SMG} -> .0. e. T )"),
        ("zt", "syl", "t zti"),
        ("zi", "elind", "zs zt"),
        ("n", "ne0d", "zi"),
        ("ei", "eqsn", "", f"|- ( {SIT} =/= (/) -> ( {DJ} <-> "
         f"A. x e. {SIT} x = .0. ) )"),
        ("e", "syl", "n ei"),
        ("ri", "ralin", "", f"|- ( A. x e. {SIT} x = .0. <-> {RAL} )"),
        ("qed", "bitrdi", "e ri"),
    ],
)

subgdisjral = dict(
    label="subgdisjral", lean="Subgroup.disjoint__def", module=SLAT,
    text="Two subgroups meet only in the identity exactly when every "
    "element of both is the identity.",
    dvlines=dvs(("x",), ("G", "S", "T", ".0.")),
    hyps=[HZ],
    concl=f"|- ( {CG} -> ( {DJ} <-> {RAL} ) )",
    steps=[
        ("s", "simpl", "", f"|- ( {CG} -> S e. {SGG} )"),
        ("t", "simpr", "", f"|- ( {CG} -> T e. {SGG} )"),
        ("smi", "subgsubm", "", f"|- ( S e. {SGG} -> S e. {SMG} )"),
        ("sm", "syl", "s smi"),
        ("tmi", "subgsubm", "", f"|- ( T e. {SGG} -> T e. {SMG} )"),
        ("tm", "syl", "t tmi"),
        ("di", "submdisjral", "z", f"|- ( {CM} -> ( {DJ} <-> {RAL} ) )"),
        ("qed", "syl2anc", "sm tm di"),
    ],
)

RAL2 = "A. x e. S A. y e. T ( x = y -> x = .0. )"

subgdisjral2 = dict(
    label="subgdisjral2", lean="Subgroup.disjoint__def'", module=SLAT,
    text="Two subgroups meet only in the identity exactly when any two equal "
    "elements of them are the identity.",
    dvlines=dvs(("x", "y"), ("G", "S", "T", ".0.")),
    hyps=[HZ],
    concl=f"|- ( {CG} -> ( {DJ} <-> {RAL2} ) )",
    steps=[
        ("d", "subgdisjral", "z", f"|- ( {CG} -> ( {DJ} <-> {RAL} ) )"),
        ("c", "eqcom", "", "|- ( x = y <-> y = x )"),
        ("c1", "imbi1i", "c",
         "|- ( ( x = y -> x = .0. ) <-> ( y = x -> x = .0. ) )"),
        ("c2", "ralbii", "c1",
         "|- ( A. y e. T ( x = y -> x = .0. ) <-> "
         "A. y e. T ( y = x -> x = .0. ) )"),
        ("h", "biidd", "", "|- ( y = x -> ( x = .0. <-> x = .0. ) )"),
        ("q", "ceqsralbv", "h",
         "|- ( A. y e. T ( y = x -> x = .0. ) <-> ( x e. T -> x = .0. ) )"),
        ("c3", "bitri", "c2 q"),
        ("c4", "ralbii", "c3", f"|- ( {RAL2} <-> {RAL} )"),
        ("qed", "bitr4di", "d c4"),
    ],
)

D = f"( {CG} /\\ x e. S )"
E = f"( {D} /\\ y e. T )"
Q = "( x = .0. /\\ y = .0. )"
IX = f"( {NG} ` x )"
QI = f"( x = .0. /\\ {IX} = .0. )"
RAL3 = f"A. x e. S A. y e. T ( ( x .+ y ) = .0. -> {Q} )"

subgdisjadd0 = dict(
    label="subgdisjadd0", lean="Subgroup.disjoint__iff__mul__eq__one",
    module=SLAT,
    text="Two subgroups meet only in the identity exactly when a sum of an "
    "element of each is the identity only if both are.",
    dvlines=dvs(("x", "y"), ("G", "S", "T", ".0.", ".+")),
    hyps=[HP, HZ],
    concl=f"|- ( {CG} -> ( {DJ} <-> {RAL3} ) )",
    steps=[
        eqid("b", BG),
        eqid("n", NG),
        ("s", "simpll", "", f"|- ( {D} -> S e. {SGG} )"),
        ("t", "simplr", "", f"|- ( {D} -> T e. {SGG} )"),
        ("x", "simpr", "", f"|- ( {D} -> x e. S )"),
        ("gi", "subgrcl", "", f"|- ( S e. {SGG} -> G e. Grp )"),
        ("g", "syl", "s gi"),
        ("ssi", "subgss", "b", f"|- ( S e. {SGG} -> S C_ {BG} )"),
        ("ss", "syl", "s ssi"),
        ("xb", "sseldd", "ss x"),
        ("tsi", "subgss", "b", f"|- ( T e. {SGG} -> T C_ {BG} )"),
        ("ts", "syl", "t tsi"),
        ("tse", "adantr", "ts", f"|- ( {E} -> T C_ {BG} )"),
        ("ye", "simpr", "", f"|- ( {E} -> y e. T )"),
        ("yb", "sseldd", "tse ye"),
        ("ge", "adantr", "g", f"|- ( {E} -> G e. Grp )"),
        ("xbe", "adantr", "xb", f"|- ( {E} -> x e. {BG} )"),
        ("ivi", "grpinvid1", "b p z n",
         f"|- ( ( G e. Grp /\\ x e. {BG} /\\ y e. {BG} ) -> "
         f"( {IX} = y <-> ( x .+ y ) = .0. ) )"),
        ("iv", "syl3anc", "ge xbe yb ivi"),
        ("ec", "eqcom", "", f"|- ( {IX} = y <-> y = {IX} )"),
        ("iv2", "bitr3di", "iv ec"),
        ("iv3", "imbi1d", "iv2",
         f"|- ( {E} -> ( ( ( x .+ y ) = .0. -> {Q} ) <-> "
         f"( y = {IX} -> {Q} ) ) )"),
        ("a1", "ralbidva", "iv3"),
        ("h0", "eqeq1", "", f"|- ( y = {IX} -> ( y = .0. <-> {IX} = .0. ) )"),
        ("h", "anbi2d", "h0", f"|- ( y = {IX} -> ( {Q} <-> {QI} ) )"),
        ("cq", "ceqsralbv", "h",
         f"|- ( A. y e. T ( y = {IX} -> {Q} ) <-> ( {IX} e. T -> {QI} ) )"),
        ("a2", "bitrdi", "a1 cq"),
        ("tii", "subginvclb", "b n",
         f"|- ( ( T e. {SGG} /\\ x e. {BG} ) -> "
         f"( {IX} e. T <-> x e. T ) )"),
        ("ti", "syl2anc", "t xb tii"),
        ("z0i", "grpinveq0", "b z n",
         f"|- ( ( G e. Grp /\\ x e. {BG} ) -> ( {IX} = .0. <-> x = .0. ) )"),
        ("z0", "syl2anc", "g xb z0i"),
        ("an", "anbi2d", "z0",
         f"|- ( {D} -> ( {QI} <-> ( x = .0. /\\ x = .0. ) ) )"),
        ("ai", "anidm", "", "|- ( ( x = .0. /\\ x = .0. ) <-> x = .0. )"),
        ("an2", "bitrdi", "an ai"),
        ("im", "imbi12d", "ti an2"),
        ("a3", "bitrd", "a2 im"),
        ("a4", "ralbidva", "a3"),
        ("dj", "subgdisjral", "z", f"|- ( {CG} -> ( {DJ} <-> {RAL} ) )"),
        ("qed", "bitr4d", "dj a4"),
    ],
)

# Closures of subgroup sums.
TUN = "( T u. U )"
TPU = "( T .(+) U )"
MO = f"{SGG} e. ( Moore ` {BG} )"
C10 = f"( T e. {SGG} /\\ U e. {SGG} )"


def moore(ctx, g):
    """Returns steps proving that the subgroups form a Moore collection."""
    return [
        ("ai", "subgacs", "b", f"|- ( G e. Grp -> {SGG} e. ( ACS ` {BG} ) )"),
        ("a", "syl", f"{g} ai"),
        ("mi", "acsmre", "",
         f"|- ( {SGG} e. ( ACS ` {BG} ) -> {MO} )"),
        ("m", "syl", "a mi"),
    ]


mrcunlsm = dict(
    label="mrcunlsm", lean="Subgroup.sup__eq__closure__mul", module=SPW,
    text="The subgroup generated by two subgroups is the subgroup generated "
    "by their subgroup sum.  Compare ~ lsmssmrc .",
    hyps=[HS, HK],
    concl=f"|- ( {C10} -> ( K ` {TUN} ) = ( K ` {TPU} ) )",
    steps=[
        eqid("b", BG),
        ("t", "simpl", "", f"|- ( {C10} -> T e. {SGG} )"),
        ("u", "simpr", "", f"|- ( {C10} -> U e. {SGG} )"),
        ("gi", "subgrcl", "", f"|- ( T e. {SGG} -> G e. Grp )"),
        ("g", "syl", "t gi"),
    ] + moore(C10, "g") + [
        ("tbi", "subgss", "b", f"|- ( T e. {SGG} -> T C_ {BG} )"),
        ("tb", "syl", "t tbi"),
        ("ubi", "subgss", "b", f"|- ( U e. {SGG} -> U C_ {BG} )"),
        ("ub", "syl", "u ubi"),
        ("un", "unssd", "tb ub"),
        ("mdi", "grpmnd", "", "|- ( G e. Grp -> G e. Mnd )"),
        ("md", "syl", "g mdi"),
        ("lbi", "lsmssv", "b s",
         f"|- ( ( G e. Mnd /\\ T C_ {BG} /\\ U C_ {BG} ) -> {TPU} C_ {BG} )"),
        ("lb", "syl3anc", "md tb ub lbi"),
        ("lui", "lsmunss", "s", f"|- ( {C10} -> {TUN} C_ {TPU} )"),
        ("lu", "syl2anc", "t u lui"),
        ("s1i", "mrcss", "k",
         f"|- ( ( {MO} /\\ {TUN} C_ {TPU} /\\ {TPU} C_ {BG} ) -> "
         f"( K ` {TUN} ) C_ ( K ` {TPU} ) )"),
        ("s1", "syl3anc", "m lu lb s1i"),
        ("lmi", "lsmssmrc", "s k", f"|- ( {C10} -> {TPU} C_ ( K ` {TUN} ) )"),
        ("lm", "syl2anc", "t u lmi"),
        ("kci", "mrccl", "k",
         f"|- ( ( {MO} /\\ {TUN} C_ {BG} ) -> ( K ` {TUN} ) e. {SGG} )"),
        ("kc", "syl2anc", "m un kci"),
        ("s2i", "mrcsscl", "k",
         f"|- ( ( {MO} /\\ {TPU} C_ ( K ` {TUN} ) /\\ "
         f"( K ` {TUN} ) e. {SGG} ) -> ( K ` {TPU} ) C_ ( K ` {TUN} ) )"),
        ("s2", "syl3anc", "m lm kc s2i"),
        ("qed", "eqssd", "s1 s2"),
    ],
)

C11 = "( G e. Grp /\\ S C_ B /\\ T C_ B )"
KS = "( K ` S )"
KT = "( K ` T )"
KST = f"( {KS} u. {KT} )"

mrclsmss = dict(
    label="mrclsmss", lean="Subgroup.closure__mul__le", module=SPW,
    text="The subgroup generated by the subgroup sum of two subsets is "
    "contained in the subgroup generated by the union of the subgroups they "
    "generate.",
    hyps=[HB, HS, HK],
    concl=f"|- ( {C11} -> ( K ` ( S .(+) T ) ) C_ ( K ` {KST} ) )",
    steps=[
        ("g", "simp1", "", f"|- ( {C11} -> G e. Grp )"),
        ("sb", "simp2", "", f"|- ( {C11} -> S C_ B )"),
        ("tb", "simp3", "", f"|- ( {C11} -> T C_ B )"),
        ("ai", "subgacs", "b", f"|- ( G e. Grp -> {SGG} e. ( ACS ` B ) )"),
        ("a", "syl", "g ai"),
        ("mi", "acsmre", "",
         f"|- ( {SGG} e. ( ACS ` B ) -> {SGG} e. ( Moore ` B ) )"),
        ("m", "syl", "a mi"),
        ("ksi", "mrccl", "k",
         f"|- ( ( {SGG} e. ( Moore ` B ) /\\ S C_ B ) -> {KS} e. {SGG} )"),
        ("ks", "syl2anc", "m sb ksi"),
        ("kti", "mrccl", "k",
         f"|- ( ( {SGG} e. ( Moore ` B ) /\\ T C_ B ) -> {KT} e. {SGG} )"),
        ("kt", "syl2anc", "m tb kti"),
        ("sii", "mrcssid", "k",
         f"|- ( ( {SGG} e. ( Moore ` B ) /\\ S C_ B ) -> S C_ {KS} )"),
        ("si", "syl2anc", "m sb sii"),
        ("tii", "mrcssid", "k",
         f"|- ( ( {SGG} e. ( Moore ` B ) /\\ T C_ B ) -> T C_ {KT} )"),
        ("ti", "syl2anc", "m tb tii"),
        ("j1", "jca", "ks kt"),
        ("j2", "jca", "si ti"),
        ("l1i", "lsmless12", "s",
         f"|- ( ( ( {KS} e. {SGG} /\\ {KT} e. {SGG} ) /\\ "
         f"( S C_ {KS} /\\ T C_ {KT} ) ) -> "
         f"( S .(+) T ) C_ ( {KS} .(+) {KT} ) )"),
        ("l1", "syl2anc", "j1 j2 l1i"),
        ("l2i", "lsmssmrc", "s k",
         f"|- ( ( {KS} e. {SGG} /\\ {KT} e. {SGG} ) -> "
         f"( {KS} .(+) {KT} ) C_ ( K ` {KST} ) )"),
        ("l2", "syl2anc", "ks kt l2i"),
        ("l3", "sstrd", "l1 l2"),
        ("ksbi", "subgss", "b", f"|- ( {KS} e. {SGG} -> {KS} C_ B )"),
        ("ksb", "syl", "ks ksbi"),
        ("ktbi", "subgss", "b", f"|- ( {KT} e. {SGG} -> {KT} C_ B )"),
        ("ktb", "syl", "kt ktbi"),
        ("un", "unssd", "ksb ktb"),
        ("kci", "mrccl", "k",
         f"|- ( ( {SGG} e. ( Moore ` B ) /\\ {KST} C_ B ) -> "
         f"( K ` {KST} ) e. {SGG} )"),
        ("kc", "syl2anc", "m un kci"),
        ("qi", "mrcsscl", "k",
         f"|- ( ( {SGG} e. ( Moore ` B ) /\\ ( S .(+) T ) C_ ( K ` {KST} ) "
         f"/\\ ( K ` {KST} ) e. {SGG} ) -> "
         f"( K ` ( S .(+) T ) ) C_ ( K ` {KST} ) )"),
        ("qed", "syl3anc", "m l3 kc qi"),
    ],
)

# Sums of normal subgroups.
CN = f"( S e. {NSG} /\\ T e. {NSG} )"
RQ = "( G ~QG S )"
FX = f"( x e. {BG} |-> [ x ] {RQ} )"
HX = f"( G /s {RQ} )"
GH = f"( G GrpHom {HX} )"
BH = f"( Base ` {HX} )"

lsmnsg = dict(
    label="lsmnsg", lean="Subgroup.sup__normal", module=SPW,
    text="The subgroup sum of two normal subgroups is a normal subgroup.  "
    "It is the preimage of a normal subgroup of a quotient group, see "
    "~ qusimapreima .",
    dvlines=dvs(("x",), ("G", "S", "T", ".(+)")),
    hyps=[HS],
    concl=f"|- ( {CN} -> ( S .(+) T ) e. {NSG} )",
    steps=[
        eqid("b", BG),
        eqid("f", FX),
        eqid("h", HX),
        eqid("bh", BH),
        ("sn", "simpl", "", f"|- ( {CN} -> S e. {NSG} )"),
        ("tn", "simpr", "", f"|- ( {CN} -> T e. {NSG} )"),
        ("hmi", "qusghm", "b h f", f"|- ( S e. {NSG} -> {FX} e. {GH} )"),
        ("hm", "syl", "sn hmi"),
        ("d", "dfqs2", "", f"|- ( {BG} /. {RQ} ) = ran {FX}"),
        ("u", "eqidd", "", f"|- ( {CN} -> {HX} = {HX} )"),
        ("v", "eqidd", "", f"|- ( {CN} -> {BG} = {BG} )"),
        ("ro", "ovex", "", f"|- {RQ} e. _V"),
        ("r", "a1i", "ro", f"|- ( {CN} -> {RQ} e. _V )"),
        ("ssg", "nsgsubg", "", f"|- ( S e. {NSG} -> S e. {SGG} )"),
        ("gi", "subgrcl", "", f"|- ( S e. {SGG} -> G e. Grp )"),
        ("g1", "syl", "sn ssg"),
        ("g", "syl", "g1 gi"),
        ("qb", "qusbas", "u v r g",
         f"|- ( {CN} -> ( {BG} /. {RQ} ) = {BH} )"),
        ("rn", "eqtr3id", "d qb", f"|- ( {CN} -> ran {FX} = {BH} )"),
        ("imi", "ghmnsgima", "bh",
         f"|- ( ( {FX} e. {GH} /\\ T e. {NSG} /\\ ran {FX} = {BH} ) -> "
         f"( {FX} \" T ) e. ( NrmSGrp ` {HX} ) )"),
        ("im", "syl3anc", "hm tn rn imi"),
        ("pri", "ghmnsgpreima", "",
         f"|- ( ( {FX} e. {GH} /\\ ( {FX} \" T ) e. ( NrmSGrp ` {HX} ) ) -> "
         f"( `' {FX} \" ( {FX} \" T ) ) e. {NSG} )"),
        ("pr", "syl2anc", "hm im pri"),
        ("tsi", "nsgsubg", "", f"|- ( T e. {NSG} -> T e. {SGG} )"),
        ("ts", "syl", "tn tsi"),
        ("tbi", "subgss", "b", f"|- ( T e. {SGG} -> T C_ {BG} )"),
        ("tb", "syl", "ts tbi"),
        ("eqi", "qusimapreima", "b h f s",
         f"|- ( ( S e. {NSG} /\\ T C_ {BG} ) -> "
         f"( `' {FX} \" ( {FX} \" T ) ) = ( S .(+) T ) )"),
        ("eq", "syl2anc", "sn tb eqi"),
        ("qed", "eqeltrrd", "eq pr"),
    ],
)

ALL = [lsmssral, lsmundir, lsmundi, lsmindirss, lsmindiss, submdisjral,
       subgdisjral, subgdisjral2, subgdisjadd0, mrcunlsm, mrclsmss, lsmnsg]
