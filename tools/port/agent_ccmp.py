r"""Connected components, from Mathlib.Topology.Connected.Basic and Clopen.

set.mm writes the connected component of `A` as
`U. { x e. ~P X | ( A e. x /\ ( J |`t x ) e. Conn ) }` (see ~ conncompid ),
and `Conn` is Mathlib's preconnected.  A component of a point outside `X`
is empty, so a few statements need `A e. X` where Mathlib has none.
"""
AUTHOR = "opus"
BASIC = "Mathlib.Topology.Connected.Basic"
CLOPEN = "Mathlib.Topology.Connected.Clopen"

TJ = "J e. ( TopOn ` X )"
CL = "( J i^i ( Clsd ` J ) )"


def rab(a, j="J", x="X"):
    """The class whose union is the connected component of `a`."""
    return f"{{ x e. ~P {x} | ( {a} e. x /\\ ( {j} |`t x ) e. Conn ) }}"


RA, RB = rab("A"), rab("B")
NL = "\n          "
H1 = ("1", f"|- S ={NL}U. {RA}")
H2 = ("2", f"|- T ={NL}U. {RB}")
DV = ["$d x A $.", "$d x B $.", "$d x J $.", "$d x X $."]


def sub(p, s, r, hyp, x="X"):
    """Steps proving the closed fact that the component `s` lies in X."""
    return [
        (f"{p}1", "ssrab2", "", f"|- {r} C_ ~P {x}"),
        (f"{p}2", "sspwuni", "", f"|- ( {r} C_ ~P {x} <-> U. {r} C_ {x} )"),
        (f"{p}3", "mpbi", f"{p}1 {p}2"),
        (p, "eqsstri", f"{hyp} {p}3", f"|- {s} C_ {x}"),
    ]


def restx(p, ph):
    """Steps proving `( ph -> ( J |`t X ) = J )`, given step `j` for TopOn."""
    return [
        (f"{p}e", "eqid", "", "|- U. J = U. J"),
        (f"{p}1", "restid", f"{p}e", "|- ( J e. ( TopOn ` X ) -> "
         "( J |`t U. J ) = J )"),
        (f"{p}2", "syl", f"j {p}1"),
        (f"{p}3", "toponuni", "", "|- ( J e. ( TopOn ` X ) -> X = U. J )"),
        (f"{p}4", "syl", f"j {p}3"),
        (f"{p}5", "oveq2d", f"{p}4", f"|- ( {ph} -> ( J |`t X ) = "
         "( J |`t U. J ) )"),
        (p, "eqtrd", f"{p}5 {p}2"),
    ]


conncompn0 = dict(
    dvlines=["$d x A $.", "$d x J $.", "$d x X $."],
    label="conncompn0", lean=None, module=BASIC,
    text="The connected component of ` A ` is nonempty exactly when ` A ` "
    "is a point of the space.  Compare connectedComponent__nonempty and "
    "connectedComponentIn__nonempty__iff in Mathlib.",
    hyps=[H1],
    concl=f"|- ( {TJ} -> ( S =/= (/) <-> A e. X ) )",
    steps=[
        ("u1", "unieq", "", f"|- ( {RA} = (/) -> U. {RA} = U. (/) )"),
        ("u0", "uni0", ""),
        ("u2", "eqtrdi", "u1 u0"),
        ("u3", "eqtrid", "1 u2"),
        ("u4", "necon3i", "u3"),
        ("r", "rabn0", "", f"|- ( {RA} =/= (/) <-> E. x e. ~P X ( A e. x "
         "/\\ ( J |`t x ) e. Conn ) )"),
        ("u5", "sylib", "u4 r"),
        ("e1", "elpwi", "", "|- ( x e. ~P X -> x C_ X )"),
        ("e2", "ssel", "", "|- ( x C_ X -> ( A e. x -> A e. X ) )"),
        ("e3", "syl", "e1 e2"),
        ("e4", "adantrd", "e3", "|- ( x e. ~P X -> ( ( A e. x /\\ "
         "( J |`t x ) e. Conn ) -> A e. X ) )"),
        ("e5", "rexlimiv", "e4"),
        ("f", "syl", "u5 e5"),
        ("fw", "a1i", "f", f"|- ( {TJ} -> ( S =/= (/) -> A e. X ) )"),
        ("b", "conncompid", "1", f"|- ( ( {TJ} /\\ A e. X ) -> A e. S )"),
        ("b2", "ne0d", "b"),
        ("b3", "ex", "b2"),
        ("qed", "impbid", "fw b3"),
    ],
)

P = f"( {TJ} /\\ ( S i^i T ) =/= (/) )"
conncompdisj = dict(
    dvlines=DV,
    label="conncompdisj", lean="connectedComponent__disjoint", module=BASIC,
    text="Two different connected components are disjoint.",
    hyps=[H1, H2],
    concl=f"|- ( ( {TJ} /\\ S =/= T ) -> ( S i^i T ) = (/) )",
    steps=sub("sx", "S", RA, "1") + sub("tx", "T", RB, "2") + [
        ("j", "simpl", "", f"|- ( {P} -> {TJ} )"),
        ("n", "simpr", "", f"|- ( {P} -> ( S i^i T ) =/= (/) )"),
        ("i1", "inss1", "", "|- ( S i^i T ) C_ S"),
        ("i1a", "a1i", "i1", f"|- ( {P} -> ( S i^i T ) C_ S )"),
        ("sni", "ssn0", "", "|- ( ( ( S i^i T ) C_ S /\\ ( S i^i T ) =/= "
         "(/) ) -> S =/= (/) )"),
        ("sn", "syl2anc", "i1a n sni"),
        ("i2", "inss2", "", "|- ( S i^i T ) C_ T"),
        ("i2a", "a1i", "i2", f"|- ( {P} -> ( S i^i T ) C_ T )"),
        ("tni", "ssn0", "", "|- ( ( ( S i^i T ) C_ T /\\ ( S i^i T ) =/= "
         "(/) ) -> T =/= (/) )"),
        ("tn", "syl2anc", "i2a n tni"),
        ("a0", "conncompn0", "1", f"|- ( {TJ} -> ( S =/= (/) <-> "
         "A e. X ) )"),
        ("a1", "syl", "j a0"),
        ("a", "mpbid", "sn a1"),
        ("b0", "conncompn0", "2", f"|- ( {TJ} -> ( T =/= (/) <-> "
         "B e. X ) )"),
        ("b1", "syl", "j b0"),
        ("b", "mpbid", "tn b1"),
        ("sci", "conncompconn", "1", f"|- ( ( {TJ} /\\ A e. X ) -> "
         "( J |`t S ) e. Conn )"),
        ("sc", "syl2anc", "j a sci"),
        ("tci", "conncompconn", "2", f"|- ( ( {TJ} /\\ B e. X ) -> "
         "( J |`t T ) e. Conn )"),
        ("tc", "syl2anc", "j b tci"),
        ("ab", "pm3.2i", "sx tx"),
        ("aba", "a1i", "ab", f"|- ( {P} -> ( S C_ X /\\ T C_ X ) )"),
        ("ui", "unconn", "", f"|- ( ( {TJ} /\\ ( S C_ X /\\ T C_ X ) /\\ "
         "( S i^i T ) =/= (/) ) -> ( ( ( J |`t S ) e. Conn /\\ "
         "( J |`t T ) e. Conn ) -> ( J |`t ( S u. T ) ) e. Conn ) )"),
        ("u0", "syl3anc", "j aba n ui"),
        ("u", "mp2and", "sc tc u0"),
        ("uxi", "unss", "", "|- ( ( S C_ X /\\ T C_ X ) <-> "
         "( S u. T ) C_ X )"),
        ("ux", "mpbi", "ab uxi"),
        ("uxa", "a1i", "ux", f"|- ( {P} -> ( S u. T ) C_ X )"),
        ("asi", "conncompid", "1", f"|- ( ( {TJ} /\\ A e. X ) -> A e. S )"),
        ("as", "syl2anc", "j a asi"),
        ("aui", "elun1", "", "|- ( A e. S -> A e. ( S u. T ) )"),
        ("au", "syl", "as aui"),
        ("c1i", "conncompss", "1", "|- ( ( ( S u. T ) C_ X /\\ "
         "A e. ( S u. T ) /\\ ( J |`t ( S u. T ) ) e. Conn ) -> "
         "( S u. T ) C_ S )"),
        ("c1", "syl3anc", "uxa au u c1i"),
        ("bti", "conncompid", "2", f"|- ( ( {TJ} /\\ B e. X ) -> B e. T )"),
        ("bt", "syl2anc", "j b bti"),
        ("bui", "elun2", "", "|- ( B e. T -> B e. ( S u. T ) )"),
        ("bu", "syl", "bt bui"),
        ("c2i", "conncompss", "2", "|- ( ( ( S u. T ) C_ X /\\ "
         "B e. ( S u. T ) /\\ ( J |`t ( S u. T ) ) e. Conn ) -> "
         "( S u. T ) C_ T )"),
        ("c2", "syl3anc", "uxa bu u c2i"),
        ("s5", "ssun1", "", "|- S C_ ( S u. T )"),
        ("s5a", "a1i", "s5", f"|- ( {P} -> S C_ ( S u. T ) )"),
        ("st", "sstrd", "s5a c2"),
        ("t5", "ssun2", "", "|- T C_ ( S u. T )"),
        ("t5a", "a1i", "t5", f"|- ( {P} -> T C_ ( S u. T ) )"),
        ("ts", "sstrd", "t5a c1"),
        ("eq", "eqssd", "st ts"),
        ("e", "ex", "eq"),
        ("nd", "necon1d", "e"),
        ("qed", "imp", "nd"),
    ],
)

PE = f"( {TJ} /\\ B e. S )"
conncompeq = dict(
    dvlines=DV,
    label="conncompeq", lean="connectedComponent__eq", module=BASIC,
    text="If ` B ` lies in the connected component ` S ` of ` A ` , then "
    "` S ` is also the connected component of ` B ` .",
    hyps=[H1, H2],
    concl=f"|- ( {PE} -> S = T )",
    steps=sub("sx", "S", RA, "1") + [
        ("j", "simpl", "", f"|- ( {PE} -> {TJ} )"),
        ("b", "simpr", "", f"|- ( {PE} -> B e. S )"),
        ("bx", "sselid", "sx b"),
        ("bti", "conncompid", "2", f"|- ( ( {TJ} /\\ B e. X ) -> B e. T )"),
        ("bt", "syl2anc", "j bx bti"),
        ("ii", "inelcm", "", "|- ( ( B e. S /\\ B e. T ) -> ( S i^i T ) "
         "=/= (/) )"),
        ("i", "syl2anc", "b bt ii"),
        ("d", "conncompdisj", "1 2", f"|- ( ( {TJ} /\\ S =/= T ) -> "
         "( S i^i T ) = (/) )"),
        ("de", "ex", "d"),
        ("dn", "necon1d", "de"),
        ("ds", "syl", "j dn"),
        ("qed", "mpd", "i ds"),
    ],
)

PB = f"( {TJ} /\\ A e. X )"
conncompeqb = dict(
    dvlines=DV,
    label="conncompeqb", lean="connectedComponent__eq__iff__mem",
    module=BASIC,
    text="Two connected components are equal if and only if the point of "
    "the first lies in the second.",
    hyps=[H1, H2],
    concl=f"|- ( {PB} -> ( S = T <-> A e. T ) )",
    steps=[
        ("a", "conncompid", "1", f"|- ( {PB} -> A e. S )"),
        ("a2", "adantr", "a", f"|- ( ( {PB} /\\ S = T ) -> A e. S )"),
        ("e", "simpr", "", f"|- ( ( {PB} /\\ S = T ) -> S = T )"),
        ("p", "eleqtrd", "a2 e"),
        ("j", "simpll", "", f"|- ( ( {PB} /\\ A e. T ) -> {TJ} )"),
        ("at", "simpr", "", f"|- ( ( {PB} /\\ A e. T ) -> A e. T )"),
        ("qi", "conncompeq", "2 1", f"|- ( ( {TJ} /\\ A e. T ) -> T = S )"),
        ("q0", "syl2anc", "j at qi"),
        ("q", "eqcomd", "q0"),
        ("qed", "impbida", "p q"),
    ],
)

RF = rab("( F ` A )", "K", "Y")
HC = (f"( {TJ} /\\ K e. ( TopOn ` Y ) /\\ F e. ( J Cn K ) )")
PC = f"( {HC} /\\ A e. X )"
NC = f"( {HC} /\\ -. A e. X )"
FS = "( F \" S )"
cnconncomp = dict(
    label="cnconncomp", lean="Continuous.image__connectedComponent__subset",
    module=BASIC,
    text="A continuous function maps the connected component of ` A ` "
    "into the connected component of its value at ` A ` .",
    hyps=[H1, ("2", f"|- T ={NL}U. {RF}")],
    dvlines=["$d x A $.", "$d x F $.", "$d x J $.", "$d x K $.",
             "$d x X $.", "$d x Y $."],
    concl=f"|- ( {HC} -> {FS} C_ T )",
    steps=sub("sx", "S", RA, "1") + [
        ("j", "simpl1", "", f"|- ( {PC} -> {TJ} )"),
        ("k", "simpl2", "", f"|- ( {PC} -> K e. ( TopOn ` Y ) )"),
        ("f", "simpl3", "", f"|- ( {PC} -> F e. ( J Cn K ) )"),
        ("a", "simpr", "", f"|- ( {PC} -> A e. X )"),
        ("ffi", "cnf2", "", f"|- ( {HC} -> F : X --> Y )"),
        ("ff", "syl3anc", "j k f ffi"),
        ("fni", "ffn", "", "|- ( F : X --> Y -> F Fn X )"),
        ("fn", "syl", "ff fni"),
        ("sxa", "a1i", "sx", f"|- ( {PC} -> S C_ X )"),
        ("sci", "conncompconn", "1", f"|- ( ( {TJ} /\\ A e. X ) -> "
         "( J |`t S ) e. Conn )"),
        ("sc", "syl2anc", "j a sci"),
        ("jui", "toponuni", "", f"|- ( {TJ} -> X = U. J )"),
        ("ju", "syl", "j jui"),
        ("su", "sseqtrd", "sxa ju"),
        ("e", "eqid", "", "|- U. J = U. J"),
        ("ic", "connima", "e f su sc", f"|- ( {PC} -> ( K |`t {FS} ) e. "
         "Conn )"),
        ("asi", "conncompid", "1", f"|- ( ( {TJ} /\\ A e. X ) -> A e. S )"),
        ("as", "syl2anc", "j a asi"),
        ("fai", "fnfvima", "", f"|- ( ( F Fn X /\\ S C_ X /\\ A e. S ) -> "
         f"( F ` A ) e. {FS} )"),
        ("fa", "syl3anc", "fn sxa as fai"),
        ("im", "imassrn", "", f"|- {FS} C_ ran F"),
        ("rni", "frn", "", "|- ( F : X --> Y -> ran F C_ Y )"),
        ("rn", "syl", "ff rni"),
        ("iy", "sstrid", "im rn"),
        ("ci", "conncompss", "2", f"|- ( ( {FS} C_ Y /\\ ( F ` A ) e. {FS} "
         f"/\\ ( K |`t {FS} ) e. Conn ) -> {FS} C_ T )"),
        ("p", "syl3anc", "iy fa ic ci"),
        ("nj", "simpl1", "", f"|- ( {NC} -> {TJ} )"),
        ("na", "simpr", "", f"|- ( {NC} -> -. A e. X )"),
        ("nb0", "conncompn0", "1", f"|- ( {TJ} -> ( S =/= (/) <-> "
         "A e. X ) )"),
        ("nb", "syl", "nj nb0"),
        ("nm", "mtbird", "na nb"),
        ("nn", "nne", "", "|- ( -. S =/= (/) <-> S = (/) )"),
        ("n0", "sylib", "nm nn"),
        ("ni", "imaeq2d", "n0", f"|- ( {NC} -> {FS} = ( F \" (/) ) )"),
        ("i0", "ima0", "", "|- ( F \" (/) ) = (/)"),
        ("ni2", "eqtrdi", "ni i0"),
        ("z", "0ss", "", "|- (/) C_ T"),
        ("za", "a1i", "z", f"|- ( {NC} -> (/) C_ T )"),
        ("n", "eqsstrd", "ni2 za"),
        ("qed", "pm2.61dan", "p n"),
    ],
)

RY = f"{{ y e. {CL} | A e. y }}"
PI = f"( {TJ} /\\ y e. {CL} )"
conncompint = dict(
    label="conncompint", lean="connectedComponent__subset__iInter__isClopen",
    module=CLOPEN,
    text="The connected component of ` A ` lies in the intersection of the "
    "clopen sets containing ` A ` .  Compare ~ conncompclo .",
    hyps=[H1],
    concl=f"|- ( {TJ} -> S C_ |^| {RY} )",
    dvlines=["$d x y $.", "$d x A $.", "$d x J $.", "$d x X $.",
             "$d y A $.", "$d y J $.", "$d y S $.", "$d y X $."],
    steps=[
        ("c", "conncompclo", "1", f"|- ( ( {TJ} /\\ y e. {CL} /\\ A e. y ) "
         "-> S C_ y )"),
        ("c2", "3expia", "c"),
        ("r", "ralrimiva", "c2"),
        ("s", "ssintrab", "", f"|- ( S C_ |^| {RY} <-> A. y e. {CL} "
         "( A e. y -> S C_ y ) )"),
        ("qed", "sylibr", "r s"),
    ],
)

C = f"U. {rab('y')}"
PU = f"( {TJ} /\\ T e. {CL} )"
QU = f"( {PU} /\\ y e. T )"
conncompiun = dict(
    label="conncompiun", lean="IsClopen.biUnion__connectedComponent__eq",
    module=CLOPEN,
    text="A clopen set is the union of the connected components of its "
    "points.",
    hyps=[],
    concl=f"|- ( {PU} -> U_ y e. T {C} = T )",
    dvlines=["$d x y $.", "$d x J $.", "$d x X $.", "$d y J $.",
             "$d y T $.", "$d y X $."],
    steps=[
        ("e", "eqid", "", f"|- {C} = {C}"),
        ("qj", "simpll", "", f"|- ( {QU} -> {TJ} )"),
        ("qt", "simplr", "", f"|- ( {QU} -> T e. {CL} )"),
        ("qy", "simpr", "", f"|- ( {QU} -> y e. T )"),
        ("ci", "conncompclo", "e", f"|- ( ( {TJ} /\\ T e. {CL} /\\ y e. T ) "
         f"-> {C} C_ T )"),
        ("c", "syl3anc", "qj qt qy ci"),
        ("r1", "ralrimiva", "c"),
        ("s1i", "iunss", "", f"|- ( U_ y e. T {C} C_ T <-> A. y e. T {C} "
         "C_ T )"),
        ("s1", "sylibr", "r1 s1i"),
        ("tji", "elinel1", "", f"|- ( T e. {CL} -> T e. J )"),
        ("tj", "syl", "qt tji"),
        ("txi", "toponss", "", f"|- ( ( {TJ} /\\ T e. J ) -> T C_ X )"),
        ("tx", "syl2anc", "qj tj txi"),
        ("yx", "sseldd", "tx qy"),
        ("yii", "conncompid", "e", f"|- ( ( {TJ} /\\ y e. X ) -> "
         f"y e. {C} )"),
        ("yi", "syl2anc", "qj yx yii"),
        ("sn", "snssd", "yi"),
        ("r2", "ralrimiva", "sn"),
        ("s2i", "ss2iun", "", f"|- ( A. y e. T {{ y }} C_ {C} -> "
         f"U_ y e. T {{ y }} C_ U_ y e. T {C} )"),
        ("s2", "syl", "r2 s2i"),
        ("id", "iunid", "", "|- U_ y e. T { y } = T"),
        ("s3", "eqsstrrid", "id s2"),
        ("qed", "eqssd", "s1 s3"),
    ],
)

AL = f"A. y e. X {C} = X"
PT = f"( {TJ} /\\ J e. Conn )"
QT = f"( {PT} /\\ y e. X )"
P2 = f"( {TJ} /\\ {AL} )"
Z2 = f"( {P2} /\\ X = (/) )"
N2 = f"( {P2} /\\ X =/= (/) )"
N3 = f"( {TJ} /\\ X =/= (/) )"
R3 = f"( ( {N3} /\\ y e. X ) /\\ {C} = X )"
conncomptop = dict(
    label="conncomptop", lean="preconnectedSpace__iff__connectedComponent",
    module=BASIC,
    text="A topology is connected if and only if the connected component "
    "of every point is the whole space.",
    hyps=[],
    concl=f"|- ( {TJ} -> ( J e. Conn <-> {AL} ) )",
    dvlines=["$d x y $.", "$d x J $.", "$d x X $.", "$d y J $.",
             "$d y X $."],
    steps=[
        ("e", "eqid", "", f"|- {C} = {C}"),
    ] + sub("cs", C, rab("y"), "e") + [
        ("j", "simpll", "", f"|- ( {QT} -> {TJ} )"),
        ("jc", "simplr", "", f"|- ( {QT} -> J e. Conn )"),
        ("y", "simpr", "", f"|- ( {QT} -> y e. X )"),
    ] + restx("rx", QT) + [
        ("xc", "eqeltrd", "rx jc"),
        ("xx", "ssid", "", "|- X C_ X"),
        ("xxa", "a1i", "xx", f"|- ( {QT} -> X C_ X )"),
        ("ci", "conncompss", "e", f"|- ( ( X C_ X /\\ y e. X /\\ "
         f"( J |`t X ) e. Conn ) -> X C_ {C} )"),
        ("c", "syl3anc", "xxa y xc ci"),
        ("csa", "a1i", "cs", f"|- ( {QT} -> {C} C_ X )"),
        ("eq", "eqssd", "csa c"),
        ("fw", "ralrimiva", "eq"),
        ("zj", "simpll", "", f"|- ( {Z2} -> {TJ} )"),
        ("zx", "simpr", "", f"|- ( {Z2} -> X = (/) )"),
        ("zti", "topontop", "", f"|- ( {TJ} -> J e. Top )"),
        ("zt", "syl", "zj zti"),
        ("zui", "toponuni", "", f"|- ( {TJ} -> X = U. J )"),
        ("zu", "syl", "zj zui"),
        ("zu2", "eqtr3d", "zu zx"),
        ("z0i", "0top", "", "|- ( J e. Top -> ( U. J = (/) <-> "
         "J = { (/) } ) )"),
        ("z0", "syl", "zt z0i"),
        ("zs", "mpbid", "zu2 z0"),
        ("zd", "dfsn2", "", "|- { (/) } = { (/) , (/) }"),
        ("zi", "indisconn", "", "|- { (/) , (/) } e. Conn"),
        ("zc", "eqeltri", "zd zi"),
        ("zca", "a1i", "zc", f"|- ( {Z2} -> {{ (/) }} e. Conn )"),
        ("z", "eqeltrd", "zs zca"),
        ("nn", "simpr", "", f"|- ( {N2} -> X =/= (/) )"),
        ("nr", "simplr", "", f"|- ( {N2} -> {AL} )"),
        ("nzi", "r19.2z", "", f"|- ( ( X =/= (/) /\\ {AL} ) -> "
         f"E. y e. X {C} = X )"),
        ("nz", "syl2anc", "nn nr nzi"),
        ("j", "simplll", "", f"|- ( {R3} -> {TJ} )"),
        ("ry", "simplr", "", f"|- ( {R3} -> y e. X )"),
        ("re", "simpr", "", f"|- ( {R3} -> {C} = X )"),
        ("rci", "conncompconn", "e", f"|- ( ( {TJ} /\\ y e. X ) -> "
         f"( J |`t {C} ) e. Conn )"),
        ("rc", "syl2anc", "j ry rci"),
        ("ro", "oveq2d", "re", f"|- ( {R3} -> ( J |`t {C} ) = "
         "( J |`t X ) )"),
    ] + restx("sx", R3) + [
        ("rj", "eqtrd", "ro sx"),
        ("r", "eqeltrrd", "rj rc"),
        ("rex", "ex", "r"),
        ("rl", "rexlimdva", "rex"),
        ("nj", "simpll", "", f"|- ( {N2} -> {TJ} )"),
        ("n3", "jca", "nj nn"),
        ("rl2", "syl", "n3 rl"),
        ("n", "mpd", "nz rl2"),
        ("bw", "pm2.61dane", "z n"),
        ("qed", "impbida", "fw bw"),
    ],
)

HU = [
    ("1", "|- ( ph -> J e. ( TopOn ` X ) )"),
    ("2", "|- ( ph -> A C_ X )"),
    ("3", "|- ( ph -> ( J |`t A ) e. Conn )"),
    ("4", "|- ( ph -> U e. J )"),
    ("5", "|- ( ph -> V e. J )"),
    ("6", "|- ( ph -> ( U i^i V ) = (/) )"),
    ("7", "|- ( ph -> A C_ ( U u. V ) )"),
]
PS = "( ph /\\ ( V i^i A ) =/= (/) )"
connsubunl = dict(
    label="connsubunl", lean="IsPreconnected.subset__left__of__subset__union",
    module=BASIC,
    text="A connected subspace covered by two disjoint open sets, which "
    "meets the first of them, lies in the first.  Compare ~ nconnsubb .",
    hyps=HU + [("8", "|- ( ph -> ( U i^i A ) =/= (/) )")],
    concl="|- ( ph -> A C_ U )",
    steps=[
        ("w1", "ineq1d", "6", "|- ( ph -> ( ( U i^i V ) i^i A ) = "
         "( (/) i^i A ) )"),
        ("w0", "0in", "", "|- ( (/) i^i A ) = (/)"),
        ("w", "eqtrdi", "w1 w0"),
        ("a1", "adantr", "1", f"|- ( {PS} -> J e. ( TopOn ` X ) )"),
        ("a2", "adantr", "2", f"|- ( {PS} -> A C_ X )"),
        ("a4", "adantr", "4", f"|- ( {PS} -> U e. J )"),
        ("a5", "adantr", "5", f"|- ( {PS} -> V e. J )"),
        ("a8", "adantr", "8", f"|- ( {PS} -> ( U i^i A ) =/= (/) )"),
        ("ad", "simpr", "", f"|- ( {PS} -> ( V i^i A ) =/= (/) )"),
        ("aw", "adantr", "w", f"|- ( {PS} -> ( ( U i^i V ) i^i A ) = "
         "(/) )"),
        ("a7", "adantr", "7", f"|- ( {PS} -> A C_ ( U u. V ) )"),
        ("nc", "nconnsubb", "a1 a2 a4 a5 a8 ad aw a7"),
        ("a3", "adantr", "3", f"|- ( {PS} -> ( J |`t A ) e. Conn )"),
        ("m", "pm2.65da", "a3 nc"),
        ("mn", "nne", "", "|- ( -. ( V i^i A ) =/= (/) <-> "
         "( V i^i A ) = (/) )"),
        ("m2", "sylib", "m mn"),
        ("ic", "incom", "", "|- ( A i^i V ) = ( V i^i A )"),
        ("m3", "eqtrid", "ic m2"),
        ("uc", "uncom", "", "|- ( U u. V ) = ( V u. U )"),
        ("s", "sseqtrdi", "7 uc"),
        ("di", "disjssun", "", "|- ( ( A i^i V ) = (/) -> "
         "( A C_ ( V u. U ) <-> A C_ U ) )"),
        ("d", "syl", "m3 di"),
        ("qed", "mpbid", "s d"),
    ],
)

PZ = "( ph /\\ ( U i^i A ) = (/) )"
PN = "( ph /\\ ( U i^i A ) =/= (/) )"
connsubun = dict(
    label="connsubun", lean="IsPreconnected.subset__or__subset",
    module=BASIC,
    text="A connected subspace covered by two disjoint open sets lies in "
    "one of them.  Compare ~ connsubunl .",
    hyps=HU,
    concl="|- ( ph -> ( A C_ U \\/ A C_ V ) )",
    steps=[
        ("z", "simpr", "", f"|- ( {PZ} -> ( U i^i A ) = (/) )"),
        ("ic", "incom", "", "|- ( A i^i U ) = ( U i^i A )"),
        ("z2", "eqtrid", "ic z"),
        ("di", "disjssun", "", "|- ( ( A i^i U ) = (/) -> "
         "( A C_ ( U u. V ) <-> A C_ V ) )"),
        ("d", "syl", "z2 di"),
        ("z7", "adantr", "7", f"|- ( {PZ} -> A C_ ( U u. V ) )"),
        ("zv", "mpbid", "z7 d"),
        ("zo", "olcd", "zv", f"|- ( {PZ} -> ( A C_ U \\/ A C_ V ) )"),
        ("n1", "adantr", "1", f"|- ( {PN} -> J e. ( TopOn ` X ) )"),
        ("n2", "adantr", "2", f"|- ( {PN} -> A C_ X )"),
        ("n3", "adantr", "3", f"|- ( {PN} -> ( J |`t A ) e. Conn )"),
        ("n4", "adantr", "4", f"|- ( {PN} -> U e. J )"),
        ("n5", "adantr", "5", f"|- ( {PN} -> V e. J )"),
        ("n6", "adantr", "6", f"|- ( {PN} -> ( U i^i V ) = (/) )"),
        ("n7", "adantr", "7", f"|- ( {PN} -> A C_ ( U u. V ) )"),
        ("n8", "simpr", "", f"|- ( {PN} -> ( U i^i A ) =/= (/) )"),
        ("nu", "connsubunl", "n1 n2 n3 n4 n5 n6 n7 n8"),
        ("no", "orcd", "nu", f"|- ( {PN} -> ( A C_ U \\/ A C_ V ) )"),
        ("qed", "pm2.61dane", "zo no"),
    ],
)

ALL = [conncompn0, conncompdisj, conncompeq, conncompeqb, cnconncomp,
       conncompint, conncompiun, conncomptop, connsubunl, connsubun]
