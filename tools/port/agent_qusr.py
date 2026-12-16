"""Classes in quotient rings by ideals from Mathlib."""
AUTHOR = "opus"
QDEFS = "Mathlib.RingTheory.Ideal.Quotient.Defs"
QBASIC = "Mathlib.RingTheory.Ideal.Quotient.Basic"
HYPS = {
    "u": "|- U = ( R /s ( R ~QG S ) )",
    "i": "|- I = ( LIdeal ` R )",
    "i2": "|- I = ( 2Ideal ` R )",
    "b": "|- B = ( Base ` R )",
    "m": "|- .- = ( -g ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "k": "|- K = ( RSpan ` R )",
    "d": "|- .|| = ( ||r ` R )",
}
RS = "( R ~QG S )"
LI = "( LIdeal ` R )"
TI = "( 2Ideal ` R )"
SG = "S e. ( SubGrp ` R )"
NS = "S e. ( NrmSGrp ` R )"
RI = "( R e. Ring /\\ S e. I )"
Z = "( 0g ` U )"
ONE = "( 1r ` U )"


def hyps(names):
    """Returns the hypotheses with the given short names."""
    out = []
    for h in names.split():
        out.append(("i" if h == "i2" else h, HYPS[h]))
    return out


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def nsg(c):
    """Returns steps proving that the left ideal is a normal subgroup."""
    return [
        ("sgi", "lidlsubg", "i", f"|- ( {RI} -> {SG} )"),
        ("sg", "syl2anc", "r s sgi", f"|- ( {c} -> {SG} )"),
        ("abi", "ringabl", "", "|- ( R e. Ring -> R e. Abel )"),
        ("ab", "syl", "r abi"),
        ("ani", "ablnsg", "",
         "|- ( R e. Abel -> ( NrmSGrp ` R ) = ( SubGrp ` R ) )"),
        ("an", "syl", "ab ani"),
        ("ns", "eleqtrrd", "sg an", f"|- ( {c} -> {NS} )"),
    ]


def ec(a, rel=RS):
    """Returns the class of an element."""
    return f"[ {a} ] {rel}"


C1 = f"( {RI} /\\ ( X e. B /\\ Y e. B ) )"
quslidleq = dict(
    label="quslidleq", lean="Ideal.Quotient.eq", module=QDEFS,
    text="Two classes modulo a left ideal are equal iff the difference of "
    "their representatives is in the ideal.  Compare ~ eqgeqsub and "
    "~ qusecsub .",
    hyps=hyps("i b m"),
    concl=f"|- ( {C1} -> ( {ec('X')} = {ec('Y')} <-> ( X .- Y ) e. S ) )",
    steps=[
        ("r", "simpll", "", f"|- ( {C1} -> R e. Ring )"),
        ("s", "simplr", "", f"|- ( {C1} -> S e. I )"),
        ("x", "simprl", "", f"|- ( {C1} -> X e. B )"),
        ("y", "simprr", "", f"|- ( {C1} -> Y e. B )"),
        *nsg(C1),
        eqid("re", RS),
        ("qi", "eqgeqsub", "b m re",
         f"|- ( ( {NS} /\\ X e. B /\\ Y e. B ) -> "
         f"( {ec('X')} = {ec('Y')} <-> ( X .- Y ) e. S ) )"),
        ("qed", "syl3anc", "ns x y qi"),
    ],
)

quslidleq0 = dict(
    label="quslidleq0", lean="Ideal.Quotient.eq__zero__iff__mem",
    module=QDEFS,
    text="The class of an element modulo a left ideal is zero iff the "
    "element is in the ideal.  Compare ~ quseq0 .",
    hyps=hyps("u i"),
    concl=f"|- ( {RI} -> ( {ec('X')} = {Z} <-> X e. S ) )",
    steps=[
        ("r", "simpl", "", f"|- ( {RI} -> R e. Ring )"),
        ("s", "simpr", "", f"|- ( {RI} -> S e. I )"),
        *nsg(RI),
        ("qi", "quseq0", "u",
         f"|- ( {NS} -> ( {ec('X')} = {Z} <-> X e. S ) )"),
        ("qed", "syl", "ns qi"),
    ],
)


def one(c):
    """Returns steps giving the left ideal and the class of one."""
    return [
        ("s2", "eleqtrdi", "s i", f"|- ( {c} -> S e. {TI} )"),
        ("sl", "2idllidld", "s2", f"|- ( {c} -> S e. {LI} )"),
        eqid("le", LI),
        ("q1i", "qus1", "u i o",
         f"|- ( {RI} -> ( U e. Ring /\\ {ec('.1.')} = {ONE} ) )"),
        ("q1a", "syl2anc", "r s q1i"),
        ("q1", "simprd", "q1a", f"|- ( {c} -> {ec('.1.')} = {ONE} )"),
    ]


C2 = f"( {RI} /\\ X e. B )"
qus2idleq1 = dict(
    label="qus2idleq1", lean="Ideal.Quotient.mk__eq__one__iff__sub__mem",
    module=QDEFS,
    text="The class of an element modulo a two-sided ideal is the unity "
    "iff the element minus one is in the ideal.  Compare ~ quslidleq .",
    hyps=hyps("u i2 b m o"),
    concl=f"|- ( {C2} -> ( {ec('X')} = {ONE} <-> ( X .- .1. ) e. S ) )",
    steps=[
        ("r", "simpll", "", f"|- ( {C2} -> R e. Ring )"),
        ("s", "simplr", "", f"|- ( {C2} -> S e. I )"),
        ("x", "simpr", "", f"|- ( {C2} -> X e. B )"),
        *one(C2),
        ("e1", "eqeq2d", "q1",
         f"|- ( {C2} -> ( {ec('X')} = {ec('.1.')} <-> {ec('X')} = {ONE} ) )"),
        ("oi", "ringidcl", "b o", "|- ( R e. Ring -> .1. e. B )"),
        ("ob", "syl", "r oi"),
        ("qi", "quslidleq", "le b m",
         f"|- ( ( ( R e. Ring /\\ S e. {LI} ) /\\ ( X e. B /\\ .1. e. B ) ) "
         f"-> ( {ec('X')} = {ec('.1.')} <-> ( X .- .1. ) e. S ) )"),
        ("q", "syl22anc", "r sl x ob qi"),
        ("qed", "bitr3d", "e1 q"),
    ],
)

O1 = "( 1r ` R )"
qus0eq1 = dict(
    label="qus0eq1", lean="Ideal.Quotient.zero__eq__one__iff", module=QBASIC,
    text="In the quotient of a ring by a two-sided ideal, zero equals the "
    "unity iff the ideal is the whole ring.  Compare ~ 2idl1el .",
    hyps=hyps("u i2 b"),
    concl=f"|- ( {RI} -> ( {Z} = {ONE} <-> S = B ) )",
    steps=[
        eqid("o", O1),
        ("r", "simpl", "", f"|- ( {RI} -> R e. Ring )"),
        ("s", "simpr", "", f"|- ( {RI} -> S e. I )"),
        *[tuple(x.replace(".1.", O1) for x in st) for st in one(RI)],
        ("e1", "eqeq2d", "q1",
         f"|- ( {RI} -> ( {Z} = {ec(O1)} <-> {Z} = {ONE} ) )"),
        ("ec", "eqcom", "",
         f"|- ( {Z} = {ec(O1)} <-> {ec(O1)} = {Z} )"),
        ("zi", "quslidleq0", "u le",
         f"|- ( ( R e. Ring /\\ S e. {LI} ) -> "
         f"( {ec(O1)} = {Z} <-> {O1} e. S ) )"),
        ("z", "syl2anc", "r sl zi"),
        ("c1", "bitrid", "ec z"),
        ("c2", "bitr3d", "e1 c1"),
        ("ii", "2idl1el", "i b o",
         f"|- ( {RI} -> ( {O1} e. S <-> S = B ) )"),
        ("qed", "bitrd", "c2 ii"),
    ],
)

qus0ne1 = dict(
    label="qus0ne1", lean="Ideal.Quotient.zero__ne__one__iff", module=QBASIC,
    text="In the quotient of a ring by a two-sided ideal, zero differs from "
    "the unity iff the ideal is proper.  Compare ~ qus0eq1 .",
    hyps=hyps("u i2 b"),
    concl=f"|- ( {RI} -> ( {Z} =/= {ONE} <-> S =/= B ) )",
    steps=[
        ("e", "qus0eq1", "u i b",
         f"|- ( {RI} -> ( {Z} = {ONE} <-> S = B ) )"),
        ("qed", "necon3bid", "e"),
    ],
)

qusnzrb = dict(
    label="qusnzrb", lean="Ideal.Quotient.nontrivial__iff", module=QBASIC,
    text="The quotient of a ring by a two-sided ideal is a nonzero ring "
    "iff the ideal is proper.  Compare ~ qsnzr .",
    hyps=hyps("u i2 b"),
    concl=f"|- ( {RI} -> ( U e. NzRing <-> S =/= B ) )",
    steps=[
        eqid("oe", ONE),
        eqid("ze", Z),
        ("nzi", "isnzr", "oe ze",
         f"|- ( U e. NzRing <-> ( U e. Ring /\\ {ONE} =/= {Z} ) )"),
        ("ri", "qusring", "u i", f"|- ( {RI} -> U e. Ring )"),
        ("ba", "biantrurd", "ri",
         f"|- ( {RI} -> ( {ONE} =/= {Z} <-> "
         f"( U e. Ring /\\ {ONE} =/= {Z} ) ) )"),
        ("n1", "bitr4id", "nzi ba"),
        ("nc", "necom", "", f"|- ( {ONE} =/= {Z} <-> {Z} =/= {ONE} )"),
        ("n2", "bitrdi", "n1 nc"),
        ("ne", "qus0ne1", "u i b",
         f"|- ( {RI} -> ( {Z} =/= {ONE} <-> S =/= B ) )"),
        ("qed", "bitrd", "n2 ne"),
    ],
)

KX = "( K ` { X } )"
RK = f"( R ~QG {KX} )"
HU = ("u", f"|- U = ( R /s {RK} )")
C3 = "( R e. Ring /\\ X e. B /\\ Y e. B )"
qusrspsneq0 = dict(
    label="qusrspsneq0", lean="Ideal.Quotient.eq__zero__iff__dvd",
    module=QBASIC,
    text="The class of ` Y ` modulo the ideal generated by ` X ` is zero "
    "iff ` Y ` is a left multiple of ` X ` .  Compare ~ quslidleq0 .",
    hyps=[HU] + hyps("b k d"),
    concl=f"|- ( {C3} -> ( {ec('Y', RK)} = {Z} <-> X .|| Y ) )",
    dvlines=[f"$d x {v} $." for v in ("B", "K", "R", "U", "X", "Y", ".||")],
    steps=[
        eqid("le", LI),
        ("r", "simp1", "", f"|- ( {C3} -> R e. Ring )"),
        ("x", "simp2", "", f"|- ( {C3} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {C3} -> Y e. B )"),
        ("sx", "snssd", "x", f"|- ( {C3} -> {{ X }} C_ B )"),
        ("cli", "rspcl", "k b le",
         f"|- ( ( R e. Ring /\\ {{ X }} C_ B ) -> {KX} e. {LI} )"),
        ("cl", "syl2anc", "r sx cli"),
        ("zi", "quslidleq0", "u le",
         f"|- ( ( R e. Ring /\\ {KX} e. {LI} ) -> "
         f"( {ec('Y', RK)} = {Z} <-> Y e. {KX} ) )"),
        ("z", "syl2anc", "r cl zi"),
        ("sni", "rspsn", "b k d",
         f"|- ( ( R e. Ring /\\ X e. B ) -> {KX} = {{ x | X .|| x }} )"),
        ("sn", "syl2anc", "r x sni"),
        ("el", "eleq2d", "sn",
         f"|- ( {C3} -> ( Y e. {KX} <-> Y e. {{ x | X .|| x }} ) )"),
        ("bq", "breq2", "", "|- ( x = Y -> ( X .|| x <-> X .|| Y ) )"),
        ("abi", "elabg", "bq",
         "|- ( Y e. B -> ( Y e. { x | X .|| x } <-> X .|| Y ) )"),
        ("ab", "syl", "y abi"),
        ("c1", "bitrd", "z el"),
        ("qed", "bitrd", "c1 ab"),
    ],
)

C4 = "( R e. Ring /\\ X e. B )"
qusrspsn0 = dict(
    label="qusrspsn0", lean="Ideal.Quotient.mk__singleton__self",
    module=QBASIC,
    text="The class of an element modulo the ideal it generates is zero.  "
    "Compare ~ qusrspsneq0 .",
    hyps=[HU] + hyps("b k"),
    concl=f"|- ( {C4} -> {ec('X', RK)} = {Z} )",
    steps=[
        eqid("le", LI),
        ("r", "simpl", "", f"|- ( {C4} -> R e. Ring )"),
        ("x", "simpr", "", f"|- ( {C4} -> X e. B )"),
        ("sx", "snssd", "x", f"|- ( {C4} -> {{ X }} C_ B )"),
        ("cli", "rspcl", "k b le",
         f"|- ( ( R e. Ring /\\ {{ X }} C_ B ) -> {KX} e. {LI} )"),
        ("cl", "syl2anc", "r sx cli"),
        ("zi", "quslidleq0", "u le",
         f"|- ( ( R e. Ring /\\ {KX} e. {LI} ) -> "
         f"( {ec('X', RK)} = {Z} <-> X e. {KX} ) )"),
        ("z", "syl2anc", "r cl zi"),
        ("idi", "rspsnid", "b k",
         f"|- ( ( R e. Ring /\\ X e. B ) -> X e. {KX} )"),
        ("qed", "mpbird", "idi z"),
    ],
)

ALL = [
    quslidleq, quslidleq0, qus2idleq1, qus0eq1, qus0ne1, qusnzrb,
    qusrspsneq0, qusrspsn0,
]
