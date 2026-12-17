"""Limits of real-indexed functions at infinity, second pass, from Mathlib."""
from agent_rlimfn import P, MB, HV, HL, EVB, dv, pre, konst

AUTHOR = "opus"
MONOID = "Mathlib.Topology.Algebra.Monoid.Defs"
CDIV = "Mathlib.Topology.Algebra.Group.ContinuousDiv"
SEP = "Mathlib.Topology.Separation.Basic"
OCL = "Mathlib.Topology.Order.OrderClosed"
HC = ("3", "|- ( ph -> C e. CC )")

rlimsubc = dict(
    label="rlimsubc", lean="Filter.Tendsto.sub__const", module=CDIV,
    text="Limit of a function minus a constant ` C ` .  Compare "
    "~ rlimsub .",
    hyps=[HV, HL, HC],
    concl="|- ( ph -> ( x e. A |-> ( B - C ) ) ~~>r ( D - C ) )",
    steps=pre() + konst("C", "3") + [("qed", "rlimsub", "bc cc 2 kl")],
    dvlines=dv("x", "A C D ph"),
)

rlimmulc = dict(
    label="rlimmulc", lean="Filter.Tendsto.mul__const", module=MONOID,
    text="Limit of a function multiplied on the right by a constant "
    "` C ` .  Compare ~ rlimmul and ~ rlimmulc2 .",
    hyps=[HV, HL, HC],
    concl="|- ( ph -> ( x e. A |-> ( B x. C ) ) ~~>r ( D x. C ) )",
    steps=pre() + konst("C", "3") + [("qed", "rlimmul", "bc cc 2 kl")],
    dvlines=dv("x", "A C D ph"),
)

rlimaddc2 = dict(
    label="rlimaddc2", lean="Filter.Tendsto.const__add", module=MONOID,
    text="Limit of a constant ` C ` plus a function.  Compare "
    "~ rlimadd and ~ rlimaddc1 .",
    hyps=[HV, HL, HC],
    concl="|- ( ph -> ( x e. A |-> ( C + B ) ) ~~>r ( C + D ) )",
    steps=pre() + konst("C", "3") + [("qed", "rlimadd", "cc bc kl 2")],
    dvlines=dv("x", "A C D ph"),
)

AB = "( abs ` ( B - D ) )"
AD = "( abs ` ( D - C ) )"
LT = f"{AB} < {AD}"
rlimneev = dict(
    label="rlimneev", lean="Filter.Tendsto.eventually__ne", module=SEP,
    text="If a function converges to a limit different from ` C ` , then "
    "its values are eventually different from ` C ` .  Compare "
    "~ rlimgtev .",
    hyps=[HV, HL, HC, ("4", "|- ( ph -> D =/= C )")],
    concl=f"|- ( ph -> {EVB.format('B =/= C')} )",
    steps=pre() + [
        ("ne", "subne0d", "dc 3 4"),
        ("dmc", "subcld", "dc 3"),
        ("rp", "absrpcld", "dmc ne"),
        ("al", "ralrimiva", "bc", "|- ( ph -> A. x e. A B e. CC )"),
        ("ri", "rlimi", "al rp 2", f"|- ( ph -> {EVB.format(LT)} )"),
        ("a3", "adantr", "dc", f"|- ( {P} -> D e. CC )"),
        ("a4", "adantr", "3", f"|- ( {P} -> C e. CC )"),
        ("e1", "oveq1", "", "|- ( C = B -> ( C - D ) = ( B - D ) )"),
        ("e2", "fveq2d", "e1",
         f"|- ( C = B -> ( abs ` ( C - D ) ) = {AB} )"),
        ("e3", "eqcoms", "e2"),
        ("e4", "a1i", "e3",
         f"|- ( {P} -> ( B = C -> ( abs ` ( C - D ) ) = {AB} ) )"),
        ("e5", "abssubd", "a3 a4"),
        ("e6", "eqeq1d", "e5",
         f"|- ( {P} -> ( {AD} = {AB} <-> ( abs ` ( C - D ) ) = {AB} ) )"),
        ("eq", "sylibrd", "e4 e6"),
        ("nc", "necon3d", "eq"),
        ("bd", "subcld", "bc a3"),
        ("abr", "abscld", "bd"),
        ("lti", "ltne", "",
         f"|- ( ( {AB} e. RR /\\ {LT} ) -> {AD} =/= {AB} )"),
        ("lt", "sylan", "abr lti"),
        ("lx", "ex", "lt"),
        ("in", "syld", "lx nc"),
        ("im", "imim2d", "in",
         f"|- ( {P} -> ( ( y <_ x -> {LT} ) -> ( y <_ x -> B =/= C ) ) )"),
        ("ra", "ralimdva", "im"),
        ("rx", "reximdv", "ra",
         f"|- ( ph -> ( {EVB.format(LT)} -> {EVB.format('B =/= C')} ) )"),
        ("qed", "mpd", "ri rx"),
    ],
    dvlines=dv("x", "A C D ph") + dv("y", "x A B C D ph"),
)

MC = "( x e. A |-> C )"
G0 = "0 < ( C - B )"
rlimltev2 = dict(
    label="rlimltev2", lean="Filter.Tendsto.eventually__lt", module=OCL,
    text="If two real functions converge to limits ` D < E ` , then "
    "eventually the first is less than the second.  Compare ~ rlimgtev .",
    hyps=[("1", f"|- ( {P} -> B e. RR )"), ("2", f"|- ( {P} -> C e. RR )"),
          ("3", f"|- ( ph -> {MB} ~~>r D )"),
          ("4", f"|- ( ph -> {MC} ~~>r E )"),
          ("5", "|- ( ph -> D e. RR )"), ("6", "|- ( ph -> E e. RR )"),
          ("7", "|- ( ph -> D < E )")],
    concl=f"|- ( ph -> {EVB.format('B < C')} )",
    steps=[
        ("sl", "rlimsub", "2 1 4 3"),
        ("cb", "resubcld", "2 1"),
        ("ed", "resubcld", "6 5"),
        ("z", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("pd", "posdifd", "5 6"),
        ("p0", "mpbid", "7 pd"),
        ("gt", "rlimgtev", "cb sl ed z p0",
         f"|- ( ph -> {EVB.format(G0)} )"),
        ("pp", "posdifd", "1 2"),
        ("ib", "imbi2d", "pp",
         f"|- ( {P} -> ( ( y <_ x -> B < C ) <-> ( y <_ x -> {G0} ) ) )"),
        ("rb", "ralbidva", "ib"),
        ("xb", "rexbidv", "rb",
         f"|- ( ph -> ( {EVB.format('B < C')} <-> {EVB.format(G0)} ) )"),
        ("qed", "mpbird", "gt xb"),
    ],
    dvlines=dv("x", "A D E ph") + dv("y", "x A B C D E ph"),
)

ALL = [rlimsubc, rlimmulc, rlimaddc2, rlimneev, rlimltev2]
