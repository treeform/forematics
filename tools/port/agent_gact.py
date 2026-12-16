"""Group actions: inverse cancellation, orbits and stabilizers, from Mathlib."""
AUTHOR = "opus"
ADEFS = "Mathlib.Algebra.Group.Action.Defs"
GDEFS = "Mathlib.GroupTheory.GroupAction.Defs"
HB = ("b", "|- X = ( Base ` G )")
HN = ("n", "|- N = ( invg ` G )")
# The newline keeps the hypothesis line under 80 characters, as in gaorb.
HO = ("o", "|- .~ = { <. x , y >. |\n      "
      "( { x , y } C_ Y /\\ E. g e. X ( g .(+) x ) = y ) }")
GA = ".(+) e. ( G GrpAct Y )"
P = f"( {GA} /\\ A e. Y )"
P2 = f"( {P} /\\ B e. X )"
NA = "( N ` A )"
OA = "[ A ] .~"
REL = ("rel", "relopabi", "o", "|- Rel .~")
VARS = ("A", "B", "C", "G", "X", "Y", ".(+)", ".~")


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


DV = dvs(("g", "h", "x", "y"), VARS)


def relel(name, a, b):
    """Returns a step unfolding membership in an equivalence class."""
    return [
        (name + "i", "relelec", "",
         f"|- ( Rel .~ -> ( {a} e. [ {b} ] .~ <-> {b} .~ {a} ) )"),
        (name, "ax-mp", f"rel {name}i"),
    ]


C1 = f"( {GA} /\\ ( A e. X /\\ B e. Y ) )"
gainvcan1 = dict(
    label="gainvcan1", lean="inv__smul__smul", module=ADEFS,
    text="Acting with a group element and then with its inverse gives back "
    "the original point.",
    hyps=[HB, HN],
    concl=f"|- ( {C1} -> ( {NA} .(+) ( A .(+) B ) ) = B )",
    steps=[
        ("ga", "simpl", "", f"|- ( {C1} -> {GA} )"),
        ("ax", "simprl", "", f"|- ( {C1} -> A e. X )"),
        ("by", "simprr", "", f"|- ( {C1} -> B e. Y )"),
        ("fi", "gaf", "b", f"|- ( {GA} -> .(+) : ( X X. Y ) --> Y )"),
        ("f", "syl", "ga fi"),
        ("c", "fovcdmd", "f ax by", f"|- ( {C1} -> ( A .(+) B ) e. Y )"),
        ("ki", "gacan", "b n",
         f"|- ( ( {GA} /\\ ( A e. X /\\ B e. Y /\\ ( A .(+) B ) e. Y ) ) -> "
         f"( ( A .(+) B ) = ( A .(+) B ) <-> "
         f"( {NA} .(+) ( A .(+) B ) ) = B ) )"),
        ("k", "syl13anc", "ga ax by c ki"),
        ("r", "eqidd", "", f"|- ( {C1} -> ( A .(+) B ) = ( A .(+) B ) )"),
        ("qed", "mpbid", "r k"),
    ],
)

NB = f"( {NA} .(+) B )"
gainvcan2 = dict(
    label="gainvcan2", lean="smul__inv__smul", module=ADEFS,
    text="Acting with the inverse of a group element and then with the "
    "element gives back the original point.",
    hyps=[HB, HN],
    concl=f"|- ( {C1} -> ( A .(+) {NB} ) = B )",
    steps=[
        ("ga", "simpl", "", f"|- ( {C1} -> {GA} )"),
        ("ax", "simprl", "", f"|- ( {C1} -> A e. X )"),
        ("by", "simprr", "", f"|- ( {C1} -> B e. Y )"),
        ("gi", "gagrp", "", f"|- ( {GA} -> G e. Grp )"),
        ("g", "syl", "ga gi"),
        ("nxi", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ A e. X ) -> {NA} e. X )"),
        ("nx", "syl2anc", "g ax nxi"),
        ("fi", "gaf", "b", f"|- ( {GA} -> .(+) : ( X X. Y ) --> Y )"),
        ("f", "syl", "ga fi"),
        ("c", "fovcdmd", "f nx by", f"|- ( {C1} -> {NB} e. Y )"),
        ("ki", "gacan", "b n",
         f"|- ( ( {GA} /\\ ( A e. X /\\ {NB} e. Y /\\ B e. Y ) ) -> "
         f"( ( A .(+) {NB} ) = B <-> {NB} = {NB} ) )"),
        ("k", "syl13anc", "ga ax c by ki"),
        ("r", "eqidd", "", f"|- ( {C1} -> {NB} = {NB} )"),
        ("qed", "mpbird", "r k"),
    ],
)

C3 = f"( {GA} /\\ ( A e. X /\\ B e. Y /\\ C e. Y ) )"
gainveq = dict(
    label="gainveq", lean="inv__smul__eq__iff", module=ADEFS,
    text="Moving the action of a group element to the other side of an "
    "equation turns it into the action of the inverse.  Compare ~ gacan .",
    hyps=[HB, HN],
    concl=f"|- ( {C3} -> ( {NB} = C <-> B = ( A .(+) C ) ) )",
    steps=[
        ("ga", "simpl", "", f"|- ( {C3} -> {GA} )"),
        ("ax", "simpr1", "", f"|- ( {C3} -> A e. X )"),
        ("by", "simpr2", "", f"|- ( {C3} -> B e. Y )"),
        ("cy", "simpr3", "", f"|- ( {C3} -> C e. Y )"),
        ("ki", "gacan", "b n",
         f"|- ( ( {GA} /\\ ( A e. X /\\ C e. Y /\\ B e. Y ) ) -> "
         f"( ( A .(+) C ) = B <-> {NB} = C ) )"),
        ("k", "syl13anc", "ga ax cy by ki"),
        ("e", "eqcom", "", "|- ( ( A .(+) C ) = B <-> B = ( A .(+) C ) )"),
        ("qed", "bitr3di", "k e"),
    ],
)

R = "E. h e. X ( h .(+) A ) = B"
PH = f"( {P} /\\ h e. X )"
gaorbel = dict(
    label="gaorbel", lean="MulAction.mem__orbit__iff", module=GDEFS,
    text="Membership in the orbit of a point, which is its equivalence "
    "class for the orbit relation of ~ gaorber .",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {P} -> ( B e. {OA} <-> {R} ) )",
    steps=[
        REL,
        *relel("e1", "B", "A"),
        ("e2", "gaorb", "o",
         f"|- ( A .~ B <-> ( A e. Y /\\ B e. Y /\\ {R} ) )"),
        ("e3", "3anass", "",
         f"|- ( ( A e. Y /\\ B e. Y /\\ {R} ) <-> "
         f"( A e. Y /\\ ( B e. Y /\\ {R} ) ) )"),
        ("e4", "3bitri", "e1 e2 e3"),
        ("fi", "gaf", "b", f"|- ( {GA} -> .(+) : ( X X. Y ) --> Y )"),
        ("f", "ad2antrr", "fi",
         f"|- ( {PH} -> .(+) : ( X X. Y ) --> Y )"),
        ("hx", "simpr", "", f"|- ( {PH} -> h e. X )"),
        ("ay", "simplr", "", f"|- ( {PH} -> A e. Y )"),
        ("hc", "fovcdmd", "f hx ay", f"|- ( {PH} -> ( h .(+) A ) e. Y )"),
        ("q1", "eleq1", "",
         "|- ( ( h .(+) A ) = B -> ( ( h .(+) A ) e. Y <-> B e. Y ) )"),
        ("q2", "biimpcd", "q1"),
        ("q3", "syl", "hc q2"),
        ("q4", "rexlimdva", "q3", f"|- ( {P} -> ( {R} -> B e. Y ) )"),
        ("q5", "pm4.71rd", "q4"),
        ("a", "simpr", "", f"|- ( {P} -> A e. Y )"),
        ("q6", "biantrurd", "a",
         f"|- ( {P} -> ( ( B e. Y /\\ {R} ) <-> "
         f"( A e. Y /\\ ( B e. Y /\\ {R} ) ) ) )"),
        ("q7", "bitrd", "q5 q6"),
        ("qed", "bitr4id", "e4 q7"),
    ],
)

BA = "( B .(+) A )"
gaelorb = dict(
    label="gaelorb", lean="MulAction.mem__orbit", module=GDEFS,
    text="The result of acting on a point lies in the orbit of the point.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {P2} -> {BA} e. {OA} )",
    steps=[
        ("bx", "simpr", "", f"|- ( {P2} -> B e. X )"),
        ("r", "eqidd", "", f"|- ( {P2} -> {BA} = {BA} )"),
        ("m1", "oveq1", "", f"|- ( h = B -> ( h .(+) A ) = {BA} )"),
        ("m2", "eqeq1d", "m1",
         f"|- ( h = B -> ( ( h .(+) A ) = {BA} <-> {BA} = {BA} ) )"),
        ("m3", "rspcev", "m2",
         f"|- ( ( B e. X /\\ {BA} = {BA} ) -> "
         f"E. h e. X ( h .(+) A ) = {BA} )"),
        ("m", "syl2anc", "bx r m3"),
        ("ei", "gaorbel", "o b",
         f"|- ( {P} -> ( {BA} e. {OA} <-> "
         f"E. h e. X ( h .(+) A ) = {BA} ) )"),
        ("e", "adantr", "ei", f"|- ( {P2} -> ( {BA} e. {OA} <-> "
         f"E. h e. X ( h .(+) A ) = {BA} ) )"),
        ("qed", "mpbird", "m e"),
    ],
)

ER = ("eri", "gaorber", "o b", f"|- ( {GA} -> .~ Er Y )")
gaorbself = dict(
    label="gaorbself", lean="MulAction.mem__orbit__self", module=GDEFS,
    text="A point lies in its own orbit.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {P} -> A e. {OA} )",
    steps=[
        ER,
        ("er", "adantr", "eri", f"|- ( {P} -> .~ Er Y )"),
        ("a", "simpr", "", f"|- ( {P} -> A e. Y )"),
        ("r", "erref", "er a", f"|- ( {P} -> A .~ A )"),
        REL,
        *relel("e", "A", "A"),
        ("qed", "sylibr", "r e"),
    ],
)

gaorbn0 = dict(
    label="gaorbn0", lean="MulAction.nonempty__orbit", module=GDEFS,
    text="The orbit of a point is not empty.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {P} -> {OA} =/= (/) )",
    steps=[
        ("s", "gaorbself", "o b", f"|- ( {P} -> A e. {OA} )"),
        ("n", "ne0i", "", f"|- ( A e. {OA} -> {OA} =/= (/) )"),
        ("qed", "syl", "s n"),
    ],
)

gaorbsym = dict(
    label="gaorbsym", lean="MulAction.mem__orbit__symm", module=GDEFS,
    text="A point lies in the orbit of another point iff the second point "
    "lies in the orbit of the first.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {GA} -> ( B e. {OA} <-> A e. [ B ] .~ ) )",
    steps=[
        ER,
        ("s", "ersymb", "eri", f"|- ( {GA} -> ( A .~ B <-> B .~ A ) )"),
        REL,
        *relel("r1", "B", "A"),
        *relel("r2", "A", "B"),
        ("qed", "3bitr4g", "s r1 r2"),
    ],
)

gaorbeq = dict(
    label="gaorbeq", lean="MulAction.orbit__eq__iff", module=GDEFS,
    text="Two orbits are equal iff the first point lies in the orbit of the "
    "second.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {P} -> ( {OA} = [ B ] .~ <-> A e. [ B ] .~ ) )",
    steps=[
        ER,
        ("er", "adantr", "eri", f"|- ( {P} -> .~ Er Y )"),
        ("a", "simpr", "", f"|- ( {P} -> A e. Y )"),
        ("t", "erth", "er a",
         f"|- ( {P} -> ( A .~ B <-> {OA} = [ B ] .~ ) )"),
        ("s", "ersymb", "er", f"|- ( {P} -> ( A .~ B <-> B .~ A ) )"),
        ("u", "bitr3d", "t s"),
        REL,
        *relel("r", "A", "B"),
        ("qed", "bitr4di", "u r"),
    ],
)

OBA = f"[ {BA} ] .~"
gaorbga = dict(
    label="gaorbga", lean="MulAction.orbit__smul", module=GDEFS,
    text="Acting on a point does not change its orbit.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {P2} -> {OBA} = {OA} )",
    steps=[
        ("e", "gaelorb", "o b", f"|- ( {P2} -> {BA} e. {OA} )"),
        ("ga", "simpll", "", f"|- ( {P2} -> {GA} )"),
        ("bx", "simpr", "", f"|- ( {P2} -> B e. X )"),
        ("ay", "simplr", "", f"|- ( {P2} -> A e. Y )"),
        ("fi", "gaf", "b", f"|- ( {GA} -> .(+) : ( X X. Y ) --> Y )"),
        ("f", "syl", "ga fi"),
        ("c", "fovcdmd", "f bx ay", f"|- ( {P2} -> {BA} e. Y )"),
        ("qi", "gaorbeq", "o b",
         f"|- ( ( {GA} /\\ {BA} e. Y ) -> "
         f"( {OBA} = {OA} <-> {BA} e. {OA} ) )"),
        ("q", "syl2anc", "ga c qi"),
        ("qed", "mpbird", "e q"),
    ],
)

gaorbga2 = dict(
    label="gaorbga2", lean="MulAction.mem__orbit__smul", module=GDEFS,
    text="A point lies in the orbit of the result of acting on it.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {P2} -> A e. {OBA} )",
    steps=[
        ("si", "gaorbself", "o b", f"|- ( {P} -> A e. {OA} )"),
        ("s", "adantr", "si", f"|- ( {P2} -> A e. {OA} )"),
        ("e", "gaorbga", "o b", f"|- ( {P2} -> {OBA} = {OA} )"),
        ("qed", "eleqtrrd", "s e"),
    ],
)

P3 = f"( {P} /\\ ( B e. X /\\ C e. X ) )"
CA = "( C .(+) A )"
gaorbga3 = dict(
    label="gaorbga3", lean="MulAction.smul__mem__orbit__smul", module=GDEFS,
    text="Acting on a point with any group element stays in the orbit of "
    "the result of acting on it with another group element.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {P3} -> {BA} e. [ {CA} ] .~ )",
    steps=[
        ("p", "simpl", "", f"|- ( {P3} -> {P} )"),
        ("bx", "simprl", "", f"|- ( {P3} -> B e. X )"),
        ("cx", "simprr", "", f"|- ( {P3} -> C e. X )"),
        ("ei", "gaelorb", "o b", f"|- ( {P2} -> {BA} e. {OA} )"),
        ("e", "syl2anc", "p bx ei"),
        ("gi", "gaorbga", "o b",
         f"|- ( ( {P} /\\ C e. X ) -> [ {CA} ] .~ = {OA} )"),
        ("g", "syl2anc", "p cx gi"),
        ("qed", "eleqtrrd", "e g"),
    ],
)

gaorbtr = dict(
    label="gaorbtr", lean="MulAction.mem__orbit__trans", module=GDEFS,
    text="Transitivity of lying in an orbit.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {GA} -> ( ( A e. [ B ] .~ /\\ B e. [ C ] .~ ) -> "
    "A e. [ C ] .~ ) )",
    steps=[
        ER,
        ("t", "ertr", "eri",
         f"|- ( {GA} -> ( ( C .~ B /\\ B .~ A ) -> C .~ A ) )"),
        REL,
        *relel("r1", "A", "B"),
        *relel("r2", "B", "C"),
        *relel("r3", "A", "C"),
        ("a1", "anbi12i", "r1 r2"),
        ("a2", "ancom", "",
         "|- ( ( B .~ A /\\ C .~ B ) <-> ( C .~ B /\\ B .~ A ) )"),
        ("a3", "bitri", "a1 a2"),
        ("u", "biimtrid", "a3 t"),
        ("qed", "imbitrrdi", "u r3"),
    ],
)

gaorbbr = dict(
    label="gaorbbr", lean="MulAction.orbitRel__apply", module=GDEFS,
    text="Two points are related by the orbit relation iff the first lies "
    "in the orbit of the second.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {GA} -> ( A .~ B <-> A e. [ B ] .~ ) )",
    steps=[
        ER,
        ("s", "ersymb", "eri", f"|- ( {GA} -> ( A .~ B <-> B .~ A ) )"),
        REL,
        *relel("r", "A", "B"),
        ("qed", "bitr4di", "s r"),
    ],
)

P4 = f"( ( {GA} /\\ B e. {OA} ) /\\ C e. X )"
CB = "( C .(+) B )"
gaorbcl = dict(
    label="gaorbcl", lean="MulAction.mem__orbit__of__mem__orbit",
    module=GDEFS,
    text="An orbit is closed under the action.",
    dvlines=DV,
    hyps=[HO, HB],
    concl=f"|- ( {P4} -> {CB} e. {OA} )",
    steps=[
        ("ga", "simpll", "", f"|- ( {P4} -> {GA} )"),
        ("bel", "simplr", "", f"|- ( {P4} -> B e. {OA} )"),
        ("cx", "simpr", "", f"|- ( {P4} -> C e. X )"),
        ER,
        ("er", "syl", "ga eri"),
        ("ss", "ecss", "er", f"|- ( {P4} -> {OA} C_ Y )"),
        ("by", "sseldd", "ss bel"),
        ("ei", "gaelorb", "o b",
         f"|- ( ( ( {GA} /\\ B e. Y ) /\\ C e. X ) -> {CB} e. [ B ] .~ )"),
        ("e", "syl21anc", "ga by cx ei"),
        ("qi", "gaorbeq", "o b",
         f"|- ( ( {GA} /\\ B e. Y ) -> "
         f"( [ B ] .~ = {OA} <-> B e. {OA} ) )"),
        ("q", "syl2anc", "ga by qi"),
        ("q2", "mpbird", "bel q"),
        ("qed", "eleqtrd", "e q2"),
    ],
)

HH = ("h", "|- H = { u e. X | ( u .(+) A ) = A }")
gastael = dict(
    label="gastael", lean="MulAction.mem__stabilizer__iff", module=GDEFS,
    text="Membership in the stabilizer subgroup of ~ gastacl .",
    dvlines=[f"$d u {v} $." for v in ("A", "B", "H", "X", ".(+)")],
    hyps=[HH],
    concl="|- ( B e. X -> ( B e. H <-> ( B .(+) A ) = A ) )",
    steps=[
        ("q1", "oveq1", "", "|- ( u = B -> ( u .(+) A ) = ( B .(+) A ) )"),
        ("q2", "eqeq1d", "q1",
         "|- ( u = B -> ( ( u .(+) A ) = A <-> ( B .(+) A ) = A ) )"),
        ("r", "elrab3", "q2",
         "|- ( B e. X -> ( B e. { u e. X | ( u .(+) A ) = A } <-> "
         "( B .(+) A ) = A ) )"),
        ("e", "eleq2i", "h",
         "|- ( B e. H <-> B e. { u e. X | ( u .(+) A ) = A } )"),
        ("qed", "bitrid", "e r"),
    ],
)

ALL = [gainvcan1, gainvcan2, gainveq, gaorbel, gaelorb, gaorbself, gaorbn0,
       gaorbsym, gaorbeq, gaorbga, gaorbga2, gaorbga3, gaorbtr, gaorbbr,
       gaorbcl, gastael]


def used(theorem):
    """Returns distinct variable lines for the variables a theorem uses."""
    toks = set(theorem["concl"].split())
    for _, stmt in theorem["hyps"]:
        toks |= set(stmt.split())
    return dvs(("g", "h", "x", "y"), [v for v in VARS if v in toks])


for t in ALL:
    if t.get("dvlines") is DV:
        t["dvlines"] = used(t)
