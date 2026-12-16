"""Twentieth batch: inverses and cancellation in groups, from Mathlib."""
GDEFS = "Mathlib.Algebra.Group.Defs"
GBASIC = "Mathlib.Algebra.Group.Basic"
HB = "|- B = ( Base ` G )"
HP = "|- .+ = ( +g ` G )"
HN = "|- N = ( invg ` G )"
HZ = "|- .0. = ( 0g ` G )"
HM = "|- .- = ( -g ` G )"
G3 = "( G e. Grp /\\ X e. B /\\ Y e. B )"
GQ = "( G e. Grp /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"
G2 = "( G e. Grp /\\ X e. B )"
BPN = [("b", HB), ("p", HP), ("n", HN)]
START3 = [
    ("g", "simp1", "", f"|- ( {G3} -> G e. Grp )"),
    ("x", "simp2", "", f"|- ( {G3} -> X e. B )"),
    ("y", "simp3", "", f"|- ( {G3} -> Y e. B )"),
]
STARTQ = [
    ("g", "simpl", "", f"|- ( {GQ} -> G e. Grp )"),
    ("x", "simpr1", "", f"|- ( {GQ} -> X e. B )"),
    ("y", "simpr2", "", f"|- ( {GQ} -> Y e. B )"),
    ("z", "simpr3", "", f"|- ( {GQ} -> Z e. B )"),
]


def inv(a):
    """Returns the inverse of an expression."""
    return f"( N ` {a} )"


def add(a, b):
    """Returns the sum of two expressions."""
    return f"( {a} .+ {b} )"


def invcl(n, a, fact):
    """Returns the closure steps of an inverse."""
    return [
        (n + "i", "grpinvcl", "b n",
         f"|- ( ( G e. Grp /\\ {a} e. B ) -> {inv(a)} e. B )"),
        (n, "syl2anc", f"g {fact} {n}i"),
    ]


def invinv(n, a, fact):
    """Returns the steps removing a double inverse."""
    return [
        (n + "i", "grpinvinv", "b n",
         f"|- ( ( G e. Grp /\\ {a} e. B ) -> {inv(inv(a))} = {a} )"),
        (n, "syl2anc", f"g {fact} {n}i"),
    ]


grpinvmulcanl = dict(
    label="grpinvmulcanl", lean="inv__mul__cancel__left", module=GDEFS,
    text="Cancellation of an element after its inverse in a group.  "
    "Compare ~ grpasscan1 , where the inverse comes second.",
    hyps=BPN,
    concl=f"|- ( {G3} -> {add(inv('X'), add('X', 'Y'))} = Y )",
    steps=START3 + invcl("nc", "X", "x") + [
        ("ai", "grpasscan1", "b p n", f"|- ( ( G e. Grp /\\ {inv('X')} e. B "
         f"/\\ Y e. B ) -> {add(inv('X'), add(inv(inv('X')), 'Y'))} = Y )"),
        ("a", "syl3anc", "g nc y ai"),
    ] + invinv("ii", "X", "x") + [
        ("o1", "oveq1d", "ii",
         f"|- ( {G3} -> {add(inv(inv('X')), 'Y')} = {add('X', 'Y')} )"),
        ("o2", "oveq2d", "o1", f"|- ( {G3} -> "
         f"{add(inv('X'), add(inv(inv('X')), 'Y'))} = "
         f"{add(inv('X'), add('X', 'Y'))} )"),
        ("qed", "eqtr3d", "o2 a"),
    ],
)

grpmulinvcanr = dict(
    label="grpmulinvcanr", lean="mul__inv__cancel__right", module=GDEFS,
    text="Cancellation of an element before its inverse in a group.  "
    "Compare ~ grpasscan2 , where the inverse comes first.",
    hyps=BPN,
    concl=f"|- ( {G3} -> {add(add('X', 'Y'), inv('Y'))} = X )",
    steps=START3 + invcl("nc", "Y", "y") + [
        ("ai", "grpasscan2", "b p n", f"|- ( ( G e. Grp /\\ X e. B /\\ "
         f"{inv('Y')} e. B ) -> "
         f"{add(add('X', inv(inv('Y'))), inv('Y'))} = X )"),
        ("a", "syl3anc", "g x nc ai"),
    ] + invinv("ii", "Y", "y") + [
        ("o1", "oveq2d", "ii",
         f"|- ( {G3} -> {add('X', inv(inv('Y')))} = {add('X', 'Y')} )"),
        ("o2", "oveq1d", "o1", f"|- ( {G3} -> "
         f"{add(add('X', inv(inv('Y'))), inv('Y'))} = "
         f"{add(add('X', 'Y'), inv('Y'))} )"),
        ("qed", "eqtr3d", "o2 a"),
    ],
)


def move(label, lean, text, concl, a, acl, canlem, caninst, canfacts,
         simp, simpinst, simpfacts, rewrite, rewritten):
    """Builds a law moving an inverse across an equation."""
    return dict(
        label=label, lean=lean, module=GBASIC, text=text, hyps=BPN,
        concl=f"|- ( {GQ} -> {concl} )",
        steps=STARTQ + acl + [
            ("lci", canlem, "b p", caninst),
            ("lc", "syl13anc", f"g {canfacts} lci"),
            ("c1i", simp, "b p n", simpinst),
            ("c1", "syl3anc", f"g {simpfacts} c1i"),
            ("e", rewrite, "c1", f"|- ( {GQ} -> {rewritten} )"),
            ("qed", "bitr3d", "lc e"),
        ],
    )


def gcl(n, a, b, fa, fb):
    """Returns the closure steps of a sum."""
    return [
        (n + "i", "grpcl", "b p", f"|- ( ( G e. Grp /\\ {a} e. B /\\ "
         f"{b} e. B ) -> {add(a, b)} e. B )"),
        (n, "syl3anc", f"g {fa} {fb} {n}i"),
    ]


A1 = add(inv("X"), "Y")
grpinvmuleq = move(
    "grpinvmuleq", "inv__mul__eq__iff__eq__mul",
    "Move an inverse on the left of a sum to the other side of an "
    "equation in a group.",
    f"( {A1} = Z <-> Y = {add('X', 'Z')} )",
    A1, invcl("nc", "X", "x") + gcl("ac", inv("X"), "Y", "nc", "y"),
    "grplcan", f"|- ( ( G e. Grp /\\ ( {A1} e. B /\\ Z e. B /\\ X e. B ) ) "
    f"-> ( {add('X', A1)} = {add('X', 'Z')} <-> {A1} = Z ) )", "ac z x",
    "grpasscan1", f"|- ( {G3} -> {add('X', A1)} = Y )", "x y",
    "eqeq1d", f"( {add('X', A1)} = {add('X', 'Z')} <-> "
    f"Y = {add('X', 'Z')} )",
)

A2 = add("X", inv("Y"))
grpmulinveq = move(
    "grpmulinveq", "mul__inv__eq__iff__eq__mul",
    "Move an inverse on the right of a sum to the other side of an "
    "equation in a group.",
    f"( {A2} = Z <-> X = {add('Z', 'Y')} )",
    A2, invcl("nc", "Y", "y") + gcl("ac", "X", inv("Y"), "x", "nc"),
    "grprcan", f"|- ( ( G e. Grp /\\ ( {A2} e. B /\\ Z e. B /\\ Y e. B ) ) "
    f"-> ( {add(A2, 'Y')} = {add('Z', 'Y')} <-> {A2} = Z ) )", "ac z y",
    "grpasscan2", f"|- ( {G3} -> {add(A2, 'Y')} = X )", "x y",
    "eqeq1d", f"( {add(A2, 'Y')} = {add('Z', 'Y')} <-> "
    f"X = {add('Z', 'Y')} )",
)

A3 = add(inv("Y"), "Z")
grpeqinvmul = move(
    "grpeqinvmul", "eq__inv__mul__iff__mul__eq",
    "An element of a group equals a sum with an inverse on the left "
    "iff adding the inverted element on the left gives the other "
    "summand.",
    f"( X = {A3} <-> {add('Y', 'X')} = Z )",
    A3, invcl("nc", "Y", "y") + gcl("ac", inv("Y"), "Z", "nc", "z"),
    "grplcan", f"|- ( ( G e. Grp /\\ ( X e. B /\\ {A3} e. B /\\ Y e. B ) ) "
    f"-> ( {add('Y', 'X')} = {add('Y', A3)} <-> X = {A3} ) )", "x ac y",
    "grpasscan1", "|- ( ( G e. Grp /\\ Y e. B /\\ Z e. B ) -> "
    f"{add('Y', A3)} = Z )", "y z",
    "eqeq2d", f"( {add('Y', 'X')} = {add('Y', A3)} <-> "
    f"{add('Y', 'X')} = Z )",
)

A4 = add("Y", inv("Z"))
grpeqmulinv = move(
    "grpeqmulinv", "eq__mul__inv__iff__mul__eq",
    "An element of a group equals a sum with an inverse on the right "
    "iff adding the inverted element on the right gives the other "
    "summand.",
    f"( X = {A4} <-> {add('X', 'Z')} = Y )",
    A4, invcl("nc", "Z", "z") + gcl("ac", "Y", inv("Z"), "y", "nc"),
    "grprcan", f"|- ( ( G e. Grp /\\ ( X e. B /\\ {A4} e. B /\\ Z e. B ) ) "
    f"-> ( {add('X', 'Z')} = {add(A4, 'Z')} <-> X = {A4} ) )", "x ac z",
    "grpasscan2", "|- ( ( G e. Grp /\\ Y e. B /\\ Z e. B ) -> "
    f"{add(A4, 'Z')} = Y )", "y z",
    "eqeq2d", f"( {add('X', 'Z')} = {add(A4, 'Z')} <-> "
    f"{add('X', 'Z')} = Y )",
)

BPZN = [("b", HB), ("p", HP), ("z", HZ), ("n", HN)]
grpinvmuleq0 = dict(
    label="grpinvmuleq0", lean="inv__mul__eq__one", module=GBASIC,
    text="The sum of the inverse of a group element with another "
    "element is the identity iff the two elements are equal.",
    hyps=BPZN,
    concl=f"|- ( {G3} -> ( {add(inv('X'), 'Y')} = .0. <-> X = Y ) )",
    steps=START3 + invcl("nc", "X", "x") + [
        ("ai", "grpinvid1", "b p z n", f"|- ( ( G e. Grp /\\ {inv('X')} "
         f"e. B /\\ Y e. B ) -> ( {inv(inv('X'))} = Y <-> "
         f"{add(inv('X'), 'Y')} = .0. ) )"),
        ("a", "syl3anc", "g nc y ai"),
    ] + invinv("ii", "X", "x") + [
        ("e", "eqeq1d", "ii",
         f"|- ( {G3} -> ( {inv(inv('X'))} = Y <-> X = Y ) )"),
        ("qed", "bitr3d", "a e"),
    ],
)

grpmulinveq0 = dict(
    label="grpmulinveq0", lean="mul__inv__eq__one", module=GBASIC,
    text="The sum of a group element with the inverse of another "
    "element is the identity iff the two elements are equal.  Version "
    "of ~ grpsubeq0 without group subtraction.",
    hyps=BPZN,
    concl=f"|- ( {G3} -> ( {add('X', inv('Y'))} = .0. <-> X = Y ) )",
    steps=START3 + invcl("nc", "Y", "y") + [
        ("ai", "grpinvid2", "b p z n", f"|- ( ( G e. Grp /\\ {inv('Y')} "
         f"e. B /\\ X e. B ) -> ( {inv(inv('Y'))} = X <-> "
         f"{add('X', inv('Y'))} = .0. ) )"),
        ("a", "syl3anc", "g nc x ai"),
    ] + invinv("ii", "Y", "y") + [
        ("e", "eqeq1d", "ii",
         f"|- ( {G3} -> ( {inv(inv('Y'))} = X <-> Y = X ) )"),
        ("b1", "bitr3d", "a e"),
        ("ec", "eqcom", "", "|- ( Y = X <-> X = Y )"),
        ("qed", "bitrdi", "b1 ec"),
    ],
)

grpinveqinv = dict(
    label="grpinveqinv", lean="inv__eq__iff__eq__inv", module=GBASIC,
    text="The inverse of a group element equals another element iff "
    "the first element equals the inverse of the second.",
    hyps=[("b", HB), ("n", HN)],
    concl=f"|- ( {G3} -> ( {inv('X')} = Y <-> X = {inv('Y')} ) )",
    steps=START3 + invcl("nc", "Y", "y") + [
        ("a", "grpinv11", "b n g x nc"),
    ] + invinv("ii", "Y", "y") + [
        ("e", "eqeq2d", "ii", f"|- ( {G3} -> ( {inv('X')} = "
         f"{inv(inv('Y'))} <-> {inv('X')} = Y ) )"),
        ("qed", "bitr3d", "e a"),
    ],
)

grpinveq0 = dict(
    label="grpinveq0", lean="inv__eq__one", module=GBASIC,
    text="The inverse of a group element is the identity iff the "
    "element is the identity.",
    hyps=[("b", HB), ("z", HZ), ("n", HN)],
    concl=f"|- ( {G2} -> ( {inv('X')} = .0. <-> X = .0. ) )",
    steps=[
        ("g", "simpl", "", f"|- ( {G2} -> G e. Grp )"),
        ("x", "simpr", "", f"|- ( {G2} -> X e. B )"),
        ("zi", "grpidcl", "b z", "|- ( G e. Grp -> .0. e. B )"),
        ("zc", "syl", "g zi"),
        ("a", "grpinv11", "b n g x zc"),
        ("ni", "grpinvid", "z n", f"|- ( G e. Grp -> {inv('.0.')} = .0. )"),
        ("nz", "syl", "g ni"),
        ("e", "eqeq2d", "nz", f"|- ( {G2} -> ( {inv('X')} = {inv('.0.')} "
         f"<-> {inv('X')} = .0. ) )"),
        ("qed", "bitr3d", "e a"),
    ],
)


def sub(a, b):
    """Returns the group difference of two expressions."""
    return f"( {a} .- {b} )"


grpsublcan = dict(
    label="grpsublcan", lean="div__right__inj", module=GBASIC,
    text="Left cancellation law for group subtraction.  Compare "
    "~ grpsubrcan .",
    hyps=[("b", HB), ("p", HP), ("n", HN), ("m", HM)],
    concl=f"|- ( {GQ} -> ( {sub('Z', 'X')} = {sub('Z', 'Y')} <-> X = Y ) )",
    steps=STARTQ + invcl("nx", "X", "x") + invcl("ny", "Y", "y") + [
        ("s1i", "grpsubval", "b p n m", "|- ( ( Z e. B /\\ X e. B ) -> "
         f"{sub('Z', 'X')} = {add('Z', inv('X'))} )"),
        ("s1", "syl2anc", "z x s1i"),
        ("s2i", "grpsubval", "b p n m", "|- ( ( Z e. B /\\ Y e. B ) -> "
         f"{sub('Z', 'Y')} = {add('Z', inv('Y'))} )"),
        ("s2", "syl2anc", "z y s2i"),
        ("e", "eqeq12d", "s1 s2"),
        ("lci", "grplcan", "b p", f"|- ( ( G e. Grp /\\ ( {inv('X')} e. B "
         f"/\\ {inv('Y')} e. B /\\ Z e. B ) ) -> ( {add('Z', inv('X'))} = "
         f"{add('Z', inv('Y'))} <-> {inv('X')} = {inv('Y')} ) )"),
        ("lc", "syl13anc", "g nx ny z lci"),
        ("i", "grpinv11", "b n g x y"),
        ("qed", "3bitrd", "e lc i"),
    ],
)

ALL = [
    grpinvmulcanl, grpmulinvcanr, grpinvmuleq, grpmulinveq, grpeqinvmul,
    grpeqmulinv, grpinvmuleq0, grpmulinveq0, grpinveqinv, grpinveq0,
    grpsublcan,
]
