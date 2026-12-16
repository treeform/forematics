"""Cartesian products of classes, from Mathlib.Data.Set.Prod."""
AUTHOR = "opus"
PROD = "Mathlib.Data.Set.Prod"

XAB = "( A X. B )"
XCD = "( C X. D )"
SUB = "( A C_ C /\\ B C_ D )"
EMP = "( A = (/) \\/ B = (/) )"

xpdisjb = dict(
    label="xpdisjb", lean="disjoint__prod", module=PROD,
    text="Two Cartesian products are disjoint iff their first factors or "
    "their second factors are disjoint.  Compare ~ xpdisj1 and ~ xpdisj2 .",
    hyps=[],
    concl=f"|- ( ( {XAB} i^i {XCD} ) = (/) <-> "
    "( ( A i^i C ) = (/) \\/ ( B i^i D ) = (/) ) )",
    steps=[
        ("a", "inxp", "", f"|- ( {XAB} i^i {XCD} ) = "
         "( ( A i^i C ) X. ( B i^i D ) )"),
        ("b", "eqeq1i", "a", f"|- ( ( {XAB} i^i {XCD} ) = (/) <-> "
         "( ( A i^i C ) X. ( B i^i D ) ) = (/) )"),
        ("c", "xpeq0", "", "|- ( ( ( A i^i C ) X. ( B i^i D ) ) = (/) <-> "
         "( ( A i^i C ) = (/) \\/ ( B i^i D ) = (/) ) )"),
        ("qed", "bitri", "b c"),
    ],
)

ssxpb2 = dict(
    label="ssxpb2", lean="prod__subset__prod__iff", module=PROD,
    text="A Cartesian product is included in another iff the factors are "
    "included or the first product is empty.  Compare ~ ssxpb , which "
    "assumes the first product is nonempty.",
    hyps=[],
    concl=f"|- ( {XAB} C_ {XCD} <-> ( {SUB} \\/ {EMP} ) )",
    steps=[
        ("a", "ssxpb", "", f"|- ( {XAB} =/= (/) -> ( {XAB} C_ {XCD} <-> "
         f"{SUB} ) )"),
        ("b", "biimpd", "a"),
        ("c", "df-ne", "", f"|- ( {XAB} =/= (/) <-> -. {XAB} = (/) )"),
        ("d", "sylbir", "c b"),
        ("e", "com12", "d"),
        ("f", "orrd", "e"),
        ("g", "xpeq0", "", f"|- ( {XAB} = (/) <-> {EMP} )"),
        ("h", "orbi1i", "g", f"|- ( ( {XAB} = (/) \\/ {SUB} ) <-> "
         f"( {EMP} \\/ {SUB} ) )"),
        ("i", "orcom", "", f"|- ( ( {EMP} \\/ {SUB} ) <-> "
         f"( {SUB} \\/ {EMP} ) )"),
        ("j", "bitri", "h i"),
        ("fwd", "sylib", "f j"),
        ("k", "xpss12", "", f"|- ( {SUB} -> {XAB} C_ {XCD} )"),
        ("l", "biimpri", "g"),
        ("m", "0ss", "", f"|- (/) C_ {XCD}"),
        ("n", "sseq1", "", f"|- ( {XAB} = (/) -> ( {XAB} C_ {XCD} <-> "
         f"(/) C_ {XCD} ) )"),
        ("o", "mpbiri", "m n"),
        ("p", "syl", "l o"),
        ("bwd", "jaoi", "k p"),
        ("qed", "impbii", "fwd bwd"),
    ],
)

ALL = [xpdisjb, ssxpb2]
