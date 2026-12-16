"""Filter members that agree on a filter member, from Mathlib."""
AUTHOR = "opus"
BASIC = "Mathlib.Order.Filter.Basic"
FX = "F e. ( Fil ` X )"
S = "{ x e. X | ( x e. A <-> x e. B ) }"
H = f"( {FX} /\\ ( A C_ X /\\ B C_ X ) /\\ {S} e. F )"


def half(n, src, dst, imp):
    """Steps proving ` ( H -> ( src e. F -> dst e. F ) ) ` ."""
    c = f"( {H} /\\ {src} e. F )"
    i = f"( {src} i^i {S} )"
    return [
        (n + "f", "simpl1", "", f"|- ( {c} -> {FX} )"),
        (n + "s", "simpl3", "", f"|- ( {c} -> {S} e. F )"),
        (n + "d", "simpl2" + ("r" if dst == "B" else "l"), "",
         f"|- ( {c} -> {dst} C_ X )"),
        (n + "a", "simpr", "", f"|- ( {c} -> {src} e. F )"),
        (n + "i0", "filin", "", f"|- ( ( {FX} /\\ {src} e. F /\\ {S} e. F "
         f") -> {i} e. F )"),
        (n + "i", "syl3anc", f"{n}f {n}a {n}s {n}i0"),
        (n + "t1", "simprbi", "ry", "|- ( y e. " + S + " -> ( y e. A <-> "
         "y e. B ) )"),
        (n + "t2", imp, n + "t1", f"|- ( y e. {S} -> ( y e. {src} -> "
         f"y e. {dst} ) )"),
        (n + "t3", "impcom", n + "t2", f"|- ( ( y e. {src} /\\ y e. {S} ) "
         f"-> y e. {dst} )"),
        (n + "t4", "elin", "", f"|- ( y e. {i} <-> ( y e. {src} /\\ "
         f"y e. {S} ) )"),
        (n + "t5", "sylbi", f"{n}t4 {n}t3"),
        (n + "t6", "ssriv", n + "t5", f"|- {i} C_ {dst}"),
        (n + "t7", "a1i", n + "t6", f"|- ( {c} -> {i} C_ {dst} )"),
        (n + "q0", "filss", "", f"|- ( ( {FX} /\\ ( {i} e. F /\\ {dst} C_ X "
         f"/\\ {i} C_ {dst} ) ) -> {dst} e. F )"),
        (n + "q", "syl13anc", f"{n}f {n}i {n}d {n}t7 {n}q0"),
        (n, "ex", n + "q"),
    ]


filcongr = dict(
    label="filcongr", lean="Filter.congr__sets", module=BASIC,
    text="Two subsets of the base set that agree on a member of a filter "
    "either both belong to the filter or neither does.  Compare ~ filss .",
    hyps=[],
    dvlines=["$d x y $."] + [f"$d x y {v} $." for v in "A B X".split()],
    concl=f"|- ( {H} -> ( A e. F <-> B e. F ) )",
    steps=[
        ("q1", "eleq1w", "", "|- ( x = y -> ( x e. A <-> y e. A ) )"),
        ("q2", "eleq1w", "", "|- ( x = y -> ( x e. B <-> y e. B ) )"),
        ("q3", "bibi12d", "q1 q2"),
        ("ry", "elrab", "q3", f"|- ( y e. {S} <-> ( y e. X /\\ ( y e. A "
         "<-> y e. B ) ) )"),
    ] + half("fw", "A", "B", "biimpd") + half("bw", "B", "A", "biimprd") + [
        ("qed", "impbid", "fw bw"),
    ],
)

ALL = [filcongr]
