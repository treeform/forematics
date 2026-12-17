"""Sets dominating two, from Mathlib's cardinal basics."""
AUTHOR = "opus"
CARD = "Mathlib.SetTheory.Cardinal.Basic"
P = "( A e. V /\\ X e. A )"
E = "E. y e. A y =/= X"
F = f"( ( {P} /\\ ( u e. A /\\ v e. A ) ) /\\ -. u = v )"
FU = f"( {F} /\\ u = X )"
FN = f"( {F} /\\ u =/= X )"
B = f"( {P} /\\ ( y e. A /\\ y =/= X ) )"
two = dict(
    label="2domne", lean="Cardinal.two__le__iff'", module=CARD,
    text="A set containing ` X ` dominates two if and only if it has an "
    "element different from ` X ` .  Compare ~ 1sdom and ~ 2dom .",
    hyps=[],
    concl=f"|- ( {P} -> ( 2o ~<_ A <-> {E} ) )",
    dvlines=["$d u v y A $.", "$d u v y X $.", "$d u v y V $.", "$d u v y $."],
    steps=[
        # Forward direction.
        ("nuv", "simplr", "", f"|- ( {FU} -> -. u = v )"),
        ("ns", "nesym", "", "|- ( v =/= u <-> -. u = v )"),
        ("nvu", "sylibr", "nuv ns"),
        ("ux", "simpr", "", f"|- ( {FU} -> u = X )"),
        ("nq", "neeq2d", "ux", f"|- ( {FU} -> ( v =/= u <-> v =/= X ) )"),
        ("vx", "mpbid", "nvu nq"),
        ("va0", "simplrr", "", f"|- ( {F} -> v e. A )"),
        ("va", "adantr", "va0", f"|- ( {FU} -> v e. A )"),
        ("h1", "neeq1", "", "|- ( y = v -> ( y =/= X <-> v =/= X ) )"),
        ("r1i", "rspcev", "h1", f"|- ( ( v e. A /\\ v =/= X ) -> {E} )"),
        ("r1", "syl2anc", "va vx r1i"),
        ("c1", "ex", "r1", f"|- ( {F} -> ( u = X -> {E} ) )"),
        ("ua", "simplrl", "", f"|- ( {F} -> u e. A )"),
        ("h2", "neeq1", "", "|- ( y = u -> ( y =/= X <-> u =/= X ) )"),
        ("r2i", "rspcev", "h2", f"|- ( ( u e. A /\\ u =/= X ) -> {E} )"),
        ("r2", "sylan", "ua r2i", f"|- ( {FN} -> {E} )"),
        ("c2", "ex", "r2", f"|- ( {F} -> ( u =/= X -> {E} ) )"),
        ("c", "pm2.61dne", "c1 c2"),
        ("ce", "ex", "c",
         f"|- ( ( {P} /\\ ( u e. A /\\ v e. A ) ) -> ( -. u = v -> {E} ) )"),
        ("rl", "rexlimdvva", "ce",
         f"|- ( {P} -> ( E. u e. A E. v e. A -. u = v -> {E} ) )"),
        ("td", "2dom", "",
         "|- ( 2o ~<_ A -> E. u e. A E. v e. A -. u = v )"),
        ("fw", "syl5", "td rl"),
        # Backward direction.
        ("bya", "simprl", "", f"|- ( {B} -> y e. A )"),
        ("byx", "simprr", "", f"|- ( {B} -> y =/= X )"),
        ("bxa", "simplr", "", f"|- ( {B} -> X e. A )"),
        ("bav", "simpll", "", f"|- ( {B} -> A e. V )"),
        ("nn0", "df-ne", "", "|- ( y =/= X <-> -. y = X )"),
        ("nn", "sylib", "byx nn0"),
        ("pe", "enpr2d", "bya bxa nn", f"|- ( {B} -> {{ y , X }} ~~ 2o )"),
        ("es", "ensymd", "pe", f"|- ( {B} -> 2o ~~ {{ y , X }} )"),
        ("ed0", "endom", "", "|- ( 2o ~~ { y , X } -> 2o ~<_ { y , X } )"),
        ("ed", "syl", "es ed0"),
        ("ps", "prssd", "bya bxa", f"|- ( {B} -> {{ y , X }} C_ A )"),
        ("dsi", "domssr", "",
         "|- ( ( A e. V /\\ { y , X } C_ A /\\ 2o ~<_ { y , X } ) -> "
         "2o ~<_ A )"),
        ("ds", "syl3anc", "bav ps ed dsi"),
        ("bw", "rexlimdvaa", "ds", f"|- ( {P} -> ( {E} -> 2o ~<_ A ) )"),
        ("qed", "impbid", "fw bw"),
    ],
)

ALL = [two]
