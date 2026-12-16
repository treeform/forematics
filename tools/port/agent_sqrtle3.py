"""A nonnegative real compared strictly with its square root, in deduction
form.  Uses ~ sqrtleidd from agent_sqrtle2.py."""
AUTHOR = "opus"
MSQ = "Mathlib.Analysis.Real.Sqrt"
SA = "( sqrt ` A )"
OR = "( A = 0 \\/ 1 <_ A )"
NOR = "( -. A = 0 /\\ -. 1 <_ A )"

ltsqrtidd = dict(
    label="ltsqrtidd", lean="Real.lt__sqrt__self__iff",
    module=MSQ,
    text="A nonnegative real is less than its square root iff it is nonzero "
    "and less than 1.  Compare ~ sqrtleidd .  Mathlib needs no sign "
    "hypothesis because its square root of a negative real is 0.",
    hyps=[("a", "|- ( ph -> A e. RR )"), ("a0", "|- ( ph -> 0 <_ A )")],
    concl=f"|- ( ph -> ( A < {SA} <-> ( A =/= 0 /\\ A < 1 ) ) )",
    steps=[
        ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
        ("t", "sqrtleidd", "a a0"),
        ("t2", "notbid", "t"),
        ("io", "ioran", "", f"|- ( -. {OR} <-> {NOR} )"),
        ("t3", "bitrdi", "t2 io"),
        ("s", "resqrtcld", "a a0"),
        ("l1", "ltnled", "a s"),
        ("n", "df-ne", "", "|- ( A =/= 0 <-> -. A = 0 )"),
        ("n2", "a1i", "n", "|- ( ph -> ( A =/= 0 <-> -. A = 0 ) )"),
        ("l2", "ltnled", "a o"),
        ("an", "anbi12d", "n2 l2"),
        ("r", "3bitr4d", "t3 l1 an"),
    ],
)

ALL = [ltsqrtidd]
