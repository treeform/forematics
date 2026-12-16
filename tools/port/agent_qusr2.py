"""The quotient ring with one element, from Mathlib."""
AUTHOR = "opus"
QBASIC = "Mathlib.RingTheory.Ideal.Quotient.Basic"
RI = "( R e. Ring /\\ S e. I )"
BU = "( # ` ( Base ` U ) )"

qus1elb = dict(
    label="qus1elb", lean="Ideal.Quotient.subsingleton__iff", module=QBASIC,
    text="The quotient of a ring by a two-sided ideal has exactly one "
    "element iff the ideal is the whole ring.  Mathlib allows any ideal.  "
    "Compare ~ qusnzrb .",
    hyps=[("u", "|- U = ( R /s ( R ~QG S ) )"),
          ("i", "|- I = ( 2Ideal ` R )"), ("b", "|- B = ( Base ` R )")],
    concl=f"|- ( {RI} -> ( {BU} = 1 <-> S = B ) )",
    steps=[
        ("ri", "qusring", "u i", f"|- ( {RI} -> U e. Ring )"),
        ("oi", "0ringnnzr", "",
         f"|- ( U e. Ring -> ( {BU} = 1 <-> -. U e. NzRing ) )"),
        ("o", "syl", "ri oi"),
        ("nz", "qusnzrb", "u i b",
         f"|- ( {RI} -> ( U e. NzRing <-> S =/= B ) )"),
        ("nn", "notbid", "nz"),
        ("ne", "nne", "", "|- ( -. S =/= B <-> S = B )"),
        ("n2", "bitrdi", "nn ne"),
        ("qed", "bitrd", "o n2"),
    ],
)

ALL = [qus1elb]
