"""The order of a unit (Mathlib OrderOfElement)."""
AUTHOR = "opus"
OOE = "Mathlib.GroupTheory.OrderOfElement"
A = "( R e. Ring /\\ X e. U )"

unitod = dict(
    label="unitod", lean="orderOf__units", module=OOE,
    text="The order of a unit in the multiplicative monoid of a ring is its "
    "order in the group of units ` H ` .  Compare ~ submod .",
    hyps=[
        ("u", "|- U = ( Unit ` R )"),
        ("m", "|- M = ( mulGrp ` R )"),
        ("h", "|- H = ( M |`s U )"),
        ("o", "|- O = ( od ` M )"),
        ("p", "|- P = ( od ` H )"),
    ],
    concl=f"|- ( {A} -> ( O ` X ) = ( P ` X ) )",
    steps=[
        ("r", "simpl", "", f"|- ( {A} -> R e. Ring )"),
        ("x", "simpr", "", f"|- ( {A} -> X e. U )"),
        ("s0", "unitsubm", "u m", "|- ( R e. Ring -> U e. ( SubMnd ` M ) )"),
        ("s", "syl", "r s0"),
        ("q0", "submod", "h o p", "|- ( ( U e. ( SubMnd ` M ) /\\ "
         "X e. U ) -> ( O ` X ) = ( P ` X ) )"),
        ("qed", "syl2anc", "s x q0"),
    ],
)

ALL = [unitod]
