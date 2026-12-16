"""Connected images under functions continuous on a subset.

Mathlib's `ContinuousOn f s` is written
`( F |` A ) e. ( ( J |`t A ) Cn K )`, and `Conn` is preconnected.
"""
AUTHOR = "opus"
CB = "Mathlib.Topology.Connected.Basic"
HX = ("1", "|- X = U. J")

JA = "( J |`t A )"
FA = "( F |` A )"
H1 = (f"( ( J e. Top /\\ A C_ X ) /\\ ( {JA} e. Conn /\\ {FA} e. "
      f"( {JA} Cn K ) ) )")
cnrestconn = dict(
    label="cnrestconn", lean="IsPreconnected.image", module=CB,
    text="The image of a connected set under a function continuous on it "
    "is connected.  Compare ~ connima , which needs continuity on the "
    "whole space.",
    hyps=[HX],
    concl=f"|- ( {H1} -> ( K |`t ( F \" A ) ) e. Conn )",
    steps=[
        ("j", "simpll", "", f"|- ( {H1} -> J e. Top )"),
        ("a", "simplr", "", f"|- ( {H1} -> A C_ X )"),
        ("c", "simprl", "", f"|- ( {H1} -> {JA} e. Conn )"),
        ("f", "simprr", "", f"|- ( {H1} -> {FA} e. ( {JA} Cn K ) )"),
        ("u0", "restuni", "1", f"|- ( ( J e. Top /\\ A C_ X ) -> "
         f"A = U. {JA} )"),
        ("u", "syl2anc", "j a u0"),
        ("us", "eqimssd", "u"),
        ("r0", "oveq2d", "u", f"|- ( {H1} -> ( {JA} |`t A ) = "
         f"( {JA} |`t U. {JA} ) )"),
        ("e", "eqid", "", f"|- U. {JA} = U. {JA}"),
        ("r1", "restid", "e", f"|- ( {JA} e. Conn -> ( {JA} |`t U. {JA} ) "
         f"= {JA} )"),
        ("r2", "syl", "c r1"),
        ("r3", "eqtrd", "r0 r2"),
        ("r4", "eqeltrd", "r3 c"),
        ("m", "connima", "e f us r4", f"|- ( {H1} -> ( K |`t ( {FA} \" A ) "
         ") e. Conn )"),
        ("i0", "resima", "", f"|- ( {FA} \" A ) = ( F \" A )"),
        ("i1", "oveq2i", "i0", f"|- ( K |`t ( {FA} \" A ) ) = "
         "( K |`t ( F \" A ) )"),
        ("qed", "eqeltrrid", "i1 m"),
    ],
)

ALL = [cnrestconn]
