"""The image of a set under a function one-to-one on it is equinumerous to
the set (Mathlib's SetTheory.Cardinal.Basic).  InjOn is
` Fun `' ( F |` A ) ` as in agent_injon.py and cardinal equality is
equinumerosity as in agent_card.py."""
AUTHOR = "opus"
CARD = "Mathlib.SetTheory.Cardinal.Basic"

FA = "( F |` A )"
INJ = f"( F Fn C /\\ A C_ C /\\ Fun `' {FA} )"
PH = f"( {INJ} /\\ A e. V )"

fnresimaen = dict(
    label="fnresimaen", lean="Cardinal.mk__image__eq__of__injOn", module=CARD,
    text="The image of a set under a function one-to-one on it is "
    "equinumerous to the set.  Compare ~ f1imaeng .",
    hyps=[],
    concl=f"|- ( {PH} -> ( F \" A ) ~~ A )",
    steps=[
        ("h", "simpl", "", f"|- ( {PH} -> {INJ} )"),
        ("a", "simpr", "", f"|- ( {PH} -> A e. V )"),
        ("o0", "fncnvresf1o", "",
         f"|- ( {INJ} -> {FA} : A -1-1-onto-> ( F \" A ) )"),
        ("o", "syl", "h o0"),
        ("e0", "f1oeng", "",
         f"|- ( ( A e. V /\\ {FA} : A -1-1-onto-> ( F \" A ) ) -> "
         "A ~~ ( F \" A ) )"),
        ("e", "syl2anc", "a o e0"),
        ("qed", "ensymd", "e"),
    ],
)

ALL = [fnresimaen]
