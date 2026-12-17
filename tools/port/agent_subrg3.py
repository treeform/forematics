"""The image of the smallest subring under a ring homomorphism, from
Mathlib's Mathlib.Algebra.Ring.Subring.Basic."""
AUTHOR = "opus"
SBASIC = "Mathlib.Algebra.Ring.Subring.Basic"
H = "F e. ( R RingHom S )"
LR = "( ZRHom ` R )"
LS = "( ZRHom ` S )"
IR = "|^| ( SubRing ` R )"
IS = "|^| ( SubRing ` S )"
CO = f"( F o. {LR} )"

rhmimasubrgint = dict(
    label="rhmimasubrgint", lean="Subring.map__bot", module=SBASIC,
    text="A ring homomorphism maps the smallest subring onto the smallest "
    "subring.  Compare ~ subrgintzrh .",
    hyps=[],
    concl=f"|- ( {H} -> ( F \" {IR} ) = {IS} )",
    steps=[
        ("r", "rhmrcl1", "", f"|- ( {H} -> R e. Ring )"),
        ("s", "rhmrcl2", "", f"|- ( {H} -> S e. Ring )"),
        ("e1", "eqid", "", f"|- {LR} = {LR}"),
        ("e2", "eqid", "", f"|- {LS} = {LS}"),
        ("a0", "subrgintzrh", "e1", f"|- ( R e. Ring -> {IR} = ran {LR} )"),
        ("a", "syl", "r a0"),
        ("b", "imaeq2d", "a", f"|- ( {H} -> ( F \" {IR} ) = "
         f"( F \" ran {LR} ) )"),
        ("c", "rnco2", "", f"|- ran {CO} = ( F \" ran {LR} )"),
        ("d0", "zrhrhm", "e1", f"|- ( R e. Ring -> {LR} e. "
         "( ZZring RingHom R ) )"),
        ("d", "syl", "r d0"),
        ("f", "id", "", f"|- ( {H} -> {H} )"),
        ("g0", "rhmco", "", f"|- ( ( {H} /\\ {LR} e. ( ZZring RingHom R ) ) "
         f"-> {CO} e. ( ZZring RingHom S ) )"),
        ("g", "syl2anc", "f d g0"),
        ("h0", "zrhrhmb", "e2", f"|- ( S e. Ring -> ( {CO} e. "
         f"( ZZring RingHom S ) <-> {CO} = {LS} ) )"),
        ("h", "syl", "s h0"),
        ("i", "mpbid", "g h"),
        ("j", "rneqd", "i"),
        ("k0", "subrgintzrh", "e2", f"|- ( S e. Ring -> {IS} = ran {LS} )"),
        ("k", "syl", "s k0"),
        ("l", "eqtr4d", "j k"),
        ("m", "eqtr3id", "c l"),
        ("qed", "eqtrd", "b m"),
    ],
)

ALL = [rhmimasubrgint]
