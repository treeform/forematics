"""Lattices: an element disjoint from another stays disjoint after taking a
meet with a third element."""
AUTHOR = "opus"
DIS = "Mathlib.Order.Disjoint"
NAMES = {
    "b": "|- B = ( Base ` K )",
    "l": "|- .<_ = ( le ` K )",
    "m": "|- ./\\ = ( meet ` K )",
    "z": "|- .0. = ( 0. ` K )",
    "kc": "|- ( ph -> K e. CLat )",
    "xb": "|- ( ph -> X e. B )",
    "yb": "|- ( ph -> Y e. B )",
    "zb": "|- ( ph -> Z e. B )",
    "h1": "|- ( ph -> ( X ./\\ Y ) = .0. )",
}
HYPS = [(c, NAMES[c]) for c in "b l m z kc xb yb zb h1".split()]
KL = [
    ("kl0", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
    ("kl", "syl", "kc kl0"),
]

# Disjoint.inf_left.
clatdisjml = dict(
    label="clatdisjml", lean="Disjoint.inf__left", module=DIS,
    text="In a complete lattice, the meet of an element disjoint from a "
    "second element with any third element is still disjoint from the "
    "second element.  Compare ~ clatdisjmono .",
    hyps=HYPS,
    concl="|- ( ph -> ( ( X ./\\ Z ) ./\\ Y ) = .0. )",
    steps=KL + [
        ("c0", "latmcl", "b m", "|- ( ( K e. Lat /\\ X e. B /\\ Z e. B ) "
         "-> ( X ./\\ Z ) e. B )"),
        ("c1", "syl3anc", "kl xb zb c0"),
        ("l0", "latmle1", "b l m", "|- ( ( K e. Lat /\\ X e. B /\\ "
         "Z e. B ) -> ( X ./\\ Z ) .<_ X )"),
        ("l1", "syl3anc", "kl xb zb l0"),
        ("r0", "latref", "b l", "|- ( ( K e. Lat /\\ Y e. B ) -> "
         "Y .<_ Y )"),
        ("r1", "syl2anc", "kl yb r0"),
        ("qed", "clatdisjmono", "b l m z kc c1 xb yb yb l1 r1 h1",
         "|- ( ph -> ( ( X ./\\ Z ) ./\\ Y ) = .0. )"),
    ],
)

# Disjoint.inf_right.
clatdisjmr = dict(
    label="clatdisjmr", lean="Disjoint.inf__right", module=DIS,
    text="In a complete lattice, an element disjoint from a second element "
    "is disjoint from the meet of the second element with any third "
    "element.  Compare ~ clatdisjmono .",
    hyps=HYPS,
    concl="|- ( ph -> ( X ./\\ ( Y ./\\ Z ) ) = .0. )",
    steps=KL + [
        ("c0", "latmcl", "b m", "|- ( ( K e. Lat /\\ Y e. B /\\ Z e. B ) "
         "-> ( Y ./\\ Z ) e. B )"),
        ("c1", "syl3anc", "kl yb zb c0"),
        ("l0", "latmle1", "b l m", "|- ( ( K e. Lat /\\ Y e. B /\\ "
         "Z e. B ) -> ( Y ./\\ Z ) .<_ Y )"),
        ("l1", "syl3anc", "kl yb zb l0"),
        ("r0", "latref", "b l", "|- ( ( K e. Lat /\\ X e. B ) -> "
         "X .<_ X )"),
        ("r1", "syl2anc", "kl xb r0"),
        ("qed", "clatdisjmono", "b l m z kc xb xb c1 yb r1 l1 h1",
         "|- ( ph -> ( X ./\\ ( Y ./\\ Z ) ) = .0. )"),
    ],
)

ALL = [clatdisjml, clatdisjmr]
