"""Reals with the same floor are less than one apart."""
AUTHOR = "opus"
MRING = "Mathlib.Algebra.Order.Floor.Ring"

FA = "( |_ ` A )"
FB = "( |_ ` B )"
P = f"( A e. RR /\\ B e. RR /\\ {FA} = {FB} )"
U = f"( {FA} + 1 )"
I = f"( {FA} [,) {U} )"


def ico(v, low, up, hyp, name):
    """Returns steps putting ` v ` into the interval ` I ` from bounds."""
    return [
        (name + "i", "elico2", "", f"|- ( ( {FA} e. RR /\\ {U} e. RR* ) -> "
         f"( {v} e. {I} <-> ( {v} e. RR /\\ {FA} <_ {v} /\\ {v} < {U} ) ) )"),
        (name + "b", "syl2anc", f"rfa ux {name}i"),
        (name + "c", "3jca", f"{hyp} {low} {up}"),
        (name, "mpbird", f"{name}c {name}b"),
    ]


abssubfleq = dict(
    label="abssubfleq", lean="Int.abs__sub__lt__one__of__floor__eq__floor",
    module=MRING,
    text="Two real numbers with the same floor are less than one apart.  "
    "Compare ~ icodiamlt .",
    hyps=[],
    concl=f"|- ( {P} -> ( abs ` ( A - B ) ) < 1 )",
    steps=[
        ("a", "simp1", "", f"|- ( {P} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {P} -> B e. RR )"),
        ("e", "simp3", "", f"|- ( {P} -> {FA} = {FB} )"),
        ("fa", "flcld", "a"),
        ("rfa", "zred", "fa"),
        ("ui", "peano2re", "", f"|- ( {FA} e. RR -> {U} e. RR )"),
        ("u", "syl", "rfa ui"),
        ("ux", "rexrd", "u"),
        ("lai", "flle", "", f"|- ( A e. RR -> {FA} <_ A )"),
        ("la", "syl", "a lai"),
        ("uai", "flltp1", "", f"|- ( A e. RR -> A < {U} )"),
        ("ua", "syl", "a uai"),
        ("lbi", "flle", "", f"|- ( B e. RR -> {FB} <_ B )"),
        ("lb0", "syl", "b lbi"),
        ("lbe", "breq1d", "e", f"|- ( {P} -> ( {FA} <_ B <-> {FB} <_ B ) )"),
        ("lb", "mpbird", "lb0 lbe"),
        ("ubi", "flltp1", "", f"|- ( B e. RR -> B < ( {FB} + 1 ) )"),
        ("ub0", "syl", "b ubi"),
        ("ue", "oveq1d", "e", f"|- ( {P} -> {U} = ( {FB} + 1 ) )"),
        ("ube", "breq2d", "ue",
         f"|- ( {P} -> ( B < {U} <-> B < ( {FB} + 1 ) ) )"),
        ("ub", "mpbird", "ub0 ube"),
        *ico("A", "la", "ua", "a", "ia"),
        *ico("B", "lb", "ub", "b", "ib"),
        ("ti", "icodiamlt", "", f"|- ( ( ( {FA} e. RR /\\ {U} e. RR ) /\\ "
         f"( A e. {I} /\\ B e. {I} ) ) -> ( abs ` ( A - B ) ) < "
         f"( {U} - {FA} ) )"),
        ("t", "syl22anc", "rfa u ia ib ti"),
        ("cfa", "zcnd", "fa"),
        ("c1", "1cnd", "", f"|- ( {P} -> 1 e. CC )"),
        ("e2", "pncan2d", "cfa c1"),
        ("q", "breqtrd", "t e2"),
    ],
)

ALL = [abssubfleq]
