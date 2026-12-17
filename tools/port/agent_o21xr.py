"""Extended real multiplication of plus infinity by itself, and adding a
real on the left preserves the order of extended reals (Mathlib ENNReal)."""
AUTHOR = "opus"
MOPS = "Mathlib.Basic.ENNReal.Operations"

xmulpnfpnf = dict(
    label="xmulpnfpnf", lean="ENNReal.top__mul__top", module=MOPS,
    text="Plus infinity times plus infinity is plus infinity.  Compare "
    "~ xmulpnf1 .",
    hyps=[],
    concl="|- ( +oo *e +oo ) = +oo",
    steps=[
        ("p", "pnfxr", "", "|- +oo e. RR*"),
        ("l", "0ltpnf", "", "|- 0 < +oo"),
        ("m", "xmulpnf1", "",
         "|- ( ( +oo e. RR* /\\ 0 < +oo ) -> ( +oo *e +oo ) = +oo )"),
        ("qed", "mp2an", "p l m"),
    ],
)

C3 = "( A e. RR* /\\ B e. RR* /\\ C e. RR )"
xleadd2 = dict(
    label="xleadd2", lean="ENNReal.add__le__add__iff__left", module=MOPS,
    text="Adding a real number on the left preserves the order of extended "
    "reals.  Mathlib states it for nonnegative extended reals, where a "
    "summand other than plus infinity is real.  Compare ~ xleadd1 .",
    hyps=[],
    concl=f"|- ( {C3} -> ( A <_ B <-> ( C +e A ) <_ ( C +e B ) ) )",
    steps=[
        ("l1", "xleadd1", "",
         f"|- ( {C3} -> ( A <_ B <-> ( A +e C ) <_ ( B +e C ) ) )"),
        ("a", "simp1", "", f"|- ( {C3} -> A e. RR* )"),
        ("b", "simp2", "", f"|- ( {C3} -> B e. RR* )"),
        ("c", "simp3", "", f"|- ( {C3} -> C e. RR )"),
        ("cx", "rexrd", "c"),
        ("ca", "xaddcom", "",
         "|- ( ( A e. RR* /\\ C e. RR* ) -> ( A +e C ) = ( C +e A ) )"),
        ("e1", "syl2anc", "a cx ca"),
        ("cb", "xaddcom", "",
         "|- ( ( B e. RR* /\\ C e. RR* ) -> ( B +e C ) = ( C +e B ) )"),
        ("e2", "syl2anc", "b cx cb"),
        ("br", "breq12d", "e1 e2",
         f"|- ( {C3} -> ( ( A +e C ) <_ ( B +e C ) <-> "
         "( C +e A ) <_ ( C +e B ) ) )"),
        ("qed", "bitrd", "l1 br"),
    ],
)

ALL = [xmulpnfpnf, xleadd2]
