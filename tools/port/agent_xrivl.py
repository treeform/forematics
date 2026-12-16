"""Suprema and infima of closed and open intervals of extended reals."""
AUTHOR = "opus"
CCPO = "Mathlib.Order.ConditionallyCompletePartialOrder.Basic"
CCL = "Mathlib.Order.ConditionallyCompleteLattice.Basic"


def ivl(label, lean, module, text, op, sup):
    """Returns the supremum or infimum of the interval ` ( A op B ) `."""
    closed = op == "[,]"
    rel = "<_" if closed else "<"
    p = f"( A e. RR* /\\ B e. RR* /\\ A {rel} B )"
    iv = f"( A {op} B )"
    val = "B" if sup else "A"
    f = "sup" if sup else "inf"
    if closed:
        hs = [
            ("h2", "xrltle", "",
             "|- ( ( w e. RR* /\\ B e. RR* ) -> ( w < B -> w <_ B ) )"),
            ("h3", "idd", "",
             "|- ( ( w e. RR* /\\ B e. RR* ) -> ( w <_ B -> w <_ B ) )"),
            ("h4", "xrltle", "",
             "|- ( ( A e. RR* /\\ w e. RR* ) -> ( A < w -> A <_ w ) )"),
            ("h5", "idd", "",
             "|- ( ( A e. RR* /\\ w e. RR* ) -> ( A <_ w -> A <_ w ) )"),
        ]
        ne = [
            ("n1", "lbicc2", "",
             f"|- ( {p} -> A e. {iv} )"),
            ("n", "ne0d", "n1"),
        ]
    else:
        hs = [
            ("h2", "idd", "",
             "|- ( ( w e. RR* /\\ B e. RR* ) -> ( w < B -> w < B ) )"),
            ("h3", "xrltle", "",
             "|- ( ( w e. RR* /\\ B e. RR* ) -> ( w < B -> w <_ B ) )"),
            ("h4", "idd", "",
             "|- ( ( A e. RR* /\\ w e. RR* ) -> ( A < w -> A < w ) )"),
            ("h5", "xrltle", "",
             "|- ( ( A e. RR* /\\ w e. RR* ) -> ( A < w -> A <_ w ) )"),
        ]
        ne = [
            ("n1", "ioon0", "",
             f"|- ( ( A e. RR* /\\ B e. RR* ) -> ( {iv} =/= (/) <-> "
             "A < B ) )"),
            ("n2", "syl2anc", "a b n1"),
            ("n", "mpbird", "ab n2"),
        ]
    df = "df-icc" if closed else "df-ioo"
    dff = (f"|- {op} = ( x e. RR* , y e. RR* |-> {{ z e. RR* | "
           f"( x {rel} z /\\ z {rel} y ) }} )")
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {p} -> {f} ( {iv} , RR* , < ) = {val} )",
        steps=[
            ("a", "simp1", "", f"|- ( {p} -> A e. RR* )"),
            ("b", "simp2", "", f"|- ( {p} -> B e. RR* )"),
            ("ab", "simp3", "", f"|- ( {p} -> A {rel} B )"),
        ] + ne + [("h1", df, "", dff)] + hs + [
            ("u", "ixxub" if sup else "ixxlb", "h1 h2 h3 h4 h5",
             f"|- ( ( A e. RR* /\\ B e. RR* /\\ {iv} =/= (/) ) -> "
             f"{f} ( {iv} , RR* , < ) = {val} )"),
            ("e", "syl3anc", "a b n u"),
        ],
        dvlines=["$d w x y z A $.", "$d w x y z B $."],
    )


supxricc = ivl(
    "supxricc", "csSup__Icc", CCPO,
    "The supremum of a nonempty closed interval of extended reals is its "
    "upper bound.  Compare ~ icopnfsup .",
    "[,]", True,
)

infxricc = ivl(
    "infxricc", "csInf__Icc", CCPO,
    "The infimum of a nonempty closed interval of extended reals is its "
    "lower bound.",
    "[,]", False,
)

supxrioo = ivl(
    "supxrioo", "csSup__Ioo", CCL,
    "The supremum of a nonempty open interval of extended reals is its "
    "upper bound.  Compare ~ ioopnfsup .",
    "(,)", True,
)

infxrioo = ivl(
    "infxrioo", "csInf__Ioo", CCL,
    "The infimum of a nonempty open interval of extended reals is its lower "
    "bound.",
    "(,)", False,
)

ALL = [supxricc, infxricc, supxrioo, infxrioo]
