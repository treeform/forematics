"""Supremum and infimum of left-closed right-open intervals of extended
reals."""
AUTHOR = "opus"
CCPO = "Mathlib.Order.ConditionallyCompletePartialOrder.Basic"
CCL = "Mathlib.Order.ConditionallyCompleteLattice.Basic"

P = "( A e. RR* /\\ B e. RR* /\\ A < B )"
IV = "( A [,) B )"


def ico(label, lean, module, text, sup):
    """Returns the supremum or infimum of ` ( A [,) B ) `."""
    f = "sup" if sup else "inf"
    val = "B" if sup else "A"
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {P} -> {f} ( {IV} , RR* , < ) = {val} )",
        steps=[
            ("a", "simp1", "", f"|- ( {P} -> A e. RR* )"),
            ("b", "simp2", "", f"|- ( {P} -> B e. RR* )"),
            ("n1", "lbico1", "", f"|- ( {P} -> A e. {IV} )"),
            ("n", "ne0d", "n1"),
            ("h1", "df-ico", "",
             "|- [,) = ( x e. RR* , y e. RR* |-> { z e. RR* | "
             "( x <_ z /\\ z < y ) } )"),
            ("h2", "idd", "",
             "|- ( ( w e. RR* /\\ B e. RR* ) -> ( w < B -> w < B ) )"),
            ("h3", "xrltle", "",
             "|- ( ( w e. RR* /\\ B e. RR* ) -> ( w < B -> w <_ B ) )"),
            ("h4", "xrltle", "",
             "|- ( ( A e. RR* /\\ w e. RR* ) -> ( A < w -> A <_ w ) )"),
            ("h5", "idd", "",
             "|- ( ( A e. RR* /\\ w e. RR* ) -> ( A <_ w -> A <_ w ) )"),
            ("u", "ixxub" if sup else "ixxlb", "h1 h2 h3 h4 h5",
             f"|- ( ( A e. RR* /\\ B e. RR* /\\ {IV} =/= (/) ) -> "
             f"{f} ( {IV} , RR* , < ) = {val} )"),
            ("e", "syl3anc", "a b n u"),
        ],
        dvlines=["$d w x y z A $.", "$d w x y z B $."],
    )


supxrico = ico(
    "supxrico", "csSup__Ico", CCL,
    "The supremum of a nonempty left-closed right-open interval of "
    "extended reals is its upper bound.  Compare ~ supxrioo and "
    "~ icopnfsup .",
    True,
)

infxrico = ico(
    "infxrico", "csInf__Ico", CCPO,
    "The infimum of a nonempty left-closed right-open interval of extended "
    "reals is its lower bound.  Compare ~ infxrioo .",
    False,
)

ALL = [supxrico, infxrico]
