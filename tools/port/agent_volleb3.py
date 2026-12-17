"""Lebesgue measure, third pass: adding the part of a set outside a
measurable set, from Mathlib."""
AUTHOR = "opus"
MEAS = "Mathlib.MeasureTheory.Measure.Basic"

U = "( A u. B )"
VU = f"( vol* ` {U} )"
D = "( B \\ A )"
ovoladddif = dict(
    label="ovoladddif", lean="MeasureTheory.measure__add__sdiff",
    module=MEAS,
    text="The outer measure of a measurable set plus the outer measure of "
    "the part of another set outside it is the outer measure of their "
    "union.  Here the union has finite outer measure.  Compare "
    "~ mblsplit .",
    hyps=[("a", "|- ( ph -> A e. dom vol )"),
          ("b", "|- ( ph -> B C_ RR )"),
          ("f", f"|- ( ph -> {VU} e. RR )")],
    concl=f"|- ( ph -> ( ( vol* ` A ) + ( vol* ` {D} ) ) = {VU} )",
    steps=[
        ("as0", "mblss", "", "|- ( A e. dom vol -> A C_ RR )"),
        ("as", "syl", "a as0"),
        ("u", "unssd", "as b"),
        ("sp0", "mblsplit", "",
         f"|- ( ( A e. dom vol /\\ {U} C_ RR /\\ {VU} e. RR ) -> "
         f"{VU} = ( ( vol* ` ( {U} i^i A ) ) + "
         f"( vol* ` ( {U} \\ A ) ) ) )"),
        ("sp", "syl3anc", "a u f sp0"),
        ("i1", "incom", "", f"|- ( {U} i^i A ) = ( A i^i {U} )"),
        ("i2", "inabs", "", f"|- ( A i^i {U} ) = A"),
        ("i3", "eqtri", "i1 i2"),
        ("i", "fveq2i", "i3",
         f"|- ( vol* ` ( {U} i^i A ) ) = ( vol* ` A )"),
        ("d1", "uncom", "", f"|- {U} = ( B u. A )"),
        ("d2", "difeq1i", "d1", f"|- ( {U} \\ A ) = ( ( B u. A ) \\ A )"),
        ("d3", "difun2", "", f"|- ( ( B u. A ) \\ A ) = {D}"),
        ("d4", "eqtri", "d2 d3"),
        ("d", "fveq2i", "d4",
         f"|- ( vol* ` ( {U} \\ A ) ) = ( vol* ` {D} )"),
        ("o0", "oveq12i", "i d",
         f"|- ( ( vol* ` ( {U} i^i A ) ) + ( vol* ` ( {U} \\ A ) ) ) = "
         f"( ( vol* ` A ) + ( vol* ` {D} ) )"),
        ("o", "a1i", "o0",
         f"|- ( ph -> ( ( vol* ` ( {U} i^i A ) ) + "
         f"( vol* ` ( {U} \\ A ) ) ) = "
         f"( ( vol* ` A ) + ( vol* ` {D} ) ) )"),
        ("t", "eqtrd", "sp o"),
        ("qed", "eqcomd", "t"),
    ],
)

ALL = [ovoladddif]
