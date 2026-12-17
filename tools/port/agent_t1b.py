"""T_1 spaces, second pass, from Mathlib.Topology.Separation.Basic."""
AUTHOR = "opus"
SEP = "Mathlib.Topology.Separation.Basic"
H2 = "( J e. Fre /\\ S C_ X )"
SI = "( { A } i^i S )"

t1sninc = dict(
    label="t1sninc", lean="isClosed__singleton__inter", module=SEP,
    text="In a T_1 space, the intersection of a point with a set of points "
    "is closed.  Compare ~ t1sncld and ~ t1ficld .",
    hyps=[("1", "|- X = U. J")],
    concl=f"|- ( {H2} -> {SI} e. ( Clsd ` J ) )",
    steps=[
        ("j", "simpl", "", f"|- ( {H2} -> J e. Fre )"),
        ("s", "simpr", "", f"|- ( {H2} -> S C_ X )"),
        ("i2", "inss2", "", f"|- {SI} C_ S"),
        ("sx", "sstrid", "i2 s"),
        ("i1", "inss1", "", f"|- {SI} C_ {{ A }}"),
        ("sn", "snfi", "", "|- { A } e. Fin"),
        ("fi", "ssfi", "", f"|- ( ( {{ A }} e. Fin /\\ {SI} C_ {{ A }} ) -> "
         f"{SI} e. Fin )"),
        ("f", "mp2an", "sn i1 fi"),
        ("fd", "a1i", "f", f"|- ( {H2} -> {SI} e. Fin )"),
        ("ci", "t1ficld", "1", f"|- ( ( J e. Fre /\\ {SI} C_ X /\\ "
         f"{SI} e. Fin ) -> {SI} e. ( Clsd ` J ) )"),
        ("qed", "syl3anc", "j sx fd ci"),
    ],
)

ALL = [t1sninc]
