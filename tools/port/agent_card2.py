"""Cardinal bounds that use the axiom of choice: quotients, images and
preimages (Mathlib.SetTheory.Cardinal.Basic)."""
AUTHOR = "opus"
CB = "Mathlib.SetTheory.Cardinal.Basic"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed theorem without hypotheses."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


PQ = "( A e. V /\\ R e. W )"
MQ = "( x e. A |-> [ x ] R )"
qsdomg = thm(
    "qsdomg", "Cardinal.mk__quot__le", CB,
    "A quotient set is dominated by the set it is formed from.  Uses the "
    "axiom of choice through ~ fnrndomg .",
    f"|- ( {PQ} -> ( A /. R ) ~<_ A )",
    [
        ("e0", "ecexg", "", "|- ( R e. W -> [ x ] R e. _V )"),
        ("e1", "ralrimivw", "e0",
         "|- ( R e. W -> A. x e. A [ x ] R e. _V )"),
        ("f0", "eqid", "", f"|- {MQ} = {MQ}"),
        ("f1", "fnmpt", "f0",
         f"|- ( A. x e. A [ x ] R e. _V -> {MQ} Fn A )"),
        ("f2", "syl", "e1 f1"),
        ("g0", "fnrndomg", "",
         f"|- ( A e. V -> ( {MQ} Fn A -> ran {MQ} ~<_ A ) )"),
        ("g1", "imp", "g0"),
        ("g2", "sylan2", "f2 g1"),
        ("h0", "dfqs2", "", f"|- ( A /. R ) = ran {MQ}"),
        ("qed", "eqbrtrid", "h0 g2"),
    ],
    dv=["$d x A $.", "$d x R $.", "$d x W $."],
)

PS = "( Fun F /\\ A e. V /\\ C C_ ( F \" A ) )"
FA = "( F \" A )"
ssimadom = thm(
    "ssimadom", "Cardinal.mk__subset__ge__of__subset__image", CB,
    "A subclass of the image of a set under a function is dominated by that "
    "set.  Compare ~ imadomg .",
    f"|- ( {PS} -> C ~<_ A )",
    [
        ("v0", "funimaexg", "",
         f"|- ( ( Fun F /\\ A e. V ) -> {FA} e. _V )"),
        ("v", "3adant3", "v0", f"|- ( {PS} -> {FA} e. _V )"),
        ("s", "simp3", "", f"|- ( {PS} -> C C_ {FA} )"),
        ("d0", "ssdomg", "",
         f"|- ( {FA} e. _V -> ( C C_ {FA} -> C ~<_ {FA} ) )"),
        ("d", "sylc", "v s d0"),
        ("i0", "imadomg", "",
         f"|- ( A e. V -> ( Fun F -> {FA} ~<_ A ) )"),
        ("i1", "impcom", "i0"),
        ("i", "3adant3", "i1", f"|- ( {PS} -> {FA} ~<_ A )"),
        ("t0", "domtr", "",
         f"|- ( ( C ~<_ {FA} /\\ {FA} ~<_ A ) -> C ~<_ A )"),
        ("qed", "syl2anc", "d i t0"),
    ],
)

PR = "( Fun F /\\ F e. V /\\ C C_ ran F )"
CI = "( `' F \" C )"
rncnvimadom = thm(
    "rncnvimadom", "Cardinal.mk__preimage__of__subset__range", CB,
    "A subclass of the range of a function is dominated by its preimage.  "
    "Compare ~ ssimadom .",
    f"|- ( {PR} -> C ~<_ {CI} )",
    [
        ("u", "simp1", "", f"|- ( {PR} -> Fun F )"),
        ("w", "simp2", "", f"|- ( {PR} -> F e. V )"),
        ("s", "simp3", "", f"|- ( {PR} -> C C_ ran F )"),
        ("e0", "funimacnv", "",
         f"|- ( Fun F -> ( F \" {CI} ) = ( C i^i ran F ) )"),
        ("e1", "syl", "u e0"),
        ("e2", "dfss2", "", "|- ( C C_ ran F <-> ( C i^i ran F ) = C )"),
        ("e3", "sylib", "s e2"),
        ("e4", "eqtrd", "e1 e3"),
        ("e5", "eqimss2", "", f"|- ( ( F \" {CI} ) = C -> "
         f"C C_ ( F \" {CI} ) )"),
        ("e", "syl", "e4 e5"),
        ("x0", "cnvexg", "", "|- ( F e. V -> `' F e. _V )"),
        ("x1", "imaexg", "", f"|- ( `' F e. _V -> {CI} e. _V )"),
        ("x2", "syl", "w x0"),
        ("x3", "syl", "x2 x1"),
        ("t0", "ssimadom", "",
         f"|- ( ( Fun F /\\ {CI} e. _V /\\ C C_ ( F \" {CI} ) ) -> "
         f"C ~<_ {CI} )"),
        ("qed", "syl3anc", "u x3 e t0"),
    ],
)

ALL = [qsdomg, ssimadom, rncnvimadom]
