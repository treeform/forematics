"""Orthogonal complements in pre-Hilbert spaces: a difference of vectors with
equal inner products against a set, from Mathlib."""
AUTHOR = "opus"
ORTH = "Mathlib.Analysis.InnerProductSpace.Orthogonal"
HYPS = {
    "v": "|- V = ( Base ` W )",
    "h": "|- ., = ( .i ` W )",
    "f": "|- F = ( Scalar ` W )",
    "z": "|- .0. = ( 0g ` F )",
    "o": "|- ._|_ = ( ocv ` W )",
    "m": "|- .- = ( -g ` W )",
    "w": "|- ( ph -> W e. PreHil )",
    "s": "|- ( ph -> S C_ V )",
    "a": "|- ( ph -> A e. V )",
    "b": "|- ( ph -> B e. V )",
    "e": "|- ( ph -> A. x e. S ( A ., x ) = ( B ., x ) )",
}


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


def dvs(bound, names):
    """Returns distinct variable lines for a bound variable."""
    return [f"$d {bound} {v} $." for v in names.split()]


C = "( ph /\\ x e. S )"
D = "( A .- B )"
MF = "( -g ` F )"
KF = "( Base ` F )"
BX = "( B ., x )"
ocvsub = dict(
    label="ocvsub",
    lean="Submodule.sub__mem__orthogonal__of__inner__left", module=ORTH,
    text="If two vectors have the same inner product with every element of "
    "a set, their difference is in the orthocomplement of the set.  Compare "
    "~ elocv .",
    hyps=hyps("v h f z o m w s a b e"),
    concl=f"|- ( ph -> {D} e. ( ._|_ ` S ) )",
    dvlines=dvs("x", "ph A B S V W ., .0. ._|_ F .-"),
    steps=[
        ("eqs", "eqid", "", f"|- {MF} = {MF}"),
        ("eqk", "eqid", "", f"|- {KF} = {KF}"),
        ("wc", "adantr", "w", f"|- ( {C} -> W e. PreHil )"),
        ("sc", "adantr", "s", f"|- ( {C} -> S C_ V )"),
        ("ac", "adantr", "a", f"|- ( {C} -> A e. V )"),
        ("bc", "adantr", "b", f"|- ( {C} -> B e. V )"),
        ("xs", "simpr", "", f"|- ( {C} -> x e. S )"),
        ("xv", "sseldd", "sc xs", f"|- ( {C} -> x e. V )"),
        ("dii", "ipsubdir", "f h v m eqs",
         f"|- ( ( W e. PreHil /\\ ( A e. V /\\ B e. V /\\ x e. V ) ) -> "
         f"( {D} ., x ) = ( ( A ., x ) {MF} {BX} ) )"),
        ("tri", "3jca", "ac bc xv",
         f"|- ( {C} -> ( A e. V /\\ B e. V /\\ x e. V ) )"),
        ("di", "syl2anc", "wc tri dii"),
        ("hx", "r19.21bi", "e", f"|- ( {C} -> ( A ., x ) = {BX} )"),
        ("c1", "oveq1d", "hx",
         f"|- ( {C} -> ( ( A ., x ) {MF} {BX} ) = ( {BX} {MF} {BX} ) )"),
        ("lmi", "phllmod", "", "|- ( W e. PreHil -> W e. LMod )"),
        ("lmc", "syl", "wc lmi"),
        ("rgi", "lmodring", "f", "|- ( W e. LMod -> F e. Ring )"),
        ("rgc", "syl", "lmc rgi"),
        ("gpi", "ringgrp", "", "|- ( F e. Ring -> F e. Grp )"),
        ("gpc", "syl", "rgc gpi"),
        ("ipi", "ipcl", "f h v eqk",
         f"|- ( ( W e. PreHil /\\ B e. V /\\ x e. V ) -> {BX} e. {KF} )"),
        ("ipc", "syl3anc", "wc bc xv ipi"),
        ("gsi", "grpsubid", "eqk z eqs",
         f"|- ( ( F e. Grp /\\ {BX} e. {KF} ) -> ( {BX} {MF} {BX} ) = .0. )"),
        ("gs", "syl2anc", "gpc ipc gsi"),
        ("r", "3eqtrd", "di c1 gs", f"|- ( {C} -> ( {D} ., x ) = .0. )"),
        ("ral", "ralrimiva", "r",
         f"|- ( ph -> A. x e. S ( {D} ., x ) = .0. )"),
        ("lm", "syl", "w lmi"),
        ("vsi", "lmodvsubcl", "v m",
         f"|- ( ( W e. LMod /\\ A e. V /\\ B e. V ) -> {D} e. V )"),
        ("vs", "syl3anc", "lm a b vsi"),
        ("cj", "3jca", "s vs ral",
         f"|- ( ph -> ( S C_ V /\\ {D} e. V /\\ "
         f"A. x e. S ( {D} ., x ) = .0. ) )"),
        ("el", "elocv", "v h f z o",
         f"|- ( {D} e. ( ._|_ ` S ) <-> ( S C_ V /\\ {D} e. V /\\ "
         f"A. x e. S ( {D} ., x ) = .0. ) )"),
        ("qed", "sylibr", "cj el"),
    ],
)

ALL = [ocvsub]
