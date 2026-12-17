"""Orthogonal complements in pre-Hilbert spaces, from Mathlib."""
AUTHOR = "opus"
ORTH = "Mathlib.Analysis.InnerProductSpace.Orthogonal"
PROJ = "Mathlib.Analysis.InnerProductSpace.Projection.Submodule"
HYPS = {
    "v": "|- V = ( Base ` W )",
    "h": "|- ., = ( .i ` W )",
    "f": "|- F = ( Scalar ` W )",
    "z": "|- .0. = ( 0g ` F )",
    "o": "|- ._|_ = ( ocv ` W )",
    "l": "|- L = ( LSubSp ` W )",
    "y": "|- .0. = ( 0g ` W )",
    "n": "|- N = ( LSpan ` W )",
}


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


def dvs(bound, names):
    """Returns distinct variable lines for a bound variable."""
    return [f"$d {bound} {v} $." for v in names.split()]


PS = "( W e. PreHil /\\ S C_ V )"
OS = "( ._|_ ` S )"
O3 = f"( ._|_ ` ( ._|_ ` {OS} ) )"
CS = "( ClSubSp ` W )"
ocv3 = dict(
    label="ocv3", lean="Submodule.triorthogonal__eq__orthogonal", module=PROJ,
    text="The orthocomplement of the orthocomplement of the orthocomplement "
    "of a set is its orthocomplement.  Compare ~ ocvocv .",
    hyps=hyps("v o"),
    concl=f"|- ( {PS} -> {O3} = {OS} )",
    steps=[
        ("eqc", "eqid", "", f"|- {CS} = {CS}"),
        ("cs", "ocvcss", "v eqc o", f"|- ( {PS} -> {OS} e. {CS} )"),
        ("ci", "cssi", "o eqc", f"|- ( {OS} e. {CS} -> {OS} = {O3} )"),
        ("e", "syl", "cs ci"),
        ("qed", "eqcomd", "e"),
    ],
)

ocvocvss = dict(
    label="ocvocvss",
    lean="Submodule.orthogonal__orthogonal__monotone", module=ORTH,
    text="Taking the orthocomplement twice preserves inclusion.  Compare "
    "~ ocv2ss .",
    hyps=hyps("o"),
    concl="|- ( T C_ S -> ( ._|_ ` ( ._|_ ` T ) ) C_ "
    "( ._|_ ` ( ._|_ ` S ) ) )",
    steps=[
        ("a", "ocv2ss", "o", f"|- ( T C_ S -> {OS} C_ ( ._|_ ` T ) )"),
        ("b", "ocv2ss", "o",
         f"|- ( {OS} C_ ( ._|_ ` T ) -> ( ._|_ ` ( ._|_ ` T ) ) C_ "
         f"( ._|_ ` {OS} ) )"),
        ("qed", "syl", "a b"),
    ],
)

PL = "( W e. PreHil /\\ S e. L )"
QL = f"( {PL} /\\ {OS} = V )"
RL = f"( {PL} /\\ S = {{ .0. }} )"
ocveqv = dict(
    label="ocveqv", lean="Submodule.orthogonal__eq__top__iff", module=ORTH,
    text="The orthocomplement of a subspace is the whole space iff the "
    "subspace is the zero subspace.  Compare ~ ocvz and ~ ocvin .",
    hyps=hyps("v o l y"),
    concl=f"|- ( {PL} -> ( {OS} = V <-> S = {{ .0. }} ) )",
    steps=[
        ("ini", "ocvin", "o l y",
         f"|- ( {PL} -> ( S i^i {OS} ) = {{ .0. }} )"),
        ("in", "adantr", "ini", f"|- ( {QL} -> ( S i^i {OS} ) = {{ .0. }} )"),
        ("e", "simpr", "", f"|- ( {QL} -> {OS} = V )"),
        ("ie", "ineq2d", "e",
         f"|- ( {QL} -> ( S i^i {OS} ) = ( S i^i V ) )"),
        ("ssi", "lssss", "v l", "|- ( S e. L -> S C_ V )"),
        ("ssl", "simplr", "", f"|- ( {QL} -> S e. L )"),
        ("ss", "syl", "ssl ssi"),
        ("dfi", "dfss2", "", "|- ( S C_ V <-> ( S i^i V ) = S )"),
        ("df", "sylib", "ss dfi"),
        ("t", "eqtr3d", "ie in", f"|- ( {QL} -> ( S i^i V ) = {{ .0. }} )"),
        ("l2r", "eqtr3d", "df t", f"|- ( {QL} -> S = {{ .0. }} )"),
        ("l2rx", "ex", "l2r",
         f"|- ( {PL} -> ( {OS} = V -> S = {{ .0. }} ) )"),
        ("fv", "fveq2", "",
         f"|- ( S = {{ .0. }} -> {OS} = ( ._|_ ` {{ .0. }} ) )"),
        ("f2", "adantl", "fv", f"|- ( {RL} -> {OS} = ( ._|_ ` {{ .0. }} ) )"),
        ("wi", "simpll", "", f"|- ( {RL} -> W e. PreHil )"),
        ("zi", "ocvz", "v o y",
         "|- ( W e. PreHil -> ( ._|_ ` { .0. } ) = V )"),
        ("z", "syl", "wi zi"),
        ("r2l", "eqtrd", "f2 z"),
        ("r2lx", "ex", "r2l",
         f"|- ( {PL} -> ( S = {{ .0. }} -> {OS} = V ) )"),
        ("qed", "impbid", "l2rx r2lx"),
    ],
)

P3 = f"( W e. PreHil /\\ A e. S /\\ B e. {OS} )"
EB = f"( S C_ V /\\ B e. V /\\ A. x e. S ( B ., x ) = .0. )"
ocvi2 = dict(
    label="ocvi2", lean="Submodule.inner__right__of__mem__orthogonal",
    module=ORTH,
    text="A vector of a set and a vector of its orthocomplement are "
    "orthogonal, in this order.  Compare ~ ocvi .",
    hyps=hyps("v h f z o"),
    concl=f"|- ( {P3} -> ( A ., B ) = .0. )",
    dvlines=dvs("x", "A B S V W ., .0. ._|_ F"),
    steps=[
        ("w", "simp1", "", f"|- ( {P3} -> W e. PreHil )"),
        ("a", "simp2", "", f"|- ( {P3} -> A e. S )"),
        ("b", "simp3", "", f"|- ( {P3} -> B e. {OS} )"),
        ("eli", "elocv", "v h f z o", f"|- ( B e. {OS} <-> {EB} )"),
        ("el", "sylib", "b eli", f"|- ( {P3} -> {EB} )"),
        ("ss", "simp1d", "el", f"|- ( {P3} -> S C_ V )"),
        ("bv", "simp2d", "el", f"|- ( {P3} -> B e. V )"),
        ("avi", "ssel2", "", "|- ( ( S C_ V /\\ A e. S ) -> A e. V )"),
        ("av", "syl2anc", "ss a avi"),
        ("oci", "ocvi", "v h f z o",
         f"|- ( ( B e. {OS} /\\ A e. S ) -> ( B ., A ) = .0. )"),
        ("oc", "syl2anc", "b a oci"),
        ("cmi", "iporthcom", "f h v z",
         "|- ( ( W e. PreHil /\\ A e. V /\\ B e. V ) -> "
         "( ( A ., B ) = .0. <-> ( B ., A ) = .0. ) )"),
        ("cm", "syl3anc", "w av bv cmi"),
        ("qed", "mpbird", "oc cm"),
    ],
)

R1 = "A. x e. S ( A ., x ) = .0."
R2 = "A. x e. S ( x ., A ) = .0."
QA = f"( {PS} /\\ A e. V )"
RX = f"( {QA} /\\ x e. S )"
ocvel = dict(
    label="ocvel", lean="Submodule.mem__orthogonal", module=ORTH,
    text="Membership in the orthocomplement of a set, with the inner product "
    "taken in the other order than in ~ elocv .",
    hyps=hyps("v h f z o"),
    concl=f"|- ( {PS} -> ( A e. {OS} <-> ( A e. V /\\ {R2} ) ) )",
    dvlines=dvs("x", "A S V W ., .0. ._|_ F"),
    steps=[
        ("eli", "elocv", "v h f z o",
         f"|- ( A e. {OS} <-> ( S C_ V /\\ A e. V /\\ {R1} ) )"),
        ("ss", "simpr", "", f"|- ( {PS} -> S C_ V )"),
        ("t3", "3biant1d", "ss",
         f"|- ( {PS} -> ( ( A e. V /\\ {R1} ) <-> "
         f"( S C_ V /\\ A e. V /\\ {R1} ) ) )"),
        ("e1", "bitr4id", "eli t3",
         f"|- ( {PS} -> ( A e. {OS} <-> ( A e. V /\\ {R1} ) ) )"),
        ("w", "simplll", "", f"|- ( {RX} -> W e. PreHil )"),
        ("sv", "simpllr", "", f"|- ( {RX} -> S C_ V )"),
        ("av", "simplr", "", f"|- ( {RX} -> A e. V )"),
        ("xs", "simpr", "", f"|- ( {RX} -> x e. S )"),
        ("xvi", "ssel2", "", "|- ( ( S C_ V /\\ x e. S ) -> x e. V )"),
        ("xv", "syl2anc", "sv xs xvi"),
        ("cmi", "iporthcom", "f h v z",
         "|- ( ( W e. PreHil /\\ A e. V /\\ x e. V ) -> "
         "( ( A ., x ) = .0. <-> ( x ., A ) = .0. ) )"),
        ("cm", "syl3anc", "w av xv cmi"),
        ("rb", "ralbidva", "cm", f"|- ( {QA} -> ( {R1} <-> {R2} ) )"),
        ("e2", "pm5.32da", "rb",
         f"|- ( {PS} -> ( ( A e. V /\\ {R1} ) <-> ( A e. V /\\ {R2} ) ) )"),
        ("qed", "bitrd", "e1 e2"),
    ],
)

PA = "( W e. PreHil /\\ A e. V /\\ B e. V )"
NA = "( N ` { A } )"
RB = "A. x e. { A } ( B ., x ) = .0."
ocvlspsnl = dict(
    label="ocvlspsnl",
    lean="Submodule.mem__orthogonal__singleton__iff__inner__left",
    module=ORTH,
    text="A vector is in the orthocomplement of the span of a vector iff "
    "its inner product with that vector is zero.",
    hyps=hyps("v h f z o n"),
    concl=f"|- ( {PA} -> ( B e. ( ._|_ ` {NA} ) <-> ( B ., A ) = .0. ) )",
    dvlines=dvs("x", "A B V W ., .0. ._|_ F N"),
    steps=[
        ("w", "simp1", "", f"|- ( {PA} -> W e. PreHil )"),
        ("a", "simp2", "", f"|- ( {PA} -> A e. V )"),
        ("b", "simp3", "", f"|- ( {PA} -> B e. V )"),
        ("sn", "snssd", "a", f"|- ( {PA} -> {{ A }} C_ V )"),
        ("lsi", "ocvlsp", "v o n",
         f"|- ( ( W e. PreHil /\\ {{ A }} C_ V ) -> "
         f"( ._|_ ` {NA} ) = ( ._|_ ` {{ A }} ) )"),
        ("ls", "syl2anc", "w sn lsi"),
        ("e1", "eleq2d", "ls",
         f"|- ( {PA} -> ( B e. ( ._|_ ` {NA} ) <-> "
         f"B e. ( ._|_ ` {{ A }} ) ) )"),
        ("eli", "elocv", "v h f z o",
         f"|- ( B e. ( ._|_ ` {{ A }} ) <-> "
         f"( {{ A }} C_ V /\\ B e. V /\\ {RB} ) )"),
        ("t3", "3biant1d", "sn",
         f"|- ( {PA} -> ( ( B e. V /\\ {RB} ) <-> "
         f"( {{ A }} C_ V /\\ B e. V /\\ {RB} ) ) )"),
        ("e2", "bitr4id", "eli t3",
         f"|- ( {PA} -> ( B e. ( ._|_ ` {{ A }} ) <-> "
         f"( B e. V /\\ {RB} ) ) )"),
        ("bt", "biantrurd", "b",
         f"|- ( {PA} -> ( {RB} <-> ( B e. V /\\ {RB} ) ) )"),
        ("e3", "bitr4d", "e2 bt",
         f"|- ( {PA} -> ( B e. ( ._|_ ` {{ A }} ) <-> {RB} ) )"),
        ("o2", "oveq2", "", "|- ( x = A -> ( B ., x ) = ( B ., A ) )"),
        ("eq", "eqeq1d", "o2",
         "|- ( x = A -> ( ( B ., x ) = .0. <-> ( B ., A ) = .0. ) )"),
        ("rsi", "ralsng", "eq",
         f"|- ( A e. V -> ( {RB} <-> ( B ., A ) = .0. ) )"),
        ("rs", "syl", "a rsi"),
        ("qed", "3bitrd", "e1 e3 rs"),
    ],
)

ocvlspsnr = dict(
    label="ocvlspsnr",
    lean="Submodule.mem__orthogonal__singleton__iff__inner__right",
    module=ORTH,
    text="A vector is in the orthocomplement of the span of a vector iff "
    "the inner product of that vector with it is zero.  Compare "
    "~ ocvlspsnl .",
    hyps=hyps("v h f z o n"),
    concl=f"|- ( {PA} -> ( B e. ( ._|_ ` {NA} ) <-> ( A ., B ) = .0. ) )",
    steps=[
        ("e1", "ocvlspsnl", "v h f z o n",
         f"|- ( {PA} -> ( B e. ( ._|_ ` {NA} ) <-> ( B ., A ) = .0. ) )"),
        ("e2", "iporthcom", "f h v z",
         f"|- ( {PA} -> ( ( A ., B ) = .0. <-> ( B ., A ) = .0. ) )"),
        ("qed", "bitr4d", "e1 e2"),
    ],
)

ALL = [ocv3, ocvocvss, ocveqv, ocvi2, ocvel, ocvlspsnl, ocvlspsnr]
