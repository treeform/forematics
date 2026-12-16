"""More facts about ring units, from Mathlib."""
AUTHOR = "opus"
UBASIC = "Mathlib.Algebra.Group.Units.Basic"
RUNITS = "Mathlib.Algebra.Ring.Units"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "t": "|- .x. = ( .r ` R )",
    "p": "|- .+ = ( +g ` R )",
    "o": "|- .1. = ( 1r ` R )",
    "u": "|- U = ( Unit ` R )",
    "i": "|- I = ( invr ` R )",
    "n": "|- N = ( invg ` R )",
    "m": "|- .- = ( -g ` R )",
    "r": "|- ( ph -> R e. Ring )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "xu": "|- ( ph -> X e. U )",
    "yu": "|- ( ph -> Y e. U )",
}

# Internal stand-in for a symbol that does not occur in a statement.
NG = "( invg ` R )"


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem in deduction form."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


def eqid(name, cls):
    """Supplies a definition hypothesis by reflexivity."""
    return [(name, "eqid", "", f"|- {cls} = {cls}")]


def inb(v, h):
    """Derives ` v e. B ` from ` v e. U `."""
    return [
        (f"{v}b0", "unitcl", "b u", f"|- ( {v} e. U -> {v} e. B )"),
        (f"{v}b", "syl", f"{h} {v}b0"),
    ]


unitnegb = thm(
    "unitnegb", "IsUnit.neg__iff", RUNITS,
    "The negative of an element of a ring is a unit iff the element is a "
    "unit.  Compare ~ unitnegcl .",
    "b u n r x", "( ( N ` X ) e. U <-> X e. U )",
    [
        ("c0", "unitnegcl", "u n",
         "|- ( ( R e. Ring /\\ X e. U ) -> ( N ` X ) e. U )"),
        ("c1", "sylan", "r c0"),
        ("c", "ex", "c1"),
        ("d0", "unitnegcl", "u n",
         "|- ( ( R e. Ring /\\ ( N ` X ) e. U ) -> "
         "( N ` ( N ` X ) ) e. U )"),
        ("d1", "sylan", "r d0"),
        ("d2", "ex", "d1"),
        ("g", "ringgrpd", "r"),
        ("v0", "grpinvinv", "b n",
         "|- ( ( R e. Grp /\\ X e. B ) -> ( N ` ( N ` X ) ) = X )"),
        ("v", "syl2anc", "g x v0"),
        ("e", "eleq1d", "v",
         "|- ( ph -> ( ( N ` ( N ` X ) ) e. U <-> X e. U ) )"),
        ("d", "sylibd", "d2 e"),
        ("qed", "impbid", "d c"),
    ],
)

unitneg1 = thm(
    "unitneg1", "isUnit__neg__one", RUNITS,
    "The negative of the ring unity is a unit.",
    "u o n r", "( N ` .1. ) e. U",
    [
        ("a0", "1unit", "u o", "|- ( R e. Ring -> .1. e. U )"),
        ("a", "syl", "r a0"),
        ("c0", "unitnegcl", "u n",
         "|- ( ( R e. Ring /\\ .1. e. U ) -> ( N ` .1. ) e. U )"),
        ("qed", "syl2anc", "r a c0"),
    ],
)

unitsubb = thm(
    "unitsubb", "IsUnit.sub__iff", RUNITS,
    "A difference of two elements of a ring is a unit iff the reversed "
    "difference is a unit.  Compare ~ unitnegb .",
    "b u m r x y", "( ( X .- Y ) e. U <-> ( Y .- X ) e. U )",
    eqid("n", NG) + [
        ("g", "ringgrpd", "r"),
        ("yx", "grpsubcld", "b m g y x"),
        ("a", "unitnegb", "b u n r yx"),
        ("v0", "grpinvsub", "b m n",
         f"|- ( ( R e. Grp /\\ Y e. B /\\ X e. B ) -> "
         f"( {NG} ` ( Y .- X ) ) = ( X .- Y ) )"),
        ("v", "syl3anc", "g y x v0"),
        ("e", "eleq1d", "v",
         f"|- ( ph -> ( ( {NG} ` ( Y .- X ) ) e. U <-> "
         "( X .- Y ) e. U ) )"),
        ("qed", "bitr3d", "e a"),
    ],
)

unitmuleqr = thm(
    "unitmuleqr", "IsUnit.mul__eq__right", UBASIC,
    "A product with a unit of a ring on the right equals that unit iff the "
    "left factor is the ring unity.  Compare ~ domnmuleqr1 .",
    "b t o u r x yu", "( ( X .x. Y ) = Y <-> X = .1. )",
    inb("Y", "yu") + [
        ("one", "ringidcld", "b o r"),
        ("a", "unitrcan", "b t u r yu x one"),
        ("l", "ringlidmd", "b t o r Yb"),
        ("e", "eqeq2d", "l",
         "|- ( ph -> ( ( X .x. Y ) = ( .1. .x. Y ) <-> "
         "( X .x. Y ) = Y ) )"),
        ("qed", "bitr3d", "e a"),
    ],
)

unitmuleql = thm(
    "unitmuleql", "IsUnit.mul__eq__left", UBASIC,
    "A product with a unit of a ring on the left equals that unit iff the "
    "right factor is the ring unity.  Compare ~ domnmuleql1 .",
    "b t o u r xu y", "( ( X .x. Y ) = X <-> Y = .1. )",
    inb("X", "xu") + [
        ("one", "ringidcld", "b o r"),
        ("a", "unitlcan", "b t u r xu y one"),
        ("l", "ringridmd", "b t o r Xb"),
        ("e", "eqeq2d", "l",
         "|- ( ph -> ( ( X .x. Y ) = ( X .x. .1. ) <-> "
         "( X .x. Y ) = X ) )"),
        ("qed", "bitr3d", "e a"),
    ],
)

unitaddmul = thm(
    "unitaddmul", "Units.add__eq__mul__one__add__div", RUNITS,
    "Factor a unit of a ring out of a sum on the left.  Compare "
    "~ unitasscan1 .",
    "b p t o u i r xu y",
    "( X .+ Y ) = ( X .x. ( .1. .+ ( ( I ` X ) .x. Y ) ) )",
    inb("X", "xu") + [
        ("one", "ringidcld", "b o r"),
        ("xi0", "ringinvcl", "u i b",
         "|- ( ( R e. Ring /\\ X e. U ) -> ( I ` X ) e. B )"),
        ("xi", "syl2anc", "r xu xi0"),
        ("xiy", "ringcld", "b t r xi y"),
        ("a", "ringdid", "b p t r Xb one xiy"),
        ("l", "ringridmd", "b t o r Xb"),
        ("c", "unitasscan1", "b t u i r xu y"),
        ("e", "oveq12d", "l c",
         "|- ( ph -> ( ( X .x. .1. ) .+ ( X .x. ( ( I ` X ) .x. Y ) ) ) "
         "= ( X .+ Y ) )"),
        ("g", "eqtrd", "a e"),
        ("qed", "eqcomd", "g"),
    ],
)

ALL = [unitnegb, unitneg1, unitsubb, unitmuleqr, unitmuleql, unitaddmul]
