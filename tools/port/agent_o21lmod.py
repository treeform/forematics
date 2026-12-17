"""Affine combinations of a vector in a left module: scalars adding up to
one."""
AUTHOR = "opus"
MDEFS = "Mathlib.Algebra.Module.Defs"
HYPS = {
    "v": "|- V = ( Base ` W )",
    "p": "|- .+ = ( +g ` W )",
    "m": "|- .- = ( -g ` W )",
    "t": "|- .x. = ( .s ` W )",
    "f": "|- F = ( Scalar ` W )",
    "k": "|- K = ( Base ` F )",
    "q": "|- .+^ = ( +g ` F )",
    "u": "|- .1. = ( 1r ` F )",
    "w": "|- ( ph -> W e. LMod )",
    "a": "|- ( ph -> A e. K )",
    "b": "|- ( ph -> B e. K )",
    "h": "|- ( ph -> ( A .+^ B ) = .1. )",
    "x": "|- ( ph -> X e. V )",
    "y": "|- ( ph -> Y e. V )",
}


def thm(label, lean, text, hyps, concl, steps):
    """Packs one theorem in deduction form."""
    return dict(
        label=label, lean=lean, module=MDEFS, text=text,
        hyps=[(h, HYPS[h]) for h in hyps.split()],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


lmodcombo = thm(
    "lmodcombo", "Convex.combo__self",
    "The scalar products of a vector with two scalars adding up to one add "
    "up to the vector.  Compare ~ lmodvsadd1sub .",
    "v p t f k q u w a b h x",
    "( ( A .x. X ) .+ ( B .x. X ) ) = X",
    [
        ("dir", "lmodvsdir", "v p f t k q",
         "|- ( ( W e. LMod /\\ ( A e. K /\\ B e. K /\\ X e. V ) ) -> "
         "( ( A .+^ B ) .x. X ) = ( ( A .x. X ) .+ ( B .x. X ) ) )"),
        ("d", "syl13anc", "w a b x dir"),
        ("o", "oveq1d", "h",
         "|- ( ph -> ( ( A .+^ B ) .x. X ) = ( .1. .x. X ) )"),
        ("l0", "lmodvs1", "v f t u",
         "|- ( ( W e. LMod /\\ X e. V ) -> ( .1. .x. X ) = X )"),
        ("l1", "syl2anc", "w x l0"),
        ("e", "eqtrd", "o l1"),
        ("qed", "eqtr3d", "d e"),
    ],
)

P, Q, R = "( A .x. X )", "( B .x. X )", "( B .x. Y )"
lmodcombosub = thm(
    "lmodcombosub", "Convex.combo__eq__smul__sub__add",
    "A combination of two vectors with scalars adding up to one, written "
    "as the second scalar times the difference plus the first vector.  "
    "Compare ~ lmodcombo .",
    "v p m t f k q u w a b h x y",
    f"( {P} .+ {R} ) = ( ( B .x. ( Y .- X ) ) .+ X )",
    [
        ("sd", "lmodsubdi", "v t f k m w b y x",
         f"|- ( ph -> ( B .x. ( Y .- X ) ) = ( {R} .- {Q} ) )"),
        ("cs", "lmodcombo", "v p t f k q u w a b h x"),
        ("e1", "eqcomd", "cs", f"|- ( ph -> X = ( {P} .+ {Q} ) )"),
        ("e2", "oveq12d", "sd e1",
         f"|- ( ph -> ( ( B .x. ( Y .- X ) ) .+ X ) = "
         f"( ( {R} .- {Q} ) .+ ( {P} .+ {Q} ) ) )"),
        ("ab0", "lmodabl", "", "|- ( W e. LMod -> W e. Abel )"),
        ("ab", "syl", "w ab0"),
        ("cl0", "lmodvscl", "v f t k",
         "|- ( ( W e. LMod /\\ A e. K /\\ X e. V ) -> ( A .x. X ) e. V )"),
        ("cp", "syl3anc", "w a x cl0"),
        ("cl1", "lmodvscl", "v f t k",
         "|- ( ( W e. LMod /\\ B e. K /\\ X e. V ) -> ( B .x. X ) e. V )"),
        ("cq", "syl3anc", "w b x cl1"),
        ("cl2", "lmodvscl", "v f t k",
         "|- ( ( W e. LMod /\\ B e. K /\\ Y e. V ) -> ( B .x. Y ) e. V )"),
        ("cr", "syl3anc", "w b y cl2"),
        ("sc0", "ablsubaddcan", "v p m",
         f"|- ( ( W e. Abel /\\ ( {R} e. V /\\ {P} e. V /\\ {Q} e. V ) ) "
         f"-> ( ( {R} .- {Q} ) .+ ( {P} .+ {Q} ) ) = ( {R} .+ {P} ) )"),
        ("sc", "syl13anc", "ab cr cp cq sc0"),
        ("cm0", "ablcom", "v p",
         f"|- ( ( W e. Abel /\\ {R} e. V /\\ {P} e. V ) -> "
         f"( {R} .+ {P} ) = ( {P} .+ {R} ) )"),
        ("cm", "syl3anc", "ab cr cp cm0"),
        ("e3", "3eqtrd", "e2 sc cm"),
        ("qed", "eqcomd", "e3"),
    ],
)

ALL = [lmodcombo, lmodcombosub]
