"""Left module homomorphism facts from Mathlib."""
AUTHOR = "opus"
LDEFS = "Mathlib.Algebra.Module.LinearMap.Defs"
LH = "F e. ( S LMHom T )"
GH = "F e. ( S GrpHom T )"
GSTEP = ("g", "lmghm", "", f"|- ( {LH} -> {GH} )")


def fx(a):
    """Returns the image of an expression under F."""
    return f"( F ` {a} )"


lmhm0 = dict(
    label="lmhm0", lean="LinearMap.map__zero", module=LDEFS,
    text="A homomorphism of left modules maps the zero vector to the zero "
    "vector.  Compare ~ ghmid .",
    hyps=[("y", "|- Y = ( 0g ` S )"), ("z", "|- .0. = ( 0g ` T )")],
    concl=f"|- ( {LH} -> {fx('Y')} = .0. )",
    steps=[
        GSTEP,
        ("i", "ghmid", "y z", f"|- ( {GH} -> {fx('Y')} = .0. )"),
        ("qed", "syl", "g i"),
    ],
)

A3 = f"( {LH} /\\ X e. B /\\ Y e. B )"
lmhmadd = dict(
    label="lmhmadd", lean="LinearMap.map__add", module=LDEFS,
    text="A homomorphism of left modules maps a sum of vectors to the sum "
    "of their images.  Compare ~ ghmlin .",
    hyps=[("b", "|- B = ( Base ` S )"), ("a", "|- .+ = ( +g ` S )"),
          ("p", "|- .+^ = ( +g ` T )")],
    concl=f"|- ( {A3} -> {fx('( X .+ Y )')} = "
    f"( {fx('X')} .+^ {fx('Y')} ) )",
    steps=[
        GSTEP,
        ("i", "ghmlin", "b a p",
         f"|- ( ( {GH} /\\ X e. B /\\ Y e. B ) -> {fx('( X .+ Y )')} = "
         f"( {fx('X')} .+^ {fx('Y')} ) )"),
        ("qed", "syl3an1", "g i"),
    ],
)

lmhmneg = dict(
    label="lmhmneg", lean="LinearMap.map__neg", module=LDEFS,
    text="A homomorphism of left modules maps the negative of a vector to "
    "the negative of its image.  Compare ~ ghminv .",
    hyps=[("b", "|- B = ( Base ` S )"), ("m", "|- M = ( invg ` S )"),
          ("n", "|- N = ( invg ` T )")],
    concl=f"|- ( ( {LH} /\\ X e. B ) -> {fx('( M ` X )')} = "
    f"( N ` {fx('X')} ) )",
    steps=[
        GSTEP,
        ("i", "ghminv", "b m n",
         f"|- ( ( {GH} /\\ X e. B ) -> {fx('( M ` X )')} = "
         f"( N ` {fx('X')} ) )"),
        ("qed", "sylan", "g i"),
    ],
)

lmhmsub = dict(
    label="lmhmsub", lean="LinearMap.map__sub", module=LDEFS,
    text="A homomorphism of left modules maps a difference of vectors to "
    "the difference of their images.  Compare ~ ghmsub .",
    hyps=[("b", "|- B = ( Base ` S )"), ("m", "|- .- = ( -g ` S )"),
          ("n", "|- N = ( -g ` T )")],
    concl=f"|- ( {A3} -> {fx('( X .- Y )')} = "
    f"( {fx('X')} N {fx('Y')} ) )",
    steps=[
        GSTEP,
        ("i", "ghmsub", "b m n",
         f"|- ( ( {GH} /\\ X e. B /\\ Y e. B ) -> {fx('( X .- Y )')} = "
         f"( {fx('X')} N {fx('Y')} ) )"),
        ("qed", "syl3an1", "g i"),
    ],
)

F1 = f"( {LH} /\\ F : B -1-1-> C /\\ X e. B )"
lmhmf1eq0 = dict(
    label="lmhmf1eq0", lean="LinearMap.map__eq__zero__iff", module=LDEFS,
    text="An injective homomorphism of left modules maps exactly the zero "
    "vector to zero.  Compare ~ f1ghm0to0 .",
    hyps=[("b", "|- B = ( Base ` S )"), ("c", "|- C = ( Base ` T )"),
          ("y", "|- Y = ( 0g ` S )"), ("z", "|- .0. = ( 0g ` T )")],
    concl=f"|- ( {F1} -> ( {fx('X')} = .0. <-> X = Y ) )",
    steps=[
        GSTEP,
        ("i", "f1ghm0to0", "b c y z",
         f"|- ( ( {GH} /\\ F : B -1-1-> C /\\ X e. B ) -> "
         f"( {fx('X')} = .0. <-> X = Y ) )"),
        ("qed", "syl3an1", "g i"),
    ],
)

ALL = [lmhm0, lmhmadd, lmhmneg, lmhmsub, lmhmf1eq0]
