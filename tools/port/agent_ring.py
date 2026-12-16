"""Ring identities for negation, subtraction and unity, from Mathlib."""
AUTHOR = "opus"
RDEFS = "Mathlib.Algebra.Ring.Defs"
RCOMM = "Mathlib.Algebra.Ring.Commute"
HYPS = {
    "b": "|- B = ( Base ` R )",
    "p": "|- .+ = ( +g ` R )",
    "t": "|- .x. = ( .r ` R )",
    "m": "|- .- = ( -g ` R )",
    "u": "|- .1. = ( 1r ` R )",
    "n": "|- N = ( invg ` R )",
    "r": "|- ( ph -> R e. Ring )",
    "x": "|- ( ph -> X e. B )",
    "y": "|- ( ph -> Y e. B )",
    "z": "|- ( ph -> Z e. B )",
    "c": "|- ( ph -> ( X .x. Y ) = ( Y .x. X ) )",
}


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one ring theorem in deduction form."""
    return dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(h, HYPS[h]) for h in hyps],
        concl=f"|- ( ph -> {concl} )", steps=steps,
    )


ONE = [("one", "ringidcld", "b u r")]

ringmnegcom = thm(
    "ringmnegcom", "neg__mul__comm", RDEFS,
    "Negation can be moved between the factors of a product in a ring.  "
    "Compare ~ ringmneg1 and ~ ringmneg2 .",
    "btnrxy", "( ( N ` X ) .x. Y ) = ( X .x. ( N ` Y ) )",
    [
        ("a", "ringmneg1", "b t n r x y"),
        ("b2", "ringmneg2", "b t n r x y"),
        ("qed", "eqtr4d", "a b2"),
    ],
)

ringadd1mul = thm(
    "ringadd1mul", "add__one__mul", RDEFS,
    "Right distributivity with the unity of a ring as second summand.",
    "bpturxy", "( ( X .+ .1. ) .x. Y ) = ( ( X .x. Y ) .+ Y )",
    ONE + [
        ("d", "ringdird", "b p t r x one y"),
        ("l", "ringlidmd", "b t u r y"),
        ("o", "oveq2d", "l",
         "|- ( ph -> ( ( X .x. Y ) .+ ( .1. .x. Y ) ) = "
         "( ( X .x. Y ) .+ Y ) )"),
        ("qed", "eqtrd", "d o"),
    ],
)

ringmuladd1 = thm(
    "ringmuladd1", "mul__add__one", RDEFS,
    "Left distributivity with the unity of a ring as second summand.",
    "bpturxy", "( X .x. ( Y .+ .1. ) ) = ( ( X .x. Y ) .+ X )",
    ONE + [
        ("d", "ringdid", "b p t r x y one"),
        ("l", "ringridmd", "b t u r x"),
        ("o", "oveq2d", "l",
         "|- ( ph -> ( ( X .x. Y ) .+ ( X .x. .1. ) ) = "
         "( ( X .x. Y ) .+ X ) )"),
        ("qed", "eqtrd", "d o"),
    ],
)

ring1addmul = thm(
    "ring1addmul", "one__add__mul", RDEFS,
    "Right distributivity with the unity of a ring as first summand.",
    "bpturxy", "( ( .1. .+ X ) .x. Y ) = ( Y .+ ( X .x. Y ) )",
    ONE + [
        ("d", "ringdird", "b p t r one x y"),
        ("l", "ringlidmd", "b t u r y"),
        ("o", "oveq1d", "l",
         "|- ( ph -> ( ( .1. .x. Y ) .+ ( X .x. Y ) ) = "
         "( Y .+ ( X .x. Y ) ) )"),
        ("qed", "eqtrd", "d o"),
    ],
)

ringmul1add = thm(
    "ringmul1add", "mul__one__add", RDEFS,
    "Left distributivity with the unity of a ring as first summand.",
    "bpturxy", "( X .x. ( .1. .+ Y ) ) = ( X .+ ( X .x. Y ) )",
    ONE + [
        ("d", "ringdid", "b p t r x one y"),
        ("l", "ringridmd", "b t u r x"),
        ("o", "oveq1d", "l",
         "|- ( ph -> ( ( X .x. .1. ) .+ ( X .x. Y ) ) = "
         "( X .+ ( X .x. Y ) ) )"),
        ("qed", "eqtrd", "d o"),
    ],
)

ringsub1mul = thm(
    "ringsub1mul", "sub__one__mul", RDEFS,
    "Multiplication distributes over subtracting the unity of a ring, "
    "on the right.  Special case of ~ ringsubdir .",
    "btmurxy", "( ( X .- .1. ) .x. Y ) = ( ( X .x. Y ) .- Y )",
    ONE + [
        ("d", "ringsubdir", "b t m r x one y"),
        ("l", "ringlidmd", "b t u r y"),
        ("o", "oveq2d", "l",
         "|- ( ph -> ( ( X .x. Y ) .- ( .1. .x. Y ) ) = "
         "( ( X .x. Y ) .- Y ) )"),
        ("qed", "eqtrd", "d o"),
    ],
)

ringmulsub1 = thm(
    "ringmulsub1", "mul__sub__one", RDEFS,
    "Multiplication distributes over subtracting the unity of a ring, "
    "on the left.  Special case of ~ ringsubdi .",
    "btmurxy", "( X .x. ( Y .- .1. ) ) = ( ( X .x. Y ) .- X )",
    ONE + [
        ("d", "ringsubdi", "b t m r x y one"),
        ("l", "ringridmd", "b t u r x"),
        ("o", "oveq2d", "l",
         "|- ( ph -> ( ( X .x. Y ) .- ( X .x. .1. ) ) = "
         "( ( X .x. Y ) .- X ) )"),
        ("qed", "eqtrd", "d o"),
    ],
)

ring1submul = thm(
    "ring1submul", "one__sub__mul", RDEFS,
    "Multiplication distributes over subtraction from the unity of a "
    "ring, on the right.  Special case of ~ ringsubdir .",
    "btmurxy", "( ( .1. .- X ) .x. Y ) = ( Y .- ( X .x. Y ) )",
    ONE + [
        ("d", "ringsubdir", "b t m r one x y"),
        ("l", "ringlidmd", "b t u r y"),
        ("o", "oveq1d", "l",
         "|- ( ph -> ( ( .1. .x. Y ) .- ( X .x. Y ) ) = "
         "( Y .- ( X .x. Y ) ) )"),
        ("qed", "eqtrd", "d o"),
    ],
)

ringmul1sub = thm(
    "ringmul1sub", "mul__one__sub", RDEFS,
    "Multiplication distributes over subtraction from the unity of a "
    "ring, on the left.  Special case of ~ ringsubdi .",
    "btmurxy", "( X .x. ( .1. .- Y ) ) = ( X .- ( X .x. Y ) )",
    ONE + [
        ("d", "ringsubdi", "b t m r x one y"),
        ("l", "ringridmd", "b t u r x"),
        ("o", "oveq1d", "l",
         "|- ( ph -> ( ( X .x. .1. ) .- ( X .x. Y ) ) = "
         "( X .- ( X .x. Y ) ) )"),
        ("qed", "eqtrd", "d o"),
    ],
)

ringmul1submul = thm(
    "ringmul1submul", "mul__one__sub__mul", RDEFS,
    "Expansion of a product of three ring elements whose middle factor "
    "is a difference from the unity.",
    "btmurxyz",
    "( ( X .x. ( .1. .- Y ) ) .x. Z ) = "
    "( ( X .x. Z ) .- ( ( X .x. Y ) .x. Z ) )",
    [
        ("a", "ringmul1sub", "b t m u r x y"),
        ("o", "oveq1d", "a",
         "|- ( ph -> ( ( X .x. ( .1. .- Y ) ) .x. Z ) = "
         "( ( X .- ( X .x. Y ) ) .x. Z ) )"),
        ("xy", "ringcld", "b t r x y"),
        ("d", "ringsubdir", "b t m r x xy z"),
        ("qed", "eqtrd", "o d"),
    ],
)

XX = "( X .x. X )"
XY = "( X .x. Y )"
YX = "( Y .x. X )"
YY = "( Y .x. Y )"
NPN = [
    ("g", "ringgrpd", "r"),
    ("xx", "ringcld", "b t r x x"),
    ("xy", "ringcld", "b t r x y"),
    ("yy", "ringcld", "b t r y y"),
    ("ni", "grpnpncan", "b p m",
     f"|- ( ( R e. Grp /\\ ( {XX} e. B /\\ {XY} e. B /\\ {YY} e. B ) ) "
     f"-> ( ( {XX} .- {XY} ) .+ ( {XY} .- {YY} ) ) = ( {XX} .- {YY} ) )"),
    ("n", "syl13anc", "g xx xy yy ni"),
    ("cc", "eqcomd", "c"),
]

ringsqsubcom = thm(
    "ringsqsubcom", "Commute.mul__self__sub__mul__self__eq", RCOMM,
    "Difference of two squares of commuting elements of a ring, written "
    "with the sum first.  See ~ cringsqsub for commutative rings.",
    "bptmrxyc", f"( {XX} .- {YY} ) = ( ( X .+ Y ) .x. ( X .- Y ) )",
    NPN + [
        ("xmy", "grpsubcld", "b m g x y"),
        ("d", "ringdird", "b p t r x y xmy"),
        ("s1", "ringsubdi", "b t m r x x y"),
        ("s2", "ringsubdi", "b t m r y x y"),
        ("o2", "oveq1d", "cc",
         f"|- ( ph -> ( {YX} .- {YY} ) = ( {XY} .- {YY} ) )"),
        ("s3", "eqtrd", "s2 o2"),
        ("o", "oveq12d", "s1 s3",
         "|- ( ph -> ( ( X .x. ( X .- Y ) ) .+ ( Y .x. ( X .- Y ) ) ) = "
         f"( ( {XX} .- {XY} ) .+ ( {XY} .- {YY} ) ) )"),
        ("e", "3eqtrd", "d o n"),
        ("qed", "eqcomd", "e"),
    ],
)

ringsqsubcom2 = thm(
    "ringsqsubcom2", "Commute.mul__self__sub__mul__self__eq'", RCOMM,
    "Difference of two squares of commuting elements of a ring, written "
    "with the difference first.  Compare ~ ringsqsubcom .",
    "bptmrxyc", f"( {XX} .- {YY} ) = ( ( X .- Y ) .x. ( X .+ Y ) )",
    NPN + [
        ("xmy", "grpsubcld", "b m g x y"),
        ("d", "ringdid", "b p t r xmy x y"),
        ("s1", "ringsubdir", "b t m r x y x"),
        ("o1", "oveq2d", "cc",
         f"|- ( ph -> ( {XX} .- {YX} ) = ( {XX} .- {XY} ) )"),
        ("s3", "eqtrd", "s1 o1"),
        ("s2", "ringsubdir", "b t m r x y y"),
        ("o", "oveq12d", "s3 s2",
         "|- ( ph -> ( ( ( X .- Y ) .x. X ) .+ ( ( X .- Y ) .x. Y ) ) = "
         f"( ( {XX} .- {XY} ) .+ ( {XY} .- {YY} ) ) )"),
        ("e", "3eqtrd", "d o n"),
        ("qed", "eqcomd", "e"),
    ],
)

cringsqsub = dict(
    label="cringsqsub", lean="mul__self__sub__mul__self", module=RCOMM,
    text="Difference of two squares in a commutative ring.  Special case "
    "of ~ ringsqsubcom .",
    hyps=[(h, HYPS[h]) for h in "bptm"] + [
        ("r", "|- ( ph -> R e. CRing )"), ("x", HYPS["x"]),
        ("y", HYPS["y"]),
    ],
    concl=f"|- ( ph -> ( {XX} .- {YY} ) = "
    "( ( X .+ Y ) .x. ( X .- Y ) ) )",
    steps=[
        ("rr", "crngringd", "r"),
        ("c", "crngcomd", "b t r x y"),
        ("qed", "ringsqsubcom", "b p t m rr x y c"),
    ],
)

ringsqsub1 = thm(
    "ringsqsub1", "mul__self__sub__one", RCOMM,
    "A square minus the unity of a ring factors as a product.",
    "bptmurx",
    "( ( X .x. X ) .- .1. ) = ( ( X .+ .1. ) .x. ( X .- .1. ) )",
    ONE + [
        ("rm", "ringridmd", "b t u r x"),
        ("lm", "ringlidmd", "b t u r x"),
        ("c", "eqtr4d", "rm lm"),
        ("sq", "ringsqsubcom", "b p t m r x one c"),
        ("l1", "ringlidmd", "b t u r one"),
        ("o", "oveq2d", "l1",
         f"|- ( ph -> ( {XX} .- ( .1. .x. .1. ) ) = ( {XX} .- .1. ) )"),
        ("qed", "eqtr3d", "o sq"),
    ],
)

ALL = [
    ringmnegcom, ringadd1mul, ringmuladd1, ring1addmul, ringmul1add,
    ringsub1mul, ringmulsub1, ring1submul, ringmul1sub, ringmul1submul,
    ringsqsubcom, ringsqsubcom2, cringsqsub, ringsqsub1,
]
