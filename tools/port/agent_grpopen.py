"""Open group rows: reciprocal sums, inverse and translation maps."""
from theorems20 import (
    GBASIC, HB, HP, HZ, HM, G3, G2, START3, add, sub, gcl,
)
from theorems21 import IN, thm

AUTHOR = "opus"
EN = ("en", "eqid", "", f"|- {IN} = {IN}")
EP = ("ep", "eqid", "", "|- ( +g ` G ) = ( +g ` G )")


def ninv(a):
    """Returns the group inverse of an expression, written with invg."""
    return f"( {IN} ` {a} )"


def val2(n, a, fact, ante):
    """Returns steps writing an inverse as a subtraction from zero."""
    return [
        (n + "i", "grpinvval2", "b m en z", f"|- ( ( G e. Grp /\\ {a} e. B "
         f") -> {ninv(a)} = {sub('.0.', a)} )"),
        (n, "syl2anc", f"g {fact} {n}i"),
    ]


ZX, ZY = sub(".0.", "X"), sub(".0.", "Y")
grp0subadd = thm(
    "grp0subadd", "one__div__mul__one__div__rev",
    "The sum of the differences from the identity of two group elements "
    "is the difference from the identity of their sum in reverse order.",
    "bpzm", G3, f"{add(ZX, ZY)} = {sub('.0.', add('Y', 'X'))}",
    [EN] + START3 + gcl("yx", "Y", "X", "y", "x") + [
        ("iai", "grpinvadd", "b p en", "|- ( ( G e. Grp /\\ Y e. B /\\ "
         f"X e. B ) -> {ninv(add('Y', 'X'))} = "
         f"{add(ninv('X'), ninv('Y'))} )"),
        ("ia", "syl3anc", "g y x iai"),
    ] + val2("vx", "X", "x", G3) + val2("vy", "Y", "y", G3)
    + val2("vs", add("Y", "X"), "yx", G3) + [
        ("o", "oveq12d", "vx vy", f"|- ( {G3} -> "
         f"{add(ninv('X'), ninv('Y'))} = {add(ZX, ZY)} )"),
        ("e1", "eqtrd", "ia o"),
        ("qed", "eqtr3d", "e1 vs"),
    ],
)

DH = [
    ("1", "|- ( ph -> G e. Grp )"),
    ("2", "|- ( ph -> X e. B )"),
    ("3", "|- ( ph -> Y e. B )"),
    ("4", f"|- ( ph -> {add('X', 'Y')} = .0. )"),
]


def zsub(label, lean, text, lemma, left, other):
    """Builds a solution of a sum equal to the identity."""
    return dict(
        label=label, lean=lean, module=GBASIC, text=text,
        hyps=[("b", HB), ("p", HP), ("z", HZ), ("m", HM)] + DH,
        concl=f"|- ( ph -> {left} = {sub('.0.', other)} )",
        steps=[
            EN,
            ("ai", lemma, "b p z en", f"|- ( {G3} -> ( {add('X', 'Y')} = "
             f".0. <-> {left} = {ninv(other)} ) )"),
            ("a", "syl3anc", "1 2 3 ai"),
            ("s", "mpbid", "4 a"),
            ("vi", "grpinvval2", "b m en z", f"|- ( ( G e. Grp /\\ {other} "
             f"e. B ) -> {ninv(other)} = {sub('.0.', other)} )"),
            ("v", "syl2anc", f"1 {'3' if other == 'Y' else '2'} vi"),
            ("qed", "eqtrd", "s v"),
        ],
    )


grpaddeq0subd = zsub(
    "grpaddeq0subd", "eq__one__div__of__mul__eq__one__left",
    "If the sum of two group elements is the identity, the first is the "
    "difference of the identity and the second (deduction form).",
    "grpaddeq0inv", "X", "Y",
)
grpaddeq0sub2d = zsub(
    "grpaddeq0sub2d", "eq__one__div__of__mul__eq__one__right",
    "If the sum of two group elements is the identity, the second is the "
    "difference of the identity and the first (deduction form).",
    "grpaddeq0inv2", "Y", "X",
)

GG = "G e. Grp"
HN = "|- N = ( invg ` G )"


def invmap(label, lean, text, concl, steps):
    """Packs a closed theorem about the inverse function."""
    return dict(
        label=label, lean=lean, module=GBASIC, text=text,
        hyps=[("b", HB), ("n", HN)],
        concl=f"|- ( {GG} -> {concl} )",
        steps=[
            ("gi", "id", "", f"|- ( {GG} -> {GG} )"),
            ("f", "grpinvf1o", "b n gi"),
        ] + steps,
    )


F1O = "N : B -1-1-onto-> B"
grpinvf1 = invmap(
    "grpinvf1", "inv__injective",
    "The group inverse is a one-to-one function.  Weaker form of "
    "~ grpinvf1o .",
    "N : B -1-1-> B",
    [
        ("c", "f1of1", "", f"|- ( {F1O} -> N : B -1-1-> B )"),
        ("qed", "syl", "f c"),
    ],
)
grpinvfo = invmap(
    "grpinvfo", "inv__surjective",
    "The group inverse is an onto function.  Weaker form of "
    "~ grpinvf1o .",
    "N : B -onto-> B",
    [
        ("c", "f1ofo", "", f"|- ( {F1O} -> N : B -onto-> B )"),
        ("qed", "syl", "f c"),
    ],
)
grpinvco = invmap(
    "grpinvco", "inv__comp__inv",
    "The group inverse composed with itself is the identity function on "
    "the base set.",
    "( N o. N ) = ( _I |` B )",
    [
        ("c", "f1ococnv1", "",
         f"|- ( {F1O} -> ( `' N o. N ) = ( _I |` B ) )"),
        ("s", "syl", "f c"),
        ("cv", "grpinvcnv", "b n", f"|- ( {GG} -> `' N = N )"),
        ("co", "coeq1d", "cv",
         f"|- ( {GG} -> ( `' N o. N ) = ( N o. N ) )"),
        ("qed", "eqtr3d", "co s"),
    ],
)

DVX = [f"$d x {v} $." for v in ("B", "G", ".+", "X")]


def onto(label, lean, text, term, lemma):
    """Builds surjectivity of a translation from its bijectivity."""
    return dict(
        label=label, lean=lean, module=GBASIC, text=text, dvlines=DVX,
        hyps=[("b", HB), ("p", HP),
              ("f", f"|- F = ( x e. B |-> {term} )")],
        concl=f"|- ( {G2} -> F : B -onto-> B )",
        steps=[
            ("a", lemma, "b p f"),
            ("c", "f1ofo", "", "|- ( F : B -1-1-onto-> B -> "
             "F : B -onto-> B )"),
            ("qed", "syl", "a c"),
        ],
    )


grplmulfo = onto(
    "grplmulfo", "mul__left__surjective",
    "Left addition by a group element is an onto function.  Weaker form "
    "of ~ grplmulf1o .",
    add("X", "x"), "grplmulf1o",
)
grpraddfo = onto(
    "grpraddfo", "mul__right__surjective",
    "Right addition by a group element is an onto function.  Weaker form "
    "of ~ grpraddf1o .",
    add("x", "X"), "grpraddf1o",
)

DVXY = [f"$d x y {v} $." for v in ("B", "G", ".-", "X")]
Q = f"( {G2} /\\ ( x e. B /\\ y e. B ) )"
QSTART = [
    ("qg", "simpll", "", f"|- ( {Q} -> G e. Grp )"),
    ("qx", "simplr", "", f"|- ( {Q} -> X e. B )"),
    ("q1", "simprl", "", f"|- ( {Q} -> x e. B )"),
    ("q2", "simprr", "", f"|- ( {Q} -> y e. B )"),
]


def inj(label, lean, text, term, yterm, clsteps, can):
    """Builds injectivity of subtracting a fixed group element."""
    mp = f"( x e. B |-> {term} )"
    return dict(
        label=label, lean=lean, module=GBASIC, text=text, dvlines=DVXY,
        hyps=[("b", HB), ("m", HM), ("f", f"|- F = {mp}")],
        concl=f"|- ( {G2} -> F : B -1-1-> B )",
        steps=clsteps + [
            ("h1", "ex", "c3"),
        ] + QSTART + can + [
            ("h2", "ex", "cs"),
            ("d", "dom2lem", "h1 h2"),
            ("fe", "f1eq1", "", f"|- ( F = {mp} -> ( F : B -1-1-> B <-> "
             f"{mp} : B -1-1-> B ) )"),
            ("fb", "ax-mp", "f fe"),
            ("qed", "sylibr", "d fb"),
        ],
    )


grpsubrf1 = inj(
    "grpsubrf1", "div__left__injective",
    "Subtracting a fixed element from group elements is a one-to-one "
    "function.",
    sub("x", "X"), sub("y", "X"),
    [
        ("c1", "grpsubcl", "b m", "|- ( ( G e. Grp /\\ x e. B /\\ X e. B ) "
         f"-> {sub('x', 'X')} e. B )"),
        ("c2", "3com23", "c1"),
        ("c3", "3expa", "c2"),
    ],
    [
        ("ci", "grpsubrcan", "b m", "|- ( ( G e. Grp /\\ ( x e. B /\\ "
         f"y e. B /\\ X e. B ) ) -> ( {sub('x', 'X')} = {sub('y', 'X')} "
         "<-> x = y ) )"),
        ("cs", "syl13anc", "qg q1 q2 qx ci"),
    ],
)
grpsublf1 = inj(
    "grpsublf1", "div__right__injective",
    "Subtracting group elements from a fixed element is a one-to-one "
    "function.",
    sub("X", "x"), sub("X", "y"),
    [
        ("c1", "grpsubcl", "b m", "|- ( ( G e. Grp /\\ X e. B /\\ x e. B ) "
         f"-> {sub('X', 'x')} e. B )"),
        ("c3", "3expa", "c1"),
    ],
    [
        EP, EN,
        ("ci", "grpsublcan", "b ep en m", "|- ( ( G e. Grp /\\ ( x e. B "
         f"/\\ y e. B /\\ X e. B ) ) -> ( {sub('X', 'x')} = "
         f"{sub('X', 'y')} <-> x = y ) )"),
        ("cs", "syl13anc", "qg q1 q2 qx ci"),
    ],
)

CH = [
    ("1", "|- ( ph -> G e. Grp )"),
    ("2", "|- ( ph -> X e. B )"),
    ("3", "|- ( ph -> Y e. B )"),
    ("4", "|- ( ph -> Z e. B )"),
    ("5", "|- ( ph -> W e. B )"),
    ("6", f"|- ( ph -> {add('X', 'Y')} = {add('Z', 'W')} )"),
]
CSTEPS = [
    ("ri", "grprcan", "b p", "|- ( ( G e. Grp /\\ ( X e. B /\\ Z e. B "
     f"/\\ Y e. B ) ) -> ( {add('X', 'Y')} = {add('Z', 'Y')} <-> "
     "X = Z ) )"),
    ("r", "syl13anc", "1 2 4 3 ri"),
    ("li", "grplcan", "b p", "|- ( ( G e. Grp /\\ ( W e. B /\\ Y e. B "
     f"/\\ Z e. B ) ) -> ( {add('Z', 'W')} = {add('Z', 'Y')} <-> "
     "W = Y ) )"),
    ("l", "syl13anc", "1 5 3 4 li"),
    ("e", "eqeq1d", "6", f"|- ( ph -> ( {add('X', 'Y')} = {add('Z', 'Y')} "
     f"<-> {add('Z', 'W')} = {add('Z', 'Y')} ) )"),
    ("t1", "bitr3d", "r e"),
    ("t2", "bitrd", "t1 l"),
    ("ec", "eqcom", "", "|- ( W = Y <-> Y = W )"),
    ("t3", "bitrdi", "t2 ec"),
]


def cancel(label, lean, text, concl, steps):
    """Packs a cancellation law for equal sums."""
    return dict(
        label=label, lean=lean, module=GBASIC, text=text,
        hyps=[("b", HB), ("p", HP)] + CH,
        concl=f"|- ( ph -> {concl} )", steps=CSTEPS + steps,
    )


grpaddeqeqd = cancel(
    "grpaddeqeqd", "eq__iff__eq__of__mul__eq__mul",
    "If two sums of group elements are equal, their first summands are "
    "equal iff their second summands are (deduction form).  Mathlib "
    "states it for cancellative commutative monoids.",
    "( X = Z <-> Y = W )", [],
)
grpaddeqned = cancel(
    "grpaddeqned", "ne__iff__ne__of__mul__eq__mul",
    "If two sums of group elements are equal, their first summands "
    "differ iff their second summands do (deduction form).  Mathlib "
    "states it for cancellative commutative monoids.",
    "( X =/= Z <-> Y =/= W )", [("t4", "necon3bid", "t3")],
)

ALL = [
    grpaddeqeqd, grpaddeqned, grp0subadd, grpaddeq0subd, grpaddeq0sub2d, grpinvf1, grpinvfo,
    grpinvco, grplmulfo, grpraddfo, grpsubrf1, grpsublf1,
]
