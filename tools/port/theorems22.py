"""Twenty-second batch: identity tests in groups and monoids."""
from theorems20 import (
    GBASIC, HB, HP, HN, HZ, HM, G3, START3, inv, add, sub,
)
from theorems21 import thm, IN

XY, YX = add("X", "Y"), add("Y", "X")
RC = ("rc", "grpidrcan", "b p z", f"|- ( {G3} -> ( {XY} = X <-> Y = .0. ) )")
LC = ("lc", "grpidlcan", "b p z", f"|- ( {G3} -> ( {YX} = X <-> Y = .0. ) )")


def ident(label, lean, text, base, s, reverse, negate):
    """Builds a test for a summand being the identity."""
    eq = f"X = {s}" if reverse else f"{s} = X"
    ne = f"X =/= {s}" if reverse else f"{s} =/= X"
    steps = [base]
    last = base[0]
    if reverse:
        steps += [
            ("ec", "eqcom", "", f"|- ( X = {s} <-> {s} = X )"),
            ("r", "bitrid", f"ec {last}"),
        ]
        last = "r"
    if negate:
        steps.append(("n", "necon3bid", last))
    target = (ne if negate else eq)
    tail = "Y =/= .0." if negate else "Y = .0."
    return thm(label, lean, text, "bpz", G3, f"( {target} <-> {tail} )",
               steps)


grpeqaddid = ident(
    "grpeqaddid", "left__eq__mul",
    "A group element equals its sum with another element on the right "
    "iff the other element is the identity.",
    RC, XY, True, False)
grpaddneid = ident(
    "grpaddneid", "mul__ne__left",
    "The sum of a group element with another element on the right "
    "differs from it iff the other element is not the identity.",
    RC, XY, False, True)
grpneaddid = ident(
    "grpneaddid", "left__ne__mul",
    "A group element differs from its sum with another element on the "
    "right iff the other element is not the identity.",
    RC, XY, True, True)
grpeqaddid2 = ident(
    "grpeqaddid2", "right__eq__mul",
    "A group element equals its sum with another element on the left "
    "iff the other element is the identity.",
    LC, YX, True, False)
grpaddneid2 = ident(
    "grpaddneid2", "mul__ne__right",
    "The sum of a group element with another element on the left "
    "differs from it iff the other element is not the identity.",
    LC, YX, False, True)
grpneaddid2 = ident(
    "grpneaddid2", "right__ne__mul",
    "A group element differs from its sum with another element on the "
    "left iff the other element is not the identity.",
    LC, YX, True, True)

grpsubne0 = thm(
    "grpsubne0", "div__ne__one",
    "A group difference is not the identity iff its two elements are "
    "different.",
    "bzm", G3, f"( {sub('X', 'Y')} =/= .0. <-> X =/= Y )",
    [
        ("e", "grpsubeq0", "b z m",
         f"|- ( {G3} -> ( {sub('X', 'Y')} = .0. <-> X = Y ) )"),
        ("qed", "necon3bid", "e"),
    ],
)

grpaddeq0inv = thm(
    "grpaddeq0inv", "mul__eq__one__iff__eq__inv",
    "The sum of two group elements is the identity iff the first is "
    "the inverse of the second.",
    "bpzn", G3, f"( {XY} = .0. <-> X = {inv('Y')} )",
    [
        ("ai", "grpinvid2", "b p z n", "|- ( ( G e. Grp /\\ Y e. B /\\ "
         f"X e. B ) -> ( {inv('Y')} = X <-> {XY} = .0. ) )"),
        ("a", "3com23", "ai"),
        ("c", "bicomd", "a"),
        ("ec", "eqcom", "", f"|- ( {inv('Y')} = X <-> X = {inv('Y')} )"),
        ("qed", "bitrdi", "c ec"),
    ],
)

grpaddeq0inv2 = thm(
    "grpaddeq0inv2", "mul__eq__one__iff__eq__inv'",
    "The sum of two group elements is the identity iff the second is "
    "the inverse of the first.",
    "bpzn", G3, f"( {XY} = .0. <-> Y = {inv('X')} )",
    [
        ("a", "grpinvid1", "b p z n",
         f"|- ( {G3} -> ( {inv('X')} = Y <-> {XY} = .0. ) )"),
        ("c", "bicomd", "a"),
        ("ec", "eqcom", "", f"|- ( {inv('X')} = Y <-> Y = {inv('X')} )"),
        ("qed", "bitrdi", "c ec"),
    ],
)

G4 = "( G e. Grp /\\ ( X e. B /\\ Y e. B ) /\\ ( Z e. B /\\ W e. B ) )"
XMY, ZMW = sub("X", "Y"), sub("Z", "W")
YMX, WMZ = sub("Y", "X"), sub("W", "Z")
grpsubeqsubcom = dict(
    label="grpsubeqsubcom", lean="div__eq__div__iff__comm", module=GBASIC,
    text="Two group differences are equal iff the differences taken in "
    "the opposite order are equal.",
    hyps=[("b", HB), ("m", HM)],
    concl=f"|- ( {G4} -> ( {XMY} = {ZMW} <-> {YMX} = {WMZ} ) )",
    steps=[
        ("en", "eqid", "", f"|- {IN} = {IN}"),
        ("g", "simp1", "", f"|- ( {G4} -> G e. Grp )"),
        ("x", "simp2l", "", f"|- ( {G4} -> X e. B )"),
        ("y", "simp2r", "", f"|- ( {G4} -> Y e. B )"),
        ("z", "simp3l", "", f"|- ( {G4} -> Z e. B )"),
        ("w", "simp3r", "", f"|- ( {G4} -> W e. B )"),
        ("c1i", "grpsubcl", "b m", "|- ( ( G e. Grp /\\ X e. B /\\ Y e. B ) "
         f"-> {XMY} e. B )"),
        ("c1", "syl3anc", "g x y c1i"),
        ("c2i", "grpsubcl", "b m", "|- ( ( G e. Grp /\\ Z e. B /\\ W e. B ) "
         f"-> {ZMW} e. B )"),
        ("c2", "syl3anc", "g z w c2i"),
        ("i", "grpinv11", "b en g c1 c2"),
        ("s1i", "grpinvsub", "b m en", "|- ( ( G e. Grp /\\ X e. B /\\ "
         f"Y e. B ) -> ( {IN} ` {XMY} ) = {YMX} )"),
        ("s1", "syl3anc", "g x y s1i"),
        ("s2i", "grpinvsub", "b m en", "|- ( ( G e. Grp /\\ Z e. B /\\ "
         f"W e. B ) -> ( {IN} ` {ZMW} ) = {WMZ} )"),
        ("s2", "syl3anc", "g z w s2i"),
        ("e", "eqeq12d", "s1 s2"),
        ("qed", "bitr3d", "i e"),
    ],
)

PX = "( ph /\\ X = .0. )"
PY = "( ph /\\ Y = .0. )"
mndeq0addd = dict(
    label="mndeq0addd", lean="eq__one__iff__eq__one__of__mul__eq__one",
    module=GBASIC,
    text="If the sum of two elements of a monoid is the identity, one "
    "of them is the identity iff the other is (deduction form).",
    hyps=[
        ("b", HB), ("p", HP), ("z", HZ),
        ("1", "|- ( ph -> G e. Mnd )"),
        ("2", "|- ( ph -> X e. B )"),
        ("3", "|- ( ph -> Y e. B )"),
        ("4", f"|- ( ph -> {XY} = .0. )"),
    ],
    concl="|- ( ph -> ( X = .0. <-> Y = .0. ) )",
    steps=[
        ("li", "mndlid", "b p z",
         f"|- ( ( G e. Mnd /\\ Y e. B ) -> {add('.0.', 'Y')} = Y )"),
        ("l", "syl2anc", "1 3 li"),
        ("la", "adantr", "l", f"|- ( {PX} -> {add('.0.', 'Y')} = Y )"),
        ("fs", "simpr", "", f"|- ( {PX} -> X = .0. )"),
        ("fo", "oveq1d", "fs", f"|- ( {PX} -> {XY} = {add('.0.', 'Y')} )"),
        ("fh", "adantr", "4", f"|- ( {PX} -> {XY} = .0. )"),
        ("f1", "eqtr3d", "fo fh"),
        ("f2", "eqtr3d", "la f1"),
        ("f", "ex", "f2"),
        ("ri", "mndrid", "b p z",
         f"|- ( ( G e. Mnd /\\ X e. B ) -> {add('X', '.0.')} = X )"),
        ("r", "syl2anc", "1 2 ri"),
        ("ra", "adantr", "r", f"|- ( {PY} -> {add('X', '.0.')} = X )"),
        ("rs", "simpr", "", f"|- ( {PY} -> Y = .0. )"),
        ("ro", "oveq2d", "rs", f"|- ( {PY} -> {XY} = {add('X', '.0.')} )"),
        ("rh", "adantr", "4", f"|- ( {PY} -> {XY} = .0. )"),
        ("r1", "eqtr3d", "ro rh"),
        ("r2", "eqtr3d", "ra r1"),
        ("rv", "ex", "r2"),
        ("qed", "impbid", "f rv"),
    ],
)

ALL = [
    grpeqaddid, grpaddneid, grpneaddid, grpeqaddid2, grpaddneid2,
    grpneaddid2, grpsubne0, grpaddeq0inv, grpaddeq0inv2, grpsubeqsubcom,
    mndeq0addd,
]
