"""Duals of bound characterizations in complete lattices."""
AUTHOR = "opus"
BND = "Mathlib.Order.Bounds.Basic"
BOB = "Mathlib.Order.BoundedOrder.Basic"
NAMES = {
    "b": "|- B = ( Base ` K )",
    "l": "|- .<_ = ( le ` K )",
    "g": "|- G = ( glb ` K )",
    "z": "|- .0. = ( 0. ` K )",
}


def thm(label, lean, module, text, hyps, ante, concl, steps, dv=None):
    """Packs one closed order theorem."""
    d = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        d["dvlines"] = dv
    return d


def dvs(bound, others):
    """Returns distinct variable lines for bound variables."""
    lines = [f"$d {' '.join(bound)} $."] if len(bound) > 1 else []
    return lines + [f"$d {' '.join(bound)} {v} $." for v in others]


GS = "( G ` S )"
A5 = "( K e. CLat /\\ S C_ B /\\ X e. B )"


def r5(w):
    """Returns the lower bound characterization of an element."""
    return f"A. z e. B ( z .<_ {w} <-> A. y e. S z .<_ y )"


E5 = f"( {A5} /\\ {r5('X')} )"
clatglbeqb = thm(
    "clatglbeqb", "isGLB__iff__le__iff", BND,
    "An element is the infimum of a set iff the elements below it are "
    "exactly the lower bounds of the set.  Mathlib states this with the "
    "predicate IsGLB.  This is the dual of ~ clatlubeqb .",
    "blg", A5, f"( X = {GS} <-> {r5('X')} )",
    [
        ("f1", "clatleglb", "b l g", f"|- ( ( K e. CLat /\\ z e. B /\\ "
         f"S C_ B ) -> ( z .<_ {GS} <-> A. y e. S z .<_ y ) )"),
        ("fk", "simpl1", "", f"|- ( ( {A5} /\\ z e. B ) -> K e. CLat )"),
        ("fs", "simpl2", "", f"|- ( ( {A5} /\\ z e. B ) -> S C_ B )"),
        ("fz", "simpr", "", f"|- ( ( {A5} /\\ z e. B ) -> z e. B )"),
        ("f2", "syl3anc", "fk fz fs f1"),
        ("f3", "ralrimiva", "f2"),
        ("f4", "breq2", "", f"|- ( X = {GS} -> ( z .<_ X <-> "
         f"z .<_ {GS} ) )"),
        ("f5", "bibi1d", "f4", f"|- ( X = {GS} -> ( ( z .<_ X <-> "
         f"A. y e. S z .<_ y ) <-> ( z .<_ {GS} <-> A. y e. S z .<_ y ) ) )"),
        ("f6", "ralbidv", "f5", f"|- ( X = {GS} -> ( {r5('X')} <-> "
         f"{r5(GS)} ) )"),
        ("a", "syl5ibrcom", "f3 f6"),
        ("ek", "simpl1", "", f"|- ( {E5} -> K e. CLat )"),
        ("es", "simpl2", "", f"|- ( {E5} -> S C_ B )"),
        ("xb", "simpl3", "", f"|- ( {E5} -> X e. B )"),
        ("er", "simpr", "", f"|- ( {E5} -> {r5('X')} )"),
        ("gs0", "clatglbcl", "b g", f"|- ( ( K e. CLat /\\ S C_ B ) -> "
         f"{GS} e. B )"),
        ("gs", "syl2anc", "ek es gs0"),
        ("h1", "breq1", "", f"|- ( z = {GS} -> ( z .<_ X <-> {GS} .<_ X ) )"),
        ("h2", "breq1", "", f"|- ( z = {GS} -> ( z .<_ y <-> "
         f"{GS} .<_ y ) )"),
        ("h3", "ralbidv", "h2", f"|- ( z = {GS} -> ( A. y e. S z .<_ y <-> "
         f"A. y e. S {GS} .<_ y ) )"),
        ("h4", "bibi12d", "h1 h3"),
        ("h5", "rspcv", "h4", f"|- ( {GS} e. B -> ( {r5('X')} -> "
         f"( {GS} .<_ X <-> A. y e. S {GS} .<_ y ) ) )"),
        ("h6", "sylc", "gs er h5"),
        ("u0", "clatglble", "b l g", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"v e. S ) -> {GS} .<_ v )"),
        ("uk", "adantr", "ek", f"|- ( ( {E5} /\\ v e. S ) -> K e. CLat )"),
        ("us2", "adantr", "es", f"|- ( ( {E5} /\\ v e. S ) -> S C_ B )"),
        ("uy", "simpr", "", f"|- ( ( {E5} /\\ v e. S ) -> v e. S )"),
        ("u1", "syl3anc", "uk us2 uy u0"),
        ("u1b", "ralrimiva", "u1"),
        ("cv0", "breq2", "", f"|- ( v = y -> ( {GS} .<_ v <-> "
         f"{GS} .<_ y ) )"),
        ("cv", "cbvralvw", "cv0", f"|- ( A. v e. S {GS} .<_ v <-> "
         f"A. y e. S {GS} .<_ y )"),
        ("u2", "sylib", "u1b cv"),
        ("le1", "mpbird", "u2 h6"),
        ("g1", "breq1", "", "|- ( z = X -> ( z .<_ X <-> X .<_ X ) )"),
        ("g2", "breq1", "", "|- ( z = X -> ( z .<_ y <-> X .<_ y ) )"),
        ("g3", "ralbidv", "g2", "|- ( z = X -> ( A. y e. S z .<_ y <-> "
         "A. y e. S X .<_ y ) )"),
        ("g4", "bibi12d", "g1 g3"),
        ("g5", "rspcv", "g4", f"|- ( X e. B -> ( {r5('X')} -> "
         "( X .<_ X <-> A. y e. S X .<_ y ) ) )"),
        ("g6", "sylc", "xb er g5"),
        ("kp0", "clatpos", "", "|- ( K e. CLat -> K e. Poset )"),
        ("kp", "syl", "ek kp0"),
        ("xr0", "posref", "b l", "|- ( ( K e. Poset /\\ X e. B ) -> "
         "X .<_ X )"),
        ("xr", "syl2anc", "kp xb xr0"),
        ("g7", "mpbid", "xr g6"),
        ("lg0", "clatleglb", "b l g", f"|- ( ( K e. CLat /\\ X e. B /\\ "
         f"S C_ B ) -> ( X .<_ {GS} <-> A. y e. S X .<_ y ) )"),
        ("lg", "syl3anc", "ek xb es lg0"),
        ("le2", "mpbird", "g7 lg"),
        ("an0", "posasymb", "b l", f"|- ( ( K e. Poset /\\ X e. B /\\ "
         f"{GS} e. B ) -> ( ( X .<_ {GS} /\\ {GS} .<_ X ) <-> X = {GS} ) )"),
        ("an", "syl3anc", "kp xb gs an0"),
        ("an2", "jca", "le2 le1"),
        ("eq", "mpbid", "an2 an"),
        ("b", "ex", "eq"),
        ("qed", "impbid", "a b"),
    ],
    dv=dvs(["v", "y", "z"], ["B", "K", "S", "G", "X", ".<_"]),
)

A9 = "( K e. CLat /\\ X e. B )"
A9Y = f"( {A9} /\\ y e. B )"
ZERO = [
    ("a1", "clat0cl", "b z", "|- ( K e. CLat -> .0. e. B )"),
    ("a2", "adantr", "a1", f"|- ( {A9} -> .0. e. B )"),
    ("bk", "simpll", "", f"|- ( {A9Y} -> K e. CLat )"),
    ("by", "simpr", "", f"|- ( {A9Y} -> y e. B )"),
    ("b1", "clat0le", "b l z", "|- ( ( K e. CLat /\\ y e. B ) -> "
     ".0. .<_ y )"),
    ("b2", "syl2anc", "bk by b1"),
    ("a6", "clat0le", "b l z", f"|- ( {A9} -> .0. .<_ X )"),
    ("a7", "clatle0", "b l z", f"|- ( {A9} -> ( X .<_ .0. <-> X = .0. ) )"),
]
clat0eqb = thm(
    "clat0eqb", "isBot__iff__eq__bot", BOB,
    "An element of a complete lattice is less than or equal to every "
    "element iff it is the least element.  Mathlib writes the left side "
    "as IsBot.  This is the dual of ~ clat1eqb .",
    "blz", A9, "( A. y e. B X .<_ y <-> X = .0. )",
    ZERO + [
        ("a3", "breq2", "", "|- ( y = .0. -> ( X .<_ y <-> X .<_ .0. ) )"),
        ("a4", "rspcv", "a3", "|- ( .0. e. B -> ( A. y e. B X .<_ y -> "
         "X .<_ .0. ) )"),
        ("a5", "syl", "a2 a4"),
        ("a", "sylibd", "a5 a7"),
        ("b3", "ralrimiva", "b2"),
        ("b4", "breq1", "", "|- ( X = .0. -> ( X .<_ y <-> .0. .<_ y ) )"),
        ("b5", "ralbidv", "b4", "|- ( X = .0. -> ( A. y e. B X .<_ y <-> "
         "A. y e. B .0. .<_ y ) )"),
        ("b", "syl5ibrcom", "b3 b5"),
        ("qed", "impbid", "a b"),
    ],
    dv=dvs(["y"], ["B", "K", "X", ".<_", ".0."]),
)

clatmin0b = thm(
    "clatmin0b", "isMin__iff__eq__bot", BOB,
    "An element of a complete lattice has no element strictly below it iff "
    "it is the least element.  Mathlib writes the left side as IsMin.  "
    "This is the dual of ~ clatmax1b .",
    "blz", A9, "( A. y e. B ( y .<_ X -> X .<_ y ) <-> X = .0. )",
    ZERO + [
        ("a3", "breq1", "", "|- ( y = .0. -> ( y .<_ X <-> .0. .<_ X ) )"),
        ("a3b", "breq2", "", "|- ( y = .0. -> ( X .<_ y <-> X .<_ .0. ) )"),
        ("a3c", "imbi12d", "a3 a3b"),
        ("a4", "rspcv", "a3c", "|- ( .0. e. B -> ( A. y e. B ( y .<_ X -> "
         "X .<_ y ) -> ( .0. .<_ X -> X .<_ .0. ) ) )"),
        ("a5", "syl", "a2 a4"),
        ("a8", "mpid", "a6 a5"),
        ("a", "sylibd", "a8 a7"),
        ("b2a", "a1d", "b2", f"|- ( {A9Y} -> ( y .<_ .0. -> .0. .<_ y ) )"),
        ("b3", "ralrimiva", "b2a"),
        ("b4", "breq2", "", "|- ( X = .0. -> ( y .<_ X <-> y .<_ .0. ) )"),
        ("b4b", "breq1", "", "|- ( X = .0. -> ( X .<_ y <-> .0. .<_ y ) )"),
        ("b4c", "imbi12d", "b4 b4b"),
        ("b5", "ralbidv", "b4c", "|- ( X = .0. -> ( A. y e. B ( y .<_ X -> "
         "X .<_ y ) <-> A. y e. B ( y .<_ .0. -> .0. .<_ y ) ) )"),
        ("b", "syl5ibrcom", "b3 b5"),
        ("qed", "impbid", "a b"),
    ],
    dv=dvs(["y"], ["B", "K", "X", ".<_", ".0."]),
)

ALL = [clatglbeqb, clat0eqb, clatmin0b]
