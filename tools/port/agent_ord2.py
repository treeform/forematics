"""Order theory leftovers: lattices, complete lattices and posets."""
AUTHOR = "opus"
LAT = "Mathlib.Order.Lattice"
CLB = "Mathlib.Order.CompleteLattice.Basic"
BND = "Mathlib.Order.Bounds.Basic"
BOB = "Mathlib.Order.BoundedOrder.Basic"
NAMES = {
    "b": "|- B = ( Base ` K )",
    "l": "|- .<_ = ( le ` K )",
    "s": "|- .< = ( lt ` K )",
    "m": "|- ./\\ = ( meet ` K )",
    "u": "|- U = ( lub ` K )",
    "g": "|- G = ( glb ` K )",
    "z": "|- .0. = ( 0. ` K )",
    "t": "|- .1. = ( 1. ` K )",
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


T = "( K e. Lat /\\ X e. B /\\ Y e. B )"
TL = f"( {T} /\\ X .<_ Y )"
TZ = f"( {T} /\\ z e. B )"
latleexm = thm(
    "latleexm", None, None,
    "An element of a lattice is less than or equal to another iff it is "
    "the meet of the other with some element.  This is the dual of "
    "~ latleexj , which Mathlib generates as the dual of le__iff__exists__sup "
    "in Mathlib.Order.Lattice without writing its name in the source.",
    "blm", T, "( X .<_ Y <-> E. z e. B X = ( Y ./\\ z ) )",
    [
        ("f1", "latleeqm2", "b l m",
         f"|- ( {T} -> ( X .<_ Y <-> ( Y ./\\ X ) = X ) )"),
        ("f2", "biimpa", "f1"),
        ("f3", "eqcomd", "f2"),
        ("xb", "simpl2", "", f"|- ( {TL} -> X e. B )"),
        ("o1", "oveq2", "", "|- ( z = X -> ( Y ./\\ z ) = ( Y ./\\ X ) )"),
        ("o2", "eqeq2d", "o1", "|- ( z = X -> ( X = ( Y ./\\ z ) <-> "
         "X = ( Y ./\\ X ) ) )"),
        ("rs", "rspcev", "o2", "|- ( ( X e. B /\\ X = ( Y ./\\ X ) ) -> "
         "E. z e. B X = ( Y ./\\ z ) )"),
        ("f4", "syl2anc", "xb f3 rs"),
        ("f5", "ex", "f4"),
        ("k", "simpl1", "", f"|- ( {TZ} -> K e. Lat )"),
        ("y", "simpl3", "", f"|- ( {TZ} -> Y e. B )"),
        ("zb", "simpr", "", f"|- ( {TZ} -> z e. B )"),
        ("ai", "latmle1", "b l m", "|- ( ( K e. Lat /\\ Y e. B /\\ z e. B ) "
         "-> ( Y ./\\ z ) .<_ Y )"),
        ("a", "syl3anc", "k y zb ai"),
        ("r1", "breq1", "", "|- ( X = ( Y ./\\ z ) -> ( X .<_ Y <-> "
         "( Y ./\\ z ) .<_ Y ) )"),
        ("r2", "biimprcd", "r1"),
        ("r3", "syl", "a r2"),
        ("r4", "rexlimdva", "r3"),
        ("qed", "impbid", "f5 r4"),
    ],
    dv=dvs(["z"], ["B", "K", "X", "Y", ".<_", "./\\"]),
)

CG = "( K e. CLat /\\ S C_ B /\\ T C_ B )"
US = "( U ` S )"
UT = "( U ` T )"
GS = "( G ` S )"
GT = "( G ` T )"


def cof(label, lean, text, hyp, concl, inner, final):
    """Builds a comparison of suprema or infima from a cofinality law."""
    gh = f"( {CG} /\\ {hyp} )"
    c = f"( {gh} /\\ v e. S )"
    d = f"( {c} /\\ w e. T )"
    lub = final == "lub"
    xy, vy, vw = (("x .<_ y", "v .<_ y", "v .<_ w") if lub else
                  ("y .<_ x", "y .<_ v", "w .<_ v"))
    return thm(
        label, lean, CLB if lean else None, text,
        "blu" if lub else "blg", CG, f"( {hyp} -> {concl} )",
        [
            ("g0", "simplll", "", f"|- ( {d} -> {CG} )"),
            ("k", "simp1d", "g0"),
            ("kp0", "clatpos", "", "|- ( K e. CLat -> K e. Poset )"),
            ("kp", "syl", "k kp0"),
            ("sb", "simp2d", "g0"),
            ("tb", "simp3d", "g0"),
            ("xs", "simplr", "", f"|- ( {d} -> v e. S )"),
            ("xb", "sseldd", "sb xs"),
            ("yt", "simpr", "", f"|- ( {d} -> w e. T )"),
            ("yb", "sseldd", "tb yt"),
        ] + inner + [
            ("e1", "rexlimdva", "tr2"),
            ("h", "simplr", "", f"|- ( {c} -> {hyp} )"),
            ("xs2", "simpr", "", f"|- ( {c} -> v e. S )"),
            ("q1", "breq1" if lub else "breq2", "",
             f"|- ( x = v -> ( {xy} <-> {vy} ) )"),
            ("q2", "rexbidv", "q1", f"|- ( x = v -> ( E. y e. T {xy} <-> "
             f"E. y e. T {vy} ) )"),
            ("q3", "breq2" if lub else "breq1", "",
             f"|- ( y = w -> ( {vy} <-> {vw} ) )"),
            ("q4", "cbvrexvw", "q3", f"|- ( E. y e. T {vy} <-> "
             f"E. w e. T {vw} )"),
            ("q5", "bitrdi", "q2 q4"),
            ("ra", "rspcv", "q5", f"|- ( v e. S -> ( {hyp} -> "
             f"E. w e. T {vw} ) )"),
            ("e2", "sylc", "xs2 h ra"),
            ("e3", "mpd", "e2 e1"),
            ("al", "ralrimiva", "e3"),
            ("k2", "simpl1", "", f"|- ( {gh} -> K e. CLat )"),
            ("s2", "simpl2", "", f"|- ( {gh} -> S C_ B )"),
            ("t2", "simpl3", "", f"|- ( {gh} -> T C_ B )"),
        ] + final_steps(final) + [("qed", "ex", "q")],
        dv=dvs(["v", "w", "x", "y"], ["B", "K", "S", "T", "U" if lub
                                      else "G", ".<_"]),
    )


def final_steps(final):
    """Returns the closing steps of a cofinality law."""
    if final == "lub":
        return [
            ("ub0", "clatlubcl", "b u", f"|- ( ( K e. CLat /\\ T C_ B ) -> "
             f"{UT} e. B )"),
            ("ub2", "syl2anc", "k2 t2 ub0"),
            ("l1", "lubl", "b l u", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
             f"{UT} e. B ) -> ( A. v e. S v .<_ {UT} -> {US} .<_ {UT} ) )"),
            ("l2", "syl3anc", "k2 s2 ub2 l1"),
            ("q", "mpd", "al l2"),
        ]
    return [
        ("gb0", "clatglbcl", "b g", f"|- ( ( K e. CLat /\\ T C_ B ) -> "
         f"{GT} e. B )"),
        ("gb2", "syl2anc", "k2 t2 gb0"),
        ("l1", "clatleglb", "b l g", f"|- ( ( K e. CLat /\\ {GT} e. B /\\ "
         f"S C_ B ) -> ( {GT} .<_ {GS} <-> A. v e. S {GT} .<_ v ) )"),
        ("l2", "syl3anc", "k2 gb2 s2 l1"),
        ("q", "mpbird", "al l2"),
    ]


clatlubcof = cof(
    "clatlubcof", "sSup__le__sSup__of__isCofinalFor",
    "If every element of one set is below some element of another, the "
    "supremum of the first is less than or equal to that of the second.  "
    "Mathlib writes the hypothesis as IsCofinalFor.  Compare ~ lubss .",
    "A. x e. S E. y e. T x .<_ y", f"{US} .<_ {UT}",
    [
        ("ub", "clatlubcl", "b u", f"|- ( ( K e. CLat /\\ T C_ B ) -> "
         f"{UT} e. B )"),
        ("ub1", "syl2anc", "k tb ub"),
        ("yu0", "lubel", "b l u", f"|- ( ( K e. CLat /\\ w e. T /\\ "
         f"T C_ B ) -> w .<_ {UT} )"),
        ("yu", "syl3anc", "k yt tb yu0"),
        ("tr", "postr", "b l", f"|- ( ( K e. Poset /\\ ( v e. B /\\ w e. B "
         f"/\\ {UT} e. B ) ) -> ( ( v .<_ w /\\ w .<_ {UT} ) -> "
         f"v .<_ {UT} ) )"),
        ("tr1", "syl13anc", "kp xb yb ub1 tr"),
        ("tr2", "mpan2d", "yu tr1"),
    ],
    "lub",
)

clatglbcof = cof(
    "clatglbcof", None,
    "If every element of one set is above some element of another, the "
    "infimum of the second is less than or equal to that of the first.  "
    "This is the dual of ~ clatlubcof , which Mathlib generates as the "
    "dual of sSup__le__sSup__of__isCofinalFor in "
    "Mathlib.Order.CompleteLattice.Basic without writing its name in the "
    "source.",
    "A. x e. S E. y e. T y .<_ x", f"{GT} .<_ {GS}",
    [
        ("gb", "clatglbcl", "b g", f"|- ( ( K e. CLat /\\ T C_ B ) -> "
         f"{GT} e. B )"),
        ("gb1", "syl2anc", "k tb gb"),
        ("gy0", "clatglble", "b l g", f"|- ( ( K e. CLat /\\ T C_ B /\\ "
         f"w e. T ) -> {GT} .<_ w )"),
        ("gy", "syl3anc", "k tb yt gy0"),
        ("tr", "postr", "b l", f"|- ( ( K e. Poset /\\ ( {GT} e. B /\\ "
         f"w e. B /\\ v e. B ) ) -> ( ( {GT} .<_ w /\\ w .<_ v ) -> "
         f"{GT} .<_ v ) )"),
        ("tr1", "syl13anc", "kp gb1 yb xb tr"),
        ("tr2", "mpand", "gy tr1"),
    ],
    "glb",
)

A4 = f"( K e. CLat /\\ S C_ B /\\ ( S =/= (/) /\\ {US} = .0. ) )"
clatlubeq0sn = thm(
    "clatlubeq0sn", "eq__singleton__bot__of__sSup__eq__bot__of__nonempty",
    CLB,
    "A nonempty set whose supremum is the least element is the singleton "
    "of the least element.  Compare ~ clatlubeq0 .",
    "buz", A4, "S = { .0. }",
    [
        ("k", "simp1", "", f"|- ( {A4} -> K e. CLat )"),
        ("s", "simp2", "", f"|- ( {A4} -> S C_ B )"),
        ("n", "simp3l", "", f"|- ( {A4} -> S =/= (/) )"),
        ("e", "simp3r", "", f"|- ( {A4} -> {US} = .0. )"),
        ("a0", "clatlubeq0", "b u z", f"|- ( ( K e. CLat /\\ S C_ B ) -> "
         f"( {US} = .0. <-> A. y e. S y = .0. ) )"),
        ("a", "syl2anc", "k s a0"),
        ("a1", "mpbid", "e a"),
        ("b0", "eqsn", "", "|- ( S =/= (/) -> ( S = { .0. } <-> "
         "A. y e. S y = .0. ) )"),
        ("b", "syl", "n b0"),
        ("qed", "mpbird", "a1 b"),
    ],
    dv=dvs(["y"], ["B", "K", "S", "U", ".0."]),
)

A5 = "( K e. CLat /\\ S C_ B /\\ X e. B )"


def r5(w):
    """Returns the upper bound characterization of an element."""
    return f"A. z e. B ( {w} .<_ z <-> A. y e. S y .<_ z )"


E5 = f"( {A5} /\\ {r5('X')} )"
clatlubeqb = thm(
    "clatlubeqb", "isLUB__iff__le__iff", BND,
    "An element is the supremum of a set iff the elements above it are "
    "exactly the upper bounds of the set.  Mathlib states this with the "
    "predicate IsLUB.  Compare ~ clatluble .",
    "blu", A5, f"( X = {US} <-> {r5('X')} )",
    [
        ("f1", "clatluble", "b l u", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"z e. B ) -> ( {US} .<_ z <-> A. y e. S y .<_ z ) )"),
        ("fk", "simpl1", "", f"|- ( ( {A5} /\\ z e. B ) -> K e. CLat )"),
        ("fs", "simpl2", "", f"|- ( ( {A5} /\\ z e. B ) -> S C_ B )"),
        ("fz", "simpr", "", f"|- ( ( {A5} /\\ z e. B ) -> z e. B )"),
        ("f2", "syl3anc", "fk fs fz f1"),
        ("f3", "ralrimiva", "f2"),
        ("f4", "breq1", "", f"|- ( X = {US} -> ( X .<_ z <-> "
         f"{US} .<_ z ) )"),
        ("f5", "bibi1d", "f4", f"|- ( X = {US} -> ( ( X .<_ z <-> "
         f"A. y e. S y .<_ z ) <-> ( {US} .<_ z <-> A. y e. S y .<_ z ) ) )"),
        ("f6", "ralbidv", "f5", f"|- ( X = {US} -> ( {r5('X')} <-> "
         f"{r5(US)} ) )"),
        ("a", "syl5ibrcom", "f3 f6"),
        ("ek", "simpl1", "", f"|- ( {E5} -> K e. CLat )"),
        ("es", "simpl2", "", f"|- ( {E5} -> S C_ B )"),
        ("xb", "simpl3", "", f"|- ( {E5} -> X e. B )"),
        ("er", "simpr", "", f"|- ( {E5} -> {r5('X')} )"),
        ("us0", "clatlubcl", "b u", f"|- ( ( K e. CLat /\\ S C_ B ) -> "
         f"{US} e. B )"),
        ("us", "syl2anc", "ek es us0"),
        ("h1", "breq2", "", f"|- ( z = {US} -> ( X .<_ z <-> X .<_ {US} ) )"),
        ("h2", "breq2", "", f"|- ( z = {US} -> ( y .<_ z <-> "
         f"y .<_ {US} ) )"),
        ("h3", "ralbidv", "h2", f"|- ( z = {US} -> ( A. y e. S y .<_ z <-> "
         f"A. y e. S y .<_ {US} ) )"),
        ("h4", "bibi12d", "h1 h3"),
        ("h5", "rspcv", "h4", f"|- ( {US} e. B -> ( {r5('X')} -> "
         f"( X .<_ {US} <-> A. y e. S y .<_ {US} ) ) )"),
        ("h6", "sylc", "us er h5"),
        ("u0", "lubub", "b l u", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"v e. S ) -> v .<_ {US} )"),
        ("uk", "adantr", "ek", f"|- ( ( {E5} /\\ v e. S ) -> K e. CLat )"),
        ("us2", "adantr", "es", f"|- ( ( {E5} /\\ v e. S ) -> S C_ B )"),
        ("uy", "simpr", "", f"|- ( ( {E5} /\\ v e. S ) -> v e. S )"),
        ("u1", "syl3anc", "uk us2 uy u0"),
        ("u1b", "ralrimiva", "u1"),
        ("cv0", "breq1", "", f"|- ( v = y -> ( v .<_ {US} <-> "
         f"y .<_ {US} ) )"),
        ("cv", "cbvralvw", "cv0", f"|- ( A. v e. S v .<_ {US} <-> "
         f"A. y e. S y .<_ {US} )"),
        ("u2", "sylib", "u1b cv"),
        ("le1", "mpbird", "u2 h6"),
        ("g1", "breq2", "", "|- ( z = X -> ( X .<_ z <-> X .<_ X ) )"),
        ("g2", "breq2", "", "|- ( z = X -> ( y .<_ z <-> y .<_ X ) )"),
        ("g3", "ralbidv", "g2", "|- ( z = X -> ( A. y e. S y .<_ z <-> "
         "A. y e. S y .<_ X ) )"),
        ("g4", "bibi12d", "g1 g3"),
        ("g5", "rspcv", "g4", f"|- ( X e. B -> ( {r5('X')} -> "
         "( X .<_ X <-> A. y e. S y .<_ X ) ) )"),
        ("g6", "sylc", "xb er g5"),
        ("kp0", "clatpos", "", "|- ( K e. CLat -> K e. Poset )"),
        ("kp", "syl", "ek kp0"),
        ("xr0", "posref", "b l", "|- ( ( K e. Poset /\\ X e. B ) -> "
         "X .<_ X )"),
        ("xr", "syl2anc", "kp xb xr0"),
        ("g7", "mpbid", "xr g6"),
        ("lu0", "lubl", "b l u", f"|- ( {A5} -> ( A. y e. S y .<_ X -> "
         f"{US} .<_ X ) )"),
        ("lu", "syl3anc", "ek es xb lu0"),
        ("le2", "mpd", "g7 lu"),
        ("an0", "posasymb", "b l", f"|- ( ( K e. Poset /\\ X e. B /\\ "
         f"{US} e. B ) -> ( ( X .<_ {US} /\\ {US} .<_ X ) <-> X = {US} ) )"),
        ("an", "syl3anc", "kp xb us an0"),
        ("an2", "jca", "le1 le2"),
        ("eq", "mpbid", "an2 an"),
        ("b", "ex", "eq"),
        ("qed", "impbid", "a b"),
    ],
    dv=dvs(["v", "y", "z"], ["B", "K", "S", "U", "X", ".<_"]),
)

A6 = (f"( ( K e. CLat /\\ S C_ B ) /\\ ( X e. S /\\ Y e. S ) /\\ "
      f"{US} .<_ {GS} )")
clatlubleglb = thm(
    "clatlubleglb", "le__of__isLUB__le__isGLB", BND,
    "If the supremum of a set is less than or equal to its infimum, any "
    "two elements of the set are comparable.  Mathlib states this with "
    "the predicates IsLUB and IsGLB.",
    "blug", A6, "X .<_ Y",
    [
        ("k", "simp1l", "", f"|- ( {A6} -> K e. CLat )"),
        ("s", "simp1r", "", f"|- ( {A6} -> S C_ B )"),
        ("x", "simp2l", "", f"|- ( {A6} -> X e. S )"),
        ("y", "simp2r", "", f"|- ( {A6} -> Y e. S )"),
        ("h", "simp3", "", f"|- ( {A6} -> {US} .<_ {GS} )"),
        ("kp0", "clatpos", "", "|- ( K e. CLat -> K e. Poset )"),
        ("kp", "syl", "k kp0"),
        ("xb", "sseldd", "s x"),
        ("yb", "sseldd", "s y"),
        ("ub0", "clatlubcl", "b u", f"|- ( ( K e. CLat /\\ S C_ B ) -> "
         f"{US} e. B )"),
        ("ub", "syl2anc", "k s ub0"),
        ("gb0", "clatglbcl", "b g", f"|- ( ( K e. CLat /\\ S C_ B ) -> "
         f"{GS} e. B )"),
        ("gb", "syl2anc", "k s gb0"),
        ("a0", "lubel", "b l u", f"|- ( ( K e. CLat /\\ X e. S /\\ "
         f"S C_ B ) -> X .<_ {US} )"),
        ("a", "syl3anc", "k x s a0"),
        ("c0", "clatglble", "b l g", f"|- ( ( K e. CLat /\\ S C_ B /\\ "
         f"Y e. S ) -> {GS} .<_ Y )"),
        ("c", "syl3anc", "k s y c0"),
        ("t1", "postr", "b l", f"|- ( ( K e. Poset /\\ ( X e. B /\\ "
         f"{US} e. B /\\ {GS} e. B ) ) -> ( ( X .<_ {US} /\\ "
         f"{US} .<_ {GS} ) -> X .<_ {GS} ) )"),
        ("t1a", "syl13anc", "kp xb ub gb t1"),
        ("t1b", "mp2and", "a h t1a"),
        ("t2", "postr", "b l", f"|- ( ( K e. Poset /\\ ( X e. B /\\ "
         f"{GS} e. B /\\ Y e. B ) ) -> ( ( X .<_ {GS} /\\ {GS} .<_ Y ) -> "
         "X .<_ Y ) )"),
        ("t2a", "syl13anc", "kp xb gb yb t2"),
        ("qed", "mp2and", "t1b c t2a"),
    ],
)

PB = "( X e. B /\\ Y e. B /\\ S C_ B )"
LB = "A. z e. S X .<_ z"
A7 = f"( K e. Poset /\\ {PB} /\\ ( ( S i^i T ) =/= (/) /\\ {LB} /\\ " \
     "A. z e. T z .<_ Y ) )"
E7 = f"( {A7} /\\ w e. ( S i^i T ) )"
poslbleubin = thm(
    "poslbleubin", "lowerBounds__le__upperBounds__of__nonempty__inter", BND,
    "A lower bound of a set is less than or equal to an upper bound of "
    "another set that meets it.  Mathlib states this with lowerBounds and "
    "upperBounds.",
    "bl", A7, "X .<_ Y",
    [
        ("kp", "simpl1", "", f"|- ( {E7} -> K e. Poset )"),
        ("xb", "simpl21", "", f"|- ( {E7} -> X e. B )"),
        ("yb", "simpl22", "", f"|- ( {E7} -> Y e. B )"),
        ("sb", "simpl23", "", f"|- ( {E7} -> S C_ B )"),
        ("lb", "simpl32", "", f"|- ( {E7} -> {LB} )"),
        ("ub", "simpl33", "", f"|- ( {E7} -> A. z e. T z .<_ Y )"),
        ("w", "simpr", "", f"|- ( {E7} -> w e. ( S i^i T ) )"),
        ("we0", "elin", "", "|- ( w e. ( S i^i T ) <-> ( w e. S /\\ "
         "w e. T ) )"),
        ("we", "sylib", "w we0"),
        ("ws", "simpld", "we"),
        ("wt", "simprd", "we"),
        ("wb", "sseldd", "sb ws"),
        ("r1", "breq2", "", "|- ( z = w -> ( X .<_ z <-> X .<_ w ) )"),
        ("r2", "rspcv", "r1", f"|- ( w e. S -> ( {LB} -> X .<_ w ) )"),
        ("r3", "sylc", "ws lb r2"),
        ("s1", "breq1", "", "|- ( z = w -> ( z .<_ Y <-> w .<_ Y ) )"),
        ("s2", "rspcv", "s1", "|- ( w e. T -> ( A. z e. T z .<_ Y -> "
         "w .<_ Y ) )"),
        ("s3", "sylc", "wt ub s2"),
        ("t", "postr", "b l", "|- ( ( K e. Poset /\\ ( X e. B /\\ w e. B "
         "/\\ Y e. B ) ) -> ( ( X .<_ w /\\ w .<_ Y ) -> X .<_ Y ) )"),
        ("t1", "syl13anc", "kp xb wb yb t"),
        ("t2", "mp2and", "r3 s3 t1"),
        ("e1", "ex", "t2"),
        ("e2", "exlimdv", "e1", f"|- ( {A7} -> ( E. w w e. ( S i^i T ) -> "
         "X .<_ Y ) )"),
        ("n0", "n0", "", "|- ( ( S i^i T ) =/= (/) <-> E. w w e. "
         "( S i^i T ) )"),
        ("e3", "biimtrid", "n0 e2"),
        ("nn", "simp31", "", f"|- ( {A7} -> ( S i^i T ) =/= (/) )"),
        ("qed", "mpd", "nn e3"),
    ],
    dv=dvs(["w", "z"], ["B", "K", "S", "T", "X", "Y", ".<_"]),
)

A8 = f"( K e. Poset /\\ {PB} /\\ ( S =/= (/) /\\ {LB} /\\ " \
     "A. z e. S z .<_ Y ) )"
poslbleub = thm(
    "poslbleub", "lowerBounds__le__upperBounds", BND,
    "A lower bound of a nonempty set is less than or equal to an upper "
    "bound of it.  Mathlib states this with lowerBounds and upperBounds.  "
    "Compare ~ poslbleubin .",
    "bl", A8, "X .<_ Y",
    [
        ("a", "poslbleubin", "b l", f"|- ( ( K e. Poset /\\ {PB} /\\ "
         f"( ( S i^i S ) =/= (/) /\\ {LB} /\\ A. z e. S z .<_ Y ) ) -> "
         "X .<_ Y )"),
        ("i1", "inidm", "", "|- ( S i^i S ) = S"),
        ("i2", "neeq1i", "i1", "|- ( ( S i^i S ) =/= (/) <-> S =/= (/) )"),
        ("i3", "3anbi1i", "i2", f"|- ( ( ( S i^i S ) =/= (/) /\\ {LB} /\\ "
         f"A. z e. S z .<_ Y ) <-> ( S =/= (/) /\\ {LB} /\\ "
         "A. z e. S z .<_ Y ) )"),
        ("i4", "3anbi3i", "i3", f"|- ( ( K e. Poset /\\ {PB} /\\ "
         f"( ( S i^i S ) =/= (/) /\\ {LB} /\\ A. z e. S z .<_ Y ) ) <-> "
         f"{A8} )"),
        ("qed", "sylbir", "i4 a"),
    ],
    dv=dvs(["z"], ["B", "K", "S", "X", "Y", ".<_"]),
)

A9 = "( K e. CLat /\\ X e. B )"
A9Y = f"( {A9} /\\ y e. B )"
ONE = [
    ("a1", "clat1cl", "b t", "|- ( K e. CLat -> .1. e. B )"),
    ("a2", "adantr", "a1", f"|- ( {A9} -> .1. e. B )"),
    ("bk", "simpll", "", f"|- ( {A9Y} -> K e. CLat )"),
    ("by", "simpr", "", f"|- ( {A9Y} -> y e. B )"),
    ("b1", "clatle1", "b l t", "|- ( ( K e. CLat /\\ y e. B ) -> "
     "y .<_ .1. )"),
    ("b2", "syl2anc", "bk by b1"),
    ("a6", "clatle1", "b l t", f"|- ( {A9} -> X .<_ .1. )"),
    ("a7", "clat1le", "b l t", f"|- ( {A9} -> ( .1. .<_ X <-> X = .1. ) )"),
]
clat1eqb = thm(
    "clat1eqb", "isTop__iff__eq__top", BOB,
    "An element of a complete lattice is greater than or equal to every "
    "element iff it is the greatest element.  Mathlib writes the left side "
    "as IsTop.  Compare ~ clat1le .",
    "blt", A9, "( A. y e. B y .<_ X <-> X = .1. )",
    ONE + [
        ("a3", "breq1", "", "|- ( y = .1. -> ( y .<_ X <-> .1. .<_ X ) )"),
        ("a4", "rspcv", "a3", "|- ( .1. e. B -> ( A. y e. B y .<_ X -> "
         ".1. .<_ X ) )"),
        ("a5", "syl", "a2 a4"),
        ("a", "sylibd", "a5 a7"),
        ("b3", "ralrimiva", "b2"),
        ("b4", "breq2", "", "|- ( X = .1. -> ( y .<_ X <-> y .<_ .1. ) )"),
        ("b5", "ralbidv", "b4", "|- ( X = .1. -> ( A. y e. B y .<_ X <-> "
         "A. y e. B y .<_ .1. ) )"),
        ("b", "syl5ibrcom", "b3 b5"),
        ("qed", "impbid", "a b"),
    ],
    dv=dvs(["y"], ["B", "K", "X", ".<_", ".1."]),
)

clatmax1b = thm(
    "clatmax1b", "isMax__iff__eq__top", BOB,
    "An element of a complete lattice has no element strictly above it iff "
    "it is the greatest element.  Mathlib writes the left side as IsMax.  "
    "Compare ~ clat1eqb .",
    "blt", A9, "( A. y e. B ( X .<_ y -> y .<_ X ) <-> X = .1. )",
    ONE + [
        ("a3", "breq2", "", "|- ( y = .1. -> ( X .<_ y <-> X .<_ .1. ) )"),
        ("a3b", "breq1", "", "|- ( y = .1. -> ( y .<_ X <-> .1. .<_ X ) )"),
        ("a3c", "imbi12d", "a3 a3b"),
        ("a4", "rspcv", "a3c", "|- ( .1. e. B -> ( A. y e. B ( X .<_ y -> "
         "y .<_ X ) -> ( X .<_ .1. -> .1. .<_ X ) ) )"),
        ("a5", "syl", "a2 a4"),
        ("a8", "mpid", "a6 a5"),
        ("a", "sylibd", "a8 a7"),
        ("b2a", "a1d", "b2", f"|- ( {A9Y} -> ( .1. .<_ y -> y .<_ .1. ) )"),
        ("b3", "ralrimiva", "b2a"),
        ("b4", "breq1", "", "|- ( X = .1. -> ( X .<_ y <-> .1. .<_ y ) )"),
        ("b4b", "breq2", "", "|- ( X = .1. -> ( y .<_ X <-> y .<_ .1. ) )"),
        ("b4c", "imbi12d", "b4 b4b"),
        ("b5", "ralbidv", "b4c", "|- ( X = .1. -> ( A. y e. B ( X .<_ y -> "
         "y .<_ X ) <-> A. y e. B ( .1. .<_ y -> y .<_ .1. ) ) )"),
        ("b", "syl5ibrcom", "b3 b5"),
        ("qed", "impbid", "a b"),
    ],
    dv=dvs(["y"], ["B", "K", "X", ".<_", ".1."]),
)

C11 = "( ( K e. CLat /\\ .0. = .1. ) /\\ ( x e. B /\\ y e. B ) )"
clat0eq1b = thm(
    "clat0eq1b", "subsingleton__iff__bot__eq__top", BOB,
    "The least and the greatest element of a complete lattice are equal "
    "iff the lattice has at most one element.  Mathlib writes the right "
    "side as Subsingleton.  Compare ~ clat01eq0 .",
    "bzt", "K e. CLat", "( .0. = .1. <-> A. x e. B A. y e. B x = y )",
    [
        ("k", "simpll", "", f"|- ( {C11} -> K e. CLat )"),
        ("e", "simplr", "", f"|- ( {C11} -> .0. = .1. )"),
        ("xb", "simprl", "", f"|- ( {C11} -> x e. B )"),
        ("yb", "simprr", "", f"|- ( {C11} -> y e. B )"),
        ("x0", "clat01eq0", "b z t", "|- ( ( K e. CLat /\\ x e. B ) -> "
         "( .0. = .1. -> x = .0. ) )"),
        ("x1", "syl2anc", "k xb x0"),
        ("x2", "mpd", "e x1"),
        ("y0", "clat01eq0", "b z t", "|- ( ( K e. CLat /\\ y e. B ) -> "
         "( .0. = .1. -> y = .0. ) )"),
        ("y1", "syl2anc", "k yb y0"),
        ("y2", "mpd", "e y1"),
        ("xy", "eqtr4d", "x2 y2"),
        ("al", "ralrimivva", "xy"),
        ("a", "ex", "al"),
        ("h1", "eqeq1", "", "|- ( x = .0. -> ( x = y <-> .0. = y ) )"),
        ("h2", "eqeq2", "", "|- ( y = .1. -> ( .0. = y <-> .0. = .1. ) )"),
        ("rs", "rspc2v", "h1 h2", "|- ( ( .0. e. B /\\ .1. e. B ) -> "
         "( A. x e. B A. y e. B x = y -> .0. = .1. ) )"),
        ("c0", "clat0cl", "b z", "|- ( K e. CLat -> .0. e. B )"),
        ("c1", "clat1cl", "b t", "|- ( K e. CLat -> .1. e. B )"),
        ("b", "syl2anc", "c0 c1 rs"),
        ("qed", "impbid", "a b"),
    ],
    dv=dvs(["x", "y"], ["B", "K", ".0.", ".1."]),
)

P12 = "( K e. CLat /\\ ( X e. B /\\ Y e. B ) )"
A12 = "( K e. CLat /\\ ( X e. B /\\ Y e. B ) /\\ X =/= Y )"
Q12 = f"( {P12} /\\ .0. = .1. )"
clat0ne1 = thm(
    "clat0ne1", "bot__ne__top", BOB,
    "In a complete lattice with two distinct elements, the least and the "
    "greatest element are distinct.  Mathlib states the hypothesis as "
    "Nontrivial.  Compare ~ clat0eq1b .",
    "bzt", A12, ".0. =/= .1.",
    [
        ("k", "simpl", "", f"|- ( {P12} -> K e. CLat )"),
        ("xb", "simprl", "", f"|- ( {P12} -> X e. B )"),
        ("yb", "simprr", "", f"|- ( {P12} -> Y e. B )"),
        ("x0", "clat01eq0", "b z t", "|- ( ( K e. CLat /\\ X e. B ) -> "
         "( .0. = .1. -> X = .0. ) )"),
        ("x1", "syl2anc", "k xb x0"),
        ("x2", "imp", "x1"),
        ("y0", "clat01eq0", "b z t", "|- ( ( K e. CLat /\\ Y e. B ) -> "
         "( .0. = .1. -> Y = .0. ) )"),
        ("y1", "syl2anc", "k yb y0"),
        ("y2", "imp", "y1"),
        ("eq", "eqtr4d", "x2 y2"),
        ("e", "ex", "eq"),
        ("n", "necon3d", "e"),
        ("qed", "3impia", "n"),
    ],
)

clat0lt1 = thm(
    "clat0lt1", "bot__lt__top", BOB,
    "In a complete lattice with two distinct elements, the least element "
    "is strictly less than the greatest element.  Compare ~ clat0ne1 .",
    "blszt", A12, ".0. .< .1.",
    [
        ("a", "clat0ne1", "b z t", f"|- ( {A12} -> .0. =/= .1. )"),
        ("a1", "necomd", "a"),
        ("k", "simp1", "", f"|- ( {A12} -> K e. CLat )"),
        ("c1", "clat1cl", "b t", "|- ( K e. CLat -> .1. e. B )"),
        ("c", "syl", "k c1"),
        ("l0", "clat0lt", "b l s z", "|- ( ( K e. CLat /\\ .1. e. B ) -> "
         "( .0. .< .1. <-> .1. =/= .0. ) )"),
        ("l1", "syl2anc", "k c l0"),
        ("qed", "mpbird", "a1 l1"),
    ],
)

ALL = [
    latleexm, clatlubcof, clatglbcof, clatlubeq0sn, clatlubeqb,
    clatlubleglb, poslbleubin, poslbleub, clat1eqb, clatmax1b, clat0eq1b,
    clat0ne1, clat0lt1,
]
