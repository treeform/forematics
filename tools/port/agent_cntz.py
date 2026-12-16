"""Centralizers, centers and normalizers in magmas, monoids and groups.

Ported from Mathlib's ` Set.centralizer ` , ` Set.center ` and the subgroup
versions.  The centralizer of ` S ` is ` ( Z ` S ) ` with
` Z = ( Cntz ` M ) ` , and the center is ` ( Cntr ` M ) ` , as in ~ cntzval
and ~ elcntr .
"""
AUTHOR = "opus"
CENTER = "Mathlib.Algebra.Group.Center"
SGCZ = "Mathlib.GroupTheory.Subgroup.Centralizer"
SGC = "Mathlib.GroupTheory.Subgroup.Center"
HB = ("b", "|- B = ( Base ` M )")
HP = ("p", "|- .+ = ( +g ` M )")
HZ = ("z", "|- Z = ( Cntz ` M )")
HC = ("z", "|- Z = ( Cntr ` M )")
HO = ("o", "|- .0. = ( 0g ` M )")
HI = ("i", "|- I = ( invg ` M )")
HM = ("m", "|- .- = ( -g ` M )")
HT = ("t", "|- .x. = ( .g ` M )")
# The newline keeps the hypothesis line under 80 characters, as in elnmz.
HN = ("n", "|- N = { x e. B |\n      "
      "A. y e. B ( ( x .+ y ) e. S <-> ( y .+ x ) e. S ) }")
ZS = "( Z ` S )"
CB = "( ( Cntz ` M ) ` B )"
CNTR = "( Cntr ` M )"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


def czsteps():
    """Returns steps proving ` ( ( Cntz ` M ) ` B ) = Z ` from hypotheses."""
    return [
        ("bz", "eqid", "", "|- ( Cntz ` M ) = ( Cntz ` M )"),
        ("bc", "cntrval", "b bz", f"|- {CB} = {CNTR}"),
        ("cz", "eqtr4i", "bc z"),
    ]


cntz0 = dict(
    label="cntz0", lean="Set.centralizer__empty", module=CENTER,
    text="The centralizer of the empty set is the whole base set.",
    hyps=[HB, HZ],
    concl="|- ( Z ` (/) ) = B",
    steps=[
        ("pe", "eqid", "", "|- ( +g ` M ) = ( +g ` M )"),
        ("e", "0ss", "", "|- (/) C_ B"),
        ("v0", "cntzval", "b pe z",
         "|- ( (/) C_ B -> ( Z ` (/) ) = { x e. B | "
         "A. y e. (/) ( x ( +g ` M ) y ) = ( y ( +g ` M ) x ) } )"),
        ("v", "ax-mp", "e v0"),
        ("r0", "ral0", "",
         "|- A. y e. (/) ( x ( +g ` M ) y ) = ( y ( +g ` M ) x )"),
        ("r", "rgenw", "r0",
         "|- A. x e. B A. y e. (/) ( x ( +g ` M ) y ) = "
         "( y ( +g ` M ) x )"),
        ("q0", "rabid2", "",
         "|- ( B = { x e. B | A. y e. (/) ( x ( +g ` M ) y ) = "
         "( y ( +g ` M ) x ) } <-> A. x e. B A. y e. (/) "
         "( x ( +g ` M ) y ) = ( y ( +g ` M ) x ) )"),
        ("q", "mpbir", "r q0"),
        ("qed", "eqtr4i", "v q"),
    ],
    dvlines=dvs(("x", "y"), ("B", "M", "Z")),
)

cntzcntz = dict(
    label="cntzcntz", lean="Set.subset__centralizer__centralizer",
    module=CENTER,
    text="A set is contained in the centralizer of its centralizer.  Compare "
    "~ cntzrec .",
    hyps=[HB, HZ],
    concl=f"|- ( S C_ B -> S C_ ( Z ` {ZS} ) )",
    steps=[
        ("s", "cntzssv", "b z", f"|- {ZS} C_ B"),
        ("r0", "cntzrec", "b z",
         f"|- ( ( S C_ B /\\ {ZS} C_ B ) -> ( S C_ ( Z ` {ZS} ) <-> "
         f"{ZS} C_ {ZS} ) )"),
        ("r", "mpan2", "s r0"),
        ("i", "ssid", "", f"|- {ZS} C_ {ZS}"),
        ("qed", "mpbiri", "i r"),
    ],
)

Z2 = f"( Z ` {ZS} )"
Z3 = f"( Z ` {Z2} )"
cntzcntz3 = dict(
    label="cntzcntz3", lean="Set.centralizer__centralizer__centralizer",
    module=CENTER,
    text="Taking the centralizer three times gives the same set as taking it "
    "once.",
    hyps=[HB, HZ],
    concl=f"|- ( S C_ B -> {Z3} = {ZS} )",
    steps=[
        ("s", "cntzssv", "b z", f"|- {ZS} C_ B"),
        ("s2", "cntzssv", "b z", f"|- {Z2} C_ B"),
        ("a", "cntzcntz", "b z", f"|- ( S C_ B -> S C_ {Z2} )"),
        ("b0", "cntz2ss", "b z",
         f"|- ( ( {Z2} C_ B /\\ S C_ {Z2} ) -> {Z3} C_ {ZS} )"),
        ("b1", "mpan", "s2 b0"),
        ("bb", "syl", "a b1"),
        ("c0", "cntzcntz", "b z", f"|- ( {ZS} C_ B -> {ZS} C_ {Z3} )"),
        ("c1", "ax-mp", "s c0"),
        ("c", "a1i", "c1", f"|- ( S C_ B -> {ZS} C_ {Z3} )"),
        ("qed", "eqssd", "bb c"),
    ],
)

cntrsscntz = dict(
    label="cntrsscntz", lean="Set.center__subset__centralizer", module=CENTER,
    text="The center is contained in the centralizer of every subset.",
    hyps=[HB, HZ],
    concl=f"|- ( S C_ B -> {CNTR} C_ {ZS} )",
    steps=[
        ("i", "ssid", "", "|- B C_ B"),
        ("a0", "cntz2ss", "b z",
         f"|- ( ( B C_ B /\\ S C_ B ) -> ( Z ` B ) C_ {ZS} )"),
        ("a", "mpan", "i a0"),
        ("c", "cntrval", "b z", f"|- ( Z ` B ) = {CNTR}"),
        ("qed", "eqsstrrid", "c a"),
    ],
)

cntzeqbas = dict(
    label="cntzeqbas", lean="Set.centralizer__eq__top__iff__subset",
    module=CENTER,
    text="The centralizer of a set is the whole base set exactly when the set "
    "is contained in the center.",
    hyps=[HB, HZ],
    concl=f"|- ( S C_ B -> ( {ZS} = B <-> S C_ {CNTR} ) )",
    steps=[
        ("s", "cntzssv", "b z", f"|- {ZS} C_ B"),
        ("e0", "eqss", "",
         f"|- ( {ZS} = B <-> ( {ZS} C_ B /\\ B C_ {ZS} ) )"),
        ("e", "mpbiran", "s e0"),
        ("i", "ssid", "", "|- B C_ B"),
        ("r0", "cntzrec", "b z",
         f"|- ( ( B C_ B /\\ S C_ B ) -> ( B C_ {ZS} <-> "
         "S C_ ( Z ` B ) ) )"),
        ("r", "mpan", "i r0"),
        ("c", "cntrval", "b z", f"|- ( Z ` B ) = {CNTR}"),
        ("c2", "sseq2i", "c", f"|- ( S C_ ( Z ` B ) <-> S C_ {CNTR} )"),
        ("r2", "bitrdi", "r c2"),
        ("qed", "bitrid", "e r2"),
    ],
)

cntzcntr = dict(
    label="cntzcntr", lean="Subgroup.centralizer__center", module=SGCZ,
    text="The centralizer of the center is the whole base set.  Mathlib "
    "states it for groups.",
    hyps=[HB, HZ],
    concl=f"|- ( Z ` {CNTR} ) = B",
    steps=[
        ("s", "cntrss", "b", f"|- {CNTR} C_ B"),
        ("e0", "cntzeqbas", "b z",
         f"|- ( {CNTR} C_ B -> ( ( Z ` {CNTR} ) = B <-> "
         f"{CNTR} C_ {CNTR} ) )"),
        ("e", "ax-mp", "s e0"),
        ("i", "ssid", "", f"|- {CNTR} C_ {CNTR}"),
        ("qed", "mpbir", "i e"),
    ],
)

MS = "( M e. Mnd /\\ S C_ B )"
cntzidcl = dict(
    label="cntzidcl", lean="Set.one__mem__centralizer", module=CENTER,
    text="The identity of a monoid belongs to every centralizer.",
    hyps=[HB, HZ, HO],
    concl=f"|- ( {MS} -> .0. e. {ZS} )",
    steps=[
        ("a", "cntzsubm", "b z", f"|- ( {MS} -> {ZS} e. ( SubMnd ` M ) )"),
        ("b0", "subm0cl", "o", f"|- ( {ZS} e. ( SubMnd ` M ) -> .0. e. {ZS} )"),
        ("qed", "syl", "a b0"),
    ],
)

cntridcl = dict(
    label="cntridcl", lean="Set.one__mem__center", module=CENTER,
    text="The identity of a monoid belongs to its center.",
    hyps=[HB, HC, HO],
    concl="|- ( M e. Mnd -> .0. e. Z )",
    steps=czsteps() + [
        ("i", "ssid", "", "|- B C_ B"),
        ("a0", "cntzidcl", "b bz o",
         f"|- ( ( M e. Mnd /\\ B C_ B ) -> .0. e. {CB} )"),
        ("a", "mpan2", "i a0"),
        ("qed", "eleqtrdi", "a cz"),
    ],
)

# Closure under the operation, for semigroups as in Mathlib.
SA = f"( M e. Smgrp /\\ X e. {ZS} /\\ Y e. {ZS} )"
GP = "( +g ` M )"
cntzaddcl = dict(
    label="cntzaddcl", lean="Set.mul__mem__centralizer", module=CENTER,
    text="A centralizer in a semigroup is closed under the operation.  "
    "Compare ~ cntzsgrpcl .",
    hyps=[HB, HP, HZ],
    concl=f"|- ( {SA} -> ( X .+ Y ) e. {ZS} )",
    steps=[
        ("g", "simp1", "", f"|- ( {SA} -> M e. Smgrp )"),
        ("x", "simp2", "", f"|- ( {SA} -> X e. {ZS} )"),
        ("y", "simp3", "", f"|- ( {SA} -> Y e. {ZS} )"),
        ("r0", "cntzrcl", "b z",
         f"|- ( X e. {ZS} -> ( M e. _V /\\ S C_ B ) )"),
        ("r1", "simprd", "r0"),
        ("r", "syl", "x r1"),
        ("ce", "eqid", "", f"|- {ZS} = {ZS}"),
        ("a0", "cntzsgrpcl", "b z ce",
         f"|- ( ( M e. Smgrp /\\ S C_ B ) -> A. v e. {ZS} A. w e. {ZS} "
         f"( v {GP} w ) e. {ZS} )"),
        ("a", "syl2anc", "g r a0"),
        ("o1", "oveq1", "",
         f"|- ( v = X -> ( v {GP} w ) = ( X {GP} w ) )"),
        ("e1", "eleq1d", "o1",
         f"|- ( v = X -> ( ( v {GP} w ) e. {ZS} <-> "
         f"( X {GP} w ) e. {ZS} ) )"),
        ("o2", "oveq2", "",
         f"|- ( w = Y -> ( X {GP} w ) = ( X {GP} Y ) )"),
        ("e2", "eleq1d", "o2",
         f"|- ( w = Y -> ( ( X {GP} w ) e. {ZS} <-> "
         f"( X {GP} Y ) e. {ZS} ) )"),
        ("k0", "rspc2v", "e1 e2",
         f"|- ( ( X e. {ZS} /\\ Y e. {ZS} ) -> ( A. v e. {ZS} A. w e. {ZS} "
         f"( v {GP} w ) e. {ZS} -> ( X {GP} Y ) e. {ZS} ) )"),
        ("k", "syl2anc", "x y k0",
         f"|- ( {SA} -> ( A. v e. {ZS} A. w e. {ZS} "
         f"( v {GP} w ) e. {ZS} -> ( X {GP} Y ) e. {ZS} ) )"),
        ("c", "mpd", "a k"),
        ("pp", "oveqi", "p", f"|- ( X .+ Y ) = ( X {GP} Y )"),
        ("qed", "eqeltrid", "pp c"),
    ],
    dvlines=dvs(("v", "w"), ("B", "M", "S", "X", "Y", "Z", ".+")),
)


def center(label, lean, text, hyps, base, concl, steps):
    """Packs a center theorem derived from its centralizer form at ` B ` ."""
    return dict(
        label=label, lean=lean, module=CENTER, text=text, hyps=hyps,
        concl=concl, steps=czsteps() + steps,
    )


ZE = "( X e. Z <-> X e. ( ( Cntz ` M ) ` B ) )"
YE = "( Y e. Z <-> Y e. ( ( Cntz ` M ) ` B ) )"
cntraddcl = center(
    "cntraddcl", "Set.mul__mem__center",
    "The center of a semigroup is closed under the operation.", [HB, HP, HC],
    None, "|- ( ( M e. Smgrp /\\ X e. Z /\\ Y e. Z ) -> ( X .+ Y ) e. Z )",
    [
        ("ex", "eleq2i", "cz", "|- ( X e. ( ( Cntz ` M ) ` B ) <-> X e. Z )"),
        ("ey", "eleq2i", "cz", "|- ( Y e. ( ( Cntz ` M ) ` B ) <-> Y e. Z )"),
        ("a0", "cntzaddcl", "b p bz",
         f"|- ( ( M e. Smgrp /\\ X e. {CB} /\\ Y e. {CB} ) -> "
         f"( X .+ Y ) e. {CB} )"),
        ("a1", "syl3an2br", "ex a0",
         f"|- ( ( M e. Smgrp /\\ X e. Z /\\ Y e. {CB} ) -> "
         f"( X .+ Y ) e. {CB} )"),
        ("a2", "syl3an3br", "ey a1",
         f"|- ( ( M e. Smgrp /\\ X e. Z /\\ Y e. Z ) -> "
         f"( X .+ Y ) e. {CB} )"),
        ("qed", "eleqtrdi", "a2 cz"),
    ],
)

GX = f"( M e. Grp /\\ X e. {ZS} )"
cntzinvcl = dict(
    label="cntzinvcl", lean="Set.inv__mem__centralizer", module=CENTER,
    text="A centralizer in a group is closed under inverses.",
    hyps=[HB, HZ, HI],
    concl=f"|- ( {GX} -> ( I ` X ) e. {ZS} )",
    steps=[
        ("g", "simpl", "", f"|- ( {GX} -> M e. Grp )"),
        ("x", "simpr", "", f"|- ( {GX} -> X e. {ZS} )"),
        ("r0", "cntzrcl", "b z",
         f"|- ( X e. {ZS} -> ( M e. _V /\\ S C_ B ) )"),
        ("r1", "simprd", "r0"),
        ("r", "syl", "x r1"),
        ("a0", "cntzsubg", "b z",
         f"|- ( ( M e. Grp /\\ S C_ B ) -> {ZS} e. ( SubGrp ` M ) )"),
        ("a", "syl2anc", "g r a0"),
        ("c0", "subginvcl", "i",
         f"|- ( ( {ZS} e. ( SubGrp ` M ) /\\ X e. {ZS} ) -> "
         f"( I ` X ) e. {ZS} )"),
        ("qed", "syl2anc", "a x c0"),
    ],
)

cntrinvcl = center(
    "cntrinvcl", "Set.inv__mem__center",
    "The center of a group is closed under inverses.", [HB, HC, HI],
    None, "|- ( ( M e. Grp /\\ X e. Z ) -> ( I ` X ) e. Z )",
    [
        ("ex", "eleq2i", "cz", "|- ( X e. ( ( Cntz ` M ) ` B ) <-> X e. Z )"),
        ("a0", "cntzinvcl", "b bz i",
         f"|- ( ( M e. Grp /\\ X e. {CB} ) -> ( I ` X ) e. {CB} )"),
        ("a1", "sylan2br", "ex a0",
         f"|- ( ( M e. Grp /\\ X e. Z ) -> ( I ` X ) e. {CB} )"),
        ("qed", "eleqtrdi", "a1 cz"),
    ],
)

GXY = f"( M e. Grp /\\ X e. {ZS} /\\ Y e. {ZS} )"
cntzsubcl = dict(
    label="cntzsubcl", lean="Set.div__mem__centralizer", module=CENTER,
    text="A centralizer in a group is closed under subtraction.",
    hyps=[HB, HZ, HM],
    concl=f"|- ( {GXY} -> ( X .- Y ) e. {ZS} )",
    steps=[
        ("g", "simp1", "", f"|- ( {GXY} -> M e. Grp )"),
        ("x", "simp2", "", f"|- ( {GXY} -> X e. {ZS} )"),
        ("y", "simp3", "", f"|- ( {GXY} -> Y e. {ZS} )"),
        ("r0", "cntzrcl", "b z",
         f"|- ( X e. {ZS} -> ( M e. _V /\\ S C_ B ) )"),
        ("r1", "simprd", "r0"),
        ("r", "syl", "x r1"),
        ("a0", "cntzsubg", "b z",
         f"|- ( ( M e. Grp /\\ S C_ B ) -> {ZS} e. ( SubGrp ` M ) )"),
        ("a", "syl2anc", "g r a0"),
        ("c0", "subgsubcl", "m",
         f"|- ( ( {ZS} e. ( SubGrp ` M ) /\\ X e. {ZS} /\\ Y e. {ZS} ) -> "
         f"( X .- Y ) e. {ZS} )"),
        ("qed", "syl3anc", "a x y c0"),
    ],
)

cntrsubcl = center(
    "cntrsubcl", "Set.div__mem__center",
    "The center of a group is closed under subtraction.", [HB, HC, HM],
    None, "|- ( ( M e. Grp /\\ X e. Z /\\ Y e. Z ) -> ( X .- Y ) e. Z )",
    [
        ("ex", "eleq2i", "cz", "|- ( X e. ( ( Cntz ` M ) ` B ) <-> X e. Z )"),
        ("ey", "eleq2i", "cz", "|- ( Y e. ( ( Cntz ` M ) ` B ) <-> Y e. Z )"),
        ("a0", "cntzsubcl", "b bz m",
         f"|- ( ( M e. Grp /\\ X e. {CB} /\\ Y e. {CB} ) -> "
         f"( X .- Y ) e. {CB} )"),
        ("a1", "syl3an2br", "ex a0",
         f"|- ( ( M e. Grp /\\ X e. Z /\\ Y e. {CB} ) -> "
         f"( X .- Y ) e. {CB} )"),
        ("a2", "syl3an3br", "ey a1",
         f"|- ( ( M e. Grp /\\ X e. Z /\\ Y e. Z ) -> "
         f"( X .- Y ) e. {CB} )"),
        ("qed", "eleqtrdi", "a2 cz"),
    ],
)

cntrmulgcl = center(
    "cntrmulgcl", "Set.npow__mem__center",
    "The center of a monoid is closed under nonnegative multiples.",
    [HB, HC, HT],
    None,
    "|- ( ( M e. Mnd /\\ N e. NN0 /\\ X e. Z ) -> ( N .x. X ) e. Z )",
    [
        ("i", "ssid", "", "|- B C_ B"),
        ("a0", "cntzsubm", "b bz",
         f"|- ( ( M e. Mnd /\\ B C_ B ) -> {CB} e. ( SubMnd ` M ) )"),
        ("a1", "mpan2", "i a0"),
        ("s", "eqeltrrid", "cz a1", "|- ( M e. Mnd -> Z e. ( SubMnd ` M ) )"),
        ("c0", "submmulgcl", "t",
         "|- ( ( Z e. ( SubMnd ` M ) /\\ N e. NN0 /\\ X e. Z ) -> "
         "( N .x. X ) e. Z )"),
        ("qed", "syl3an1", "s c0"),
    ],
)

cntrnmz = dict(
    label="cntrnmz", lean="Subgroup.center__le__normalizer", module=SGC,
    text="The center is contained in the normalizer of every set, with the "
    "normalizer as in ~ elnmz .  Mathlib states it for groups.",
    hyps=[HB, HP, HC, HN],
    concl="|- Z C_ N",
    steps=[
        ("zs", "cntrss", "b", f"|- {CNTR} C_ B"),
        ("zb", "eqsstri", "z zs", "|- Z C_ B"),
        ("wb", "sseli", "zb", "|- ( w e. Z -> w e. B )"),
        ("c", "cntri", "b p z",
         "|- ( ( w e. Z /\\ v e. B ) -> ( w .+ v ) = ( v .+ w ) )"),
        ("e", "eleq1d", "c",
         "|- ( ( w e. Z /\\ v e. B ) -> ( ( w .+ v ) e. S <-> "
         "( v .+ w ) e. S ) )"),
        ("r", "ralrimiva", "e",
         "|- ( w e. Z -> A. v e. B ( ( w .+ v ) e. S <-> "
         "( v .+ w ) e. S ) )"),
        ("j", "jca", "wb r"),
        ("n0", "elnmz", "n",
         "|- ( w e. N <-> ( w e. B /\\ A. v e. B ( ( w .+ v ) e. S <-> "
         "( v .+ w ) e. S ) ) )"),
        ("w", "sylibr", "j n0"),
        ("qed", "ssriv", "w"),
    ],
    dvlines=dvs(("v", "w", "x", "y"), ("B", "M", "N", "S", "Z", ".+"))
    + ["$d v w $."],
)

# Centralizer below normalizer, by cancellation.
C0 = f"( M e. Grp /\\ w e. {ZS} )"
C1 = f"( {C0} /\\ v e. B )"
CF = f"( {C1} /\\ ( w .+ v ) e. S )"
CR = f"( {C1} /\\ ( v .+ w ) e. S )"
WV, VW = "( w .+ v )", "( v .+ w )"


def basics(ctx, tag, simp):
    """Returns steps giving the group and both elements in context ` ctx ` ."""
    return [
        (tag + "g", simp[0], "", f"|- ( {ctx} -> M e. Grp )"),
        (tag + "z", simp[1], "", f"|- ( {ctx} -> w e. {ZS} )"),
        (tag + "w", "sselid", "zb " + tag + "z", f"|- ( {ctx} -> w e. B )"),
        (tag + "v", simp[2], "", f"|- ( {ctx} -> v e. B )"),
        (tag + "s", simp[3], "", f"|- ( {ctx} -> {simp[4]} e. S )"),
        (tag + "a", "grpcl", "b p",
         f"|- ( ( M e. Grp /\\ w e. B /\\ v e. B ) -> {WV} e. B )"),
        (tag + "wv", "syl3anc", f"{tag}g {tag}w {tag}v {tag}a"),
        (tag + "b", "grpcl", "b p",
         f"|- ( ( M e. Grp /\\ v e. B /\\ w e. B ) -> {VW} e. B )"),
        (tag + "vw", "syl3anc", f"{tag}g {tag}v {tag}w {tag}b"),
        (tag + "as", "grpass", "b p",
         f"|- ( ( M e. Grp /\\ ( w e. B /\\ v e. B /\\ w e. B ) ) -> "
         f"( {WV} .+ w ) = ( w .+ {VW} ) )"),
        (tag + "ass", "syl13anc", f"{tag}g {tag}w {tag}v {tag}w {tag}as"),
        (tag + "c", "cntzi", "p z",
         f"|- ( ( w e. {ZS} /\\ {simp[4]} e. S ) -> "
         f"( w .+ {simp[4]} ) = ( {simp[4]} .+ w ) )"),
        (tag + "cs", "syl2anc", f"{tag}z {tag}s {tag}c"),
    ]


cntznmz = dict(
    label="cntznmz", lean="Subgroup.centralizer__le__normalizer",
    module=SGCZ,
    text="In a group, the centralizer of a set is contained in its "
    "normalizer, with the normalizer as in ~ elnmz .",
    hyps=[HB, HP, HZ, HN],
    concl=f"|- ( M e. Grp -> {ZS} C_ N )",
    steps=[("zb", "cntzssv", "b z", f"|- {ZS} C_ B")]
    + basics(CF, "f", ("simplll", "simpllr", "simplr", "simpr", WV))
    + [
        # w + ( w + v ) = ( w + v ) + w = w + ( v + w ), cancel w on the left.
        ("fe", "eqtrd", "fcs fass",
         f"|- ( {CF} -> ( w .+ {WV} ) = ( w .+ {VW} ) )"),
        ("fl0", "grplcan", "b p",
         f"|- ( ( M e. Grp /\\ ( {WV} e. B /\\ {VW} e. B /\\ w e. B ) ) -> "
         f"( ( w .+ {WV} ) = ( w .+ {VW} ) <-> {WV} = {VW} ) )"),
        ("fl", "syl13anc", "fg fwv fvw fw fl0"),
        ("fq", "mpbid", "fe fl"),
        ("fqed", "eqeltrrd", "fq fs", f"|- ( {CF} -> {VW} e. S )"),
    ]
    + basics(CR, "r", ("simplll", "simpllr", "simplr", "simpr", VW))
    + [
        # ( w + v ) + w = w + ( v + w ) = ( v + w ) + w, cancel w on the right.
        ("re", "eqtrd", "rass rcs",
         f"|- ( {CR} -> ( {WV} .+ w ) = ( {VW} .+ w ) )"),
        ("rl0", "grprcan", "b p",
         f"|- ( ( M e. Grp /\\ ( {WV} e. B /\\ {VW} e. B /\\ w e. B ) ) -> "
         f"( ( {WV} .+ w ) = ( {VW} .+ w ) <-> {WV} = {VW} ) )"),
        ("rl", "syl13anc", "rg rwv rvw rw rl0"),
        ("rq", "mpbid", "re rl"),
        ("rqed", "eqeltrd", "rq rs", f"|- ( {CR} -> {WV} e. S )"),
        ("ib", "impbida", "fqed rqed",
         f"|- ( {C1} -> ( {WV} e. S <-> {VW} e. S ) )"),
        ("ral", "ralrimiva", "ib",
         f"|- ( {C0} -> A. v e. B ( {WV} e. S <-> {VW} e. S ) )"),
        ("z0", "simpr", "", f"|- ( {C0} -> w e. {ZS} )"),
        ("w0", "sselid", "zb z0", f"|- ( {C0} -> w e. B )"),
        ("n0", "elnmz", "n",
         f"|- ( w e. N <-> ( w e. B /\\ A. v e. B ( {WV} e. S <-> "
         f"{VW} e. S ) ) )"),
        ("j", "sylanbrc", "w0 ral n0"),
        ("jx", "ex", "j"),
        ("qed", "ssrdv", "jx"),
    ],
    dvlines=dvs(("v", "w", "x", "y"), ("B", "M", "N", "S", "Z", ".+"))
    + ["$d v w $."],
)

ALL = [
    cntz0, cntzcntz, cntzcntz3, cntrsscntz, cntzeqbas, cntzcntr, cntzidcl,
    cntridcl, cntzaddcl, cntraddcl, cntzinvcl, cntrinvcl, cntzsubcl,
    cntrsubcl, cntrmulgcl, cntrnmz, cntznmz,
]
