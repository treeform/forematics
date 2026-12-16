"""Finite sums with at most one nonzero term, from Mathlib.

Mathlib's ` Finset.sum_eq_single ` and friends treat a point ` a ` that may
lie outside the index set.  Here the point is ` M ` , the term at ` M ` is
` Y ` (hypothesis ` ( ( ph /\\ k = M ) -> X = Y ) ` ), and the earlier
~ gsummptpt covers the case ` M e. A ` .
"""
AUTHOR = "opus"
FBASIC = "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
HB = ("b", "|- B = ( Base ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
HG = ("g", "|- ( ph -> G e. Mnd )")
HC = ("g", "|- ( ph -> G e. CMnd )")
HA = ("a", "|- ( ph -> A e. V )")
HE = ("e", "|- ( ( ph /\\ k e. A ) -> X e. B )")
HY = ("y", "|- ( ph -> Y e. B )")
HS = ("s", "|- ( ( ph /\\ k = M ) -> X = Y )")
HN = ("n", "|- ( ( ph /\\ k e. ( A \\ { M } ) ) -> X = .0. )")
HY0 = ("h", "|- ( ph -> Y = .0. )")
F = "( k e. A |-> X )"
SUM = f"( G gsum {F} )"
IF = "if ( M e. A , Y , .0. )"
C1 = "( ph /\\ M e. A )"
C2 = "( ph /\\ -. M e. A )"


def dvs(names):
    """Returns the distinct variable lines for the bound variable ` k ` ."""
    return [f"$d k {v} $." for v in names]


DV = dvs(["A", "B", "G", "M", "V", "Y", "ph", ".0."])


def present(name):
    """` ( C1 -> SUM = Y ) ` by ~ gsummptpt under ` M e. A ` ."""
    d = f"( {C1} /\\ k e. A )"
    return [
        ("g1", "adantr", "g", f"|- ( {C1} -> G e. Mnd )"),
        ("a1", "adantr", "a", f"|- ( {C1} -> A e. V )"),
        ("e1", "adantlr", "e", f"|- ( {d} -> X e. B )"),
        ("m1", "simpr", "", f"|- ( {C1} -> M e. A )"),
        ("y1", "adantr", "y", f"|- ( {C1} -> Y e. B )"),
        ("s1", "adantlr", "s", f"|- ( ( {C1} /\\ k = M ) -> X = Y )"),
        ("n1", "adantlr", "n",
         f"|- ( ( {C1} /\\ k e. ( A \\ {{ M }} ) ) -> X = .0. )"),
        (name, "gsummptpt", "b z g1 a1 e1 m1 y1 s1 n1",
         f"|- ( {C1} -> {SUM} = Y )"),
    ]


def absent(name):
    """` ( C2 -> SUM = .0. ) ` by ~ gsummptz under ` -. M e. A ` ."""
    d = f"( {C2} /\\ k e. A )"
    return [
        ("g2", "adantr", "g", f"|- ( {C2} -> G e. Mnd )"),
        ("a2", "adantr", "a", f"|- ( {C2} -> A e. V )"),
        ("dk", "simpr", "", f"|- ( {d} -> k e. A )"),
        ("dm", "simplr", "", f"|- ( {d} -> -. M e. A )"),
        ("dne0", "nelne2", "",
         "|- ( ( k e. A /\\ -. M e. A ) -> k =/= M )"),
        ("dne", "syl2anc", "dk dm dne0"),
        ("dd0", "eldifsn", "",
         "|- ( k e. ( A \\ { M } ) <-> ( k e. A /\\ k =/= M ) )"),
        ("dd", "sylanbrc", "dk dne dd0"),
        ("dp", "simpll", "", f"|- ( {d} -> ph )"),
        ("x2", "syl2anc", "dp dd n"),
        (name, "gsummptz", "z g2 a2 x2"),
    ]


gsummptif = dict(
    label="gsummptif", lean="Finset.sum__eq__ite", module=FBASIC,
    text="A finite sum in a monoid whose terms vanish except possibly at "
    "an index ` M ` is the term at ` M ` if ` M ` is an index, and zero "
    "otherwise.  Compare ~ gsummptpt .",
    dvlines=DV,
    hyps=[HB, HZ, HG, HA, HE, HY, HS, HN],
    concl=f"|- ( ph -> {SUM} = {IF} )",
    steps=present("p1") + [
        ("i1", "iftrue", "", f"|- ( M e. A -> {IF} = Y )"),
        ("j1", "adantl", "i1", f"|- ( {C1} -> {IF} = Y )"),
        ("t1", "eqtr4d", "p1 j1"),
    ] + absent("p2") + [
        ("i2", "iffalse", "", f"|- ( -. M e. A -> {IF} = .0. )"),
        ("j2", "adantl", "i2", f"|- ( {C2} -> {IF} = .0. )"),
        ("t2", "eqtr4d", "p2 j2"),
        ("qed", "pm2.61dan", "t1 t2"),
    ],
)

gsummptpt2 = dict(
    label="gsummptpt2", lean="Finset.sum__eq__single", module=FBASIC,
    text="A finite sum in a monoid whose terms vanish except possibly at "
    "an index ` M ` equals the term at ` M ` , provided that term vanishes "
    "when ` M ` is not an index.  Compare ~ gsummptpt .",
    dvlines=DV,
    hyps=[HB, HZ, HG, HA, HE, HY, HS, HN,
          ("o", "|- ( ( ph /\\ -. M e. A ) -> Y = .0. )")],
    concl=f"|- ( ph -> {SUM} = Y )",
    steps=[
        ("w", "gsummptif", "b z g a e y s n"),
        ("i1", "iftrue", "", f"|- ( M e. A -> {IF} = Y )"),
        ("j1", "adantl", "i1", f"|- ( {C1} -> {IF} = Y )"),
        ("i2", "iffalse", "", f"|- ( -. M e. A -> {IF} = .0. )"),
        ("j2", "adantl", "i2", f"|- ( {C2} -> {IF} = .0. )"),
        ("t2", "eqtr4d", "j2 o"),
        ("v", "pm2.61dan", "j1 t2"),
        ("qed", "eqtrd", "w v"),
    ],
)

# Finset.eq_zero_of_sum_eq_zero.
D = "( ph /\\ k e. A )"
E1 = f"( {D} /\\ k = M )"
E2 = f"( {D} /\\ -. k = M )"
gsummpteq0 = dict(
    label="gsummpteq0", lean="Finset.eq__zero__of__sum__eq__zero",
    module=FBASIC,
    text="If a finite sum in a monoid vanishes and its terms vanish except "
    "possibly at one index, then every term vanishes.",
    dvlines=DV,
    hyps=[HB, HZ, HG, HA, HE, HY, HS, HN,
          ("h", f"|- ( ph -> {SUM} = .0. )")],
    concl="|- ( ( ph /\\ k e. A ) -> X = .0. )",
    steps=present("p1") + [
        ("h1", "adantr", "h", f"|- ( {C1} -> {SUM} = .0. )"),
        ("yz", "eqtr3d", "p1 h1"),
        ("ym", "ex", "yz"),
        ("q1", "simpr", "", f"|- ( {E1} -> k = M )"),
        ("qk", "simplr", "", f"|- ( {E1} -> k e. A )"),
        ("qm", "eqeltrrd", "q1 qk"),
        ("qp", "simpll", "", f"|- ( {E1} -> ph )"),
        ("qy0", "syl", "qp ym"),
        ("qy", "mpd", "qm qy0"),
        ("qx", "syl2anc", "qp q1 s"),
        ("t1", "eqtrd", "qx qy"),
        ("r1", "simplr", "", f"|- ( {E2} -> k e. A )"),
        ("r2", "simpr", "", f"|- ( {E2} -> -. k = M )"),
        ("r3", "neqned", "r2"),
        ("r40", "eldifsn", "",
         "|- ( k e. ( A \\ { M } ) <-> ( k e. A /\\ k =/= M ) )"),
        ("r4", "sylanbrc", "r1 r3 r40"),
        ("rp", "simpll", "", f"|- ( {E2} -> ph )"),
        ("t2", "syl2anc", "rp r4 n"),
        ("qed", "pm2.61dan", "t1 t2"),
    ],
)

# Finset.sum_erase.
W = "( A \\ { M } )"
DW = f"( ph /\\ k e. ( A \\ {W} ) )"
gsummptdifz = dict(
    label="gsummptdifz", lean="Finset.sum__erase", module=FBASIC,
    text="Removing an index whose term vanishes does not change a finite "
    "sum in a commutative monoid.  Compare ~ gsumdifsnd .",
    dvlines=DV,
    hyps=[HB, HZ, HC, HA, HE,
          ("f", f"|- ( ph -> {F} finSupp .0. )"), HS, HY0],
    concl=f"|- ( ph -> ( G gsum ( k e. {W} |-> X ) ) = {SUM} )",
    steps=[
        ("fe", "eqid", "", f"|- {F} = {F}"),
        ("ff", "fmptd", "e fe", f"|- ( ph -> {F} : A --> B )"),
        ("dk", "simpr", "", f"|- ( {DW} -> k e. ( A \\ {W} ) )"),
        ("di", "dfin4", "", f"|- ( A i^i {{ M }} ) = ( A \\ {W} )"),
        ("dk2", "eleqtrrdi", "dk di",
         f"|- ( {DW} -> k e. ( A i^i {{ M }} ) )"),
        ("in2", "inss2", "", "|- ( A i^i { M } ) C_ { M }"),
        ("in3", "sseli", "in2",
         "|- ( k e. ( A i^i { M } ) -> k e. { M } )"),
        ("dk3", "syl", "dk2 in3"),
        ("sn", "elsni", "", "|- ( k e. { M } -> k = M )"),
        ("dkm", "syl", "dk3 sn"),
        ("dp", "simpl", "", f"|- ( {DW} -> ph )"),
        ("dx", "syl2anc", "dp dkm s"),
        ("dy", "adantr", "h", f"|- ( {DW} -> Y = .0. )"),
        ("dz", "eqtrd", "dx dy"),
        ("sp", "suppss2", "dz a", f"|- ( ph -> ( {F} supp .0. ) C_ {W} )"),
        ("rs", "gsumres", "b z g a ff sp f",
         f"|- ( ph -> ( G gsum ( {F} |` {W} ) ) = {SUM} )"),
        ("re0", "difss", "", f"|- {W} C_ A"),
        ("re1", "resmpt", "",
         f"|- ( {W} C_ A -> ( {F} |` {W} ) = ( k e. {W} |-> X ) )"),
        ("re", "ax-mp", "re0 re1"),
        ("ro", "oveq2i", "re",
         f"|- ( G gsum ( {F} |` {W} ) ) = ( G gsum ( k e. {W} |-> X ) )"),
        ("qed", "eqtr3id", "ro rs"),
    ],
)

# Finset.sum_insert_zero.
U = "( A u. { M } )"
FU = f"( k e. {U} |-> X )"
DU = f"( ph /\\ k e. ( {U} \\ A ) )"
gsummptunz = dict(
    label="gsummptunz", lean="Finset.sum__insert__zero", module=FBASIC,
    text="Adding an index whose term vanishes does not change a finite sum "
    "in a commutative monoid.  Compare ~ gsumunsnd .",
    dvlines=DV,
    hyps=[HB, HZ, HC, ("a", "|- ( ph -> A e. Fin )"),
          ("e", f"|- ( ( ph /\\ k e. {U} ) -> X e. B )"), HS, HY0],
    concl=f"|- ( ph -> ( G gsum {FU} ) = {SUM} )",
    steps=[
        ("fe", "eqid", "", f"|- {FU} = {FU}"),
        ("ff", "fmptd", "e fe", f"|- ( ph -> {FU} : {U} --> B )"),
        ("sf0", "snfi", "", "|- { M } e. Fin"),
        ("sf", "a1i", "sf0", "|- ( ph -> { M } e. Fin )"),
        ("uf", "unfid", "a sf"),
        ("z0", "fvex", "", "|- ( 0g ` G ) e. _V"),
        ("z1", "eqeltri", "z z0"),
        ("z2", "a1i", "z1", "|- ( ph -> .0. e. _V )"),
        ("fs", "fsuppmptdm", "fe uf e z2"),
        ("dk", "simpr", "", f"|- ( {DU} -> k e. ( {U} \\ A ) )"),
        ("ss0", "ssid", "", f"|- {U} C_ {U}"),
        ("ss1", "ssundif", "", f"|- ( {U} C_ {U} <-> "
         f"( {U} \\ A ) C_ {{ M }} )"),
        ("ss", "mpbi", "ss0 ss1"),
        ("ss3", "sseli", "ss",
         f"|- ( k e. ( {U} \\ A ) -> k e. {{ M }} )"),
        ("dk3", "syl", "dk ss3"),
        ("sn", "elsni", "", "|- ( k e. { M } -> k = M )"),
        ("dkm", "syl", "dk3 sn"),
        ("dp", "simpl", "", f"|- ( {DU} -> ph )"),
        ("dx", "syl2anc", "dp dkm s"),
        ("dy", "adantr", "h", f"|- ( {DU} -> Y = .0. )"),
        ("dz", "eqtrd", "dx dy"),
        ("sp", "suppss2", "dz uf", f"|- ( ph -> ( {FU} supp .0. ) C_ A )"),
        ("rs", "gsumres", "b z g uf ff sp fs",
         f"|- ( ph -> ( G gsum ( {FU} |` A ) ) = ( G gsum {FU} ) )"),
        ("re0", "ssun1", "", f"|- A C_ {U}"),
        ("re1", "resmpt", "", f"|- ( A C_ {U} -> ( {FU} |` A ) = {F} )"),
        ("re", "ax-mp", "re0 re1"),
        ("ro", "oveq2i", "re", f"|- ( G gsum ( {FU} |` A ) ) = {SUM}"),
        ("qed", "eqtr3di", "rs ro"),
    ],
)

ALL = [gsummptif, gsummptpt2, gsummpteq0, gsummptdifz, gsummptunz]
