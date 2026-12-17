r"""Finite sums over subsets, differences and conditions, from Mathlib.

Sums are written ` ( G gsum ( k e. A |-> X ) ) ` over a finite index set
` A ` .  Mathlib's ` s.filter p ` becomes ` ( A i^i S ) ` , its
complement ` ( A \ S ) ` , and ` s.erase a ` becomes ` ( A \ { M } ) ` .
"""
AUTHOR = "opus"
FBASIC = "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
FPIECE = "Mathlib.Algebra.BigOperators.Group.Finset.Piecewise"
FRING = "Mathlib.Algebra.BigOperators.Ring.Finset"
FFIELD = "Mathlib.Algebra.BigOperators.Field"
OFIN = "Mathlib.Algebra.Order.BigOperators.Group.Finset"

HB = ("b", "|- B = ( Base ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HM = ("m", "|- .- = ( -g ` G )")
HG = ("g", "|- ( ph -> G e. CMnd )")
HAB = ("g", "|- ( ph -> G e. Abel )")
HA = ("a", "|- ( ph -> A e. Fin )")
HE = ("e", "|- ( ( ph /\\ k e. A ) -> X e. B )")
HC = ("c", "|- ( ph -> C C_ A )")


def dvs(names):
    """Returns the distinct variable lines for the bound variable ` k ` ."""
    return [f"$d k {v} $." for v in names]


def sm(s, x="X", g="G"):
    """Returns the sum of ` x ` over ` s ` in the monoid ` g ` ."""
    return f"( {g} gsum ( k e. {s} |-> {x} ) )"


def clos(t, s, ss, gc, g="G", a="a", ra="ra", b="B", x="X", A="A"):
    """Steps for ` ( ph -> sum over s e. b ) ` from ` ss : s C_ A ` ."""
    return [
        (t + "f0", "ssfi", "",
         f"|- ( ( {A} e. Fin /\\ {s} C_ {A} ) -> {s} e. Fin )"),
        (t + "f", "syl2anc", f"{a} {ss} {t}f0"),
        (t + "r0", "ssralv", "",
         f"|- ( {s} C_ {A} -> ( A. k e. {A} {x} e. {b} -> "
         f"A. k e. {s} {x} e. {b} ) )"),
        (t + "r", "sylc", f"{ss} {ra} {t}r0"),
        (t, "gsummptcl", f"b {gc} {t}f {t}r",
         f"|- ( ph -> {sm(s, x, g)} e. {b} )"),
    ]


D = "( A \\ C )"

# Finset.sum_sdiff.
gsummptsdif = dict(
    label="gsummptsdif", lean="Finset.sum__sdiff", module=FBASIC,
    text="A finite sum in a commutative monoid over a set ` A ` splits "
    "into the sums over a subset ` C ` and over its complement.  Compare "
    "~ gsummptfidmsplit .",
    dvlines=dvs(["A", "B", "C", "G", "ph", ".+"]),
    hyps=[HB, HP, HG, HA, HE, HC],
    concl=f"|- ( ph -> ( {sm(D)} .+ {sm('C')} ) = {sm('A')} )",
    steps=[
        ("d0", "disjdifr", "", f"|- ( {D} i^i C ) = (/)"),
        ("d", "a1i", "d0", f"|- ( ph -> ( {D} i^i C ) = (/) )"),
        ("u0", "undifr", "", f"|- ( C C_ A <-> ( {D} u. C ) = A )"),
        ("u1", "sylib", "c u0"),
        ("u", "eqcomd", "u1"),
        ("s", "gsummptfidmsplit", "b p g a e d u",
         f"|- ( ph -> {sm('A')} = ( {sm(D)} .+ {sm('C')} ) )"),
        ("qed", "eqcomd", "s"),
    ],
)

# Finset.sum_sdiff_eq_sub.
gsummptsdifsub = dict(
    label="gsummptsdifsub", lean="Finset.sum__sdiff__eq__sub",
    module=FBASIC,
    text="A finite sum in an abelian group over the complement of a subset "
    "` C ` of ` A ` is the sum over ` A ` minus the sum over ` C ` .",
    dvlines=dvs(["A", "B", "C", "G", "ph", ".+", ".-"]),
    hyps=[HB, HP, HM, HAB, HA, HE, HC],
    concl=f"|- ( ph -> {sm(D)} = ( {sm('A')} .- {sm('C')} ) )",
    steps=[
        ("ac", "ablcmn", "", "|- ( G e. Abel -> G e. CMnd )"),
        ("gc", "syl", "g ac"),
        ("ag", "ablgrp", "", "|- ( G e. Abel -> G e. Grp )"),
        ("gg", "syl", "g ag"),
        ("s1", "gsummptsdif", "b p gc a e c"),
        ("ra", "ralrimiva", "e"),
        ("tA", "gsummptcl", "b gc a ra", f"|- ( ph -> {sm('A')} e. B )"),
    ] + clos("tC", "C", "c", "gc") + [
        ("dss0", "difss", "", f"|- {D} C_ A"),
        ("dss", "a1i", "dss0", f"|- ( ph -> {D} C_ A )"),
    ] + clos("tD", D, "dss", "gc") + [
        ("bi0", "grpsubadd", "b p m",
         f"|- ( ( G e. Grp /\\ ( {sm('A')} e. B /\\ {sm('C')} e. B /\\ "
         f"{sm(D)} e. B ) ) -> ( ( {sm('A')} .- {sm('C')} ) = {sm(D)} "
         f"<-> ( {sm(D)} .+ {sm('C')} ) = {sm('A')} ) )"),
        ("bi", "syl13anc", "gg tA tC tD bi0"),
        ("r", "mpbird", "s1 bi"),
        ("qed", "eqcomd", "r"),
    ],
)

# Finset.sum_erase_eq_sub.
W = "( A \\ { M } )"
gsummptdifsnsub = dict(
    label="gsummptdifsnsub", lean="Finset.sum__erase__eq__sub",
    module=FBASIC,
    text="Removing an index ` M ` from a finite sum in an abelian group "
    "subtracts its term.  Compare ~ gsumdifsnd .",
    dvlines=dvs(["A", "B", "G", "M", "Y", "ph", ".+", ".-"]),
    hyps=[HB, HP, HM, HAB, HA, HE,
          ("n", "|- ( ph -> M e. A )"), ("y", "|- ( ph -> Y e. B )"),
          ("s", "|- ( ( ph /\\ k = M ) -> X = Y )")],
    concl=f"|- ( ph -> {sm(W)} = ( {sm('A')} .- Y ) )",
    steps=[
        ("ss", "snssd", "n", "|- ( ph -> { M } C_ A )"),
        ("t", "gsummptsdifsub", "b p m g a e ss"),
        ("ac", "ablcmn", "", "|- ( G e. Abel -> G e. CMnd )"),
        ("gc", "syl", "g ac"),
        ("cm", "cmnmnd", "", "|- ( G e. CMnd -> G e. Mnd )"),
        ("gm", "syl", "gc cm"),
        ("v", "gsumsnd", "b gm n y s",
         f"|- ( ph -> {sm('{ M }')} = Y )"),
        ("o", "oveq2d", "v",
         f"|- ( ph -> ( {sm('A')} .- {sm('{ M }')} ) = ( {sm('A')} .- Y ) )"),
        ("qed", "eqtrd", "t o"),
    ],
)

# Finset.add_sum_erase.
gsummptsnadd = dict(
    label="gsummptsnadd", lean="Finset.add__sum__erase", module=FBASIC,
    text="A finite sum in a commutative monoid is the term at an index "
    "` M ` plus the sum over the other indices.  Compare ~ gsumdifsnd , "
    "which adds the term on the right.",
    dvlines=dvs(["A", "B", "G", "M", "Y", "ph", ".+"]),
    hyps=[HB, HP, HG, HA, HE,
          ("n", "|- ( ph -> M e. A )"), ("y", "|- ( ph -> Y e. B )"),
          ("s", "|- ( ( ph /\\ k = M ) -> X = Y )")],
    concl=f"|- ( ph -> ( Y .+ {sm(W)} ) = {sm('A')} )",
    steps=[
        ("ss", "snssd", "n", "|- ( ph -> { M } C_ A )"),
        ("t", "gsummptsdif", "b p g a e ss"),
        ("cm", "cmnmnd", "", "|- ( G e. CMnd -> G e. Mnd )"),
        ("gm", "syl", "g cm"),
        ("v", "gsumsnd", "b gm n y s",
         f"|- ( ph -> {sm('{ M }')} = Y )"),
        ("o", "oveq2d", "v",
         f"|- ( ph -> ( {sm(W)} .+ {sm('{ M }')} ) = ( {sm(W)} .+ Y ) )"),
        ("ra", "ralrimiva", "e"),
        ("dss0", "difss", "", f"|- {W} C_ A"),
        ("dss", "a1i", "dss0", f"|- ( ph -> {W} C_ A )"),
    ] + clos("tD", W, "dss", "g") + [
        ("c0", "cmncom", "b p",
         f"|- ( ( G e. CMnd /\\ Y e. B /\\ {sm(W)} e. B ) -> "
         f"( Y .+ {sm(W)} ) = ( {sm(W)} .+ Y ) )"),
        ("c", "syl3anc", "g y tD c0"),
        ("r", "eqtr4d", "c o"),
        ("qed", "eqtrd", "r t"),
    ],
)

# Finset.sum_filter_add_sum_filter_not.
I = "( A i^i S )"
N = "( A \\ S )"
gsummptindif = dict(
    label="gsummptindif", lean="Finset.sum__filter__add__sum__filter__not",
    module=FBASIC,
    text="A finite sum in a commutative monoid is the sum over the indices "
    "in ` S ` plus the sum over the indices not in ` S ` .",
    dvlines=dvs(["A", "B", "G", "S", "ph", ".+"]),
    hyps=[HB, HP, HG, HA, HE],
    concl=f"|- ( ph -> ( {sm(I)} .+ {sm(N)} ) = {sm('A')} )",
    steps=[
        ("d0", "inindif", "", f"|- ( {I} i^i {N} ) = (/)"),
        ("d", "a1i", "d0", f"|- ( ph -> ( {I} i^i {N} ) = (/) )"),
        ("u0", "inundif", "", f"|- ( {I} u. {N} ) = A"),
        ("u1", "eqcomi", "u0"),
        ("u", "a1i", "u1", f"|- ( ph -> A = ( {I} u. {N} ) )"),
        ("s", "gsummptfidmsplit", "b p g a e d u",
         f"|- ( ph -> {sm('A')} = ( {sm(I)} .+ {sm(N)} ) )"),
        ("qed", "eqcomd", "s"),
    ],
)

# Finset.sum_ite.
IF = "if ( k e. S , X , Y )"
DI = f"( ph /\\ k e. {I} )"
DN = f"( ph /\\ k e. {N} )"
gsummptifsplit = dict(
    label="gsummptifsplit", lean="Finset.sum__ite", module=FPIECE,
    text="A finite sum in a commutative monoid of a conditional term "
    "splits into the sum of the first branch over the indices in ` S ` "
    "and the sum of the second branch over the other indices.",
    dvlines=dvs(["A", "B", "G", "S", "ph", ".+"]),
    hyps=[HB, HP, HG, HA, HE, ("f", "|- ( ( ph /\\ k e. A ) -> Y e. B )")],
    concl=f"|- ( ph -> {sm('A', IF)} = ( {sm(I)} .+ {sm(N, 'Y')} ) )",
    steps=[
        ("ie", "ifcl", "",
         f"|- ( ( X e. B /\\ Y e. B ) -> {IF} e. B )"),
        ("ic", "syl2anc", "e f ie"),
        ("w", "gsummptindif", "b p g a ic",
         f"|- ( ph -> ( {sm(I, IF)} .+ {sm(N, IF)} ) = {sm('A', IF)} )"),
        ("t1", "simpr", "", f"|- ( {DI} -> k e. {I} )"),
        ("t20", "elinel2", "", f"|- ( k e. {I} -> k e. S )"),
        ("t2", "syl", "t1 t20"),
        ("t30", "iftrue", "", f"|- ( k e. S -> {IF} = X )"),
        ("t3", "syl", "t2 t30"),
        ("m1", "mpteq2dva", "t3"),
        ("o1", "oveq2d", "m1",
         f"|- ( ph -> {sm(I, IF)} = {sm(I)} )"),
        ("n1", "simpr", "", f"|- ( {DN} -> k e. {N} )"),
        ("n20", "eldifn", "", f"|- ( k e. {N} -> -. k e. S )"),
        ("n2", "syl", "n1 n20"),
        ("n30", "iffalse", "", f"|- ( -. k e. S -> {IF} = Y )"),
        ("n3", "syl", "n2 n30"),
        ("m2", "mpteq2dva", "n3"),
        ("o2", "oveq2d", "m2",
         f"|- ( ph -> {sm(N, IF)} = {sm(N, 'Y')} )"),
        ("o", "oveq12d", "o1 o2",
         f"|- ( ph -> ( {sm(I, IF)} .+ {sm(N, IF)} ) = "
         f"( {sm(I)} .+ {sm(N, 'Y')} ) )"),
        ("qed", "eqtr3d", "w o"),
    ],
)

# Finset.sum_ite_mem.
IF0 = "if ( k e. S , X , .0. )"
PG = "( +g ` G )"
gsummptifres = dict(
    label="gsummptifres", lean="Finset.sum__ite__mem", module=FPIECE,
    text="A finite sum in a commutative monoid whose terms are zero "
    "outside ` S ` is the sum over the indices in ` S ` .",
    dvlines=dvs(["A", "B", "G", "S", "ph", ".0."]),
    hyps=[HB, HZ, HG, HA, HE],
    concl=f"|- ( ph -> {sm('A', IF0)} = {sm(I)} )",
    steps=[
        ("pe", "eqid", "", f"|- {PG} = {PG}"),
        ("cm", "cmnmnd", "", "|- ( G e. CMnd -> G e. Mnd )"),
        ("gm", "syl", "g cm"),
        ("zc0", "mndidcl", "b z", "|- ( G e. Mnd -> .0. e. B )"),
        ("zc", "syl", "gm zc0"),
        ("zf", "adantr", "zc", "|- ( ( ph /\\ k e. A ) -> .0. e. B )"),
        ("sp", "gsummptifsplit", "b pe g a e zf",
         f"|- ( ph -> {sm('A', IF0)} = ( {sm(I)} {PG} "
         f"{sm(N, '.0.')} ) )"),
        ("nf0", "diffi", "", f"|- ( A e. Fin -> {N} e. Fin )"),
        ("nf", "syl", "a nf0"),
        ("zz0", "gsumz", "z",
         f"|- ( ( G e. Mnd /\\ {N} e. Fin ) -> {sm(N, '.0.')} = .0. )"),
        ("zz", "syl2anc", "gm nf zz0"),
        ("o", "oveq2d", "zz",
         f"|- ( ph -> ( {sm(I)} {PG} {sm(N, '.0.')} ) = "
         f"( {sm(I)} {PG} .0. ) )"),
        ("ra", "ralrimiva", "e"),
        ("iss0", "inss1", "", f"|- {I} C_ A"),
        ("iss", "a1i", "iss0", f"|- ( ph -> {I} C_ A )"),
    ] + clos("tI", I, "iss", "g") + [
        ("r0", "mndrid", "b pe z",
         f"|- ( ( G e. Mnd /\\ {sm(I)} e. B ) -> "
         f"( {sm(I)} {PG} .0. ) = {sm(I)} )"),
        ("r", "syl2anc", "gm tI r0"),
        ("t", "eqtrd", "sp o"),
        ("qed", "eqtrd", "t r"),
    ],
)

# Finset.sum_boole.
IF1 = "if ( k e. S , .1. , .0. )"
gsummptboole = dict(
    label="gsummptboole", lean="Finset.sum__boole", module=FRING,
    text="A finite sum in a ring of terms equal to one on ` S ` and zero "
    "elsewhere is the number of indices in ` S ` , as a multiple of one.",
    dvlines=dvs(["A", "R", "S", "ph", ".0.", ".1.", ".x."]),
    hyps=[("z", "|- .0. = ( 0g ` R )"), ("u", "|- .1. = ( 1r ` R )"),
          ("x", "|- .x. = ( .g ` R )"), ("r", "|- ( ph -> R e. Ring )"),
          HA],
    concl=f"|- ( ph -> {sm('A', IF1, 'R')} = "
    f"( ( # ` {I} ) .x. .1. ) )",
    steps=[
        ("be", "eqid", "", "|- ( Base ` R ) = ( Base ` R )"),
        ("rc0", "ringcmn", "", "|- ( R e. Ring -> R e. CMnd )"),
        ("rc", "syl", "r rc0"),
        ("rm0", "ringmnd", "", "|- ( R e. Ring -> R e. Mnd )"),
        ("rm", "syl", "r rm0"),
        ("uc0", "ringidcl", "be u", "|- ( R e. Ring -> .1. e. ( Base ` R ) )"),
        ("uc", "syl", "r uc0"),
        ("ue", "adantr", "uc",
         "|- ( ( ph /\\ k e. A ) -> .1. e. ( Base ` R ) )"),
        ("t", "gsummptifres", "be z rc a ue",
         f"|- ( ph -> {sm('A', IF1, 'R')} = {sm(I, '.1.', 'R')} )"),
        ("fi0", "infi", "", f"|- ( A e. Fin -> {I} e. Fin )"),
        ("fi", "syl", "a fi0"),
        ("c0", "gsumconst", "be x",
         f"|- ( ( R e. Mnd /\\ {I} e. Fin /\\ .1. e. ( Base ` R ) ) -> "
         f"{sm(I, '.1.', 'R')} = ( ( # ` {I} ) .x. .1. ) )"),
        ("c", "syl3anc", "rm fi uc c0"),
        ("qed", "eqtrd", "t c"),
    ],
)

# Ordered monoids.
OB = ("b", "|- B = ( Base ` M )")
OL = ("l", "|- .<_ = ( le ` M )")
OZ = ("z", "|- .0. = ( 0g ` M )")
OM = ("m", "|- ( ph -> M e. oMnd )")
ON = ("n", "|- ( ph -> M e. CMnd )")
PM = "( +g ` M )"
DD = f"( ph /\\ k e. {D} )"


def osteps():
    """Shared steps: the split, closures and the zero for ordered sums."""
    return [
        ("pe", "eqid", "", f"|- {PM} = {PM}"),
        ("sd", "gsummptsdif", "b pe n a x c",
         f"|- ( ph -> ( {sm(D, 'X', 'M')} {PM} {sm('C', 'X', 'M')} ) = "
         f"{sm('A', 'X', 'M')} )"),
        ("q0", "eldifi", "", f"|- ( k e. {D} -> k e. A )"),
        ("xd", "sylan2", "q0 x", f"|- ( {DD} -> X e. B )"),
        ("fd0", "diffi", "", f"|- ( A e. Fin -> {D} e. Fin )"),
        ("fd", "syl", "a fd0"),
        ("ra", "ralrimiva", "x"),
        ("dss0", "difss", "", f"|- {D} C_ A"),
        ("dss", "a1i", "dss0", f"|- ( ph -> {D} C_ A )"),
    ] + clos("tD", D, "dss", "n", g="M") + clos("tC", "C", "c", "n", g="M") + [
        ("mm0", "omndmnd", "", "|- ( M e. oMnd -> M e. Mnd )"),
        ("mm", "syl", "m mm0"),
        ("zc0", "mndidcl", "b z", "|- ( M e. Mnd -> .0. e. B )"),
        ("zc", "syl", "mm zc0"),
        ("li0", "mndlid", "b pe z",
         f"|- ( ( M e. Mnd /\\ {sm('C', 'X', 'M')} e. B ) -> "
         f"( .0. {PM} {sm('C', 'X', 'M')} ) = {sm('C', 'X', 'M')} )"),
        ("li", "syl2anc", "mm tC li0"),
    ]


SC = sm("C", "X", "M")
SA = sm("A", "X", "M")
SD = sm(D, "X", "M")

# Finset.sum_le_sum_of_subset_of_nonneg.
gsummptssle = dict(
    label="gsummptssle", lean="Finset.sum__le__sum__of__subset__of__nonneg",
    module=OFIN,
    text="In an ordered commutative monoid, a finite sum over a subset "
    "` C ` of ` A ` is at most the sum over ` A ` , if the terms outside "
    "` C ` are nonnegative.  Compare ~ gsumge0 .",
    dvlines=dvs(["A", "B", "C", "M", "ph", ".<_", ".0."]),
    hyps=[OB, OL, OZ, OM, ON, HA, ("x", "|- ( ( ph /\\ k e. A ) -> X e. B )"),
          HC, ("h", f"|- ( {DD} -> .0. .<_ X )")],
    concl=f"|- ( ph -> {SC} .<_ {SA} )",
    steps=osteps() + [
        ("ge", "gsumge0", "b l z m n fd xd h", f"|- ( ph -> .0. .<_ {SD} )"),
        ("ad0", "omndadd", "b l pe",
         f"|- ( ( M e. oMnd /\\ ( .0. e. B /\\ {SD} e. B /\\ {SC} e. B ) "
         f"/\\ .0. .<_ {SD} ) -> ( .0. {PM} {SC} ) .<_ ( {SD} {PM} {SC} ) )"),
        ("ad", "syl131anc", "m zc tD tC ge ad0"),
        ("t", "eqbrtrrd", "li ad"),
        ("qed", "breqtrd", "t sd"),
    ],
)

# Finset.sum_le_sum_of_subset_of_nonpos.
gsummptssge = dict(
    label="gsummptssge", lean="Finset.sum__le__sum__of__subset__of__nonpos",
    module=OFIN,
    text="In an ordered commutative monoid, a finite sum over ` A ` is at "
    "most the sum over a subset ` C ` , if the terms outside ` C ` are "
    "nonpositive.  Compare ~ gsumle0 .",
    dvlines=dvs(["A", "B", "C", "M", "ph", ".<_", ".0."]),
    hyps=[OB, OL, OZ, OM, ON, HA, ("x", "|- ( ( ph /\\ k e. A ) -> X e. B )"),
          HC, ("h", f"|- ( {DD} -> X .<_ .0. )")],
    concl=f"|- ( ph -> {SA} .<_ {SC} )",
    steps=osteps() + [
        ("le", "gsumle0", "b l z m n fd xd h", f"|- ( ph -> {SD} .<_ .0. )"),
        ("ad0", "omndadd", "b l pe",
         f"|- ( ( M e. oMnd /\\ ( {SD} e. B /\\ .0. e. B /\\ {SC} e. B ) "
         f"/\\ {SD} .<_ .0. ) -> ( {SD} {PM} {SC} ) .<_ ( .0. {PM} {SC} ) )"),
        ("ad", "syl131anc", "m tD zc tC le ad0"),
        ("t", "breqtrd", "ad li"),
        ("qed", "eqbrtrrd", "sd t"),
    ],
)

# Finset.single_le_sum.
WI = "( A \\ { I } )"
gsummptsnle = dict(
    label="gsummptsnle", lean="Finset.single__le__sum", module=OFIN,
    text="In an ordered commutative monoid, a term of a finite sum of "
    "nonnegative terms is at most the sum.",
    dvlines=dvs(["A", "B", "I", "M", "Y", "ph", ".<_", ".0."]),
    hyps=[OB, OL, OZ, OM, ON, HA, ("x", "|- ( ( ph /\\ k e. A ) -> X e. B )"),
          ("h", "|- ( ( ph /\\ k e. A ) -> .0. .<_ X )"),
          ("i", "|- ( ph -> I e. A )"), ("y", "|- ( ph -> Y e. B )"),
          ("s", "|- ( ( ph /\\ k = I ) -> X = Y )")],
    concl=f"|- ( ph -> Y .<_ {SA} )",
    steps=[
        ("ss", "snssd", "i", "|- ( ph -> { I } C_ A )"),
        ("q0", "eldifi", "", f"|- ( k e. {WI} -> k e. A )"),
        ("hd", "sylan2", "q0 h", f"|- ( ( ph /\\ k e. {WI} ) -> .0. .<_ X )"),
        ("le", "gsummptssle", "b l z m n a x ss hd",
         f"|- ( ph -> {sm('{ I }', 'X', 'M')} .<_ {SA} )"),
        ("mm0", "omndmnd", "", "|- ( M e. oMnd -> M e. Mnd )"),
        ("mm", "syl", "m mm0"),
        ("v", "gsumsnd", "b mm i y s",
         f"|- ( ph -> {sm('{ I }', 'X', 'M')} = Y )"),
        ("qed", "eqbrtrrd", "v le"),
    ],
)

# Finset.sum_div.
INV = "( ( invr ` R ) ` Y )"
TR = "( .r ` R )"
FX = "( k e. A |-> X )"
gsummptdivr = dict(
    label="gsummptdivr", lean="Finset.sum__div", module=FFIELD,
    text="Dividing a finite sum in a ring by a unit divides each term.  "
    "Compare ~ gsummulc1 .",
    dvlines=dvs(["A", "B", "R", "U", "V", "Y", "ph", "./", ".0."]),
    hyps=[("b", "|- B = ( Base ` R )"), ("z", "|- .0. = ( 0g ` R )"),
          ("u", "|- U = ( Unit ` R )"), ("d", "|- ./ = ( /r ` R )"),
          ("r", "|- ( ph -> R e. Ring )"), ("a", "|- ( ph -> A e. V )"),
          ("y", "|- ( ph -> Y e. U )"),
          ("x", "|- ( ( ph /\\ k e. A ) -> X e. B )"),
          ("n", f"|- ( ph -> {FX} finSupp .0. )")],
    concl=f"|- ( ph -> ( {sm('A', 'X', 'R')} ./ Y ) = "
    f"{sm('A', '( X ./ Y )', 'R')} )",
    steps=[
        ("te", "eqid", "", f"|- {TR} = {TR}"),
        ("ie", "eqid", "", "|- ( invr ` R ) = ( invr ` R )"),
        ("iv0", "ringinvcl", "u ie b",
         f"|- ( ( R e. Ring /\\ Y e. U ) -> {INV} e. B )"),
        ("iv", "syl2anc", "r y iv0"),
        ("mc", "gsummulc1", "b z te r a iv x n",
         f"|- ( ph -> {sm('A', f'( X {TR} {INV} )', 'R')} = "
         f"( {sm('A', 'X', 'R')} {TR} {INV} ) )"),
        ("dv0", "dvrval", "b te u ie d",
         f"|- ( ( X e. B /\\ Y e. U ) -> ( X ./ Y ) = ( X {TR} {INV} ) )"),
        ("ya", "adantr", "y", "|- ( ( ph /\\ k e. A ) -> Y e. U )"),
        ("dk", "syl2anc", "x ya dv0"),
        ("mp", "mpteq2dva", "dk"),
        ("o", "oveq2d", "mp",
         f"|- ( ph -> {sm('A', '( X ./ Y )', 'R')} = "
         f"{sm('A', f'( X {TR} {INV} )', 'R')} )"),
        ("rc0", "ringcmn", "", "|- ( R e. Ring -> R e. CMnd )"),
        ("rc", "syl", "r rc0"),
        ("fe", "eqid", "", f"|- {FX} = {FX}"),
        ("ff", "fmptd", "x fe", f"|- ( ph -> {FX} : A --> B )"),
        ("sc", "gsumcl", "b z rc a ff n",
         f"|- ( ph -> {sm('A', 'X', 'R')} e. B )"),
        ("dv1", "dvrval", "b te u ie d",
         f"|- ( ( {sm('A', 'X', 'R')} e. B /\\ Y e. U ) -> "
         f"( {sm('A', 'X', 'R')} ./ Y ) = ( {sm('A', 'X', 'R')} {TR} {INV} ) )"),
        ("ds", "syl2anc", "sc y dv1"),
        ("t", "eqtrd", "o mc"),
        ("qed", "eqtr4d", "ds t"),
    ],
)

# Finset.sum_union_inter.
U = "( A u. C )"
CD = "( C \\ A )"
AC = "( A i^i C )"
CA = "( C i^i A )"
gsummptunin = dict(
    label="gsummptunin", lean=None, module=FBASIC,
    text="The sum over a union plus the sum over the intersection of two "
    "finite index sets is the sum of the sums over the two sets.  This is "
    "the additive form of Mathlib's product lemma for a union and an "
    "intersection in Finset.Basic.",
    dvlines=dvs(["A", "B", "C", "G", "ph", ".+"]),
    hyps=[HB, HP, HG, HA, ("c", "|- ( ph -> C e. Fin )"),
          ("e", f"|- ( ( ph /\\ k e. {U} ) -> X e. B )")],
    concl=f"|- ( ph -> ( {sm(U)} .+ {sm(AC)} ) = "
    f"( {sm('A')} .+ {sm('C')} ) )",
    steps=[
        ("fu0", "unfi", "", f"|- ( ( A e. Fin /\\ C e. Fin ) -> {U} e. Fin )"),
        ("fu", "syl2anc", "a c fu0"),
        ("d0", "disjdif", "", f"|- ( A i^i {CD} ) = (/)"),
        ("d", "a1i", "d0", f"|- ( ph -> ( A i^i {CD} ) = (/) )"),
        ("u0", "undif2", "", f"|- ( A u. {CD} ) = {U}"),
        ("u1", "eqcomi", "u0"),
        ("u", "a1i", "u1", f"|- ( ph -> {U} = ( A u. {CD} ) )"),
        ("s1", "gsummptfidmsplit", "b p g fu e d u",
         f"|- ( ph -> {sm(U)} = ( {sm('A')} .+ {sm(CD)} ) )"),
        ("ea0", "elun1", "", f"|- ( k e. A -> k e. {U} )"),
        ("ea", "sylan2", "ea0 e", "|- ( ( ph /\\ k e. A ) -> X e. B )"),
        ("ec0", "elun2", "", f"|- ( k e. C -> k e. {U} )"),
        ("ec", "sylan2", "ec0 e", "|- ( ( ph /\\ k e. C ) -> X e. B )"),
        ("s2", "gsummptindif", "b p g c ec",
         f"|- ( ph -> ( {sm(CA)} .+ {sm(CD)} ) = {sm('C')} )"),
        ("ic", "incom", "", f"|- {AC} = {CA}"),
        ("mi0", "mpteq1", "",
         f"|- ( {AC} = {CA} -> ( k e. {AC} |-> X ) = ( k e. {CA} |-> X ) )"),
        ("mi", "ax-mp", "ic mi0"),
        ("oi0", "oveq2i", "mi", f"|- {sm(AC)} = {sm(CA)}"),
        ("oi", "a1i", "oi0", f"|- ( ph -> {sm(AC)} = {sm(CA)} )"),
        ("raa", "ralrimiva", "ea"),
        ("tA", "gsummptcl", "b g a raa", f"|- ( ph -> {sm('A')} e. B )"),
        ("rac", "ralrimiva", "ec"),
        ("iss0", "inss1", "", f"|- {CA} C_ C"),
        ("iss", "a1i", "iss0", f"|- ( ph -> {CA} C_ C )"),
    ] + clos("tI", CA, "iss", "g", a="c", ra="rac", A="C") + [
        ("dss0", "difss", "", f"|- {CD} C_ C"),
        ("dss", "a1i", "dss0", f"|- ( ph -> {CD} C_ C )"),
    ] + clos("tD", CD, "dss", "g", a="c", ra="rac", A="C") + [
        ("l1", "oveq12d", "s1 oi",
         f"|- ( ph -> ( {sm(U)} .+ {sm(AC)} ) = "
         f"( ( {sm('A')} .+ {sm(CD)} ) .+ {sm(CA)} ) )"),
        ("l20", "cmn32", "b p",
         f"|- ( ( G e. CMnd /\\ ( {sm('A')} e. B /\\ {sm(CD)} e. B /\\ "
         f"{sm(CA)} e. B ) ) -> ( ( {sm('A')} .+ {sm(CD)} ) .+ {sm(CA)} ) = "
         f"( ( {sm('A')} .+ {sm(CA)} ) .+ {sm(CD)} ) )"),
        ("l2", "syl13anc", "g tA tD tI l20"),
        ("cm", "cmnmnd", "", "|- ( G e. CMnd -> G e. Mnd )"),
        ("gm", "syl", "g cm"),
        ("l30", "mndass", "b p",
         f"|- ( ( G e. Mnd /\\ ( {sm('A')} e. B /\\ {sm(CA)} e. B /\\ "
         f"{sm(CD)} e. B ) ) -> ( ( {sm('A')} .+ {sm(CA)} ) .+ {sm(CD)} ) = "
         f"( {sm('A')} .+ ( {sm(CA)} .+ {sm(CD)} ) ) )"),
        ("l3", "syl13anc", "gm tA tI tD l30"),
        ("l4", "oveq2d", "s2",
         f"|- ( ph -> ( {sm('A')} .+ ( {sm(CA)} .+ {sm(CD)} ) ) = "
         f"( {sm('A')} .+ {sm('C')} ) )"),
        ("t1", "eqtrd", "l1 l2"),
        ("t2", "eqtrd", "t1 l3"),
        ("qed", "eqtrd", "t2 l4"),
    ],
)

ALL = [gsummptsdif, gsummptsdifsub, gsummptdifsnsub, gsummptsnadd,
       gsummptindif, gsummptifsplit, gsummptifres, gsummptboole,
       gsummptssle, gsummptssge, gsummptsnle, gsummptdivr, gsummptunin]
