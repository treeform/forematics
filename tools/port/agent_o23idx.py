"""Normalizers of the empty set and of intersections, the index of a proper
subgroup and of a kernel (Mathlib's Algebra.Group.Subgroup.Basic and
GroupTheory.Index).  The normalizer is written as in ~ elnmz and the index
as ` ( # ` ( X /. ( G ~QG Y ) ) ) ` ."""
AUTHOR = "opus"
SUBG = "Mathlib.Algebra.Group.Subgroup.Basic"
IDX = "Mathlib.GroupTheory.Index"


def nmz(s, n="N"):
    """Returns the normalizer hypothesis for the set ` s ` ."""
    return (f"|- {n} = {{ x e. X | A. y e. X ( ( x .+ y ) e. {s} <-> "
            f"( y .+ x ) e. {s} ) }}")


def bic(s, a="z", b="w"):
    """Returns the normalizer condition for ` s ` at ` a ` and ` b ` ."""
    return f"( ( {a} .+ {b} ) e. {s} <-> ( {b} .+ {a} ) e. {s} )"


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    return [f"$d {' '.join(bound)} {v} $." for v in names]


nmz0 = dict(
    label="nmz0", lean="Subgroup.normalizer__empty", module=SUBG,
    text="The normalizer of the empty set is the whole base set.",
    hyps=[("n", nmz("(/)"))],
    concl="|- N = X",
    steps=[
        ("a", "noel", "", "|- -. ( x .+ y ) e. (/)"),
        ("b", "noel", "", "|- -. ( y .+ x ) e. (/)"),
        ("c", "2false", "a b"),
        ("d", "rgenw", "c", f"|- A. y e. X {bic('(/)', 'x', 'y')}"),
        ("e", "rgenw", "d",
         f"|- A. x e. X A. y e. X {bic('(/)', 'x', 'y')}"),
        ("f", "rabid2", "",
         f"|- ( X = {{ x e. X | A. y e. X {bic('(/)', 'x', 'y')} }} <-> "
         f"A. x e. X A. y e. X {bic('(/)', 'x', 'y')} )"),
        ("g", "mpbir", "e f"),
        ("qed", "eqtr4i", "n g"),
    ],
    dvlines=["$d x y X $."],
)

ST = "( S i^i T )"
PZ = "z e. ( N i^i M )"
nmzin = dict(
    label="nmzin", lean="Subgroup.inf__normalizer__le__normalizer__inf",
    module=SUBG,
    text="The intersection of the normalizers of two sets is contained in "
    "the normalizer of their intersection.  Mathlib states it for "
    "subgroups.",
    hyps=[("n", nmz("S")), ("m", nmz("T", "M")), ("k", nmz(ST, "K"))],
    concl="|- ( N i^i M ) C_ K",
    steps=[
        ("zn", "elinel1", "", f"|- ( {PZ} -> z e. N )"),
        ("zm", "elinel2", "", f"|- ( {PZ} -> z e. M )"),
        ("en", "elnmz", "n",
         f"|- ( z e. N <-> ( z e. X /\\ A. w e. X {bic('S')} ) )"),
        ("em", "elnmz", "m",
         f"|- ( z e. M <-> ( z e. X /\\ A. w e. X {bic('T')} ) )"),
        ("an", "sylib", "zn en"),
        ("am", "sylib", "zm em"),
        ("zx", "simpld", "an"),
        ("rs", "simprd", "an"),
        ("rt", "simprd", "am"),
        ("rst", "jca", "rs rt"),
        ("r26", "r19.26", "",
         f"|- ( A. w e. X ( {bic('S')} /\\ {bic('T')} ) <-> "
         f"( A. w e. X {bic('S')} /\\ A. w e. X {bic('T')} ) )"),
        ("rr", "sylibr", "rst r26"),
        ("t1", "pm4.38", "",
         f"|- ( ( {bic('S')} /\\ {bic('T')} ) -> "
         "( ( ( z .+ w ) e. S /\\ ( z .+ w ) e. T ) <-> "
         "( ( w .+ z ) e. S /\\ ( w .+ z ) e. T ) ) )"),
        ("t2", "elin", "",
         f"|- ( ( z .+ w ) e. {ST} <-> "
         "( ( z .+ w ) e. S /\\ ( z .+ w ) e. T ) )"),
        ("t3", "elin", "",
         f"|- ( ( w .+ z ) e. {ST} <-> "
         "( ( w .+ z ) e. S /\\ ( w .+ z ) e. T ) )"),
        ("t4", "3bitr4g", "t1 t2 t3",
         f"|- ( ( {bic('S')} /\\ {bic('T')} ) -> {bic(ST)} )"),
        ("t5", "ralimi", "t4",
         f"|- ( A. w e. X ( {bic('S')} /\\ {bic('T')} ) -> "
         f"A. w e. X {bic(ST)} )"),
        ("ri", "syl", "rr t5"),
        ("j", "jca", "zx ri"),
        ("ek", "elnmz", "k",
         f"|- ( z e. K <-> ( z e. X /\\ A. w e. X {bic(ST)} ) )"),
        ("zk", "sylibr", "j ek"),
        ("qed", "ssriv", "zk"),
    ],
    dvlines=dvs(("x", "y", "z", "w"), ("X", ".+", "S", "T", "N", "M", "K"))
    + ["$d x y z w $."],
)

HXX, HY, HZZ = "( # ` X )", "( # ` Y )", "( # ` Z )"
QY = "( # ` ( X /. ( G ~QG Y ) ) )"
QZ = "( # ` ( X /. ( G ~QG Z ) ) )"
PS = ("( ( Y e. ( SubGrp ` G ) /\\ Z e. ( SubGrp ` G ) ) /\\ "
      "( Y C. Z /\\ X e. Fin ) )")


def card(v, tag):
    """Returns steps proving that the finite subgroup ` v ` has a positive
    size."""
    h = f"( # ` {v} )"
    return [
        (tag + "00", "subg0cl", "ze",
         f"|- ( {v} e. ( SubGrp ` G ) -> ( 0g ` G ) e. {v} )"),
        (tag + "01", "syl", f"{tag} {tag}00"),
        (tag + "ne", "ne0d", f"{tag}01"),
        (tag + "n0", "hashnncl", "",
         f"|- ( {v} e. Fin -> ( {h} e. NN <-> {v} =/= (/) ) )"),
        (tag + "n1", "syl", f"{tag}f {tag}n0"),
        (tag + "n", "mpbird", f"{tag}ne {tag}n1"),
        (tag + "r", "nnrpd", f"{tag}n"),
        (tag + "re", "eqid", "", f"|- ( G ~QG {v} ) = ( G ~QG {v} )"),
        (tag + "d0", "lagidxdiv", f"x {tag}re",
         f"|- ( ( {v} e. ( SubGrp ` G ) /\\ X e. Fin ) -> "
         f"( # ` ( X /. ( G ~QG {v} ) ) ) = ( {HXX} / {h} ) )"),
        (tag + "d", "syl2anc", f"{tag} f {tag}d0"),
    ]


lagidxlt = dict(
    label="lagidxlt", lean="Subgroup.index__strictAnti", module=IDX,
    text="In a finite group, the index of a larger subgroup is less than "
    "the index of a properly smaller one.  Compare ~ lagidxle .",
    hyps=[("x", "|- X = ( Base ` G )")],
    concl=f"|- ( {PS} -> {QZ} < {QY} )",
    steps=[
        ("y", "simpll", "", f"|- ( {PS} -> Y e. ( SubGrp ` G ) )"),
        ("z", "simplr", "", f"|- ( {PS} -> Z e. ( SubGrp ` G ) )"),
        ("yz", "simprl", "", f"|- ( {PS} -> Y C. Z )"),
        ("f", "simprr", "", f"|- ( {PS} -> X e. Fin )"),
        ("zs0", "subgss", "x", "|- ( Z e. ( SubGrp ` G ) -> Z C_ X )"),
        ("zs", "syl", "z zs0"),
        ("zf0", "ssfi", "", "|- ( ( X e. Fin /\\ Z C_ X ) -> Z e. Fin )"),
        ("zf", "syl2anc", "f zs zf0"),
        ("yss", "pssss", "", "|- ( Y C. Z -> Y C_ Z )"),
        ("ys", "syl", "yz yss"),
        ("yf0", "ssfi", "", "|- ( ( Z e. Fin /\\ Y C_ Z ) -> Y e. Fin )"),
        ("yf", "syl2anc", "zf ys yf0"),
        ("ze", "eqid", "", "|- ( 0g ` G ) = ( 0g ` G )"),
    ] + card("Y", "y") + card("Z", "z") + [
        ("g0", "subgrcl", "", "|- ( Y e. ( SubGrp ` G ) -> G e. Grp )"),
        ("g", "syl", "y g0"),
        ("xn", "hashfingrpnn", "x g f", f"|- ( {PS} -> {HXX} e. NN )"),
        ("xr", "nnrpd", "xn"),
        ("lt0", "hashpss", "",
         f"|- ( ( Z e. Fin /\\ Y C. Z ) -> {HY} < {HZZ} )"),
        ("lt", "syl2anc", "zf yz lt0"),
        ("dv", "ltdiv2d", "yr zr xr",
         f"|- ( {PS} -> ( {HY} < {HZZ} <-> "
         f"( {HXX} / {HZZ} ) < ( {HXX} / {HY} ) ) )"),
        ("l", "mpbid", "lt dv"),
        ("qed", "3brtr4d", "l zd yd"),
    ],
)

U = "( H |`s ran F )"
K0 = "( `' F \" { ( 0g ` H ) } )"
KU = f"( `' F \" {{ ( 0g ` {U} ) }} )"
QU = f"( G /s ( G ~QG {KU} ) )"
PH = "F e. ( G GrpHom H )"
lagidxker = dict(
    label="lagidxker", lean="Subgroup.index__ker", module=IDX,
    text="The index of the kernel of a group homomorphism is the size of "
    "its range.  Compare ~ lagghmker .",
    hyps=[("b", "|- B = ( Base ` G )")],
    concl=f"|- ( {PH} -> ( # ` ( B /. ( G ~QG {K0} ) ) ) = "
    "( # ` ran F ) )",
    steps=[
        ("r", "ghmrn", "", f"|- ( {PH} -> ran F e. ( SubGrp ` H ) )"),
        ("ss", "ssid", "", "|- ran F C_ ran F"),
        ("ue", "eqid", "", f"|- {U} = {U}"),
        ("rb0", "resghm2b", "ue",
         "|- ( ( ran F e. ( SubGrp ` H ) /\\ ran F C_ ran F ) -> "
         f"( {PH} <-> F e. ( G GrpHom {U} ) ) )"),
        ("rb1", "mpan2", "ss rb0"),
        ("rb2", "syl", "r rb1"),
        ("fu", "ibi", "rb2"),
        ("sb0", "subgbas", "ue",
         f"|- ( ran F e. ( SubGrp ` H ) -> ran F = ( Base ` {U} ) )"),
        ("sb", "syl", "r sb0"),
        ("ze", "eqid", "", f"|- ( 0g ` {U} ) = ( 0g ` {U} )"),
        ("ke", "eqid", "", f"|- {KU} = {KU}"),
        ("qe", "eqid", "", f"|- {QU} = {QU}"),
        ("gi", "gicqusker", "ze fu ke qe sb", f"|- ( {PH} -> {QU} ~=g {U} )"),
        ("bq", "eqid", "", f"|- ( Base ` {QU} ) = ( Base ` {QU} )"),
        ("bu", "eqid", "", f"|- ( Base ` {U} ) = ( Base ` {U} )"),
        ("en0", "gicen", "bq bu",
         f"|- ( {QU} ~=g {U} -> ( Base ` {QU} ) ~~ ( Base ` {U} ) )"),
        ("en", "syl", "gi en0"),
        ("h0", "hasheni", "",
         f"|- ( ( Base ` {QU} ) ~~ ( Base ` {U} ) -> "
         f"( # ` ( Base ` {QU} ) ) = ( # ` ( Base ` {U} ) ) )"),
        ("h", "syl", "en h0"),
        ("qd", "eqidd", "", f"|- ( {PH} -> {QU} = {QU} )"),
        ("bd", "a1i", "b", f"|- ( {PH} -> B = ( Base ` G ) )"),
        ("rv0", "ovex", "", f"|- ( G ~QG {KU} ) e. _V"),
        ("rv", "a1i", "rv0", f"|- ( {PH} -> ( G ~QG {KU} ) e. _V )"),
        ("g", "ghmgrp1", "", f"|- ( {PH} -> G e. Grp )"),
        ("qb", "qusbas", "qd bd rv g",
         f"|- ( {PH} -> ( B /. ( G ~QG {KU} ) ) = ( Base ` {QU} ) )"),
        ("qh", "fveq2d", "qb",
         f"|- ( {PH} -> ( # ` ( B /. ( G ~QG {KU} ) ) ) = "
         f"( # ` ( Base ` {QU} ) ) )"),
        ("sh", "fveq2d", "sb",
         f"|- ( {PH} -> ( # ` ran F ) = ( # ` ( Base ` {U} ) ) )"),
        ("e1", "eqtrd", "qh h"),
        ("e2", "eqtr4d", "e1 sh"),
        ("he", "eqid", "", "|- ( 0g ` H ) = ( 0g ` H )"),
        ("z0", "subg0", "ue he",
         f"|- ( ran F e. ( SubGrp ` H ) -> ( 0g ` H ) = ( 0g ` {U} ) )"),
        ("z1", "syl", "r z0"),
        ("z2", "sneqd", "z1"),
        ("z3", "imaeq2d", "z2", f"|- ( {PH} -> {K0} = {KU} )"),
        ("z4", "oveq2d", "z3",
         f"|- ( {PH} -> ( G ~QG {K0} ) = ( G ~QG {KU} ) )"),
        ("z5", "qseq2d", "z4",
         f"|- ( {PH} -> ( B /. ( G ~QG {K0} ) ) = "
         f"( B /. ( G ~QG {KU} ) ) )"),
        ("z6", "fveq2d", "z5",
         f"|- ( {PH} -> ( # ` ( B /. ( G ~QG {K0} ) ) ) = "
         f"( # ` ( B /. ( G ~QG {KU} ) ) ) )"),
        ("qed", "eqtrd", "z6 e2"),
    ],
)

ALL = [nmz0, nmzin, lagidxlt, lagidxker]
