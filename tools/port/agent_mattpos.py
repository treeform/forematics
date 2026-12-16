"""Square matrices: entries of zero and identity, transpose lemmas, Mathlib."""
AUTHOR = "opus"
DEFS = "Mathlib.LinearAlgebra.Matrix.Defs"
DIAG = "Mathlib.Data.Matrix.Diagonal"
HA = ("a", "|- A = ( N Mat R )")
HB = ("b", "|- B = ( Base ` A )")
FR = "( N e. Fin /\\ R e. Ring )"
ZR = "( 0g ` R )"
ZA = "( 0g ` A )"
PA = "( +g ` A )"
WA = "( invg ` A )"
MPO = f"( i e. N , j e. N |-> {ZR} )"
DV = [f"$d i j {v} $." for v in ("A", "N", "R")]

C0 = f"( {FR} /\\ ( I e. N /\\ J e. N ) )"
mat0ov = dict(
    label="mat0ov", lean="Matrix.zero__apply", module=DEFS,
    text="Every entry of the zero matrix is the zero of the ring.",
    hyps=[HA, ("z", "|- .0. = ( 0g ` R )")],
    concl=f"|- ( {C0} -> ( I {ZA} J ) = .0. )",
    dvlines=DV + ["$d i j .0. $."],
    steps=[
        ("m", "mat0op", "a z",
         f"|- ( {FR} -> {ZA} = ( i e. N , j e. N |-> .0. ) )"),
        ("f", "fconstmpo", "",
         "|- ( ( N X. N ) X. { .0. } ) = ( i e. N , j e. N |-> .0. )"),
        ("e", "eqtr4di", "m f",
         f"|- ( {FR} -> {ZA} = ( ( N X. N ) X. {{ .0. }} ) )"),
        ("e2", "adantr", "e",
         f"|- ( {C0} -> {ZA} = ( ( N X. N ) X. {{ .0. }} ) )"),
        ("o", "oveqd", "e2",
         f"|- ( {C0} -> ( I {ZA} J ) = "
         "( I ( ( N X. N ) X. { .0. } ) J ) )"),
        ("zv", "fvexi", "z", "|- .0. e. _V"),
        ("ci", "ovconst2", "zv",
         "|- ( ( I e. N /\\ J e. N ) -> "
         "( I ( ( N X. N ) X. { .0. } ) J ) = .0. )"),
        ("c", "adantl", "ci",
         f"|- ( {C0} -> ( I ( ( N X. N ) X. {{ .0. }} ) J ) = .0. )"),
        ("qed", "eqtrd", "o c"),
    ],
)

H1 = [HA, ("o", "|- .1. = ( 1r ` R )"), ("z", "|- .0. = ( 0g ` R )"),
      ("n", "|- ( ph -> N e. Fin )"), ("r", "|- ( ph -> R e. Ring )"),
      ("i", "|- ( ph -> I e. N )")]
HJ = ("j", "|- ( ph -> J e. N )")
HU = ("u", "|- U = ( 1r ` A )")
mat1ovid = dict(
    label="mat1ovid", lean="Matrix.one__apply__eq", module=DIAG,
    text="A diagonal entry of the identity matrix is the unity of the ring, "
    "see ~ mat1ov .",
    hyps=H1 + [HU],
    concl="|- ( ph -> ( I U I ) = .1. )",
    steps=[
        ("s", "mat1ov", "a o z n r i i u",
         "|- ( ph -> ( I U I ) = if ( I = I , .1. , .0. ) )"),
        ("e", "eqid", "", "|- I = I"),
        ("ti", "iftrue", "", "|- ( I = I -> if ( I = I , .1. , .0. ) = .1. )"),
        ("t", "ax-mp", "e ti"),
        ("qed", "eqtrdi", "s t"),
    ],
)

mat1ovne = dict(
    label="mat1ovne", lean="Matrix.one__apply__ne", module=DIAG,
    text="An entry of the identity matrix off the diagonal is the zero of "
    "the ring, see ~ mat1ov .",
    hyps=H1 + [HJ, HU, ("ne", "|- ( ph -> I =/= J )")],
    concl="|- ( ph -> ( I U J ) = .0. )",
    steps=[
        ("s", "mat1ov", "a o z n r i j u",
         "|- ( ph -> ( I U J ) = if ( I = J , .1. , .0. ) )"),
        ("fi", "ifnefalse", "",
         "|- ( I =/= J -> if ( I = J , .1. , .0. ) = .0. )"),
        ("f", "syl", "ne fi"),
        ("qed", "eqtrd", "s f"),
    ],
)

mat1ovne2 = dict(
    label="mat1ovne2", lean="Matrix.one__apply__ne'", module=DIAG,
    text="An entry of the identity matrix off the diagonal is the zero of "
    "the ring, with the inequality reversed, see ~ mat1ovne .",
    hyps=H1 + [HJ, HU, ("ne", "|- ( ph -> J =/= I )")],
    concl="|- ( ph -> ( I U J ) = .0. )",
    steps=[
        ("n2", "necomd", "ne", "|- ( ph -> I =/= J )"),
        ("qed", "mat1ovne", "a o z n r i j u n2"),
    ],
)

mattpos0 = dict(
    label="mattpos0", lean="Matrix.transpose__zero", module=DEFS,
    text="The transpose of the zero matrix is the zero matrix.",
    hyps=[HA, ("z", "|- .0. = ( 0g ` A )")],
    concl=f"|- ( {FR} -> tpos .0. = .0. )",
    dvlines=DV,
    steps=[
        ("ze", "eqid", "", f"|- {ZR} = {ZR}"),
        ("m", "mat0op", "a ze", f"|- ( {FR} -> {ZA} = {MPO} )"),
        ("m2", "eqtrid", "z m", f"|- ( {FR} -> .0. = {MPO} )"),
        ("t", "tposeqd", "m2", f"|- ( {FR} -> tpos .0. = tpos {MPO} )"),
        ("me", "eqid", "", f"|- {MPO} = {MPO}"),
        ("tm", "tposmpo", "me",
         f"|- tpos {MPO} = ( j e. N , i e. N |-> {ZR} )"),
        ("f1", "fconstmpo", "",
         f"|- ( ( N X. N ) X. {{ {ZR} }} ) = "
         f"( j e. N , i e. N |-> {ZR} )"),
        ("f2", "fconstmpo", "",
         f"|- ( ( N X. N ) X. {{ {ZR} }} ) = {MPO}"),
        ("sw", "eqtr3i", "f1 f2",
         f"|- ( j e. N , i e. N |-> {ZR} ) = {MPO}"),
        ("tm2", "eqtri", "tm sw", f"|- tpos {MPO} = {MPO}"),
        ("t2", "eqtrdi", "t tm2", f"|- ( {FR} -> tpos .0. = {MPO} )"),
        ("qed", "eqtr4d", "t2 m2"),
    ],
)

HP = ("p", "|- .+ = ( +g ` A )")
XY = "( X e. B /\\ Y e. B )"
PR = "( +g ` R )"
mattposadd = dict(
    label="mattposadd", lean="Matrix.transpose__add", module=DEFS,
    text="The transpose of a sum of matrices is the sum of the transposes.",
    hyps=[HA, HB, HP],
    concl=f"|- ( {XY} -> tpos ( X .+ Y ) = ( tpos X .+ tpos Y ) )",
    steps=[
        ("q", "eqid", "", f"|- {PR} = {PR}"),
        ("s1", "matplusg2", "a b p q",
         f"|- ( {XY} -> ( X .+ Y ) = ( X oF {PR} Y ) )"),
        ("s2", "tposeqd", "s1",
         f"|- ( {XY} -> tpos ( X .+ Y ) = tpos ( X oF {PR} Y ) )"),
        ("s3", "oftpos", "",
         f"|- ( {XY} -> tpos ( X oF {PR} Y ) = "
         f"( tpos X oF {PR} tpos Y ) )"),
        ("txi", "mattposcl", "a b", "|- ( X e. B -> tpos X e. B )"),
        ("tx", "adantr", "txi", f"|- ( {XY} -> tpos X e. B )"),
        ("tyi", "mattposcl", "a b", "|- ( Y e. B -> tpos Y e. B )"),
        ("ty", "adantl", "tyi", f"|- ( {XY} -> tpos Y e. B )"),
        ("s4i", "matplusg2", "a b p q",
         f"|- ( ( tpos X e. B /\\ tpos Y e. B ) -> ( tpos X .+ tpos Y ) = "
         f"( tpos X oF {PR} tpos Y ) )"),
        ("s4", "syl2anc", "tx ty s4i"),
        ("s5", "eqtrd", "s2 s3"),
        ("qed", "eqtr4d", "s5 s4"),
    ],
)


def basics(ph, x, r):
    """Returns steps giving N e. Fin and A e. Grp from X e. B and a ring."""
    return [
        ("rci", "matrcl", "a b",
         f"|- ( {x} e. B -> ( N e. Fin /\\ R e. _V ) )"),
        ("rc", "syl", f"{x.lower()}e rci"),
        ("nf", "simpld", "rc", f"|- ( {ph} -> N e. Fin )"),
        ("gi", "matgrp", "a", f"|- ( {FR} -> A e. Grp )"),
        ("g", "syl2anc", f"nf {r} gi"),
    ]


HW = ("w", "|- W = ( invg ` A )")
P1 = "( R e. Ring /\\ X e. B )"
mattposinvg = dict(
    label="mattposinvg", lean="Matrix.transpose__neg", module=DEFS,
    text="The transpose of the negative of a matrix is the negative of the "
    "transpose.",
    hyps=[HA, HB, HW],
    concl="|- ( ( R e. Ring /\\ X e. B ) -> tpos ( W ` X ) = ( W ` tpos X ) )",
    steps=[
        ("re", "simpl", "", f"|- ( {P1} -> R e. Ring )"),
        ("xe", "simpr", "", f"|- ( {P1} -> X e. B )"),
    ] + basics(P1, "X", "re") + [
        ("pe", "eqid", "", f"|- {PA} = {PA}"),
        ("ue", "eqid", "", f"|- {ZA} = {ZA}"),
        ("txi", "mattposcl", "a b", "|- ( X e. B -> tpos X e. B )"),
        ("tx", "syl", "xe txi"),
        ("wxi", "grpinvcl", "b w",
         "|- ( ( A e. Grp /\\ X e. B ) -> ( W ` X ) e. B )"),
        ("wx", "syl2anc", "g xe wxi"),
        ("twxi", "mattposcl", "a b",
         "|- ( ( W ` X ) e. B -> tpos ( W ` X ) e. B )"),
        ("twx", "syl", "wx twxi"),
        ("ki", "grpinvid1", "b pe ue w",
         f"|- ( ( A e. Grp /\\ tpos X e. B /\\ tpos ( W ` X ) e. B ) -> "
         f"( ( W ` tpos X ) = tpos ( W ` X ) <-> "
         f"( tpos X {PA} tpos ( W ` X ) ) = {ZA} ) )"),
        ("k", "syl3anc", "g tx twx ki"),
        ("adi", "mattposadd", "a b pe",
         f"|- ( ( X e. B /\\ ( W ` X ) e. B ) -> "
         f"tpos ( X {PA} ( W ` X ) ) = ( tpos X {PA} tpos ( W ` X ) ) )"),
        ("ad", "syl2anc", "xe wx adi"),
        ("rii", "grprinv", "b pe ue w",
         f"|- ( ( A e. Grp /\\ X e. B ) -> ( X {PA} ( W ` X ) ) = {ZA} )"),
        ("ri", "syl2anc", "g xe rii"),
        ("rt", "tposeqd", "ri",
         f"|- ( {P1} -> tpos ( X {PA} ( W ` X ) ) = tpos {ZA} )"),
        ("zi", "mattpos0", "a ue", f"|- ( {FR} -> tpos {ZA} = {ZA} )"),
        ("z", "syl2anc", "nf re zi"),
        ("s1", "eqtr3d", "ad rt",
         f"|- ( {P1} -> ( tpos X {PA} tpos ( W ` X ) ) = tpos {ZA} )"),
        ("s", "eqtrd", "s1 z"),
        ("e", "mpbird", "s k"),
        ("qed", "eqcomd", "e"),
    ],
)

P3 = "( R e. Ring /\\ X e. B /\\ Y e. B )"
WY = f"( {WA} ` Y )"
WTY = f"( {WA} ` tpos Y )"
mattpossub = dict(
    label="mattpossub", lean="Matrix.transpose__sub", module=DEFS,
    text="The transpose of a difference of matrices is the difference of "
    "the transposes.",
    hyps=[HA, HB, ("m", "|- .- = ( -g ` A )")],
    concl=f"|- ( {P3} -> tpos ( X .- Y ) = ( tpos X .- tpos Y ) )",
    steps=[
        ("re", "simp1", "", f"|- ( {P3} -> R e. Ring )"),
        ("xe", "simp2", "", f"|- ( {P3} -> X e. B )"),
        ("ye", "simp3", "", f"|- ( {P3} -> Y e. B )"),
    ] + basics(P3, "X", "re") + [
        ("pe", "eqid", "", f"|- {PA} = {PA}"),
        ("we", "eqid", "", f"|- {WA} = {WA}"),
        ("gsi", "grpsubval", "b pe we m",
         f"|- ( {XY} -> ( X .- Y ) = ( X {PA} {WY} ) )"),
        ("gs", "syl2anc", "xe ye gsi"),
        ("s1", "tposeqd", "gs",
         f"|- ( {P3} -> tpos ( X .- Y ) = tpos ( X {PA} {WY} ) )"),
        ("wyi", "grpinvcl", "b we",
         f"|- ( ( A e. Grp /\\ Y e. B ) -> {WY} e. B )"),
        ("wy", "syl2anc", "g ye wyi"),
        ("adi", "mattposadd", "a b pe",
         f"|- ( ( X e. B /\\ {WY} e. B ) -> tpos ( X {PA} {WY} ) = "
         f"( tpos X {PA} tpos {WY} ) )"),
        ("ad", "syl2anc", "xe wy adi"),
        ("ngi", "mattposinvg", "a b we",
         f"|- ( ( R e. Ring /\\ Y e. B ) -> tpos {WY} = {WTY} )"),
        ("ng", "syl2anc", "re ye ngi"),
        ("ng2", "oveq2d", "ng",
         f"|- ( {P3} -> ( tpos X {PA} tpos {WY} ) = "
         f"( tpos X {PA} {WTY} ) )"),
        ("txi", "mattposcl", "a b", "|- ( X e. B -> tpos X e. B )"),
        ("tx", "syl", "xe txi"),
        ("tyi", "mattposcl", "a b", "|- ( Y e. B -> tpos Y e. B )"),
        ("ty", "syl", "ye tyi"),
        ("g2i", "grpsubval", "b pe we m",
         f"|- ( ( tpos X e. B /\\ tpos Y e. B ) -> ( tpos X .- tpos Y ) = "
         f"( tpos X {PA} {WTY} ) )"),
        ("g2", "syl2anc", "tx ty g2i"),
        ("s2", "3eqtrd", "s1 ad ng2"),
        ("qed", "eqtr4d", "s2 g2"),
    ],
)

mattpos11 = dict(
    label="mattpos11", lean="Matrix.transpose__inj", module=DEFS,
    text="Two matrices are equal if and only if their transposes are equal.",
    hyps=[HA, HB],
    concl=f"|- ( {XY} -> ( tpos X = tpos Y <-> X = Y ) )",
    steps=[
        ("xi", "mattpostpos", "a b", "|- ( X e. B -> tpos tpos X = X )"),
        ("x", "adantr", "xi", f"|- ( {XY} -> tpos tpos X = X )"),
        ("yi", "mattpostpos", "a b", "|- ( Y e. B -> tpos tpos Y = Y )"),
        ("y", "adantl", "yi", f"|- ( {XY} -> tpos tpos Y = Y )"),
        ("e", "eqeq12d", "x y",
         f"|- ( {XY} -> ( tpos tpos X = tpos tpos Y <-> X = Y ) )"),
        ("ti", "tposeq", "",
         "|- ( tpos X = tpos Y -> tpos tpos X = tpos tpos Y )"),
        ("t", "a1i", "ti",
         f"|- ( {XY} -> ( tpos X = tpos Y -> tpos tpos X = tpos tpos Y ) )"),
        ("d1", "sylibd", "t e"),
        ("ui", "tposeq", "", "|- ( X = Y -> tpos X = tpos Y )"),
        ("u", "a1i", "ui", f"|- ( {XY} -> ( X = Y -> tpos X = tpos Y ) )"),
        ("qed", "impbid", "d1 u"),
    ],
)

PM = "( R e. Ring /\\ M e. B )"


def eqconst(c, cl, tp):
    """Returns steps for tpos M = c <-> M = c, given closure and tpos c."""
    return [
        ("re", "simpl", "", f"|- ( {PM} -> R e. Ring )"),
        ("me", "simpr", "", f"|- ( {PM} -> M e. B )"),
        ("rci", "matrcl", "a b", "|- ( M e. B -> ( N e. Fin /\\ R e. _V ) )"),
        ("rc", "syl", "me rci"),
        ("nf", "simpld", "rc", f"|- ( {PM} -> N e. Fin )"),
    ] + cl + [
        ("ci", "syl2anc", "nf re cli"),
        ("ii", "mattpos11", "a b",
         f"|- ( ( M e. B /\\ {c} e. B ) -> "
         f"( tpos M = tpos {c} <-> M = {c} ) )"),
        ("i", "syl2anc", "me ci ii"),
        tp,
        ("t", "syl2anc", "nf re ti"),
        ("e", "eqeq2d", "t",
         f"|- ( {PM} -> ( tpos M = tpos {c} <-> tpos M = {c} ) )"),
        ("qed", "bitr3d", "e i"),
    ]


mattposeq0 = dict(
    label="mattposeq0", lean="Matrix.transpose__eq__zero", module=DEFS,
    text="A matrix is the zero matrix if and only if its transpose is the "
    "zero matrix.",
    hyps=[HA, HB, ("z", "|- .0. = ( 0g ` A )")],
    concl=f"|- ( {PM} -> ( tpos M = .0. <-> M = .0. ) )",
    steps=eqconst(".0.", [
        ("gi", "matgrp", "a", f"|- ( {FR} -> A e. Grp )"),
        ("zc", "grpidcl", "b z", "|- ( A e. Grp -> .0. e. B )"),
        ("cli", "syl", "gi zc"),
    ], ("ti", "mattpos0", "a z", f"|- ( {FR} -> tpos .0. = .0. )")),
)

mattposeq1 = dict(
    label="mattposeq1", lean="Matrix.transpose__eq__one", module=DIAG,
    text="A matrix is the identity matrix if and only if its transpose is "
    "the identity matrix.",
    hyps=[HA, HB, ("o", "|- .1. = ( 1r ` A )")],
    concl=f"|- ( {PM} -> ( tpos M = .1. <-> M = .1. ) )",
    steps=eqconst(".1.", [
        ("gi", "matring", "a", f"|- ( {FR} -> A e. Ring )"),
        ("zc", "ringidcl", "b o", "|- ( A e. Ring -> .1. e. B )"),
        ("cli", "syl", "gi zc"),
    ], ("ti", "mattpos1", "a o", f"|- ( {FR} -> tpos .1. = .1. )")),
)

ALL = [mat0ov, mat1ovid, mat1ovne, mat1ovne2, mattpos0, mattposadd,
       mattposinvg, mattpossub, mattpos11, mattposeq0, mattposeq1]
