"""Determinants: commuting factors, scalar multiples and negation, Mathlib."""
AUTHOR = "opus"
DET = "Mathlib.LinearAlgebra.Matrix.Determinant.Basic"
HA = ("a", "|- A = ( N Mat R )")
HB = ("b", "|- B = ( Base ` A )")
HD = ("d", "|- D = ( N maDet R )")
HT = ("t", "|- .x. = ( .r ` R )")
HX = ("x", "|- .xb = ( .r ` A )")
HG = ("g", "|- G = ( mulGrp ` R )")
HE = ("e", "|- .^ = ( .g ` G )")
KR = "( Base ` R )"
ZR = "( 0g ` R )"
OA = "( 1r ` A )"
SA = "( Scalar ` A )"
FR = "( N e. Fin /\\ R e. Ring )"


def dt(m):
    """Returns the determinant of a matrix term."""
    return f"( D ` {m} )"


def common(ph, cr, m):
    """Returns steps for N e. Fin, R e. Ring and A e. Ring from M e. B."""
    return [
        ("rci", "matrcl", "a b", f"|- ( {m} e. B -> ( N e. Fin /\\ R e. _V ) )"),
        ("rc", "syl", f"{m.lower()}e rci"),
        ("nf", "simpld", "rc", f"|- ( {ph} -> N e. Fin )"),
        ("r", "crngringd", cr, f"|- ( {ph} -> R e. Ring )"),
        ("ari", "matring", "a", f"|- ( {FR} -> A e. Ring )"),
        ("ar", "syl2anc", "nf r ari"),
        ("ke", "eqid", "", f"|- {KR} = {KR}"),
    ]


def mul(name, cr, f, g, ph):
    """Returns a step applying mdetmul to the matrices f and g."""
    return [(name + "i", "mdetmul", "a b d t x",
             f"|- ( ( R e. CRing /\\ {f[0]} e. B /\\ {g[0]} e. B ) -> "
             f"{dt(f'( {f[0]} .xb {g[0]} )')} = "
             f"( {dt(f[0])} .x. {dt(g[0])} ) )"),
            (name, "syl3anc", f"{cr} {f[1]} {g[1]} {name}i")]


def detcl(name, v, ph):
    """Returns steps showing that a determinant is in the base set."""
    return [(name + "i", "mdetcl", "d a b ke",
             f"|- ( ( R e. CRing /\\ {v} e. B ) -> {dt(v)} e. {KR} )"),
            (name, "syl2anc", f"ce {v.lower()}e {name}i")]


P2 = "( R e. CRing /\\ F e. B /\\ G e. B )"
mdetmulcom = dict(
    label="mdetmulcom", lean="Matrix.det__mul__comm", module=DET,
    text="The determinant of a product of two square matrices does not "
    "depend on the order of the factors.",
    hyps=[HA, HB, HD, HT, HX],
    concl=f"|- ( {P2} -> {dt('( F .xb G )')} = {dt('( G .xb F )')} )",
    steps=[
        ("ce", "simp1", "", f"|- ( {P2} -> R e. CRing )"),
        ("fe", "simp2", "", f"|- ( {P2} -> F e. B )"),
        ("ge", "simp3", "", f"|- ( {P2} -> G e. B )"),
        ("ke", "eqid", "", f"|- {KR} = {KR}"),
    ] + mul("m1", "ce", ("F", "fe"), ("G", "ge"), P2)
      + mul("m2", "ce", ("G", "ge"), ("F", "fe"), P2)
      + detcl("df", "F", P2) + detcl("dg", "G", P2) + [
        ("ci", "crngcom", "ke t",
         f"|- ( ( R e. CRing /\\ {dt('F')} e. {KR} /\\ {dt('G')} e. {KR} ) "
         f"-> ( {dt('F')} .x. {dt('G')} ) = ( {dt('G')} .x. {dt('F')} ) )"),
        ("c", "syl3anc", "ce df dg ci"),
        ("s", "eqtrd", "m1 c"),
        ("qed", "eqtr4d", "s m2"),
    ],
)

P3 = "( R e. CRing /\\ ( F e. B /\\ G e. B /\\ H e. B ) )"


def three(lab, lean, text, lhs, rhs, outer, inner, l2, r2, perm):
    """Returns a theorem moving one of three factors of a determinant."""
    (o1, o2), (i1, i2) = outer, inner
    (p1, p2), (q1, q2) = l2, r2
    return dict(
        label=lab, lean=lean, module=DET, text=text,
        hyps=[HA, HB, HD, HT, HX],
        concl=f"|- ( {P3} -> {dt(lhs)} = {dt(rhs)} )",
        steps=[
            ("ce", "simpl", "", f"|- ( {P3} -> R e. CRing )"),
            ("fe", "simpr1", "", f"|- ( {P3} -> F e. B )"),
            ("ge", "simpr2", "", f"|- ( {P3} -> G e. B )"),
            ("he", "simpr3", "", f"|- ( {P3} -> H e. B )"),
        ] + common(P3, "ce", "F") + [
            ("pci", "ringcl", "b x",
             f"|- ( ( A e. Ring /\\ {p1[0]} e. B /\\ {p2[0]} e. B ) -> "
             f"( {p1[0]} .xb {p2[0]} ) e. B )"),
            ("pc", "syl3anc", f"ar {p1[1]} {p2[1]} pci"),
            ("qci", "ringcl", "b x",
             f"|- ( ( A e. Ring /\\ {q1[0]} e. B /\\ {q2[0]} e. B ) -> "
             f"( {q1[0]} .xb {q2[0]} ) e. B )"),
            ("qc", "syl3anc", f"ar {q1[1]} {q2[1]} qci"),
        ] + mul("m1", "ce", o1, o2, P3)
          + mul("m2", "ce", p1, p2, P3)
          + mul("m3", "ce", i1, i2, P3)
          + mul("m4", "ce", q1, q2, P3)
          + detcl("df", "F", P3) + detcl("dg", "G", P3)
          + detcl("dh", "H", P3) + perm + [
            ("s1", "3eqtrd", "m1 m2x c"),
            ("s2", "eqtrd", "m3 m4x"),
            ("qed", "eqtr4d", "s1 s2"),
        ],
    )


DF, DG, DH = dt("F"), dt("G"), dt("H")
mdetmul12 = three(
    "mdetmul12", "Matrix.det__mul__left__comm",
    "The determinant of a threefold product of square matrices is unchanged "
    "when the first two factors are swapped, with the product grouped to "
    "the right.",
    "( F .xb ( G .xb H ) )", "( G .xb ( F .xb H ) )",
    (("F", "fe"), ("( G .xb H )", "pc")),
    (("G", "ge"), ("( F .xb H )", "qc")),
    (("G", "ge"), ("H", "he")), (("F", "fe"), ("H", "he")),
    [
        ("m2x", "oveq2d", "m2",
         f"|- ( {P3} -> ( {DF} .x. {dt('( G .xb H )')} ) = "
         f"( {DF} .x. ( {DG} .x. {DH} ) ) )"),
        ("m4x", "oveq2d", "m4",
         f"|- ( {P3} -> ( {DG} .x. {dt('( F .xb H )')} ) = "
         f"( {DG} .x. ( {DF} .x. {DH} ) ) )"),
        ("c", "crng12d", "ke t ce df dg dh",
         f"|- ( {P3} -> ( {DF} .x. ( {DG} .x. {DH} ) ) = "
         f"( {DG} .x. ( {DF} .x. {DH} ) ) )"),
    ])

mdetmul32 = three(
    "mdetmul32", "Matrix.det__mul__right__comm",
    "The determinant of a threefold product of square matrices is unchanged "
    "when the last two factors are swapped, with the product grouped to "
    "the left.",
    "( ( F .xb G ) .xb H )", "( ( F .xb H ) .xb G )",
    (("( F .xb G )", "pc"), ("H", "he")),
    (("( F .xb H )", "qc"), ("G", "ge")),
    (("F", "fe"), ("G", "ge")), (("F", "fe"), ("H", "he")),
    [
        ("m2x", "oveq1d", "m2",
         f"|- ( {P3} -> ( {dt('( F .xb G )')} .x. {DH} ) = "
         f"( ( {DF} .x. {DG} ) .x. {DH} ) )"),
        ("m4x", "oveq1d", "m4",
         f"|- ( {P3} -> ( {dt('( F .xb H )')} .x. {DG} ) = "
         f"( ( {DF} .x. {DH} ) .x. {DG} ) )"),
        ("c", "crng32d", "ke t ce df dg dh",
         f"|- ( {P3} -> ( ( {DF} .x. {DG} ) .x. {DH} ) = "
         f"( ( {DF} .x. {DH} ) .x. {DG} ) )"),
    ])

PS = "( R e. CRing /\\ M e. B /\\ C e. K )"
CO = f"( C .* {OA} )"
PW = "( ( # ` N ) .^ C )"
DVS = [f"$d i j {v} $." for v in
       ("A", "B", "C", "D", "G", "K", "M", "N", "R", ".*", ".x.", ".^")]
QS = f"( {PS} /\\ ( i e. N /\\ j e. N ) )"
mdetvsca = dict(
    label="mdetvsca", lean="Matrix.det__smul", module=DET,
    text="The determinant of a scalar multiple of a square matrix is the "
    "scalar raised to the size of the matrix times the determinant.",
    hyps=[HA, HB, HD, ("k", "|- K = ( Base ` R )"), HT,
          ("s", "|- .* = ( .s ` A )"), HG, HE],
    concl=f"|- ( {PS} -> {dt('( C .* M )')} = ( {PW} .x. {dt('M')} ) )",
    dvlines=DVS,
    steps=[
        ("ce", "simp1", "", f"|- ( {PS} -> R e. CRing )"),
        ("me", "simp2", "", f"|- ( {PS} -> M e. B )"),
        ("cc", "simp3", "", f"|- ( {PS} -> C e. K )"),
    ] + common(PS, "ce", "M") + [
        ("oe", "eqid", "", f"|- {OA} = {OA}"),
        ("obi", "ringidcl", "b oe", f"|- ( A e. Ring -> {OA} e. B )"),
        ("ob", "syl", "ar obi"),
        ("fr", "jca", "nf r", f"|- ( {PS} -> {FR} )"),
        ("co", "jca", "cc ob", f"|- ( {PS} -> ( C e. K /\\ {OA} e. B ) )"),
        ("sci", "matvscl", "k a b s",
         f"|- ( ( {FR} /\\ ( C e. K /\\ {OA} e. B ) ) -> {CO} e. B )"),
        ("sc", "syl2anc", "fr co sci"),
        # The scalar ring of the matrix algebra is R.
        ("sri", "matsca2", "a", f"|- ( ( N e. Fin /\\ R e. CRing ) -> R = {SA} )"),
        ("sr", "syl2anc", "nf ce sri"),
        ("sb", "fveq2d", "sr", f"|- ( {PS} -> {KR} = ( Base ` {SA} ) )"),
        ("kb", "eqtrid", "k sb", f"|- ( {PS} -> K = ( Base ` {SA} ) )"),
        ("cs", "eleqtrd", "cc kb", f"|- ( {PS} -> C e. ( Base ` {SA} ) )"),
        ("aai", "matassa", "a", "|- ( ( N e. Fin /\\ R e. CRing ) -> A e. AssAlg )"),
        ("aa", "syl2anc", "nf ce aai"),
        ("fe", "eqid", "", f"|- {SA} = {SA}"),
        ("be", "eqid", "", f"|- ( Base ` {SA} ) = ( Base ` {SA} )"),
        ("asi", "assaass", "b fe be s x",
         f"|- ( ( A e. AssAlg /\\ ( C e. ( Base ` {SA} ) /\\ {OA} e. B /\\ "
         f"M e. B ) ) -> ( {CO} .xb M ) = ( C .* ( {OA} .xb M ) ) )"),
        ("as", "syl13anc", "aa cs ob me asi"),
        ("lii", "ringlidm", "b x oe",
         f"|- ( ( A e. Ring /\\ M e. B ) -> ( {OA} .xb M ) = M )"),
        ("li", "syl2anc", "ar me lii"),
        ("li2", "oveq2d", "li",
         f"|- ( {PS} -> ( C .* ( {OA} .xb M ) ) = ( C .* M ) )"),
        ("sa", "eqtrd", "as li2",
         f"|- ( {PS} -> ( {CO} .xb M ) = ( C .* M ) )"),
        # The determinant of the scalar matrix.
        ("p3", "3jca", "nf r cc", f"|- ( {PS} -> ( N e. Fin /\\ R e. Ring /\\ C e. K ) )"),
        ("ze", "eqid", "", f"|- {ZR} = {ZR}"),
        ("eni", "scmatscmide", "a k ze oe s",
         f"|- ( ( ( N e. Fin /\\ R e. Ring /\\ C e. K ) /\\ "
         f"( i e. N /\\ j e. N ) ) -> "
         f"( i {CO} j ) = if ( i = j , C , {ZR} ) )"),
        ("en", "sylan", "p3 eni",
         f"|- ( {QS} -> ( i {CO} j ) = if ( i = j , C , {ZR} ) )"),
        ("al", "ralrimivva", "en",
         f"|- ( {PS} -> A. i e. N A. j e. N "
         f"( i {CO} j ) = if ( i = j , C , {ZR} ) )"),
        ("rn", "jca", "ce nf", f"|- ( {PS} -> ( R e. CRing /\\ N e. Fin ) )"),
        ("sk", "jca", "sc cc", f"|- ( {PS} -> ( {CO} e. B /\\ C e. K ) )"),
        ("ddi", "mdetdiagid", "d a b g ze k e",
         f"|- ( ( ( R e. CRing /\\ N e. Fin ) /\\ ( {CO} e. B /\\ C e. K ) ) "
         f"-> ( A. i e. N A. j e. N ( i {CO} j ) = if ( i = j , C , {ZR} ) "
         f"-> {dt(CO)} = {PW} ) )"),
        ("dd1", "syl2anc", "rn sk ddi"),
        ("dd", "mpd", "al dd1"),
        # Assemble.
    ] + mul("mm", "ce", (CO, "sc"), ("M", "me"), PS) + [
        ("f", "fveq2d", "sa",
         f"|- ( {PS} -> {dt(f'( {CO} .xb M )')} = {dt('( C .* M )')} )"),
        ("oc", "oveq1d", "dd",
         f"|- ( {PS} -> ( {dt(CO)} .x. {dt('M')} ) = ( {PW} .x. {dt('M')} ) )"),
        ("s", "eqtrd", "mm oc"),
        ("qed", "eqtr3d", "f s"),
    ],
)

# The matrix product appears only inside the proof, so it is written out.
RA = "( .r ` A )"
mdetvsca["steps"] = [("x", "eqid", "", f"|- {RA} = {RA}")] + [
    tuple(p.replace(".xb", RA) for p in st) for st in mdetvsca["steps"]]

PN = "( R e. CRing /\\ M e. B )"
IO = "( I ` .1. )"
IF = f"( ( invg ` {SA} ) ` ( 1r ` {SA} ) )"
VS = "( .s ` A )"
mdetneg = dict(
    label="mdetneg", lean="Matrix.det__neg", module=DET,
    text="The determinant of the negative of a square matrix is minus one "
    "raised to the size of the matrix times the determinant, see "
    "~ mdetvsca .",
    hyps=[HA, HB, HD, HT, HG, HE, ("w", "|- W = ( invg ` A )"),
          ("i", "|- I = ( invg ` R )"), ("o", "|- .1. = ( 1r ` R )")],
    concl=f"|- ( {PN} -> {dt('( W ` M )')} = "
    f"( ( ( # ` N ) .^ {IO} ) .x. {dt('M')} ) )",
    steps=[
        ("ce", "simpl", "", f"|- ( {PN} -> R e. CRing )"),
        ("me", "simpr", "", f"|- ( {PN} -> M e. B )"),
    ] + common(PN, "ce", "M") + [
        ("sri", "matsca2", "a", f"|- ( ( N e. Fin /\\ R e. CRing ) -> R = {SA} )"),
        ("sr", "syl2anc", "nf ce sri"),
        ("iv", "fveq2d", "sr",
         f"|- ( {PN} -> ( invg ` R ) = ( invg ` {SA} ) )"),
        ("iv2", "eqtrid", "i iv", f"|- ( {PN} -> I = ( invg ` {SA} ) )"),
        ("on", "fveq2d", "sr",
         f"|- ( {PN} -> ( 1r ` R ) = ( 1r ` {SA} ) )"),
        ("on2", "eqtrid", "o on", f"|- ( {PN} -> .1. = ( 1r ` {SA} ) )"),
        ("sc", "fveq12d", "iv2 on2", f"|- ( {PN} -> {IO} = {IF} )"),
        ("sc2", "oveq1d", "sc",
         f"|- ( {PN} -> ( {IO} {VS} M ) = ( {IF} {VS} M ) )"),
        ("lmi", "matlmod", "a", f"|- ( {FR} -> A e. LMod )"),
        ("lm", "syl2anc", "nf r lmi"),
        ("fe", "eqid", "", f"|- {SA} = {SA}"),
        ("se", "eqid", "", f"|- {VS} = {VS}"),
        ("ue", "eqid", "", f"|- ( 1r ` {SA} ) = ( 1r ` {SA} )"),
        ("ne", "eqid", "", f"|- ( invg ` {SA} ) = ( invg ` {SA} )"),
        ("nvi", "lmodvneg1", "b w fe se ue ne",
         f"|- ( ( A e. LMod /\\ M e. B ) -> ( {IF} {VS} M ) = ( W ` M ) )"),
        ("nv", "syl2anc", "lm me nvi"),
        ("ng", "eqtrd", "sc2 nv", f"|- ( {PN} -> ( {IO} {VS} M ) = ( W ` M ) )"),
        ("dn", "fveq2d", "ng",
         f"|- ( {PN} -> {dt(f'( {IO} {VS} M )')} = {dt('( W ` M )')} )"),
        ("gr", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g1", "syl", "r gr"),
        ("o1i", "ringidcl", "ke o", f"|- ( R e. Ring -> .1. e. {KR} )"),
        ("o1", "syl", "r o1i"),
        ("ici", "grpinvcl", "ke i",
         f"|- ( ( R e. Grp /\\ .1. e. {KR} ) -> {IO} e. {KR} )"),
        ("ic", "syl2anc", "g1 o1 ici"),
        ("vsi", "mdetvsca", "a b d ke t se g e",
         f"|- ( ( R e. CRing /\\ M e. B /\\ {IO} e. {KR} ) -> "
         f"{dt(f'( {IO} {VS} M )')} = "
         f"( ( ( # ` N ) .^ {IO} ) .x. {dt('M')} ) )"),
        ("vs", "syl3anc", "ce me ic vsi"),
        ("qed", "eqtr3d", "dn vs"),
    ],
)

ALL = [mdetmulcom, mdetmul12, mdetmul32, mdetvsca, mdetneg]
