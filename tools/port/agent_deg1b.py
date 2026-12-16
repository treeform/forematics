"""Leading coefficients of the unit polynomial and the variable."""
AUTHOR = "opus"
DDEFS = "Mathlib.Algebra.Polynomial.Degree.Defs"
HP = ("p", "|- P = ( Poly1 ` R )")
HD = ("d", "|- D = ( deg1 ` R )")
HO = ("o", "|- .1. = ( 1r ` R )")
MO = "( Monic1p ` R )"

deg1idldg = dict(
    label="deg1idldg", lean="Polynomial.leadingCoeff__one", module=DDEFS,
    text="The leading coefficient of the unit polynomial over a nonzero "
    "ring is one.  Compare ~ mon1pid .",
    hyps=[HP, HD, HO, ("i", "|- I = ( 1r ` P )")],
    concl="|- ( R e. NzRing -> ( ( coe1 ` I ) ` ( D ` I ) ) = .1. )",
    steps=[
        ("me", "eqid", "", f"|- {MO} = {MO}"),
        ("a", "mon1pid", "p i me d",
         f"|- ( R e. NzRing -> ( I e. {MO} /\\ ( D ` I ) = 0 ) )"),
        ("b", "simpld", "a"),
        ("c", "mon1pldg", "d o me",
         f"|- ( I e. {MO} -> ( ( coe1 ` I ) ` ( D ` I ) ) = .1. )"),
        ("qed", "syl", "b c"),
    ],
)

deg1vr1ldg = dict(
    label="deg1vr1ldg", lean="Polynomial.leadingCoeff__X", module=DDEFS,
    text="The leading coefficient of the variable over a nonzero ring is "
    "one.  Compare ~ vr1mon1p .",
    hyps=[HP, ("x", "|- X = ( var1 ` R )"), HD, HO],
    concl="|- ( R e. NzRing -> ( ( coe1 ` X ) ` ( D ` X ) ) = .1. )",
    steps=[
        ("me", "eqid", "", f"|- {MO} = {MO}"),
        ("a", "vr1mon1p", "p x me", f"|- ( R e. NzRing -> X e. {MO} )"),
        ("c", "mon1pldg", "d o me",
         f"|- ( X e. {MO} -> ( ( coe1 ` X ) ` ( D ` X ) ) = .1. )"),
        ("qed", "syl", "a c"),
    ],
)

DF = "( D ` F )"
MG = "( mulGrp ` Y )"
TY = "( .r ` Y )"
AS = "( algSc ` Y )"
O1 = "( 1r ` R )"
U1 = "( 1r ` Y )"


def mo(v):
    """Returns the induction motive at ` v ` ."""
    return f"( D ` ( {v} .^ F ) ) <_ ( {v} *e {DF} )"


def subst(t, v):
    """Returns steps proving ` ( x = v -> ( mo(x) <-> mo(v) ) ) ` ."""
    return [
        (t + "a", "oveq1", "", f"|- ( x = {v} -> ( x .^ F ) = ( {v} .^ F ) )"),
        (t + "b", "fveq2d", t + "a",
         f"|- ( x = {v} -> ( D ` ( x .^ F ) ) = ( D ` ( {v} .^ F ) ) )"),
        (t + "c", "oveq1", "",
         f"|- ( x = {v} -> ( x *e {DF} ) = ( {v} *e {DF} ) )"),
        (t, "breq12d", f"{t}b {t}c",
         f"|- ( x = {v} -> ( {mo('x')} <-> {mo(v)} ) )"),
    ]


K = f"( ( ph /\\ y e. NN0 ) /\\ {mo('y')} )"
Y1 = "( y + 1 )"
deg1pwle2 = dict(
    label="deg1pwle2", lean="Polynomial.degree__pow__le", module=DDEFS,
    text="The degree of a power of a polynomial is at most the exponent "
    "times the degree, as extended reals.  Compare ~ deg1mulle .",
    hyps=[("y", "|- Y = ( Poly1 ` R )"), HD, ("r", "|- ( ph -> R e. Ring )"),
          ("b", "|- B = ( Base ` Y )"), ("e", f"|- .^ = ( .g ` {MG} )"),
          ("f", "|- ( ph -> F e. B )"), ("n", "|- ( ph -> N e. NN0 )")],
    concl=f"|- ( ph -> {mo('N')} )",
    dvlines=["$d x y $."] + [f"$d x y {v} $." for v in
                              ("B", "D", "F", "N", "R", "Y", ".^", "ph")],
    steps=subst("h0", "0") + subst("hy", "y") + subst("h1", Y1)
    + subst("hn", "N") + [
        ("me", "eqid", "", f"|- {MG} = {MG}"),
        ("mb", "mgpbas", "me b", f"|- B = ( Base ` {MG} )"),
        ("ue", "eqid", "", f"|- {U1} = {U1}"),
        ("ui", "ringidval", "me ue", f"|- {U1} = ( 0g ` {MG} )"),
        ("m0i", "mulg0", "mb ui e", f"|- ( F e. B -> ( 0 .^ F ) = {U1} )"),
        ("m0", "syl", "f m0i"),
        ("ae", "eqid", "", f"|- {AS} = {AS}"),
        ("oe", "eqid", "", f"|- {O1} = {O1}"),
        ("ke", "eqid", "", "|- ( Base ` R ) = ( Base ` R )"),
        ("s1i", "ply1scl1", "y ae oe ue",
         f"|- ( R e. Ring -> ( {AS} ` {O1} ) = {U1} )"),
        ("s1", "syl", "r s1i"),
        ("o1i", "ringidcl", "ke oe",
         f"|- ( R e. Ring -> {O1} e. ( Base ` R ) )"),
        ("o1", "syl", "r o1i"),
        ("sl", "deg1sclle", "d y ke ae",
         f"|- ( ( R e. Ring /\\ {O1} e. ( Base ` R ) ) -> "
         f"( D ` ( {AS} ` {O1} ) ) <_ 0 )"),
        ("sl2", "syl2anc", "r o1 sl"),
        ("f1", "fveq2d", "s1",
         f"|- ( ph -> ( D ` ( {AS} ` {O1} ) ) = ( D ` {U1} ) )"),
        ("dl", "eqbrtrrd", "f1 sl2"),
        ("f2", "fveq2d", "m0",
         f"|- ( ph -> ( D ` ( 0 .^ F ) ) = ( D ` {U1} ) )"),
        ("d0", "eqbrtrd", "f2 dl"),
        ("dx", "deg1xrcl", "d y b", f"|- ( F e. B -> {DF} e. RR* )"),
        ("dxf", "syl", "f dx"),
        ("xz", "xmul02", "", f"|- ( {DF} e. RR* -> ( 0 *e {DF} ) = 0 )"),
        ("xz2", "syl", "dxf xz"),
        ("base", "breqtrrd", "d0 xz2"),
        ("pk", "simpll", "", f"|- ( {K} -> ph )"),
        ("yk", "simplr", "", f"|- ( {K} -> y e. NN0 )"),
        ("ih", "simpr", "", f"|- ( {K} -> {mo('y')} )"),
        ("rk", "syl", "pk r"),
        ("fk", "syl", "pk f"),
        ("yr0", "ply1ring", "y", "|- ( R e. Ring -> Y e. Ring )"),
        ("yr", "syl", "rk yr0"),
        ("mm", "ringmgp", "me", f"|- ( Y e. Ring -> {MG} e. Mnd )"),
        ("mk", "syl", "yr mm"),
        ("te", "eqid", "", f"|- {TY} = {TY}"),
        ("tp", "mgpplusg", "me te", f"|- {TY} = ( +g ` {MG} )"),
        ("p1i", "mulgnn0p1", "mb e tp",
         f"|- ( ( {MG} e. Mnd /\\ y e. NN0 /\\ F e. B ) -> "
         f"( {Y1} .^ F ) = ( ( y .^ F ) {TY} F ) )"),
        ("p1", "syl3anc", "mk yk fk p1i"),
        ("cli", "mulgnn0cl", "mb e",
         f"|- ( ( {MG} e. Mnd /\\ y e. NN0 /\\ F e. B ) -> "
         "( y .^ F ) e. B )"),
        ("cl", "syl3anc", "mk yk fk cli"),
        ("dm", "deg1mulle", "y d rk b te cl fk",
         f"|- ( {K} -> ( D ` ( ( y .^ F ) {TY} F ) ) <_ "
         f"( ( D ` ( y .^ F ) ) +e {DF} ) )"),
        ("q1", "fveq2d", "p1",
         f"|- ( {K} -> ( D ` ( {Y1} .^ F ) ) = "
         f"( D ` ( ( y .^ F ) {TY} F ) ) )"),
        ("c1", "eqbrtrd", "q1 dm"),
        ("xa", "deg1xrcl", "d y b",
         "|- ( ( y .^ F ) e. B -> ( D ` ( y .^ F ) ) e. RR* )"),
        ("xa2", "syl", "cl xa"),
        ("xf", "syl", "fk dx"),
        ("yre", "nn0red", "yk"),
        ("yx", "rexrd", "yre"),
        ("y0", "nn0ge0d", "yk"),
        ("xm", "xmulcl", "",
         f"|- ( ( y e. RR* /\\ {DF} e. RR* ) -> ( y *e {DF} ) e. RR* )"),
        ("xm2", "syl2anc", "yx xf xm"),
        ("la", "xleadd1a", "",
         f"|- ( ( ( ( D ` ( y .^ F ) ) e. RR* /\\ ( y *e {DF} ) e. RR* /\\ "
         f"{DF} e. RR* ) /\\ {mo('y')} ) -> "
         f"( ( D ` ( y .^ F ) ) +e {DF} ) <_ ( ( y *e {DF} ) +e {DF} ) )"),
        ("la2", "syl31anc", "xa2 xm2 xf ih la"),
        ("1x0", "1xr", ""),
        ("1x", "a1i", "1x0", f"|- ( {K} -> 1 e. RR* )"),
        ("010", "0le1", ""),
        ("01", "a1i", "010", f"|- ( {K} -> 0 <_ 1 )"),
        ("yc", "jca", "yx y0", f"|- ( {K} -> ( y e. RR* /\\ 0 <_ y ) )"),
        ("oc", "jca", "1x 01", f"|- ( {K} -> ( 1 e. RR* /\\ 0 <_ 1 ) )"),
        ("dd", "xadddi2r", "",
         "|- ( ( ( y e. RR* /\\ 0 <_ y ) /\\ ( 1 e. RR* /\\ 0 <_ 1 ) /\\ "
         f"{DF} e. RR* ) -> ( ( y +e 1 ) *e {DF} ) = "
         f"( ( y *e {DF} ) +e ( 1 *e {DF} ) ) )"),
        ("dd2", "syl3anc", "yc oc xf dd"),
        ("1r", "1red", "", f"|- ( {K} -> 1 e. RR )"),
        ("re", "rexadd", "",
         "|- ( ( y e. RR /\\ 1 e. RR ) -> ( y +e 1 ) = ( y + 1 ) )"),
        ("re2", "syl2anc", "yre 1r re"),
        ("q2", "oveq1d", "re2",
         f"|- ( {K} -> ( ( y +e 1 ) *e {DF} ) = ( {Y1} *e {DF} ) )"),
        ("ml", "xmullid", "", f"|- ( {DF} e. RR* -> ( 1 *e {DF} ) = {DF} )"),
        ("ml2", "syl", "xf ml"),
        ("q3", "oveq2d", "ml2",
         f"|- ( {K} -> ( ( y *e {DF} ) +e ( 1 *e {DF} ) ) = "
         f"( ( y *e {DF} ) +e {DF} ) )"),
        ("q4", "3eqtr3d", "dd2 q2 q3"),
        ("c2", "breqtrrd", "la2 q4"),
        ("y10", "peano2nn0", "", f"|- ( y e. NN0 -> {Y1} e. NN0 )"),
        ("y1", "syl", "yk y10"),
        ("c3i", "mulgnn0cl", "mb e",
         f"|- ( ( {MG} e. Mnd /\\ {Y1} e. NN0 /\\ F e. B ) -> "
         f"( {Y1} .^ F ) e. B )"),
        ("c3", "syl3anc", "mk y1 fk c3i"),
        ("xb", "deg1xrcl", "d y b",
         f"|- ( ( {Y1} .^ F ) e. B -> ( D ` ( {Y1} .^ F ) ) e. RR* )"),
        ("xb2", "syl", "c3 xb"),
        ("xc", "xaddcld", "xa2 xf"),
        ("xd0", "xaddcld", "xm2 xf"),
        ("xd", "eqeltrd", "q4 xd0"),
        ("step", "xrletrd", "xb2 xc xd c1 c2"),
        ("ind", "nn0indd", "h0 hy h1 hn base step"),
        ("qed", "mpdan", "n ind"),
    ],
)

ALL = [deg1idldg, deg1vr1ldg, deg1pwle2]
