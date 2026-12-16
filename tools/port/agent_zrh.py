"""The canonical map from the integers into a ring, from Mathlib's casts."""
AUTHOR = "opus"
ICB = "Mathlib.Data.Int.Cast.Basic"
ICL = "Mathlib.Data.Int.Cast.Lemmas"
RID = "Mathlib.Algebra.Ring.Int.Defs"
HL = ("l", "|- L = ( ZRHom ` R )")
HB = ("b", "|- B = ( Base ` R )")
HP = ("p", "|- .+ = ( +g ` R )")
HM = ("m", "|- .- = ( -g ` R )")
HT = ("t", "|- .x. = ( .r ` R )")
HG = ("g", "|- .x. = ( .g ` R )")
HR = ("s", "|- .X. = ( .r ` R )")
HE = ("e", "|- .^ = ( .g ` ( mulGrp ` R ) )")
HD = ("d", "|- .|| = ( ||r ` R )")

MN = "( R e. Ring /\\ M e. ZZ /\\ N e. ZZ )"
NX = "( R e. Ring /\\ N e. ZZ /\\ X e. B )"
NK = "( R e. Ring /\\ N e. ZZ /\\ K e. NN0 )"
RH = "L e. ( ZZring RingHom R )"
GH = "L e. ( ZZring GrpHom R )"
LM = "( L ` M )"
LN = "( L ` N )"
U = "( 1r ` R )"
GR = "( .g ` R )"


def ghm(ante):
    """Steps giving the group homomorphism property under an antecedent."""
    return [
        ("rh", "zrhrhm", "l", f"|- ( R e. Ring -> {RH} )"),
        ("gh0", "rhmghm", "", f"|- ( {RH} -> {GH} )"),
        ("gh", "syl", "rh gh0"),
    ]


zrhadd = dict(
    label="zrhadd", lean="Int.cast__add", module=ICB,
    text="The image of a sum of integers in a ring is the sum of the "
    "images.",
    hyps=[HL, HP],
    concl=f"|- ( {MN} -> ( L ` ( M + N ) ) = ( {LM} .+ {LN} ) )",
    steps=ghm(MN) + [
        ("zb", "zringbas", ""),
        ("zp", "zringplusg", ""),
        ("li", "ghmlin", "zb zp p",
         f"|- ( ( {GH} /\\ M e. ZZ /\\ N e. ZZ ) -> "
         f"( L ` ( M + N ) ) = ( {LM} .+ {LN} ) )"),
        ("qed", "syl3an1", "gh li"),
    ],
)

ZS = "( -g ` ZZring )"
zrhsub = dict(
    label="zrhsub", lean="Int.cast__sub", module=ICB,
    text="The image of a difference of integers in a ring is the "
    "difference of the images.",
    hyps=[HL, HM],
    concl=f"|- ( {MN} -> ( L ` ( M - N ) ) = ( {LM} .- {LN} ) )",
    steps=ghm(MN) + [
        ("zb", "zringbas", ""),
        ("zs", "eqid", "", f"|- {ZS} = {ZS}"),
        ("su", "ghmsub", "zb zs m",
         f"|- ( ( {GH} /\\ M e. ZZ /\\ N e. ZZ ) -> "
         f"( L ` ( M {ZS} N ) ) = ( {LM} .- {LN} ) )"),
        ("s1", "syl3an1", "gh su"),
        ("zz", "zringsub", "zs",
         f"|- ( ( M e. ZZ /\\ N e. ZZ ) -> ( M {ZS} N ) = ( M - N ) )"),
        ("zz3", "3adant1", "zz",
         f"|- ( {MN} -> ( M {ZS} N ) = ( M - N ) )"),
        ("fz", "fveq2d", "zz3",
         f"|- ( {MN} -> ( L ` ( M {ZS} N ) ) = ( L ` ( M - N ) ) )"),
        ("qed", "eqtr3d", "fz s1"),
    ],
)

zrhmul = dict(
    label="zrhmul", lean="Int.cast__mul", module=RID,
    text="The image of a product of integers in a ring is the product of "
    "the images.",
    hyps=[HL, HT],
    concl=f"|- ( {MN} -> ( L ` ( M x. N ) ) = ( {LM} .x. {LN} ) )",
    steps=[
        ("rh", "zrhrhm", "l", f"|- ( R e. Ring -> {RH} )"),
        ("zb", "zringbas", ""),
        ("zm", "zringmulr", ""),
        ("mu", "rhmmul", "zb zm t",
         f"|- ( ( {RH} /\\ M e. ZZ /\\ N e. ZZ ) -> "
         f"( L ` ( M x. N ) ) = ( {LM} .x. {LN} ) )"),
        ("qed", "syl3an1", "rh mu"),
    ],
)

MZ = "( mulGrp ` ZZring )"
MC = "( mulGrp ` CCfld )"
GZ = f"( .g ` {MZ} )"
GC = f"( .g ` {MC} )"
zrhexp = dict(
    label="zrhexp", lean="Int.cast__pow", module=RID,
    text="The image of a power of an integer in a ring is the power of the "
    "image.",
    hyps=[HL, HE],
    concl=f"|- ( {NK} -> ( L ` ( N ^ K ) ) = ( K .^ {LN} ) )",
    steps=[
        ("rh", "zrhrhm", "l", f"|- ( R e. Ring -> {RH} )"),
        ("mzi", "eqid", "", f"|- {MZ} = {MZ}"),
        ("mri", "eqid", "", "|- ( mulGrp ` R ) = ( mulGrp ` R )"),
        ("mh0", "rhmmhm", "mzi mri",
         f"|- ( {RH} -> L e. ( {MZ} MndHom ( mulGrp ` R ) ) )"),
        ("mh", "syl", "rh mh0"),
        ("zb", "zringbas", ""),
        ("mzb", "mgpbas", "mzi zb", f"|- ZZ = ( Base ` {MZ} )"),
        ("gzi", "eqid", "", f"|- {GZ} = {GZ}"),
        ("mg", "mhmmulg", "mzb gzi e",
         f"|- ( ( L e. ( {MZ} MndHom ( mulGrp ` R ) ) /\\ K e. NN0 /\\ "
         f"N e. ZZ ) -> ( L ` ( K {GZ} N ) ) = ( K .^ {LN} ) )"),
        ("r", "simp1", "", f"|- ( {NK} -> R e. Ring )"),
        ("n", "simp2", "", f"|- ( {NK} -> N e. ZZ )"),
        ("k", "simp3", "", f"|- ( {NK} -> K e. NN0 )"),
        ("mh3", "syl", "r mh"),
        ("e1", "syl3anc", "mh3 k n mg"),
        ("zmp", "zringmpg", ""),
        ("zmpc", "eqcomi", "zmp", f"|- {MZ} = ( {MC} |`s ZZ )"),
        ("mci", "eqid", "", f"|- {MC} = {MC}"),
        ("cb", "cnfldbas", ""),
        ("mcb", "mgpbas", "mci cb", f"|- CC = ( Base ` {MC} )"),
        ("zc", "zsscn", ""),
        ("zcb", "sseqtri", "zc mcb", f"|- ZZ C_ ( Base ` {MC} )"),
        ("gci", "eqid", "", f"|- {GC} = {GC}"),
        ("ici", "eqid", "", f"|- ( invg ` {MC} ) = ( invg ` {MC} )"),
        ("c1", "cnfld1", ""),
        ("c1g", "ringidval", "mci c1", f"|- 1 = ( 0g ` {MC} )"),
        ("z1", "zring1", ""),
        ("z1g", "ringidval", "mzi z1", f"|- 1 = ( 0g ` {MZ} )"),
        ("0g", "eqtr3i", "c1g z1g",
         f"|- ( 0g ` {MC} ) = ( 0g ` {MZ} )"),
        ("rs", "ressmulgnn0", "zmpc zcb gci ici 0g",
         f"|- ( ( K e. NN0 /\\ N e. ZZ ) -> ( K {GZ} N ) = ( K {GC} N ) )"),
        ("e2", "syl2anc", "k n rs"),
        ("nc0", "zcn", "", "|- ( N e. ZZ -> N e. CC )"),
        ("nc", "syl", "n nc0"),
        ("ce", "cnfldexp", "",
         f"|- ( ( N e. CC /\\ K e. NN0 ) -> ( K {GC} N ) = ( N ^ K ) )"),
        ("e3", "syl2anc", "nc k ce"),
        ("e4", "eqtrd", "e2 e3"),
        ("e5", "fveq2d", "e4",
         f"|- ( {NK} -> ( L ` ( K {GZ} N ) ) = ( L ` ( N ^ K ) ) )"),
        ("qed", "eqtr3d", "e5 e1"),
    ],
)

zrh2 = dict(
    label="zrh2", lean="Int.cast__two", module=ICB,
    text="The image of the integer two in a ring is one plus one.",
    hyps=[HL, HP, ("u", "|- .1. = ( 1r ` R )")],
    concl="|- ( R e. Ring -> ( L ` 2 ) = ( .1. .+ .1. ) )",
    steps=[
        ("1z", "1z", ""),
        ("ad", "zrhadd", "l p",
         "|- ( ( R e. Ring /\\ 1 e. ZZ /\\ 1 e. ZZ ) -> "
         "( L ` ( 1 + 1 ) ) = ( ( L ` 1 ) .+ ( L ` 1 ) ) )"),
        ("ad2", "mp3an23", "1z 1z ad"),
        ("d2", "df-2", ""),
        ("f2", "fveq2i", "d2", "|- ( L ` 2 ) = ( L ` ( 1 + 1 ) )"),
        ("e1", "eqtrid", "f2 ad2"),
        ("o", "zrh1", "l u", "|- ( R e. Ring -> ( L ` 1 ) = .1. )"),
        ("oo", "oveq12d", "o o",
         "|- ( R e. Ring -> ( ( L ` 1 ) .+ ( L ` 1 ) ) = ( .1. .+ .1. ) )"),
        ("qed", "eqtrd", "e1 oo"),
    ],
)


def nxsteps():
    """Steps splitting the antecedent ( R e. Ring /\\ N e. ZZ /\\ X e. B )."""
    return [
        ("r", "simp1", "", f"|- ( {NX} -> R e. Ring )"),
        ("n", "simp2", "", f"|- ( {NX} -> N e. ZZ )"),
        ("x", "simp3", "", f"|- ( {NX} -> X e. B )"),
        ("ui", "eqid", "", f"|- {U} = {U}"),
        ("u0", "ringidcl", "b ui", f"|- ( R e. Ring -> {U} e. B )"),
        ("u", "syl", "r u0"),
        ("lm", "zrhmulg", "l g ui",
         f"|- ( ( R e. Ring /\\ N e. ZZ ) -> {LN} = ( N .x. {U} ) )"),
        ("lm3", "syl2anc", "r n lm"),
    ]


mulgzrhl = dict(
    label="mulgzrhl", lean="zsmul__eq__mul", module=ICL,
    text="A group multiple in a ring is the product with the image of the "
    "integer, on the left.  Compare ~ zrhmulg and ~ mulgass2 .",
    hyps=[HB, HL, HG, HR],
    concl=f"|- ( {NX} -> ( N .x. X ) = ( {LN} .X. X ) )",
    steps=nxsteps() + [
        ("e1", "oveq1d", "lm3",
         f"|- ( {NX} -> ( {LN} .X. X ) = ( ( N .x. {U} ) .X. X ) )"),
        ("as", "mulgass2", "b g s",
         f"|- ( ( R e. Ring /\\ ( N e. ZZ /\\ {U} e. B /\\ X e. B ) ) -> "
         f"( ( N .x. {U} ) .X. X ) = ( N .x. ( {U} .X. X ) ) )"),
        ("e2", "syl13anc", "r n u x as"),
        ("li", "ringlidm", "b s ui",
         f"|- ( ( R e. Ring /\\ X e. B ) -> ( {U} .X. X ) = X )"),
        ("li2", "syl2anc", "r x li"),
        ("e3", "oveq2d", "li2",
         f"|- ( {NX} -> ( N .x. ( {U} .X. X ) ) = ( N .x. X ) )"),
        ("e4", "3eqtrd", "e1 e2 e3"),
        ("qed", "eqcomd", "e4"),
    ],
)

mulgzrhr = dict(
    label="mulgzrhr", lean="zsmul__eq__mul'", module=ICL,
    text="A group multiple in a ring is the product with the image of the "
    "integer, on the right.  Compare ~ mulgzrhl and ~ mulgass3 .",
    hyps=[HB, HL, HG, HR],
    concl=f"|- ( {NX} -> ( N .x. X ) = ( X .X. {LN} ) )",
    steps=nxsteps() + [
        ("e1", "oveq2d", "lm3",
         f"|- ( {NX} -> ( X .X. {LN} ) = ( X .X. ( N .x. {U} ) ) )"),
        ("as", "mulgass3", "b g s",
         f"|- ( ( R e. Ring /\\ ( N e. ZZ /\\ X e. B /\\ {U} e. B ) ) -> "
         f"( X .X. ( N .x. {U} ) ) = ( N .x. ( X .X. {U} ) ) )"),
        ("e2", "syl13anc", "r n x u as"),
        ("ri", "ringridm", "b s ui",
         f"|- ( ( R e. Ring /\\ X e. B ) -> ( X .X. {U} ) = X )"),
        ("ri2", "syl2anc", "r x ri"),
        ("e3", "oveq2d", "ri2",
         f"|- ( {NX} -> ( N .x. ( X .X. {U} ) ) = ( N .x. X ) )"),
        ("e4", "3eqtrd", "e1 e2 e3"),
        ("qed", "eqcomd", "e4"),
    ],
)

zrhcom = dict(
    label="zrhcom", lean="Int.cast__comm", module=ICL,
    text="The image of an integer in a ring commutes with every element.  "
    "Compare ~ mulgzrhl and ~ mulgzrhr .",
    hyps=[HB, HL, HT],
    concl=f"|- ( {NX} -> ( {LN} .x. X ) = ( X .x. {LN} ) )",
    steps=[
        ("gi", "eqid", "", f"|- {GR} = {GR}"),
        ("a", "mulgzrhl", "b l gi t",
         f"|- ( {NX} -> ( N {GR} X ) = ( {LN} .x. X ) )"),
        ("c", "mulgzrhr", "b l gi t",
         f"|- ( {NX} -> ( N {GR} X ) = ( X .x. {LN} ) )"),
        ("qed", "eqtr3d", "a c"),
    ],
)


def lmn(lab):
    """Steps giving closure of the image of N and the product formula."""
    return [
        ("r", "simp1", "", f"|- ( {MN} -> R e. Ring )"),
        ("m", "simp2", "", f"|- ( {MN} -> M e. ZZ )"),
        ("n", "simp3", "", f"|- ( {MN} -> N e. ZZ )"),
        ("ri", "eqid", "", "|- ( .r ` R ) = ( .r ` R )"),
        ("mu", "zrhmul", "l ri",
         f"|- ( {MN} -> ( L ` ( M x. N ) ) = "
         f"( {LM} ( .r ` R ) {LN} ) )"),
        ("rh", "zrhrhm", "l", f"|- ( R e. Ring -> {RH} )"),
        ("zb", "zringbas", ""),
        ("f0", "rhmf", "zb b", f"|- ( {RH} -> L : ZZ --> B )"),
        ("f", "syl", "rh f0"),
        ("f3", "syl", "r f"),
        ("fv", "ffvelcdm", "",
         f"|- ( ( L : ZZ --> B /\\ {lab} e. ZZ ) -> ( L ` {lab} ) e. B )"),
    ]


zrhmulmulg = dict(
    label="zrhmulmulg", lean="Int.cast__mul__eq__zsmul", module=ICB,
    text="The image of a product of integers in a ring is a group multiple "
    "of the image of the second factor.",
    hyps=[HB, HL, HG],
    concl=f"|- ( {MN} -> ( L ` ( M x. N ) ) = ( M .x. {LN} ) )",
    steps=lmn("N") + [
        ("ln", "syl2anc", "f3 n fv"),
        ("zl", "mulgzrhl", "b l g ri",
         f"|- ( ( R e. Ring /\\ M e. ZZ /\\ {LN} e. B ) -> "
         f"( M .x. {LN} ) = ( {LM} ( .r ` R ) {LN} ) )"),
        ("z3", "syl3anc", "r m ln zl"),
        ("qed", "eqtr4d", "mu z3"),
    ],
)

zrhmulmulgr = dict(
    label="zrhmulmulgr", lean="Int.cast__mul__eq__zsmul'", module=ICB,
    text="The image of a product of integers in a ring is a group multiple "
    "of the image of the first factor.  Compare ~ zrhmulmulg .",
    hyps=[HB, HL, HG],
    concl=f"|- ( {MN} -> ( L ` ( M x. N ) ) = ( N .x. {LM} ) )",
    steps=lmn("M") + [
        ("lm", "syl2anc", "f3 m fv"),
        ("zr", "mulgzrhr", "b l g ri",
         f"|- ( ( R e. Ring /\\ N e. ZZ /\\ {LM} e. B ) -> "
         f"( N .x. {LM} ) = ( {LM} ( .r ` R ) {LN} ) )"),
        ("z3", "syl3anc", "r n lm zr"),
        ("qed", "eqtr4d", "mu z3"),
    ],
)

FR = "F e. ( ZZring RingHom R )"
GRH = "G e. ( ZZring RingHom R )"
ZR = "( ZRHom ` R )"
zrhrhmeq = dict(
    label="zrhrhmeq", lean="RingHom.ext__int", module=ICL,
    text="Any two ring homomorphisms from the integers to a ring are equal.  "
    "Compare ~ zrhrhmb and ~ mulgrhm2 .",
    hyps=[],
    concl=f"|- ( ( {FR} /\\ {GRH} ) -> F = G )",
    steps=[
        ("zi", "eqid", "", f"|- {ZR} = {ZR}"),
        ("a", "simpl", "", f"|- ( ( {FR} /\\ {GRH} ) -> {FR} )"),
        ("b", "simpr", "", f"|- ( ( {FR} /\\ {GRH} ) -> {GRH} )"),
        ("r0", "rhmrcl2", "", f"|- ( {FR} -> R e. Ring )"),
        ("r", "syl", "a r0"),
        ("fb", "zrhrhmb", "zi",
         f"|- ( R e. Ring -> ( {FR} <-> F = {ZR} ) )"),
        ("fb2", "syl", "r fb"),
        ("fe", "mpbid", "a fb2"),
        ("gb", "zrhrhmb", "zi",
         f"|- ( R e. Ring -> ( {GRH} <-> G = {ZR} ) )"),
        ("gb2", "syl", "r gb"),
        ("ge", "mpbid", "b gb2"),
        ("qed", "eqtr4d", "fe ge"),
    ],
)

PS = f"( {MN} /\\ n e. ZZ )"
LNM = "( L ` ( n x. M ) )"
zrhdvds = dict(
    label="zrhdvds", lean="Int.cast__dvd__cast", module=ICL,
    text="If an integer divides another, then its image in a ring divides "
    "the image of the other.",
    hyps=[HL, HD],
    concl=f"|- ( {MN} -> ( M || N -> {LM} .|| {LN} ) )",
    dvlines=["$d n L $.", "$d n M $.", "$d n N $.", "$d n R $.",
             "$d n .|| $."],
    steps=[
        ("bi", "eqid", "", "|- ( Base ` R ) = ( Base ` R )"),
        ("ri", "eqid", "", "|- ( .r ` R ) = ( .r ` R )"),
        ("r", "simpl1", "", f"|- ( {PS} -> R e. Ring )"),
        ("m", "simpl2", "", f"|- ( {PS} -> M e. ZZ )"),
        ("k", "simpr", "", f"|- ( {PS} -> n e. ZZ )"),
        ("rh", "zrhrhm", "l", f"|- ( R e. Ring -> {RH} )"),
        ("zb", "zringbas", ""),
        ("f0", "rhmf", "zb bi",
         f"|- ( {RH} -> L : ZZ --> ( Base ` R ) )"),
        ("f", "syl", "rh f0"),
        ("f3", "syl", "r f"),
        ("fvm", "ffvelcdm", "",
         f"|- ( ( L : ZZ --> ( Base ` R ) /\\ M e. ZZ ) -> "
         f"{LM} e. ( Base ` R ) )"),
        ("lm", "syl2anc", "f3 m fvm"),
        ("fvk", "ffvelcdm", "",
         "|- ( ( L : ZZ --> ( Base ` R ) /\\ n e. ZZ ) -> "
         "( L ` n ) e. ( Base ` R ) )"),
        ("lk", "syl2anc", "f3 k fvk"),
        ("dm", "dvdsrmul", "bi d ri",
         f"|- ( ( {LM} e. ( Base ` R ) /\\ ( L ` n ) e. ( Base ` R ) ) "
         f"-> {LM} .|| ( ( L ` n ) ( .r ` R ) {LM} ) )"),
        ("d1", "syl2anc", "lm lk dm"),
        ("mu", "zrhmul", "l ri",
         f"|- ( ( R e. Ring /\\ n e. ZZ /\\ M e. ZZ ) -> "
         f"{LNM} = ( ( L ` n ) ( .r ` R ) {LM} ) )"),
        ("mu3", "syl3anc", "r k m mu"),
        ("d2", "breqtrrd", "d1 mu3"),
        ("fq", "fveq2", "",
         f"|- ( ( n x. M ) = N -> {LNM} = {LN} )"),
        ("bq", "breq2d", "fq",
         f"|- ( ( n x. M ) = N -> ( {LM} .|| {LNM} <-> {LM} .|| {LN} ) )"),
        ("d3", "syl5ibcom", "d2 bq"),
        ("d4", "rexlimdva", "d3",
         f"|- ( {MN} -> ( E. n e. ZZ ( n x. M ) = N -> {LM} .|| {LN} ) )"),
        ("dv", "divides", "",
         "|- ( ( M e. ZZ /\\ N e. ZZ ) -> "
         "( M || N <-> E. n e. ZZ ( n x. M ) = N ) )"),
        ("dv3", "3adant1", "dv",
         f"|- ( {MN} -> ( M || N <-> E. n e. ZZ ( n x. M ) = N ) )"),
        ("qed", "sylbid", "dv3 d4"),
    ],
)

ALL = [zrhadd, zrhsub, zrhmul, zrhexp, zrh2, mulgzrhl, mulgzrhr, zrhcom,
       zrhmulmulg, zrhmulmulgr, zrhrhmeq, zrhdvds]
