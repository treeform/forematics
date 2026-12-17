"""Signs of permutations and even permutations, from Mathlib."""
AUTHOR = "opus"
SIGN = "Mathlib.GroupTheory.Perm.Sign"
ALT = "Mathlib.GroupTheory.SpecificGroups.Alternating"
HS = ("s", "|- S = ( SymGrp ` D )")
HN = ("n", "|- N = ( pmSgn ` D )")
HP = ("p", "|- P = ( Base ` S )")
HT = ("t", "|- T = ran ( pmTrsp ` D )")
F1O = "-1-1-onto->"
PM = "{ 1 , -u 1 }"
E = "( pmEven ` D )"


def sub(steps, ph):
    """Replaces the placeholder antecedent ph in step formulas."""
    out = []
    for s in steps:
        if len(s) > 3:
            toks = [ph if t == "ph" else t for t in s[3].split(" ")]
            s = s[:3] + (" ".join(toks),)
        out.append(s)
    return out


def ran(name, f, ante):
    """Returns steps proving ( ante -> ( N ` f ) e. CC ) and the range."""
    return [
        (name + "q", "fveq2i", "s", "|- ( Base ` S ) = "
         "( Base ` ( SymGrp ` D ) )"),
        (name + "pq", "eqtri", f"p {name}q"),
        (name + "ri", "psgnran", f"{name}pq n",
         f"|- ( ( D e. Fin /\\ {f} e. P ) -> ( N ` {f} ) e. {PM} )"),
    ]


PRCC = [
    ("k1", "ax-1cn", "", "|- 1 e. CC"),
    ("k2", "neg1cn", "", "|- -u 1 e. CC"),
    ("prci", "prssi", "", f"|- ( ( 1 e. CC /\\ -u 1 e. CC ) -> {PM} C_ CC )"),
    ("prcc", "mp2an", "k1 k2 prci"),
]

C2 = "( D e. Fin /\\ F e. P )"
NF = "( N ` F )"
psgnsq = dict(
    label="psgnsq", lean=None, module=SIGN,
    text="The square of the sign of a permutation is 1.  This is "
    "Int.units__mul__self in Lean's Mathlib (Mathlib.Data.Int.Order.Units) for "
    "the values of the sign.",
    hyps=[HS, HN, HP],
    concl=f"|- ( {C2} -> ( {NF} x. {NF} ) = 1 )",
    steps=ran("r", "F", C2) + [
        ("el", "elpri", "", f"|- ( {NF} e. {PM} -> ( {NF} = 1 \\/ {NF} = -u 1 ) )"),
        ("i1", "id", "", f"|- ( {NF} = 1 -> {NF} = 1 )"),
        ("o1", "oveq12d", "i1 i1",
         f"|- ( {NF} = 1 -> ( {NF} x. {NF} ) = ( 1 x. 1 ) )"),
        ("t1", "1t1e1", "", "|- ( 1 x. 1 ) = 1"),
        ("a1", "eqtrdi", "o1 t1"),
        ("i2", "id", "", f"|- ( {NF} = -u 1 -> {NF} = -u 1 )"),
        ("o2", "oveq12d", "i2 i2",
         f"|- ( {NF} = -u 1 -> ( {NF} x. {NF} ) = ( -u 1 x. -u 1 ) )"),
        ("t2", "neg1mulneg1e1", "", "|- ( -u 1 x. -u 1 ) = 1"),
        ("a2", "eqtrdi", "o2 t2"),
        ("ja", "jaoi", "a1 a2"),
        ("j2", "syl", "el ja"),
        ("qed", "syl", "rri j2"),
    ],
)

psgnabs = dict(
    label="psgnabs", lean="Equiv.Perm.sign__abs", module=SIGN,
    text="The absolute value of the sign of a permutation is 1.",
    hyps=[HS, HN, HP],
    concl=f"|- ( {C2} -> ( abs ` {NF} ) = 1 )",
    steps=ran("r", "F", C2) + [
        ("el", "elpri", "", f"|- ( {NF} e. {PM} -> ( {NF} = 1 \\/ {NF} = -u 1 ) )"),
        ("o1", "fveq2", "", f"|- ( {NF} = 1 -> ( abs ` {NF} ) = ( abs ` 1 ) )"),
        ("t1", "abs1", "", "|- ( abs ` 1 ) = 1"),
        ("a1", "eqtrdi", "o1 t1"),
        ("o2", "fveq2", "",
         f"|- ( {NF} = -u 1 -> ( abs ` {NF} ) = ( abs ` -u 1 ) )"),
        ("c1", "ax-1cn", "", "|- 1 e. CC"),
        ("ani", "absneg", "", "|- ( 1 e. CC -> ( abs ` -u 1 ) = ( abs ` 1 ) )"),
        ("an", "ax-mp", "c1 ani"),
        ("t2", "eqtri", "an t1"),
        ("a2", "eqtrdi", "o2 t2"),
        ("ja", "jaoi", "a1 a2"),
        ("j2", "syl", "el ja"),
        ("qed", "syl", "rri j2"),
    ],
)

C3 = "( D e. Fin /\\ F e. P /\\ G e. P )"
NG = "( N ` G )"


def conj(left, right, inner, lean, label, text):
    """Returns a theorem on the sign of a conjugate.

    The conjugate is ( ( left o. F ) o. right ), inner = ( left o. F )."""
    cf = f"( {inner} o. {right} )"
    return dict(
        label=label, lean=lean, module=SIGN, text=text,
        hyps=[HS, HN, HP],
        concl=f"|- ( {C3} -> ( N ` {cf} ) = {NF} )",
        steps=sub([
            ("df", "simp1", "", "|- ( ph -> D e. Fin )"),
            ("fp", "simp2", "", "|- ( ph -> F e. P )"),
            ("gp", "simp3", "", "|- ( ph -> G e. P )"),
            ("bfi", "symgbasf1o", "s p", f"|- ( F e. P -> F : D {F1O} D )"),
            ("bf", "syl", "fp bfi"),
            ("bgi", "symgbasf1o", "s p", f"|- ( G e. P -> G : D {F1O} D )"),
            ("bg", "syl", "gp bgi"),
            ("cgi", "f1ocnv", "", f"|- ( G : D {F1O} D -> `' G : D {F1O} D )"),
            ("cg", "syl", "bg cgi"),
            ("ebi", "elsymgbas", "s p",
             f"|- ( D e. Fin -> ( `' G e. P <-> `' G : D {F1O} D ) )"),
            ("eb", "syl", "df ebi"),
            ("cp", "mpbird", "cg eb"),
            ("ini", "f1oco", "",
             f"|- ( ( {left} : D {F1O} D /\\ F : D {F1O} D ) -> "
             f"{inner} : D {F1O} D )"),
            ("in", "syl2anc", ("bg" if left == "G" else "cg") + " bf ini"),
            ("eii", "elsymgbas", "s p",
             f"|- ( D e. Fin -> ( {inner} e. P <-> {inner} : D {F1O} D ) )"),
            ("ei", "syl", "df eii"),
            ("ip", "mpbird", "in ei"),
            ("c1i", "psgnco", "s n p",
             f"|- ( ( D e. Fin /\\ {inner} e. P /\\ {right} e. P ) -> "
             f"( N ` {cf} ) = ( ( N ` {inner} ) x. ( N ` {right} ) ) )"),
            ("c1", "syl3anc",
             "df ip " + ("cp" if right == "`' G" else "gp") + " c1i"),
            ("c2i", "psgnco", "s n p",
             f"|- ( ( D e. Fin /\\ {left} e. P /\\ F e. P ) -> "
             f"( N ` {inner} ) = ( ( N ` {left} ) x. {NF} ) )"),
            ("c2", "syl3anc",
             "df " + ("gp" if left == "G" else "cp") + " fp c2i"),
            ("c3i", "psgninv", "s n p",
             f"|- ( ( D e. Fin /\\ G e. P ) -> ( N ` `' G ) = {NG} )"),
            ("c3", "syl2anc", "df gp c3i"),
        ] + ([
            ("c2b", "oveq1d", "c3",
             f"|- ( ph -> ( ( N ` `' G ) x. {NF} ) = ( {NG} x. {NF} ) )"),
            ("c2c", "eqtrd", "c2 c2b"),
            ("c4", "oveq1d", "c2c",
             f"|- ( ph -> ( ( N ` {inner} ) x. ( N ` {right} ) ) = "
             f"( ( {NG} x. {NF} ) x. {NG} ) )"),
        ] if left == "`' G" else [
            ("c4", "oveq12d", "c2 c3",
             f"|- ( ph -> ( ( N ` {inner} ) x. ( N ` {right} ) ) = "
             f"( ( {NG} x. {NF} ) x. {NG} ) )"),
        ]) + ran("r", "F", "ph") + PRCC + [
            ("rf", "syl2anc", "df fp rri"),
            ("cf", "sselid", "prcc rf", f"|- ( ph -> {NF} e. CC )"),
            ("rgi", "psgnran", "rpq n",
             f"|- ( ( D e. Fin /\\ G e. P ) -> {NG} e. {PM} )"),
            ("rg", "syl2anc", "df gp rgi"),
            ("cgc", "sselid", "prcc rg", f"|- ( ph -> {NG} e. CC )"),
            ("c5i", "mul32", "",
             f"|- ( ( {NG} e. CC /\\ {NF} e. CC /\\ {NG} e. CC ) -> "
             f"( ( {NG} x. {NF} ) x. {NG} ) = "
             f"( ( {NG} x. {NG} ) x. {NF} ) )"),
            ("c5", "syl3anc", "cgc cf cgc c5i"),
            ("c6i", "psgnsq", "s n p",
             f"|- ( ( D e. Fin /\\ G e. P ) -> ( {NG} x. {NG} ) = 1 )"),
            ("c6", "syl2anc", "df gp c6i"),
            ("c7", "oveq1d", "c6",
             f"|- ( ph -> ( ( {NG} x. {NG} ) x. {NF} ) = ( 1 x. {NF} ) )"),
            ("c8i", "mullid", "", f"|- ( {NF} e. CC -> ( 1 x. {NF} ) = {NF} )"),
            ("c8", "syl", "cf c8i"),
            ("e1", "3eqtrd", "c1 c4 c5"),
            ("qed", "3eqtrd", "e1 c7 c8"),
        ], C3),
    )


psgnconj = conj(
    "G", "`' G", "( G o. F )", "Equiv.Perm.sign__symm__trans__trans",
    "psgnconj",
    "A permutation and its conjugate have the same sign.  Mathlib states "
    "this for a conjugating bijection between two types, here both are ` D ` .")
psgnconj2 = conj(
    "`' G", "G", "( `' G o. F )", "Equiv.Perm.sign__trans__trans__symm",
    "psgnconj2",
    "A permutation and its conjugate by an inverse have the same sign.  "
    "Mathlib states this for a conjugating bijection between two types, here "
    "both are ` D ` .")

C4 = "( D e. Fin /\\ F e. T /\\ G e. T )"
SB = "( Base ` ( SymGrp ` D ) )"
SN = "( pmSgn ` D )"
FG = "( F o. G )"
EQS = [
    ("es", "eqid", "", "|- ( SymGrp ` D ) = ( SymGrp ` D )"),
    ("eb", "eqid", "", f"|- {SB} = {SB}"),
    ("en", "eqid", "", f"|- {SN} = {SN}"),
]
pmtrcoevpm = dict(
    label="pmtrcoevpm",
    lean="Equiv.Perm.mul__mem__alternatingGroup__of__isSwap", module=ALT,
    text="The composition of two transpositions is an even permutation.  "
    "Compare ~ pmtrodpm .",
    hyps=[HT],
    concl=f"|- ( {C4} -> {FG} e. {E} )",
    steps=sub(EQS + [
        ("df", "simp1", "", "|- ( ph -> D e. Fin )"),
        ("ft", "simp2", "", "|- ( ph -> F e. T )"),
        ("gt", "simp3", "", "|- ( ph -> G e. T )"),
        ("ss", "symgtrf", "t es eb", f"|- T C_ {SB}"),
        ("fb", "sselid", "ss ft", f"|- ( ph -> F e. {SB} )"),
        ("gb", "sselid", "ss gt", f"|- ( ph -> G e. {SB} )"),
        ("ep", "eqid", "", "|- ( +g ` ( SymGrp ` D ) ) = "
         "( +g ` ( SymGrp ` D ) )"),
        ("cli", "symgcl", "es eb ep",
         f"|- ( ( F e. {SB} /\\ G e. {SB} ) -> "
         f"( F ( +g ` ( SymGrp ` D ) ) G ) e. {SB} )"),
        ("cl", "syl2anc", "fb gb cli"),
        ("ovi", "symgov", "es eb ep",
         f"|- ( ( F e. {SB} /\\ G e. {SB} ) -> "
         f"( F ( +g ` ( SymGrp ` D ) ) G ) = {FG} )"),
        ("ov", "syl2anc", "fb gb ovi"),
        ("cb", "eqeltrrd", "ov cl"),
        ("coi", "psgnco", "es en eb",
         f"|- ( ( D e. Fin /\\ F e. {SB} /\\ G e. {SB} ) -> "
         f"( {SN} ` {FG} ) = ( ( {SN} ` F ) x. ( {SN} ` G ) ) )"),
        ("co", "syl3anc", "df fb gb coi"),
        ("nfi", "psgnpmtr", "es t en", f"|- ( F e. T -> ( {SN} ` F ) = -u 1 )"),
        ("nf", "syl", "ft nfi"),
        ("ngi", "psgnpmtr", "es t en", f"|- ( G e. T -> ( {SN} ` G ) = -u 1 )"),
        ("ng", "syl", "gt ngi"),
        ("m1", "oveq12d", "nf ng",
         f"|- ( ph -> ( ( {SN} ` F ) x. ( {SN} ` G ) ) = ( -u 1 x. -u 1 ) )"),
        ("mm", "neg1mulneg1e1", "", "|- ( -u 1 x. -u 1 ) = 1"),
        ("m2", "eqtrdi", "m1 mm"),
        ("n1", "eqtrd", "co m2"),
        ("j", "jca", "cb n1",
         f"|- ( ph -> ( {FG} e. {SB} /\\ ( {SN} ` {FG} ) = 1 ) )"),
        ("ebi", "psgnevpmb", "es eb en",
         f"|- ( D e. Fin -> ( {FG} e. {E} <-> "
         f"( {FG} e. {SB} /\\ ( {SN} ` {FG} ) = 1 ) ) )"),
        ("eb2", "syl", "df ebi"),
        ("qed", "mpbird", "j eb2"),
    ], C4),
)

C5 = "( D e. Fin /\\ W e. Word T )"
GW = "( S gsum W )"
gsmtrevpmb = dict(
    label="gsmtrevpmb",
    lean="Equiv.Perm.prod__list__swap__mem__alternatingGroup__iff__even__length",
    module=ALT,
    text="A composition of transpositions is even if and only if the number "
    "of transpositions is even.",
    hyps=[HS, HT],
    concl=f"|- ( {C5} -> ( {GW} e. {E} <-> 2 || ( # ` W ) ) )",
    steps=sub([
        ("df", "simpl", "", "|- ( ph -> D e. Fin )"),
        ("wt", "simpr", "", "|- ( ph -> W e. Word T )"),
        ("eb", "eqid", "", "|- ( Base ` S ) = ( Base ` S )"),
        ("en", "eqid", "", f"|- {SN} = {SN}"),
        ("ebi", "psgnevpmb", "s eb en",
         f"|- ( D e. Fin -> ( {GW} e. {E} <-> "
         f"( {GW} e. ( Base ` S ) /\\ ( {SN} ` {GW} ) = 1 ) ) )"),
        ("e1", "syl", "df ebi"),
        ("gci", "gsmtrcl", "s eb t",
         f"|- ( ( D e. Fin /\\ W e. Word T ) -> {GW} e. ( Base ` S ) )"),
        ("b2", "biantrurd", "gci",
         f"|- ( ph -> ( ( {SN} ` {GW} ) = 1 <-> "
         f"( {GW} e. ( Base ` S ) /\\ ( {SN} ` {GW} ) = 1 ) ) )"),
        ("e2", "bitr4d", "e1 b2"),
        ("pv", "psgnvalii", "s t en",
         f"|- ( ( D e. Fin /\\ W e. Word T ) -> "
         f"( {SN} ` {GW} ) = ( -u 1 ^ ( # ` W ) ) )"),
        ("pe", "eqeq1d", "pv",
         f"|- ( ph -> ( ( {SN} ` {GW} ) = 1 <-> "
         "( -u 1 ^ ( # ` W ) ) = 1 ) )"),
        ("lci", "lencl", "", "|- ( W e. Word T -> ( # ` W ) e. NN0 )"),
        ("lc", "syl", "wt lci"),
        ("lz", "nn0zd", "lc"),
        ("mi", "m1exp1", "",
         "|- ( ( # ` W ) e. ZZ -> ( ( -u 1 ^ ( # ` W ) ) = 1 <-> "
         "2 || ( # ` W ) ) )"),
        ("m", "syl", "lz mi"),
        ("qed", "3bitrd", "e2 pe m"),
    ], C5),
)

C6 = "( D e. Fin /\\ 1 < ( # ` D ) )"
IN = "( ( ( ph /\\ ( a e. D /\\ b e. D ) ) /\\ a =/= b ) ->"
TAU = "( ( pmTrsp ` D ) ` { a , b } )"
RT = "ran ( pmTrsp ` D )"


def inner():
    """Returns steps giving a transposition in the context IN."""
    return [
        ("df", "simplll", "", f"|- {IN} D e. Fin )"),
        ("ad", "simplrl", "", f"|- {IN} a e. D )"),
        ("bd", "simplrr", "", f"|- {IN} b e. D )"),
        ("ne", "simpr", "", f"|- {IN} a =/= b )"),
        ("ps", "prssd", "ad bd", f"|- {IN} {{ a , b }} C_ D )"),
        ("nn", "neneqd", "ne"),
        ("pe", "enpr2d", "ad bd nn", f"|- {IN} {{ a , b }} ~~ 2o )"),
        ("et", "eqid", "", "|- ( pmTrsp ` D ) = ( pmTrsp ` D )"),
        ("er", "eqid", "", f"|- {RT} = {RT}"),
        ("tri", "pmtrrn", "et er",
         "|- ( ( D e. Fin /\\ { a , b } C_ D /\\ { a , b } ~~ 2o ) -> "
         f"{TAU} e. {RT} )"),
        ("tr", "syl3anc", "df ps pe tri"),
    ]


DVAB = ["$d a b D $.", "$d a b N $.", "$d a b P $.", "$d a b S $.",
        "$d a b $."]
EX2 = "E. a e. D E. b e. D a =/= b"
psgnfo = dict(
    label="psgnfo", lean="Equiv.Perm.sign__surjective", module=SIGN,
    text="The sign of permutations of a set with at least two elements takes "
    "both values 1 and -1.",
    hyps=[HS, HN, HP],
    dvlines=DVAB,
    concl=f"|- ( {C6} -> N : P -onto-> {PM} )",
    steps=sub([
        ("dfo", "simpl", "", "|- ( ph -> D e. Fin )"),
        ("u", "eqid", "", f"|- ( ( mulGrp ` CCfld ) |`s {PM} ) = "
         f"( ( mulGrp ` CCfld ) |`s {PM} )"),
        ("ghi", "psgnghm2", "s n u",
         f"|- ( D e. Fin -> N e. ( S GrpHom "
         f"( ( mulGrp ` CCfld ) |`s {PM} ) ) )"),
        ("gh", "syl", "dfo ghi"),
        ("ub", "cnmsgnbas", "u"),
        ("ffi", "ghmf", "p ub",
         f"|- ( N e. ( S GrpHom ( ( mulGrp ` CCfld ) |`s {PM} ) ) -> "
         f"N : P --> {PM} )"),
        ("ff", "syl", "gh ffi"),
        ("fri", "frn", "", f"|- ( N : P --> {PM} -> ran N C_ {PM} )"),
        ("fr", "syl", "ff fri"),
        ("fni", "ffn", "", f"|- ( N : P --> {PM} -> N Fn P )"),
        ("fn", "syl", "ff fni"),
        ("ex", "hashgt12el", "", f"|- ( ph -> {EX2} )"),
    ] + inner() + [
        ("fn2", "ad2antrr", "fn", f"|- {IN} N Fn P )"),
        ("sb", "eqid", "", f"|- {SB} = {SB}"),
        ("es", "eqid", "", "|- ( SymGrp ` D ) = ( SymGrp ` D )"),
        ("ss", "symgtrf", "er es sb", f"|- {RT} C_ {SB}"),
        ("pq", "fveq2i", "s", f"|- ( Base ` S ) = {SB}"),
        ("pq2", "eqtri", "p pq"),
        ("ss2", "sseqtrri", "ss pq2", f"|- {RT} C_ P"),
        ("tp", "sselid", "ss2 tr", f"|- {IN} {TAU} e. P )"),
        ("nti", "psgnpmtr", "es er n",
         f"|- ( {TAU} e. {RT} -> ( N ` {TAU} ) = -u 1 )"),
        ("nt", "syl", "tr nti"),
        ("rti", "fnfvelrn", "",
         f"|- ( ( N Fn P /\\ {TAU} e. P ) -> ( N ` {TAU} ) e. ran N )"),
        ("rt", "syl2anc", "fn2 tp rti"),
        ("m1", "eqeltrrd", "nt rt"),
        ("cei", "pmtrcoevpm", "er",
         f"|- ( ( D e. Fin /\\ {TAU} e. {RT} /\\ {TAU} e. {RT} ) -> "
         f"( {TAU} o. {TAU} ) e. {E} )"),
        ("ce", "syl3anc", "df tr tr cei"),
        ("nei", "psgnevpm", "s p n",
         f"|- ( ( D e. Fin /\\ ( {TAU} o. {TAU} ) e. {E} ) -> "
         f"( N ` ( {TAU} o. {TAU} ) ) = 1 )"),
        ("ne1", "syl2anc", "df ce nei"),
        ("evs", "evpmss", "s p", f"|- {E} C_ P"),
        ("cp", "sselid", "evs ce", f"|- {IN} ( {TAU} o. {TAU} ) e. P )"),
        ("rci", "fnfvelrn", "",
         f"|- ( ( N Fn P /\\ ( {TAU} o. {TAU} ) e. P ) -> "
         f"( N ` ( {TAU} o. {TAU} ) ) e. ran N )"),
        ("rc", "syl2anc", "fn2 cp rci"),
        ("p1", "eqeltrrd", "ne1 rc"),
        ("prs", "prssd", "p1 m1", f"|- {IN} {PM} C_ ran N )"),
        ("pre", "ex", "prs"),
        ("prx", "rexlimdvva", "pre",
         f"|- ( ph -> ( {EX2} -> {PM} C_ ran N ) )"),
        ("pr", "mpd", "ex prx"),
        ("req", "eqssd", "fr pr"),
        ("fo", "dffo2", "", f"|- ( N : P -onto-> {PM} <-> "
         f"( N : P --> {PM} /\\ ran N = {PM} ) )"),
        ("qed", "sylanbrc", "ff req fo"),
    ], C6),
)

HE = f"( # ` {E} )"
HPP = "( # ` P )"
MAP = f"( f e. {E} |-> ( {TAU} ( +g ` S ) f ) )"
evpm2hash = dict(
    label="evpm2hash", lean="two__mul__card__alternatingGroup", module=ALT,
    text="On a set with at least two elements, exactly half of the "
    "permutations are even.",
    hyps=[HS, HP],
    dvlines=["$d a b f D $.", "$d a b f P $.", "$d a b f S $.",
             "$d a b f $."],
    concl=f"|- ( {C6} -> ( 2 x. {HE} ) = {HPP} )",
    steps=sub([
        ("dfo", "simpl", "", "|- ( ph -> D e. Fin )"),
        ("pfi", "symgbasfi", "s p", "|- ( D e. Fin -> P e. Fin )"),
        ("pf", "syl", "dfo pfi"),
        ("es0", "evpmss", "s p", f"|- {E} C_ P"),
        ("es", "a1i", "es0", f"|- ( ph -> {E} C_ P )"),
        ("efi", "ssfi", "", f"|- ( ( P e. Fin /\\ {E} C_ P ) -> {E} e. Fin )"),
        ("ef", "syl2anc", "pf es efi"),
        ("ex", "hashgt12el", "", f"|- ( ph -> {EX2} )"),
    ] + inner() + [
        ("odi", "pmtrodpm", "s p er",
         f"|- ( ( D e. Fin /\\ {TAU} e. {RT} ) -> {TAU} e. ( P \\ {E} ) )"),
        ("od", "syl2anc", "df tr odi"),
        ("bji", "evpmodpmf1o", "s p",
         f"|- ( ( D e. Fin /\\ {TAU} e. ( P \\ {E} ) ) -> "
         f"{MAP} : {E} {F1O} ( P \\ {E} ) )"),
        ("bj", "syl2anc", "df od bji"),
        ("ef2", "ad2antrr", "ef", f"|- {IN} {E} e. Fin )"),
        ("eni", "f1oeng", "",
         f"|- ( ( {E} e. Fin /\\ {MAP} : {E} {F1O} ( P \\ {E} ) ) -> "
         f"{E} ~~ ( P \\ {E} ) )"),
        ("en2", "syl2anc", "ef2 bj eni"),
        ("ene", "ex", "en2"),
        ("enx", "rexlimdvva", "ene",
         f"|- ( ph -> ( {EX2} -> {E} ~~ ( P \\ {E} ) ) )"),
        ("en", "mpd", "ex enx"),
        ("dfi", "diffi", "", f"|- ( P e. Fin -> ( P \\ {E} ) e. Fin )"),
        ("dff", "syl", "pf dfi"),
        ("hei", "hashen", "",
         f"|- ( ( {E} e. Fin /\\ ( P \\ {E} ) e. Fin ) -> "
         f"( {HE} = ( # ` ( P \\ {E} ) ) <-> {E} ~~ ( P \\ {E} ) ) )"),
        ("he", "syl2anc", "ef dff hei"),
        ("h1", "mpbird", "en he"),
        ("hdi", "hashssdif", "",
         f"|- ( ( P e. Fin /\\ {E} C_ P ) -> "
         f"( # ` ( P \\ {E} ) ) = ( {HPP} - {HE} ) )"),
        ("hd", "syl2anc", "pf es hdi"),
        ("h2", "eqtrd", "h1 hd"),
        ("h3", "eqcomd", "h2", f"|- ( ph -> ( {HPP} - {HE} ) = {HE} )"),
        ("hpi", "hashcl", "", f"|- ( P e. Fin -> {HPP} e. NN0 )"),
        ("hp", "syl", "pf hpi"),
        ("hpc", "nn0cnd", "hp"),
        ("hei2", "hashcl", "", f"|- ( {E} e. Fin -> {HE} e. NN0 )"),
        ("hn", "syl", "ef hei2"),
        ("hec", "nn0cnd", "hn"),
        ("sai", "subadd", "",
         f"|- ( ( {HPP} e. CC /\\ {HE} e. CC /\\ {HE} e. CC ) -> "
         f"( ( {HPP} - {HE} ) = {HE} <-> ( {HE} + {HE} ) = {HPP} ) )"),
        ("sa", "syl3anc", "hpc hec hec sai"),
        ("s2", "mpbid", "h3 sa"),
        ("tti", "2times", "",
         f"|- ( {HE} e. CC -> ( 2 x. {HE} ) = ( {HE} + {HE} ) )"),
        ("tt", "syl", "hec tti"),
        ("qed", "eqtrd", "tt s2"),
    ], C6),
)

FAC = "( ! ` ( # ` D ) )"
evpmhash = dict(
    label="evpmhash", lean="card__alternatingGroup", module=ALT,
    text="The number of even permutations of a finite set with at least two "
    "elements.",
    hyps=[],
    concl=f"|- ( {C6} -> {HE} = ( {FAC} / 2 ) )",
    steps=sub([
        ("dfo", "simpl", "", "|- ( ph -> D e. Fin )"),
        ("es", "eqid", "", "|- ( SymGrp ` D ) = ( SymGrp ` D )"),
        ("sb", "eqid", "", f"|- {SB} = {SB}"),
        ("e2", "evpm2hash", "es sb",
         f"|- ( ph -> ( 2 x. {HE} ) = ( # ` {SB} ) )"),
        ("shi", "symghash", "es sb",
         f"|- ( D e. Fin -> ( # ` {SB} ) = {FAC} )"),
        ("sh", "syl", "dfo shi"),
        ("e3", "eqtrd", "e2 sh"),
        ("hdi", "hashcl", "", "|- ( D e. Fin -> ( # ` D ) e. NN0 )"),
        ("hd", "syl", "dfo hdi"),
        ("fci", "faccl", "", f"|- ( ( # ` D ) e. NN0 -> {FAC} e. NN )"),
        ("fc", "syl", "hd fci"),
        ("fcc", "nncnd", "fc"),
        ("evs", "evpmss", "es sb", f"|- {E} C_ {SB}"),
        ("sfi", "symgbasfi", "es sb", f"|- ( D e. Fin -> {SB} e. Fin )"),
        ("sf", "syl", "dfo sfi"),
        ("evs2", "a1i", "evs", f"|- ( ph -> {E} C_ {SB} )"),
        ("efi", "ssfi", "",
         f"|- ( ( {SB} e. Fin /\\ {E} C_ {SB} ) -> {E} e. Fin )"),
        ("ef", "syl2anc", "sf evs2 efi"),
        ("hei", "hashcl", "", f"|- ( {E} e. Fin -> {HE} e. NN0 )"),
        ("he", "syl", "ef hei"),
        ("hec", "nn0cnd", "he"),
        ("two0", "2cnne0", "", "|- ( 2 e. CC /\\ 2 =/= 0 )"),
        ("two", "a1i", "two0", "|- ( ph -> ( 2 e. CC /\\ 2 =/= 0 ) )"),
        ("dmi", "divmul", "",
         f"|- ( ( {FAC} e. CC /\\ {HE} e. CC /\\ ( 2 e. CC /\\ 2 =/= 0 ) ) -> "
         f"( ( {FAC} / 2 ) = {HE} <-> ( 2 x. {HE} ) = {FAC} ) )"),
        ("dm", "syl3anc", "fcc hec two dmi"),
        ("d2", "mpbird", "e3 dm"),
        ("qed", "eqcomd", "d2"),
    ], C6),
)

ALL = [psgnsq, psgnabs, psgnconj, psgnconj2, pmtrcoevpm, gsmtrevpmb, psgnfo,
       evpm2hash, evpmhash]
