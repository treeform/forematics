"""Subring membership facts from Mathlib."""
AUTHOR = "opus"
SDEFS = "Mathlib.Algebra.Ring.Subring.Defs"
SBASIC = "Mathlib.Algebra.Ring.Subring.Basic"
SR = "A e. ( SubRing ` R )"
SG = "A e. ( SubGrp ` R )"
MR = "( mulGrp ` R )"
SM = f"A e. ( SubMnd ` {MR} )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


SUBG = ("g", "subrgsubg", "", f"|- ( {SR} -> {SG} )")
SUBM = ("g", "subrgsubm", "m", f"|- ( {SR} -> {SM} )")

subrg0cl = dict(
    label="subrg0cl", lean="Subring.zero__mem", module=SDEFS,
    text="A subring contains the zero of the ring.  Compare ~ subrg1cl .",
    hyps=[("z", "|- .0. = ( 0g ` R )")],
    concl=f"|- ( {SR} -> .0. e. A )",
    steps=[
        SUBG,
        ("c", "subg0cl", "z", f"|- ( {SG} -> .0. e. A )"),
        ("qed", "syl", "g c"),
    ],
)

subrgnegcl = dict(
    label="subrgnegcl", lean="Subring.neg__mem", module=SDEFS,
    text="A subring is closed under negation.  Compare ~ subginvcl .",
    hyps=[("i", "|- I = ( invg ` R )")],
    concl=f"|- ( ( {SR} /\\ X e. A ) -> ( I ` X ) e. A )",
    steps=[
        SUBG,
        ("c", "subginvcl", "i",
         f"|- ( ( {SG} /\\ X e. A ) -> ( I ` X ) e. A )"),
        ("qed", "sylan", "g c"),
    ],
)

subrgsubcl = dict(
    label="subrgsubcl", lean="Subring.sub__mem", module=SDEFS,
    text="A subring is closed under subtraction.  Compare ~ subgsubcl .",
    hyps=[("m", "|- .- = ( -g ` R )")],
    concl=f"|- ( ( {SR} /\\ X e. A /\\ Y e. A ) -> ( X .- Y ) e. A )",
    steps=[
        SUBG,
        ("c", "subgsubcl", "m",
         f"|- ( ( {SG} /\\ X e. A /\\ Y e. A ) -> ( X .- Y ) e. A )"),
        ("qed", "syl3an1", "g c"),
    ],
)

subrgmulgcl = dict(
    label="subrgmulgcl", lean="Subring.zsmul__mem", module=SDEFS,
    text="A subring is closed under integer multiples.  Compare "
    "~ subgmulgcl .",
    hyps=[("t", "|- .x. = ( .g ` R )")],
    concl=f"|- ( ( {SR} /\\ N e. ZZ /\\ X e. A ) -> ( N .x. X ) e. A )",
    steps=[
        SUBG,
        ("c", "subgmulgcl", "t",
         f"|- ( ( {SG} /\\ N e. ZZ /\\ X e. A ) -> ( N .x. X ) e. A )"),
        ("qed", "syl3an1", "g c"),
    ],
)

subrgexpcl = dict(
    label="subrgexpcl", lean="Subring.pow__mem", module=SDEFS,
    text="A subring is closed under powers with nonnegative integer "
    "exponents.  Compare ~ submmulgcl .",
    hyps=[("e", f"|- .^ = ( .g ` {MR} )")],
    concl=f"|- ( ( {SR} /\\ N e. NN0 /\\ X e. A ) -> ( N .^ X ) e. A )",
    steps=[
        eqid("m", MR),
        SUBM,
        ("c", "submmulgcl", "e",
         f"|- ( ( {SM} /\\ N e. NN0 /\\ X e. A ) -> ( N .^ X ) e. A )"),
        ("qed", "syl3an1", "g c"),
    ],
)

subrgneg = dict(
    label="subrgneg", lean="Subring.coe__neg", module=SDEFS,
    text="A subring has the same negation as the ring.  Compare "
    "~ subginv .",
    hyps=[("s", "|- S = ( R |`s A )"), ("i", "|- I = ( invg ` R )"),
          ("j", "|- J = ( invg ` S )")],
    concl=f"|- ( ( {SR} /\\ X e. A ) -> ( I ` X ) = ( J ` X ) )",
    steps=[
        SUBG,
        ("c", "subginv", "s i j",
         f"|- ( ( {SG} /\\ X e. A ) -> ( I ` X ) = ( J ` X ) )"),
        ("qed", "sylan", "g c"),
    ],
)

P3 = f"( {SR} /\\ N e. NN0 /\\ X e. A )"
MA = f"( {MR} |`s A )"
GA = f"( .g ` {MA} )"
subrgexp = dict(
    label="subrgexp", lean="Subring.coe__pow", module=SDEFS,
    text="A subring has the same powers as the ring.  Compare ~ submmulg .",
    hyps=[("s", "|- S = ( R |`s A )"), ("e", f"|- .^ = ( .g ` {MR} )"),
          ("f", "|- E = ( .g ` ( mulGrp ` S ) )")],
    concl=f"|- ( {P3} -> ( N .^ X ) = ( N E X ) )",
    steps=[
        eqid("m", MR),
        eqid("h", MA),
        eqid("k", GA),
        SUBM,
        ("ci", "submmulg", "e h k",
         f"|- ( ( {SM} /\\ N e. NN0 /\\ X e. A ) -> "
         f"( N .^ X ) = ( N {GA} X ) )"),
        ("c", "syl3an1", "g ci"),
        ("a", "simp1", "", f"|- ( {P3} -> {SR} )"),
        ("rri", "subrgrcl", "", f"|- ( {SR} -> R e. Ring )"),
        ("rr", "syl", "a rri"),
        ("rv", "elexd", "rr"),
        ("pi", "mgpress", "s m",
         f"|- ( ( R e. _V /\\ {SR} ) -> {MA} = ( mulGrp ` S ) )"),
        ("p", "syl2anc", "rv a pi"),
        ("q", "fveq2d", "p",
         f"|- ( {P3} -> {GA} = ( .g ` ( mulGrp ` S ) ) )"),
        ("q2", "eqtr4di", "q f"),
        ("o", "oveqd", "q2", f"|- ( {P3} -> ( N {GA} X ) = ( N E X ) )"),
        ("qed", "eqtrd", "c o"),
    ],
)

RH = "F e. ( R RingHom S )"
VS = "V e. ( SubRing ` S )"
CTX = f"( {RH} /\\ {VS} )"
P = "( `' F \" V )"
BR = "( Base ` R )"
OR = "( 1r ` R )"
TR = "( .r ` R )"
TS = "( .r ` S )"
C3 = f"( {CTX} /\\ ( x e. {P} /\\ y e. {P} ) )"
FN = f"F Fn {BR}"


def fx(a):
    """Returns the image of an expression under F."""
    return f"( F ` {a} )"


def pre(a):
    """Returns the preimage membership equivalence for an element."""
    return (f"|- ( {FN} -> ( {a} e. {P} <-> "
            f"( {a} e. {BR} /\\ {fx(a)} e. V ) ) )")


XY = f"( x {TR} y )"
rhmpreimasubrg = dict(
    label="rhmpreimasubrg", lean=None, module=None,
    text="The preimage of a subring under a ring homomorphism is a subring.  "
    "It corresponds to the construction Subring.comap in Lean's Mathlib "
    "(Mathlib.Algebra.Ring.Subring.Basic).  Compare ~ ghmpreima and ~ rhmima .",
    dvlines=[f"$d {a} {b} $." for a, b in
             (("x", "y"), ("x", "F"), ("y", "F"), ("x", "R"), ("y", "R"),
              ("x", "S"), ("y", "S"), ("x", "V"), ("y", "V"))],
    hyps=[],
    concl=f"|- ( {CTX} -> {P} e. ( SubRing ` R ) )",
    steps=[
        eqid("b", BR),
        eqid("c", "( Base ` S )"),
        eqid("o", OR),
        eqid("n", "( 1r ` S )"),
        eqid("t", TR),
        eqid("t2", TS),
        ("ga", "rhmghm", "", f"|- ( {RH} -> F e. ( R GrpHom S ) )"),
        ("gb", "subrgsubg", "", f"|- ( {VS} -> V e. ( SubGrp ` S ) )"),
        ("gc", "ghmpreima", "",
         f"|- ( ( F e. ( R GrpHom S ) /\\ V e. ( SubGrp ` S ) ) -> "
         f"{P} e. ( SubGrp ` R ) )"),
        ("g", "syl2an", "ga gb gc"),
        ("fi", "simpl", "", f"|- ( {CTX} -> {RH} )"),
        ("vi", "simpr", "", f"|- ( {CTX} -> {VS} )"),
        ("rri", "rhmrcl1", "", f"|- ( {RH} -> R e. Ring )"),
        ("rr", "syl", "fi rri"),
        ("ffi", "rhmf", "b c", f"|- ( {RH} -> F : {BR} --> ( Base ` S ) )"),
        ("ff", "syl", "fi ffi"),
        ("fni", "ffn", "", f"|- ( F : {BR} --> ( Base ` S ) -> {FN} )"),
        ("fn", "syl", "ff fni"),
        ("o1i", "ringidcl", "b o", f"|- ( R e. Ring -> {OR} e. {BR} )"),
        ("o1", "syl", "rr o1i"),
        ("o2i", "rhm1", "o n", f"|- ( {RH} -> {fx(OR)} = ( 1r ` S ) )"),
        ("o2", "syl", "fi o2i"),
        ("o3i", "subrg1cl", "n", f"|- ( {VS} -> ( 1r ` S ) e. V )"),
        ("o3", "syl", "vi o3i"),
        ("o4", "eqeltrd", "o2 o3"),
        ("o5i", "elpreima", "", pre(OR)),
        ("o5", "syl", "fn o5i"),
        ("one", "mpbir2and", "o1 o4 o5"),
        ("f3", "adantr", "fi", f"|- ( {C3} -> {RH} )"),
        ("v3", "adantr", "vi", f"|- ( {C3} -> {VS} )"),
        ("r3", "adantr", "rr", f"|- ( {C3} -> R e. Ring )"),
        ("n3", "adantr", "fn", f"|- ( {C3} -> {FN} )"),
        ("xp", "simprl", "", f"|- ( {C3} -> x e. {P} )"),
        ("yp", "simprr", "", f"|- ( {C3} -> y e. {P} )"),
        ("exi", "elpreima", "", pre("x")),
        ("ex", "syl", "n3 exi"),
        ("xx", "mpbid", "xp ex"),
        ("xb", "simpld", "xx"),
        ("xv", "simprd", "xx"),
        ("eyi", "elpreima", "", pre("y")),
        ("ey", "syl", "n3 eyi"),
        ("yy", "mpbid", "yp ey"),
        ("yb", "simpld", "yy"),
        ("yv", "simprd", "yy"),
        ("pbi", "ringcl", "b t",
         f"|- ( ( R e. Ring /\\ x e. {BR} /\\ y e. {BR} ) -> {XY} e. {BR} )"),
        ("pb", "syl3anc", "r3 xb yb pbi"),
        ("mli", "rhmmul", "b t t2",
         f"|- ( ( {RH} /\\ x e. {BR} /\\ y e. {BR} ) -> "
         f"{fx(XY)} = ( {fx('x')} {TS} {fx('y')} ) )"),
        ("ml", "syl3anc", "f3 xb yb mli"),
        ("mvi", "subrgmcl", "t2",
         f"|- ( ( {VS} /\\ {fx('x')} e. V /\\ {fx('y')} e. V ) -> "
         f"( {fx('x')} {TS} {fx('y')} ) e. V )"),
        ("mv", "syl3anc", "v3 xv yv mvi"),
        ("pv", "eqeltrd", "ml mv"),
        ("epi", "elpreima", "", pre(XY)),
        ("ep", "syl", "n3 epi"),
        ("pp", "mpbir2and", "pb pv ep"),
        ("all", "ralrimivva", "pp",
         f"|- ( {CTX} -> A. x e. {P} A. y e. {P} {XY} e. {P} )"),
        ("isi", "issubrg2", "b o t",
         f"|- ( R e. Ring -> ( {P} e. ( SubRing ` R ) <-> "
         f"( {P} e. ( SubGrp ` R ) /\\ {OR} e. {P} /\\ "
         f"A. x e. {P} A. y e. {P} {XY} e. {P} ) ) )"),
        ("is", "syl", "rr isi"),
        ("qed", "mpbir3and", "g one all is"),
    ],
)

ALL = [subrg0cl, subrgnegcl, subrgsubcl, subrgmulgcl, subrgexpcl, subrgneg,
       subrgexp, rhmpreimasubrg]
