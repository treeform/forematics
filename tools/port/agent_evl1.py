"""Evaluation of univariate polynomials at a single point, from Mathlib."""
AUTHOR = "opus"
EDEFS = "Mathlib.Algebra.Polynomial.Eval.Defs"
ESMUL = "Mathlib.Algebra.Polynomial.Eval.SMul"
HQ = ("q", "|- O = ( eval1 ` R )")
HP = ("p", "|- P = ( Poly1 ` R )")
HB = ("b", "|- B = ( Base ` R )")
HU = ("u", "|- U = ( Base ` P )")
UB = "( Base ` P )"
OM = "( ( O ` M ) ` Y )"
ON = "( ( O ` N ) ` Y )"


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def pair(name, ph, poly, ev, src):
    """Returns steps proving ` ( poly e. U /\\ value = value ) ` ."""
    return [
        (name + "e", "eqidd", "", f"|- ( {ph} -> {ev} = {ev} )"),
        (name, "jca", f"{src} {name}e",
         f"|- ( {ph} -> ( {poly} e. U /\\ {ev} = {ev} ) )"),
    ]


PA = "( R e. CRing /\\ X e. B /\\ Y e. B )"
evl1scafv = dict(
    label="evl1scafv", lean="eval__C", module=EDEFS,
    text="A constant polynomial evaluates to its constant.  Compare "
    "~ evl1sca and ~ evl1scad .",
    hyps=[HQ, HP, HB, ("a", "|- A = ( algSc ` P )")],
    concl=f"|- ( {PA} -> ( ( O ` ( A ` X ) ) ` Y ) = X )",
    steps=[
        ("r", "simp1", "", f"|- ( {PA} -> R e. CRing )"),
        ("x", "simp2", "", f"|- ( {PA} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {PA} -> Y e. B )"),
        eqid("ue", UB),
        ("s", "evl1scad", "q p b a ue r x y",
         f"|- ( {PA} -> ( ( A ` X ) e. {UB} /\\ "
         "( ( O ` ( A ` X ) ) ` Y ) = X ) )"),
        ("qed", "simprd", "s"),
    ],
)

PB = "( R e. CRing /\\ Y e. B )"
evl1varfv = dict(
    label="evl1varfv", lean="eval__X", module=EDEFS,
    text="The variable evaluates to the point of evaluation.  Compare "
    "~ evl1var and ~ evl1vard .",
    hyps=[HQ, ("v", "|- X = ( var1 ` R )"), HB],
    concl=f"|- ( {PB} -> ( ( O ` X ) ` Y ) = Y )",
    steps=[
        ("r", "simpl", "", f"|- ( {PB} -> R e. CRing )"),
        ("y", "simpr", "", f"|- ( {PB} -> Y e. B )"),
        eqid("pe", "( Poly1 ` R )"),
        eqid("ue", "( Base ` ( Poly1 ` R ) )"),
        ("s", "evl1vard", "q v b pe ue r y",
         f"|- ( {PB} -> ( X e. ( Base ` ( Poly1 ` R ) ) /\\ "
         "( ( O ` X ) ` Y ) = Y ) )"),
        ("qed", "simprd", "s"),
    ],
)


def constfv(label, lean, text, hz, hzp, const, sclthm):
    """Returns a theorem evaluating the image of a constant under algSc."""
    poly = hzp[1].split()[1]
    asc = "( algSc ` P )"
    return dict(
        label=label, lean=lean, module=EDEFS, text=text,
        hyps=[HQ, HP, HB, hz, hzp],
        concl=f"|- ( {PB} -> ( ( O ` {poly} ) ` Y ) = {const} )",
        steps=[
            ("r", "simpl", "", f"|- ( {PB} -> R e. CRing )"),
            ("y", "simpr", "", f"|- ( {PB} -> Y e. B )"),
            ("rri", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
            ("rr", "syl", "r rri"),
            ("ci", sclthm[0], "b " + hz[0], sclthm[1]),
            ("c", "syl", "rr ci"),
            eqid("ae", asc),
            ("ei", "evl1scafv", "q p b ae",
             f"|- ( ( R e. CRing /\\ {const} e. B /\\ Y e. B ) -> "
             f"( ( O ` ( {asc} ` {const} ) ) ` Y ) = {const} )"),
            ("e", "syl3anc", "r c y ei"),
            ("si", sclthm[2], f"p ae {hz[0]} {hzp[0]}",
             f"|- ( R e. Ring -> ( {asc} ` {const} ) = {poly} )"),
            ("s", "syl", "rr si"),
            ("s2", "fveq2d", "s",
             f"|- ( {PB} -> ( O ` ( {asc} ` {const} ) ) = "
             f"( O ` {poly} ) )"),
            ("s3", "fveq1d", "s2",
             f"|- ( {PB} -> ( ( O ` ( {asc} ` {const} ) ) ` Y ) = "
             f"( ( O ` {poly} ) ` Y ) )"),
            ("qed", "eqtr3d", "s3 e"),
        ],
    )


evl1zfv = constfv(
    "evl1zfv", "eval__zero",
    "The zero polynomial evaluates to zero at every point.  "
    "Generalization of ~ evl1at0 .",
    ("z", "|- .0. = ( 0g ` R )"), ("w", "|- Z = ( 0g ` P )"), ".0.",
    ("ring0cl", "|- ( R e. Ring -> .0. e. B )", "ply1scl0"))
evl1idfv = constfv(
    "evl1idfv", "eval__one",
    "The unit polynomial evaluates to one at every point.  "
    "Generalization of ~ evl1at1 .",
    ("o", "|- .1. = ( 1r ` R )"), ("i", "|- I = ( 1r ` P )"), ".1.",
    ("ringidcl", "|- ( R e. Ring -> .1. e. B )", "ply1scl1"))

P2 = "( R e. CRing /\\ ( M e. U /\\ N e. U ) /\\ Y e. B )"
BASE = [
    ("r", "simp1", "", f"|- ( {P2} -> R e. CRing )"),
    ("m", "simp2l", "", f"|- ( {P2} -> M e. U )"),
    ("n", "simp2r", "", f"|- ( {P2} -> N e. U )"),
    ("y", "simp3", "", f"|- ( {P2} -> Y e. B )"),
] + pair("mv", P2, "M", OM, "m") + pair("nv", P2, "N", ON, "n")


def binop(label, lean, text, hyps, ref, op, rop):
    """Returns a theorem evaluating a sum, difference or product."""
    return dict(
        label=label, lean=lean, module=EDEFS, text=text,
        hyps=[HQ, HP, HB, HU] + hyps,
        concl=f"|- ( {P2} -> ( ( O ` ( M {op} N ) ) ` Y ) = "
        f"( {OM} {rop} {ON} ) )",
        steps=BASE + [
            ("s", ref, f"q p b u r y mv nv {hyps[0][0]} {hyps[1][0]}",
             f"|- ( {P2} -> ( ( M {op} N ) e. U /\\ "
             f"( ( O ` ( M {op} N ) ) ` Y ) = ( {OM} {rop} {ON} ) ) )"),
            ("qed", "simprd", "s"),
        ],
    )


evl1addfv = binop(
    "evl1addfv", "eval__add",
    "The value of a sum of polynomials is the sum of their values.  "
    "Compare ~ evl1addd .",
    [("g", "|- .+b = ( +g ` P )"), ("a", "|- .+ = ( +g ` R )")],
    "evl1addd", ".+b", ".+")
evl1subfv = binop(
    "evl1subfv", "eval__sub",
    "The value of a difference of polynomials is the difference of their "
    "values.  Compare ~ evl1subd .",
    [("s", "|- .- = ( -g ` P )"), ("d", "|- D = ( -g ` R )")],
    "evl1subd", ".-", "D")
evl1mulfv = binop(
    "evl1mulfv", "eval__mul",
    "The value of a product of polynomials is the product of their "
    "values.  Compare ~ evl1muld .",
    [("t", "|- .xb = ( .r ` P )"), ("s", "|- .x. = ( .r ` R )")],
    "evl1muld", ".xb", ".x.")

P3 = "( R e. CRing /\\ ( N e. B /\\ M e. U ) /\\ Y e. B )"
evl1vsfv = dict(
    label="evl1vsfv", lean="eval__smul", module=ESMUL,
    text="The value of a scalar multiple of a polynomial is the scalar "
    "times its value.  Compare ~ evl1vsd .",
    hyps=[HQ, HP, HB, HU, ("s", "|- .xb = ( .s ` P )"),
          ("t", "|- .x. = ( .r ` R )")],
    concl=f"|- ( {P3} -> ( ( O ` ( N .xb M ) ) ` Y ) = "
    f"( N .x. {OM} ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {P3} -> R e. CRing )"),
        ("n", "simp2l", "", f"|- ( {P3} -> N e. B )"),
        ("m", "simp2r", "", f"|- ( {P3} -> M e. U )"),
        ("y", "simp3", "", f"|- ( {P3} -> Y e. B )"),
    ] + pair("mv", P3, "M", OM, "m") + [
        ("v", "evl1vsd", "q p b u r y mv n s t",
         f"|- ( {P3} -> ( ( N .xb M ) e. U /\\ "
         f"( ( O ` ( N .xb M ) ) ` Y ) = ( N .x. {OM} ) ) )"),
        ("qed", "simprd", "v"),
    ],
)

P4 = "( R e. CRing /\\ ( N e. NN0 /\\ M e. U ) /\\ Y e. B )"
evl1expfv = dict(
    label="evl1expfv", lean="eval__pow", module=EDEFS,
    text="The value of a power of a polynomial is the power of its value.  "
    "Compare ~ evl1expd .",
    hyps=[HQ, HP, HB, HU, ("f", "|- .xb = ( .g ` ( mulGrp ` P ) )"),
          ("e", "|- .^ = ( .g ` ( mulGrp ` R ) )")],
    concl=f"|- ( {P4} -> ( ( O ` ( N .xb M ) ) ` Y ) = "
    f"( N .^ {OM} ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {P4} -> R e. CRing )"),
        ("n", "simp2l", "", f"|- ( {P4} -> N e. NN0 )"),
        ("m", "simp2r", "", f"|- ( {P4} -> M e. U )"),
        ("y", "simp3", "", f"|- ( {P4} -> Y e. B )"),
    ] + pair("mv", P4, "M", OM, "m") + [
        ("v", "evl1expd", "q p b u r y mv f e n",
         f"|- ( {P4} -> ( ( N .xb M ) e. U /\\ "
         f"( ( O ` ( N .xb M ) ) ` Y ) = ( N .^ {OM} ) ) )"),
        ("qed", "simprd", "v"),
    ],
)

P5 = "( R e. CRing /\\ M e. U /\\ Y e. B )"
ZP = "( 0g ` P )"
ZR = "( 0g ` R )"
MP = "( -g ` P )"
MR = "( -g ` R )"
evl1negfv = dict(
    label="evl1negfv", lean="eval__neg", module=EDEFS,
    text="The value of the negative of a polynomial is the negative of its "
    "value.",
    hyps=[HQ, HP, HB, HU, ("i", "|- I = ( invg ` P )"),
          ("n", "|- N = ( invg ` R )")],
    concl=f"|- ( {P5} -> ( ( O ` ( I ` M ) ) ` Y ) = ( N ` {OM} ) )",
    steps=[
        ("r", "simp1", "", f"|- ( {P5} -> R e. CRing )"),
        ("m", "simp2", "", f"|- ( {P5} -> M e. U )"),
        ("y", "simp3", "", f"|- ( {P5} -> Y e. B )"),
        ("rri", "crngring", "", "|- ( R e. CRing -> R e. Ring )"),
        ("rr", "syl", "r rri"),
        ("pri", "ply1ring", "p", "|- ( R e. Ring -> P e. Ring )"),
        ("pr", "syl", "rr pri"),
        ("pgi", "ringgrp", "", "|- ( P e. Ring -> P e. Grp )"),
        ("pg", "syl", "pr pgi"),
        eqid("mp", MP),
        eqid("zp", ZP),
        eqid("mr", MR),
        eqid("zr", ZR),
        ("gi", "grpinvval2", "u mp i zp",
         f"|- ( ( P e. Grp /\\ M e. U ) -> ( I ` M ) = ( {ZP} {MP} M ) )"),
        ("g", "syl2anc", "pg m gi"),
        ("g2", "fveq2d", "g",
         f"|- ( {P5} -> ( O ` ( I ` M ) ) = ( O ` ( {ZP} {MP} M ) ) )"),
        ("g3", "fveq1d", "g2",
         f"|- ( {P5} -> ( ( O ` ( I ` M ) ) ` Y ) = "
         f"( ( O ` ( {ZP} {MP} M ) ) ` Y ) )"),
        ("zui", "grpidcl", "u zp", f"|- ( P e. Grp -> {ZP} e. U )"),
        ("zu", "syl", "pg zui"),
        ("zvi", "evl1zfv", "q p b zr zp",
         f"|- ( ( R e. CRing /\\ Y e. B ) -> "
         f"( ( O ` {ZP} ) ` Y ) = {ZR} )"),
        ("zv", "syl2anc", "r y zvi"),
        ("zz", "jca", "zu zv",
         f"|- ( {P5} -> ( {ZP} e. U /\\ ( ( O ` {ZP} ) ` Y ) = {ZR} ) )"),
    ] + pair("mv", P5, "M", OM, "m") + [
        ("s", "evl1subd", "q p b u r y zz mv mp mr",
         f"|- ( {P5} -> ( ( {ZP} {MP} M ) e. U /\\ "
         f"( ( O ` ( {ZP} {MP} M ) ) ` Y ) = ( {ZR} {MR} {OM} ) ) )"),
        ("s2", "simprd", "s"),
        ("c", "fveval1fvcl", "q p b u r y m"),
        ("rgi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("rg", "syl", "rr rgi"),
        ("ni", "grpinvval2", "b mr n zr",
         f"|- ( ( R e. Grp /\\ {OM} e. B ) -> "
         f"( N ` {OM} ) = ( {ZR} {MR} {OM} ) )"),
        ("nv", "syl2anc", "rg c ni"),
        ("h", "eqtrd", "g3 s2"),
        ("qed", "eqtr4d", "h nv"),
    ],
)

ALL = [evl1scafv, evl1varfv, evl1zfv, evl1idfv, evl1addfv, evl1subfv,
       evl1mulfv, evl1negfv, evl1vsfv, evl1expfv]
