"""Spans of pairs of ring elements and a two-sided ideal identity."""
AUTHOR = "opus"
DEFS = "Mathlib.RingTheory.Ideal.Defs"
SPAN = "Mathlib.RingTheory.Ideal.Span"
HYPS = {
    "u": "|- U = ( LIdeal ` R )",
    "b": "|- B = ( Base ` R )",
    "n": "|- N = ( invg ` R )",
    "p": "|- .+ = ( +g ` R )",
    "m": "|- .- = ( -g ` R )",
    "t": "|- .x. = ( .r ` R )",
    "k": "|- K = ( RSpan ` R )",
    "z": "|- .0. = ( 0g ` R )",
}
LM = "( ringLMod ` R )"
SC = f"( Scalar ` {LM} )"
BR = "( Base ` R )"
LI = "( LIdeal ` R )"
C2 = "( R e. Ring /\\ X e. B )"
C3 = "( R e. Ring /\\ X e. B /\\ Y e. B )"
CG = "( R e. Ring /\\ G C_ B )"


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


def eqid(name, cls):
    """Returns a step proving that a class equals itself."""
    return (name, "eqid", "", f"|- {cls} = {cls}")


def kp(a, b):
    """Returns the span of a pair."""
    return f"( K ` {{ {a} , {b} }} )"


# Steps turning ring hypotheses into hypotheses about ` ( ringLMod ` R ) ` .
RLMB = [("rb", "rlmbas", "", f"|- {BR} = ( Base ` {LM} )"),
        ("v", "eqtri", "b rb")]
RLMK = [("rv", "rspval", "",
         f"|- ( RSpan ` R ) = ( LSpan ` {LM} )"), ("kk", "eqtri", "k rv")]
RLMZ = [("r0", "rlm0", "", f"|- ( 0g ` R ) = ( 0g ` {LM} )"),
        ("zz", "eqtri", "z r0")]
RLMP = [("rp", "rlmplusg", "", f"|- ( +g ` R ) = ( +g ` {LM} )"),
        ("pp", "eqtri", "p rp")]
RLMOD = ("lm", "rlmlmod", "", f"|- ( R e. Ring -> {LM} e. LMod )")


def ctx3(c):
    """Returns steps splitting a three-part antecedent and the module."""
    return [
        ("r", "simp1", "", f"|- ( {c} -> R e. Ring )"),
        ("x", "simp2", "", f"|- ( {c} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {c} -> Y e. B )"),
        RLMOD,
        ("w", "syl", "r lm", f"|- ( {c} -> {LM} e. LMod )"),
    ]


def ctx2(c, a):
    """Returns steps splitting a two-part antecedent and the module."""
    return [
        ("r", "simpl", "", f"|- ( {c} -> R e. Ring )"),
        ("x", "simpr", "", f"|- ( {c} -> {a} )"),
        RLMOD,
        ("w", "syl", "r lm", f"|- ( {c} -> {LM} e. LMod )"),
    ]


EX = "E. x e. B E. y e. B Z = ( ( x .x. X ) .+ ( y .x. Y ) )"
elrsppr = dict(
    label="elrsppr", lean="Ideal.mem__span__pair", module=SPAN,
    text="Membership in the span of a pair of ring elements.  Compare "
    "~ lspprel and ~ elrspsn .",
    hyps=hyps("b p t k"),
    concl=f"|- ( {C3} -> ( Z e. {kp('X', 'Y')} <-> {EX} ) )",
    dvlines=["$d x y $."] + [f"$d x y {v} $." for v in
                              ("B", "K", "R", "X", "Y", "Z", ".+", ".x.")],
    steps=RLMB + RLMK + RLMP + [
        ("rvs", "rlmvsca", "", f"|- ( .r ` R ) = ( .s ` {LM} )"),
        ("tt", "eqtri", "t rvs"),
        eqid("fe", SC),
        ("sb", "baseid", "", "|- Base = Slot ( Base ` ndx )"),
        eqid("be", BR),
        ("bi", "strfvi", "sb be", f"|- {BR} = ( Base ` ( _I ` R ) )"),
        ("s2", "rlmsca2", "", f"|- ( _I ` R ) = {SC}"),
        ("bs", "fveq2i", "s2",
         f"|- ( Base ` ( _I ` R ) ) = ( Base ` {SC} )"),
        ("b1", "eqtri", "b bi"),
        ("kb", "eqtri", "b1 bs"),
        *ctx3(C3),
        ("qed", "lspprel", "v pp fe kb tt kk w x y",
         f"|- ( {C3} -> ( Z e. {kp('X', 'Y')} <-> {EX} ) )"),
    ],
)

rspun0 = dict(
    label="rspun0", lean="Ideal.span__insert__zero", module=SPAN,
    text="Adding zero to a set does not change its span.  Compare "
    "~ lspun0 .",
    hyps=hyps("k b z"),
    concl=f"|- ( {CG} -> ( K ` ( G u. {{ .0. }} ) ) = ( K ` G ) )",
    steps=RLMB + RLMK + RLMZ + ctx2(CG, "G C_ B") + [
        ("qed", "lspun0", "v zz kk w x"),
    ],
)

rspdif0 = dict(
    label="rspdif0", lean="Ideal.span__sdiff__singleton__zero", module=SPAN,
    text="Removing zero from a set does not change its span.  Compare "
    "~ lspdif0 .",
    hyps=hyps("k b z"),
    concl=f"|- ( {CG} -> ( K ` ( G \\ {{ .0. }} ) ) = ( K ` G ) )",
    steps=RLMB + RLMK + RLMZ + ctx2(CG, "G C_ B") + [
        ("qed", "lspdif0", "v zz kk w x"),
    ],
)

rsppr0 = dict(
    label="rsppr0", lean="Ideal.span__pair__zero", module=SPAN,
    text="The span of a pair whose second element is zero is the span of "
    "the first element.  Compare ~ lsppr0 .",
    hyps=hyps("k b z"),
    concl=f"|- ( {C2} -> {kp('X', '.0.')} = ( K ` {{ X }} ) )",
    steps=RLMB + RLMK + RLMZ + ctx2(C2, "X e. B") + [
        ("qed", "lsppr0", "v zz kk w x"),
    ],
)

XY = "( X .+ Y )"
YX = "( Y .+ X )"
rspprabs = dict(
    label="rspprabs", lean="Ideal.span__pair__left__add", module=SPAN,
    text="Adding the first element of a pair to the second does not change "
    "the span.  Compare ~ lspprabs .",
    hyps=hyps("k b p"),
    concl=f"|- ( {C3} -> {kp('X', XY)} = {kp('X', 'Y')} )",
    steps=RLMB + RLMK + RLMP + ctx3(C3) + [
        ("qed", "lspprabs", "v pp kk w x y"),
    ],
)

rspprabs2 = dict(
    label="rspprabs2", lean="Ideal.span__pair__add__left", module=SPAN,
    text="Adding the first element of a pair to the second on the right "
    "does not change the span.  Compare ~ rspprabs .",
    hyps=hyps("k b p"),
    concl=f"|- ( {C3} -> {kp('X', YX)} = {kp('X', 'Y')} )",
    steps=[
        ("ci", "ringcom", "b p",
         f"|- ( ( R e. Ring /\\ Y e. B /\\ X e. B ) -> {YX} = {XY} )"),
        ("c", "3com23", "ci"),
        ("pe", "preq2d", "c",
         f"|- ( {C3} -> {{ X , {YX} }} = {{ X , {XY} }} )"),
        ("f", "fveq2d", "pe",
         f"|- ( {C3} -> {kp('X', YX)} = {kp('X', XY)} )"),
        ("a", "rspprabs", "k b p",
         f"|- ( {C3} -> {kp('X', XY)} = {kp('X', 'Y')} )"),
        ("qed", "eqtrd", "f a"),
    ],
)

C3R = "( R e. Ring /\\ Y e. B /\\ X e. B )"
rspprabs3 = dict(
    label="rspprabs3", lean="Ideal.span__pair__add__right", module=SPAN,
    text="Adding the second element of a pair to the first does not change "
    "the span.  Compare ~ rspprabs .",
    hyps=hyps("k b p"),
    concl=f"|- ( {C3} -> {kp(XY, 'Y')} = {kp('X', 'Y')} )",
    steps=[
        ("p1", "prcom", "", f"|- {{ {XY} , Y }} = {{ Y , {XY} }}"),
        ("f1", "fveq2i", "p1",
         f"|- ( K ` {{ {XY} , Y }} ) = ( K ` {{ Y , {XY} }} )"),
        ("p2", "prcom", "", "|- { X , Y } = { Y , X }"),
        ("f2", "fveq2i", "p2",
         "|- ( K ` { X , Y } ) = ( K ` { Y , X } )"),
        ("ai", "rspprabs2", "k b p",
         f"|- ( {C3R} -> {kp('Y', XY)} = {kp('Y', 'X')} )"),
        ("a", "3com23", "ai"),
        ("qed", "3eqtr4g", "a f1 f2"),
    ],
)

rspprabs4 = dict(
    label="rspprabs4", lean="Ideal.span__pair__right__add", module=SPAN,
    text="Adding the second element of a pair to the first on the left "
    "does not change the span.  Compare ~ rspprabs .",
    hyps=hyps("k b p"),
    concl=f"|- ( {C3} -> {kp(YX, 'Y')} = {kp('X', 'Y')} )",
    steps=[
        ("p1", "prcom", "", f"|- {{ {YX} , Y }} = {{ Y , {YX} }}"),
        ("f1", "fveq2i", "p1",
         f"|- ( K ` {{ {YX} , Y }} ) = ( K ` {{ Y , {YX} }} )"),
        ("p2", "prcom", "", "|- { X , Y } = { Y , X }"),
        ("f2", "fveq2i", "p2",
         "|- ( K ` { X , Y } ) = ( K ` { Y , X } )"),
        ("ai", "rspprabs", "k b p",
         f"|- ( {C3R} -> {kp('Y', YX)} = {kp('Y', 'X')} )"),
        ("a", "3com23", "ai"),
        ("qed", "3eqtr4g", "a f1 f2"),
    ],
)

NY = "( N ` Y )"
rspprneg = dict(
    label="rspprneg", lean="Ideal.span__pair__neg", module=SPAN,
    text="Negating the second element of a pair does not change the span.  "
    "Compare ~ rspsnneg .",
    hyps=hyps("k b n"),
    concl=f"|- ( {C3} -> {kp('X', NY)} = {kp('X', 'Y')} )",
    steps=RLMB + RLMK + ctx3(C3) + [
        ("gi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r gi"),
        ("nyi", "grpinvcl", "b n",
         f"|- ( ( R e. Grp /\\ Y e. B ) -> {NY} e. B )"),
        ("ny", "syl2anc", "g y nyi"),
        ("sx", "snssd", "x", f"|- ( {C3} -> {{ X }} C_ B )"),
        ("sny", "snssd", "ny", f"|- ( {C3} -> {{ {NY} }} C_ B )"),
        ("sy", "snssd", "y", f"|- ( {C3} -> {{ Y }} C_ B )"),
        ("u1i", "lspun", "v kk",
         f"|- ( ( {LM} e. LMod /\\ {{ X }} C_ B /\\ {{ {NY} }} C_ B ) -> "
         f"( K ` ( {{ X }} u. {{ {NY} }} ) ) = "
         f"( K ` ( ( K ` {{ X }} ) u. ( K ` {{ {NY} }} ) ) ) )"),
        ("u1", "syl3anc", "w sx sny u1i"),
        ("u2i", "lspun", "v kk",
         f"|- ( ( {LM} e. LMod /\\ {{ X }} C_ B /\\ {{ Y }} C_ B ) -> "
         "( K ` ( { X } u. { Y } ) ) = "
         "( K ` ( ( K ` { X } ) u. ( K ` { Y } ) ) ) )"),
        ("u2", "syl3anc", "w sx sy u2i"),
        ("ngi", "rspsnneg", "k b n",
         f"|- ( ( R e. Ring /\\ Y e. B ) -> ( K ` {{ {NY} }} ) = "
         "( K ` { Y } ) )"),
        ("ng", "syl2anc", "r y ngi"),
        ("e1", "uneq2d", "ng",
         f"|- ( {C3} -> ( ( K ` {{ X }} ) u. ( K ` {{ {NY} }} ) ) = "
         "( ( K ` { X } ) u. ( K ` { Y } ) ) )"),
        ("e2", "fveq2d", "e1",
         f"|- ( {C3} -> ( K ` ( ( K ` {{ X }} ) u. ( K ` {{ {NY} }} ) ) ) "
         "= ( K ` ( ( K ` { X } ) u. ( K ` { Y } ) ) ) )"),
        ("e3", "eqtrd", "u1 e2"),
        ("e4", "eqtr4d", "e3 u2"),
        ("p1", "df-pr", "",
         f"|- {{ X , {NY} }} = ( {{ X }} u. {{ {NY} }} )"),
        ("f1", "fveq2i", "p1",
         f"|- ( K ` {{ X , {NY} }} ) = ( K ` ( {{ X }} u. {{ {NY} }} ) )"),
        ("p2", "df-pr", "", "|- { X , Y } = ( { X } u. { Y } )"),
        ("f2", "fveq2i", "p2",
         "|- ( K ` { X , Y } ) = ( K ` ( { X } u. { Y } ) )"),
        ("qed", "3eqtr4g", "e4 f1 f2"),
    ],
)


def grp3(c):
    """Returns steps giving the group from the first conjunct."""
    return [
        ("r", "simp1", "", f"|- ( {c} -> R e. Ring )"),
        ("x", "simp2", "", f"|- ( {c} -> X e. B )"),
        ("y", "simp3", "", f"|- ( {c} -> Y e. B )"),
        ("gi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r gi"),
    ]


X_Y = "( X .- Y )"
Y_X = "( Y .- X )"
PG = "( +g ` R )"
rspprsub = dict(
    label="rspprsub", lean="Ideal.span__pair__sub__right'", module=SPAN,
    text="Replacing the second element of a pair by the first minus the "
    "second does not change the span.  Compare ~ rspprabs .",
    hyps=hyps("k b m"),
    concl=f"|- ( {C3} -> {kp('X', X_Y)} = {kp('X', 'Y')} )",
    steps=grp3(C3) + [
        eqid("pe", PG),
        eqid("ne", "( invg ` R )"),
        ("svi", "grpsubval", "b pe ne m",
         f"|- ( ( X e. B /\\ Y e. B ) -> {X_Y} = "
         f"( X {PG} ( ( invg ` R ) ` Y ) ) )"),
        ("sv", "syl2anc", "x y svi"),
        ("pr", "preq2d", "sv",
         f"|- ( {C3} -> {{ X , {X_Y} }} = "
         f"{{ X , ( X {PG} ( ( invg ` R ) ` Y ) ) }} )"),
        ("f", "fveq2d", "pr",
         f"|- ( {C3} -> {kp('X', X_Y)} = "
         f"{kp('X', f'( X {PG} ( ( invg ` R ) ` Y ) )')} )"),
        ("nyi", "grpinvcl", "b ne",
         "|- ( ( R e. Grp /\\ Y e. B ) -> ( ( invg ` R ) ` Y ) e. B )"),
        ("ny", "syl2anc", "g y nyi"),
        ("ai", "rspprabs", "k b pe",
         f"|- ( ( R e. Ring /\\ X e. B /\\ ( ( invg ` R ) ` Y ) e. B ) -> "
         f"{kp('X', f'( X {PG} ( ( invg ` R ) ` Y ) )')} = "
         f"{kp('X', '( ( invg ` R ) ` Y )')} )"),
        ("a", "syl3anc", "r x ny ai"),
        ("ngi", "rspprneg", "k b ne",
         f"|- ( {C3} -> {kp('X', '( ( invg ` R ) ` Y )')} = "
         f"{kp('X', 'Y')} )"),
        ("qed", "3eqtrd", "f a ngi"),
    ],
)

rspprsub2 = dict(
    label="rspprsub2", lean="Ideal.span__pair__sub__left", module=SPAN,
    text="Subtracting the first element of a pair from the second does not "
    "change the span.  Compare ~ rspprabs2 .",
    hyps=hyps("k b m"),
    concl=f"|- ( {C3} -> {kp('X', Y_X)} = {kp('X', 'Y')} )",
    steps=grp3(C3) + [
        eqid("pe", PG),
        ("sci", "grpsubcl", "b m",
         f"|- ( ( R e. Grp /\\ Y e. B /\\ X e. B ) -> {Y_X} e. B )"),
        ("sc", "syl3anc", "g y x sci"),
        ("ai", "rspprabs2", "k b pe",
         f"|- ( ( R e. Ring /\\ X e. B /\\ {Y_X} e. B ) -> "
         f"{kp('X', f'( {Y_X} {PG} X )')} = {kp('X', Y_X)} )"),
        ("a", "syl3anc", "r x sc ai"),
        ("npi", "grpnpcan", "b pe m",
         f"|- ( ( R e. Grp /\\ Y e. B /\\ X e. B ) -> "
         f"( {Y_X} {PG} X ) = Y )"),
        ("np", "syl3anc", "g y x npi"),
        ("pr", "preq2d", "np",
         f"|- ( {C3} -> {{ X , ( {Y_X} {PG} X ) }} = {{ X , Y }} )"),
        ("f", "fveq2d", "pr",
         f"|- ( {C3} -> {kp('X', f'( {Y_X} {PG} X )')} = {kp('X', 'Y')} )"),
        ("qed", "eqtr3d", "a f"),
    ],
)

rspprsub3 = dict(
    label="rspprsub3", lean="Ideal.span__pair__sub__right", module=SPAN,
    text="Subtracting the second element of a pair from the first does not "
    "change the span.  Compare ~ rspprabs3 .",
    hyps=hyps("k b m"),
    concl=f"|- ( {C3} -> {kp(X_Y, 'Y')} = {kp('X', 'Y')} )",
    steps=grp3(C3) + [
        eqid("pe", PG),
        ("sci", "grpsubcl", "b m",
         f"|- ( ( R e. Grp /\\ X e. B /\\ Y e. B ) -> {X_Y} e. B )"),
        ("sc", "syl3anc", "g x y sci"),
        ("ai", "rspprabs3", "k b pe",
         f"|- ( ( R e. Ring /\\ {X_Y} e. B /\\ Y e. B ) -> "
         f"{kp(f'( {X_Y} {PG} Y )', 'Y')} = {kp(X_Y, 'Y')} )"),
        ("a", "syl3anc", "r sc y ai"),
        ("npi", "grpnpcan", "b pe m",
         f"|- ( ( R e. Grp /\\ X e. B /\\ Y e. B ) -> "
         f"( {X_Y} {PG} Y ) = X )"),
        ("np", "syl3anc", "g x y npi"),
        ("pr", "preq1d", "np",
         f"|- ( {C3} -> {{ ( {X_Y} {PG} Y ) , Y }} = {{ X , Y }} )"),
        ("f", "fveq2d", "pr",
         f"|- ( {C3} -> {kp(f'( {X_Y} {PG} Y )', 'Y')} = {kp('X', 'Y')} )"),
        ("qed", "eqtr3d", "a f"),
    ],
)

rspprsub4 = dict(
    label="rspprsub4", lean="Ideal.span__pair__sub__left'", module=SPAN,
    text="Replacing the first element of a pair by the second minus the "
    "first does not change the span.  Compare ~ rspprsub .",
    hyps=hyps("k b m"),
    concl=f"|- ( {C3} -> {kp(Y_X, 'Y')} = {kp('X', 'Y')} )",
    steps=[
        ("p1", "prcom", "", f"|- {{ {Y_X} , Y }} = {{ Y , {Y_X} }}"),
        ("f1", "fveq2i", "p1",
         f"|- ( K ` {{ {Y_X} , Y }} ) = ( K ` {{ Y , {Y_X} }} )"),
        ("p2", "prcom", "", "|- { X , Y } = { Y , X }"),
        ("f2", "fveq2i", "p2",
         "|- ( K ` { X , Y } ) = ( K ` { Y , X } )"),
        ("ai", "rspprsub", "k b m",
         f"|- ( {C3R} -> {kp('Y', Y_X)} = {kp('Y', 'X')} )"),
        ("a", "3com23", "ai"),
        ("qed", "3eqtr4g", "a f1 f2"),
    ],
)

AC = "( X .x. Z )"
BD = "( Y .x. W )"
twoidlmulsub = dict(
    label="2idlmulsub", lean="Ideal.mul__sub__mul__mem", module=DEFS,
    text="If two differences are in a two-sided ideal, so is the "
    "difference of the products.  Compare ~ 2idlcpbl .",
    hyps=[("b", HYPS["b"]), ("t", HYPS["t"]), ("m", HYPS["m"]),
          ("r", "|- ( ph -> R e. Ring )"),
          ("i", "|- ( ph -> I e. ( 2Ideal ` R ) )"),
          ("x", "|- ( ph -> X e. B )"), ("y", "|- ( ph -> Y e. B )"),
          ("z", "|- ( ph -> Z e. B )"), ("w", "|- ( ph -> W e. B )"),
          ("xy", "|- ( ph -> ( X .- Y ) e. I )"),
          ("zw", "|- ( ph -> ( Z .- W ) e. I )")],
    concl=f"|- ( ph -> ( {AC} .- {BD} ) e. I )",
    steps=[
        eqid("ue", LI),
        eqid("u2", "( 2Ideal ` R )"),
        eqid("pe", PG),
        ("il", "2idllidld", "i", f"|- ( ph -> I e. {LI} )"),
        ("m1i", "2idlmcl", "u2 b t",
         "|- ( ( ( R e. Ring /\\ I e. ( 2Ideal ` R ) ) /\\ "
         "( ( X .- Y ) e. I /\\ Z e. B ) ) -> "
         "( ( X .- Y ) .x. Z ) e. I )"),
        ("m1", "syl22anc", "r i xy z m1i"),
        ("m2i", "lidlmcl", "ue b t",
         f"|- ( ( ( R e. Ring /\\ I e. {LI} ) /\\ "
         "( Y e. B /\\ ( Z .- W ) e. I ) ) -> "
         "( Y .x. ( Z .- W ) ) e. I )"),
        ("m2", "syl22anc", "r il y zw m2i"),
        ("ai", "lidlacl", "ue pe",
         f"|- ( ( ( R e. Ring /\\ I e. {LI} ) /\\ "
         "( ( ( X .- Y ) .x. Z ) e. I /\\ ( Y .x. ( Z .- W ) ) e. I ) ) -> "
         f"( ( ( X .- Y ) .x. Z ) {PG} ( Y .x. ( Z .- W ) ) ) e. I )"),
        ("a", "syl22anc", "r il m1 m2 ai"),
        ("e1", "ringsubdir", "b t m r x y z"),
        ("e2", "ringsubdi", "b t m r y z w"),
        ("e3", "oveq12d", "e1 e2",
         f"|- ( ph -> ( ( ( X .- Y ) .x. Z ) {PG} ( Y .x. ( Z .- W ) ) ) = "
         f"( ( {AC} .- ( Y .x. Z ) ) {PG} ( ( Y .x. Z ) .- {BD} ) ) )"),
        ("gi", "ringgrp", "", "|- ( R e. Ring -> R e. Grp )"),
        ("g", "syl", "r gi"),
        ("xzi", "ringcl", "b t",
         f"|- ( ( R e. Ring /\\ X e. B /\\ Z e. B ) -> {AC} e. B )"),
        ("xz", "syl3anc", "r x z xzi"),
        ("yzi", "ringcl", "b t",
         "|- ( ( R e. Ring /\\ Y e. B /\\ Z e. B ) -> ( Y .x. Z ) e. B )"),
        ("yz", "syl3anc", "r y z yzi"),
        ("ywi", "ringcl", "b t",
         f"|- ( ( R e. Ring /\\ Y e. B /\\ W e. B ) -> {BD} e. B )"),
        ("yw", "syl3anc", "r y w ywi"),
        ("cni", "grpnpncan", "b pe m",
         f"|- ( ( R e. Grp /\\ ( {AC} e. B /\\ ( Y .x. Z ) e. B /\\ "
         f"{BD} e. B ) ) -> ( ( {AC} .- ( Y .x. Z ) ) {PG} "
         f"( ( Y .x. Z ) .- {BD} ) ) = ( {AC} .- {BD} ) )"),
        ("cn", "syl13anc", "g xz yz yw cni"),
        ("e4", "eqtrd", "e3 cn"),
        ("qed", "eqeltrrd", "e4 a"),
    ],
)

ALL = [
    elrsppr, rspun0, rspdif0, rsppr0, rspprabs, rspprabs2, rspprabs3,
    rspprabs4, rspprneg, rspprsub, rspprsub2, rspprsub3, rspprsub4,
    twoidlmulsub,
]
