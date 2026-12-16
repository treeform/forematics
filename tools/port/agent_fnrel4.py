"""Function update, from Mathlib.Logic.Function.Basic: values, equality
with another function and composition.  Function.update f a b is written
( F sSet <. X , Y >. ) here, see ~ setsval and agent_fnrel3.py ."""
AUTHOR = "opus"
BASIC = "Mathlib.Logic.Function.Basic"


def thm(label, lean, text, concl, steps, hyps=(), module=BASIC, dv=()):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=list(steps), dvlines=list(dv),
    )


UPD = "( F sSet <. X , Y >. )"
P1 = "( F e. V /\\ X e. U /\\ Y e. W )"
IFZ = "if ( Z = X , Y , ( F ` Z ) )"
IFX = "if ( X = X , Y , ( F ` X ) )"
NE = f"( {P1} /\\ Z =/= X )"
fvsetsif = thm(
    "fvsetsif", "Function.update__apply",
    "The value of the structure replacement function at any argument, by "
    "cases.  Compare ~ fvsetsid and ~ fvsetsne .",
    f"|- ( {P1} -> ( {UPD} ` Z ) = {IFZ} )",
    [
        ("s1", "fveq2", "", f"|- ( Z = X -> ( {UPD} ` Z ) = ( {UPD} ` X ) )"),
        ("s2", "eqeq1", "", "|- ( Z = X -> ( Z = X <-> X = X ) )"),
        ("s3", "fveq2", "", "|- ( Z = X -> ( F ` Z ) = ( F ` X ) )"),
        ("s4", "ifbieq2d", "s2 s3", f"|- ( Z = X -> {IFZ} = {IFX} )"),
        ("s5", "eqeq12d", "s1 s4"),
        ("n1", "simpl1", "", f"|- ( {NE} -> F e. V )"),
        ("n2", "simpl3", "", f"|- ( {NE} -> Y e. W )"),
        ("n3", "simpr", "", f"|- ( {NE} -> Z =/= X )"),
        ("n4", "fvsetsne", "", "|- ( ( F e. V /\\ Y e. W /\\ Z =/= X ) -> "
         f"( {UPD} ` Z ) = ( F ` Z ) )"),
        ("n5", "syl3anc", "n1 n2 n3 n4"),
        ("n6", "neneqd", "n3"),
        ("n7", "iffalsed", "n6", f"|- ( {NE} -> {IFZ} = ( F ` Z ) )"),
        ("n8", "eqtr4d", "n5 n7"),
        ("x1", "fvsetsid", "", f"|- ( {P1} -> ( {UPD} ` X ) = Y )"),
        ("x2", "eqidd", "", f"|- ( {P1} -> X = X )"),
        ("x3", "iftrued", "x2", f"|- ( {P1} -> {IFX} = Y )"),
        ("x4", "eqtr4d", "x1 x3"),
        ("qed", "pm2.61ne", "s5 n8 x4"),
    ],
)

FA = "( F e. V /\\ F : A --> B )"
P2 = f"( {FA} /\\ ( X e. A /\\ Y e. B ) /\\ G : A --> B )"
D = "( A \\ { X } )"
PHI = f"( {UPD} ` z ) = ( G ` z )"
PSI = "( F ` z ) = ( G ` z )"
Q2 = f"( {P2} /\\ z e. {D} )"
setseqb = thm(
    "setseqb", "Function.update__eq__iff",
    "A function with one value replaced equals another function on the "
    "same domain iff the new value is the value of the other function and "
    "the two functions agree everywhere else.  Compare ~ setsfvidb .",
    f"|- ( {P2} -> ( {UPD} = G <-> ( Y = ( G ` X ) /\\ "
    f"A. z e. {D} {PSI} ) ) )",
    [
        ("fv", "simp1", "", f"|- ( {P2} -> {FA} )"),
        ("f0", "simp1l", "", f"|- ( {P2} -> F e. V )"),
        ("x", "simp2l", "", f"|- ( {P2} -> X e. A )"),
        ("y", "simp2r", "", f"|- ( {P2} -> Y e. B )"),
        ("g", "simp3", "", f"|- ( {P2} -> G : A --> B )"),
        ("u0", "fsets", "", f"|- ( ( {FA} /\\ X e. A /\\ Y e. B ) -> "
         f"{UPD} : A --> B )"),
        ("u", "syl3anc", "fv x y u0"),
        ("un", "ffnd", "u"),
        ("gn", "ffnd", "g"),
        ("e0", "eqfnfv", "", f"|- ( ( {UPD} Fn A /\\ G Fn A ) -> "
         f"( {UPD} = G <-> A. z e. A {PHI} ) )"),
        ("e", "syl2anc", "un gn e0"),
        ("d0", "difsnid", "",
         f"|- ( X e. A -> ( {D} u. {{ X }} ) = A )"),
        ("d1", "syl", "x d0"),
        ("d2", "eqcomd", "d1"),
        ("r1", "raleqdv", "d2", f"|- ( {P2} -> ( A. z e. A {PHI} <-> "
         f"A. z e. ( {D} u. {{ X }} ) {PHI} ) )"),
        ("r2", "ralunb", "", f"|- ( A. z e. ( {D} u. {{ X }} ) {PHI} <-> "
         f"( A. z e. {D} {PHI} /\\ A. z e. {{ X }} {PHI} ) )"),
        ("r3", "bitrdi", "r1 r2"),
        ("q1", "fveq2", "",
         f"|- ( z = X -> ( {UPD} ` z ) = ( {UPD} ` X ) )"),
        ("q2", "fveq2", "", "|- ( z = X -> ( G ` z ) = ( G ` X ) )"),
        ("q3", "eqeq12d", "q1 q2"),
        ("sg0", "ralsng", "q3", f"|- ( X e. A -> ( A. z e. {{ X }} {PHI} "
         f"<-> ( {UPD} ` X ) = ( G ` X ) ) )"),
        ("sg", "syl", "x sg0"),
        ("fx0", "fvsetsid", "", "|- ( ( F e. V /\\ X e. A /\\ Y e. B ) -> "
         f"( {UPD} ` X ) = Y )"),
        ("fx", "syl3anc", "f0 x y fx0"),
        ("sg2", "eqeq1d", "fx", f"|- ( {P2} -> ( ( {UPD} ` X ) = "
         "( G ` X ) <-> Y = ( G ` X ) ) )"),
        ("sg3", "bitrd", "sg sg2"),
        ("h0", "eldifsni", "", f"|- ( z e. {D} -> z =/= X )"),
        ("h1", "adantl", "h0", f"|- ( {Q2} -> z =/= X )"),
        ("hf", "adantr", "f0", f"|- ( {Q2} -> F e. V )"),
        ("hy", "adantr", "y", f"|- ( {Q2} -> Y e. B )"),
        ("h2i", "fvsetsne", "", "|- ( ( F e. V /\\ Y e. B /\\ z =/= X ) "
         f"-> ( {UPD} ` z ) = ( F ` z ) )"),
        ("h2", "syl3anc", "hf hy h1 h2i"),
        ("h3", "eqeq1d", "h2", f"|- ( {Q2} -> ( {PHI} <-> {PSI} ) )"),
        ("rd", "ralbidva", "h3"),
        ("a", "anbi12d", "rd sg3"),
        ("t", "3bitrd", "e r3 a"),
        ("qed", "biancomd", "t"),
    ],
    dv=["$d z A $.", "$d z B $.", "$d z F $.", "$d z G $.", "$d z V $.",
        "$d z X $.", "$d z Y $."],
)

HC = "( H e. W /\\ H : B --> C )"
P3 = f"( {FA} /\\ ( X e. A /\\ Y e. B ) /\\ {HC} )"
HF = "( H o. F )"
RHS = f"( {HF} sSet <. X , ( H ` Y ) >. )"
LHS = f"( H o. {UPD} )"
Q3 = f"( {P3} /\\ z e. A )"
IFH = "if ( z = X , ( H ` Y ) , ( H ` ( F ` z ) ) )"
cosets = thm(
    "cosets", "Function.comp__update",
    "Composing a function with a function whose value at one point was "
    "replaced is the same as replacing the value of the composition by the "
    "image of the new value.",
    f"|- ( {P3} -> {LHS} = {RHS} )",
    [
        ("fv", "simp1", "", f"|- ( {P3} -> {FA} )"),
        ("f0", "simp1l", "", f"|- ( {P3} -> F e. V )"),
        ("fa", "simp1r", "", f"|- ( {P3} -> F : A --> B )"),
        ("x", "simp2l", "", f"|- ( {P3} -> X e. A )"),
        ("y", "simp2r", "", f"|- ( {P3} -> Y e. B )"),
        ("h0", "simp3l", "", f"|- ( {P3} -> H e. W )"),
        ("hb", "simp3r", "", f"|- ( {P3} -> H : B --> C )"),
        ("u0", "fsets", "", f"|- ( ( {FA} /\\ X e. A /\\ Y e. B ) -> "
         f"{UPD} : A --> B )"),
        ("u", "syl3anc", "fv x y u0"),
        ("l0", "fco", "", f"|- ( ( H : B --> C /\\ {UPD} : A --> B ) -> "
         f"{LHS} : A --> C )"),
        ("l", "syl2anc", "hb u l0"),
        ("ln", "ffnd", "l"),
        ("hf0", "fco", "", "|- ( ( H : B --> C /\\ F : A --> B ) -> "
         f"{HF} : A --> C )"),
        ("hf", "syl2anc", "hb fa hf0"),
        ("hx0", "coexg", "", f"|- ( ( H e. W /\\ F e. V ) -> {HF} e. _V )"),
        ("hx", "syl2anc", "h0 f0 hx0"),
        ("hfv", "jca", "hx hf"),
        ("hy", "ffvelcdmd", "hb y"),
        ("r0", "fsets", "", f"|- ( ( ( {HF} e. _V /\\ {HF} : A --> C ) /\\ "
         f"X e. A /\\ ( H ` Y ) e. C ) -> {RHS} : A --> C )"),
        ("r", "syl3anc", "hfv x hy r0"),
        ("rn", "ffnd", "r"),
        ("e0", "eqfnfv", "", f"|- ( ( {LHS} Fn A /\\ {RHS} Fn A ) -> "
         f"( {LHS} = {RHS} <-> A. z e. A ( {LHS} ` z ) = ( {RHS} ` z ) ) )"),
        ("e", "syl2anc", "ln rn e0"),
        ("z", "simpr", "", f"|- ( {Q3} -> z e. A )"),
        ("uq", "adantr", "u", f"|- ( {Q3} -> {UPD} : A --> B )"),
        ("p1i", "fvco3", "", f"|- ( ( {UPD} : A --> B /\\ z e. A ) -> "
         f"( {LHS} ` z ) = ( H ` ( {UPD} ` z ) ) )"),
        ("p1", "syl2anc", "uq z p1i"),
        ("fq", "adantr", "f0", f"|- ( {Q3} -> F e. V )"),
        ("xq", "adantr", "x", f"|- ( {Q3} -> X e. A )"),
        ("yq", "adantr", "y", f"|- ( {Q3} -> Y e. B )"),
        ("p2i", "fvsetsif", "", "|- ( ( F e. V /\\ X e. A /\\ Y e. B ) -> "
         f"( {UPD} ` z ) = if ( z = X , Y , ( F ` z ) ) )"),
        ("p2", "syl3anc", "fq xq yq p2i"),
        ("p3", "fveq2d", "p2", f"|- ( {Q3} -> ( H ` ( {UPD} ` z ) ) = "
         "( H ` if ( z = X , Y , ( F ` z ) ) ) )"),
        ("p4", "fvif", "", "|- ( H ` if ( z = X , Y , ( F ` z ) ) ) = "
         f"{IFH}"),
        ("p5", "eqtrd", "p1 p3"),
        ("p6", "eqtrdi", "p5 p4"),
        ("hxq", "adantr", "hx", f"|- ( {Q3} -> {HF} e. _V )"),
        ("hyq", "adantr", "hy", f"|- ( {Q3} -> ( H ` Y ) e. C )"),
        ("p7i", "fvsetsif", "", f"|- ( ( {HF} e. _V /\\ X e. A /\\ "
         f"( H ` Y ) e. C ) -> ( {RHS} ` z ) = "
         f"if ( z = X , ( H ` Y ) , ( {HF} ` z ) ) )"),
        ("p7", "syl3anc", "hxq xq hyq p7i"),
        ("faq", "adantr", "fa", f"|- ( {Q3} -> F : A --> B )"),
        ("p8i", "fvco3", "", "|- ( ( F : A --> B /\\ z e. A ) -> "
         f"( {HF} ` z ) = ( H ` ( F ` z ) ) )"),
        ("p8", "syl2anc", "faq z p8i"),
        ("p9", "ifeq2d", "p8", f"|- ( {Q3} -> if ( z = X , ( H ` Y ) , "
         f"( {HF} ` z ) ) = {IFH} )"),
        ("p10", "eqtrd", "p7 p9"),
        ("p11", "eqtr4d", "p6 p10"),
        ("ra", "ralrimiva", "p11"),
        ("qed", "mpbird", "ra e"),
    ],
    dv=["$d z A $.", "$d z B $.", "$d z C $.", "$d z F $.", "$d z H $.",
        "$d z V $.", "$d z W $.", "$d z X $.", "$d z Y $."],
)

ALL = [fvsetsif, setseqb, cosets]
