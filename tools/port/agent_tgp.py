"""Topological monoids and groups: translations, inversion, division."""
AUTHOR = "opus"
MDEFS = "Mathlib.Topology.Algebra.Monoid.Defs"
MON = "Mathlib.Topology.Algebra.Monoid"
GDEFS = "Mathlib.Topology.Algebra.Group.Defs"
GBASIC = "Mathlib.Topology.Algebra.Group.Basic"
GINV = "Mathlib.Topology.Algebra.Group.ContinuousInv"
GDIV = "Mathlib.Topology.Algebra.Group.ContinuousDiv"
GZPOW = "Mathlib.Topology.Algebra.Group.ZPow"
CMA = "Mathlib.Topology.Algebra.ConstMulAction"

FL = ("1", "|- F = ( x e. X |-> ( A .+ x ) )")
FR = ("1", "|- F = ( x e. X |-> ( x .+ A ) )")
FSL = ("1", "|- F = ( x e. X |-> ( A .- x ) )")
FSR = ("1", "|- F = ( x e. X |-> ( x .- A ) )")
HX = ("2", "|- X = ( Base ` G )")
HP = ("3", "|- .+ = ( +g ` G )")
HM = ("3", "|- .- = ( -g ` G )")
HJ = ("4", "|- J = ( TopOpen ` G )")
DVP = ["$d x A $.", "$d x G $.", "$d x J $.", "$d x X $.", "$d x .+ $."]
DVM = ["$d x y A $.", "$d x y G $.", "$d x y J $.", "$d x y X $.",
       "$d x .- $."]
P2 = "( G e. TopGrp /\\ A e. X )"
HOM = "F e. ( J Homeo J )"
PE = ("pe", "eqid", "", "|- ( +g ` G ) = ( +g ` G )")
NE = ("ne", "eqid", "", "|- ( invg ` G ) = ( invg ` G )")


def thm(label, lean, module, text, hyps, concl, steps, dv=None):
    """Packs one theorem."""
    d = dict(label=label, lean=lean, module=module, text=text,
             hyps=list(hyps), concl=concl, steps=steps)
    if dv:
        d["dvlines"] = dv
    return d


PM = "( G e. TopMnd /\\ A e. X )"
tmdractcn = thm(
    "tmdractcn", "continuous__mul__const", MDEFS,
    "The right group action of element ` A ` in a topological monoid ` G ` "
    "is a continuous function.  Compare ~ tmdlactcn .",
    [FR, HX, HP, HJ], f"|- ( {PM} -> F e. ( J Cn J ) )",
    [
        ("g", "simpl", "", f"|- ( {PM} -> G e. TopMnd )"),
        ("a", "simpr", "", f"|- ( {PM} -> A e. X )"),
        ("t0", "tmdtopon", "4 2"),
        ("t", "syl", "g t0"),
        ("id", "cnmptid", "t", f"|- ( {PM} -> ( x e. X |-> x ) e. "
         "( J Cn J ) )"),
        ("c", "cnmptc", "t t a", f"|- ( {PM} -> ( x e. X |-> A ) e. "
         "( J Cn J ) )"),
        ("p", "cnmpt1plusg", "4 3 g t id c"),
        ("qed", "eqeltrid", "1 p"),
    ],
    DVP,
)

OP = "( oppG ` G )"
OPP = f"( +g ` {OP} )"
tgpracthmeo = thm(
    "tgpracthmeo", "Homeomorph.mulRight", GBASIC,
    "The right group action of element ` A ` in a topological group ` G ` "
    "is a homeomorphism from the group to itself.  Compare "
    "~ tgplacthmeo .",
    [FR, HX, HP, HJ], f"|- ( {P2} -> {HOM} )",
    [
        ("o", "eqid", "", f"|- {OP} = {OP}"),
        ("pe", "eqid", "", f"|- {OPP} = {OPP}"),
        ("op", "oppgplus", "3 o pe", f"|- ( A {OPP} x ) = ( x .+ A )"),
        ("m", "mpteq2i", "op", f"|- ( x e. X |-> ( A {OPP} x ) ) = "
         "( x e. X |-> ( x .+ A ) )"),
        ("f", "eqtr4i", "1 m"),
        ("b", "oppgbas", "o 2"),
        ("j", "oppgtopn", "o 4"),
        ("h", "tgplacthmeo", "f b pe j"),
        ("t", "oppgtgp", "o"),
        ("qed", "sylan", "t h"),
    ],
    DVP,
)


def coset(label, lean, text, fhyp, hmeo, kind):
    """Image of an open or closed set, or closure or interior, under a
    translation."""
    if kind == "opn":
        a3 = f"( {P2[2:-2]} /\\ U e. J )"
        concl = "( F \" U ) e. J"
    elif kind == "cld":
        a3 = f"( {P2[2:-2]} /\\ S e. ( Clsd ` J ) )"
        concl = "( F \" S ) e. ( Clsd ` J )"
    else:
        a3 = f"( {P2[2:-2]} /\\ S C_ X )"
        concl = (f"( ( {kind} ` J ) ` ( F \" S ) ) = "
                 f"( F \" ( ( {kind} ` J ) ` S ) )")
    steps = [
        ("h", hmeo, "1 2 3 4"),
        ("h3", "3adant3", "h", f"|- ( {a3} -> {HOM} )"),
    ]
    if kind == "opn":
        steps += [
            ("u", "simp3", "", f"|- ( {a3} -> U e. J )"),
            ("i", "hmeoima", "", f"|- ( ( {HOM} /\\ U e. J ) -> "
             "( F \" U ) e. J )"),
            ("qed", "syl2anc", "h3 u i"),
        ]
    elif kind == "cld":
        steps += [
            ("e", "eqid", "", "|- U. J = U. J"),
            ("s", "simp3", "", f"|- ( {a3} -> S e. ( Clsd ` J ) )"),
            ("ss0", "cldss", "e", "|- ( S e. ( Clsd ` J ) -> S C_ U. J )"),
            ("ss", "syl", "s ss0"),
            ("bi", "hmeocld", "e", f"|- ( ( {HOM} /\\ S C_ U. J ) -> "
             "( S e. ( Clsd ` J ) <-> ( F \" S ) e. ( Clsd ` J ) ) )"),
            ("b", "syl2anc", "h3 ss bi"),
            ("qed", "mpbid", "s b"),
        ]
    else:
        steps += [
            ("e", "eqid", "", "|- U. J = U. J"),
            ("g", "simp1", "", f"|- ( {a3} -> G e. TopGrp )"),
            ("t0", "tgptopon", "4 2"),
            ("t", "syl", "g t0"),
            ("xu", "toponuni", "", "|- ( J e. ( TopOn ` X ) -> X = U. J )"),
            ("x", "syl", "t xu"),
            ("s", "simp3", "", f"|- ( {a3} -> S C_ X )"),
            ("ss", "sseqtrd", "s x"),
            ("bi", "hmeocls" if kind == "cls" else "hmeontr", "e",
             f"|- ( ( {HOM} /\\ S C_ U. J ) -> {concl} )"),
            ("qed", "syl2anc", "h3 ss bi"),
        ]
    return thm(label, lean, GBASIC if kind in ("opn", "cld") else CMA,
               text, [fhyp, HX, HP, HJ], f"|- ( {a3} -> {concl} )", steps,
               DVP)


tgplactopn = coset(
    "tgplactopn", "IsOpen.leftCoset",
    "A left translate of an open set in a topological group is open.",
    FL, "tgplacthmeo", "opn")
tgplactcld = coset(
    "tgplactcld", "IsClosed.leftCoset",
    "A left translate of a closed set in a topological group is closed.",
    FL, "tgplacthmeo", "cld")
tgpractopn = coset(
    "tgpractopn", "IsOpen.rightCoset",
    "A right translate of an open set in a topological group is open.",
    FR, "tgpracthmeo", "opn")
tgpractcld = coset(
    "tgpractcld", "IsClosed.rightCoset",
    "A right translate of a closed set in a topological group is closed.",
    FR, "tgpracthmeo", "cld")
tgplactcls = coset(
    "tgplactcls", "closure__smul",
    "The closure of a left translate is the left translate of the closure, "
    "in a topological group.",
    FL, "tgplacthmeo", "cls")
tgplactntr = coset(
    "tgplactntr", "interior__smul",
    "The interior of a left translate is the left translate of the "
    "interior, in a topological group.",
    FL, "tgplacthmeo", "int")

IJ = ("j", "|- J = ( TopOpen ` G )")
II = ("i", "|- I = ( invg ` G )")
IH = "I e. ( J Homeo J )"
tgpinvopn = thm(
    "tgpinvopn", "IsOpen.inv", GINV,
    "The image of an open set under inversion in a topological group is "
    "open.",
    [IJ, II], "|- ( ( G e. TopGrp /\\ U e. J ) -> ( I \" U ) e. J )",
    [
        ("h", "grpinvhmeo", "j i"),
        ("o", "hmeoima", "", f"|- ( ( {IH} /\\ U e. J ) -> "
         "( I \" U ) e. J )"),
        ("qed", "sylan", "h o"),
    ],
)

AC = "( G e. TopGrp /\\ S e. ( Clsd ` J ) )"
tgpinvcld = thm(
    "tgpinvcld", "IsClosed.inv", GINV,
    "The image of a closed set under inversion in a topological group is "
    "closed.",
    [IJ, II], f"|- ( {AC} -> ( I \" S ) e. ( Clsd ` J ) )",
    [
        ("h0", "grpinvhmeo", "j i"),
        ("g", "simpl", "", f"|- ( {AC} -> G e. TopGrp )"),
        ("h", "syl", "g h0"),
        ("e", "eqid", "", "|- U. J = U. J"),
        ("s", "simpr", "", f"|- ( {AC} -> S e. ( Clsd ` J ) )"),
        ("ss0", "cldss", "e", "|- ( S e. ( Clsd ` J ) -> S C_ U. J )"),
        ("ss", "syl", "s ss0"),
        ("bi", "hmeocld", "e", f"|- ( ( {IH} /\\ S C_ U. J ) -> "
         "( S e. ( Clsd ` J ) <-> ( I \" S ) e. ( Clsd ` J ) ) )"),
        ("b", "syl2anc", "h ss bi"),
        ("qed", "mpbid", "s b"),
    ],
)

AS = "( G e. TopGrp /\\ S C_ X )"
KS = "( ( cls ` J ) ` S )"
KI = "( ( cls ` J ) ` ( I \" S ) )"
tgpinvcls = thm(
    "tgpinvcls", "inv__closure", GINV,
    "The image of the closure of a set under inversion in a topological "
    "group is the closure of its image.",
    [IJ, II, ("x", "|- X = ( Base ` G )")],
    f"|- ( {AS} -> ( I \" {KS} ) = {KI} )",
    [
        ("h0", "grpinvhmeo", "j i"),
        ("g", "simpl", "", f"|- ( {AS} -> G e. TopGrp )"),
        ("h", "syl", "g h0"),
        ("e", "eqid", "", "|- U. J = U. J"),
        ("t0", "tgptopon", "j x"),
        ("t", "syl", "g t0"),
        ("xu", "toponuni", "", "|- ( J e. ( TopOn ` X ) -> X = U. J )"),
        ("xx", "syl", "t xu"),
        ("s", "simpr", "", f"|- ( {AS} -> S C_ X )"),
        ("ss", "sseqtrd", "s xx"),
        ("bi", "hmeocls", "e", f"|- ( ( {IH} /\\ S C_ U. J ) -> "
         f"{KI} = ( I \" {KS} ) )"),
        ("c", "syl2anc", "h ss bi"),
        ("qed", "eqcomd", "c"),
    ],
)

NA = "( ( invg ` G ) ` A )"
NX = "( ( invg ` G ) ` x )"
RM = f"( x e. X |-> ( x ( +g ` G ) {NA} ) )"
tgpsubrhmeo = thm(
    "tgpsubrhmeo", "Homeomorph.divRight", GDIV,
    "Subtracting a fixed element on the right is a homeomorphism from a "
    "topological group to itself.  Compare ~ tgpracthmeo .",
    [FSR, HX, HM, HJ], f"|- ( {P2} -> {HOM} )",
    [
        PE, NE,
        ("sv", "grpsubval", "2 pe ne 3", f"|- ( ( x e. X /\\ A e. X ) -> "
         f"( x .- A ) = ( x ( +g ` G ) {NA} ) )"),
        ("sv1", "ancoms", "sv"),
        ("sv2", "adantll", "sv1", f"|- ( ( {P2} /\\ x e. X ) -> "
         f"( x .- A ) = ( x ( +g ` G ) {NA} ) )"),
        ("m", "mpteq2dva", "sv2"),
        ("f", "eqtrid", "1 m"),
        ("ga", "tgpgrp", "", "|- ( G e. TopGrp -> G e. Grp )"),
        ("na", "grpinvcl", "2 ne", f"|- ( ( G e. Grp /\\ A e. X ) -> "
         f"{NA} e. X )"),
        ("na2", "sylan", "ga na"),
        ("e", "eqid", "", f"|- {RM} = {RM}"),
        ("h", "tgpracthmeo", "e 2 pe 4"),
        ("g", "simpl", "", f"|- ( {P2} -> G e. TopGrp )"),
        ("h2", "syl2anc", "g na2 h"),
        ("qed", "eqeltrd", "f h2"),
    ],
    DVM,
)

LM = "( y e. X |-> ( A ( +g ` G ) y ) )"
LMH = f"{LM} e. ( J Homeo J )"
NH = "( invg ` G ) e. ( J Homeo J )"
tgpsublhmeo = thm(
    "tgpsublhmeo", "Homeomorph.divLeft", GDIV,
    "Subtracting from a fixed element is a homeomorphism from a "
    "topological group to itself.",
    [FSL, HX, HM, HJ], f"|- ( {P2} -> {HOM} )",
    [
        PE, NE,
        ("g", "simpl", "", f"|- ( {P2} -> G e. TopGrp )"),
        ("ga", "tgpgrp", "", "|- ( G e. TopGrp -> G e. Grp )"),
        ("gr", "syl", "g ga"),
        ("nf0", "grpinvf", "2 ne", "|- ( G e. Grp -> ( invg ` G ) : "
         "X --> X )"),
        ("nf", "syl", "gr nf0"),
        ("nm", "feqmptd", "nf", f"|- ( {P2} -> ( invg ` G ) = "
         f"( x e. X |-> {NX} ) )"),
        ("ncl0", "grpinvcl", "2 ne", f"|- ( ( G e. Grp /\\ x e. X ) -> "
         f"{NX} e. X )"),
        ("ncl", "sylan", "gr ncl0"),
        ("lm", "eqidd", "", f"|- ( {P2} -> {LM} = {LM} )"),
        ("sub", "oveq2", "", f"|- ( y = {NX} -> ( A ( +g ` G ) y ) = "
         f"( A ( +g ` G ) {NX} ) )"),
        ("co", "fmptco", "ncl nm lm sub"),
        ("sv", "grpsubval", "2 pe ne 3", f"|- ( ( A e. X /\\ x e. X ) -> "
         f"( A .- x ) = ( A ( +g ` G ) {NX} ) )"),
        ("sv2", "adantll", "sv", f"|- ( ( {P2} /\\ x e. X ) -> "
         f"( A .- x ) = ( A ( +g ` G ) {NX} ) )"),
        ("m", "mpteq2dva", "sv2"),
        ("f", "eqtrid", "1 m"),
        ("f2", "eqtr4d", "f co"),
        ("ih0", "grpinvhmeo", "4 ne"),
        ("ih", "syl", "g ih0"),
        ("le", "eqid", "", f"|- {LM} = {LM}"),
        ("lh", "tgplacthmeo", "le 2 pe 4"),
        ("hc", "hmeoco", "", f"|- ( ( {NH} /\\ {LMH} ) -> "
         f"( {LM} o. ( invg ` G ) ) e. ( J Homeo J ) )"),
        ("h", "syl2anc", "ih lh hc"),
        ("qed", "eqeltrd", "f2 h"),
    ],
    DVM,
)


def subcn(label, lean, fhyp, hmeo, text):
    """Continuity of a subtraction map from its homeomorphism."""
    return thm(
        label, lean, GDIV, text, [fhyp, HX, HM, HJ],
        f"|- ( {P2} -> F e. ( J Cn J ) )",
        [
            ("h", hmeo, "1 2 3 4"),
            ("c", "hmeocn", "", f"|- ( {HOM} -> F e. ( J Cn J ) )"),
            ("qed", "syl", "h c"),
        ],
        DVM,
    )


tgpsublcn = subcn(
    "tgpsublcn", "continuous__div__left'", FSL, "tgpsublhmeo",
    "Subtracting from a fixed element is continuous in a topological "
    "group.")
tgpsubrcn = subcn(
    "tgpsubrcn", "continuous__div__right'", FSR, "tgpsubrhmeo",
    "Subtracting a fixed element on the right is continuous in a "
    "topological group.")

CJ = ("j", "|- J = ( TopOpen ` G )")
CK = ("k", "|- ( ph -> K e. ( TopOn ` X ) )")
CA = ("a", "|- ( ph -> ( x e. X |-> A ) e. ( K Cn J ) )")
CB = ("b", "|- ( ph -> ( x e. X |-> B ) e. ( K Cn J ) )")
DVC = ["$d x G $.", "$d x J $.", "$d x K $.", "$d x ph $.", "$d x X $."]
tgpcnmptinv = thm(
    "tgpcnmptinv", "Continuous.inv", GDEFS,
    "The pointwise inverse of a continuous function into a topological "
    "group is continuous.  Compare ~ cnmpt1plusg .",
    [CJ, ("i", "|- I = ( invg ` G )"), ("g", "|- ( ph -> G e. TopGrp )"),
     CK, CA],
    "|- ( ph -> ( x e. X |-> ( I ` A ) ) e. ( K Cn J ) )",
    [
        ("c0", "tgpinv", "j i"),
        ("c1", "syl", "g c0"),
        ("qed", "cnmpt11f", "k a c1"),
    ],
    DVC + ["$d x I $."],
)

tgpcnmptsub = thm(
    "tgpcnmptsub", "Continuous.div'", GDEFS,
    "The pointwise difference of two continuous functions into a "
    "topological group is continuous.  Compare ~ cnmpt1plusg .",
    [CJ, ("m", "|- .- = ( -g ` G )"), ("g", "|- ( ph -> G e. TopGrp )"),
     CK, CA, CB],
    "|- ( ph -> ( x e. X |-> ( A .- B ) ) e. ( K Cn J ) )",
    [
        ("c0", "tgpsubcn", "j m"),
        ("c1", "syl", "g c0"),
        ("qed", "cnmpt12f", "k a b c1"),
    ],
    DVC + ["$d x .- $."],
)


def mulg(label, lean, module, text, grp, num, base_lem, topon):
    """Continuity of a pointwise group multiple."""
    bg = "( Base ` G )"
    return thm(
        label, lean, module, text,
        [CJ, ("t", "|- .x. = ( .g ` G )"), ("g", f"|- ( ph -> G e. {grp} )"),
         CK, ("n", f"|- ( ph -> N e. {num} )"), CA],
        "|- ( ph -> ( x e. X |-> ( N .x. A ) ) e. ( K Cn J ) )",
        [
            ("be", "eqid", "", f"|- {bg} = {bg}"),
            ("m0", base_lem, "j t be", f"|- ( ( G e. {grp} /\\ N e. {num} ) "
             f"-> ( y e. {bg} |-> ( N .x. y ) ) e. ( J Cn J ) )"),
            ("m1", "syl2anc", "g n m0"),
            ("tp0", topon, "j be"),
            ("tp", "syl", "g tp0"),
            ("sub", "oveq2", "", "|- ( y = A -> ( N .x. y ) = "
             "( N .x. A ) )"),
            ("qed", "cnmpt11", "k a tp m1 sub"),
        ],
        ["$d x y G $.", "$d x y J $.", "$d x y K $.", "$d x y ph $.",
         "$d x y X $.", "$d x y N $.", "$d x y .x. $.", "$d y A $."],
    )


tmdcnmptmulg = mulg(
    "tmdcnmptmulg", "Continuous.pow", MON,
    "A fixed multiple of a continuous function into a topological monoid "
    "is continuous.  Compare ~ tmdmulg .",
    "TopMnd", "NN0", "tmdmulg", "tmdtopon")
tgpcnmptmulg = mulg(
    "tgpcnmptmulg", "Continuous.zpow", GZPOW,
    "An integer multiple of a continuous function into a topological group "
    "is continuous.  Compare ~ tgpmulg .",
    "TopGrp", "ZZ", "tgpmulg", "tgptopon")

ALL = [
    tmdractcn, tgpracthmeo, tgplactopn, tgplactcld, tgpractopn, tgpractcld,
    tgplactcls, tgplactntr, tgpinvopn, tgpinvcld, tgpinvcls, tgpsubrhmeo,
    tgpsublhmeo, tgpsublcn, tgpsubrcn, tgpcnmptinv, tgpcnmptsub,
    tmdcnmptmulg, tgpcnmptmulg,
]
