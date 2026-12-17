"""Derivatives, third pass: negation, reciprocal, real sine, linear bounds."""
AUTHOR = "opus"
ADD = "Mathlib.Analysis.Calculus.Deriv.Add"
INV = "Mathlib.Analysis.Calculus.Deriv.Inv"
TRIG = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv"
MV = "Mathlib.Analysis.Calculus.Deriv.MeanValue"

HS = ("s", "|- ( ph -> S e. { RR , CC } )")
PX = "( ph /\\ x e. X )"
PS = "( ph /\\ x e. S )"

NEGID = dict(
    label="dvmptnegid", lean="deriv__neg''", module=ADD,
    text=("The derivative of the negation function is the constant "
          "` -u 1 ` .  Combines ~ dvmptneg and ~ dvmptid ."),
    hyps=[HS],
    concl="|- ( ph -> ( S _D ( x e. S |-> -u x ) ) = ( x e. S |-> -u 1 ) )",
    dvlines=["$d x ph $.", "$d x S $."],
    steps=[
        ("ss0", "recnprss", "", "|- ( S e. { RR , CC } -> S C_ CC )"),
        ("ss", "syl", "s ss0"),
        ("xc", "sselda", "ss", f"|- ( {PS} -> x e. CC )"),
        ("one", "1cnd", "", f"|- ( {PS} -> 1 e. CC )"),
        ("id", "dvmptid", "s",
         "|- ( ph -> ( S _D ( x e. S |-> x ) ) = ( x e. S |-> 1 ) )"),
        ("qed", "dvmptneg", "s xc one id"),
    ],
)

REC = dict(
    label="dvmptrec", lean="deriv__fun__inv''", module=INV,
    text=("Function-builder for derivative, chain rule for the reciprocal "
          "function.  Special case of ~ dvrecg ."),
    hyps=[
        HS,
        ("a", "|- ( ( ph /\\ x e. X ) -> A e. ( CC \\ { 0 } ) )"),
        ("b", "|- ( ( ph /\\ x e. X ) -> B e. V )"),
        ("da", "|- ( ph -> ( S _D ( x e. X |-> A ) ) = ( x e. X |-> B ) )"),
    ],
    concl=("|- ( ph -> ( S _D ( x e. X |-> ( 1 / A ) ) ) = "
           "( x e. X |-> -u ( B / ( A ^ 2 ) ) ) )"),
    dvlines=["$d x ph $.", "$d x S $.", "$d x V $.", "$d x X $."],
    steps=[
        ("one", "1cnd", "", "|- ( ph -> 1 e. CC )"),
        ("r", "dvrecg", "s one a b da"),
        ("ac0", "eldifi", "",
         "|- ( A e. ( CC \\ { 0 } ) -> A e. CC )"),
        ("ac", "syl", "a ac0"),
        ("bc", "dvmptcl", "s ac b da"),
        ("m", "mullidd", "bc"),
        ("m2", "oveq1d", "m",
         f"|- ( {PX} -> ( ( 1 x. B ) / ( A ^ 2 ) ) = ( B / ( A ^ 2 ) ) )"),
        ("m3", "negeqd", "m2"),
        ("m4", "mpteq2dva", "m3"),
        ("qed", "eqtrd", "r m4"),
    ],
)

PT = "( T. /\\ x e. RR )"
RESIN = dict(
    label="dvresin", lean="Real.deriv__sin", module=TRIG,
    text="Derivative of the sine function on the reals.",
    hyps=[],
    concl=("|- ( RR _D ( x e. RR |-> ( sin ` x ) ) ) = "
           "( x e. RR |-> ( cos ` x ) )"),
    steps=[
        ("r", "reelprrecn", ""),
        ("s", "a1i", "r", "|- ( T. -> RR e. { RR , CC } )"),
        ("xr", "simpr", "", f"|- ( {PT} -> x e. RR )"),
        ("xc", "recnd", "xr"),
        ("one", "1cnd", "", f"|- ( {PT} -> 1 e. CC )"),
        ("id", "dvmptid", "s",
         "|- ( T. -> ( RR _D ( x e. RR |-> x ) ) = ( x e. RR |-> 1 ) )"),
        ("d", "dvmptsin", "s xc one id"),
        ("cc", "coscld", "xc"),
        ("m", "mulridd", "cc"),
        ("m2", "mpteq2dva", "m"),
        ("e", "eqtrd", "d m2"),
        ("qed", "mptru", "e"),
    ],
)

IC = "( M [,] N )"
IO = "( M (,) N )"
TJ = "( TopOpen ` CCfld )"
PR = "( ph /\\ x e. RR )"
PO = f"( ph /\\ x e. {IO} )"
LIN_HYPS = [
    ("m", "|- ( ph -> M e. RR )"),
    ("n", "|- ( ph -> N e. RR )"),
    ("a", f"|- ( ph -> ( x e. {IC} |-> A ) e. ( {IC} -cn-> RR ) )"),
    ("b", (f"|- ( ph -> ( RR _D ( x e. {IO} |-> A ) ) = "
           f"( x e. {IO} |-> B ) )")),
    ("c", "|- ( ph -> C e. RR )"),
]
LIN_TAIL = [
    ("x", f"|- ( ph -> X e. {IC} )"),
    ("y", f"|- ( ph -> Y e. {IC} )"),
    ("l", "|- ( ph -> X <_ Y )"),
    ("p", "|- ( x = X -> A = P )"),
    ("r", "|- ( x = Y -> A = R )"),
]
LIN_DV = ["$d x C $.", "$d x M $.", "$d x N $.", "$d x P $.", "$d x R $.",
          "$d x X $.", "$d x Y $.", "$d x ph $."]


def linear():
    """Returns steps for continuity and derivative of x |-> ( C x. x ).

    Step cc is the continuity on the closed interval, step dd the
    derivative on the open interval, step m1 says ( C x. 1 ) = C, and
    steps q1 and s1 evaluate the linear function at X and Y.
    """
    return [
        ("j", "eqid", "", f"|- {TJ} = {TJ}"),
        ("mc", "mulcn", "j",
         f"|- x. e. ( ( {TJ} tX {TJ} ) Cn {TJ} )"),
        ("ic", "iccssre", "",
         f"|- ( ( M e. RR /\\ N e. RR ) -> {IC} C_ RR )"),
        ("ics", "syl2anc", "m n ic"),
        ("rc", "ax-resscn", ""),
        ("rcd", "a1i", "rc", "|- ( ph -> RR C_ CC )"),
        ("icc", "sstrd", "ics rcd"),
        ("k1", "cncfmptc", "",
         f"|- ( ( C e. RR /\\ {IC} C_ CC /\\ RR C_ CC ) -> "
         f"( x e. {IC} |-> C ) e. ( {IC} -cn-> RR ) )"),
        ("k", "syl3anc", "c icc rcd k1"),
        ("k2", "cncfmptid", "",
         f"|- ( ( {IC} C_ RR /\\ RR C_ CC ) -> "
         f"( x e. {IC} |-> x ) e. ( {IC} -cn-> RR ) )"),
        ("kid", "syl2anc", "ics rcd k2"),
        ("cl", "remulcl", "",
         "|- ( ( C e. RR /\\ x e. RR ) -> ( C x. x ) e. RR )"),
        ("cc", "cncfmpt2ss", "j mc k kid rc cl"),
        ("rr", "reelprrecn", ""),
        ("sr", "a1i", "rr", "|- ( ph -> RR e. { RR , CC } )"),
        ("xr", "simpr", "", f"|- ( {PR} -> x e. RR )"),
        ("xc", "recnd", "xr"),
        ("o1", "1cnd", "", f"|- ( {PR} -> 1 e. CC )"),
        ("id", "dvmptid", "sr",
         "|- ( ph -> ( RR _D ( x e. RR |-> x ) ) = ( x e. RR |-> 1 ) )"),
        ("ccn", "recnd", "c"),
        ("cm", "dvmptcmul", "sr xc o1 id ccn"),
        ("ccx", "adantr", "ccn", f"|- ( {PR} -> C e. CC )"),
        ("ax", "mulcld", "ccx xc"),
        ("bx", "mulcld", "ccx o1"),
        ("ys0", "ioossre", "", f"|- {IO} C_ RR"),
        ("ys", "a1i", "ys0", f"|- ( ph -> {IO} C_ RR )"),
        ("jt", "eqid", "", f"|- ( {TJ} |`t RR ) = ( {TJ} |`t RR )"),
        ("t0", "iooretop", "", f"|- {IO} e. ( topGen ` ran (,) )"),
        ("t1", "tgioo4", ""),
        ("t2", "eleqtri", "t0 t1"),
        ("t", "a1i", "t2", f"|- ( ph -> {IO} e. ( {TJ} |`t RR ) )"),
        ("dd", "dvmptres", "sr ax bx cm ys jt j t",
         f"|- ( ph -> ( RR _D ( x e. {IO} |-> ( C x. x ) ) ) = "
         f"( x e. {IO} |-> ( C x. 1 ) ) )"),
        ("cco", "adantr", "ccn", f"|- ( {PO} -> C e. CC )"),
        ("m1", "mulridd", "cco"),
        ("q1", "oveq2", "", "|- ( x = X -> ( C x. x ) = ( C x. X ) )"),
        ("s1", "oveq2", "", "|- ( x = Y -> ( C x. x ) = ( C x. Y ) )"),
        ("ics2", "sseldd", "ics x"),
        ("xre", "recnd", "ics2"),
        ("ics3", "sseldd", "ics y"),
        ("yre", "recnd", "ics3"),
        ("sd", "subdid", "ccn yre xre"),
    ]


LEMUL = dict(
    label="dvlemul", lean="Convex.image__sub__le__mul__sub__of__deriv__le",
    module=MV,
    text=("If the derivative of a function on a closed interval is at most "
          "` C ` , the function grows at most like ` C ` times the "
          "distance.  Uses ~ dvle ."),
    hyps=LIN_HYPS + [
        ("f", f"|- ( ( ph /\\ x e. {IO} ) -> B <_ C )"),
    ] + LIN_TAIL,
    concl="|- ( ph -> ( R - P ) <_ ( C x. ( Y - X ) ) )",
    dvlines=LIN_DV,
    steps=linear() + [
        ("f1", "breqtrrd", "f m1"),
        ("le", "dvle", "m n a b cc dd f1 x y l p q1 r s1"),
        ("qed", "breqtrrd", "le sd"),
    ],
)

MULLE = dict(
    label="dvmulle", lean="Convex.mul__sub__le__image__sub__of__le__deriv",
    module=MV,
    text=("If the derivative of a function on a closed interval is at least "
          "` C ` , the function grows at least like ` C ` times the "
          "distance.  Uses ~ dvle ."),
    hyps=LIN_HYPS + [
        ("f", f"|- ( ( ph /\\ x e. {IO} ) -> C <_ B )"),
    ] + LIN_TAIL,
    concl="|- ( ph -> ( C x. ( Y - X ) ) <_ ( R - P ) )",
    dvlines=LIN_DV,
    steps=linear() + [
        ("f1", "eqbrtrd", "m1 f"),
        ("le", "dvle", "m n cc dd a b f1 x y l q1 p s1 r"),
        ("qed", "eqbrtrd", "sd le"),
    ],
)

ALL = [NEGID, REC, RESIN, LEMUL, MULLE]
