"""The logarithm to a real base greater than 1 is monotone, compared with 0,
and changes sign at reciprocals.  set.mm had the first two only for integer
bases ( ~ logbleb , ~ logblt , ~ logbge0b ) and the last only for integer
bases ( ~ logbrec )."""
AUTHOR = "opus"
MLOGB = "Mathlib.Analysis.SpecialFunctions.Log.Base"


def thm(label, lean, text, concl, steps):
    """Packs one closed form theorem."""
    return dict(
        label=label, lean=lean, module=MLOGB, text=text, hyps=[],
        concl=concl, steps=steps,
    )


def base(ctx, b, b1):
    """Steps proving ` B e. ( CC \\ { 0 , 1 } ) ` as step ` bd ` from steps
    ` b ` ( ` B e. RR+ ` ) and ` b1 ` ( ` 1 < B ` )."""
    return [
        ("bc", "rpcnd", b),
        ("bn", "rpne0d", b),
        ("bo", "1red", "", f"|- ( {ctx} -> 1 e. RR )"),
        ("bn1", "gtned", f"bo {b1}"),
        ("be", "eldifpr", "", "|- ( B e. ( CC \\ { 0 , 1 } ) <-> "
         "( B e. CC /\\ B =/= 0 /\\ B =/= 1 ) )"),
        ("bd", "syl3anbrc", "bc bn bn1 be"),
    ]


K = "( ( B e. RR+ /\\ 1 < B ) /\\ X e. RR+ /\\ Y e. RR+ )"


def mono(label, lean, text, rel, logref, divref):
    """The logarithm to base ` B ` compared at ` X ` and ` Y ` ."""
    return thm(
        label, lean, text,
        f"|- ( {K} -> ( X {rel} Y <-> "
        f"( B logb X ) {rel} ( B logb Y ) ) )",
        [
            ("b", "simp1l", "", f"|- ( {K} -> B e. RR+ )"),
            ("b1", "simp1r", "", f"|- ( {K} -> 1 < B )"),
            ("x", "simp2", "", f"|- ( {K} -> X e. RR+ )"),
            ("y", "simp3", "", f"|- ( {K} -> Y e. RR+ )"),
        ] + base(K, "b", "b1") + [
            ("xd", "rpcndif0", "", "|- ( X e. RR+ -> X e. ( CC \\ { 0 } ) )"),
            ("x2", "syl", "x xd"),
            ("yd", "rpcndif0", "", "|- ( Y e. RR+ -> Y e. ( CC \\ { 0 } ) )"),
            ("y2", "syl", "y yd"),
            ("vv", "logbval", "", "|- ( ( B e. ( CC \\ { 0 , 1 } ) /\\ "
             "X e. ( CC \\ { 0 } ) ) -> ( B logb X ) = "
             "( ( log ` X ) / ( log ` B ) ) )"),
            ("vx", "syl2anc", "bd x2 vv"),
            ("ww", "logbval", "", "|- ( ( B e. ( CC \\ { 0 , 1 } ) /\\ "
             "Y e. ( CC \\ { 0 } ) ) -> ( B logb Y ) = "
             "( ( log ` Y ) / ( log ` B ) ) )"),
            ("vy", "syl2anc", "bd y2 ww"),
            ("br", "rpred", "b"),
            ("lg", "rplogcl", "", "|- ( ( B e. RR /\\ 1 < B ) -> "
             "( log ` B ) e. RR+ )"),
            ("lb", "syl2anc", "br b1 lg"),
            ("lx", "relogcld", "x"),
            ("ly", "relogcld", "y"),
            ("ll", logref, "", f"|- ( ( X e. RR+ /\\ Y e. RR+ ) -> "
             f"( X {rel} Y <-> ( log ` X ) {rel} ( log ` Y ) ) )"),
            ("l1", "syl2anc", "x y ll"),
            ("l2", divref, "lx ly lb"),
            ("l3", "breq12d", "vx vy",
             f"|- ( {K} -> ( ( B logb X ) {rel} ( B logb Y ) <-> "
             f"( ( log ` X ) / ( log ` B ) ) {rel} "
             "( ( log ` Y ) / ( log ` B ) ) ) )"),
            ("l4", "bitrd", "l1 l2"),
            ("r", "bitr4d", "l4 l3"),
        ],
    )


relogbleb = mono(
    "relogbleb", "Real.logb__le__logb",
    "The logarithm to a real base greater than 1 is monotone.  This "
    "generalizes ~ logbleb to real bases.",
    "<_", "logleb", "lediv1d",
)

relogbltb = mono(
    "relogbltb", "Real.logb__lt__logb__iff",
    "The logarithm to a real base greater than 1 is strictly monotone.  This "
    "generalizes ~ logblt to real bases.",
    "<", "logltb", "ltdiv1d",
)

G = "( A e. RR+ /\\ ( B e. RR+ /\\ 1 < B ) )"
relogbge0b = thm(
    "relogbge0b", "Real.logb__nonneg__iff",
    "The logarithm of a positive real to a real base greater than 1 is "
    "nonnegative iff the real is at least 1.  Compare ~ logbgt0b and "
    "~ logbge0b .",
    f"|- ( {G} -> ( 0 <_ ( B logb A ) <-> 1 <_ A ) )",
    [
        ("a", "simpl", "", f"|- ( {G} -> A e. RR+ )"),
        ("bb", "simpr", "", f"|- ( {G} -> ( B e. RR+ /\\ 1 < B ) )"),
        ("b", "simprl", "", f"|- ( {G} -> B e. RR+ )"),
        ("b1", "simprr", "", f"|- ( {G} -> 1 < B )"),
        ("o", "1rp", ""),
        ("o1", "a1i", "o", f"|- ( {G} -> 1 e. RR+ )"),
        ("m", "relogbleb", "", "|- ( ( ( B e. RR+ /\\ 1 < B ) /\\ "
         "1 e. RR+ /\\ A e. RR+ ) -> ( 1 <_ A <-> "
         "( B logb 1 ) <_ ( B logb A ) ) )"),
        ("s1", "syl3anc", "bb o1 a m"),
    ] + base(G, "b", "b1") + [
        ("e", "logb1", "", "|- ( ( B e. CC /\\ B =/= 0 /\\ B =/= 1 ) -> "
         "( B logb 1 ) = 0 )"),
        ("s2", "syl3anc", "bc bn bn1 e"),
        ("s3", "breq1d", "s2", f"|- ( {G} -> ( ( B logb 1 ) <_ "
         "( B logb A ) <-> 0 <_ ( B logb A ) ) )"),
        ("s4", "bitrd", "s1 s3"),
        ("r", "bicomd", "s4"),
    ],
)

R = "( B e. ( CC \\ { 0 , 1 } ) /\\ A e. RR+ )"
relogbrec = thm(
    "relogbrec", "Real.logb__inv",
    "The logarithm of a reciprocal changes sign, for any base.  This "
    "generalizes ~ logbrec .  Mathlib writes the reciprocal as an inverse.",
    f"|- ( {R} -> ( B logb ( 1 / A ) ) = -u ( B logb A ) )",
    [
        ("b", "simpl", "", f"|- ( {R} -> B e. ( CC \\ {{ 0 , 1 }} ) )"),
        ("a", "simpr", "", f"|- ( {R} -> A e. RR+ )"),
        ("o", "1rp", ""),
        ("o1", "a1i", "o", f"|- ( {R} -> 1 e. RR+ )"),
        ("dv", "relogbdiv", "", "|- ( ( B e. ( CC \\ { 0 , 1 } ) /\\ "
         "( 1 e. RR+ /\\ A e. RR+ ) ) -> ( B logb ( 1 / A ) ) = "
         "( ( B logb 1 ) - ( B logb A ) ) )"),
        ("s1", "syl12anc", "b o1 a dv"),
        ("be", "eldifpr", "", "|- ( B e. ( CC \\ { 0 , 1 } ) <-> "
         "( B e. CC /\\ B =/= 0 /\\ B =/= 1 ) )"),
        ("s2", "sylib", "b be"),
        ("e", "logb1", "", "|- ( ( B e. CC /\\ B =/= 0 /\\ B =/= 1 ) -> "
         "( B logb 1 ) = 0 )"),
        ("s3", "syl", "s2 e"),
        ("s4", "oveq1d", "s3", f"|- ( {R} -> ( ( B logb 1 ) - "
         "( B logb A ) ) = ( 0 - ( B logb A ) ) )"),
        ("s5", "eqtrd", "s1 s4"),
        ("n", "df-neg", "", "|- -u ( B logb A ) = ( 0 - ( B logb A ) )"),
        ("r", "eqtr4di", "s5 n"),
    ],
)

ALL = [relogbleb, relogbltb, relogbge0b, relogbrec]
