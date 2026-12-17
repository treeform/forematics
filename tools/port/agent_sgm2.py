"""Divisor function sigma: positivity, monotonicity in the exponent, and the
value one only at one (Mathlib ArithmeticFunction.sigma)."""
AUTHOR = "opus"
MAF = "Mathlib.NumberTheory.ArithmeticFunction.Misc"
DV = "{ p e. NN | p || N }"
DVL = ["$d k p N $.", "$d k p A $."]


def thm(label, lean, text, concl, steps, extra=()):
    """Packs one closed theorem."""
    return dict(
        label=label, lean=lean, module=MAF, text=text, hyps=[],
        concl=concl, steps=steps, dvlines=DVL + list(extra),
    )


def sval(c, a, tag):
    """Steps for ` ( c -> ( a sigma N ) = sum_ ... ( k ^c a ) ) ` named
    ` tag ` , from steps ` tag c ` for ` a e. CC ` and ` n ` ."""
    return [
        (tag + "i", "sgmval", "", f"|- ( ( {a} e. CC /\\ N e. NN ) -> "
         f"( {a} sigma N ) = sum_ k e. {DV} ( k ^c {a} ) )"),
        (tag, "syl2anc", f"{tag}c n {tag}i"),
    ]


def fin(c):
    """Steps for ` ( c -> D e. Fin ) ` named ` f ` , from ` n ` ."""
    return [
        ("fi", "dvdsfi", "", f"|- ( N e. NN -> {DV} e. Fin )"),
        ("f", "syl", "n fi"),
    ]


def mem(c, v, tag, ref):
    """Steps for ` ( c -> v e. D ) ` named ` tag ` , from ` n ` , where ` ref `
    proves ` ( N e. ZZ -> v || N ) ` ."""
    return [
        (tag + "e", "breq1", "", f"|- ( p = {v} -> ( p || N <-> {v} || N ) )"),
        (tag + "r", "elrab", f"{tag}e", f"|- ( {v} e. {DV} <-> "
         f"( {v} e. NN /\\ {v} || N ) )"),
        (tag + "z", "nnzd", "n", f"|- ( {c} -> N e. ZZ )"),
        (tag + "di", ref, "", f"|- ( N e. ZZ -> {v} || N )"),
        (tag + "d", "syl", f"{tag}z {tag}di"),
        (tag, "sylanbrc", f"{tag}n {tag}d {tag}r"),
    ]


C1 = "( A e. RR /\\ N e. NN )"
S = "( A sigma N )"

sgmpos = thm(
    "sgmpos", "ArithmeticFunction.sigma__pos",
    "The divisor function is positive for a real exponent.  Mathlib states "
    "this for natural exponents.  Compare ~ sgmnncl .",
    f"|- ( {C1} -> 0 < {S} )",
    [
        ("a", "simpl", "", f"|- ( {C1} -> A e. RR )"),
        ("n", "simpr", "", f"|- ( {C1} -> N e. NN )"),
        ("sc", "recnd", "a"),
    ] + sval(C1, "A", "s") + fin(C1) + [
        ("o0", "1nn", ""),
        ("on", "a1i", "o0", f"|- ( {C1} -> 1 e. NN )"),
    ] + mem(C1, "1", "o", "1dvds") + [
        ("ne", "ne0i", "", f"|- ( 1 e. {DV} -> {DV} =/= (/) )"),
        ("ne1", "syl", "o ne"),
        ("ta", "simpl", "", f"|- ( ( {C1} /\\ k e. {DV} ) -> {C1} )"),
        ("ta1", "simpld", "ta", f"|- ( ( {C1} /\\ k e. {DV} ) -> A e. RR )"),
        ("tk", "simpr", "", f"|- ( ( {C1} /\\ k e. {DV} ) -> k e. {DV} )"),
        ("tki", "elrabi", "", f"|- ( k e. {DV} -> k e. NN )"),
        ("tkn", "syl", "tk tki"),
        ("tkr", "nnrpd", "tkn"),
        ("t", "rpcxpcld", "tkr ta1"),
        ("r", "fsumrpcl", "f ne1 t"),
        ("r1", "rpgt0d", "r"),
        ("qed", "breqtrrd", "r1 s"),
    ],
)

C2 = "( ( A e. RR /\\ B e. RR /\\ N e. NN ) /\\ A <_ B )"
K2 = f"( {C2} /\\ k e. {DV} )"

sgmmono = thm(
    "sgmmono", "ArithmeticFunction.sigma__mono",
    "The divisor function is monotone in the exponent.  Mathlib states this "
    "for natural exponents.  Compare ~ sgmpos .",
    f"|- ( {C2} -> ( A sigma N ) <_ ( B sigma N ) )",
    [
        ("a", "simpl1", "", f"|- ( {C2} -> A e. RR )"),
        ("b", "simpl2", "", f"|- ( {C2} -> B e. RR )"),
        ("n", "simpl3", "", f"|- ( {C2} -> N e. NN )"),
        ("le", "simpr", "", f"|- ( {C2} -> A <_ B )"),
        ("sac", "recnd", "a"),
        ("sbc", "recnd", "b"),
    ] + sval(C2, "A", "sa") + sval(C2, "B", "sb") + fin(C2) + [
        ("k", "simpr", "", f"|- ( {K2} -> k e. {DV} )"),
        ("ki", "elrabi", "", f"|- ( k e. {DV} -> k e. NN )"),
        ("kn", "syl", "k ki"),
        ("kr", "nnred", "kn"),
        ("k1", "nnge1d", "kn"),
        ("kj", "jca", "kr k1"),
        ("ka", "adantr", "a", f"|- ( {K2} -> A e. RR )"),
        ("kb", "adantr", "b", f"|- ( {K2} -> B e. RR )"),
        ("kab", "jca", "ka kb"),
        ("kle", "adantr", "le", f"|- ( {K2} -> A <_ B )"),
        ("ci", "cxplea", "", "|- ( ( ( k e. RR /\\ 1 <_ k ) /\\ "
         "( A e. RR /\\ B e. RR ) /\\ A <_ B ) -> "
         "( k ^c A ) <_ ( k ^c B ) )"),
        ("c", "syl3anc", "kj kab kle ci"),
        ("kp", "nnrpd", "kn"),
        ("ta", "rpcxpcld", "kp ka"),
        ("tar", "rpred", "ta"),
        ("tb", "rpcxpcld", "kp kb"),
        ("tbr", "rpred", "tb"),
        ("su", "fsumle", "f tar tbr c"),
        ("qed", "3brtr4d", "su sa sb"),
    ],
    ["$d k p B $."],
)

C3 = f"( {C1} /\\ N =/= 1 )"
K3 = f"( {C3} /\\ k e. {DV} )"
NA = "( N ^c A )"

sgmeq1 = thm(
    "sgmeq1", "ArithmeticFunction.sigma__eq__one__iff",
    "The divisor function with a real exponent is ` 1 ` only at ` 1 ` .  "
    "Mathlib states this for natural exponents.  Compare ~ sgm1 .",
    f"|- ( {C1} -> ( {S} = 1 <-> N = 1 ) )",
    [
        ("a", "simpll", "", f"|- ( {C3} -> A e. RR )"),
        ("n", "simplr", "", f"|- ( {C3} -> N e. NN )"),
        ("ne", "simpr", "", f"|- ( {C3} -> N =/= 1 )"),
        ("sc", "recnd", "a"),
    ] + sval(C3, "A", "s") + fin(C3) + [
        ("o0", "1nn", ""),
        ("on", "a1i", "o0", f"|- ( {C3} -> 1 e. NN )"),
    ] + mem(C3, "1", "o", "1dvds") + [
        ("mn", "simplr", "", f"|- ( {C3} -> N e. NN )"),
    ] + mem(C3, "N", "m", "iddvds") + [
        ("ss", "prssd", "o m", f"|- ( {C3} -> {{ 1 , N }} C_ {DV} )"),
        ("ka", "adantr", "a", f"|- ( {K3} -> A e. RR )"),
        ("k", "simpr", "", f"|- ( {K3} -> k e. {DV} )"),
        ("ki", "elrabi", "", f"|- ( k e. {DV} -> k e. NN )"),
        ("kn", "syl", "k ki"),
        ("kp", "nnrpd", "kn"),
        ("t", "rpcxpcld", "kp ka"),
        ("tr", "rpred", "t"),
        ("t0", "rpge0d", "t"),
        ("le", "fsumless", "f tr t0 ss", f"|- ( {C3} -> sum_ k e. "
         f"{{ 1 , N }} ( k ^c A ) <_ sum_ k e. {DV} ( k ^c A ) )"),
        ("p1", "oveq1", "", "|- ( k = 1 -> ( k ^c A ) = ( 1 ^c A ) )"),
        ("p2", "oveq1", "", f"|- ( k = N -> ( k ^c A ) = {NA} )"),
        ("o1i", "1cxp", "", "|- ( A e. CC -> ( 1 ^c A ) = 1 )"),
        ("o1", "syl", "sc o1i"),
        ("o1c", "ax-1cn", ""),
        ("o1d", "a1i", "o1c", f"|- ( {C3} -> 1 e. CC )"),
        ("o1e", "eqeltrd", "o1 o1d"),
        ("np", "nnrpd", "n"),
        ("na", "rpcxpcld", "np a"),
        ("nac", "rpcnd", "na"),
        ("cc", "jca", "o1e nac"),
        ("vv", "jca", "on n"),
        ("dn", "necomd", "ne"),
        ("pr", "sumpr", "p1 p2 cc vv dn", f"|- ( {C3} -> sum_ k e. "
         f"{{ 1 , N }} ( k ^c A ) = ( ( 1 ^c A ) + {NA} ) )"),
        ("pr1", "oveq1d", "o1", f"|- ( {C3} -> ( ( 1 ^c A ) + {NA} ) = "
         f"( 1 + {NA} ) )"),
        ("pr2", "eqtrd", "pr pr1"),
        ("le1", "eqbrtrrd", "pr2 le"),
        ("le2", "breqtrrd", "le1 s"),
        ("one", "1red", "", f"|- ( {C3} -> 1 e. RR )"),
        ("lt", "ltaddrpd", "one na"),
        ("nar", "rpred", "na"),
        ("sm", "readdcld", "one nar"),
        ("fr", "fsumrecl", "f tr",
         f"|- ( {C3} -> sum_ k e. {DV} ( k ^c A ) e. RR )"),
        ("srr", "eqeltrd", "s fr"),
        ("lt1", "ltletrd", "one sm srr lt le2"),
        ("ne1", "gtned", "one lt1"),
        ("ne2", "ex", "ne1", f"|- ( {C1} -> ( N =/= 1 -> {S} =/= 1 ) )"),
        ("fw", "necon4d", "ne2"),
        ("ea", "simpl", "", f"|- ( ( {C1} /\\ N = 1 ) -> {C1} )"),
        ("ea1", "simpld", "ea", f"|- ( ( {C1} /\\ N = 1 ) -> A e. RR )"),
        ("ea2", "recnd", "ea1"),
        ("eb", "simpr", "", f"|- ( ( {C1} /\\ N = 1 ) -> N = 1 )"),
        ("ec", "oveq2d", "eb", f"|- ( ( {C1} /\\ N = 1 ) -> {S} = "
         "( A sigma 1 ) )"),
        ("edi", "sgm1", "", "|- ( A e. CC -> ( A sigma 1 ) = 1 )"),
        ("ed", "syl", "ea2 edi"),
        ("ee", "eqtrd", "ec ed"),
        ("bw", "ex", "ee"),
        ("qed", "impbid", "fw bw"),
    ],
)

ALL = [sgmpos, sgmmono, sgmeq1]
