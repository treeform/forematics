"""Order facts for the real arcsine and arccosine between -1 and 1, and the
sign of the sine of the arctangent."""
AUTHOR = "opus"
MINV = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse"
MATAN = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan"

H = "( _pi / 2 )"
I1 = "( -u 1 [,] 1 )"
PO = f"( A e. {I1} /\\ B e. {I1} )"
SA = "( arcsin ` A )"
SB = "( arcsin ` B )"
CA = "( arccos ` A )"
CB = "( arccos ` B )"


def thm(label, lean, module, text, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )


def reals():
    """Steps giving ` -u 1 ` , ` 1 ` and ` 0 ` real, and the interval real."""
    return [
        ("n1", "neg1rr", ""),
        ("o1", "1re", ""),
        ("z0", "0re", ""),
        ("ss0", "iccssre", "",
         f"|- ( ( -u 1 e. RR /\\ 1 e. RR ) -> {I1} C_ RR )"),
        ("ss", "mp2an", "n1 o1 ss0"),
    ]


def zin():
    """Steps proving ` 0 e. ( -u 1 [,] 1 ) ` as step ` zi ` ."""
    return [
        ("ze", "elicc2i", "n1 o1",
         f"|- ( 0 e. {I1} <-> ( 0 e. RR /\\ -u 1 <_ 0 /\\ 0 <_ 1 ) )"),
        ("zl", "neg1lt0", ""),
        ("zl2", "ltleii", "n1 z0 zl"),
        ("zo", "0le1", ""),
        ("zi", "mpbir3an", "z0 zl2 zo ze"),
    ]


def nlo():
    """Steps proving ` -u 1 <_ 1 ` as step ` nl ` ."""
    return [
        ("nl0", "neg1lt0", ""),
        ("nl1", "0lt1", ""),
        ("nl2", "lttri", "n1 z0 o1",
         "|- ( ( -u 1 < 0 /\\ 0 < 1 ) -> -u 1 < 1 )"),
        ("nl3", "mp2an", "nl0 nl1 nl2"),
        ("nl", "ltleii", "n1 o1 nl3"),
    ]


def oin():
    """Steps proving ` 1 e. ( -u 1 [,] 1 ) ` as step ` oi ` ."""
    return nlo() + [
        ("oe", "elicc2i", "n1 o1",
         f"|- ( 1 e. {I1} <-> ( 1 e. RR /\\ -u 1 <_ 1 /\\ 1 <_ 1 ) )"),
        ("ol", "leidi", "o1", "|- 1 <_ 1"),
        ("oi", "mpbir3an", "o1 nl ol oe"),
    ]


def min_():
    """Steps proving ` -u 1 e. ( -u 1 [,] 1 ) ` as step ` mi ` ."""
    return nlo() + [
        ("me", "elicc2i", "n1 o1",
         f"|- ( -u 1 e. {I1} <-> ( -u 1 e. RR /\\ -u 1 <_ -u 1 /\\ "
         "-u 1 <_ 1 ) )"),
        ("ml", "leidi", "n1", "|- -u 1 <_ -u 1"),
        ("mi", "mpbir3an", "n1 ml nl me"),
    ]


def twovars():
    """Steps for both variables real and their arcsines real."""
    return reals() + [
        ("s1", "simpl", "", f"|- ( {PO} -> A e. {I1} )"),
        ("s2", "simpr", "", f"|- ( {PO} -> B e. {I1} )"),
        ("ar0", "sseli", "ss", f"|- ( A e. {I1} -> A e. RR )"),
        ("ar", "syl", "s1 ar0"),
        ("br0", "sseli", "ss", f"|- ( B e. {I1} -> B e. RR )"),
        ("br", "syl", "s2 br0"),
        ("xa0", "asinrecl", "", f"|- ( A e. {I1} -> {SA} e. RR )"),
        ("xa", "syl", "s1 xa0"),
        ("xb0", "asinrecl", "", f"|- ( B e. {I1} -> {SB} e. RR )"),
        ("xb", "syl", "s2 xb0"),
    ]


asinle = thm(
    "asinle", None, MINV,
    "The arcsine is monotone between -1 and 1, as an equivalence.  This "
    "is Mathlib's Real.arcsin__le__arcsin with its converse.  Compare "
    "~ asinord .",
    f"|- ( {PO} -> ( A <_ B <-> {SA} <_ {SB} ) )",
    twovars() + [
        ("o0", "asinord", "",
         f"|- ( ( B e. {I1} /\\ A e. {I1} ) -> "
         f"( B < A <-> {SB} < {SA} ) )"),
        ("o", "ancoms", "o0"),
        ("n", "notbid", "o"),
        ("l1", "lenltd", "ar br"),
        ("l2", "lenltd", "xa xb"),
        ("r", "3bitr4d", "n l1 l2"),
    ],
)


def acosrel(label, rel, base, sub, text):
    """The arccosine reverses ` rel ` , from ` base ` and ` sub ` ."""
    return thm(
        label, None, MINV, text,
        f"|- ( {PO} -> ( A {rel} B <-> {CB} {rel} {CA} ) )",
        twovars() + [
            ("o", base, "", f"|- ( {PO} -> ( A {rel} B <-> {SA} {rel} {SB} ) )"),
            ("h", "halfpire", ""),
            ("hd", "a1i", "h", f"|- ( {PO} -> {H} e. RR )"),
            ("t", sub, "xa xb hd"),
            ("e", "bitrd", "o t"),
            ("ac", "recnd", "ar"),
            ("bc", "recnd", "br"),
            ("va0", "acosval", "",
             f"|- ( A e. CC -> {CA} = ( {H} - {SA} ) )"),
            ("va", "syl", "ac va0"),
            ("vb0", "acosval", "",
             f"|- ( B e. CC -> {CB} = ( {H} - {SB} ) )"),
            ("vb", "syl", "bc vb0"),
            ("q", "breq12d", "vb va",
             f"|- ( {PO} -> ( {CB} {rel} {CA} <-> "
             f"( {H} - {SB} ) {rel} ( {H} - {SA} ) ) )"),
            ("r", "bitr4d", "e q"),
        ],
    )


acosord = acosrel(
    "acosord", "<", "asinord", "ltsub2d",
    "The arccosine is strictly decreasing between -1 and 1.  This is "
    "Mathlib's Real.strictAntiOn__arccos , stated as an equivalence like "
    "~ asinord ; compare also Real.arccos__lt__arccos .")
acosle = acosrel(
    "acosle", "<_", "asinle", "lesub2d",
    "The arccosine is antitone between -1 and 1, as an equivalence.  This "
    "is Mathlib's Real.arccos__le__arccos with its converse.")


def inst(label, lean, text, concl, pre, gen, genf, how, val, valf, flip):
    """One variable fixed at a constant in ` gen ` .  ` how ` is ` mpan `
    or ` mpan2 ` with the membership step ` pre ` ; ` val ` rewrites the
    constant's image.  ` flip ` commutes the final equivalence."""
    steps = reals() + pre + [
        ("g", gen, "", genf),
        ("m", how, f"{pre[-1][0]} g"),
        ("v0", val, ""),
        ("v", valf[0], "v0", valf[1]),
        ("e", "bitrdi", "m v"),
    ]
    if flip:
        steps.append(("r", "bicomd", "e"))
    return thm(label, lean, MINV, text, concl, steps)


def p0(a, b):
    """The pair hypothesis of the two variable theorems."""
    return f"( {a} e. {I1} /\\ {b} e. {I1} )"


AI = f"A e. {I1}"
asinge0 = inst(
    "asinge0", "Real.arcsin__nonneg",
    "Between -1 and 1 the arcsine is nonnegative exactly at nonnegative "
    "arguments.",
    f"|- ( {AI} -> ( 0 <_ {SA} <-> 0 <_ A ) )",
    zin(), "asinle",
    f"|- ( {p0('0', 'A')} -> ( 0 <_ A <-> ( arcsin ` 0 ) <_ {SA} ) )",
    "mpan", "asin0", ("breq1i", f"|- ( ( arcsin ` 0 ) <_ {SA} <-> 0 <_ {SA} )"),
    True)
asinle0 = inst(
    "asinle0", "Real.arcsin__nonpos",
    "Between -1 and 1 the arcsine is nonpositive exactly at nonpositive "
    "arguments.",
    f"|- ( {AI} -> ( {SA} <_ 0 <-> A <_ 0 ) )",
    zin(), "asinle",
    f"|- ( {p0('A', '0')} -> ( A <_ 0 <-> {SA} <_ ( arcsin ` 0 ) ) )",
    "mpan2", "asin0", ("breq2i", f"|- ( {SA} <_ ( arcsin ` 0 ) <-> {SA} <_ 0 )"),
    True)
asingt0 = inst(
    "asingt0", "Real.arcsin__pos",
    "Between -1 and 1 the arcsine is positive exactly at positive "
    "arguments.",
    f"|- ( {AI} -> ( 0 < {SA} <-> 0 < A ) )",
    zin(), "asinord",
    f"|- ( {p0('0', 'A')} -> ( 0 < A <-> ( arcsin ` 0 ) < {SA} ) )",
    "mpan", "asin0", ("breq1i", f"|- ( ( arcsin ` 0 ) < {SA} <-> 0 < {SA} )"),
    True)
asinlt0 = inst(
    "asinlt0", "Real.arcsin__lt__zero",
    "Between -1 and 1 the arcsine is negative exactly at negative "
    "arguments.",
    f"|- ( {AI} -> ( {SA} < 0 <-> A < 0 ) )",
    zin(), "asinord",
    f"|- ( {p0('A', '0')} -> ( A < 0 <-> {SA} < ( arcsin ` 0 ) ) )",
    "mpan2", "asin0", ("breq2i", f"|- ( {SA} < ( arcsin ` 0 ) <-> {SA} < 0 )"),
    True)
asinlthpi = inst(
    "asinlthpi", "Real.arcsin__lt__pi__div__two",
    "Between -1 and 1 the arcsine is less than pi/2 exactly below 1.",
    f"|- ( {AI} -> ( {SA} < {H} <-> A < 1 ) )",
    oin(), "asinord",
    f"|- ( {p0('A', '1')} -> ( A < 1 <-> {SA} < ( arcsin ` 1 ) ) )",
    "mpan2", "asin1", ("breq2i", f"|- ( {SA} < ( arcsin ` 1 ) <-> {SA} < {H} )"),
    True)
asingtnhpi = inst(
    "asingtnhpi", "Real.neg__pi__div__two__lt__arcsin",
    "Between -1 and 1 the arcsine is greater than -pi/2 exactly above -1.",
    f"|- ( {AI} -> ( -u {H} < {SA} <-> -u 1 < A ) )",
    min_(), "asinord",
    f"|- ( {p0('-u 1', 'A')} -> ( -u 1 < A <-> ( arcsin ` -u 1 ) < {SA} ) )",
    "mpan", "asinneg1",
    ("breq1i", f"|- ( ( arcsin ` -u 1 ) < {SA} <-> -u {H} < {SA} )"),
    True)
acosgt0 = inst(
    "acosgt0", "Real.arccos__pos",
    "Between -1 and 1 the arccosine is positive exactly below 1.",
    f"|- ( {AI} -> ( 0 < {CA} <-> A < 1 ) )",
    oin(), "acosord",
    f"|- ( {p0('A', '1')} -> ( A < 1 <-> ( arccos ` 1 ) < {CA} ) )",
    "mpan2", "acos1", ("breq1i", f"|- ( ( arccos ` 1 ) < {CA} <-> 0 < {CA} )"),
    True)
acoslehpi = inst(
    "acoslehpi", "Real.arccos__le__pi__div__two",
    "Between -1 and 1 the arccosine is at most pi/2 exactly at nonnegative "
    "arguments.",
    f"|- ( {AI} -> ( {CA} <_ {H} <-> 0 <_ A ) )",
    zin(), "acosle",
    f"|- ( {p0('0', 'A')} -> ( 0 <_ A <-> {CA} <_ ( arccos ` 0 ) ) )",
    "mpan", "acos0", ("breq2i", f"|- ( {CA} <_ ( arccos ` 0 ) <-> {CA} <_ {H} )"),
    True)
acoslthpi = inst(
    "acoslthpi", "Real.arccos__lt__pi__div__two",
    "Between -1 and 1 the arccosine is less than pi/2 exactly at positive "
    "arguments.",
    f"|- ( {AI} -> ( {CA} < {H} <-> 0 < A ) )",
    zin(), "acosord",
    f"|- ( {p0('0', 'A')} -> ( 0 < A <-> {CA} < ( arccos ` 0 ) ) )",
    "mpan", "acos0", ("breq2i", f"|- ( {CA} < ( arccos ` 0 ) <-> {CA} < {H} )"),
    True)
acosgehpi = inst(
    "acosgehpi", "Real.pi__div__two__le__arccos",
    "Between -1 and 1 the arccosine is at least pi/2 exactly at "
    "nonpositive arguments.",
    f"|- ( {AI} -> ( {H} <_ {CA} <-> A <_ 0 ) )",
    zin(), "acosle",
    f"|- ( {p0('A', '0')} -> ( A <_ 0 <-> ( arccos ` 0 ) <_ {CA} ) )",
    "mpan2", "acos0", ("breq1i", f"|- ( ( arccos ` 0 ) <_ {CA} <-> {H} <_ {CA} )"),
    True)
acosgthpi = inst(
    "acosgthpi", "Real.pi__div__two__lt__arccos",
    "Between -1 and 1 the arccosine is greater than pi/2 exactly at "
    "negative arguments.",
    f"|- ( {AI} -> ( {H} < {CA} <-> A < 0 ) )",
    zin(), "acosord",
    f"|- ( {p0('A', '0')} -> ( A < 0 <-> ( arccos ` 0 ) < {CA} ) )",
    "mpan2", "acos0", ("breq1i", f"|- ( ( arccos ` 0 ) < {CA} <-> {H} < {CA} )"),
    True)
acosltpi = inst(
    "acosltpi", "Real.arccos__lt__pi",
    "Between -1 and 1 the arccosine is less than pi exactly above -1.",
    f"|- ( {AI} -> ( {CA} < _pi <-> -u 1 < A ) )",
    min_(), "acosord",
    f"|- ( {p0('-u 1', 'A')} -> ( -u 1 < A <-> {CA} < ( arccos ` -u 1 ) ) )",
    "mpan", "acosneg1",
    ("breq2i", f"|- ( {CA} < ( arccos ` -u 1 ) <-> {CA} < _pi )"),
    True)

X = "( sin ` ( arctan ` A ) )"
Q = "( 1 + ( A ^ 2 ) )"
S = f"( sqrt ` {Q} )"


def sinat():
    """Steps: ` X ` equals ` A / S ` with ` S ` a positive real."""
    return [
        ("d", "atanre", "", "|- ( A e. RR -> A e. dom arctan )"),
        ("q0", "sinatan", "", f"|- ( A e. dom arctan -> {X} = ( A / {S} ) )"),
        ("q", "syl", "d q0"),
        ("ii", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("one", "1red", "", "|- ( A e. RR -> 1 e. RR )"),
        ("asq", "resqcld", "ii"),
        ("qr", "readdcld", "one asq"),
        ("o0", "0lt1", ""),
        ("op", "a1i", "o0", "|- ( A e. RR -> 0 < 1 )"),
        ("ag", "sqge0d", "ii"),
        ("qp", "addgtge0d", "one asq op ag"),
        ("qq", "elrpd", "qr qp"),
        ("sp", "rpsqrtcld", "qq"),
        ("sr", "rpred", "sp"),
        ("sg", "rpgt0d", "sp"),
    ]


def sinatsign(label, lean, rel, cl):
    """The sign of ` X ` is the sign of ` A ` , from ` gt0div ` or
    ` ge0div ` ."""
    return thm(
        label, lean, MATAN,
        "The sine of the arctangent has the sign of its argument.  Compare "
        "~ sinatan .",
        f"|- ( A e. RR -> ( 0 {rel} {X} <-> 0 {rel} A ) )",
        sinat() + [
            ("b", "breq2d", "q", f"|- ( A e. RR -> ( 0 {rel} {X} <-> "
             f"0 {rel} ( A / {S} ) ) )"),
            ("g0", cl, "", f"|- ( ( A e. RR /\\ {S} e. RR /\\ 0 < {S} ) -> "
             f"( 0 {rel} A <-> 0 {rel} ( A / {S} ) ) )"),
            ("g", "syl3anc", "ii sr sg g0"),
            ("r", "bitr4d", "b g"),
        ],
    )


sinatangt0 = sinatsign("sinatangt0", "Real.sin__arctan__pos", "<", "gt0div")
sinatange0 = sinatsign("sinatange0", "Real.sin__arctan__nonneg", "<_",
                       "ge0div")


def sinatneg(label, lean, rel, nrel, base, tool):
    """Negative sign from the nonnegative or positive one by negation."""
    return thm(
        label, lean, MATAN,
        f"The sine of the arctangent has the sign of its argument.  Compare "
        f"~ {base} .",
        f"|- ( A e. RR -> ( {X} {rel} 0 <-> A {rel} 0 ) )",
        [
            ("ii", "id", "", "|- ( A e. RR -> A e. RR )"),
            ("z", "0red", "", "|- ( A e. RR -> 0 e. RR )"),
            ("t", "atanrecl", "", "|- ( A e. RR -> ( arctan ` A ) e. RR )"),
            ("x", "resincld", "t", f"|- ( A e. RR -> {X} e. RR )"),
            ("b", base, "", f"|- ( A e. RR -> ( 0 {nrel} {X} <-> 0 {nrel} A ) )"),
            ("n", "notbid", "b"),
            ("l1", tool, "x z", f"|- ( A e. RR -> ( {X} {rel} 0 <-> "
             f"-. 0 {nrel} {X} ) )"),
            ("l2", tool, "ii z", f"|- ( A e. RR -> ( A {rel} 0 <-> "
             f"-. 0 {nrel} A ) )"),
            ("r", "3bitr4d", "n l1 l2"),
        ],
    )


sinatanlt0 = sinatneg("sinatanlt0", "Real.sin__arctan__lt__zero", "<", "<_",
                      "sinatange0", "ltnled")
sinatanle0 = sinatneg("sinatanle0", "Real.sin__arctan__le__zero", "<_", "<",
                      "sinatangt0", "lenltd")

sinatan0 = thm(
    "sinatan0", "Real.sin__arctan__eq__zero", MATAN,
    "The sine of the arctangent of a real is zero exactly at zero.  "
    "Compare ~ ataneq0 .",
    f"|- ( A e. RR -> ( {X} = 0 <-> A = 0 ) )",
    sinat() + [
        ("b", "eqeq1d", "q", f"|- ( A e. RR -> ( {X} = 0 <-> "
         f"( A / {S} ) = 0 ) )"),
        ("ac", "recnd", "ii"),
        ("sc", "rpcnd", "sp"),
        ("sn", "rpne0d", "sp"),
        ("g", "diveq0ad", "ac sc sn"),
        ("r", "bitrd", "b g"),
    ],
)

ALL = [
    asinle, acosord, acosle, asinge0, asinle0, asingt0, asinlt0, asinlthpi,
    asingtnhpi, acosgt0, acoslehpi, acoslthpi, acosgehpi, acosgthpi,
    acosltpi, sinatangt0, sinatange0, sinatanlt0, sinatanle0, sinatan0,
]
