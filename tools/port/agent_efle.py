"""The real exponential compared with 1, the bound ` ( 1 + A ) <_ ( exp ` A ) `
for every real and its consequences."""
AUTHOR = "opus"
MEXP = "Mathlib.Analysis.Complex.Exponential"
MLOG = "Mathlib.Analysis.SpecialFunctions.Log.Basic"


def thm(label, lean, text, hyps, concl, steps, module=MEXP):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


def cmp1(label, lean, text, ref, rel, left):
    """Compares ` ( exp ` A ) ` with 1 through ` A ` and 0, from ` ref ` ."""
    if left:
        concl = f"|- ( A e. RR -> ( 1 {rel} ( exp ` A ) <-> 0 {rel} A ) )"
        steps = [
            ("a", ref, "", f"|- ( ( 0 e. RR /\\ A e. RR ) -> ( 0 {rel} A "
             f"<-> ( exp ` 0 ) {rel} ( exp ` A ) ) )"),
            ("z", "0re", ""),
            ("b", "mpan", "z a"),
            ("e", "ef0", ""),
            ("c", "breq1i", "e", f"|- ( ( exp ` 0 ) {rel} ( exp ` A ) <-> "
             f"1 {rel} ( exp ` A ) )"),
            ("d", "bitrdi", "b c"),
            ("r", "bicomd", "d"),
        ]
    else:
        concl = f"|- ( A e. RR -> ( ( exp ` A ) {rel} 1 <-> A {rel} 0 ) )"
        steps = [
            ("a", ref, "", f"|- ( ( A e. RR /\\ 0 e. RR ) -> ( A {rel} 0 "
             f"<-> ( exp ` A ) {rel} ( exp ` 0 ) ) )"),
            ("z", "0re", ""),
            ("b", "mpan2", "z a"),
            ("e", "ef0", ""),
            ("c", "breq2i", "e", f"|- ( ( exp ` A ) {rel} ( exp ` 0 ) <-> "
             f"( exp ` A ) {rel} 1 )"),
            ("d", "bitrdi", "b c"),
            ("r", "bicomd", "d"),
        ]
    return thm(label, lean, text, [], concl, steps)


efgt1b = cmp1(
    "efgt1b", "Real.one__lt__exp__iff",
    "The exponential of a real is greater than 1 iff the real is positive.  "
    "Compare ~ efgt1 and ~ loggt0b .",
    "eflt", "<", True,
)

eflt1b = cmp1(
    "eflt1b", "Real.exp__lt__one__iff",
    "The exponential of a real is less than 1 iff the real is negative.  "
    "Compare ~ efgt1b .",
    "eflt", "<", False,
)

efle1b = cmp1(
    "efle1b", "Real.exp__le__one__iff",
    "The exponential of a real is at most 1 iff the real is at most 0.  "
    "Compare ~ efgt1b .",
    "efle", "<_", False,
)

efge1b = cmp1(
    "efge1b", "Real.one__le__exp__iff",
    "The exponential of a real is at least 1 iff the real is nonnegative.  "
    "Compare ~ efgt1b and ~ logge0b .",
    "efle", "<_", True,
)

reefeq1 = thm(
    "reefeq1", "Real.exp__eq__one__iff",
    "The exponential of a real is 1 iff the real is 0.  Compare ~ efeq1 for "
    "complex arguments.",
    [],
    "|- ( A e. RR -> ( ( exp ` A ) = 1 <-> A = 0 ) )",
    [
        ("a", "reef11", "", "|- ( ( A e. RR /\\ 0 e. RR ) -> "
         "( ( exp ` A ) = ( exp ` 0 ) <-> A = 0 ) )"),
        ("z", "0re", ""),
        ("b", "mpan2", "z a"),
        ("e", "ef0", ""),
        ("c", "eqeq2i", "e",
         "|- ( ( exp ` A ) = ( exp ` 0 ) <-> ( exp ` A ) = 1 )"),
        ("d", "bitr3di", "b c"),
        ("r", "bicomd", "d"),
    ],
)

CX = "( A e. RR /\\ ( 1 + A ) <_ 0 )"
CY = "( A e. RR /\\ 0 < ( 1 + A ) )"
CY1 = f"( {CY} /\\ 0 < A )"
CY2 = f"( {CY} /\\ A <_ 0 )"
T = "( 1 + A ) <_ ( exp ` A )"

efge1p = thm(
    "efge1p", "Real.add__one__le__exp",
    "The exponential of any real is at least 1 plus the real.  For negative "
    "reals this follows from ~ eflegeo , for positive ones from ~ efgt1p .  "
    "Mathlib writes the sum as ` ( A + 1 ) ` .",
    [],
    f"|- ( A e. RR -> {T} )",
    [
        # Case ( 1 + A ) <_ 0 : the exponential is positive.
        ("x1", "simpl", "", f"|- ( {CX} -> A e. RR )"),
        ("x2", "simpr", "", f"|- ( {CX} -> ( 1 + A ) <_ 0 )"),
        ("x1o", "1red", "", f"|- ( {CX} -> 1 e. RR )"),
        ("x3", "readdcld", "x1o x1"),
        ("x4", "0red", "", f"|- ( {CX} -> 0 e. RR )"),
        ("x5", "reefcld", "x1"),
        ("xg", "efgt0", "", "|- ( A e. RR -> 0 < ( exp ` A ) )"),
        ("x6", "syl", "x1 xg"),
        ("x7", "ltled", "x4 x5 x6"),
        ("x8", "letrd", "x3 x4 x5 x2 x7"),
        # Case 0 < A : ~ efgt1p .
        ("y1", "simpll", "", f"|- ( {CY1} -> A e. RR )"),
        ("y2", "simpr", "", f"|- ( {CY1} -> 0 < A )"),
        ("y3", "elrpd", "y1 y2"),
        ("yg", "efgt1p", "",
         "|- ( A e. RR+ -> ( 1 + A ) < ( exp ` A ) )"),
        ("y4", "syl", "y3 yg"),
        ("y5", "1red", "", f"|- ( {CY1} -> 1 e. RR )"),
        ("y6", "readdcld", "y5 y1"),
        ("y7", "reefcld", "y1"),
        ("y8", "ltled", "y6 y7 y4"),
        # Case A <_ 0 and 0 < ( 1 + A ) : ~ eflegeo at -u A .
        ("z1", "simpll", "", f"|- ( {CY2} -> A e. RR )"),
        ("z2", "simplr", "", f"|- ( {CY2} -> 0 < ( 1 + A ) )"),
        ("z3", "simpr", "", f"|- ( {CY2} -> A <_ 0 )"),
        ("z4", "renegcld", "z1"),
        ("z5", "le0neg1d", "z1"),
        ("z6", "mpbid", "z3 z5"),
        ("z7", "1red", "", f"|- ( {CY2} -> 1 e. RR )"),
        ("z8", "posdifd", "z4 z7"),
        ("z9a", "1cnd", "", f"|- ( {CY2} -> 1 e. CC )"),
        ("z9b", "recnd", "z1"),
        ("z9", "subnegd", "z9a z9b"),
        ("z12", "breq2d", "z9", f"|- ( {CY2} -> ( 0 < ( 1 - -u A ) <-> "
         "0 < ( 1 + A ) ) )"),
        ("z13", "bitrd", "z8 z12"),
        ("z14", "mpbird", "z2 z13"),
        ("z15", "eflegeo", "z4 z6 z14"),
        ("z16", "oveq2d", "z9", f"|- ( {CY2} -> ( 1 / ( 1 - -u A ) ) = "
         "( 1 / ( 1 + A ) ) )"),
        ("z17", "breqtrd", "z15 z16"),
        ("zg", "efneg", "",
         "|- ( A e. CC -> ( exp ` -u A ) = ( 1 / ( exp ` A ) ) )"),
        ("z18", "syl", "z9b zg"),
        ("z19", "eqbrtrrd", "z18 z17"),
        ("z20", "readdcld", "z7 z1"),
        ("z21", "elrpd", "z20 z2"),
        ("z22", "rpefcld", "z1"),
        ("z23", "lerecd", "z21 z22"),
        ("z24", "mpbird", "z19 z23"),
        # Join the cases.
        ("w1", "simpl", "", f"|- ( {CY} -> A e. RR )"),
        ("w0", "0red", "", f"|- ( {CY} -> 0 e. RR )"),
        ("wt", "lelttric", "", "|- ( ( A e. RR /\\ 0 e. RR ) -> "
         "( A <_ 0 \\/ 0 < A ) )"),
        ("w2", "syl2anc", "w1 w0 wt"),
        ("w3", "mpjaodan", "z24 y8 w2"),
        ("t0", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("t1", "1red", "", "|- ( A e. RR -> 1 e. RR )"),
        ("t2", "readdcld", "t1 t0"),
        ("t3", "0red", "", "|- ( A e. RR -> 0 e. RR )"),
        ("tt", "lelttric", "", "|- ( ( ( 1 + A ) e. RR /\\ 0 e. RR ) -> "
         "( ( 1 + A ) <_ 0 \\/ 0 < ( 1 + A ) ) )"),
        ("t4", "syl2anc", "t2 t3 tt"),
        ("r", "mpjaodan", "x8 w3 t4"),
    ],
)

efnegge1m = thm(
    "efnegge1m", "Real.one__sub__le__exp__neg",
    "The exponential of the negative of a real is at least 1 minus the "
    "real.  This is ~ efge1p at ` -u A ` .",
    [],
    "|- ( A e. RR -> ( 1 - A ) <_ ( exp ` -u A ) )",
    [
        ("s1", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("s2", "renegcld", "s1"),
        ("e", "efge1p", "", "|- ( -u A e. RR -> "
         "( 1 + -u A ) <_ ( exp ` -u A ) )"),
        ("s3", "syl", "s2 e"),
        ("s4", "1cnd", "", "|- ( A e. RR -> 1 e. CC )"),
        ("s5", "recnd", "s1"),
        ("s6", "negsubd", "s4 s5"),
        ("r", "eqbrtrrd", "s6 s3"),
    ],
)

emulleef = thm(
    "emulleef", "Real.exp__one__mul__le__exp",
    "The exponential of a real is at least ` _e ` times the real.  This is "
    "~ efge1p at ` ( A - 1 ) ` .",
    [],
    "|- ( A e. RR -> ( _e x. A ) <_ ( exp ` A ) )",
    [
        ("s1", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("s2", "1red", "", "|- ( A e. RR -> 1 e. RR )"),
        ("s3", "resubcld", "s1 s2"),
        ("e", "efge1p", "", "|- ( ( A - 1 ) e. RR -> "
         "( 1 + ( A - 1 ) ) <_ ( exp ` ( A - 1 ) ) )"),
        ("s4", "syl", "s3 e"),
        ("c1", "1cnd", "", "|- ( A e. RR -> 1 e. CC )"),
        ("ca", "recnd", "s1"),
        ("s5", "pncan3d", "c1 ca"),
        ("s6", "eqbrtrrd", "s5 s4"),
        ("f", "efsub", "", "|- ( ( A e. CC /\\ 1 e. CC ) -> "
         "( exp ` ( A - 1 ) ) = ( ( exp ` A ) / ( exp ` 1 ) ) )"),
        ("s8", "syl2anc", "ca c1 f"),
        ("de", "df-e", ""),
        ("de2", "eqcomi", "de"),
        ("de3", "oveq2i", "de2",
         "|- ( ( exp ` A ) / ( exp ` 1 ) ) = ( ( exp ` A ) / _e )"),
        ("s10", "eqtrdi", "s8 de3"),
        ("s11", "breqtrd", "s6 s10"),
        ("o", "1re", ""),
        ("p", "rpefcl", "", "|- ( 1 e. RR -> ( exp ` 1 ) e. RR+ )"),
        ("p2", "ax-mp", "o p"),
        ("p3", "eqeltri", "de p2"),
        ("p4", "a1i", "p3", "|- ( A e. RR -> _e e. RR+ )"),
        ("s12", "reefcld", "s1"),
        ("s13", "lemuldiv2d", "s1 s12 p4"),
        ("r", "mpbird", "s11 s13"),
    ],
    module=MLOG,
)

absefre = thm(
    "absefre", "Real.abs__exp",
    "The absolute value of the exponential of a real is the exponential "
    "itself.  Compare ~ absef .",
    [],
    "|- ( A e. RR -> ( abs ` ( exp ` A ) ) = ( exp ` A ) )",
    [
        ("s1", "id", "", "|- ( A e. RR -> A e. RR )"),
        ("s2", "reefcld", "s1"),
        ("g", "efgt0", "", "|- ( A e. RR -> 0 < ( exp ` A ) )"),
        ("s3", "0red", "", "|- ( A e. RR -> 0 e. RR )"),
        ("s4", "ltled", "s3 s2 g"),
        ("r", "absidd", "s2 s4"),
    ],
)

ALL = [efgt1b, eflt1b, efle1b, efge1b, reefeq1, efge1p, efnegge1m, emulleef,
       absefre]
