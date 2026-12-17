"""The pairing function ` NPair ` on nonnegative integers: value, closure,
injectivity, bounds, codes ` ( ( T NPair X ) + 1 ) ` , converse and
monotonicity."""
AUTHOR = "opus"
MOD = None


def P(a, b):
    """Returns the pair of two expressions."""
    return f"( {a} NPair {b} )"


def code(t, a):
    """Returns the code with tag ` t ` and payload ` a ` ."""
    return f"( {P(t, a)} + 1 )"


def sq(a, b):
    """Returns the square form ` ( ( ( a + b ) ^ 2 ) + b ) ` ."""
    return f"( ( ( {a} + {b} ) ^ 2 ) + {b} )"


def mul(a, b):
    """Returns the product form of the pair polynomial."""
    return f"( ( ( {a} + {b} ) x. ( {a} + {b} ) ) + {b} )"


def nn(*vs):
    """Returns the conjunction ` ( v e. NN0 /\\ ... ) ` ."""
    return "( " + " /\\ ".join(f"{v} e. NN0" for v in vs) + " )"


def thm(label, text, concl, steps, ante=None, dv=()):
    """Packs one theorem, closed when ` ante ` is given."""
    full = f"|- ( {ante} -> {concl} )" if ante else f"|- {concl}"
    return dict(
        label=label, lean=None, module=MOD, text=text, hyps=[],
        concl=full, steps=steps, dvlines=list(dv),
    )


AB = nn("A", "B")
CD = nn("C", "D")
XY = "( x = A /\\ y = B )"

npairval = thm(
    "npairval",
    "Value of the pairing function ` NPair ` of ~ df-npair at two "
    "nonnegative integers.",
    f"{P('A', 'B')} = {mul('A', 'B')}",
    [
        ("e1", "simpl", "", f"|- ( {XY} -> x = A )"),
        ("e2", "simpr", "", f"|- ( {XY} -> y = B )"),
        ("e3", "oveq12d", "e1 e2", f"|- ( {XY} -> ( x + y ) = ( A + B ) )"),
        ("e4", "oveq12d", "e3 e3", f"|- ( {XY} -> ( ( x + y ) x. ( x + y ) )"
         " = ( ( A + B ) x. ( A + B ) ) )"),
        ("e5", "oveq12d", "e4 e2", f"|- ( {XY} -> {mul('x', 'y')} = "
         f"{mul('A', 'B')} )"),
        ("df", "df-npair", "", "|- NPair = ( x e. NN0 , y e. NN0 |-> "
         f"{mul('x', 'y')} )"),
        ("ex", "ovex", "", f"|- {mul('A', 'B')} e. _V"),
        ("qed", "ovmpoa", "e5 df ex"),
    ],
    AB, ["$d x y A $.", "$d x y B $."],
)

npairval2 = thm(
    "npairval2",
    "Value of the pairing function ` NPair ` written with a square, as in "
    "~ nn0opth2 .",
    f"{P('A', 'B')} = {sq('A', 'B')}",
    [
        ("v", "npairval", "", f"|- ( {AB} -> {P('A', 'B')} = "
         f"{mul('A', 'B')} )"),
        ("a", "simpl", "", f"|- ( {AB} -> A e. NN0 )"),
        ("b", "simpr", "", f"|- ( {AB} -> B e. NN0 )"),
        ("s", "nn0addcld", "a b"),
        ("c", "nn0cnd", "s"),
        ("q", "sqvald", "c"),
        ("o", "oveq1d", "q", f"|- ( {AB} -> {sq('A', 'B')} = "
         f"{mul('A', 'B')} )"),
        ("qed", "eqtr4d", "v o"),
    ],
    AB,
)

npaircl = thm(
    "npaircl",
    "Closure of the pairing function ` NPair ` on the nonnegative integers.",
    f"{P('A', 'B')} e. NN0",
    [
        ("v", "npairval", "", f"|- ( {AB} -> {P('A', 'B')} = "
         f"{mul('A', 'B')} )"),
        ("a", "simpl", "", f"|- ( {AB} -> A e. NN0 )"),
        ("b", "simpr", "", f"|- ( {AB} -> B e. NN0 )"),
        ("s", "nn0addcld", "a b"),
        ("m", "nn0mulcld", "s s"),
        ("t", "nn0addcld", "m b"),
        ("qed", "eqeltrd", "v t"),
    ],
    AB,
)

XYN = nn("x", "y")
npairf = thm(
    "npairf",
    "The pairing function ` NPair ` maps pairs of nonnegative integers to "
    "nonnegative integers.",
    "NPair : ( NN0 X. NN0 ) --> NN0",
    [
        ("a", "simpl", "", f"|- ( {XYN} -> x e. NN0 )"),
        ("b", "simpr", "", f"|- ( {XYN} -> y e. NN0 )"),
        ("s", "nn0addcld", "a b"),
        ("m", "nn0mulcld", "s s"),
        ("t", "nn0addcld", "m b"),
        ("r", "rgen2", "t"),
        ("df", "df-npair", "", "|- NPair = ( x e. NN0 , y e. NN0 |-> "
         f"{mul('x', 'y')} )"),
        ("e", "fmpo", "df", "|- ( A. x e. NN0 A. y e. NN0 "
         f"{mul('x', 'y')} e. NN0 <-> NPair : ( NN0 X. NN0 ) --> NN0 )"),
        ("qed", "mpbi", "r e"),
    ],
    None, ["$d x y $."],
)

npairfn = thm(
    "npairfn",
    "The pairing function ` NPair ` is a function on pairs of nonnegative "
    "integers.",
    "NPair Fn ( NN0 X. NN0 )",
    [
        ("f", "npairf", ""),
        ("fi", "ffn", "", "|- ( NPair : ( NN0 X. NN0 ) --> NN0 -> "
         "NPair Fn ( NN0 X. NN0 ) )"),
        ("qed", "ax-mp", "f fi"),
    ],
)

ABCD = f"( {AB} /\\ {CD} )"
npairopth = thm(
    "npairopth",
    "The pairing function ` NPair ` is one-to-one: equal pairs have equal "
    "components.  This is ~ nn0opth2 in terms of ` NPair ` .",
    f"( {P('A', 'B')} = {P('C', 'D')} <-> ( A = C /\\ B = D ) )",
    [
        ("v1", "npairval2", "", f"|- ( {AB} -> {P('A', 'B')} = "
         f"{sq('A', 'B')} )"),
        ("l", "adantr", "v1", f"|- ( {ABCD} -> {P('A', 'B')} = "
         f"{sq('A', 'B')} )"),
        ("v2", "npairval2", "", f"|- ( {CD} -> {P('C', 'D')} = "
         f"{sq('C', 'D')} )"),
        ("r", "adantl", "v2", f"|- ( {ABCD} -> {P('C', 'D')} = "
         f"{sq('C', 'D')} )"),
        ("e", "eqeq12d", "l r"),
        ("o", "nn0opth2", "", f"|- ( {ABCD} -> ( {sq('A', 'B')} = "
         f"{sq('C', 'D')} <-> ( A = C /\\ B = D ) ) )"),
        ("qed", "bitrd", "e o"),
    ],
    ABCD,
)

X2 = "( NN0 X. NN0 )"
F1 = "( 1st ` A )"
S1 = "( 2nd ` A )"
npairfv = thm(
    "npairfv",
    "The pairing function ` NPair ` at an ordered pair of nonnegative "
    "integers, through its components.",
    f"( NPair ` A ) = {P(F1, S1)}",
    [
        ("s", "1st2nd2", "", f"|- ( A e. {X2} -> A = <. {F1} , {S1} >. )"),
        ("f", "fveq2d", "s", f"|- ( A e. {X2} -> ( NPair ` A ) = "
         f"( NPair ` <. {F1} , {S1} >. ) )"),
        ("d", "df-ov", "", f"|- {P(F1, S1)} = ( NPair ` <. {F1} , {S1} >. )"),
        ("c", "eqcomi", "d"),
        ("qed", "eqtrdi", "f c"),
    ],
    f"A e. {X2}",
)

INJ = f"( A e. {X2} /\\ B e. {X2} )"
F2 = "( 1st ` B )"
S2 = "( 2nd ` B )"
npairinj = thm(
    "npairinj",
    "Lemma for ~ npairf1 :  two ordered pairs of nonnegative integers with "
    "the same value of ` NPair ` are equal.",
    "( ( NPair ` A ) = ( NPair ` B ) -> A = B )",
    [
        ("a", "simpl", "", f"|- ( {INJ} -> A e. {X2} )"),
        ("b", "simpr", "", f"|- ( {INJ} -> B e. {X2} )"),
        ("fai", "npairfv", "", f"|- ( A e. {X2} -> ( NPair ` A ) = "
         f"{P(F1, S1)} )"),
        ("fa", "syl", "a fai"),
        ("fbi", "npairfv", "", f"|- ( B e. {X2} -> ( NPair ` B ) = "
         f"{P(F2, S2)} )"),
        ("fb", "syl", "b fbi"),
        ("e", "eqeq12d", "fa fb"),
        ("a1i", "xp1st", "", f"|- ( A e. {X2} -> {F1} e. NN0 )"),
        ("a1", "syl", "a a1i"),
        ("a2i", "xp2nd", "", f"|- ( A e. {X2} -> {S1} e. NN0 )"),
        ("a2", "syl", "a a2i"),
        ("b1i", "xp1st", "", f"|- ( B e. {X2} -> {F2} e. NN0 )"),
        ("b1", "syl", "b b1i"),
        ("b2i", "xp2nd", "", f"|- ( B e. {X2} -> {S2} e. NN0 )"),
        ("b2", "syl", "b b2i"),
        ("oi", "npairopth", "", f"|- ( ( {nn(F1, S1)} /\\ {nn(F2, S2)} ) -> "
         f"( {P(F1, S1)} = {P(F2, S2)} <-> ( {F1} = {F2} /\\ "
         f"{S1} = {S2} ) ) )"),
        ("o", "syl22anc", "a1 a2 b1 b2 oi"),
        ("x", "xpopth", "", f"|- ( {INJ} -> ( ( {F1} = {F2} /\\ "
         f"{S1} = {S2} ) <-> A = B ) )"),
        ("t", "3bitrd", "e o x"),
        ("qed", "biimpd", "t"),
    ],
    INJ,
)

npairf1 = thm(
    "npairf1",
    "The pairing function ` NPair ` is a one-to-one function from pairs of "
    "nonnegative integers to nonnegative integers.",
    "NPair : ( NN0 X. NN0 ) -1-1-> NN0",
    [
        ("f", "npairf", ""),
        ("ii", "npairinj", "", f"|- ( ( x e. {X2} /\\ y e. {X2} ) -> "
         "( ( NPair ` x ) = ( NPair ` y ) -> x = y ) )"),
        ("r", "rgen2", "ii"),
        ("d", "dff13", "", f"|- ( NPair : {X2} -1-1-> NN0 <-> "
         f"( NPair : {X2} --> NN0 /\\ A. x e. {X2} A. y e. {X2} "
         "( ( NPair ` x ) = ( NPair ` y ) -> x = y ) ) )"),
        ("qed", "mpbir2an", "f r d"),
    ],
    None, ["$d x y $."],
)

PAB = P("A", "B")
ABBASE = [
    ("a", "simpl", "", f"|- ( {AB} -> A e. NN0 )"),
    ("b", "simpr", "", f"|- ( {AB} -> B e. NN0 )"),
    ("s", "nn0addcld", "a b"),
    ("v", "npairval2", "", f"|- ( {AB} -> {PAB} = {sq('A', 'B')} )"),
    ("qi", "nn0sqcl", "", f"|- ( ( A + B ) e. NN0 -> ( ( A + B ) ^ 2 ) "
     "e. NN0 )"),
    ("q", "syl", "s qi"),
]

npairge2 = thm(
    "npairge2",
    "The second component is at most the value of the pairing function "
    "` NPair ` .",
    f"B <_ {PAB}",
    ABBASE + [
        ("br", "nn0red", "b"),
        ("li", "nn0addge2", "", f"|- ( ( B e. RR /\\ ( ( A + B ) ^ 2 ) e. NN0 )"
         f" -> B <_ {sq('A', 'B')} )"),
        ("l", "syl2anc", "br q li"),
        ("qed", "breqtrrd", "l v"),
    ],
    AB,
)

npairgeadd = thm(
    "npairgeadd",
    "The sum of the components is at most the value of the pairing "
    "function ` NPair ` .",
    f"( A + B ) <_ {PAB}",
    ABBASE + [
        ("z", "nn0zd", "s"),
        ("l1i", "zzlesq", "", "|- ( ( A + B ) e. ZZ -> ( A + B ) <_ "
         "( ( A + B ) ^ 2 ) )"),
        ("l1", "syl", "z l1i"),
        ("qr", "nn0red", "q"),
        ("l2i", "nn0addge1", "", f"|- ( ( ( ( A + B ) ^ 2 ) e. RR /\\ "
         f"B e. NN0 ) -> ( ( A + B ) ^ 2 ) <_ {sq('A', 'B')} )"),
        ("l2", "syl2anc", "qr b l2i"),
        ("sr", "nn0red", "s"),
        ("qb", "nn0addcld", "q b"),
        ("qbr", "nn0red", "qb"),
        ("l", "letrd", "sr qr qbr l1 l2"),
        ("qed", "breqtrrd", "l v"),
    ],
    AB,
)

npairge1 = thm(
    "npairge1",
    "The first component is at most the value of the pairing function "
    "` NPair ` .",
    f"A <_ {PAB}",
    [
        ("a", "simpl", "", f"|- ( {AB} -> A e. NN0 )"),
        ("b", "simpr", "", f"|- ( {AB} -> B e. NN0 )"),
        ("ar", "nn0red", "a"),
        ("s", "nn0addcld", "a b"),
        ("sr", "nn0red", "s"),
        ("c", "npaircl", "", f"|- ( {AB} -> {PAB} e. NN0 )"),
        ("cr", "nn0red", "c"),
        ("l1i", "nn0addge1", "", "|- ( ( A e. RR /\\ B e. NN0 ) -> "
         "A <_ ( A + B ) )"),
        ("l1", "syl2anc", "ar b l1i"),
        ("l2", "npairgeadd", "", f"|- ( {AB} -> ( A + B ) <_ {PAB} )"),
        ("qed", "letrd", "ar sr cr l1 l2"),
    ],
    AB,
)

TA = nn("T", "A")
PTA = P("T", "A")
CTA = code("T", "A")


def codelt(label, text, small, ge):
    """A component ` small ` is less than the code ` ( ( T NPair A ) + 1 ) ` ."""
    return thm(
        label, text, f"{small} < {CTA}",
        [
            ("t", "simpl", "", f"|- ( {TA} -> T e. NN0 )"),
            ("a", "simpr", "", f"|- ( {TA} -> A e. NN0 )"),
            ("xr", "nn0red", "t" if small == "T" else "a"),
            ("g", ge, "", f"|- ( {TA} -> {small} <_ {PTA} )"),
            ("c", "npaircl", "", f"|- ( {TA} -> {PTA} e. NN0 )"),
            ("cr", "nn0red", "c"),
            ("pi", "peano2nn0", "", f"|- ( {PTA} e. NN0 -> {CTA} e. NN0 )"),
            ("p", "syl", "c pi"),
            ("pr", "nn0red", "p"),
            ("l", "ltp1d", "cr"),
            ("qed", "lelttrd", "xr cr pr g l"),
        ],
        TA,
    )


npaircodegt = codelt(
    "npaircodegt",
    "The payload ` A ` is less than the code ` ( ( T NPair A ) + 1 ) ` .  "
    "Codes of terms and formulas have this form.",
    "A", "npairge2",
)

npaircodegt1 = codelt(
    "npaircodegt1",
    "The tag ` T ` is less than the code ` ( ( T NPair A ) + 1 ) ` .",
    "T", "npairge1",
)

npaircodenn = thm(
    "npaircodenn",
    "A code ` ( ( T NPair A ) + 1 ) ` is a positive integer.",
    f"{CTA} e. NN",
    [
        ("c", "npaircl", "", f"|- ( {TA} -> {PTA} e. NN0 )"),
        ("pi", "nn0p1nn", "", f"|- ( {PTA} e. NN0 -> {CTA} e. NN )"),
        ("qed", "syl", "c pi"),
    ],
    TA,
)

npaircodene0 = thm(
    "npaircodene0",
    "A code ` ( ( T NPair A ) + 1 ) ` is not zero.",
    f"{CTA} =/= 0",
    [
        ("n", "npaircodenn", "", f"|- ( {TA} -> {CTA} e. NN )"),
        ("qed", "nnne0d", "n"),
    ],
    TA,
)

UC = nn("U", "C")
TAUC = f"( {TA} /\\ {UC} )"
PUC = P("U", "C")
CUC = code("U", "C")
npaircodeeq = thm(
    "npaircodeeq",
    "Two codes ` ( ( T NPair A ) + 1 ) ` are equal if and only if their tags "
    "and their payloads are equal.",
    f"( {CTA} = {CUC} <-> ( T = U /\\ A = C ) )",
    [
        ("c1i", "npaircl", "", f"|- ( {TA} -> {PTA} e. NN0 )"),
        ("c1", "adantr", "c1i", f"|- ( {TAUC} -> {PTA} e. NN0 )"),
        ("c2i", "npaircl", "", f"|- ( {UC} -> {PUC} e. NN0 )"),
        ("c2", "adantl", "c2i", f"|- ( {TAUC} -> {PUC} e. NN0 )"),
        ("x1", "nn0cnd", "c1"),
        ("x2", "nn0cnd", "c2"),
        ("one", "1cnd", "", f"|- ( {TAUC} -> 1 e. CC )"),
        ("e", "addcan2d", "x1 x2 one"),
        ("o", "npairopth", "", f"|- ( {TAUC} -> ( {PTA} = {PUC} <-> "
         "( T = U /\\ A = C ) ) )"),
        ("qed", "bitrd", "e o"),
    ],
    TAUC,
)

TAB = f"( T e. NN0 /\\ {AB} )"
CTAB = code("T", PAB)
PTAB = P("T", PAB)


def nestlt(label, text, small, ge):
    """A component of the payload is less than a nested code."""
    return thm(
        label, text, f"{small} < {CTAB}",
        [
            ("t", "simpl", "", f"|- ( {TAB} -> T e. NN0 )"),
            ("ab", "simpr", "", f"|- ( {TAB} -> {AB} )"),
            ("gi", ge, "", f"|- ( {AB} -> {small} <_ {PAB} )"),
            ("g", "syl", "ab gi"),
            ("xi", "simpl" if small == "A" else "simpr", "",
             f"|- ( {AB} -> {small} e. NN0 )"),
            ("x", "syl", "ab xi"),
            ("xr", "nn0red", "x"),
            ("ci", "npaircl", "", f"|- ( {AB} -> {PAB} e. NN0 )"),
            ("c", "syl", "ab ci"),
            ("cr", "nn0red", "c"),
            ("ti", "npaircl", "", f"|- ( ( T e. NN0 /\\ {PAB} e. NN0 ) -> "
             f"{PTAB} e. NN0 )"),
            ("tc", "syl2anc", "t c ti"),
            ("pi", "peano2nn0", "", f"|- ( {PTAB} e. NN0 -> {CTAB} e. NN0 )"),
            ("p", "syl", "tc pi"),
            ("pr", "nn0red", "p"),
            ("li", "npaircodegt", "", f"|- ( ( T e. NN0 /\\ {PAB} e. NN0 ) "
             f"-> {PAB} < {CTAB} )"),
            ("l", "syl2anc", "t c li"),
            ("qed", "lelttrd", "xr cr pr g l"),
        ],
        TAB,
    )


npairnestgt1 = nestlt(
    "npairnestgt1",
    "The first component of a pair payload is less than the code "
    "` ( ( T NPair ( A NPair B ) ) + 1 ) ` .",
    "A", "npairge1",
)

npairnestgt2 = nestlt(
    "npairnestgt2",
    "The second component of a pair payload is less than the code "
    "` ( ( T NPair ( A NPair B ) ) + 1 ) ` .",
    "B", "npairge2",
)

UCD = f"( U e. NN0 /\\ {CD} )"
TABUCD = f"( {TAB} /\\ {UCD} )"
PCD = P("C", "D")
CUCD = code("U", PCD)
npairnesteq = thm(
    "npairnesteq",
    "Two codes ` ( ( T NPair ( A NPair B ) ) + 1 ) ` with pair payloads are "
    "equal if and only if their tags and all components are equal.",
    f"( {CTAB} = {CUCD} <-> ( T = U /\\ ( A = C /\\ B = D ) ) )",
    [
        ("t", "simpll", "", f"|- ( {TABUCD} -> T e. NN0 )"),
        ("ab", "simplr", "", f"|- ( {TABUCD} -> {AB} )"),
        ("u", "simprl", "", f"|- ( {TABUCD} -> U e. NN0 )"),
        ("cd", "simprr", "", f"|- ( {TABUCD} -> {CD} )"),
        ("c1i", "npaircl", "", f"|- ( {AB} -> {PAB} e. NN0 )"),
        ("c1", "syl", "ab c1i"),
        ("c2i", "npaircl", "", f"|- ( {CD} -> {PCD} e. NN0 )"),
        ("c2", "syl", "cd c2i"),
        ("ei", "npaircodeeq", "", f"|- ( ( {nn('T', PAB)} /\\ "
         f"{nn('U', PCD)} ) -> ( {CTAB} = {CUCD} <-> "
         f"( T = U /\\ {PAB} = {PCD} ) ) )"),
        ("e", "syl22anc", "t c1 u c2 ei"),
        ("oi", "npairopth", "", f"|- ( ( {AB} /\\ {CD} ) -> ( {PAB} = {PCD} "
         "<-> ( A = C /\\ B = D ) ) )"),
        ("o", "syl2anc", "ab cd oi"),
        ("oa", "anbi2d", "o", f"|- ( {TABUCD} -> ( ( T = U /\\ {PAB} = "
         f"{PCD} ) <-> ( T = U /\\ ( A = C /\\ B = D ) ) ) )"),
        ("qed", "bitrd", "e oa"),
    ],
    TABUCD,
)

CNV = f"( `' NPair ` {PAB} )"
OP = "<. A , B >."
npaircnv = thm(
    "npaircnv",
    "The converse of the pairing function ` NPair ` recovers the ordered "
    "pair of components.",
    f"{CNV} = {OP}",
    [
        ("f1", "npairf1", ""),
        ("foi", "f1f1orn", "", f"|- ( NPair : {X2} -1-1-> NN0 -> "
         f"NPair : {X2} -1-1-onto-> ran NPair )"),
        ("fo", "ax-mp", "f1 foi"),
        ("fa", "a1i", "fo", f"|- ( {AB} -> NPair : {X2} -1-1-onto-> "
         "ran NPair )"),
        ("op", "opelxpi", "", f"|- ( {AB} -> {OP} e. {X2} )"),
        ("ci", "f1ocnvfv1", "", f"|- ( ( NPair : {X2} -1-1-onto-> ran NPair "
         f"/\\ {OP} e. {X2} ) -> ( `' NPair ` ( NPair ` {OP} ) ) = {OP} )"),
        ("c", "syl2anc", "fa op ci"),
        ("d", "df-ov", "", f"|- {PAB} = ( NPair ` {OP} )"),
        ("dv", "fveq2i", "d", f"|- {CNV} = ( `' NPair ` ( NPair ` {OP} ) )"),
        ("qed", "eqtrid", "dv c"),
    ],
    AB,
)


def cnvcomp(label, text, fn, ref, val):
    """A component of the converse of ` NPair ` at a pair."""
    return thm(
        label, text, f"( {fn} ` {CNV} ) = {val}",
        [
            ("c", "npaircnv", "", f"|- ( {AB} -> {CNV} = {OP} )"),
            ("f", "fveq2d", "c", f"|- ( {AB} -> ( {fn} ` {CNV} ) = "
             f"( {fn} ` {OP} ) )"),
            ("o", ref, "", f"|- ( {AB} -> ( {fn} ` {OP} ) = {val} )"),
            ("qed", "eqtrd", "f o"),
        ],
        AB,
    )


npaircnv1st = cnvcomp(
    "npaircnv1st",
    "The first component of a pair is recovered from its ` NPair ` value.",
    "1st", "op1stg", "A",
)

npaircnv2nd = cnvcomp(
    "npaircnv2nd",
    "The second component of a pair is recovered from its ` NPair ` value.",
    "2nd", "op2ndg", "B",
)

ABC = "( ( A e. NN0 /\\ B e. NN0 /\\ C e. NN0 ) /\\ A <_ C )"
npairle1 = thm(
    "npairle1",
    "The pairing function ` NPair ` is monotone in its first argument.",
    f"{PAB} <_ {P('C', 'B')}",
    [
        ("a", "simpl1", "", f"|- ( {ABC} -> A e. NN0 )"),
        ("b", "simpl2", "", f"|- ( {ABC} -> B e. NN0 )"),
        ("c", "simpl3", "", f"|- ( {ABC} -> C e. NN0 )"),
        ("h", "simpr", "", f"|- ( {ABC} -> A <_ C )"),
        ("ar", "nn0red", "a"),
        ("br", "nn0red", "b"),
        ("cr", "nn0red", "c"),
        ("s1", "nn0addcld", "a b"),
        ("s2", "nn0addcld", "c b"),
        ("s1r", "nn0red", "s1"),
        ("s2r", "nn0red", "s2"),
        ("z", "nn0ge0d", "s1"),
        ("e", "leadd1d", "ar cr br", f"|- ( {ABC} -> ( A <_ C <-> "
         "( A + B ) <_ ( C + B ) ) )"),
        ("l", "mpbid", "h e"),
        ("qi", "le2sq2", "", "|- ( ( ( ( A + B ) e. RR /\\ 0 <_ ( A + B ) ) "
         "/\\ ( ( C + B ) e. RR /\\ ( A + B ) <_ ( C + B ) ) ) -> "
         "( ( A + B ) ^ 2 ) <_ ( ( C + B ) ^ 2 ) )"),
        ("q", "syl22anc", "s1r z s2r l qi"),
        ("q1", "resqcld", "s1r"),
        ("q2", "resqcld", "s2r"),
        ("f", "leadd1d", "q1 q2 br", f"|- ( {ABC} -> ( ( ( A + B ) ^ 2 ) <_ "
         f"( ( C + B ) ^ 2 ) <-> {sq('A', 'B')} <_ {sq('C', 'B')} ) )"),
        ("g", "mpbid", "q f"),
        ("v1i", "npairval2", "", f"|- ( {AB} -> {PAB} = {sq('A', 'B')} )"),
        ("v1", "syl2anc", "a b v1i"),
        ("v2i", "npairval2", "", f"|- ( {nn('C', 'B')} -> {P('C', 'B')} = "
         f"{sq('C', 'B')} )"),
        ("v2", "syl2anc", "c b v2i"),
        ("k", "eqbrtrd", "v1 g"),
        ("qed", "breqtrrd", "k v2"),
    ],
    ABC,
)

ABD = "( ( A e. NN0 /\\ B e. NN0 /\\ D e. NN0 ) /\\ B <_ D )"
npairle2 = thm(
    "npairle2",
    "The pairing function ` NPair ` is monotone in its second argument.",
    f"{PAB} <_ {P('A', 'D')}",
    [
        ("a", "simpl1", "", f"|- ( {ABD} -> A e. NN0 )"),
        ("b", "simpl2", "", f"|- ( {ABD} -> B e. NN0 )"),
        ("d", "simpl3", "", f"|- ( {ABD} -> D e. NN0 )"),
        ("h", "simpr", "", f"|- ( {ABD} -> B <_ D )"),
        ("ar", "nn0red", "a"),
        ("br", "nn0red", "b"),
        ("dr", "nn0red", "d"),
        ("s1", "nn0addcld", "a b"),
        ("s2", "nn0addcld", "a d"),
        ("s1r", "nn0red", "s1"),
        ("s2r", "nn0red", "s2"),
        ("z", "nn0ge0d", "s1"),
        ("e", "leadd2d", "br dr ar", f"|- ( {ABD} -> ( B <_ D <-> "
         "( A + B ) <_ ( A + D ) ) )"),
        ("l", "mpbid", "h e"),
        ("qi", "le2sq2", "", "|- ( ( ( ( A + B ) e. RR /\\ 0 <_ ( A + B ) ) "
         "/\\ ( ( A + D ) e. RR /\\ ( A + B ) <_ ( A + D ) ) ) -> "
         "( ( A + B ) ^ 2 ) <_ ( ( A + D ) ^ 2 ) )"),
        ("q", "syl22anc", "s1r z s2r l qi"),
        ("q1", "resqcld", "s1r"),
        ("q2", "resqcld", "s2r"),
        ("g", "le2addd", "q1 br q2 dr q h"),
        ("v1i", "npairval2", "", f"|- ( {AB} -> {PAB} = {sq('A', 'B')} )"),
        ("v1", "syl2anc", "a b v1i"),
        ("v2i", "npairval2", "", f"|- ( {nn('A', 'D')} -> {P('A', 'D')} = "
         f"{sq('A', 'D')} )"),
        ("v2", "syl2anc", "a d v2i"),
        ("k", "eqbrtrd", "v1 g"),
        ("qed", "breqtrrd", "k v2"),
    ],
    ABD,
)

npair00 = thm(
    "npair00",
    "The pair of two zeros is zero.",
    f"{P('0', '0')} = 0",
    [
        ("z", "0nn0", ""),
        ("vi", "npairval", "", f"|- ( {nn('0', '0')} -> {P('0', '0')} = "
         f"{mul('0', '0')} )"),
        ("v", "mp2an", "z z vi"),
        ("i0", "00id", ""),
        ("m", "oveq12i", "i0 i0", "|- ( ( 0 + 0 ) x. ( 0 + 0 ) ) = "
         "( 0 x. 0 )"),
        ("c", "0cn", ""),
        ("m0", "mul01i", "c", "|- ( 0 x. 0 ) = 0"),
        ("m1", "eqtri", "m m0"),
        ("o", "oveq1i", "m1", f"|- {mul('0', '0')} = ( 0 + 0 )"),
        ("o1", "eqtri", "o i0"),
        ("qed", "eqtri", "v o1"),
    ],
)

ALL = [
    npairval, npairval2, npaircl, npairf, npairfn, npairopth, npairfv,
    npairinj, npairf1, npairge2, npairgeadd, npairge1, npaircodegt,
    npaircodegt1, npaircodenn, npaircodene0, npaircodeeq, npairnestgt1,
    npairnestgt2, npairnesteq, npaircnv, npaircnv1st, npaircnv2nd,
    npairle1, npairle2, npair00,
]
