"""Lambda terms: values and basic facts of the constructors LVar, LAbs, LApp."""
AUTHOR = "opus"


def thm(label, text, concl, steps, hyps=(), dv=None):
    """Packs one theorem without a Lean counterpart."""
    out = dict(
        label=label, lean=None, module=None, text=text, hyps=list(hyps),
        concl=concl, steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def lv(n):
    """Returns the variable term with index ` n ` ."""
    return f"( LVar ` {n} )"


def lb(a):
    """Returns the abstraction of ` a ` ."""
    return f"( LAbs ` {a} )"


def m3(n):
    """Returns three times ` n ` ."""
    return f"( 3 x. {n} )"


def p2(a):
    """Returns ` a ` plus two."""
    return f"( {a} + 2 )"


lvarval = thm(
    "lvarval",
    "The value of the variable constructor of lambda terms, see "
    "~ df-lvar .",
    f"|- ( N e. NN0 -> {lv('N')} = {m3('N')} )",
    [
        ("e", "oveq2", "", f"|- ( n = N -> {m3('n')} = {m3('N')} )"),
        ("d", "df-lvar", "", "|- LVar = ( n e. NN0 |-> ( 3 x. n ) )"),
        ("x", "ovex", "", f"|- {m3('N')} e. _V"),
        ("qed", "fvmpt", "e d x"),
    ],
    dv=["$d n N $."],
)

lvarcl = thm(
    "lvarcl",
    "A variable term is a nonnegative integer.",
    f"|- ( N e. NN0 -> {lv('N')} e. NN0 )",
    [
        ("v", "lvarval", "", f"|- ( N e. NN0 -> {lv('N')} = {m3('N')} )"),
        ("t", "3nn0", ""),
        ("c", "nn0mulcl", "", f"|- ( ( 3 e. NN0 /\\ N e. NN0 ) -> "
         f"{m3('N')} e. NN0 )"),
        ("m", "mpan", "t c"),
        ("qed", "eqeltrd", "v m"),
    ],
)

lvarf = thm(
    "lvarf",
    "The variable constructor maps nonnegative integers to nonnegative "
    "integers.",
    "|- LVar : NN0 --> NN0",
    [
        ("d", "df-lvar", "", "|- LVar = ( n e. NN0 |-> ( 3 x. n ) )"),
        ("t", "3nn0", ""),
        ("c", "nn0mulcl", "", "|- ( ( 3 e. NN0 /\\ n e. NN0 ) -> "
         "( 3 x. n ) e. NN0 )"),
        ("m", "mpan", "t c"),
        ("qed", "fmpti", "d m"),
    ],
)

PMN = "( M e. NN0 /\\ N e. NN0 )"


def a1(name, ref, ph, stmt):
    """Steps proving a closed fact ` ref ` under the context ` ph ` ."""
    return [(name + "0", ref, ""), (name, "a1i", name + "0",
                                    f"|- ( {ph} -> {stmt} )")]


lvar11 = thm(
    "lvar11",
    "The variable constructor of lambda terms is one-to-one.",
    f"|- ( {PMN} -> ( {lv('M')} = {lv('N')} <-> M = N ) )",
    [
        ("m", "simpl", "", f"|- ( {PMN} -> M e. NN0 )"),
        ("n", "simpr", "", f"|- ( {PMN} -> N e. NN0 )"),
        ("vmi", "lvarval", "", f"|- ( M e. NN0 -> {lv('M')} = {m3('M')} )"),
        ("vm", "syl", "m vmi"),
        ("vni", "lvarval", "", f"|- ( N e. NN0 -> {lv('N')} = {m3('N')} )"),
        ("vn", "syl", "n vni"),
        ("e", "eqeq12d", "vm vn"),
        ("mc", "nn0cnd", "m"),
        ("nc", "nn0cnd", "n"),
    ] + a1("tc", "3cn", PMN, "3 e. CC") + a1("tn", "3ne0", PMN, "3 =/= 0")
    + [
        ("c", "mulcand", "mc nc tc tn"),
        ("qed", "bitrd", "e c"),
    ],
)

labsval = thm(
    "labsval",
    "The value of the abstraction constructor of lambda terms, see "
    "~ df-labs .",
    f"|- ( A e. NN0 -> {lb('A')} = {p2(m3('A'))} )",
    [
        ("e1", "oveq2", "", f"|- ( x = A -> {m3('x')} = {m3('A')} )"),
        ("e", "oveq1d", "e1", f"|- ( x = A -> {p2(m3('x'))} = "
         f"{p2(m3('A'))} )"),
        ("d", "df-labs", "", "|- LAbs = ( x e. NN0 |-> ( ( 3 x. x ) + 2 ) )"),
        ("x", "ovex", "", f"|- {p2(m3('A'))} e. _V"),
        ("qed", "fvmpt", "e d x"),
    ],
    dv=["$d x A $."],
)


def p2cl(v):
    """Steps proving ` ( v e. NN0 -> ( ( 3 x. v ) + 2 ) e. NN0 ) ` ."""
    return [
        ("t", "3nn0", ""),
        ("c", "nn0mulcl", "", f"|- ( ( 3 e. NN0 /\\ {v} e. NN0 ) -> "
         f"{m3(v)} e. NN0 )"),
        ("m", "mpan", "t c"),
        ("two", "2nn0", ""),
        ("ac", "nn0addcl", "", f"|- ( ( {m3(v)} e. NN0 /\\ 2 e. NN0 ) -> "
         f"{p2(m3(v))} e. NN0 )"),
        ("a", "sylancl", "m two ac"),
    ]


labscl = thm(
    "labscl",
    "An abstraction is a nonnegative integer.",
    f"|- ( A e. NN0 -> {lb('A')} e. NN0 )",
    [("v", "labsval", "", f"|- ( A e. NN0 -> {lb('A')} = "
                            f"{p2(m3('A'))} )")] + p2cl("A") + [("qed", "eqeltrd", "v a")],
)

labsf = thm(
    "labsf",
    "The abstraction constructor maps nonnegative integers to nonnegative "
    "integers.",
    "|- LAbs : NN0 --> NN0",
    [("d", "df-labs", "", "|- LAbs = ( x e. NN0 |-> ( ( 3 x. x ) + 2 ) )")] + p2cl("x") + [("qed", "fmpti", "d a")],
)

PAB = "( A e. NN0 /\\ B e. NN0 )"

labs11 = thm(
    "labs11",
    "The abstraction constructor of lambda terms is one-to-one.",
    f"|- ( {PAB} -> ( {lb('A')} = {lb('B')} <-> A = B ) )",
    [
        ("a", "simpl", "", f"|- ( {PAB} -> A e. NN0 )"),
        ("b", "simpr", "", f"|- ( {PAB} -> B e. NN0 )"),
        ("vai", "labsval", "", f"|- ( A e. NN0 -> {lb('A')} = "
         f"{p2(m3('A'))} )"),
        ("va", "syl", "a vai"),
        ("vbi", "labsval", "", f"|- ( B e. NN0 -> {lb('B')} = "
         f"{p2(m3('B'))} )"),
        ("vb", "syl", "b vbi"),
        ("e", "eqeq12d", "va vb"),
        ("ac", "nn0cnd", "a"),
        ("bc", "nn0cnd", "b"),
    ] + a1("tc", "3cn", PAB, "3 e. CC") + a1("tn", "3ne0", PAB, "3 =/= 0")
    + a1("wc", "2cn", PAB, "2 e. CC") + [
        ("ma", "mulcld", "tc ac"),
        ("mb", "mulcld", "tc bc"),
        ("ad", "addcan2d", "ma mb wc"),
        ("c", "mulcand", "ac bc tc tn"),
        ("e2", "bitrd", "e ad"),
        ("qed", "bitrd", "e2 c"),
    ],
)


def app(a, b):
    """Returns the application value expression of ` a ` and ` b ` ."""
    return f"( ( 3 x. ( {a} NCPair {b} ) ) + 1 )"


lappval = thm(
    "lappval",
    "The value of the application constructor of lambda terms, see "
    "~ df-lapp .",
    f"|- ( {PAB} -> ( A LApp B ) = {app('A', 'B')} )",
    [
        ("a1", "oveq1", "", "|- ( x = A -> ( x NCPair y ) = "
         "( A NCPair y ) )"),
        ("a2", "oveq2d", "a1", "|- ( x = A -> ( 3 x. ( x NCPair y ) ) = "
         "( 3 x. ( A NCPair y ) ) )"),
        ("a", "oveq1d", "a2", f"|- ( x = A -> {app('x', 'y')} = "
         f"{app('A', 'y')} )"),
        ("b1", "oveq2", "", "|- ( y = B -> ( A NCPair y ) = "
         "( A NCPair B ) )"),
        ("b2", "oveq2d", "b1", "|- ( y = B -> ( 3 x. ( A NCPair y ) ) = "
         "( 3 x. ( A NCPair B ) ) )"),
        ("b", "oveq1d", "b2", f"|- ( y = B -> {app('A', 'y')} = "
         f"{app('A', 'B')} )"),
        ("d", "df-lapp", "", "|- LApp = ( x e. NN0 , y e. NN0 |-> "
         "( ( 3 x. ( x NCPair y ) ) + 1 ) )"),
        ("x", "ovex", "", f"|- {app('A', 'B')} e. _V"),
        ("qed", "ovmpo", "a b d x"),
    ],
    dv=["$d x y A $.", "$d x y B $."],
)

P3 = "( A e. NN0 /\\ B e. NN0 /\\ ( A NCPair B ) e. NN0 )"

lappcl = thm(
    "lappcl",
    "An application is a nonnegative integer, provided the Cantor pair of "
    "the two terms is one (which holds by the closure of ` NCPair ` ).",
    f"|- ( {P3} -> ( A LApp B ) e. NN0 )",
    [
        ("a", "simp1", "", f"|- ( {P3} -> A e. NN0 )"),
        ("b", "simp2", "", f"|- ( {P3} -> B e. NN0 )"),
        ("p", "simp3", "", f"|- ( {P3} -> ( A NCPair B ) e. NN0 )"),
        ("vi", "lappval", "", f"|- ( {PAB} -> ( A LApp B ) = "
         f"{app('A', 'B')} )"),
        ("v", "syl2anc", "a b vi"),
    ] + a1("t", "3nn0", P3, "3 e. NN0") + a1("o", "1nn0", P3, "1 e. NN0")
    + [
        ("mi", "nn0mulcl", "", "|- ( ( 3 e. NN0 /\\ ( A NCPair B ) e. NN0 ) "
         "-> ( 3 x. ( A NCPair B ) ) e. NN0 )"),
        ("m", "syl2anc", "t p mi"),
        ("ci", "nn0addcl", "", "|- ( ( ( 3 x. ( A NCPair B ) ) e. NN0 /\\ "
         f"1 e. NN0 ) -> {app('A', 'B')} e. NN0 )"),
        ("c", "syl2anc", "m o ci"),
        ("qed", "eqeltrd", "v c"),
    ],
)

PMA = "( M e. NN0 /\\ A e. NN0 )"
EQ = f"{m3('M')} = {p2(m3('A'))}"

lvarneabs = thm(
    "lvarneabs",
    "A variable term is never an abstraction, because three does not "
    "divide two.",
    f"|- ( {PMA} -> {lv('M')} =/= {lb('A')} )",
    [
        ("m", "simpl", "", f"|- ( {PMA} -> M e. NN0 )"),
        ("a", "simpr", "", f"|- ( {PMA} -> A e. NN0 )"),
        ("vmi", "lvarval", "", f"|- ( M e. NN0 -> {lv('M')} = {m3('M')} )"),
        ("vm", "syl", "m vmi"),
        ("vai", "labsval", "", f"|- ( A e. NN0 -> {lb('A')} = "
         f"{p2(m3('A'))} )"),
        ("va", "syl", "a vai"),
        ("e", "eqeq12d", "vm va"),
    ] + a1("tz", "3z", PMA, "3 e. ZZ") + a1("wz", "2z", PMA, "2 e. ZZ") + [
        ("mz", "nn0zd", "m"),
        ("az", "nn0zd", "a"),
        ("dmi", "dvdsmul1", "", f"|- ( ( 3 e. ZZ /\\ M e. ZZ ) -> "
         f"3 || {m3('M')} )"),
        ("dm", "syl2anc", "tz mz dmi"),
        ("dai", "dvdsmul1", "", f"|- ( ( 3 e. ZZ /\\ A e. ZZ ) -> "
         f"3 || {m3('A')} )"),
        ("da", "syl2anc", "tz az dai"),
        ("maz", "zmulcld", "tz az"),
        ("bi", "dvdsadd2b", "", f"|- ( ( 3 e. ZZ /\\ 2 e. ZZ /\\ "
         f"( {m3('A')} e. ZZ /\\ 3 || {m3('A')} ) ) -> ( 3 || 2 <-> "
         f"3 || {p2(m3('A'))} ) )"),
        ("cj", "jca", "maz da"),
        ("b", "syl3anc", "tz wz cj bi"),
        ("br", "breq2", "", f"|- ( {EQ} -> ( 3 || {m3('M')} <-> "
         f"3 || {p2(m3('A'))} ) )"),
        ("i1", "syl5ibcom", "dm br"),
        ("i2", "sylibrd", "i1 b"),
        ("i3", "sylbid", "e i2"),
        ("lei", "dvdsle", "", "|- ( ( 3 e. ZZ /\\ 2 e. NN ) -> "
         "( 3 || 2 -> 3 <_ 2 ) )"),
        ("t3", "3z", ""),
        ("t2", "2nn", ""),
        ("le", "mp2an", "t3 t2 lei"),
        ("r2", "2re", ""),
        ("r3", "3re", ""),
        ("ltb", "ltnlei", "r2 r3", "|- ( 2 < 3 <-> -. 3 <_ 2 )"),
        ("lt", "2lt3", ""),
        ("nle", "mpbi", "lt ltb"),
        ("nd", "mto", "nle le"),
        ("ndd", "a1i", "nd", f"|- ( {PMA} -> -. 3 || 2 )"),
        ("n", "mtod", "ndd i3"),
        ("qed", "neqned", "n"),
    ],
)

lvar0 = thm(
    "lvar0",
    "The variable term with index zero is zero.",
    f"|- {lv('0')} = 0",
    [
        ("z", "0nn0", ""),
        ("vi", "lvarval", "", f"|- ( 0 e. NN0 -> {lv('0')} = {m3('0')} )"),
        ("v", "ax-mp", "z vi"),
        ("t", "3cn", ""),
        ("m", "mul01i", "t", f"|- {m3('0')} = 0"),
        ("qed", "eqtri", "v m"),
    ],
)

lvar1 = thm(
    "lvar1",
    "The variable term with index one is three.",
    f"|- {lv('1')} = 3",
    [
        ("z", "1nn0", ""),
        ("vi", "lvarval", "", f"|- ( 1 e. NN0 -> {lv('1')} = {m3('1')} )"),
        ("v", "ax-mp", "z vi"),
        ("t", "3cn", ""),
        ("m", "mulridi", "t", f"|- {m3('1')} = 3"),
        ("qed", "eqtri", "v m"),
    ],
)


def ge3(v):
    """Steps proving ` ( v e. NN0 -> v <_ ( 3 x. v ) ) ` as step ` le ` ."""
    ph = f"{v} e. NN0"
    return [
        ("h", "id", "", f"|- ( {ph} -> {ph} )"),
        ("r", "nn0red", "h"),
        ("g", "nn0ge0d", "h"),
    ] + a1("t", "3re", ph, "3 e. RR") + a1("o", "1le3", ph, "1 <_ 3") + [
        ("le", "lemulge12d", "r t g o"),
    ]


labsgt = thm(
    "labsgt",
    "A lambda term is smaller than its abstraction.",
    f"|- ( A e. NN0 -> A < {lb('A')} )",
    ge3("A") + [
        ("mr", "remulcld", "t r"),
    ] + a1("w", "2rp", "A e. NN0", "2 e. RR+")
    + a1("w0r", "2re", "A e. NN0", "2 e. RR") + [
        ("lt", "ltaddrpd", "mr w"),
        ("ar", "readdcld", "mr w0r"),
        ("l", "lelttrd", "r mr ar le lt"),
        ("vi", "labsval", "", f"|- ( A e. NN0 -> {lb('A')} = "
         f"{p2(m3('A'))} )"),
        ("qed", "breqtrrd", "l vi"),
    ],
)

lvarle = thm(
    "lvarle",
    "A variable index is at most the variable term.",
    f"|- ( N e. NN0 -> N <_ {lv('N')} )",
    ge3("N") + [
        ("vi", "lvarval", "", f"|- ( N e. NN0 -> {lv('N')} = {m3('N')} )"),
        ("qed", "breqtrrd", "le vi"),
    ],
)

ALL = [
    lvarval, lvarcl, lvarf, lvar11, labsval, labscl, labsf, labs11,
    lappval, lappcl, lvarneabs, lvar0, lvar1, labsgt, lvarle,
]
