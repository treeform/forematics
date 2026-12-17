"""The ten constructors of codes of formulas of arithmetic: values,
closure, tags, parts, injectivity, bounds, distinctness from the constant
codes ` T.n ` and ` F.n ` and comparisons of their tags."""
AUTHOR = "opus"
MOD = None


def P(a, b):
    """Returns the pair of two expressions."""
    return f"( {a} NPair {b} )"


def code(t, a):
    """Returns the code with tag ` t ` and payload ` a ` ."""
    return f"( {P(t, a)} + 1 )"


def nn(*vs):
    """Returns the conjunction ` ( v e. NN0 /\\ ... ) ` ."""
    return "( " + " /\\ ".join(f"{v} e. NN0" for v in vs) + " )"


def m(expr):
    """Returns a math string for a comment, with backquotes doubled."""
    return "` " + expr.replace("`", "``") + " `"


def fv(f, a):
    """Returns the function value ` ( f ` a ) ` ."""
    return f"( {f} ` {a} )"


def thm(label, text, concl, steps, ante=None, dv=()):
    """Packs one theorem, closed when ` ante ` is given."""
    full = f"|- ( {ante} -> {concl} )" if ante else f"|- {concl}"
    return dict(
        label=label, lean=None, module=MOD, text=text, hyps=[],
        concl=full, steps=steps, dvlines=list(dv),
    )


def num(n):
    """Returns the set.mm numeral for a small nonnegative integer."""
    return "; 1 0" if n == 10 else str(n)


def ltlab(a, b):
    """Returns the label of the closed fact ` a < b ` ."""
    if a == 0:
        return f"{b}pos"
    return f"{a}lt{b}"


def ltsteps(p, a, b):
    """Steps proving ` |- a < b ` , ending in step ` p ` ."""
    return [(p, ltlab(a, b), "", f"|- {num(a)} < {num(b)}")]


def nltsteps(p, a, b):
    """Steps proving ` |- -. a < b ` for ` b <_ a ` , ending in step ` p ` ."""
    if a == b:
        return [
            (p + "r", f"{a}re", ""),
            (p, "ltnri", p + "r", f"|- -. {num(a)} < {num(a)}"),
        ]
    return [
        (p + "ra", f"{b}re", ""),
        (p + "rb", f"{a}re", ""),
        (p + "l", ltlab(b, a), "", f"|- {num(b)} < {num(a)}"),
        (p + "i", "ltnsymi", f"{p}ra {p}rb",
         f"|- ( {num(b)} < {num(a)} -> -. {num(a)} < {num(b)} )"),
        (p, "ax-mp", f"{p}l {p}i"),
    ]


def nesteps(p, a, b):
    """Steps proving ` |- a =/= b ` for distinct numerals."""
    lo, hi = min(a, b), max(a, b)
    st = [
        (p + "r", f"{lo}re", ""),
        (p + "l", ltlab(lo, hi), "", f"|- {num(lo)} < {num(hi)}"),
        (p + "n" if a > b else p, "ltneii", f"{p}r {p}l",
         f"|- {num(lo)} =/= {num(hi)}"),
    ]
    if a > b:
        st.append((p, "necomi", p + "n", f"|- {num(a)} =/= {num(b)}"))
    return st


AB = nn("A", "B")
CD = nn("C", "D")
PAB = P("A", "B")
PCD = P("C", "D")
XY = "( x = A /\\ y = B )"
TOP = "T.n"
BOT = "F.n"

# Binary constructors: (label stem, symbol, tag, definition, description).
BIN = [
    ("eq", "=n", 0, "df-eqn", "an equation between two terms"),
    ("ne", "=/=n", 1, "df-nen", "a negated equation between two terms"),
    ("lt", "<n", 2, "df-ltn", "an order comparison of two terms"),
    ("nlt", "-.<n", 3, "df-nltn",
     "a negated order comparison of two terms"),
    ("an", "/\\n", 6, "df-ann", "a conjunction of two formulas"),
    ("or", "\\/n", 7, "df-orn", "a disjunction of two formulas"),
]

# Unary constructors.
UN = [
    ("al", "A.n", 8, "df-aln", "a universal quantification"),
    ("ex", "E.n", 9, "df-exn", "an existential quantification"),
]


def binary(s, op, t, df, desc):
    """All theorems about one binary constructor."""
    T = str(t)
    X = f"( A {op} B )"
    Y = f"( C {op} D )"
    CX = code(T, PAB)
    CY = code(T, PCD)
    tn = (f"t", f"{t}nn0", "")
    tna = ("ta", "a1i", "t", f"|- ( {AB} -> {T} e. NN0 )")
    a = ("a", "simpl", "", f"|- ( {AB} -> A e. NN0 )")
    b = ("b", "simpr", "", f"|- ( {AB} -> B e. NN0 )")
    ab = ("ab", "npaircl", "", f"|- ( {AB} -> {PAB} e. NN0 )")
    v = ("v", f"fc{s}val", "", f"|- ( {AB} -> {X} = {CX} )")
    vf = lambda f: ("vf", "fveq2d", "v",
                    f"|- ( {AB} -> {fv(f, X)} = {fv(f, CX)} )")
    tg = ("tg", f"fc{s}tag", "", f"|- ( {AB} -> {fv('CTag', X)} = {T} )")
    m_x = m(X)
    out = []
    out.append(thm(
        f"fc{s}val",
        f"Value of the code {m_x} of {desc}, see ~ {df} .",
        f"{X} = {CX}",
        [
            ("e1", "oveq12", "", f"|- ( {XY} -> ( x NPair y ) = {PAB} )"),
            ("e2", "oveq2d", "e1", f"|- ( {XY} -> ( {T} NPair ( x NPair y ) )"
             f" = ( {T} NPair {PAB} ) )"),
            ("e3", "oveq1d", "e2", f"|- ( {XY} -> {code(T, '( x NPair y )')}"
             f" = {CX} )"),
            ("df", df, "", f"|- {op} = ( x e. NN0 , y e. NN0 |-> "
             f"{code(T, '( x NPair y )')} )"),
            ("ex", "ovex", "", f"|- {CX} e. _V"),
            ("qed", "ovmpoa", "e3 df ex"),
        ],
        AB, ["$d x y A $.", "$d x y B $."],
    ))
    out.append(thm(
        f"fc{s}nn",
        f"The code {m_x} of {desc} is a positive integer.",
        f"{X} e. NN",
        [v, tn, tna, ab,
         ("ci", "npaircodenn", "", f"|- ( ( {T} e. NN0 /\\ {PAB} e. NN0 ) "
          f"-> {CX} e. NN )"),
         ("c", "syl2anc", "ta ab ci"),
         ("qed", "eqeltrd", "v c")],
        AB,
    ))
    out.append(thm(
        f"fc{s}nn0",
        f"The code {m_x} of {desc} is a nonnegative integer.",
        f"{X} e. NN0",
        [("n", f"fc{s}nn", "", f"|- ( {AB} -> {X} e. NN )"),
         ("qed", "nnnn0d", "n")],
        AB,
    ))
    out.append(thm(
        f"fc{s}tag",
        f"The tag of the code {m_x} of {desc} is {T} .",
        f"{fv('CTag', X)} = {T}",
        [v, vf("CTag"), tn, tna, ab,
         ("ci", "ctagcode", "", f"|- ( ( {T} e. NN0 /\\ {PAB} e. NN0 ) -> "
          f"{fv('CTag', CX)} = {T} )"),
         ("c", "syl2anc", "ta ab ci"),
         ("qed", "eqtrd", "vf c")],
        AB,
    ))
    for f, ref, res, word in [("CFst", "cfstcode", "A", "fst"),
                              ("CSnd", "csndcode", "B", "snd")]:
        out.append(thm(
            f"fc{s}{word}",
            f"The part {m(fv(f, X))} of the code of {desc} is ` {res} ` .",
            f"{fv(f, X)} = {res}",
            [v, vf(f), tn, tna, a, b,
             ("ci", ref, "", f"|- ( ( {T} e. NN0 /\\ A e. NN0 /\\ B e. NN0 ) "
              f"-> {fv(f, CX)} = {res} )"),
             ("c", "syl3anc", "ta a b ci"),
             ("qed", "eqtrd", "vf c")],
            AB,
        ))
    out.append(thm(
        f"fc{s}arg",
        f"The argument of the code {m_x} of {desc} is the pair "
        f"{m(PAB)} .",
        f"{fv('CArg', X)} = {PAB}",
        [v, vf("CArg"), tn, tna, ab,
         ("ci", "cargcode", "", f"|- ( ( {T} e. NN0 /\\ {PAB} e. NN0 ) -> "
          f"{fv('CArg', CX)} = {PAB} )"),
         ("c", "syl2anc", "ta ab ci"),
         ("qed", "eqtrd", "vf c")],
        AB,
    ))
    ABCD = f"( {AB} /\\ {CD} )"
    EQ = "( A = C /\\ B = D )"
    out.append(thm(
        f"fc{s}eq",
        f"Two codes {m_x} and {m(Y)} of {desc} are equal if and only if "
        "their components are equal.",
        f"( {X} = {Y} <-> {EQ} )",
        [
            ("v1", f"fc{s}val", "", f"|- ( {AB} -> {X} = {CX} )"),
            ("l", "adantr", "v1", f"|- ( {ABCD} -> {X} = {CX} )"),
            ("v2", f"fc{s}val", "", f"|- ( {CD} -> {Y} = {CY} )"),
            ("r", "adantl", "v2", f"|- ( {ABCD} -> {Y} = {CY} )"),
            ("e", "eqeq12d", "l r"),
            tn,
            ("tq", "a1i", "t", f"|- ( {ABCD} -> {T} e. NN0 )"),
            ("p", "simpl", "", f"|- ( {ABCD} -> {AB} )"),
            ("q", "simpr", "", f"|- ( {ABCD} -> {CD} )"),
            ("ni", "npairnesteq", "", f"|- ( ( ( {T} e. NN0 /\\ {AB} ) /\\ "
             f"( {T} e. NN0 /\\ {CD} ) ) -> ( {CX} = {CY} <-> "
             f"( {T} = {T} /\\ {EQ} ) ) )"),
            ("n", "syl22anc", "tq p tq q ni"),
            ("f", "bitrd", "e n"),
            ("id", "eqid", "", f"|- {T} = {T}"),
            ("bt", "biantrur", "id", f"|- ( {EQ} <-> ( {T} = {T} /\\ "
             f"{EQ} ) )"),
            ("qed", "bitr4di", "f bt"),
        ],
        ABCD,
    ))
    for k, small, ref in [("1", "A", "npairnestgt1"),
                          ("2", "B", "npairnestgt2")]:
        out.append(thm(
            f"fc{s}lt{k}",
            f"The component ` {small} ` is less than the code {m_x} of "
            f"{desc}.",
            f"{small} < {X}",
            [v, tn, tna,
             ("i", "id", "", f"|- ( {AB} -> {AB} )"),
             ("li", ref, "", f"|- ( ( {T} e. NN0 /\\ {AB} ) -> {small} < "
              f"{CX} )"),
             ("l", "syl2anc", "ta i li"),
             ("qed", "breqtrrd", "l v")],
            AB,
        ))
    for c, ct in [(TOP, 4), (BOT, 5)]:
        w = "top" if c == TOP else "bot"
        out.append(thm(
            f"fc{s}ne{w}",
            f"The code {m_x} of {desc} is not the code ` {c} ` .",
            f"{X} =/= {c}",
            [tg,
             ("ct", f"fc{w}tag", "", f"|- {fv('CTag', c)} = {ct}"),
             ("cta", "a1i", "ct", f"|- ( {AB} -> {fv('CTag', c)} = {ct} )"),
             *nesteps("ne", t, ct),
             ("nea", "a1i", "ne", f"|- ( {AB} -> {T} =/= {ct} )"),
             ("d", "3netr4d", "nea tg cta"),
             ("fi", "fveq2", "", f"|- ( {X} = {c} -> {fv('CTag', X)} = "
              f"{fv('CTag', c)} )"),
             ("f", "necon3i", "fi"),
             ("qed", "syl", "d f")],
            AB,
        ))
    return out


def taglt(label, desc, X, ante, tg, t, bound):
    """The tag of a code is less than ` bound ` ."""
    return thm(
        label,
        f"The tag of the code {m(X)} of {desc} is less than "
        f"{m(num(bound))} .",
        f"{fv('CTag', X)} < {num(bound)}",
        [tg, *ltsteps("l", t, bound), ("qed", "eqbrtrdi", "tg l")],
        ante,
    )


def tagnlt(label, desc, X, ante, tg, t, bound):
    """The tag of a code is not less than ` bound ` ."""
    return thm(
        label,
        f"The tag of the code {m(X)} of {desc} is not less than "
        f"{m(num(bound))} .",
        f"-. {fv('CTag', X)} < {num(bound)}",
        [tg, *nltsteps("n", t, bound),
         ("na", "a1i", "n", f"|- ( {ante} -> -. {num(t)} < {num(bound)} )"),
         ("b", "breq1d", "tg", f"|- ( {ante} -> ( {fv('CTag', X)} < "
          f"{num(bound)} <-> {num(t)} < {num(bound)} ) )"),
         ("qed", "mtbird", "na b")],
        ante,
    )


def bintags(s, op, t, desc):
    """The tag comparisons for one binary constructor."""
    X = f"( A {op} B )"
    tg = ("tg", f"fc{s}tag", "", f"|- ( {AB} -> {fv('CTag', X)} = {t} )")
    if t < 4:
        return [taglt(f"fc{s}taglt", desc, X, AB, tg, t, 4)]
    return [tagnlt(f"fc{s}tagnlt", desc, X, AB, tg, t, 6),
            taglt(f"fc{s}taglt", desc, X, AB, tg, t, 8)]


def unary(s, op, t, df, desc):
    """All theorems about one quantifier constructor."""
    T = str(t)
    A1 = "A e. NN0"
    X = fv(op, "A")
    Y = fv(op, "B")
    CX = code(T, "A")
    CY = code(T, "B")
    tn = ("t", f"{t}nn0", "")
    tna = ("ta", "a1i", "t", f"|- ( {A1} -> {T} e. NN0 )")
    i = ("i", "id", "", f"|- ( {A1} -> {A1} )")
    v = ("v", f"fc{s}val", "", f"|- ( {A1} -> {X} = {CX} )")
    vf = lambda f: ("vf", "fveq2d", "v",
                    f"|- ( {A1} -> {fv(f, X)} = {fv(f, CX)} )")
    m_x = m(X)
    out = []
    out.append(thm(
        f"fc{s}val",
        f"Value of the code {m_x} of {desc}, see ~ {df} .",
        f"{X} = {CX}",
        [
            ("e1", "oveq2", "", f"|- ( x = A -> ( {T} NPair x ) = "
             f"( {T} NPair A ) )"),
            ("e2", "oveq1d", "e1", f"|- ( x = A -> {code(T, 'x')} = {CX} )"),
            ("df", df, "", f"|- {op} = ( x e. NN0 |-> {code(T, 'x')} )"),
            ("ex", "ovex", "", f"|- {CX} e. _V"),
            ("qed", "fvmpt", "e2 df ex"),
        ],
        A1, ["$d x A $."],
    ))
    out.append(thm(
        f"fc{s}nn",
        f"The code {m_x} of {desc} is a positive integer.",
        f"{X} e. NN",
        [v, tn, tna, i,
         ("ci", "npaircodenn", "", f"|- ( ( {T} e. NN0 /\\ {A1} ) -> "
          f"{CX} e. NN )"),
         ("c", "syl2anc", "ta i ci"),
         ("qed", "eqeltrd", "v c")],
        A1,
    ))
    out.append(thm(
        f"fc{s}nn0",
        f"The code {m_x} of {desc} is a nonnegative integer.",
        f"{X} e. NN0",
        [("n", f"fc{s}nn", "", f"|- ( {A1} -> {X} e. NN )"),
         ("qed", "nnnn0d", "n")],
        A1,
    ))
    for f, ref, res, word in [("CTag", "ctagcode", T, "tag"),
                              ("CArg", "cargcode", "A", "arg")]:
        what = f"tag is {T}" if word == "tag" else "argument is ` A `"
        out.append(thm(
            f"fc{s}{word}",
            f"The {what} for the code {m_x} of {desc}.",
            f"{fv(f, X)} = {res}",
            [v, vf(f), tn, tna, i,
             ("ci", ref, "", f"|- ( ( {T} e. NN0 /\\ {A1} ) -> "
              f"{fv(f, CX)} = {res} )"),
             ("c", "syl2anc", "ta i ci"),
             ("qed", "eqtrd", "vf c")],
            A1,
        ))
    ab = AB
    out.append(thm(
        f"fc{s}eq",
        f"Two codes {m_x} and {m(Y)} of {desc} are equal if and only if "
        "their arguments are equal.",
        f"( {X} = {Y} <-> A = B )",
        [
            ("v1", f"fc{s}val", "", f"|- ( {A1} -> {X} = {CX} )"),
            ("a", "simpl", "", f"|- ( {ab} -> A e. NN0 )"),
            ("b", "simpr", "", f"|- ( {ab} -> B e. NN0 )"),
            ("l", "syl", "a v1"),
            ("v2", f"fc{s}val", "", f"|- ( B e. NN0 -> {Y} = {CY} )"),
            ("r", "syl", "b v2"),
            ("e", "eqeq12d", "l r"),
            tn,
            ("tq", "a1i", "t", f"|- ( {ab} -> {T} e. NN0 )"),
            ("ni", "npaircodeeq", "", f"|- ( ( ( {T} e. NN0 /\\ A e. NN0 ) "
             f"/\\ ( {T} e. NN0 /\\ B e. NN0 ) ) -> ( {CX} = {CY} <-> "
             f"( {T} = {T} /\\ A = B ) ) )"),
            ("n", "syl22anc", "tq a tq b ni"),
            ("f", "bitrd", "e n"),
            ("id", "eqid", "", f"|- {T} = {T}"),
            ("bt", "biantrur", "id", f"|- ( A = B <-> ( {T} = {T} /\\ "
             "A = B ) )"),
            ("qed", "bitr4di", "f bt"),
        ],
        ab,
    ))
    out.append(thm(
        f"fc{s}lt",
        f"The argument ` A ` is less than the code {m_x} of {desc}.",
        f"A < {X}",
        [v, tn, tna, i,
         ("li", "npaircodegt", "", f"|- ( ( {T} e. NN0 /\\ {A1} ) -> "
          f"A < {CX} )"),
         ("l", "syl2anc", "ta i li"),
         ("qed", "breqtrrd", "l v")],
        A1,
    ))
    for c, ct in [(TOP, 4), (BOT, 5)]:
        w = "top" if c == TOP else "bot"
        out.append(thm(
            f"fc{s}ne{w}",
            f"The code {m_x} of {desc} is not the code ` {c} ` .",
            f"{X} =/= {c}",
            [("tg", f"fc{s}tag", "", f"|- ( {A1} -> {fv('CTag', X)} = {T} )"),
             ("ct", f"fc{w}tag", "", f"|- {fv('CTag', c)} = {ct}"),
             ("cta", "a1i", "ct", f"|- ( {A1} -> {fv('CTag', c)} = {ct} )"),
             *nesteps("ne", t, ct),
             ("nea", "a1i", "ne", f"|- ( {A1} -> {T} =/= {ct} )"),
             ("d", "3netr4d", "nea tg cta"),
             ("fi", "fveq2", "", f"|- ( {X} = {c} -> {fv('CTag', X)} = "
              f"{fv('CTag', c)} )"),
             ("f", "necon3i", "fi"),
             ("qed", "syl", "d f")],
            A1,
        ))
    tg = ("tg", f"fc{s}tag", "", f"|- ( {A1} -> {fv('CTag', X)} = {T} )")
    out.append(tagnlt(f"fc{s}tagnlt", desc, X, A1, tg, t, 8))
    out.append(taglt(f"fc{s}taglt", desc, X, A1, tg, t, 10))
    return out


def const(w, c, t, df, desc):
    """Membership, tag and argument of a constant formula code."""
    T = str(t)
    CX = code(T, "0")
    out = []
    out.append(thm(
        f"fc{w}nn",
        f"The code ` {c} ` of {desc} is a positive integer.",
        f"{c} e. NN",
        [("t", f"{t}nn0", ""), ("z", "0nn0", ""),
         ("ci", "npaircodenn", "", f"|- ( ( {T} e. NN0 /\\ 0 e. NN0 ) -> "
          f"{CX} e. NN )"),
         ("c", "mp2an", "t z ci"),
         ("d", df, "", f"|- {c} = {CX}"),
         ("qed", "eqeltri", "d c")],
    ))
    out.append(thm(
        f"fc{w}nn0",
        f"The code ` {c} ` of {desc} is a nonnegative integer.",
        f"{c} e. NN0",
        [("n", f"fc{w}nn", ""), ("qed", "nnnn0i", "n")],
    ))
    for f, ref, res, word in [("CTag", "ctagcode", T, "tag"),
                              ("CArg", "cargcode", "0", "arg")]:
        what = f"tag is {T}" if word == "tag" else "argument is 0"
        out.append(thm(
            f"fc{w}{word}",
            f"The {what} for the code ` {c} ` of {desc}.",
            f"{fv(f, c)} = {res}",
            [("d", df, "", f"|- {c} = {CX}"),
             ("dv", "fveq2i", "d", f"|- {fv(f, c)} = {fv(f, CX)}"),
             ("t", f"{t}nn0", ""), ("z", "0nn0", ""),
             ("ci", ref, "", f"|- ( ( {T} e. NN0 /\\ 0 e. NN0 ) -> "
              f"{fv(f, CX)} = {res} )"),
             ("c", "mp2an", "t z ci"),
             ("qed", "eqtri", "dv c")],
        ))
    tag = f"{fv('CTag', c)}"
    out.append(thm(
        f"fc{w}tagnlt",
        f"The tag of the code ` {c} ` of {desc} is not less than 4.",
        f"-. {tag} < 4",
        [("tg", f"fc{w}tag", "", f"|- {tag} = {T}"),
         *nltsteps("n", t, 4),
         ("b", "breq1i", "tg", f"|- ( {tag} < 4 <-> {T} < 4 )"),
         ("qed", "mtbir", "n b")],
    ))
    out.append(thm(
        f"fc{w}taglt",
        f"The tag of the code ` {c} ` of {desc} is less than 6.",
        f"{tag} < 6",
        [("tg", f"fc{w}tag", "", f"|- {tag} = {T}"),
         *ltsteps("l", t, 6),
         ("qed", "eqbrtri", "tg l")],
    ))
    return out


TOPS = const("top", TOP, 4, "df-topn0", "the true formula")
BOTS = const("bot", BOT, 5, "df-botn0", "the false formula")

fctopnebot = thm(
    "fctopnebot",
    "The codes ` T.n ` and ` F.n ` of the true and the false formula are "
    "different.",
    f"{TOP} =/= {BOT}",
    [
        ("t", "fctoptag", "", f"|- {fv('CTag', TOP)} = 4"),
        ("b", "fcbottag", "", f"|- {fv('CTag', BOT)} = 5"),
        *nesteps("ne", 4, 5),
        ("e1", "eqnetri", "t ne", f"|- {fv('CTag', TOP)} =/= 5"),
        ("e2", "neeqtrri", "e1 b", f"|- {fv('CTag', TOP)} =/= "
         f"{fv('CTag', BOT)}"),
        ("fi", "fveq2", "", f"|- ( {TOP} = {BOT} -> {fv('CTag', TOP)} = "
         f"{fv('CTag', BOT)} )"),
        ("f", "necon3i", "fi"),
        ("qed", "ax-mp", "e2 f"),
    ],
)

ALL = TOPS + BOTS + [fctopnebot]
for _s, _op, _t, _df, _desc in BIN:
    ALL += binary(_s, _op, _t, _df, _desc) + bintags(_s, _op, _t, _desc)
for _s, _op, _t, _df, _desc in UN:
    ALL += unary(_s, _op, _t, _df, _desc)
