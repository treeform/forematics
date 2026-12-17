"""The six constructors of codes of terms: ` BVar ` , ` FVar ` , ` 0n ` ,
` 1n ` , ` +n ` and ` .n ` .  Values, closure, tags, arguments and parts,
injectivity, bounds and distinctness."""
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


def fv(f, a):
    """Returns the function value ` ( f ` a ) ` ."""
    return f"( {f} ` {a} )"


def ov(a, o, b):
    """Returns the operation value ` ( a o b ) ` ."""
    return f"( {a} {o} {b} )"


def thm(label, text, concl, steps, ante=None, dv=()):
    """Packs one theorem, closed when ` ante ` is given."""
    full = f"|- ( {ante} -> {concl} )" if ante else f"|- {concl}"
    return dict(
        label=label, lean=None, module=MOD, text=text, hyps=[],
        concl=full, steps=steps, dvlines=list(dv),
    )


def ante_of(vs):
    """Returns the antecedent for a list of variables."""
    if len(vs) == 1:
        return f"{vs[0]} e. NN0"
    if len(vs) == 2:
        return nn(*vs)
    return "( " + " /\\ ".join(f"{v} e. NN0" for v in vs) + " )"


def get(name, vs, v):
    """A step proving ` v e. NN0 ` from the antecedent of ` vs ` ."""
    ante = ante_of(vs)
    f = f"|- ( {ante} -> {v} e. NN0 )"
    if len(vs) == 1:
        return (name, "id", "", f)
    if len(vs) == 2:
        return (name, ["simpl", "simpr"][vs.index(v)], "", f)
    return (name, ["simp1", "simp2", "simp3"][vs.index(v)], "", f)


def numne(name, a, b):
    """Steps proving ` a =/= b ` for distinct numerals up to 5."""
    lo, hi = min(a, b), max(a, b)
    lt = "0lt1" if (lo, hi) == (0, 1) else (
        f"{hi}pos" if lo == 0 else f"{lo}lt{hi}")
    steps = [
        (f"{name}l", lt, ""),
        (f"{name}r", f"{lo}re", ""),
    ]
    if a < b:
        steps.append((name, "ltneii", f"{name}r {name}l"))
    else:
        steps.append((f"{name}n", "ltneii", f"{name}r {name}l"))
        steps.append((name, "necomi", f"{name}n"))
    return steps


# Constructors of one argument: name, tag, definition, label stem, word.
UNARY = [
    ("BVar", "0", "df-bvar", "tcbvar", "bound variable"),
    ("FVar", "1", "df-fvar", "tcfvar", "free variable"),
]
# Constructors of two arguments: operation, tag, definition, stem, word.
BINARY = [
    ("+n", "4", "df-pln", "tcpln", "sum"),
    (".n", "5", "df-mun", "tcmun", "product"),
]
# Constants: name, tag, definition, stem, word.
CONST = [
    ("0n", "2", "df-zeron", "tczero", "zero"),
    ("1n", "3", "df-onen", "tcone", "one"),
]


def esc(s):
    """Escapes a backtick inside math for a comment."""
    return s.replace(" ` ", " `` ")


def unary(f, t, df, st, word):
    """The theorems about a constructor ` f ` of one argument."""
    fa = fv(f, "A")
    ca = code(t, "A")
    m = f"` {esc(fa)} `"
    out = []
    out.append(thm(
        f"{st}val",
        f"Value of the code ` {f} ` of a {word} of ~ {df} .",
        f"{fa} = {ca}",
        [
            ("e1", "oveq2", "", f"|- ( x = A -> {P(t, 'x')} = {P(t, 'A')} )"),
            ("e2", "oveq1d", "e1", f"|- ( x = A -> {code(t, 'x')} = {ca} )"),
            ("df", df, "", f"|- {f} = ( x e. NN0 |-> {code(t, 'x')} )"),
            ("ex", "ovex", "", f"|- {ca} e. _V"),
            ("qed", "fvmpt", "e2 df ex"),
        ],
        "A e. NN0", ["$d x A $."],
    ))
    base = [
        ("v", f"{st}val", "", f"|- ( A e. NN0 -> {fa} = {ca} )"),
        ("z0", f"{t}nn0", ""),
        ("z", "a1i", "z0", f"|- ( A e. NN0 -> {t} e. NN0 )"),
        ("a", "id", "", "|- ( A e. NN0 -> A e. NN0 )"),
    ]
    out.append(thm(
        f"{st}nn",
        f"The code {m} of a {word} is a positive integer.",
        f"{fa} e. NN",
        base + [
            ("ni", "npaircodenn", "", f"|- ( {nn(t, 'A')} -> {ca} e. NN )"),
            ("n", "syl2anc", "z a ni"),
            ("qed", "eqeltrd", "v n"),
        ],
        "A e. NN0",
    ))
    out.append(thm(
        f"{st}cl",
        f"The code {m} of a {word} is a nonnegative integer.",
        f"{fa} e. NN0",
        [
            ("n", f"{st}nn", "", f"|- ( A e. NN0 -> {fa} e. NN )"),
            ("i", "nnnn0", "", f"|- ( {fa} e. NN -> {fa} e. NN0 )"),
            ("qed", "syl", "n i"),
        ],
        "A e. NN0",
    ))
    for kind, acc, ref, res in [
        ("tag", "CTag", "ctagcode", t),
        ("arg", "CArg", "cargcode", "A"),
    ]:
        what = "tag" if kind == "tag" else "argument"
        out.append(thm(
            f"{st}{kind}",
            f"The {what} of the code {m} of a {word}.",
            f"{fv(acc, fa)} = {res}",
            base + [
                ("f", "fveq2d", "v", f"|- ( A e. NN0 -> {fv(acc, fa)} = "
                 f"{fv(acc, ca)} )"),
                ("ci", ref, "", f"|- ( {nn(t, 'A')} -> {fv(acc, ca)} = "
                 f"{res} )"),
                ("c", "syl2anc", "z a ci"),
                ("qed", "eqtrd", "f c"),
            ],
            "A e. NN0",
        ))
    fb = fv(f, "B")
    cb = code(t, "B")
    AB = nn("A", "B")
    out.append(thm(
        f"{st}eq",
        f"Equality of codes of {word}s: ` {f} ` is one-to-one.",
        f"( {fa} = {fb} <-> A = B )",
        [
            ("a", "simpl", "", f"|- ( {AB} -> A e. NN0 )"),
            ("b", "simpr", "", f"|- ( {AB} -> B e. NN0 )"),
            ("vai", f"{st}val", "", f"|- ( A e. NN0 -> {fa} = {ca} )"),
            ("va", "syl", "a vai"),
            ("vbi", f"{st}val", "", f"|- ( B e. NN0 -> {fb} = {cb} )"),
            ("vb", "syl", "b vbi"),
            ("e", "eqeq12d", "va vb"),
            ("z0", f"{t}nn0", ""),
            ("z", "a1i", "z0", f"|- ( {AB} -> {t} e. NN0 )"),
            ("j1", "jca", "z a"),
            ("j2", "jca", "z b"),
            ("j", "jca", "j1 j2"),
            ("ci", "npaircodeeq", "", f"|- ( ( {nn(t, 'A')} /\\ "
             f"{nn(t, 'B')} ) -> ( {ca} = {cb} <-> ( {t} = {t} /\\ "
             "A = B ) ) )"),
            ("c", "syl", "j ci"),
            ("q", "eqid", "", f"|- {t} = {t}"),
            ("bt", "biantrur", "q", f"|- ( A = B <-> ( {t} = {t} /\\ "
             "A = B ) )"),
            ("d", "bitr4di", "c bt"),
            ("qed", "bitrd", "e d"),
        ],
        AB,
    ))
    out.append(thm(
        f"{st}gt",
        f"A nonnegative integer is less than the code {m} of the {word} "
        "it numbers.",
        f"A < {fa}",
        base + [
            ("li", "npaircodegt", "", f"|- ( {nn(t, 'A')} -> A < {ca} )"),
            ("l", "syl2anc", "z a li"),
            ("qed", "breqtrrd", "l v"),
        ],
        "A e. NN0",
    ))
    xn = "x e. NN0"
    out.append(thm(
        f"{st}f",
        f"The code ` {f} ` of a {word} maps nonnegative integers to "
        "nonnegative integers.",
        f"{f} : NN0 --> NN0",
        [
            ("df", df, "", f"|- {f} = ( x e. NN0 |-> {code(t, 'x')} )"),
            ("z0", f"{t}nn0", ""),
            ("z", "a1i", "z0", f"|- ( {xn} -> {t} e. NN0 )"),
            ("i", "id", "", f"|- ( {xn} -> {xn} )"),
            ("pi", "npaircl", "", f"|- ( {nn(t, 'x')} -> {P(t, 'x')} "
             "e. NN0 )"),
            ("p", "syl2anc", "z i pi"),
            ("si", "peano2nn0", "", f"|- ( {P(t, 'x')} e. NN0 -> "
             f"{code(t, 'x')} e. NN0 )"),
            ("s", "syl", "p si"),
            ("qed", "fmpti", "df s"),
        ],
    ))
    fx, fy = fv(f, "x"), fv(f, "y")
    out.append(thm(
        f"{st}f1",
        f"The code ` {f} ` of a {word} is a one-to-one function from the "
        "nonnegative integers to the nonnegative integers.",
        f"{f} : NN0 -1-1-> NN0",
        [
            ("f", f"{st}f", ""),
            ("e", f"{st}eq", "", f"|- ( {nn('x', 'y')} -> ( {fx} = {fy} "
             "<-> x = y ) )"),
            ("i", "biimpd", "e"),
            ("r", "rgen2", "i", f"|- A. x e. NN0 A. y e. NN0 ( {fx} = {fy} "
             "-> x = y )"),
            ("d", "dff13", "", f"|- ( {f} : NN0 -1-1-> NN0 <-> ( {f} : NN0 "
             f"--> NN0 /\\ A. x e. NN0 A. y e. NN0 ( {fx} = {fy} -> "
             "x = y ) ) )"),
            ("qed", "mpbir2an", "f r d"),
        ],
        None, ["$d x y $."],
    ))
    return out


def binary(o, t, df, st, word):
    """The theorems about a constructor ` o ` of two arguments."""
    ab = ov("A", o, "B")
    pab = P("A", "B")
    cab = code(t, pab)
    AB = nn("A", "B")
    m = f"` {ab} `"
    out = []
    xy = "( x = A /\\ y = B )"
    out.append(thm(
        f"{st}val",
        f"Value of the code ` {o} ` of a {word} of ~ {df} .",
        f"{ab} = {cab}",
        [
            ("e1", "simpl", "", f"|- ( {xy} -> x = A )"),
            ("e2", "simpr", "", f"|- ( {xy} -> y = B )"),
            ("e3", "oveq12d", "e1 e2", f"|- ( {xy} -> {P('x', 'y')} = "
             f"{pab} )"),
            ("e4", "oveq2d", "e3", f"|- ( {xy} -> {P(t, P('x', 'y'))} = "
             f"{P(t, pab)} )"),
            ("e5", "oveq1d", "e4", f"|- ( {xy} -> {code(t, P('x', 'y'))} = "
             f"{cab} )"),
            ("df", df, "", f"|- {o} = ( x e. NN0 , y e. NN0 |-> "
             f"{code(t, P('x', 'y'))} )"),
            ("ex", "ovex", "", f"|- {cab} e. _V"),
            ("qed", "ovmpoa", "e5 df ex"),
        ],
        AB, ["$d x y A $.", "$d x y B $."],
    ))
    base = [
        ("v", f"{st}val", "", f"|- ( {AB} -> {ab} = {cab} )"),
        ("z0", f"{t}nn0", ""),
        ("z", "a1i", "z0", f"|- ( {AB} -> {t} e. NN0 )"),
        ("a", "simpl", "", f"|- ( {AB} -> A e. NN0 )"),
        ("b", "simpr", "", f"|- ( {AB} -> B e. NN0 )"),
        ("p", "npaircl", "", f"|- ( {AB} -> {pab} e. NN0 )"),
    ]
    out.append(thm(
        f"{st}nn",
        f"The code {m} of a {word} is a positive integer.",
        f"{ab} e. NN",
        base + [
            ("ni", "npaircodenn", "", f"|- ( {nn(t, pab)} -> {cab} e. NN )"),
            ("n", "syl2anc", "z p ni"),
            ("qed", "eqeltrd", "v n"),
        ],
        AB,
    ))
    out.append(thm(
        f"{st}cl",
        f"The code {m} of a {word} is a nonnegative integer.",
        f"{ab} e. NN0",
        [
            ("n", f"{st}nn", "", f"|- ( {AB} -> {ab} e. NN )"),
            ("i", "nnnn0", "", f"|- ( {ab} e. NN -> {ab} e. NN0 )"),
            ("qed", "syl", "n i"),
        ],
        AB,
    ))
    out.append(thm(
        f"{st}tag",
        f"The tag of the code {m} of a {word}.",
        f"{fv('CTag', ab)} = {t}",
        base + [
            ("f", "fveq2d", "v", f"|- ( {AB} -> {fv('CTag', ab)} = "
             f"{fv('CTag', cab)} )"),
            ("ci", "ctagcode", "", f"|- ( {nn(t, pab)} -> "
             f"{fv('CTag', cab)} = {t} )"),
            ("c", "syl2anc", "z p ci"),
            ("qed", "eqtrd", "f c"),
        ],
        AB,
    ))
    for kind, acc, ref, res, what in [
        ("fst", "CFst", "cfstcode", "A", "first"),
        ("snd", "CSnd", "csndcode", "B", "second"),
    ]:
        out.append(thm(
            f"{st}{kind}",
            f"The {what} part of the code {m} of a {word}.",
            f"{fv(acc, ab)} = {res}",
            base + [
                ("f", "fveq2d", "v", f"|- ( {AB} -> {fv(acc, ab)} = "
                 f"{fv(acc, cab)} )"),
                ("ci", ref, "", f"|- ( ( {t} e. NN0 /\\ A e. NN0 /\\ "
                 f"B e. NN0 ) -> {fv(acc, cab)} = {res} )"),
                ("c", "syl3anc", "z a b ci"),
                ("qed", "eqtrd", "f c"),
            ],
            AB,
        ))
    cd = ov("C", o, "D")
    pcd = P("C", "D")
    ccd = code(t, pcd)
    CD = nn("C", "D")
    AC = f"( {AB} /\\ {CD} )"
    out.append(thm(
        f"{st}eq",
        f"Equality of codes of {word}s: ` {o} ` is one-to-one in both "
        "arguments together.",
        f"( {ab} = {cd} <-> ( A = C /\\ B = D ) )",
        [
            ("l", "simpl", "", f"|- ( {AC} -> {AB} )"),
            ("r", "simpr", "", f"|- ( {AC} -> {CD} )"),
            ("vli", f"{st}val", "", f"|- ( {AB} -> {ab} = {cab} )"),
            ("vl", "syl", "l vli"),
            ("vri", f"{st}val", "", f"|- ( {CD} -> {cd} = {ccd} )"),
            ("vr", "syl", "r vri"),
            ("e", "eqeq12d", "vl vr"),
            ("z0", f"{t}nn0", ""),
            ("z", "a1i", "z0", f"|- ( {AC} -> {t} e. NN0 )"),
            ("jl", "jca", "z l"),
            ("jr", "jca", "z r"),
            ("j", "jca", "jl jr"),
            ("ci", "npairnesteq", "", f"|- ( ( ( {t} e. NN0 /\\ {AB} ) /\\ "
             f"( {t} e. NN0 /\\ {CD} ) ) -> ( {cab} = {ccd} <-> ( {t} = {t} "
             "/\\ ( A = C /\\ B = D ) ) ) )"),
            ("c", "syl", "j ci"),
            ("q", "eqid", "", f"|- {t} = {t}"),
            ("bt", "biantrur", "q", f"|- ( ( A = C /\\ B = D ) <-> ( {t} = "
             f"{t} /\\ ( A = C /\\ B = D ) ) )"),
            ("d", "bitr4di", "c bt"),
            ("qed", "bitrd", "e d"),
        ],
        AC,
    ))
    for kind, ref, small, what in [
        ("gt1", "npairnestgt1", "A", "first"),
        ("gt2", "npairnestgt2", "B", "second"),
    ]:
        out.append(thm(
            f"{st}{kind}",
            f"The {what} argument of the code {m} of a {word} is less than "
            "the code.",
            f"{small} < {ab}",
            [
                ("v", f"{st}val", "", f"|- ( {AB} -> {ab} = {cab} )"),
                ("z0", f"{t}nn0", ""),
                ("z", "a1i", "z0", f"|- ( {AB} -> {t} e. NN0 )"),
                ("i", "id", "", f"|- ( {AB} -> {AB} )"),
                ("j", "jca", "z i"),
                ("li", ref, "", f"|- ( ( {t} e. NN0 /\\ {AB} ) -> {small} < "
                 f"{cab} )"),
                ("l", "syl", "j li"),
                ("qed", "breqtrrd", "l v"),
            ],
            AB,
        ))
    return out


def const(c, t, df, st, word):
    """The theorems about a constant code ` c ` ."""
    cc = code(t, "0")
    out = []
    out.append(thm(
        f"{st}nn",
        f"The code ` {c} ` of the constant {word} is a positive integer.",
        f"{c} e. NN",
        [
            ("d", df, ""),
            ("t", f"{t}nn0", ""),
            ("a", "0nn0", ""),
            ("ni", "npaircodenn", "", f"|- ( {nn(t, '0')} -> {cc} e. NN )"),
            ("n", "mp2an", "t a ni"),
            ("qed", "eqeltri", "d n"),
        ],
    ))
    out.append(thm(
        f"{st}nn0",
        f"The code ` {c} ` of the constant {word} is a nonnegative integer.",
        f"{c} e. NN0",
        [
            ("n", f"{st}nn", ""),
            ("i", "nnnn0", "", f"|- ( {c} e. NN -> {c} e. NN0 )"),
            ("qed", "ax-mp", "n i"),
        ],
    ))
    for kind, acc, ref, res in [
        ("tag", "CTag", "ctagcode", t),
        ("arg", "CArg", "cargcode", "0"),
    ]:
        what = "tag" if kind == "tag" else "argument"
        out.append(thm(
            f"{st}{kind}",
            f"The {what} of the code ` {c} ` of the constant {word}.",
            f"{fv(acc, c)} = {res}",
            [
                ("d", df, ""),
                ("f", "fveq2i", "d", f"|- {fv(acc, c)} = {fv(acc, cc)}"),
                ("t", f"{t}nn0", ""),
                ("a", "0nn0", ""),
                ("ci", ref, "", f"|- ( {nn(t, '0')} -> {fv(acc, cc)} = "
                 f"{res} )"),
                ("c", "mp2an", "t a ci"),
                ("qed", "eqtri", "f c"),
            ],
        ))
    return out


TA = nn("T", "A")
UC = nn("U", "C")
CTA = code("T", "A")
CUC = code("U", "C")
tccodene = thm(
    "tccodene",
    "Codes with different tags are different.  Lemma for the distinctness "
    "of the constructors of codes of terms.",
    f"( T =/= U -> {CTA} =/= {CUC} )",
    [
        ("e", "npaircodeeq", "", f"|- ( ( {TA} /\\ {UC} ) -> ( {CTA} = "
         f"{CUC} <-> ( T = U /\\ A = C ) ) )"),
        ("i", "biimpd", "e"),
        ("s", "simpl", "", "|- ( ( T = U /\\ A = C ) -> T = U )"),
        ("j", "syl6", "i s"),
        ("qed", "necon3d", "j"),
    ],
    f"( {TA} /\\ {UC} )",
)


def side(p, kind, vs, args):
    """Steps for one side of a distinctness: its value as a code, tag, arg."""
    ante = ante_of(vs)
    steps = []
    if kind in ("BVar", "FVar"):
        t = "0" if kind == "BVar" else "1"
        st = "tcbvar" if kind == "BVar" else "tcfvar"
        v = args[0]
        expr = fv(kind, v)
        arg = v
        steps.append(get(f"{p}a", vs, v))
        steps.append((f"{p}vi", f"{st}val", "", f"|- ( {v} e. NN0 -> {expr} "
                      f"= {code(t, v)} )"))
        steps.append((f"{p}v", "syl", f"{p}a {p}vi"))
    elif kind in ("+n", ".n"):
        t = "4" if kind == "+n" else "5"
        st = "tcpln" if kind == "+n" else "tcmun"
        a, b = args
        expr = ov(a, kind, b)
        arg = P(a, b)
        steps.append(get(f"{p}x", vs, a))
        steps.append(get(f"{p}y", vs, b))
        steps.append((f"{p}vi", f"{st}val", "", f"|- ( {nn(a, b)} -> {expr} "
                      f"= {code(t, arg)} )"))
        steps.append((f"{p}v", "syl2anc", f"{p}x {p}y {p}vi"))
        steps.append((f"{p}ai", "npaircl", "", f"|- ( {nn(a, b)} -> {arg} "
                      "e. NN0 )"))
        steps.append((f"{p}a", "syl2anc", f"{p}x {p}y {p}ai"))
    else:
        t = "2" if kind == "0n" else "3"
        df = "df-zeron" if kind == "0n" else "df-onen"
        expr = kind
        arg = "0"
        steps.append((f"{p}d", df, ""))
        steps.append((f"{p}v", "a1i", f"{p}d", f"|- ( {ante} -> {kind} = "
                      f"{code(t, '0')} )"))
        steps.append((f"{p}a0", "0nn0", ""))
        steps.append((f"{p}a", "a1i", f"{p}a0", f"|- ( {ante} -> 0 e. NN0 )"))
    steps.append((f"{p}t0", f"{t}nn0", ""))
    steps.append((f"{p}t", "a1i", f"{p}t0", f"|- ( {ante} -> {t} e. NN0 )"))
    return steps, expr, t, arg


def distinct(label, text, vs, left, right):
    """A code built by one constructor differs from one built by another."""
    ante = ante_of(vs)
    ls, le, lt, la = side("l", left[0], vs, left[1:])
    rs, re, rt, ra = side("r", right[0], vs, right[1:])
    cl, cr = code(lt, la), code(rt, ra)
    return thm(
        label, text, f"{le} =/= {re}",
        ls + rs + [
            ("j1", "jca", "lt la"),
            ("j2", "jca", "rt ra"),
            ("j", "jca", "j1 j2"),
            ("hi", "tccodene", "", f"|- ( ( {nn(lt, la)} /\\ {nn(rt, ra)} ) "
             f"-> ( {lt} =/= {rt} -> {cl} =/= {cr} ) )"),
            ("h", "syl", "j hi"),
        ] + numne("ne", int(lt), int(rt)) + [
            ("na", "a1i", "ne", f"|- ( {ante} -> {lt} =/= {rt} )"),
            ("c", "mpd", "na h"),
            ("b", "neeq12d", "lv rv"),
            ("qed", "mpbird", "c b"),
        ],
        ante,
    )


C20 = code("2", "0")
C30 = code("3", "0")
tczerone1 = thm(
    "tczerone1",
    "The codes ` 0n ` and ` 1n ` of the constants zero and one are "
    "different.",
    "0n =/= 1n",
    [
        ("hi", "tccodene", "", f"|- ( ( {nn('2', '0')} /\\ {nn('3', '0')} ) "
         f"-> ( 2 =/= 3 -> {C20} =/= {C30} ) )"),
        ("n2", "2nn0", ""),
        ("n0", "0nn0", ""),
        ("n3", "3nn0", ""),
        ("p1", "pm3.2i", "n2 n0"),
        ("p2", "pm3.2i", "n3 n0"),
        ("p", "pm3.2i", "p1 p2"),
        ("h", "ax-mp", "p hi"),
    ] + numne("ne", 2, 3) + [
        ("c", "ax-mp", "ne h"),
        ("d0", "df-zeron", ""),
        ("d1", "df-onen", ""),
        ("b", "neeq12i", "d0 d1"),
        ("qed", "mpbir", "c b"),
    ],
)

UNTHMS = [x for u in UNARY for x in unary(*u)]
BINTHMS = [x for b in BINARY for x in binary(*b)]
CONSTHMS = [x for c in CONST for x in const(*c)]

DESC = {
    "BVar": ("` ( BVar `` A ) `", "a bound variable"),
    "FVar": ("` ( FVar `` A ) `", "a free variable"),
    "+n": ("` ( A +n B ) `", "a sum"),
    ".n": ("` ( A .n B ) `", "a product"),
    "0n": ("` 0n `", "zero"),
    "1n": ("` 1n `", "one"),
}


def dtext(a, b):
    """Describes a distinctness theorem of two constructors."""
    return (f"The code {DESC[a][0]} of {DESC[a][1]} differs from the code "
            f"{DESC[b][0]} of {DESC[b][1]}.")


def dtextk(a):
    """Describes a distinctness theorem against ` ( BVar ` K ) ` ."""
    return (f"The code {DESC[a][0]} of {DESC[a][1]} is not the code "
            "` ( BVar `` K ) ` of a bound variable.")


ONE = ["A"]
TWO = ["A", "B"]
DIST = [
    distinct("tcbvarne0", dtext("BVar", "0n"), ONE, ("BVar", "A"), ("0n",)),
    distinct("tcbvarne1", dtext("BVar", "1n"), ONE, ("BVar", "A"), ("1n",)),
    distinct("tcfvarne0", dtext("FVar", "0n"), ONE, ("FVar", "A"), ("0n",)),
    distinct("tcfvarne1", dtext("FVar", "1n"), ONE, ("FVar", "A"), ("1n",)),
    distinct("tcplnne0", dtext("+n", "0n"), TWO, ("+n", "A", "B"), ("0n",)),
    distinct("tcplnne1", dtext("+n", "1n"), TWO, ("+n", "A", "B"), ("1n",)),
    distinct("tcmunne0", dtext(".n", "0n"), TWO, (".n", "A", "B"), ("0n",)),
    distinct("tcmunne1", dtext(".n", "1n"), TWO, (".n", "A", "B"), ("1n",)),
    tczerone1,
    distinct("tcbvarnefvar", dtext("BVar", "FVar").replace(
        "` ( FVar `` A ) `", "` ( FVar `` B ) `"), TWO, ("BVar", "A"),
        ("FVar", "B")),
    distinct("tcplnnebvar", dtextk("+n"), ["A", "B", "K"], ("+n", "A", "B"),
             ("BVar", "K")),
    distinct("tcmunnebvar", dtextk(".n"), ["A", "B", "K"], (".n", "A", "B"),
             ("BVar", "K")),
    distinct("tcfvarnebvar", dtextk("FVar"), ["A", "K"], ("FVar", "A"),
             ("BVar", "K")),
    distinct("tczeronebvar", dtextk("0n"), ["K"], ("0n",), ("BVar", "K")),
    distinct("tconenebvar", dtextk("1n"), ["K"], ("1n",), ("BVar", "K")),
]

ALL = UNTHMS + BINTHMS + CONSTHMS + [tccodene] + DIST
