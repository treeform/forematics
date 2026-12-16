"""Intervals of extended reals: emptiness, endpoints, subsets, unions."""
AUTHOR = "opus"
MB = "Mathlib.Order.Interval.Set.Basic"
ML = "Mathlib.Order.Interval.Set.LinearOrder"
MD = "Mathlib.Order.Interval.Set.Disjoint"

X = "RR*"
REL = {"(,)": ("<", "<"), "[,]": ("<_", "<_"), "[,)": ("<_", "<"),
       "(,]": ("<", "<_")}
DF = {"(,)": "df-ioo", "[,]": "df-icc", "[,)": "df-ico", "(,]": "df-ioc"}
NAME = {"(,)": "open", "[,]": "closed", "[,)": "left-closed right-open",
        "(,]": "left-open right-closed"}


def thm(label, lean, module, text, concl, steps, hyps=(), dv=None):
    """Packs one theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=list(hyps),
        concl=concl, steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


def dvs(*vs):
    """Returns distinct variable lines for the dummies against `vs`."""
    return [f"$d w x y z {v} $." for v in vs]


def df(name, op):
    """Returns a step stating the definition of the interval `op`."""
    r, s = REL[op]
    return (name, DF[op], "", f"|- {op} = ( x e. {X} , y e. {X} |-> "
            f"{{ z e. {X} | ( x {r} z /\\ z {s} y ) }} )")


def tr3(name, a, b, c, r1, r2, out):
    """Returns steps for transitivity ` a r1 b /\\ b r2 c -> a out c `."""
    ant = f"( {a} e. {X} /\\ {b} e. {X} /\\ {c} e. {X} )"
    f = f"|- ( {ant} -> ( ( {a} {r1} {b} /\\ {b} {r2} {c} ) -> {a} {out} {c} ) )"
    lab = {("<_", "<_"): "xrletr", ("<", "<"): "xrlttr",
           ("<_", "<"): "xrlelttr", ("<", "<_"): "xrltletr"}[(r1, r2)]
    strict = "<" if "<" in (r1, r2) else "<_"
    if out == strict:
        return [(name, lab, "", f)]
    assert out == "<_" and strict == "<"
    return [
        (name + "a", lab, "", f"|- ( {ant} -> ( ( {a} {r1} {b} /\\ "
         f"{b} {r2} {c} ) -> {a} < {c} ) )"),
        (name + "b", "xrltle", "", f"|- ( ( {a} e. {X} /\\ {c} e. {X} ) -> "
         f"( {a} < {c} -> {a} <_ {c} ) )"),
        (name + "c", "3adant2", name + "b", f"|- ( {ant} -> "
         f"( {a} < {c} -> {a} <_ {c} ) )"),
        (name, "syld", f"{name}a {name}c"),
    ]


def selfempty(label, lean, op, empty, ndm):
    """Returns ` ( A op A ) = (/) ` for a half-open interval."""
    nd = []
    if ndm:
        nd = [("s7", ndm, "", f"|- ( -. ( A e. {X} /\\ A e. {X} ) -> "
               f"( A {op} A ) = (/) )")]
    else:
        nd = [
            df("d1", op),
            ("f1", "ixxf", "d1"),
            ("f2", "fdmi", "f1"),
            ("f3", "ndmovg", "", f"|- ( ( dom {op} = ( {X} X. {X} ) /\\ "
             f"-. ( A e. {X} /\\ A e. {X} ) ) -> ( A {op} A ) = (/) )"),
            ("s7", "mpan", "f2 f3"),
        ]
    return thm(
        label, lean, MB,
        f"A {NAME[op]} interval with equal endpoints is empty.  Compare "
        f"~ iooid and ~ {empty} .",
        f"|- ( A {op} A ) = (/)",
        [
            ("s1", empty, "", f"|- ( ( A e. {X} /\\ A e. {X} ) -> "
             f"( ( A {op} A ) = (/) <-> A <_ A ) )"),
            ("s2", "anidms", "s1"),
            ("s3", "xrleid", "", f"|- ( A e. {X} -> A <_ A )"),
            ("s4", "mpbird", "s3 s2"),
            ("s5", "simpl", "", f"|- ( ( A e. {X} /\\ A e. {X} ) -> "
             f"A e. {X} )"),
            ("s6", "con3i", "s5"),
        ] + nd + [
            ("s8", "syl", "s6 s7"),
            ("qed", "pm2.61i", "s4 s8"),
        ],
        dv=None if ndm else dvs("A"),
    )


icoid = selfempty("icoid", "Ico__self", "[,)", "ico0", None)
iocid = selfempty("iocid", "Ioc__self", "(,]", "ioc0", None)


def nonempty(label, lean, op, empty, rel, neg, flip):
    """Returns ` ( ( A op B ) =/= (/) <-> A rel B ) `."""
    AB = f"( A e. {X} /\\ B e. {X} )"
    return thm(
        label, lean, MB,
        f"A {NAME[op]} interval is nonempty if and only if its endpoints are "
        f"in order.  Compare ~ {empty} and ~ ioon0 .",
        f"|- ( {AB} -> ( ( A {op} B ) =/= (/) <-> A {rel} B ) )",
        [
            ("s1", empty, "", f"|- ( {AB} -> ( ( A {op} B ) = (/) <-> "
             f"B {flip} A ) )"),
            ("s2", "notbid", "s1"),
            ("s3", neg, "", f"|- ( {AB} -> ( A {rel} B <-> "
             f"-. B {flip} A ) )"),
            ("s4", "bitr4d", "s2 s3"),
            ("s5", "df-ne", "", f"|- ( ( A {op} B ) =/= (/) <-> "
             f"-. ( A {op} B ) = (/) )"),
            ("qed", "bitrid", "s5 s4"),
        ],
    )


iccn0 = nonempty("iccn0", "nonempty__Icc", "[,]", "icc0", "<_", "xrlenlt",
                 "<")
icon0 = nonempty("icon0", "nonempty__Ico", "[,)", "ico0", "<", "xrltnle",
                 "<_")
iocn0 = nonempty("iocn0", "nonempty__Ioc", "(,]", "ioc0", "<", "xrltnle",
                 "<_")


def endpoint(label, lean, op, left, el, simp, mem):
    """Returns ` ( E e. ( A op B ) <-> A rel B ) ` for an endpoint E."""
    AB = f"( A e. {X} /\\ B e. {X} )"
    rel = REL[op][1] if left else REL[op][0]
    e = "A" if left else "B"
    conj = (f"( A e. {X} /\\ A {REL[op][0]} A /\\ A {REL[op][1]} B )" if left
            else f"( B e. {X} /\\ A {REL[op][0]} B /\\ B {REL[op][1]} B )")
    side = "lower" if left else "upper"
    return thm(
        label, lean, MB,
        f"The {side} endpoint belongs to a {NAME[op]} interval if and only "
        f"if the endpoints are in order.  Biconditional form of ~ {mem} .",
        f"|- ( {AB} -> ( {e} e. ( A {op} B ) <-> A {rel} B ) )",
        [
            ("s1", el, "", f"|- ( {AB} -> ( {e} e. ( A {op} B ) <-> "
             f"{conj} ) )"),
            ("s2", simp, "", f"|- ( {conj} -> A {rel} B )"),
            ("s3", "biimtrdi", "s1 s2"),
            ("s4", mem, "", f"|- ( ( A e. {X} /\\ B e. {X} /\\ A {rel} B ) "
             f"-> {e} e. ( A {op} B ) )"),
            ("s5", "3expia", "s4"),
            ("qed", "impbid", "s3 s5"),
        ],
    )


lbiccb = endpoint("lbiccb", "left__mem__Icc", "[,]", True, "elicc1", "simp3",
                  "lbicc2")
ubiccb = endpoint("ubiccb", "right__mem__Icc", "[,]", False, "elicc1",
                  "simp2", "ubicc2")
lbicob = endpoint("lbicob", "left__mem__Ico", "[,)", True, "elico1", "simp3",
                  "lbico1")
ubiocb = endpoint("ubiocb", "right__mem__Ioc", "(,]", False, "elioc1",
                  "simp2", "ubioc1")


ABC = f"( A e. {X} /\\ B e. {X} /\\ C e. {X} )"
EQ = "( A [,] B ) = { C }"
P1 = f"( {ABC} /\\ {EQ} )"
P2 = f"( {ABC} /\\ ( A = C /\\ B = C ) )"
icceqsn = thm(
    "icceqsn", "Icc__eq__singleton__iff", MB,
    "A closed interval is the singleton of ` C ` if and only if both "
    "endpoints equal ` C ` .  Compare ~ iccid .",
    f"|- ( {ABC} -> ( {EQ} <-> ( A = C /\\ B = C ) ) )",
    [
        ("f1", "simpr", "", f"|- ( {P1} -> {EQ} )"),
        ("aa", "simpl1", "", f"|- ( {P1} -> A e. {X} )"),
        ("bb", "simpl2", "", f"|- ( {P1} -> B e. {X} )"),
        ("cc", "simpl3", "", f"|- ( {P1} -> C e. {X} )"),
        ("f3", "snnzg", "", f"|- ( C e. {X} -> {{ C }} =/= (/) )"),
        ("f4", "syl", "cc f3"),
        ("f5", "eqnetrd", "f1 f4"),
        ("f6", "iccn0", "", f"|- ( ( A e. {X} /\\ B e. {X} ) -> "
         "( ( A [,] B ) =/= (/) <-> A <_ B ) )"),
        ("f7", "syl2anc", "aa bb f6"),
        ("f8", "mpbid", "f5 f7"),
        ("f9", "lbicc2", "", f"|- ( ( A e. {X} /\\ B e. {X} /\\ A <_ B ) "
         "-> A e. ( A [,] B ) )"),
        ("f10", "syl3anc", "aa bb f8 f9"),
        ("f11", "eleqtrd", "f10 f1"),
        ("f12", "elsni", "", "|- ( A e. { C } -> A = C )"),
        ("f13", "syl", "f11 f12"),
        ("g9", "ubicc2", "", f"|- ( ( A e. {X} /\\ B e. {X} /\\ A <_ B ) "
         "-> B e. ( A [,] B ) )"),
        ("g10", "syl3anc", "aa bb f8 g9"),
        ("g11", "eleqtrd", "g10 f1"),
        ("g12", "elsni", "", "|- ( B e. { C } -> B = C )"),
        ("g13", "syl", "g11 g12"),
        ("h1", "jca", "f13 g13"),
        ("h2", "ex", "h1"),
        ("k1", "oveq12", "", "|- ( ( A = C /\\ B = C ) -> "
         "( A [,] B ) = ( C [,] C ) )"),
        ("k2", "iccid", "", f"|- ( C e. {X} -> ( C [,] C ) = {{ C }} )"),
        ("k3", "simpr", "", f"|- ( {P2} -> ( A = C /\\ B = C ) )"),
        ("k4", "syl", "k3 k1"),
        ("k5", "simpl3", "", f"|- ( {P2} -> C e. {X} )"),
        ("k6", "syl", "k5 k2"),
        ("k7", "eqtrd", "k4 k6"),
        ("k8", "ex", "k7"),
        ("qed", "impbid", "h2 k8"),
    ],
)


def subset(label, lean, op, other):
    """Returns ` ( ( A [,] B ) C_ ( C op D ) <-> ( C R A /\\ B S D ) ) `."""
    r, s = REL[op]
    ab3 = f"( A e. {X} /\\ B e. {X} /\\ A <_ B )"
    cd = f"( C e. {X} /\\ D e. {X} )"
    ant = f"( {ab3} /\\ {cd} )"
    sub = f"( A [,] B ) C_ ( C {op} D )"
    rhs = f"( C {r} A /\\ B {s} D )"
    steps = []
    for e, mem, sel in (("A", "lbicc2", "simpld"), ("B", "ubicc2", "simprd")):
        n = e.lower()
        steps += [
            (n + "1", mem, "", f"|- ( {ab3} -> {e} e. ( A [,] B ) )"),
            (n + "2", "adantr", n + "1", f"|- ( {ant} -> "
             f"{e} e. ( A [,] B ) )"),
            (n + "3", "ssel", "", f"|- ( {sub} -> ( {e} e. ( A [,] B ) -> "
             f"{e} e. ( C {op} D ) ) )"),
            (n + "4", "com12", n + "3"),
            (n + "5", "syl", f"{n}2 {n}4"),
            df(n + "d", op),
            (n + "6", "elixx3g", n + "d", f"|- ( {e} e. ( C {op} D ) <-> "
             f"( ( C e. {X} /\\ D e. {X} /\\ {e} e. {X} ) /\\ "
             f"( C {r} {e} /\\ {e} {s} D ) ) )"),
            (n + "7", "simprbi", n + "6"),
            (n + "8", sel, n + "7"),
            (n + "9", "syl6", f"{n}5 {n}8"),
        ]
    steps += [("c1", "jcad", "a9 b9"), df("di", "[,]")]
    steps += tr3("e1", "C", "A", "w", r, "<_", r)
    steps += tr3("e2", "w", "B", "D", "<_", s, s)
    steps += [
        ("e3", "ixxss12", "ad di e1 e2"),
        ("e4", "ex", "e3"),
        ("e5", "adantl", "e4", f"|- ( {ant} -> ( {rhs} -> {sub} ) )"),
        ("qed", "impbid", "c1 e5"),
    ]
    return thm(
        label, lean, MB,
        f"A nonempty closed interval is a subset of a {NAME[op]} interval "
        f"if and only if its endpoints lie in the right relation to the "
        f"endpoints of the other.  Compare ~ {other} .",
        f"|- ( {ant} -> ( {sub} <-> {rhs} ) )",
        steps, dv=dvs("A", "B", "C", "D"),
    )


iccssiccb = subset("iccssiccb", "Icc__subset__Icc__iff", "[,]", "iccss2")
iccssioob = subset("iccssioob", "Icc__subset__Ioo__iff", "(,)", "iccssioo")
iccssicob = subset("iccssicob", "Icc__subset__Ico__iff", "[,)", "iccssico")
iccssiocb = subset("iccssiocb", "Icc__subset__Ioc__iff", "(,]", "iccssioo")


def inter(label, lean, op):
    """Returns the intersection of two intervals of the same kind."""
    r, s = REL[op]
    mx = {"<_": "xrmaxle", "<": "xrmaxlt"}[r]
    mn = {"<_": "xrlemin", "<": "xrltmin"}[s]
    M1 = "if ( A <_ C , C , A )"
    M2 = "if ( B <_ D , B , D )"
    return thm(
        label, lean, ML,
        f"The intersection of two {NAME[op]} intervals is the "
        f"{NAME[op]} interval from the larger lower endpoint to the smaller "
        "upper endpoint.  Compare ~ iooin and ~ iccin .",
        f"|- ( ( ( A e. {X} /\\ B e. {X} ) /\\ ( C e. {X} /\\ D e. {X} ) ) "
        f"-> ( ( A {op} B ) i^i ( C {op} D ) ) = ( {M1} {op} {M2} ) )",
        [
            df("d1", op),
            ("h2", mx, "", f"|- ( ( A e. {X} /\\ C e. {X} /\\ z e. {X} ) -> "
             f"( {M1} {r} z <-> ( A {r} z /\\ C {r} z ) ) )"),
            ("h3", mn, "", f"|- ( ( z e. {X} /\\ B e. {X} /\\ D e. {X} ) -> "
             f"( z {s} {M2} <-> ( z {s} B /\\ z {s} D ) ) )"),
            ("qed", "ixxin", "d1 h2 h3"),
        ],
        dv=dvs("A", "B", "C", "D"),
    )


icoin = inter("icoin", "Ico__inter__Ico", "[,)")
iocin = inter("iocin", "Ioc__inter__Ioc", "(,]")


IA = f"( ( ( A e. {X} /\\ B e. {X} ) /\\ ( C e. {X} /\\ D e. {X} ) ) /\\ " \
     "B <_ C )"
iocdisj = thm(
    "iocdisj", "Ioc__disjoint__Ioc__of__le", MD,
    "Left-open right-closed intervals are disjoint when the first ends "
    "before the second starts.  Compare ~ ioodisj and ~ icodisj .",
    f"|- ( {IA} -> ( ( A (,] B ) i^i ( C (,] D ) ) = (/) )",
    [
        df("d1", "(,]"),
        ("t1", "xrltnle", "", f"|- ( ( B e. {X} /\\ w e. {X} ) -> "
         "( B < w <-> -. w <_ B ) )"),
        ("t2", "ixxdisj", "d1 d1 t1", f"|- ( ( A e. {X} /\\ B e. {X} /\\ "
         f"D e. {X} ) -> ( ( A (,] B ) i^i ( B (,] D ) ) = (/) )"),
        ("t3", "xrlelttr", "", f"|- ( ( B e. {X} /\\ C e. {X} /\\ "
         f"w e. {X} ) -> ( ( B <_ C /\\ C < w ) -> B < w ) )"),
        ("t4", "ixxss1", "d1 d1 t3", f"|- ( ( B e. {X} /\\ B <_ C ) -> "
         "( C (,] D ) C_ ( B (,] D ) )"),
        ("aa", "simplll", "", f"|- ( {IA} -> A e. {X} )"),
        ("bb", "simpllr", "", f"|- ( {IA} -> B e. {X} )"),
        ("dd", "simplrr", "", f"|- ( {IA} -> D e. {X} )"),
        ("le", "simpr", "", f"|- ( {IA} -> B <_ C )"),
        ("t5", "syl2anc", "bb le t4"),
        ("t6", "sslin", "", "|- ( ( C (,] D ) C_ ( B (,] D ) -> "
         "( ( A (,] B ) i^i ( C (,] D ) ) C_ "
         "( ( A (,] B ) i^i ( B (,] D ) ) )"),
        ("t7", "syl", "t5 t6"),
        ("t8", "syl3anc", "aa bb dd t2"),
        ("t9", "sseqtrd", "t7 t8"),
        ("t10", "ss0", "", "|- ( ( ( A (,] B ) i^i ( C (,] D ) ) C_ (/) -> "
         "( ( A (,] B ) i^i ( C (,] D ) ) = (/) )"),
        ("qed", "syl", "t9 t10"),
    ],
    dv=dvs("A", "B", "C", "D"),
)


def union(label, lean, o, p, q, w, x):
    """Returns ` ( ( A o B ) u. ( B p C ) ) = ( A q C ) ` via ~ ixxun ."""
    r, s = REL[o]
    t, u = REL[p]
    assert REL[q] == (r, u)
    neg = {("<_", "<"): "xrlenlt", ("<", "<_"): "xrltnle"}[(t, s)]
    steps = [
        df("d1", o), df("d2", p),
        ("d3", neg, "", f"|- ( ( B e. {X} /\\ w e. {X} ) -> "
         f"( B {t} w <-> -. w {s} B ) )"),
        df("d4", q),
    ]
    steps += tr3("h5", "w", "B", "C", s, x, u)
    steps += tr3("h6", "A", "B", "w", w, t, r)
    steps += [("qed", "ixxun", "d1 d2 d3 d4 h5 h6")]
    return thm(
        label, lean, ML,
        f"The union of a {NAME[o]} interval and an adjacent {NAME[p]} "
        f"interval is a {NAME[q]} interval.  Compare ~ icoun .",
        f"|- ( ( {ABC} /\\ ( A {w} B /\\ B {x} C ) ) -> "
        f"( ( A {o} B ) u. ( B {p} C ) ) = ( A {q} C ) )",
        steps, dv=dvs("A", "B", "C"),
    )


iocun = union("iocun", "Ioc__union__Ioc__eq__Ioc", "(,]", "(,]", "(,]",
              "<_", "<_")
icounicc = union("icounicc", "Ico__union__Icc__eq__Icc", "[,)", "[,]", "[,]",
                 "<_", "<_")
iccunioc = union("iccunioc", "Icc__union__Ioc__eq__Icc", "[,]", "(,]", "[,]",
                 "<_", "<_")
ioounicc = union("ioounicc", "Ioo__union__Icc__eq__Ioc", "(,)", "[,]", "(,]",
                 "<", "<_")
iccunioo = union("iccunioo", "Icc__union__Ioo__eq__Ico", "[,]", "(,)", "[,)",
                 "<_", "<")
iocunioo = union("iocunioo", "Ioc__union__Ioo__eq__Ioo", "(,]", "(,)", "(,)",
                 "<_", "<")


ALL = [
    icoid, iocid, iccn0, icon0, iocn0, lbiccb, ubiccb, lbicob, ubiocb,
    icceqsn, iccssiccb, iccssioob, iccssicob, iccssiocb, icoin, iocin,
    iocdisj, iocun, icounicc, iccunioc, ioounicc, iccunioo, iocunioo,
]
