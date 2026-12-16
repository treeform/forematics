"""Intervals of extended reals: unions overlapping at a point, subset and
disjointness criteria, removing an endpoint, complements of rays."""
AUTHOR = "opus"
MB = "Mathlib.Order.Interval.Set.Basic"
ML = "Mathlib.Order.Interval.Set.LinearOrder"
MD = "Mathlib.Order.Interval.Set.Disjoint"

X = "RR*"
REL = {"(,)": ("<", "<"), "[,]": ("<_", "<_"), "[,)": ("<_", "<"),
       "(,]": ("<", "<_")}
DF = {"(,)": "df-ioo", "[,]": "df-icc", "[,)": "df-ico", "(,]": "df-ioc"}
EL = {"(,)": "elioo1", "[,]": "elicc1", "[,)": "elico1", "(,]": "elioc1"}
EMPTY = {"(,)": "ioo0", "[,]": "icc0", "[,)": "ico0", "(,]": "ioc0"}
SSXR = {"(,)": "ioossxr", "[,]": "iccssxr", "[,)": "icossxr",
        "(,]": "iocssxr"}
NAME = {"(,)": "open", "[,]": "closed", "[,)": "left-closed right-open",
        "(,]": "left-open right-closed"}
AB = f"( A e. {X} /\\ B e. {X} )"
ABC = f"( A e. {X} /\\ B e. {X} /\\ C e. {X} )"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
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


U1 = f"( {ABC} /\\ ( A <_ B /\\ B < C ) )"
iccunico = thm(
    "iccunico", "Icc__union__Ico__eq__Ico", ML,
    "The union of a closed interval and a left-closed right-open interval "
    "starting at its upper endpoint is a left-closed right-open interval.  "
    "Compare ~ iccunioo and ~ icoun .",
    f"|- ( {U1} -> ( ( A [,] B ) u. ( B [,) C ) ) = ( A [,) C ) )",
    [
        ("a", "simpl1", "", f"|- ( {U1} -> A e. {X} )"),
        ("b", "simpl2", "", f"|- ( {U1} -> B e. {X} )"),
        ("c", "simpl3", "", f"|- ( {U1} -> C e. {X} )"),
        ("ab", "simprl", "", f"|- ( {U1} -> A <_ B )"),
        ("bc", "simprr", "", f"|- ( {U1} -> B < C )"),
        ("s1", "snunico", "", f"|- ( ( A e. {X} /\\ B e. {X} /\\ A <_ B ) "
         "-> ( ( A [,) B ) u. { B } ) = ( A [,] B ) )"),
        ("s2", "syl3anc", "a b ab s1"),
        ("s3", "uneq1d", "s2", f"|- ( {U1} -> ( ( ( A [,) B ) u. {{ B }} ) "
         "u. ( B [,) C ) ) = ( ( A [,] B ) u. ( B [,) C ) ) )"),
        ("s4", "unass", "", "|- ( ( ( A [,) B ) u. { B } ) u. ( B [,) C ) ) "
         "= ( ( A [,) B ) u. ( { B } u. ( B [,) C ) ) )"),
        ("s5", "lbico1", "", f"|- ( ( B e. {X} /\\ C e. {X} /\\ B < C ) -> "
         "B e. ( B [,) C ) )"),
        ("s6", "syl3anc", "b c bc s5"),
        ("s7", "snssd", "s6"),
        ("s8", "ssequn1", "", "|- ( { B } C_ ( B [,) C ) <-> "
         "( { B } u. ( B [,) C ) ) = ( B [,) C ) )"),
        ("s9", "sylib", "s7 s8"),
        ("s10", "uneq2d", "s9", f"|- ( {U1} -> ( ( A [,) B ) u. ( {{ B }} "
         "u. ( B [,) C ) ) ) = ( ( A [,) B ) u. ( B [,) C ) ) )"),
        ("bcl", "xrltled", "b c bc"),
        ("t1", "3jca", "a b c"),
        ("t2", "jca", "ab bcl"),
        ("t3", "icoun", "", f"|- ( ( {ABC} /\\ ( A <_ B /\\ B <_ C ) ) -> "
         "( ( A [,) B ) u. ( B [,) C ) ) = ( A [,) C ) )"),
        ("s11", "syl2anc", "t1 t2 t3"),
        ("e1", "eqtrid", "s4 s10"),
        ("e2", "eqtrd", "e1 s11"),
        ("qed", "eqtr3d", "s3 e2"),
    ],
)


def unpt(label, lean, o, r1, mem, union, text):
    """Returns ` ( ( A o B ) u. ( B [,] C ) ) = ( A o C ) ` for o ending
    with a closed upper end, via ` { B } u. ( B (,] C ) ` ."""
    u = f"( {ABC} /\\ ( A {r1} B /\\ B <_ C ) )"
    steps = [
        ("a", "simpl1", "", f"|- ( {u} -> A e. {X} )"),
        ("b", "simpl2", "", f"|- ( {u} -> B e. {X} )"),
        ("c", "simpl3", "", f"|- ( {u} -> C e. {X} )"),
        ("ab", "simprl", "", f"|- ( {u} -> A {r1} B )"),
        ("bc", "simprr", "", f"|- ( {u} -> B <_ C )"),
        ("s1", "snunioc", "", f"|- ( ( B e. {X} /\\ C e. {X} /\\ B <_ C ) "
         "-> ( { B } u. ( B (,] C ) ) = ( B [,] C ) )"),
        ("s2", "syl3anc", "b c bc s1"),
        ("s3", "uneq2d", "s2", f"|- ( {u} -> ( ( A {o} B ) u. ( {{ B }} "
         f"u. ( B (,] C ) ) ) = ( ( A {o} B ) u. ( B [,] C ) ) )"),
        ("s4", "unass", "", f"|- ( ( ( A {o} B ) u. {{ B }} ) u. "
         f"( B (,] C ) ) = ( ( A {o} B ) u. ( {{ B }} u. ( B (,] C ) ) )"),
        ("s5", mem, "", f"|- ( ( A e. {X} /\\ B e. {X} /\\ A {r1} B ) -> "
         f"B e. ( A {o} B ) )"),
        ("s6", "syl3anc", "a b ab s5"),
        ("s7", "snssd", "s6"),
        ("s8", "ssequn2", "", f"|- ( {{ B }} C_ ( A {o} B ) <-> "
         f"( ( A {o} B ) u. {{ B }} ) = ( A {o} B ) )"),
        ("s9", "sylib", "s7 s8"),
        ("s10", "uneq1d", "s9", f"|- ( {u} -> ( ( ( A {o} B ) u. {{ B }} ) "
         f"u. ( B (,] C ) ) = ( ( A {o} B ) u. ( B (,] C ) ) )"),
        ("t1", "3jca", "a b c"),
    ]
    if r1 == "<":
        steps += [("abl", "xrltled", "a b ab"), ("t2", "jca", "abl bc")]
    else:
        steps += [("t2", "jca", "ab bc")]
    steps += [
        ("t3", union, "", f"|- ( ( {ABC} /\\ ( A <_ B /\\ B <_ C ) ) -> "
         f"( ( A {o} B ) u. ( B (,] C ) ) = ( A {o} C ) )"),
        ("s11", "syl2anc", "t1 t2 t3"),
        ("e1", "eqtrid", "s4 s3"),
        ("e2", "eqtrd", "s10 s11"),
        ("qed", "eqtr3d", "e1 e2"),
    ]
    return thm(
        label, lean, ML, text,
        f"|- ( {u} -> ( ( A {o} B ) u. ( B [,] C ) ) = ( A {o} C ) )",
        steps,
    )


iocunicc = unpt(
    "iocunicc", "Ioc__union__Icc__eq__Ioc", "(,]", "<", "ubioc1", "iocun",
    "The union of a left-open right-closed interval and a closed interval "
    "starting at its upper endpoint is a left-open right-closed interval.  "
    "Compare ~ iocun .",
)
iccunicc = unpt(
    "iccunicc", "Icc__union__Icc__eq__Icc", "[,]", "<_", "ubicc2",
    "iccunioc",
    "The union of two closed intervals of extended reals sharing an "
    "endpoint is a closed interval.  Compare ~ iccsplit for reals.",
)


def subset(label, lean, op, text):
    """Returns the subset criterion for two half-open intervals of kind op,
    the first nonempty."""
    h = f"( ( A e. {X} /\\ B e. {X} /\\ A < B ) /\\ ( C e. {X} /\\ D e. {X} ) )"
    sub = f"( A {op} B ) C_ ( C {op} D )"
    p = f"( {h} /\\ {sub} )"
    ico = op == "[,)"
    # e: endpoint in the first interval; f: the other endpoint pair.
    if ico:
        e, mem, rhs = "A", "lbico1", "( C <_ A /\\ B <_ D )"
        got = "C <_ A"
        far = "A < D"
        bad, badv = "D < B", "D"
        elf = f"( D e. {X} /\\ A <_ D /\\ D < B )"
    else:
        e, mem, rhs = "B", "ubioc1", "( B <_ D /\\ C <_ A )"
        got = "B <_ D"
        far = "C < B"
        bad, badv = "A < C", "C"
        elf = f"( C e. {X} /\\ A < C /\\ C <_ B )"
    q = f"( {p} /\\ {bad} )"
    r, s = REL[op]
    elcd = (f"( {e} e. {X} /\\ C {r} {e} /\\ {e} {s} D )")
    steps = [
        ("p1", "simpr", "", f"|- ( {p} -> {sub} )"),
        ("a", "simpll1", "", f"|- ( {p} -> A e. {X} )"),
        ("b", "simpll2", "", f"|- ( {p} -> B e. {X} )"),
        ("ab", "simpll3", "", f"|- ( {p} -> A < B )"),
        ("c", "simplrl", "", f"|- ( {p} -> C e. {X} )"),
        ("d", "simplrr", "", f"|- ( {p} -> D e. {X} )"),
        ("q1", mem, "", f"|- ( ( A e. {X} /\\ B e. {X} /\\ A < B ) -> "
         f"{e} e. ( A {op} B ) )"),
        ("q1a", "syl3anc", "a b ab q1"),
        ("q2", "sseldd", "p1 q1a"),
        ("q3", EL[op], "", f"|- ( ( C e. {X} /\\ D e. {X} ) -> "
         f"( {e} e. ( C {op} D ) <-> {elcd} ) )"),
        ("q4", "syl2anc", "c d q3"),
        ("q5", "mpbid", "q2 q4"),
    ]
    if ico:
        steps += [("q6", "simp2d", "q5"), ("q7", "simp3d", "q5")]
    else:
        steps += [("q6", "simp3d", "q5"), ("q7", "simp2d", "q5")]
    steps += [
        ("r1", "adantr", "q7", f"|- ( {q} -> {far} )"),
        ("rA", "adantr", "a", f"|- ( {q} -> A e. {X} )"),
        ("rB", "adantr", "b", f"|- ( {q} -> B e. {X} )"),
        ("rC", "adantr", "c", f"|- ( {q} -> C e. {X} )"),
        ("rD", "adantr", "d", f"|- ( {q} -> D e. {X} )"),
        ("rlt", "simpr", "", f"|- ( {q} -> {bad} )"),
    ]
    if ico:
        steps += [
            ("r2", "xrltled", "rA rD r1"),
            ("r5", "3jca", "rD r2 rlt"),
        ]
    else:
        steps += [
            ("r2", "xrltled", "rC rB r1"),
            ("r5", "3jca", "rC rlt r2"),
        ]
    steps += [
        ("r3", EL[op], "", f"|- ( ( A e. {X} /\\ B e. {X} ) -> "
         f"( {badv} e. ( A {op} B ) <-> {elf} ) )"),
        ("r4", "syl2anc", "rA rB r3"),
        ("r6", "mpbird", "r5 r4"),
        ("r7", "adantr", "p1", f"|- ( {q} -> {sub} )"),
        ("r8", "sseldd", "r7 r6"),
        ("r9", EL[op], "", f"|- ( ( C e. {X} /\\ D e. {X} ) -> "
         f"( {badv} e. ( C {op} D ) <-> ( {badv} e. {X} /\\ "
         f"C {r} {badv} /\\ {badv} {s} D ) ) )"),
        ("r10", "syl2anc", "rC rD r9"),
        ("r11", "mpbid", "r8 r10"),
        ("r12", "simp3d" if ico else "simp2d", "r11"),
        ("r13", "xrltnr", "", f"|- ( {badv} e. {X} -> -. {badv} < {badv} )"),
        ("r14", "syl", f"r{badv} r13"),
        ("r15", "pm2.65da", "r12 r14"),
    ]
    if ico:
        steps += [
            ("r16", "xrlenlt", "", f"|- ( ( B e. {X} /\\ D e. {X} ) -> "
             "( B <_ D <-> -. D < B ) )"),
            ("r17", "syl2anc", "b d r16"),
        ]
    else:
        steps += [
            ("r16", "xrlenlt", "", f"|- ( ( C e. {X} /\\ A e. {X} ) -> "
             "( C <_ A <-> -. A < C ) )"),
            ("r17", "syl2anc", "c a r16"),
        ]
    steps += [
        ("r18", "mpbird", "r15 r17"),
        ("f1", "jca", "q6 r18",
         f"|- ( {p} -> {rhs} )"),
        ("f2", "ex", "f1"),
    ]
    cd = f"( C e. {X} /\\ D e. {X} )"
    if ico:
        steps += [
            ("g1", "icossico", "", f"|- ( ( {cd} /\\ ( C <_ A /\\ "
             f"B <_ D ) ) -> {sub} )"),
            ("g2", "ex", "g1"),
        ]
        dv = None
    else:
        steps += [
            df("gd", "(,]"),
            ("gl", "xrlelttr", "", f"|- ( ( C e. {X} /\\ A e. {X} /\\ "
             f"w e. {X} ) -> ( ( C <_ A /\\ A < w ) -> C < w ) )"),
            ("gu", "xrletr", "", f"|- ( ( w e. {X} /\\ B e. {X} /\\ "
             f"D e. {X} ) -> ( ( w <_ B /\\ B <_ D ) -> w <_ D ) )"),
            ("g0", "ixxss12", "gd gd gl gu", f"|- ( ( {cd} /\\ ( C <_ A /\\ "
             f"B <_ D ) ) -> {sub} )"),
            ("g1", "ex", "g0"),
            ("gc", "ancom", "", "|- ( ( B <_ D /\\ C <_ A ) <-> "
             "( C <_ A /\\ B <_ D ) )"),
            ("g2", "biimtrid", "gc g1"),
        ]
        dv = dvs("A", "B", "C", "D")
    steps += [
        ("g3", "adantl", "g2", f"|- ( {h} -> ( {rhs} -> {sub} ) )"),
        ("qed", "impbid", "f2 g3"),
    ]
    return thm(label, lean, ML, text,
               f"|- ( {h} -> ( {sub} <-> {rhs} ) )", steps, dv=dv)


icossicob = subset(
    "icossicob", "Ico__subset__Ico__iff", "[,)",
    "A nonempty left-closed right-open interval is a subset of another one "
    "if and only if its endpoints lie inside the endpoints of the other.  "
    "Compare ~ icossico and ~ iccssicob .",
)
iocssiocb = subset(
    "iocssiocb", "Ioc__subset__Ioc__iff", "(,]",
    "A nonempty left-open right-closed interval is a subset of another one "
    "if and only if its endpoints lie inside the endpoints of the other.  "
    "Compare ~ icossicob .",
)


def disj(label, lean, op, inter):
    """Returns the disjointness criterion for two intervals of kind op."""
    h = f"( {AB} /\\ ( C e. {X} /\\ D e. {X} ) )"
    m1 = "if ( A <_ C , C , A )"
    m2 = "if ( B <_ D , B , D )"
    i = f"( ( A {op} B ) i^i ( C {op} D ) )"
    return thm(
        label, lean, MD,
        f"Two {NAME[op]} intervals are disjoint if and only if the smaller "
        "upper endpoint is at most the larger lower endpoint.  Compare "
        f"~ {inter} .",
        f"|- ( {h} -> ( {i} = (/) <-> {m2} <_ {m1} ) )",
        [
            ("s1", inter, "", f"|- ( {h} -> {i} = ( {m1} {op} {m2} ) )"),
            ("s2", "eqeq1d", "s1", f"|- ( {h} -> ( {i} = (/) <-> "
             f"( {m1} {op} {m2} ) = (/) ) )"),
            ("a", "simpll", "", f"|- ( {h} -> A e. {X} )"),
            ("b", "simplr", "", f"|- ( {h} -> B e. {X} )"),
            ("c", "simprl", "", f"|- ( {h} -> C e. {X} )"),
            ("d", "simprr", "", f"|- ( {h} -> D e. {X} )"),
            ("m1", "ifcld", "c a", f"|- ( {h} -> {m1} e. {X} )"),
            ("m2", "ifcld", "b d", f"|- ( {h} -> {m2} e. {X} )"),
            ("s3", EMPTY[op], "", f"|- ( ( {m1} e. {X} /\\ {m2} e. {X} ) "
             f"-> ( ( {m1} {op} {m2} ) = (/) <-> {m2} <_ {m1} ) )"),
            ("s4", "syl2anc", "m1 m2 s3"),
            ("qed", "bitrd", "s2 s4"),
        ],
    )


icodisjb = disj("icodisjb", "Ico__disjoint__Ico", "[,)", "icoin")
iocdisjb = disj("iocdisjb", "Ioc__disjoint__Ioc", "(,]", "iocin")


def sdiff(label, lean, module, op, res, left, snun, text):
    """Returns ` ( ( A op B ) \\ { E } ) = ( A res B ) ` for the endpoint
    E, by cases on whether the endpoints are in order."""
    e = "A" if left else "B"
    rel = "<_" if op == "[,]" else "<"
    k1 = f"( {AB} /\\ A {rel} B )"
    k2 = f"( {AB} /\\ -. A {rel} B )"
    lhs = f"( ( A {op} B ) \\ {{ {e} }} )"
    rr, rs = REL[res]
    steps = [
        ("a", "simpll", "", f"|- ( {k1} -> A e. {X} )"),
        ("b", "simplr", "", f"|- ( {k1} -> B e. {X} )"),
        ("ab", "simpr", "", f"|- ( {k1} -> A {rel} B )"),
    ]
    if left:
        u = f"( {{ A }} u. ( A {res} B ) )"
        steps += [
            ("s1", snun, "", f"|- ( ( A e. {X} /\\ B e. {X} /\\ A {rel} B ) "
             f"-> {u} = ( A {op} B ) )"),
            ("s1a", "syl3anc", "a b ab s1"),
            ("s2", "uncom", "", f"|- ( ( A {res} B ) u. {{ A }} ) = {u}"),
            ("s3", "eqtrid", "s2 s1a"),
        ]
        sel = "simp2"
    else:
        steps += [
            ("s1", snun, "", f"|- ( ( A e. {X} /\\ B e. {X} /\\ A {rel} B ) "
             f"-> ( ( A {res} B ) u. {{ B }} ) = ( A {op} B ) )"),
            ("s3", "syl3anc", "a b ab s1"),
        ]
        sel = "simp3"
    w = f"( ( ( A {res} B ) u. {{ {e} }} ) \\ {{ {e} }} )"
    elr = (f"( {e} e. {X} /\\ A {rr} {e} /\\ {e} {rs} B )")
    pos = f"A {rr} A" if left else f"B {rs} B"
    steps += [
        ("s4", "difeq1d", "s3", f"|- ( {k1} -> {w} = {lhs} )"),
        ("s5", "difun2", "", f"|- {w} = ( ( A {res} B ) \\ {{ {e} }} )"),
        ("n1", EL[res], "", f"|- ( {AB} -> ( {e} e. ( A {res} B ) <-> "
         f"{elr} ) )"),
        ("n2", sel, "", f"|- ( {elr} -> {pos} )"),
        ("n3", "biimtrdi", "n1 n2"),
        ("n4", "xrltnr", "", f"|- ( {e} e. {X} -> -. {e} < {e} )"),
        ("n5", "simpl" if left else "simpr", "", f"|- ( {AB} -> {e} e. {X} )"),
        ("n6", "syl", "n5 n4"),
        ("n7", "mtod", "n6 n3"),
        ("n8", "difsn", "", f"|- ( -. {e} e. ( A {res} B ) -> "
         f"( ( A {res} B ) \\ {{ {e} }} ) = ( A {res} B ) )"),
        ("n9", "syl", "n7 n8"),
        ("n10", "adantr", "n9", f"|- ( {k1} -> ( ( A {res} B ) \\ "
         f"{{ {e} }} ) = ( A {res} B ) )"),
        ("c1", "eqtrid", "s5 n10"),
        ("c2", "eqtr3d", "s4 c1"),
        # Case where the endpoints are out of order: both sides are empty.
        ("x", "simpll", "", f"|- ( {k2} -> A e. {X} )"),
        ("y", "simplr", "", f"|- ( {k2} -> B e. {X} )"),
        ("xy", "simpr", "", f"|- ( {k2} -> -. A {rel} B )"),
    ]
    if rel == "<_":
        steps += [
            ("t1", "xrltnle", "", f"|- ( ( B e. {X} /\\ A e. {X} ) -> "
             "( B < A <-> -. A <_ B ) )"),
            ("t2", "syl2anc", "y x t1"),
            ("lt", "mpbird", "xy t2"),
            ("le", "xrltled", "y x lt"),
        ]
    else:
        steps += [
            ("t1", "xrlenlt", "", f"|- ( ( B e. {X} /\\ A e. {X} ) -> "
             "( B <_ A <-> -. A < B ) )"),
            ("t2", "syl2anc", "y x t1"),
            ("le", "mpbird", "xy t2"),
        ]
    w1 = "B < A" if op == "[,]" else "B <_ A"
    steps += [
        ("u1", EMPTY[op], "", f"|- ( {AB} -> ( ( A {op} B ) = (/) <-> "
         f"{w1} ) )"),
        ("u2", "syl2anc", "x y u1"),
        ("u3", "mpbird", ("lt" if op == "[,]" else "le") + " u2"),
        ("u4", "difeq1d", "u3", f"|- ( {k2} -> {lhs} = "
         f"( (/) \\ {{ {e} }} ) )"),
        ("u5", "0dif", "", f"|- ( (/) \\ {{ {e} }} ) = (/)"),
        ("u6", "eqtrdi", "u4 u5"),
        ("v1", EMPTY[res], "", f"|- ( {AB} -> ( ( A {res} B ) = (/) <-> "
         "B <_ A ) )"),
        ("v2", "syl2anc", "x y v1"),
        ("v3", "mpbird", "le v2"),
        ("c3", "eqtr4d", "u6 v3"),
        ("qed", "pm2.61dan", "c2 c3"),
    ]
    return thm(label, lean, module, text,
               f"|- ( {AB} -> {lhs} = ( A {res} B ) )", steps)


iccdiflb = sdiff(
    "iccdiflb", "Icc__sdiff__left", MB, "[,]", "(,]", True, "snunioc",
    "Removing the lower endpoint from a closed interval gives a left-open "
    "right-closed interval.  Compare ~ snunioc .",
)
icodiflb = sdiff(
    "icodiflb", "Ico__sdiff__left", MB, "[,)", "(,)", True, "snunioo",
    "Removing the lower endpoint from a left-closed right-open interval "
    "gives an open interval.  Compare ~ snunioo .",
)
iocdifub = sdiff(
    "iocdifub", "Ioc__sdiff__right", MB, "(,]", "(,)", False, "ioounsn",
    "Removing the upper endpoint from a left-open right-closed interval "
    "gives an open interval.  Compare ~ ioounsn .",
)


def compl(label, lean, m, n, first, union, rel, text):
    """Returns ` ( RR* \\ m ) = n ` for a ray m with complement ray n.  The
    rays are listed in the order ` first ` gives (the lower one first)."""
    lo, hi = (m, n) if first == "m" else (n, m)
    mop = m.split()[2]
    lop, hop = lo.split()[2], hi.split()[2]
    c = f"A e. {X}"
    neg = {"<": "xrltnle", "<_": "xrlenlt"}[rel]
    other = "<_" if rel == "<" else "<"
    steps = [
        ("c0", "id", "", f"|- ( {c} -> {c} )"),
        ("cm", "mnfxr", ""),
        ("cm2", "a1i", "cm", f"|- ( {c} -> -oo e. {X} )"),
        ("cp", "pnfxr", ""),
        ("cp2", "a1i", "cp", f"|- ( {c} -> +oo e. {X} )"),
        ("l1", "mnfle", "", f"|- ( {c} -> -oo <_ A )"),
        ("l2", "pnfge", "", f"|- ( {c} -> A <_ +oo )"),
        ("u3", "3jca", "cm2 c0 cp2"),
        ("u4", "jca", "l1 l2"),
        ("u1", union, "", f"|- ( ( ( -oo e. {X} /\\ A e. {X} /\\ "
         f"+oo e. {X} ) /\\ ( -oo <_ A /\\ A <_ +oo ) ) -> "
         f"( {lo} u. {hi} ) = ( -oo [,] +oo ) )"),
        ("u5", "syl2anc", "u3 u4 u1"),
        ("u6", "iccmax", ""),
        ("u7", "eqtrdi", "u5 u6"),
        df("d1", lop), df("d2", hop),
        ("d3", neg, "", f"|- ( ( A e. {X} /\\ w e. {X} ) -> "
         f"( A {rel} w <-> -. w {other} A ) )"),
        ("d4", "ixxdisj", "d1 d2 d3", f"|- ( ( -oo e. {X} /\\ A e. {X} /\\ "
         f"+oo e. {X} ) -> ( {lo} i^i {hi} ) = (/) )"),
        ("d5", "syl", "u3 d4"),
        ("m1", SSXR[mop], "", f"|- {m} C_ {X}"),
        ("m2", "a1i", "m1", f"|- ( {c} -> {m} C_ {X} )"),
    ]
    if first == "m":
        un, dj = "u7", "d5"
    else:
        steps += [
            ("v1", "uncom", "", f"|- ( {m} u. {n} ) = ( {n} u. {m} )"),
            ("v2", "eqtrid", "v1 u7"),
            ("w1", "incom", "", f"|- ( {m} i^i {n} ) = ( {n} i^i {m} )"),
            ("w2", "eqtrid", "w1 d5"),
        ]
        un, dj = "v2", "w2"
    steps += [
        ("f1", "uneqdifeq", "", f"|- ( ( {m} C_ {X} /\\ "
         f"( {m} i^i {n} ) = (/) ) -> ( ( {m} u. {n} ) = {X} <-> "
         f"( {X} \\ {m} ) = {n} ) )"),
        ("f2", "syl2anc", f"m2 {dj} f1"),
        ("qed", "mpbid", f"{un} f2"),
    ]
    return thm(label, lean, ML, text,
               f"|- ( {c} -> ( {X} \\ {m} ) = {n} )", steps,
               dv=dvs("A"))


xrdifiic = compl(
    "xrdifiic", "compl__Iic", "( -oo [,] A )", "( A (,] +oo )", "m",
    "iccunioc", "<",
    "The complement in the extended reals of the closed ray below ` A ` is "
    "the open ray above ` A ` .  Compare ~ xrdifh .",
)
xrdifiio = compl(
    "xrdifiio", "compl__Iio", "( -oo [,) A )", "( A [,] +oo )", "m",
    "icounicc", "<_",
    "The complement in the extended reals of the open ray below ` A ` is "
    "the closed ray above ` A ` .  Compare ~ xrdifiic .",
)
xrdifioi = compl(
    "xrdifioi", "compl__Ioi", "( A (,] +oo )", "( -oo [,] A )", "n",
    "iccunioc", "<",
    "The complement in the extended reals of the open ray above ` A ` is "
    "the closed ray below ` A ` .  Compare ~ xrdifiic .",
)

ALL = [
    iccunico, iocunicc, iccunicc, icossicob, iocssiocb, icodisjb, iocdisjb,
    iccdiflb, icodiflb, iocdifub, xrdifiic, xrdifiio, xrdifioi,
]
