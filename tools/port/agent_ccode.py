"""Codes of partial recursive functions:  values of ` PREval ` ."""
AUTHOR = "opus"
INFRA = (
    "This is set.mm infrastructure for codes of partial recursive functions, "
    "with no Lean counterpart."
)


def R(t):
    """Renders a term tree as set.mm tokens."""
    if isinstance(t, str):
        return t
    k = t[0]
    if k == "ov":
        return f"( {R(t[1])} {R(t[2])} {R(t[3])} )"
    if k == "fv":
        return f"( {R(t[1])} ` {R(t[2])} )"
    if k == "if":
        return f"if ( {R(t[1])} , {R(t[2])} , {R(t[3])} )"
    if k == "eq":
        return f"{R(t[1])} = {R(t[2])}"
    if k == "csb":
        return f"[_ {R(t[1])} / {t[2]} ]_ {R(t[3])}"
    raise ValueError(k)


WFF = ("eq",)


class Steps:
    """Collects worksheet steps with fresh names."""

    def __init__(self):
        self.steps = []
        self.n = 0

    def add(self, ref, hyps, formula=None, name=None):
        """Adds a step and returns its name."""
        self.n += 1
        name = name or f"s{self.n}"
        if formula:
            self.steps.append((name, ref, hyps, formula))
        else:
            self.steps.append((name, ref, hyps))
        return name

    def via(self, syl, hyps, ref, stmt):
        """Applies ` syl ` to steps ` hyps ` and an instance of ` ref ` ."""
        r = self.add(ref, "", "|- " + stmt)
        return self.add(syl, f"{hyps} {r}")

    def a1(self, ctx, ref, stmt):
        """Adds a closed fact ` stmt ` under the context ` ctx ` ."""
        s = self.add(ref, "", "|- " + stmt)
        return self.add("a1i", s, f"|- ( {ctx} -> {stmt} )")

    def cong(self, ctx, t, m):
        """Proves ` ( ctx -> t = t' ) ` , or a biconditional for a wff.

        ` m ` maps renderings of subterms to pairs of the new term and the
        name of a step proving the equality.
        """
        key = R(t)
        if key in m:
            return m[key]
        if isinstance(t, str) or t[0] == "csb":
            return t, None
        k = t[0]
        if k == "ov":
            parts = [t[2], t[1], t[3]]
        elif k == "fv":
            parts = [t[1], t[2]]
        elif k == "if":
            parts = [t[1], t[2], t[3]]
        elif k == "eq":
            parts = [t[1], t[2]]
        res = [self.cong(ctx, p, m) for p in parts]
        if all(s is None for _, s in res):
            return t, None
        olds = list(parts)
        if k == "ov":
            new = ("ov", res[1][0], res[0][0], res[2][0])
            assert res[0][1] is None
            res = res[1:]
            olds = olds[1:]
            ref = "coeq12d" if t[2] == "o." else "oveq12d"
        elif k == "fv":
            new = ("fv", res[0][0], res[1][0])
            if res[0][1] is None:
                res = res[1:]
                olds = olds[1:]
                ref = "fveq2d"
            else:
                ref = "fveq12d"
        elif k == "if":
            new = ("if", res[0][0], res[1][0], res[2][0])
            ref = "ifbieq12d"
        else:
            new = ("eq", res[0][0], res[1][0])
            ref = "eqeq12d"
        names = []
        for old, (nt, s) in zip(olds, res):
            if s is None:
                if isinstance(old, tuple) and old[0] in WFF:
                    s = self.add("biidd", "",
                                 f"|- ( {ctx} -> ( {R(old)} <-> {R(old)} ) )")
                else:
                    s = self.add("eqidd", "",
                                 f"|- ( {ctx} -> {R(old)} = {R(old)} )")
            names.append(s)
        return new, self.add(ref, " ".join(names), self.eqf(ctx, t, new))

    def eqf(self, ctx, a, b):
        """Formula of an equality or biconditional under a context."""
        if isinstance(a, tuple) and a[0] in WFF:
            return f"|- ( {ctx} -> ( {R(a)} <-> {R(b)} ) )"
        return f"|- ( {ctx} -> {R(a)} = {R(b)} )"


def thm(label, text, concl, steps, dv=None, lean=None, module=None,
        infra=True):
    """Packs one closed theorem."""
    out = dict(label=label, lean=lean, text=f"{text}  {INFRA}" if infra
               else text, hyps=[], concl=concl, steps=steps)
    if module:
        out["module"] = module
    if dv:
        out["dvlines"] = dv
    return out


# Arithmetic modulo 4.

P4 = "( Q e. NN0 /\\ R e. NN0 /\\ R < 4 )"


def modlem():
    P = P4
    S = Steps()
    q = S.add("simp1", "", f"|- ( {P} -> Q e. NN0 )")
    r = S.add("simp2", "", f"|- ( {P} -> R e. NN0 )")
    lt = S.add("simp3", "", f"|- ( {P} -> R < 4 )")
    qc = S.add("nn0cnd", q)
    rc = S.add("nn0cnd", r)
    c4 = S.a1(P, "4cn", "4 e. CC")
    mc = S.add("mulcomd", f"{c4} {qc}")
    a = S.add("oveq1d", mc, f"|- ( {P} -> ( ( 4 x. Q ) + R ) = "
              "( ( Q x. 4 ) + R ) )")
    qm = S.add("mulcld", f"{qc} {c4}")
    b = S.add("addcomd", f"{qm} {rc}")
    e1 = S.add("eqtrd", f"{a} {b}")
    e2 = S.add("oveq1d", e1, f"|- ( {P} -> ( ( ( 4 x. Q ) + R ) mod 4 ) = "
               "( ( R + ( Q x. 4 ) ) mod 4 ) )")
    rr = S.add("nn0red", r)
    rp = S.add("4re", "")
    rq = S.add("4pos", "")
    rp = S.add("elrpii", f"{rp} {rq}", "|- 4 e. RR+")
    rp = S.add("a1i", rp, f"|- ( {P} -> 4 e. RR+ )")
    qz = S.add("nn0zd", q)
    cy = S.add("modcyc", "", "|- ( ( R e. RR /\\ 4 e. RR+ /\\ Q e. ZZ ) -> "
               "( ( R + ( Q x. 4 ) ) mod 4 ) = ( R mod 4 ) )")
    e3 = S.add("syl3anc", f"{rr} {rp} {qz} {cy}")
    g = S.add("nn0ge0d", r)
    j1 = S.add("jca", f"{rr} {rp}")
    j2 = S.add("jca", f"{g} {lt}")
    md = S.add("modid", "", "|- ( ( ( R e. RR /\\ 4 e. RR+ ) /\\ "
               "( 0 <_ R /\\ R < 4 ) ) -> ( R mod 4 ) = R )")
    e4 = S.add("syl2anc", f"{j1} {j2} {md}")
    e5 = S.add("eqtrd", f"{e2} {e3}")
    S.add("eqtrd", f"{e5} {e4}")
    return thm(
        "nn0mod4lem",
        "The remainder of ` ( ( 4 x. Q ) + R ) ` modulo 4 is ` R ` when "
        "` R ` is 0, 1, 2 or 3.",
        f"|- ( {P} -> ( ( ( 4 x. Q ) + R ) mod 4 ) = R )", S.steps)


def fllem():
    P = P4
    S = Steps()
    q = S.add("simp1", "", f"|- ( {P} -> Q e. NN0 )")
    r = S.add("simp2", "", f"|- ( {P} -> R e. NN0 )")
    lt = S.add("simp3", "", f"|- ( {P} -> R < 4 )")
    qc = S.add("nn0cnd", q)
    rc = S.add("nn0cnd", r)
    c4 = S.a1(P, "4cn", "4 e. CC")
    n4 = S.a1(P, "4ne0", "4 =/= 0")
    mc = S.add("mulcomd", f"{c4} {qc}")
    a = S.add("oveq1d", mc, f"|- ( {P} -> ( ( 4 x. Q ) + R ) = "
              "( ( Q x. 4 ) + R ) )")
    d1 = S.add("oveq1d", a, f"|- ( {P} -> ( ( ( 4 x. Q ) + R ) / 4 ) = "
               "( ( ( Q x. 4 ) + R ) / 4 ) )")
    d2 = S.add("muldivdid", f"{qc} {c4} {rc} {n4}")
    d = S.add("eqtrd", f"{d1} {d2}")
    f1 = S.add("fveq2d", d, f"|- ( {P} -> ( |_ ` ( ( ( 4 x. Q ) + R ) / 4 "
               ") ) = ( |_ ` ( Q + ( R / 4 ) ) ) )")
    rr = S.add("nn0red", r)
    r4 = S.a1(P, "4re", "4 e. RR")
    rd = S.add("redivcld", f"{rr} {r4} {n4}")
    qz = S.add("nn0zd", q)
    fz = S.add("flzadd", "", "|- ( ( Q e. ZZ /\\ ( R / 4 ) e. RR ) -> "
               "( |_ ` ( Q + ( R / 4 ) ) ) = ( Q + ( |_ ` ( R / 4 ) ) ) )")
    f2 = S.add("syl2anc", f"{qz} {rd} {fz}")
    nn4 = S.a1(P, "4nn", "4 e. NN")
    df = S.add("divfl0", "", "|- ( ( R e. NN0 /\\ 4 e. NN ) -> "
               "( R < 4 <-> ( |_ ` ( R / 4 ) ) = 0 ) )")
    f3b = S.add("syl2anc", f"{r} {nn4} {df}")
    f3 = S.add("mpbid", f"{lt} {f3b}")
    f4 = S.add("oveq2d", f3, f"|- ( {P} -> ( Q + ( |_ ` ( R / 4 ) ) ) = "
               "( Q + 0 ) )")
    f5 = S.add("addridd", qc)
    e1 = S.add("eqtrd", f"{f1} {f2}")
    e2 = S.add("eqtrd", f"{e1} {f4}")
    S.add("eqtrd", f"{e2} {f5}")
    return thm(
        "nn0fl4lem",
        "The integer quarter of ` ( ( 4 x. Q ) + R ) ` is ` Q ` when ` R ` "
        "is 0, 1, 2 or 3.",
        f"|- ( {P} -> ( |_ ` ( ( ( 4 x. Q ) + R ) / 4 ) ) = Q )", S.steps)


FN = "( |_ ` ( N / 4 ) )"
QN = f"( {FN} - 1 )"
TN = f"( ( 4 x. ( {QN} + 1 ) ) + ( N mod 4 ) )"


def decomp():
    P = "( N e. NN0 /\\ 4 <_ N )"
    F = FN
    S = Steps()
    n = S.add("simpl", "", f"|- ( {P} -> N e. NN0 )")
    le = S.add("simpr", "", f"|- ( {P} -> 4 <_ N )")
    nr = S.add("nn0red", n)
    r4 = S.add("4re", "")
    p4 = S.add("4pos", "")
    rp = S.add("elrpii", f"{r4} {p4}", "|- 4 e. RR+")
    rp = S.add("a1i", rp, f"|- ( {P} -> 4 e. RR+ )")
    fp = S.add("flpmodeq", "", f"|- ( ( N e. RR /\\ 4 e. RR+ ) -> "
               f"( ( {F} x. 4 ) + ( N mod 4 ) ) = N )")
    e = S.add("syl2anc", f"{nr} {rp} {fp}")
    nn4 = S.a1(P, "4nn", "4 e. NN")
    fd = S.add("fldivnn0", "", f"|- ( ( N e. NN0 /\\ 4 e. NN ) -> "
               f"{F} e. NN0 )")
    fz = S.add("syl2anc", f"{n} {nn4} {fd}")
    fc = S.add("nn0cnd", fz)
    c4 = S.a1(P, "4cn", "4 e. CC")
    c1 = S.a1(P, "ax-1cn", "1 e. CC")
    np = S.add("npcand", f"{fc} {c1}")
    m1 = S.add("oveq2d", np, f"|- ( {P} -> ( 4 x. ( {QN} + 1 ) ) = "
               f"( 4 x. {F} ) )")
    m2 = S.add("mulcomd", f"{c4} {fc}")
    m3 = S.add("eqtrd", f"{m1} {m2}")
    m4 = S.add("oveq1d", m3, f"|- ( {P} -> {TN} = "
               f"( ( {F} x. 4 ) + ( N mod 4 ) ) )")
    m5 = S.add("eqtrd", f"{m4} {e}")
    eq = S.add("eqcomd", m5)
    # The quotient is positive.
    r4d = S.a1(P, "4re", "4 e. RR")
    ln = S.add("lenltd", f"{r4d} {nr}",
               f"|- ( {P} -> ( 4 <_ N <-> -. N < 4 ) )")
    nl = S.add("mpbid", f"{le} {ln}")
    dv = S.add("divfl0", "", f"|- ( ( N e. NN0 /\\ 4 e. NN ) -> "
               f"( N < 4 <-> {F} = 0 ) )")
    dvb = S.add("syl2anc", f"{n} {nn4} {dv}")
    nz = S.add("mtbid", f"{nl} {dvb}")
    ne = S.add("neqned", nz)
    en = S.add("elnnne0", "", f"|- ( {F} e. NN <-> ( {F} e. NN0 /\\ "
               f"{F} =/= 0 ) )")
    fn = S.add("sylanbrc", f"{fz} {ne} {en}")
    qn = S.via("syl", fn, "nnm1nn0", f"( {F} e. NN -> {QN} e. NN0 )")
    nzz = S.add("nn0zd", n)
    zm = S.add("zmodfzo", "", "|- ( ( N e. ZZ /\\ 4 e. NN ) -> ( N mod 4 ) "
               "e. ( 0 ..^ 4 ) )")
    m = S.add("syl2anc", f"{nzz} {nn4} {zm}")
    S.add("3jca", f"{qn} {m} {eq}")
    return thm(
        "nn0fl4dec",
        "A nonnegative integer ` N ` from 4 on is four times ` ( q + 1 ) ` "
        "plus a remainder ` r ` in ` { 0 , 1 , 2 , 3 } ` , where ` q ` is "
        "one less than the integer quarter of ` N ` and ` r ` is ` N ` "
        "modulo 4.",
        f"|- ( {P} -> ( {QN} e. NN0 /\\ ( N mod 4 ) e. ( 0 ..^ 4 ) /\\ "
        f"N = {TN} ) )", S.steps)


def ltlem():
    P = "( Q e. NN0 /\\ R e. NN0 )"
    T = "( ( 4 x. ( Q + 1 ) ) + R )"
    S = Steps()
    q = S.add("simpl", "", f"|- ( {P} -> Q e. NN0 )")
    r = S.add("simpr", "", f"|- ( {P} -> R e. NN0 )")
    q1 = S.via("syl", q, "peano2nn0", "( Q e. NN0 -> ( Q + 1 ) e. NN0 )")
    n4 = S.a1(P, "4nn0", "4 e. NN0")
    m = S.add("nn0mulcld", f"{n4} {q1}")
    qr = S.add("nn0red", q)
    q1r = S.add("nn0red", q1)
    mr = S.add("nn0red", m)
    tr = S.add("nn0red", S.add("nn0addcld", f"{m} {r}"))
    r4 = S.a1(P, "4re", "4 e. RR")
    r1 = S.a1(P, "1re", "1 e. RR")
    l14 = S.add("ltled", f"{r1} {r4} " + S.a1(P, "1lt4", "1 < 4"))
    g = S.add("nn0ge0d", q1)
    a = S.add("lemulge12d", f"{q1r} {r4} {g} {l14}")
    b = S.via("syl2anc", f"{mr} {r}", "nn0addge1",
              f"( ( ( 4 x. ( Q + 1 ) ) e. RR /\\ R e. NN0 ) -> "
              f"( 4 x. ( Q + 1 ) ) <_ {T} )")
    c = S.add("letrd", f"{q1r} {mr} {tr} {a} {b}")
    d = S.add("ltp1d", qr)
    S.add("ltletrd", f"{qr} {q1r} {tr} {d} {c}")
    return thm(
        "prevallemlt",
        "A nonnegative integer is less than a code of a partial recursive "
        "function built from it.  Lemma for ~ prevalcomp .",
        f"|- ( {P} -> Q < {T} )", S.steps)


# The recursion step of df-preval.

ZF = "( NN0 X. { 0 } )"
SF = "( n e. NN0 |-> ( n + 1 ) )"


def qe(c):
    return ("ov", ("fv", "|_", ("ov", c, "/", "4")), "-", "1")


def ifq(m, h, q):
    """The branch for codes from 4 on, with remainder term ` m ` ."""
    h1 = ("fv", h, ("fv", "NC1st", q))
    h2 = ("fv", h, ("fv", "NC2nd", q))
    return ("if", ("eq", m, "0"), ("ov", h1, "prPair", h2),
            ("if", ("eq", m, "1"), ("ov", h1, "o.", h2),
             ("if", ("eq", m, "2"), ("ov", h1, "prRec", h2),
              ("fv", "prMin", ("fv", h, q)))))


def body(c, inner):
    return ("if", ("eq", c, "0"), ZF,
            ("if", ("eq", c, "1"), SF,
             ("if", ("eq", c, "2"), "NC1st",
              ("if", ("eq", c, "3"), "NC2nd", inner))))


def md(c):
    return ("ov", c, "mod", "4")


BODY = body("c", ("csb", qe("c"), "q", ifq(md("c"), "h", "q")))
DF = f"|- PREval = frecs ( < , NN0 , ( c e. _V , h e. _V |-> {R(BODY)} ) )"


def res(T):
    return f"( PREval |` ( 0 ..^ {T} ) )"


def valbody(C):
    """The unfolded value of ` PREval ` at ` C ` ."""
    return body(C, ifq(md(C), res(C), qe(C)))


def fnthm():
    return thm("prevalfn", "The function ` PREval ` of ~ df-preval is "
               "defined on all nonnegative integers.", "|- PREval Fn NN0",
               [("d", "df-preval", "", DF), ("a", "nn0frecs1", "d")],
               ["$d c h n q $."])


def exclosed(S, t):
    """Proves ` |- t e. _V ` for a tree of values."""
    if isinstance(t, tuple) and t[0] == "if":
        a = exclosed(S, t[2])
        b = exclosed(S, t[3])
        return S.add("ifex", f"{a} {b}", f"|- {R(t)} e. _V")
    if isinstance(t, tuple) and t[0] == "fv":
        return S.add("fvex", "", f"|- {R(t)} e. _V")
    if isinstance(t, tuple) and t[0] == "ov" and t[2] == "o.":
        a = exclosed(S, t[1])
        b = exclosed(S, t[3])
        return S.add("coex", f"{a} {b}", f"|- {R(t)} e. _V")
    if isinstance(t, tuple) and t[0] == "ov":
        return S.add("ovex", "", f"|- {R(t)} e. _V")
    if t == ZF:
        a = S.add("nn0ex", "")
        b = S.add("snex", "", "|- { 0 } e. _V")
        return S.add("xpex", f"{a} {b}", f"|- {ZF} e. _V")
    if t == SF:
        a = S.add("nn0ex", "")
        return S.add("mptex", a, f"|- {SF} e. _V")
    if t == "NC1st":
        return S.add("prlemnc1ex", "")
    if t == "NC2nd":
        return S.add("prlemnc2ex", "")
    raise ValueError(t)


def valthm():
    C = "C"
    H = res(C)
    P0 = f"( c = C /\\ h = {H} )"
    P1 = f"( {P0} /\\ q = {R(qe('c'))} )"
    S = Steps()
    st = S.add("simpll", "", f"|- ( {P1} -> c = C )")
    sh = S.add("simplr", "", f"|- ( {P1} -> h = {H} )")
    sq0 = S.add("simpr", "", f"|- ( {P1} -> q = {R(qe('c'))} )")
    _, sq1 = S.cong(P1, qe("c"), {"c": ("C", st)})
    sq = S.add("eqtrd", f"{sq0} {sq1}")
    inner = ifq(md("c"), "h", "q")
    D1, s1 = S.cong(P1, inner, {"c": ("C", st), "h": (H, sh),
                                "q": (qe("C"), sq)})
    ex = S.add("ovexd", "", f"|- ( {P0} -> {R(qe('c'))} e. _V )")
    cs = S.add("csbied", f"{ex} {s1}")
    sc = S.add("simpl", "", f"|- ( {P0} -> c = C )")
    csb = ("csb", qe("c"), "q", inner)
    D, sb = S.cong(P0, BODY, {"c": ("C", sc), R(csb): (D1, cs)})
    assert R(D) == R(valbody(C)), (R(D), R(valbody(C)))
    dd = S.add("df-preval", "", DF)
    v = S.add("nn0frecsval", f"{dd} {sb}",
              f"|- ( ( C e. NN0 /\\ {R(D)} e. _V ) -> "
              f"( PREval ` C ) = {R(D)} )")
    de = exclosed(S, D)
    S.add("mpan2", f"{de} {v}")
    return thm("prevalval", "The value of ` PREval ` at a code ` C ` , "
               "unfolded from its definition ~ df-preval with "
               "~ nn0frecsval :  the function coded by ` C ` , computed "
               "from the values of ` PREval ` at smaller codes.",
               f"|- ( C e. NN0 -> ( PREval ` C ) = {R(D)} )", S.steps,
               ["$d c h n q $.", "$d c h q C $."])


def compthm():
    P = P4
    T = "( ( 4 x. ( Q + 1 ) ) + R )"
    H = res(T)
    S = Steps()
    q = S.add("simp1", "", f"|- ( {P} -> Q e. NN0 )")
    r = S.add("simp2", "", f"|- ( {P} -> R e. NN0 )")
    lt = S.add("simp3", "", f"|- ( {P} -> R < 4 )")
    q1 = S.via("syl", q, "peano2nn0", "( Q e. NN0 -> ( Q + 1 ) e. NN0 )")
    n4 = S.a1(P, "4nn0", "4 e. NN0")
    m = S.add("nn0mulcld", f"{n4} {q1}")
    tn = S.add("nn0addcld", f"{m} {r}")
    D = valbody(T)
    v = S.via("syl", tn, "prevalval",
              f"( {T} e. NN0 -> ( PREval ` {T} ) = {R(D)} )")
    # The code is at least 4.
    qlt = S.via("syl2anc", f"{q} {r}", "prevallemlt",
                f"( ( Q e. NN0 /\\ R e. NN0 ) -> Q < {T} )")
    qr = S.add("nn0red", q)
    q1r = S.add("nn0red", q1)
    mr = S.add("nn0red", m)
    tr = S.add("nn0red", tn)
    r4 = S.a1(P, "4re", "4 e. RR")
    r1 = S.a1(P, "1re", "1 e. RR")
    q1nn = S.via("syl", q, "nn0p1nn", "( Q e. NN0 -> ( Q + 1 ) e. NN )")
    ge1 = S.add("nnge1d", q1nn)
    g4 = S.add("nn0ge0d", n4)
    a = S.add("lemulge11d", f"{r4} {q1r} {g4} {ge1}")
    b = S.via("syl2anc", f"{mr} {r}", "nn0addge1",
              f"( ( ( 4 x. ( Q + 1 ) ) e. RR /\\ R e. NN0 ) -> "
              f"( 4 x. ( Q + 1 ) ) <_ {T} )")
    c = S.add("letrd", f"{r4} {mr} {tr} {a} {b}")
    r3 = S.a1(P, "3re", "3 e. RR")
    d = S.add("ltletrd", f"{r3} {r4} {tr} " + S.a1(P, "3lt4", "3 < 4")
              + f" {c}")
    cur = D
    eqs = []
    for k, lab, kre in (("0", "3pos", "0re"), ("1", "1lt3", "1re"),
                        ("2", "2lt3", "2re"), ("3", None, "3re")):
        rk = S.a1(P, kre, f"{k} e. RR")
        if lab:
            kl = S.add("lttrd", f"{rk} {r3} {tr} "
                       + S.a1(P, lab, f"{k} < 3") + f" {d}")
        else:
            kl = d
        ne = S.add("gtned", f"{rk} {kl}")
        nq = S.add("neneqd", ne)
        eqs.append(S.add("iffalsed", nq, f"|- ( {P} -> {R(cur)} = "
                         f"{R(cur[3])} )"))
        cur = cur[3]
    e = v
    for x in eqs:
        e = S.add("eqtrd", f"{e} {x}")
    # The remainder and the quotient.
    mo = S.via("syl3anc", f"{q1} {r} {lt}", "nn0mod4lem",
               f"( ( ( Q + 1 ) e. NN0 /\\ R e. NN0 /\\ R < 4 ) -> "
               f"( {T} mod 4 ) = R )")
    fl = S.via("syl3anc", f"{q1} {r} {lt}", "nn0fl4lem",
               f"( ( ( Q + 1 ) e. NN0 /\\ R e. NN0 /\\ R < 4 ) -> "
               f"( |_ ` ( {T} / 4 ) ) = ( Q + 1 ) )")
    f1 = S.add("oveq1d", fl, f"|- ( {P} -> {R(qe(T))} = "
               "( ( Q + 1 ) - 1 ) )")
    qc = S.add("nn0cnd", q)
    c1 = S.a1(P, "ax-1cn", "1 e. CC")
    f2 = S.add("pncand", f"{qc} {c1}")
    fq = S.add("eqtrd", f"{f1} {f2}")
    mp = {R(md(T)): ("R", mo)}
    for pr in ("NC1st", "NC2nd", None):
        old = ("fv", H, ("fv", pr, qe(T)) if pr else qe(T))
        M = f"( {pr} ` Q )" if pr else "Q"
        if pr:
            g1 = S.add("fveq2d", fq, f"|- ( {P} -> ( {pr} ` {R(qe(T))} ) = "
                       f"{M} )")
        else:
            g1 = fq
        h1 = S.add("fveq2d", g1, f"|- ( {P} -> {R(old)} = ( {H} ` {M} ) )")
        if pr:
            mn = S.via("syl", q, pr.lower() + "cl",
                       f"( Q e. NN0 -> {M} e. NN0 )")
            le = S.via("syl", q, pr.lower() + "le",
                       f"( Q e. NN0 -> {M} <_ Q )")
            ml = S.add("lelttrd", f"{S.add('nn0red', mn)} {qr} {tr} {le} "
                       f"{qlt}")
        else:
            mn, ml = q, qlt
        h2 = S.via("syl3anc", f"{tn} {mn} {ml}", "nn0frecsres",
                   f"( ( {T} e. NN0 /\\ {M} e. NN0 /\\ {M} < {T} ) -> "
                   f"( {H} ` {M} ) = ( PREval ` {M} ) )")
        mp[R(old)] = (f"( PREval ` {M} )", S.add("eqtrd", f"{h1} {h2}"))
    new, l = S.cong(P, cur, mp)
    S.add("eqtrd", f"{e} {l}")
    return thm("prevalcomp", "The value of ` PREval ` at a code from 4 on, "
               "written as four times ` ( Q + 1 ) ` plus a remainder "
               "` R ` :  the function built from the functions coded by the "
               "components of ` Q ` , or by ` Q ` itself for minimization.",
               f"|- ( {P} -> ( PREval ` {T} ) = {R(new)} )", S.steps)


NES = {("1", "0"): ("ax-1ne0",), ("2", "0"): ("2ne0",),
       ("3", "0"): ("3ne0",), ("2", "1"): ("1re", "1lt2"),
       ("3", "1"): ("1re", "1lt3"), ("3", "2"): ("2re", "2lt3")}


def neq(S, k, j):
    """Proves ` |- -. k = j ` for numerals ` j < k ` ."""
    refs = NES[(k, j)]
    if len(refs) == 1:
        a = S.add(refs[0], "")
    else:
        a = S.add("gtneii", f"{S.add(refs[0], '')} {S.add(refs[1], '')}",
                  f"|- {k} =/= {j}")
    return S.add("neii", a, f"|- -. {k} = {j}")


def basethm(k, label, val, what):
    S = Steps()
    D = valbody(k)
    nn = S.add(f"{k}nn0", "")
    v = S.via("ax-mp", nn, "prevalval",
              f"( {k} e. NN0 -> ( PREval ` {k} ) = {R(D)} )")
    cur = D
    e = v
    for j in "0123":
        if j == k:
            eq = S.add("eqid", "", f"|- {k} = {k}")
            x = S.via("ax-mp", eq, "iftrue",
                      f"( {k} = {k} -> {R(cur)} = {R(cur[2])} )")
            e = S.add("eqtri", f"{e} {x}")
            break
        n = neq(S, k, j)
        x = S.via("ax-mp", n, "iffalse",
                  f"( -. {k} = {j} -> {R(cur)} = {R(cur[3])} )")
        e = S.add("eqtri", f"{e} {x}")
        cur = cur[3]
    return thm(label, f"The code {k} stands for {what}.",
               f"|- ( PREval ` {k} ) = {val}", S.steps)


def pairthm(label, r, op, what):
    """The value of ` PREval ` at a compound code with remainder ` r ` ."""
    if r == "3":
        P = "A e. NN0"
        Q = "A"
    else:
        P = "( A e. NN0 /\\ B e. NN0 )"
        Q = "( A NCPair B )"
    S = Steps()
    if r == "3":
        q = S.add("id", "", f"|- ( {P} -> {P} )")
    else:
        q = S.add("ncpaircl", "", f"|- ( {P} -> {Q} e. NN0 )")
    rn = S.a1(P, f"{r}nn0", f"{r} e. NN0")
    rl = S.a1(P, {"0": "4pos", "1": "1lt4", "2": "2lt4", "3": "3lt4"}[r],
              f"{r} < 4")
    T = f"( ( 4 x. ( {Q} + 1 ) ) + {r} )"
    h1 = ("fv", "PREval", ("fv", "NC1st", Q))
    h2 = ("fv", "PREval", ("fv", "NC2nd", Q))
    E = ifq(r, "PREval", Q)
    v = S.via("syl3anc", f"{q} {rn} {rl}", "prevalcomp",
              f"( ( {Q} e. NN0 /\\ {r} e. NN0 /\\ {r} < 4 ) -> "
              f"( PREval ` {T} ) = {R(E)} )")
    cur = E
    e = v
    for j in "012":
        if j == r:
            eq = S.add("eqidd", "", f"|- ( {P} -> {r} = {r} )")
            x = S.add("iftrued", eq, f"|- ( {P} -> {R(cur)} = "
                      f"{R(cur[2])} )")
            e = S.add("eqtrd", f"{e} {x}")
            cur = cur[2]
            break
        n = S.add("a1i", neq(S, r, j), f"|- ( {P} -> -. {r} = {j} )")
        x = S.add("iffalsed", n, f"|- ( {P} -> {R(cur)} = {R(cur[3])} )")
        e = S.add("eqtrd", f"{e} {x}")
        cur = cur[3]
    if r != "3":
        a = S.add("simpl", "", f"|- ( {P} -> A e. NN0 )")
        b = S.add("simpr", "", f"|- ( {P} -> B e. NN0 )")
        p1 = S.add("nc1stpair", "", f"|- ( {P} -> ( NC1st ` {Q} ) = A )")
        p2 = S.add("nc2ndpair", "", f"|- ( {P} -> ( NC2nd ` {Q} ) = B )")
        new, l = S.cong(P, cur, {R(("fv", "NC1st", Q)): ("A", p1),
                                 R(("fv", "NC2nd", Q)): ("B", p2)})
        e = S.add("eqtrd", f"{e} {l}")
        cur = new
    lhs = T
    if r == "0":
        lhs = f"( 4 x. ( {Q} + 1 ) )"
        q1 = S.via("syl", q, "peano2nn0",
                   f"( {Q} e. NN0 -> ( {Q} + 1 ) e. NN0 )")
        n4 = S.a1(P, "4nn0", "4 e. NN0")
        mc = S.add("nn0cnd", S.add("nn0mulcld", f"{n4} {q1}"))
        z = S.add("addridd", mc)
        w = S.add("fveq2d", z, f"|- ( {P} -> ( PREval ` {T} ) = "
                  f"( PREval ` {lhs} ) )")
        e = S.add("eqtr3d", f"{w} {e}")
    return thm(label, f"The function coded by {what}.",
               f"|- ( {P} -> ( PREval ` {lhs} ) = {R(cur)} )", S.steps)


BASE = {"0": (ZF, "partrec0"), "1": (SF, "partrecsuc"),
        "2": ("NC1st", "partrec1st"), "3": ("NC2nd", "partrec2nd")}


def lt4thm():
    P = "( N e. NN0 /\\ N < 4 )"
    G = "( PREval ` N ) e. PartRec"
    S = Steps()
    n = S.add("simpl", "", f"|- ( {P} -> N e. NN0 )")
    lt = S.add("simpr", "", f"|- ( {P} -> N < 4 )")
    z4 = S.a1(P, "4z", "4 e. ZZ")
    eb = S.add("elfzo0z", "", "|- ( N e. ( 0 ..^ 4 ) <-> ( N e. NN0 /\\ "
               "4 e. ZZ /\\ N < 4 ) )")
    el = S.add("syl3anbrc", f"{n} {z4} {lt} {eb}")
    e2 = S.add("eleqtrdi", f"{el} " + S.add("fzo0to42pr", ""))
    e3 = S.via("sylib", e2, "elun", "( N e. ( { 0 , 1 } u. { 2 , 3 } ) <-> "
               "( N e. { 0 , 1 } \\/ N e. { 2 , 3 } ) )")
    cs = {}
    for k in "0123":
        f = S.add("fveq2", "", f"|- ( N = {k} -> ( PREval ` N ) = "
                  f"( PREval ` {k} ) )")
        pv = S.add(f"preval{k}", "", f"|- ( PREval ` {k} ) = {BASE[k][0]}")
        g = S.add("eqtrdi", f"{f} {pv}")
        pr = S.add(BASE[k][1], "", f"|- {BASE[k][0]} e. PartRec")
        cs[k] = S.add("eqeltrdi", f"{g} {pr}")
    ks = []
    for a, b in (("0", "1"), ("2", "3")):
        j = S.add("jaoi", f"{cs[a]} {cs[b]}",
                  f"|- ( ( N = {a} \\/ N = {b} ) -> {G} )")
        ep = S.add("elpri", "", f"|- ( N e. {{ {a} , {b} }} -> "
                   f"( N = {a} \\/ N = {b} ) )")
        ks.append(S.add("syl", f"{ep} {j}"))
    jj = S.add("jaoi", f"{ks[0]} {ks[1]}", f"|- ( ( N e. {{ 0 , 1 }} \\/ "
               f"N e. {{ 2 , 3 }} ) -> {G} )")
    S.add("syl", f"{e3} {jj}")
    return thm("prevallt4", "The codes below 4 stand for partial recursive "
               "functions.  Lemma for ~ prevalpartrec .",
               f"|- ( {P} -> {G} )", S.steps)


def prthm():
    IH = "A. y e. ( 0 ... ( x - 1 ) ) ( PREval ` y ) e. PartRec"
    G0 = f"( x e. NN0 /\\ {IH} )"
    GA = f"( {G0} /\\ 4 <_ x )"
    GB = f"( {G0} /\\ x < 4 )"
    S = Steps()
    # Codes from 4 on.
    xa = S.add("simpll", "", f"|- ( {GA} -> x e. NN0 )")
    ih = S.add("simplr", "", f"|- ( {GA} -> {IH} )")
    le = S.add("simpr", "", f"|- ( {GA} -> 4 <_ x )")
    Fx = "( |_ ` ( x / 4 ) )"
    Q = f"( {Fx} - 1 )"
    Rm = "( x mod 4 )"
    T = f"( ( 4 x. ( {Q} + 1 ) ) + {Rm} )"
    d = S.via("syl2anc", f"{xa} {le}", "nn0fl4dec",
              f"( ( x e. NN0 /\\ 4 <_ x ) -> ( {Q} e. NN0 /\\ "
              f"{Rm} e. ( 0 ..^ 4 ) /\\ x = {T} ) )")
    qn = S.add("simp1d", d, f"|- ( {GA} -> {Q} e. NN0 )")
    mm = S.add("simp2d", d, f"|- ( {GA} -> {Rm} e. ( 0 ..^ 4 ) )")
    xe = S.add("simp3d", d, f"|- ( {GA} -> x = {T} )")
    rn = S.via("syl", mm, "elfzonn0", f"( {Rm} e. ( 0 ..^ 4 ) -> "
               f"{Rm} e. NN0 )")
    rl = S.via("syl", mm, "elfzolt2", f"( {Rm} e. ( 0 ..^ 4 ) -> "
               f"{Rm} < 4 )")
    E = ifq(Rm, "PREval", Q)
    v = S.via("syl3anc", f"{qn} {rn} {rl}", "prevalcomp",
              f"( ( {Q} e. NN0 /\\ {Rm} e. NN0 /\\ {Rm} < 4 ) -> "
              f"( PREval ` {T} ) = {R(E)} )")
    f = S.add("fveq2d", xe, f"|- ( {GA} -> ( PREval ` x ) = "
              f"( PREval ` {T} ) )")
    e = S.add("eqtrd", f"{f} {v}")
    qlt = S.via("syl2anc", f"{qn} {rn}", "prevallemlt",
                f"( ( {Q} e. NN0 /\\ {Rm} e. NN0 ) -> {Q} < {T} )")
    qx = S.add("breqtrrd", f"{qlt} {xe}", f"|- ( {GA} -> {Q} < x )")
    qr = S.add("nn0red", qn)
    xr = S.add("nn0red", xa)
    xz = S.add("nn0zd", xa)
    fz = S.via("syl", xz, "fzoval", "( x e. ZZ -> ( 0 ..^ x ) = "
               "( 0 ... ( x - 1 ) ) )")
    mem = {}
    for pr in ("NC1st", "NC2nd", None):
        M = f"( {pr} ` {Q} )" if pr else Q
        if pr:
            mn = S.via("syl", qn, pr.lower() + "cl",
                       f"( {Q} e. NN0 -> {M} e. NN0 )")
            ml = S.via("syl", qn, pr.lower() + "le",
                       f"( {Q} e. NN0 -> {M} <_ {Q} )")
            mlt = S.add("lelttrd", f"{S.add('nn0red', mn)} {qr} {xr} {ml} "
                        f"{qx}")
        else:
            mn, mlt = qn, qx
        eb = S.add("elfzo0z", "", f"|- ( {M} e. ( 0 ..^ x ) <-> ( {M} e. NN0 "
                   f"/\\ x e. ZZ /\\ {M} < x ) )")
        elo = S.add("syl3anbrc", f"{mn} {xz} {mlt} {eb}")
        elf = S.add("eleqtrd", f"{elo} {fz}")
        h = S.add("fveq2", "", f"|- ( y = {M} -> ( PREval ` y ) = "
                  f"( PREval ` {M} ) )")
        hb = S.add("eleq1d", h, f"|- ( y = {M} -> ( ( PREval ` y ) e. "
                   f"PartRec <-> ( PREval ` {M} ) e. PartRec ) )")
        mem[pr] = S.add("rspcdva", f"{hb} {ih} {elf}",
                        f"|- ( {GA} -> ( PREval ` {M} ) e. PartRec )")
    A1 = R(E[2][1])
    A2 = R(E[2][3])
    ops = {}
    for op, lab in (("prPair", "partrecpair"), ("o.", "partrecco"),
                    ("prRec", "partrecrec")):
        ops[op] = S.via("syl2anc", f"{mem['NC1st']} {mem['NC2nd']}", lab,
                        f"( ( {A1} e. PartRec /\\ {A2} e. PartRec ) -> "
                        f"( {A1} {op} {A2} ) e. PartRec )")
    mn = S.via("syl", mem[None], "partrecmin1",
               f"( ( PREval ` {Q} ) e. PartRec -> "
               f"( prMin ` ( PREval ` {Q} ) ) e. PartRec )")
    i3 = S.add("ifcld", f"{ops['prRec']} {mn}",
               f"|- ( {GA} -> {R(E[3][3])} e. PartRec )")
    i2 = S.add("ifcld", f"{ops['o.']} {i3}",
               f"|- ( {GA} -> {R(E[3])} e. PartRec )")
    i1 = S.add("ifcld", f"{ops['prPair']} {i2}",
               f"|- ( {GA} -> {R(E)} e. PartRec )")
    ga = S.add("eqeltrd", f"{e} {i1}")
    # Codes below 4.
    xb = S.add("simpll", "", f"|- ( {GB} -> x e. NN0 )")
    lb = S.add("simpr", "", f"|- ( {GB} -> x < 4 )")
    gb = S.via("syl2anc", f"{xb} {lb}", "prevallt4",
               "( ( x e. NN0 /\\ x < 4 ) -> ( PREval ` x ) e. PartRec )")
    x0 = S.add("simpl", "", f"|- ( {G0} -> x e. NN0 )")
    r4 = S.a1(G0, "4re", "4 e. RR")
    tri = S.via("syl2anc", f"{r4} {S.add('nn0red', x0)}", "lelttric",
                "( ( 4 e. RR /\\ x e. RR ) -> ( 4 <_ x \\/ x < 4 ) )")
    g = S.add("mpjaodan", f"{ga} {gb} {tri}")
    h3 = S.add("ex", g, f"|- ( x e. NN0 -> ( {IH} -> "
               "( PREval ` x ) e. PartRec ) )")
    hs = []
    for v2 in ("y", "C"):
        a = S.add("fveq2", "", f"|- ( x = {v2} -> ( PREval ` x ) = "
                  f"( PREval ` {v2} ) )")
        hs.append(S.add("eleq1d", a, f"|- ( x = {v2} -> ( ( PREval ` x ) "
                        f"e. PartRec <-> ( PREval ` {v2} ) e. PartRec ) )"))
    S.add("nn0sinds", f"{hs[0]} {hs[1]} {h3}",
          "|- ( C e. NN0 -> ( PREval ` C ) e. PartRec )")
    return thm("prevalpartrec", "Every code stands for a partial recursive "
               "function, by strong induction on the code with ~ nn0sinds .",
               "|- ( C e. NN0 -> ( PREval ` C ) e. PartRec )", S.steps,
               ["$d x y C $."])


def fthm():
    S = Steps()
    a = S.add("prevalfn", "")
    b = S.add("prevalpartrec", "", "|- ( x e. NN0 -> ( PREval ` x ) e. "
              "PartRec )")
    c = S.add("rgen", b)
    d = S.add("ffnfv", "", "|- ( PREval : NN0 --> PartRec <-> ( PREval Fn "
              "NN0 /\\ A. x e. NN0 ( PREval ` x ) e. PartRec ) )")
    S.add("mpbir2an", f"{a} {c} {d}")
    return thm("prevalf", "` PREval ` maps codes to partial recursive "
               "functions.", "|- PREval : NN0 --> PartRec", S.steps)


RP = "ran PREval"


def ssthm():
    S = Steps()
    fn = S.add("prevalfn", "")
    bs = []
    for k in "0123":
        X = BASE[k][0]
        kn = S.add(f"{k}nn0", "")
        fr = S.add("fnfvelrn", "", f"|- ( ( PREval Fn NN0 /\\ {k} e. NN0 ) "
                   f"-> ( PREval ` {k} ) e. {RP} )")
        a = S.add("mp2an", f"{fn} {kn} {fr}")
        pv = S.add(f"preval{k}", "", f"|- ( PREval ` {k} ) = {X}")
        bs.append(S.add("eqeltrri", f"{pv} {a}",
                        f"|- {X} e. {RP}"))
    P2 = "( a e. NN0 /\\ b e. NN0 )"
    Pa, Pb = "( PREval ` a )", "( PREval ` b )"
    Q = "( a NCPair b )"
    qn = S.add("ncpaircl", "", f"|- ( {P2} -> {Q} e. NN0 )")
    q1 = S.via("syl", qn, "peano2nn0", f"( {Q} e. NN0 -> ( {Q} + 1 ) e. "
               "NN0 )")
    n4 = S.a1(P2, "4nn0", "4 e. NN0")
    m = S.add("nn0mulcld", f"{n4} {q1}")
    cp = f"( 4 x. ( {Q} + 1 ) )"
    fn2 = S.a1(P2, "prevalfn", "PREval Fn NN0")
    mem = {}
    for op, lab, r in (("prPair", "prevalpair", None),
                       ("o.", "prevalco", "1"), ("prRec", "prevalrec", "2")):
        if r:
            code = f"( {cp} + {r} )"
            cn = S.add("nn0addcld", f"{m} " + S.a1(P2, f"{r}nn0",
                                                    f"{r} e. NN0"))
        else:
            code = cp
            cn = m
        fr = S.via("syl2anc", f"{fn2} {cn}", "fnfvelrn",
                   f"( ( PREval Fn NN0 /\\ {code} e. NN0 ) -> "
                   f"( PREval ` {code} ) e. {RP} )")
        ev = S.add(lab, "", f"|- ( {P2} -> ( PREval ` {code} ) = "
                   f"( {Pa} {op} {Pb} ) )")
        mem[op] = S.add("eqeltrrd", f"{ev} {fr}")
    j3 = S.add("3jca", f"{mem['o.']} {mem['prPair']} {mem['prRec']}")

    def ps(f, g):
        return (f"( ( {f} o. {g} ) e. {RP} /\\ ( {f} prPair {g} ) e. {RP} "
                f"/\\ ( {f} prRec {g} ) e. {RP} )")
    rr = S.add("ralrimiva", j3, f"|- ( a e. NN0 -> A. b e. NN0 "
               f"{ps(Pa, Pb)} )")
    hs = []
    for op, lab in (("o.", "coeq2"), ("prPair", "oveq2"),
                    ("prRec", "oveq2")):
        h = S.add(lab, "", f"|- ( g = {Pb} -> ( {Pa} {op} g ) = "
                  f"( {Pa} {op} {Pb} ) )")
        hs.append(S.add("eleq1d", h, f"|- ( g = {Pb} -> ( ( {Pa} {op} g ) "
                        f"e. {RP} <-> ( {Pa} {op} {Pb} ) e. {RP} ) )"))
    hb = S.add("3anbi123d", " ".join(hs))
    rn = S.add("ralrn", hb, f"|- ( PREval Fn NN0 -> ( A. g e. {RP} "
               f"{ps(Pa, 'g')} <-> A. b e. NN0 {ps(Pa, Pb)} ) )")
    rb = S.add("ax-mp", f"{fn} {rn}")
    inner = S.add("sylibr", f"{rr} {rb}")
    # Minimization.
    a0 = S.add("id", "", "|- ( a e. NN0 -> a e. NN0 )")
    a1 = S.via("syl", a0, "peano2nn0", "( a e. NN0 -> ( a + 1 ) e. NN0 )")
    n4a = S.a1("a e. NN0", "4nn0", "4 e. NN0")
    ma = S.add("nn0mulcld", f"{n4a} {a1}")
    code = "( ( 4 x. ( a + 1 ) ) + 3 )"
    cn = S.add("nn0addcld", f"{ma} " + S.a1("a e. NN0", "3nn0", "3 e. NN0"))
    fna = S.a1("a e. NN0", "prevalfn", "PREval Fn NN0")
    fr = S.via("syl2anc", f"{fna} {cn}", "fnfvelrn",
               f"( ( PREval Fn NN0 /\\ {code} e. NN0 ) -> "
               f"( PREval ` {code} ) e. {RP} )")
    ev = S.add("prevalmin", "", f"|- ( a e. NN0 -> ( PREval ` {code} ) = "
               f"( prMin ` {Pa} ) )")
    mn = S.add("eqeltrrd", f"{ev} {fr}")
    both = S.add("jca", f"{mn} {inner}")
    rg = S.add("rgen", both)

    def psf(f):
        return f"( ( prMin ` {f} ) e. {RP} /\\ A. g e. {RP} {ps(f, 'g')} )"
    C = f"f = {Pa}"
    a = S.add("fveq2", "", f"|- ( {C} -> ( prMin ` f ) = ( prMin ` {Pa} ) )")
    ha = S.add("eleq1d", a, f"|- ( {C} -> ( ( prMin ` f ) e. {RP} <-> "
               f"( prMin ` {Pa} ) e. {RP} ) )")
    hs = []
    for op, lab in (("o.", "coeq1"), ("prPair", "oveq1"),
                    ("prRec", "oveq1")):
        h = S.add(lab, "", f"|- ( {C} -> ( f {op} g ) = ( {Pa} {op} g ) )")
        hs.append(S.add("eleq1d", h, f"|- ( {C} -> ( ( f {op} g ) e. {RP} "
                        f"<-> ( {Pa} {op} g ) e. {RP} ) )"))
    h3 = S.add("3anbi123d", " ".join(hs))
    hr = S.add("ralbidv", h3, f"|- ( {C} -> ( A. g e. {RP} {ps('f', 'g')} "
               f"<-> A. g e. {RP} {ps(Pa, 'g')} ) )")
    hf = S.add("anbi12d", f"{ha} {hr}")
    rn = S.add("ralrn", hf, f"|- ( PREval Fn NN0 -> ( A. f e. {RP} "
               f"{psf('f')} <-> A. a e. NN0 {psf(Pa)} ) )")
    rb = S.add("ax-mp", f"{fn} {rn}")
    allf = S.add("mpbir", f"{rg} {rb}")
    c01 = S.add("pm3.2i", f"{bs[0]} {bs[1]}")
    c23 = S.add("pm3.2i", f"{bs[2]} {bs[3]}")
    c3 = S.add("3pm3.2i", f"{c01} {c23} {allf}")
    pe = S.add("fnex", "", "|- ( ( PREval Fn NN0 /\\ NN0 e. _V ) -> "
               "PREval e. _V )")
    pv = S.add("mp2an", f"{fn} {S.add('nn0ex', '')} {pe}")
    rx = S.add("rnex", pv, f"|- {RP} e. _V")
    pm = S.add("partrecmin", "", f"|- ( ( {RP} e. _V /\\ ( ( {ZF} e. {RP} "
               f"/\\ {SF} e. {RP} ) /\\ ( NC1st e. {RP} /\\ NC2nd e. {RP} ) "
               f"/\\ A. f e. {RP} {psf('f')} ) ) -> PartRec C_ {RP} )")
    S.add("mp2an", f"{rx} {c3} {pm}")
    return thm("partrecsspreval", "Every partial recursive function has a "
               "code:  the range of ` PREval ` contains the basic functions "
               "and is closed under the operations, so it contains "
               "` PartRec ` by ~ partrecmin .", f"|- PartRec C_ {RP}",
               S.steps, ["$d a b f g $.", "$d f g n $."])


def rnthm():
    S = Steps()
    a = S.via("ax-mp", S.add("prevalf", ""), "frn",
              f"( PREval : NN0 --> PartRec -> {RP} C_ PartRec )")
    S.add("eqssi", f"{a} " + S.add("partrecsspreval", ""))
    return thm("prevalrn", "The functions coded by nonnegative integers are "
               "exactly the partial recursive functions.",
               f"|- {RP} = PartRec", S.steps)


def fothm():
    S = Steps()
    a = S.add("prevalf", "")
    b = S.add("prevalrn", "")
    c = S.add("dffo2", "", "|- ( PREval : NN0 -onto-> PartRec <-> ( PREval "
              f": NN0 --> PartRec /\\ {RP} = PartRec ) )")
    S.add("mpbir2an", f"{a} {b} {c}")
    return thm("prevalfo", "` PREval ` maps the codes onto the partial "
               "recursive functions.", "|- PREval : NN0 -onto-> PartRec",
               S.steps)


CODEB = "( F e. PartRec <-> E. c e. NN0 F = ( PREval ` c ) )"


def codebthm():
    S = Steps()
    fn = S.add("prevalfn", "")
    fv = S.add("fvelrnb", "", f"|- ( PREval Fn NN0 -> ( F e. {RP} <-> "
               "E. c e. NN0 ( PREval ` c ) = F ) )")
    b1 = S.add("ax-mp", f"{fn} {fv}")
    ec = S.add("eqcom", "", "|- ( ( PREval ` c ) = F <-> F = "
               "( PREval ` c ) )")
    b2 = S.add("rexbii", ec, "|- ( E. c e. NN0 ( PREval ` c ) = F <-> "
               "E. c e. NN0 F = ( PREval ` c ) )")
    b3 = S.add("bitri", f"{b1} {b2}")
    b4 = S.add("eleq2i", S.add("prevalrn", ""), f"|- ( F e. {RP} <-> "
               "F e. PartRec )")
    S.add("bitr3i", f"{b4} {b3}")
    return thm("partreccodeb", "A function is partial recursive if and only "
               "if it has a code.  The statement is the same as in Mathlib "
               "up to the coding of programs by numbers.", f"|- {CODEB}",
               S.steps, ["$d c F $."], lean="Nat.Partrec.Code.exists__code",
               module="Mathlib.Computability.PartrecCode", infra=False)


def codethm():
    S = Steps()
    S.add("biimpi", S.add("partreccodeb", "", f"|- {CODEB}"))
    return thm("partreccode", "Every partial recursive function has a code.",
               "|- ( F e. PartRec -> E. c e. NN0 F = ( PREval ` c ) )",
               S.steps, ["$d c F $."])


def ctbthm():
    S = Steps()
    a = S.add("nn0ex", "")
    b = S.add("prevalfo", "")
    c = S.add("fodomg", "", "|- ( NN0 e. _V -> ( PREval : NN0 -onto-> "
              "PartRec -> PartRec ~<_ NN0 ) )")
    d = S.add("mp2", f"{a} {b} {c}")
    e = S.add("entri", f"{S.add('nn0ennn', '')} {S.add('nnenom', '')}",
              "|- NN0 ~~ _om")
    f = S.add("domentr", "", "|- ( ( PartRec ~<_ NN0 /\\ NN0 ~~ _om ) -> "
              "PartRec ~<_ _om )")
    S.add("mp2an", f"{d} {e} {f}")
    return thm("partrecctb", "There are only countably many partial "
               "recursive functions.", "|- PartRec ~<_ _om", S.steps)


def nssthm():
    X = "( NN0 ^m NN0 )"
    S = Steps()
    om = S.add("omex", "")
    a = S.add("canth2", om, "|- _om ~< ~P _om")
    b = S.add("pw2en", om, "|- ~P _om ~~ ( 2o ^m _om )")
    c = S.add("mp2an", f"{a} {b} " + S.add(
        "sdomentr", "", "|- ( ( _om ~< ~P _om /\\ ~P _om ~~ ( 2o ^m _om ) ) "
        "-> _om ~< ( 2o ^m _om ) )"))
    d0 = S.via("ax-mp", S.add("2onn", ""), "nnsdom", "( 2o e. _om -> "
               "2o ~< _om )")
    d = S.via("ax-mp", d0, "sdomdom", "( 2o ~< _om -> 2o ~<_ _om )")
    e = S.via("ax-mp", d, "mapdom1", "( 2o ~<_ _om -> ( 2o ^m _om ) ~<_ "
              "( _om ^m _om ) )")
    f = S.add("mp2an", f"{c} {e} " + S.add(
        "sdomdomtr", "", "|- ( ( _om ~< ( 2o ^m _om ) /\\ ( 2o ^m _om ) ~<_ "
        "( _om ^m _om ) ) -> _om ~< ( _om ^m _om ) )"))
    g0 = S.add("entri", f"{S.add('nn0ennn', '')} {S.add('nnenom', '')}",
               "|- NN0 ~~ _om")
    g = S.via("ax-mp", g0, "ensym", "( NN0 ~~ _om -> _om ~~ NN0 )")
    h = S.add("mp2an", f"{g} {g} " + S.add(
        "mapen", "", f"|- ( ( _om ~~ NN0 /\\ _om ~~ NN0 ) -> ( _om ^m _om ) "
        f"~~ {X} )"))
    i = S.add("mp2an", f"{f} {h} " + S.add(
        "sdomentr", "", f"|- ( ( _om ~< ( _om ^m _om ) /\\ ( _om ^m _om ) ~~ "
        f"{X} ) -> _om ~< {X} )"))
    j = S.via("ax-mp", S.add("partrecex", ""), "ssdomg",
              f"( PartRec e. _V -> ( {X} C_ PartRec -> {X} ~<_ PartRec ) )")
    k = S.add("sylancl", f"{j} {S.add('partrecctb', '')} " + S.add(
        "domtr", "", f"|- ( ( {X} ~<_ PartRec /\\ PartRec ~<_ _om ) -> "
        f"{X} ~<_ _om )"))
    l = S.via("syl", k, "domnsym", f"( {X} ~<_ _om -> -. _om ~< {X} )")
    S.add("mt2", f"{i} {l}")
    return thm("mapnn0nsspartrec", "Not every function from the nonnegative "
               "integers to themselves is partial recursive:  there are only "
               "countably many partial recursive functions ( ~ partrecctb ) "
               "but uncountably many such functions.",
               f"|- -. {X} C_ PartRec", S.steps)


ALL = [
    modlem(),
    fllem(),
    decomp(),
    ltlem(),
    fnthm(),
    valthm(),
    compthm(),
    basethm("0", "preval0", ZF, "the zero function"),
    basethm("1", "preval1", SF, "the successor function"),
    basethm("2", "preval2", "NC1st", "the first unpairing function "
            "` NC1st `"),
    basethm("3", "preval3", "NC2nd", "the second unpairing function "
            "` NC2nd `"),
    pairthm("prevalpair", "0", "prPair", "four times one more than the "
            "pair of ` A ` and ` B ` is the pairing of the functions "
            "coded by ` A ` and ` B `"),
    pairthm("prevalco", "1", "o.", "one more than four times one more "
            "than the pair of ` A ` and ` B ` is the composition of the "
            "functions coded by ` A ` and ` B `"),
    pairthm("prevalrec", "2", "prRec", "two more than four times one more "
            "than the pair of ` A ` and ` B ` is the primitive recursion of "
            "the functions coded by ` A ` and ` B `"),
    pairthm("prevalmin", "3", "prMin", "three more than four times "
            "` ( A + 1 ) ` is the minimization of the function coded by "
            "` A `"),
    lt4thm(),
    prthm(),
    fthm(),
    ssthm(),
    rnthm(),
    fothm(),
    codebthm(),
    codethm(),
    ctbthm(),
    nssthm(),
]
