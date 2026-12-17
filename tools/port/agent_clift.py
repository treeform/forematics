"""Recursion equations for lifting and substitution of lambda terms."""
AUTHOR = "opus"
INFRA = (
    "This is set.mm infrastructure for codes of lambda terms, with no Lean "
    "counterpart."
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
    if k == "br":
        return f"{R(t[1])} {R(t[2])} {R(t[3])}"
    if k == "mpt":
        return f"( {t[1]} e. {R(t[2])} |-> {R(t[3])} )"
    if k == "mpo":
        return f"( {t[1]} e. {R(t[2])} , {t[3]} e. {R(t[4])} |-> {R(t[5])} )"
    if k == "csb":
        return f"[_ {R(t[1])} / {t[2]} ]_ {R(t[3])}"
    raise ValueError(k)


def sub(t, m):
    """Replaces subterms whose rendering is a key of ` m ` ."""
    if R(t) in m:
        return m[R(t)]
    if isinstance(t, str):
        return t
    if t[0] == "mpt":
        return ("mpt", t[1], sub(t[2], m), sub(t[3], m))
    if t[0] == "mpo":
        return ("mpo", t[1], sub(t[2], m), t[3], sub(t[4], m),
                sub(t[5], m))
    if t[0] == "csb":
        return ("csb", sub(t[1], m), t[2], sub(t[3], m))
    return (t[0],) + tuple(sub(x, m) for x in t[1:])


WFF = ("eq", "br")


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
        name of a step proving the equality.  Returns the new term and the
        step name, or the old term and None when nothing changes.
        """
        key = R(t)
        if key in m:
            return m[key]
        if isinstance(t, str):
            return t, None
        k = t[0]
        if k == "mpt":
            body, s = self.cong(ctx, t[3], m)
            if s is None:
                return t, None
            new = ("mpt", t[1], t[2], body)
            return new, self.add("mpteq2dv", s, self.eqf(ctx, t, new))
        if k == "mpo":
            body, s = self.cong(ctx, t[5], m)
            if s is None:
                return t, None
            new = ("mpo", t[1], t[2], t[3], t[4], body)
            return new, self.add("mpoeq3dv", s, self.eqf(ctx, t, new))
        if k == "ov":
            parts = [t[2], t[1], t[3]]
        elif k == "fv":
            parts = [t[1], t[2]]
        elif k == "if":
            parts = [t[1], t[2], t[3]]
        elif k == "eq":
            parts = [t[1], t[2]]
        elif k == "br":
            parts = [t[1], t[3]]
        res = [self.cong(ctx, p, m) for p in parts]
        if all(s is None for _, s in res):
            return t, None
        if k == "ov":
            new = ("ov", res[1][0], res[0][0], res[2][0])
            if res[0][1] is None:
                res = res[1:]
                ref = "oveq12d"
            else:
                ref = "oveq123d"
        elif k == "fv":
            new = ("fv", res[0][0], res[1][0])
            if res[0][1] is None:
                res = res[1:]
                ref = "fveq2d"
            else:
                ref = "fveq12d"
        elif k == "if":
            new = ("if", res[0][0], res[1][0], res[2][0])
            ref = "ifbieq12d"
        elif k == "eq":
            new = ("eq", res[0][0], res[1][0])
            ref = "eqeq12d"
        else:
            new = ("br", res[0][0], t[2], res[1][0])
            ref = "breq12d"
        names = []
        olds = [p for p in parts]
        if k == "ov" and ref == "oveq12d":
            olds = olds[1:]
        if k == "fv" and ref == "fveq2d":
            olds = olds[1:]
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


def thm(label, text, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(label=label, lean=None, text=f"{text}  {INFRA}", hyps=[],
               concl=concl, steps=steps)
    if dv:
        out["dvlines"] = dv
    return out


# Arithmetic modulo 3.

def modlem():
    """( ( Q e. NN0 /\\ R e. NN0 /\\ R < 3 ) -> ( ( ( 3 x. Q ) + R ) mod 3 ) = R )"""
    P = "( Q e. NN0 /\\ R e. NN0 /\\ R < 3 )"
    S = Steps()
    q = S.add("simp1", "", f"|- ( {P} -> Q e. NN0 )")
    r = S.add("simp2", "", f"|- ( {P} -> R e. NN0 )")
    lt = S.add("simp3", "", f"|- ( {P} -> R < 3 )")
    qc = S.add("nn0cnd", q)
    rc = S.add("nn0cnd", r)
    c3 = S.a1(P, "3cn", "3 e. CC")
    mc = S.add("mulcomd", f"{c3} {qc}")
    a = S.add("oveq1d", mc, f"|- ( {P} -> ( ( 3 x. Q ) + R ) = "
              "( ( Q x. 3 ) + R ) )")
    qm = S.add("mulcld", f"{qc} {c3}")
    b = S.add("addcomd", f"{qm} {rc}")
    e1 = S.add("eqtrd", f"{a} {b}")
    e2 = S.add("oveq1d", e1, f"|- ( {P} -> ( ( ( 3 x. Q ) + R ) mod 3 ) = "
               "( ( R + ( Q x. 3 ) ) mod 3 ) )")
    rr = S.add("nn0red", r)
    rp = S.a1(P, "3rp", "3 e. RR+")
    qz = S.add("nn0zd", q)
    cy = S.add("modcyc", "", "|- ( ( R e. RR /\\ 3 e. RR+ /\\ Q e. ZZ ) -> "
               "( ( R + ( Q x. 3 ) ) mod 3 ) = ( R mod 3 ) )")
    e3 = S.add("syl3anc", f"{rr} {rp} {qz} {cy}")
    g = S.add("nn0ge0d", r)
    j1 = S.add("jca", f"{rr} {rp}")
    j2 = S.add("jca", f"{g} {lt}")
    md = S.add("modid", "", "|- ( ( ( R e. RR /\\ 3 e. RR+ ) /\\ "
               "( 0 <_ R /\\ R < 3 ) ) -> ( R mod 3 ) = R )")
    e4 = S.add("syl2anc", f"{j1} {j2} {md}")
    e5 = S.add("eqtrd", f"{e2} {e3}")
    S.add("eqtrd", f"{e5} {e4}")
    return thm(
        "nn0mod3lem",
        "The remainder of ` ( ( 3 x. Q ) + R ) ` modulo 3 is ` R ` when "
        "` R ` is 0, 1 or 2.  Lemma for ~ nn0mod3a , ~ nn0mod3b and "
        "~ nn0mod3c .",
        f"|- ( {P} -> ( ( ( 3 x. Q ) + R ) mod 3 ) = R )", S.steps)


def fllem():
    P = "( Q e. NN0 /\\ R e. NN0 /\\ R < 3 )"
    S = Steps()
    q = S.add("simp1", "", f"|- ( {P} -> Q e. NN0 )")
    r = S.add("simp2", "", f"|- ( {P} -> R e. NN0 )")
    lt = S.add("simp3", "", f"|- ( {P} -> R < 3 )")
    qc = S.add("nn0cnd", q)
    rc = S.add("nn0cnd", r)
    c3 = S.a1(P, "3cn", "3 e. CC")
    n3 = S.a1(P, "3ne0", "3 =/= 0")
    mc = S.add("mulcomd", f"{c3} {qc}")
    a = S.add("oveq1d", mc, f"|- ( {P} -> ( ( 3 x. Q ) + R ) = "
              "( ( Q x. 3 ) + R ) )")
    d1 = S.add("oveq1d", a, f"|- ( {P} -> ( ( ( 3 x. Q ) + R ) / 3 ) = "
               "( ( ( Q x. 3 ) + R ) / 3 ) )")
    d2 = S.add("muldivdid", f"{qc} {c3} {rc} {n3}")
    d = S.add("eqtrd", f"{d1} {d2}")
    f1 = S.add("fveq2d", d, f"|- ( {P} -> ( |_ ` ( ( ( 3 x. Q ) + R ) / 3 "
               ") ) = ( |_ ` ( Q + ( R / 3 ) ) ) )")
    rr = S.add("nn0red", r)
    r3 = S.a1(P, "3re", "3 e. RR")
    rd = S.add("redivcld", f"{rr} {r3} {n3}")
    qz = S.add("nn0zd", q)
    fz = S.add("flzadd", "", "|- ( ( Q e. ZZ /\\ ( R / 3 ) e. RR ) -> "
               "( |_ ` ( Q + ( R / 3 ) ) ) = ( Q + ( |_ ` ( R / 3 ) ) ) )")
    f2 = S.add("syl2anc", f"{qz} {rd} {fz}")
    nn3 = S.a1(P, "3nn", "3 e. NN")
    df = S.add("divfl0", "", "|- ( ( R e. NN0 /\\ 3 e. NN ) -> "
               "( R < 3 <-> ( |_ ` ( R / 3 ) ) = 0 ) )")
    f3b = S.add("syl2anc", f"{r} {nn3} {df}")
    f3 = S.add("mpbid", f"{lt} {f3b}")
    f4 = S.add("oveq2d", f3, f"|- ( {P} -> ( Q + ( |_ ` ( R / 3 ) ) ) = "
               "( Q + 0 ) )")
    f5 = S.add("addridd", qc)
    e1 = S.add("eqtrd", f"{f1} {f2}")
    e2 = S.add("eqtrd", f"{e1} {f4}")
    S.add("eqtrd", f"{e2} {f5}")
    return thm(
        "nn0fl3lem",
        "The integer third of ` ( ( 3 x. Q ) + R ) ` is ` Q ` when ` R ` "
        "is 0, 1 or 2.  Lemma for ~ nn0fl3a , ~ nn0fl3b and ~ nn0fl3c .",
        f"|- ( {P} -> ( |_ ` ( ( ( 3 x. Q ) + R ) / 3 ) ) = Q )", S.steps)


def inst(label, kind, r, name):
    """Specializes ` nn0mod3lem ` or ` nn0fl3lem ` to ` R ` = 0, 1 or 2."""
    P = "Q e. NN0"
    S = Steps()
    q = S.add("id", "", f"|- ( {P} -> {P} )")
    nn = {"0": "0nn0", "1": "1nn0", "2": "2nn0"}[r]
    lt = {"0": "3pos", "1": "1lt3", "2": "2lt3"}[r]
    a = S.a1(P, nn, f"{r} e. NN0")
    b = S.a1(P, lt, f"{r} < 3")
    j = S.add("3jca", f"{q} {a} {b}")
    if kind == "mod":
        lhs = f"( ( ( 3 x. Q ) + {r} ) mod 3 )"
        rhs = r
        lem = "nn0mod3lem"
    else:
        lhs = f"( |_ ` ( ( ( 3 x. Q ) + {r} ) / 3 ) )"
        rhs = "Q"
        lem = "nn0fl3lem"
    e = S.via("syl", j, lem, f"( ( Q e. NN0 /\\ {r} e. NN0 /\\ {r} < 3 ) "
              f"-> {lhs} = {rhs} )")
    if r == "0":
        qc = S.add("nn0cnd", q)
        c3 = S.a1(P, "3cn", "3 e. CC")
        mc = S.add("mulcld", f"{c3} {qc}")
        z = S.add("addridd", mc)
        if kind == "mod":
            new = "( ( 3 x. Q ) mod 3 )"
            w = S.add("oveq1d", z, f"|- ( {P} -> {lhs} = {new} )")
        else:
            new = "( |_ ` ( ( 3 x. Q ) / 3 ) )"
            w1 = S.add("oveq1d", z, f"|- ( {P} -> ( ( ( 3 x. Q ) + 0 ) / 3 )"
                       " = ( ( 3 x. Q ) / 3 ) )")
            w = S.add("fveq2d", w1, f"|- ( {P} -> {lhs} = {new} )")
        S.add("eqtr3d", f"{w} {e}")
        lhs = new
    word = {"0": "a multiple of 3", "1": "one more than a multiple of 3",
            "2": "two more than a multiple of 3"}[r]
    if kind == "mod":
        text = f"The remainder modulo 3 of {word}."
    else:
        text = f"The integer third of {word}."
    return thm(label, text, f"|- ( {P} -> {lhs} = {rhs} )", S.steps)


def cases():
    P = "N e. NN0"
    F = "( |_ ` ( N / 3 ) )"
    S = Steps()
    n = S.add("id", "", f"|- ( {P} -> {P} )")
    nr = S.add("nn0red", n)
    rp = S.a1(P, "3rp", "3 e. RR+")
    fp = S.add("flpmodeq", "", f"|- ( ( N e. RR /\\ 3 e. RR+ ) -> "
               f"( ( {F} x. 3 ) + ( N mod 3 ) ) = N )")
    e = S.add("syl2anc", f"{nr} {rp} {fp}")
    nn3 = S.a1(P, "3nn", "3 e. NN")
    fd = S.add("fldivnn0", "", f"|- ( ( N e. NN0 /\\ 3 e. NN ) -> {F} e. NN0 )")
    fz = S.add("syl2anc", f"{n} {nn3} {fd}")
    fc = S.add("nn0cnd", fz)
    c3 = S.a1(P, "3cn", "3 e. CC")
    mc = S.add("mulcomd", f"{fc} {c3}")
    e2 = S.add("oveq1d", mc, f"|- ( {P} -> ( ( {F} x. 3 ) + ( N mod 3 ) ) "
               f"= ( ( 3 x. {F} ) + ( N mod 3 ) ) )")
    E = S.add("eqtr3d", f"{e} {e2}")
    nz = S.add("nn0zd", n)
    zm = S.add("zmodfzo", "", "|- ( ( N e. ZZ /\\ 3 e. NN ) -> ( N mod 3 ) "
               "e. ( 0 ..^ 3 ) )")
    m = S.add("syl2anc", f"{nz} {nn3} {zm}")
    mt = S.add("eleqtrdi", f"{m} " + S.add("fzo0to3tp", ""))
    tp = S.add("eltpi", "", "|- ( ( N mod 3 ) e. { 0 , 1 , 2 } -> "
               "( ( N mod 3 ) = 0 \\/ ( N mod 3 ) = 1 \\/ ( N mod 3 ) = 2 ) )")
    o = S.add("syl", f"{mt} {tp}")
    M = f"( 3 x. {F} )"
    mcl = S.add("mulcld", f"{c3} {fc}")
    z = S.add("addridd", mcl)
    imps = []
    for r in "012":
        C = f"( {P} /\\ ( N mod 3 ) = {r} )"
        b = S.add("adantr", E, f"|- ( {C} -> N = ( {M} + ( N mod 3 ) ) )")
        s = S.add("simpr", "", f"|- ( {C} -> ( N mod 3 ) = {r} )")
        ov = S.add("oveq2d", s, f"|- ( {C} -> ( {M} + ( N mod 3 ) ) = "
                   f"( {M} + {r} ) )")
        g = S.add("eqtrd", f"{b} {ov}")
        if r == "0":
            zz = S.add("adantr", z, f"|- ( {C} -> ( {M} + 0 ) = {M} )")
            g = S.add("eqtrd", f"{g} {zz}")
        imps.append(S.add("ex", g))
    rhs = f"( N = {M} \\/ N = ( {M} + 1 ) \\/ N = ( {M} + 2 ) )"
    im = S.add("3orim123d", " ".join(imps),
               f"|- ( {P} -> ( ( ( N mod 3 ) = 0 \\/ ( N mod 3 ) = 1 \\/ "
               f"( N mod 3 ) = 2 ) -> {rhs} ) )")
    S.add("mpd", f"{o} {im}")
    return thm(
        "nn0mod3cases",
        "Every nonnegative integer is a multiple of 3, one more or two more "
        "than one, where the multiplier is its integer third.",
        f"|- ( {P} -> {rhs} )", S.steps)


def fl3cl():
    S = Steps()
    a = S.add("3nn", "")
    S.add("fldivnn0", "", "|- ( ( N e. NN0 /\\ 3 e. NN ) -> "
          "( |_ ` ( N / 3 ) ) e. NN0 )", name="b")
    S.add("mpan2", f"{a} b")
    return thm(
        "nn0fl3cl", "The integer third of a nonnegative integer is a "
        "nonnegative integer.  Special case of ~ fldivnn0 .",
        "|- ( N e. NN0 -> ( |_ ` ( N / 3 ) ) e. NN0 )", S.steps)


def ltlem():
    P = "( Q e. NN0 /\\ R e. NN )"
    S = Steps()
    q = S.add("simpl", "", f"|- ( {P} -> Q e. NN0 )")
    r = S.add("simpr", "", f"|- ( {P} -> R e. NN )")
    qr = S.add("nn0red", q)
    r3 = S.a1(P, "3re", "3 e. RR")
    m = S.add("remulcld", f"{r3} {qr}")
    rr = S.add("nnred", r)
    t = S.add("readdcld", f"{m} {rr}")
    g = S.add("nn0ge0d", q)
    o = S.a1(P, "1le3", "1 <_ 3")
    le = S.add("lemulge12d", f"{qr} {r3} {g} {o}")
    p = S.add("nngt0d", r)
    ap = S.add("ltaddposd", f"{rr} {m}")
    lt = S.add("mpbid", f"{p} {ap}")
    S.add("lelttrd", f"{qr} {m} {t} {le} {lt}")
    return thm(
        "lliftlemlt",
        "A nonnegative integer is less than the code of a compound lambda "
        "term built from it.",
        f"|- ( {P} -> Q < ( ( 3 x. Q ) + R ) )", S.steps)


def ctorlem(label, df, var, body, what):
    """Value of ` LVar ` or ` LAbs ` from its definition."""
    S = Steps()
    if label == "lliftlemvar":
        a = S.add("oveq2", "", f"|- ( {var} = N -> ( 3 x. {var} ) = "
                  "( 3 x. N ) )")
        val = "( 3 x. N )"
        arg = "N"
    else:
        a0 = S.add("oveq2", "", f"|- ( {var} = A -> ( 3 x. {var} ) = "
                   "( 3 x. A ) )")
        a = S.add("oveq1d", a0, f"|- ( {var} = A -> ( ( 3 x. {var} ) + 2 ) "
                  "= ( ( 3 x. A ) + 2 ) )")
        val = "( ( 3 x. A ) + 2 )"
        arg = "A"
    v = S.add("ovex", "", f"|- {val} e. _V")
    S.add("fvmpt", f"{a} {S.add(df, '', DFS[df])} {v}")
    return thm(label, f"The value of {what}.  Lemma for the recursion "
               "equations of ~ df-llift and ~ df-lsub .",
               f"|- ( {arg} e. NN0 -> ( {body} ` {arg} ) = {val} )", S.steps,
               [f"$d {var} {arg} $."])


# The recursion steps of df-llift and df-lsub.

def fl(x):
    return ("fv", "|_", ("ov", x, "/", "3"))


TM = ("ov", "t", "mod", "3")
LLB = ("mpt", "c", "NN0", (
    "if", ("eq", TM, "0"),
    ("fv", "LVar", ("if", ("br", "q", "<", "c"), "q", ("ov", "q", "+", "1"))),
    ("if", ("eq", TM, "1"),
     ("ov", ("fv", ("fv", "h", ("fv", "NC1st", "q")), "c"), "LApp",
      ("fv", ("fv", "h", ("fv", "NC2nd", "q")), "c")),
     ("fv", "LAbs", ("fv", ("fv", "h", "q"), ("ov", "c", "+", "1"))))))
LSB = ("mpo", "k", "NN0", "u", "NN0", (
    "if", ("eq", TM, "0"),
    ("if", ("br", "q", "<", "k"), "t",
     ("if", ("eq", "q", "k"), "u", ("fv", "LVar", ("ov", "q", "-", "1")))),
    ("if", ("eq", TM, "1"),
     ("ov", ("ov", "k", ("fv", "h", ("fv", "NC1st", "q")), "u"), "LApp",
      ("ov", "k", ("fv", "h", ("fv", "NC2nd", "q")), "u")),
     ("fv", "LAbs", ("ov", ("ov", "k", "+", "1"), ("fv", "h", "q"),
                     ("fv", ("fv", "LLift", "u"), "0"))))))


def dfrec(F, body):
    return (f"|- {F} = frecs ( < , NN0 , ( t e. _V , h e. _V |-> "
            f"[_ {R(fl('t'))} / q ]_ {R(body)} ) )")


DFS = {
    "df-lvar": "|- LVar = ( n e. NN0 |-> ( 3 x. n ) )",
    "df-labs": "|- LAbs = ( x e. NN0 |-> ( ( 3 x. x ) + 2 ) )",
    "df-llift": dfrec("LLift", LLB),
    "df-lsub": dfrec("LSub", LSB),
}


DVS = {"df-llift": "$d c h q t $.", "df-lsub": "$d h k q t u $."}


def res(F, T):
    return f"( {F} |` ( 0 ..^ {T} ) )"


def mapping(body, F, T):
    """The value of the recursion step at ` T ` ."""
    return sub(body, {"t": T, "q": R(fl(T)), "h": res(F, T)})


def valthm(label, F, body, df, dv, what):
    T = "T"
    H = res(F, T)
    P0 = f"( t = T /\\ h = {H} )"
    P1 = f"( {P0} /\\ q = {R(fl('t'))} )"
    S = Steps()
    st = S.add("simpll", "", f"|- ( {P1} -> t = T )")
    sh = S.add("simplr", "", f"|- ( {P1} -> h = {H} )")
    sq0 = S.add("simpr", "", f"|- ( {P1} -> q = {R(fl('t'))} )")
    sd = S.add("oveq1d", st, f"|- ( {P1} -> ( t / 3 ) = ( T / 3 ) )")
    sf = S.add("fveq2d", sd, f"|- ( {P1} -> {R(fl('t'))} = {R(fl('T'))} )")
    sq = S.add("eqtrd", f"{sq0} {sf}")
    D, sb = S.cong(P1, body, {"t": ("T", st), "h": (H, sh),
                              "q": (R(fl("T")), sq)})
    assert R(D) == R(mapping(body, F, T))
    ex = S.add("fvexd", "", f"|- ( {P0} -> {R(fl('t'))} e. _V )")
    cs = S.add("csbied", f"{ex} {sb}")
    dd = S.add(df, "", DFS[df])
    v = S.add("nn0frecsval", f"{dd} {cs}",
              f"|- ( ( T e. NN0 /\\ {R(D)} e. _V ) -> ( {F} ` T ) = {R(D)} )")
    if body[0] == "mpt":
        ne = S.add("nn0ex", "")
        de = S.add("mptex", ne, f"|- {R(D)} e. _V")
    else:
        ne = S.add("nn0ex", "")
        de = S.add("mpoex", f"{ne} {ne}", f"|- {R(D)} e. _V")
    S.add("mpan2", f"{de} {v}")
    return thm(label, f"The value of {what} at a term ` T ` , unfolded from "
               f"its definition ~ {df} with ~ nn0frecsval .",
               f"|- ( T e. NN0 -> ( {F} ` T ) = {R(D)} )", S.steps, dv)


def exsteps(S, ctx, t):
    """Proves ` ( ctx -> t e. _V ) ` for an if tree of values."""
    if t[0] == "if":
        a = exsteps(S, ctx, t[2])
        b = exsteps(S, ctx, t[3])
        return S.add("ifexd", f"{a} {b}", f"|- ( {ctx} -> {R(t)} e. _V )")
    if t[0] == "fv":
        return S.add("fvexd", "", f"|- ( {ctx} -> {R(t)} e. _V )")
    if t[0] == "ov":
        return S.add("ovexd", "", f"|- ( {ctx} -> {R(t)} e. _V )")
    return EXS[R(t)]


EXS = {}


def lliftlemval():
    P = "( T e. NN0 /\\ C e. NN0 )"
    S = Steps()
    t = S.add("simpl", "", f"|- ( {P} -> T e. NN0 )")
    c = S.add("simpr", "", f"|- ( {P} -> C e. NN0 )")
    D = mapping(LLB, "LLift", "T")
    v = S.via("syl", t, "lliftval", f"( T e. NN0 -> ( LLift ` T ) = {R(D)} )")
    C1 = f"( {P} /\\ c = C )"
    sc = S.add("simpr", "", f"|- ( {C1} -> c = C )")
    E, se = S.cong(C1, D[3], {"c": ("C", sc)})
    ex = exsteps(S, P, E)
    S.add("fvmptd", f"{v} {se} {c} {ex}")
    return thm(
        "lliftlemval", "The value of ~ df-llift at a term and a cutoff.  "
        "Lemma for ~ lliftvar , ~ lliftabs and ~ lliftapplem .",
        f"|- ( {P} -> ( ( LLift ` T ) ` C ) = {R(E)} )", S.steps,
        ["$d c C $.", "$d c T $."])


def lsublemval():
    P = "( T e. NN0 /\\ K e. NN0 /\\ U e. NN0 )"
    S = Steps()
    t = S.add("simp1", "", f"|- ( {P} -> T e. NN0 )")
    k = S.add("simp2", "", f"|- ( {P} -> K e. NN0 )")
    u = S.add("simp3", "", f"|- ( {P} -> U e. NN0 )")
    D = mapping(LSB, "LSub", "T")
    v = S.via("syl", t, "lsubval", f"( T e. NN0 -> ( LSub ` T ) = {R(D)} )")
    C1 = f"( {P} /\\ ( k = K /\\ u = U ) )"
    sk = S.add("simprl", "", f"|- ( {C1} -> k = K )")
    su = S.add("simprr", "", f"|- ( {C1} -> u = U )")
    E, se = S.cong(C1, D[5], {"k": ("K", sk), "u": ("U", su)})
    EXS.clear()
    EXS["T"] = t
    EXS["U"] = u
    ex = exsteps(S, P, E)
    S.add("ovmpod", f"{v} {se} {k} {u} {ex}")
    return thm(
        "lsublemval", "The value of ~ df-lsub at a term, an index and a "
        "term to substitute.  Lemma for ~ lsubvar , ~ lsubabs and "
        "~ lsubapplem .",
        f"|- ( {P} -> ( K ( LSub ` T ) U ) = {R(E)} )", S.steps,
        ["$d k u $.", "$d k T $.", "$d k K $.", "$d k U $.",
         "$d u T $.", "$d u K $.", "$d u U $."])


def lliftE(T, C):
    return sub(mapping(LLB, "LLift", T)[3], {"c": C})


def lsubE(T, K, U):
    return sub(mapping(LSB, "LSub", T)[5], {"k": K, "u": U})


def unfold(S, P, kind, T, args, m):
    """Steps rewriting ` E ` at ` T ` for the case ` m ` = 0, 1 or 2.

    Returns the selected branch tree and the step proving
    ` ( P -> E = branch ) ` .
    """
    E = lliftE(T, *args) if kind == "llift" else lsubE(T, *args)
    M = f"( {T} mod 3 )"
    if m == "0":
        return E[2], S.add("iftrued", MS[m], f"|- ( {P} -> {R(E)} = "
                           f"{R(E[2])} )")
    n0 = S.add("eqnetrd", f"{MS[m]} " + S.a1(
        P, {"1": "ax-1ne0", "2": "2ne0"}[m], f"{m} =/= 0"))
    f0 = S.add("neneqd", n0)
    i0 = S.add("iffalsed", f0, f"|- ( {P} -> {R(E)} = {R(E[3])} )")
    E1 = E[3]
    if m == "1":
        i1 = S.add("iftrued", MS[m], f"|- ( {P} -> {R(E1)} = {R(E1[2])} )")
        return E1[2], S.add("eqtrd", f"{i0} {i1}")
    a = S.a1(P, "1ne2", "1 =/= 2")
    b = S.add("necomd", a)
    n1 = S.add("eqnetrd", f"{MS[m]} {b}")
    f1 = S.add("neneqd", n1)
    i1 = S.add("iffalsed", f1, f"|- ( {P} -> {R(E1)} = {R(E1[3])} )")
    return E1[3], S.add("eqtrd", f"{i0} {i1}")


MS = {}


def ctorcase(kind, case):
    """The var or abs case of LLift or LSub."""
    S = Steps()
    if kind == "llift":
        P = f"( {'N' if case == 'var' else 'A'} e. NN0 /\\ C e. NN0 )"
    else:
        P = f"( {'N' if case == 'var' else 'A'} e. NN0 /\\ K e. NN0 /\\ " \
            "U e. NN0 )"
    X = "N" if case == "var" else "A"
    if kind == "llift":
        x = S.add("simpl", "", f"|- ( {P} -> {X} e. NN0 )")
        c = S.add("simpr", "", f"|- ( {P} -> C e. NN0 )")
        args = ("C",)
    else:
        x = S.add("simp1", "", f"|- ( {P} -> {X} e. NN0 )")
        k = S.add("simp2", "", f"|- ( {P} -> K e. NN0 )")
        u = S.add("simp3", "", f"|- ( {P} -> U e. NN0 )")
        args = ("K", "U")
    n3 = S.a1(P, "3nn0", "3 e. NN0")
    mx = S.add("nn0mulcld", f"{n3} {x}")
    if case == "var":
        T = f"( 3 x. {X} )"
        tn = mx
        ctor = f"( LVar ` {X} )"
        cv = S.via("syl", x, "lliftlemvar",
                   f"( {X} e. NN0 -> ( LVar ` {X} ) = {T} )")
        m = "0"
    else:
        T = f"( ( 3 x. {X} ) + 2 )"
        two = S.a1(P, "2nn0", "2 e. NN0")
        tn = S.add("nn0addcld", f"{mx} {two}")
        ctor = f"( LAbs ` {X} )"
        cv = S.via("syl", x, "lliftlemabs",
                   f"( {X} e. NN0 -> ( LAbs ` {X} ) = {T} )")
        m = "2"
    MS.clear()
    FL = R(fl(T))
    MS[m] = S.via("syl", x, f"nn0mod3{'a' if m == '0' else 'c'}",
                  f"( {X} e. NN0 -> ( {T} mod 3 ) = {m} )")
    fx = S.via("syl", x, f"nn0fl3{'a' if m == '0' else 'c'}",
               f"( {X} e. NN0 -> {FL} = {X} )")
    F = "LLift" if kind == "llift" else "LSub"
    # Left side: replace the constructor by its code.
    if kind == "llift":
        lhs = ("fv", ("fv", "LLift", ctor), "C")
        E = lliftE(T, "C")
        lv = S.via("syl2anc", f"{tn} {c}", "lliftlemval",
                   f"( ( {T} e. NN0 /\\ C e. NN0 ) -> "
                   f"( ( LLift ` {T} ) ` C ) = {R(E)} )")
    else:
        lhs = ("ov", "K", ("fv", "LSub", ctor), "U")
        E = lsubE(T, "K", "U")
        lv = S.via("syl3anc", f"{tn} {k} {u}", "lsublemval",
                   f"( ( {T} e. NN0 /\\ K e. NN0 /\\ U e. NN0 ) -> "
                   f"( K ( LSub ` {T} ) U ) = {R(E)} )")
    _, l1 = S.cong(P, lhs, {ctor: (T, cv)})
    br, ub = unfold(S, P, kind, T, args, m)
    if case == "var":
        mp = {FL: ("N", fx)}
        if kind == "lsub":
            mp[T] = (ctor, S.add("eqcomd", cv))
        new, l4 = S.cong(P, br, mp)
    else:
        HF = f"( {res(F, T)} ` {FL} )"
        h1 = S.add("fveq2d", fx, f"|- ( {P} -> {HF} = ( {res(F, T)} ` A ) )")
        ta = S.a1(P, "2nn", "2 e. NN")
        lt = S.via("syl2anc", f"{x} {ta}", "lliftlemlt",
                   f"( ( A e. NN0 /\\ 2 e. NN ) -> A < {T} )")
        h2 = S.via("syl3anc", f"{tn} {x} {lt}", "nn0frecsres",
                   f"( ( {T} e. NN0 /\\ A e. NN0 /\\ A < {T} ) -> "
                   f"( {res(F, T)} ` A ) = ( {F} ` A ) )")
        h = S.add("eqtrd", f"{h1} {h2}")
        new, l4 = S.cong(P, br, {HF: (f"( {F} ` A )", h)})
    e1 = S.add("eqtrd", f"{l1} {lv}")
    e2 = S.add("eqtrd", f"{e1} {ub}")
    S.add("eqtrd", f"{e2} {l4}")
    return P, R(lhs), R(new), S.steps


def appcase(kind):
    S = Steps()
    if kind == "llift":
        A0 = "( Q e. NN0 /\\ C e. NN0 )"
    else:
        A0 = "( Q e. NN0 /\\ K e. NN0 /\\ U e. NN0 )"
    P = (f"( {A0} /\\ ( ( NC1st ` Q ) e. NN0 /\\ ( NC2nd ` Q ) e. NN0 ) /\\ "
         "( ( NC1st ` Q ) <_ Q /\\ ( NC2nd ` Q ) <_ Q ) )")
    if kind == "llift":
        q = S.add("simp1l", "", f"|- ( {P} -> Q e. NN0 )")
        c = S.add("simp1r", "", f"|- ( {P} -> C e. NN0 )")
        args = ("C",)
    else:
        q = S.add("simp11", "", f"|- ( {P} -> Q e. NN0 )")
        k = S.add("simp12", "", f"|- ( {P} -> K e. NN0 )")
        u = S.add("simp13", "", f"|- ( {P} -> U e. NN0 )")
        args = ("K", "U")
    a1 = S.add("simp2l", "", f"|- ( {P} -> ( NC1st ` Q ) e. NN0 )")
    a2 = S.add("simp2r", "", f"|- ( {P} -> ( NC2nd ` Q ) e. NN0 )")
    b1 = S.add("simp3l", "", f"|- ( {P} -> ( NC1st ` Q ) <_ Q )")
    b2 = S.add("simp3r", "", f"|- ( {P} -> ( NC2nd ` Q ) <_ Q )")
    T = "( ( 3 x. Q ) + 1 )"
    n3 = S.a1(P, "3nn0", "3 e. NN0")
    mq = S.add("nn0mulcld", f"{n3} {q}")
    one = S.a1(P, "1nn0", "1 e. NN0")
    tn = S.add("nn0addcld", f"{mq} {one}")
    MS.clear()
    FL = R(fl(T))
    MS["1"] = S.via("syl", q, "nn0mod3b",
                    f"( Q e. NN0 -> ( {T} mod 3 ) = 1 )")
    fx = S.via("syl", q, "nn0fl3b", f"( Q e. NN0 -> {FL} = Q )")
    F = "LLift" if kind == "llift" else "LSub"
    if kind == "llift":
        E = lliftE(T, "C")
        lhs = f"( ( LLift ` {T} ) ` C )"
        lv = S.via("syl2anc", f"{tn} {c}", "lliftlemval",
                   f"( ( {T} e. NN0 /\\ C e. NN0 ) -> {lhs} = {R(E)} )")
    else:
        E = lsubE(T, "K", "U")
        lhs = f"( K ( LSub ` {T} ) U )"
        lv = S.via("syl3anc", f"{tn} {k} {u}", "lsublemval",
                   f"( ( {T} e. NN0 /\\ K e. NN0 /\\ U e. NN0 ) -> "
                   f"{lhs} = {R(E)} )")
    br, ub = unfold(S, P, kind, T, args, "1")
    qr = S.add("nn0red", q)
    tr = S.add("nn0red", tn)
    on = S.a1(P, "1nn", "1 e. NN")
    qlt = S.via("syl2anc", f"{q} {on}", "lliftlemlt",
                f"( ( Q e. NN0 /\\ 1 e. NN ) -> Q < {T} )")
    mp = {}
    for pr, an, bn in (("NC1st", a1, b1), ("NC2nd", a2, b2)):
        HF = f"( {res(F, T)} ` ( {pr} ` {FL} ) )"
        g1 = S.add("fveq2d", fx, f"|- ( {P} -> ( {pr} ` {FL} ) = "
                   f"( {pr} ` Q ) )")
        h1 = S.add("fveq2d", g1, f"|- ( {P} -> {HF} = "
                   f"( {res(F, T)} ` ( {pr} ` Q ) ) )")
        ar = S.add("nn0red", an)
        lt = S.add("lelttrd", f"{ar} {qr} {tr} {bn} {qlt}")
        h2 = S.via("syl3anc", f"{tn} {an} {lt}", "nn0frecsres",
                   f"( ( {T} e. NN0 /\\ ( {pr} ` Q ) e. NN0 /\\ "
                   f"( {pr} ` Q ) < {T} ) -> "
                   f"( {res(F, T)} ` ( {pr} ` Q ) ) = "
                   f"( {F} ` ( {pr} ` Q ) ) )")
        mp[HF] = (f"( {F} ` ( {pr} ` Q ) )", S.add("eqtrd", f"{h1} {h2}"))
    new, l4 = S.cong(P, br, mp)
    e2 = S.add("eqtrd", f"{lv} {ub}")
    S.add("eqtrd", f"{e2} {l4}")
    return P, lhs, R(new), S.steps


def case(label, kind, cs, text):
    if cs == "app":
        P, lhs, rhs, steps = appcase(kind)
    else:
        P, lhs, rhs, steps = ctorcase(kind, cs)
    return thm(label, text, f"|- ( {P} -> {lhs} = {rhs} )", steps)


def fnthm(label, F, df):
    return thm(label, f"The function ` {F} ` of ~ {df} is defined on all "
               "codes of terms.", f"|- {F} Fn NN0", [("d", df, "", DFS[df]), ("a", "nn0frecs1", "d")],
               [DVS[df]])


LSV = "( K ( LSub ` ( LVar ` N ) ) U )"
LSVR = ("if ( N < K , ( LVar ` N ) , if ( N = K , U , "
        "( LVar ` ( N - 1 ) ) ) )")


def lsubvareq():
    P = "( K e. NN0 /\\ U e. NN0 )"
    S = Steps()
    k = S.add("simpl", "", f"|- ( {P} -> K e. NN0 )")
    u = S.add("simpr", "", f"|- ( {P} -> U e. NN0 )")
    rhs = LSVR.replace("N", "K")
    v = S.via("syl3anc", f"{k} {k} {u}", "lsubvar",
              f"( ( K e. NN0 /\\ K e. NN0 /\\ U e. NN0 ) -> "
              f"{LSV.replace('N', 'K')} = {rhs} )")
    kr = S.add("nn0red", k)
    n = S.add("ltnrd", kr)
    inner = "if ( K = K , U , ( LVar ` ( K - 1 ) ) )"
    a = S.add("iffalsed", n, f"|- ( {P} -> {rhs} = {inner} )")
    e = S.add("eqidd", "", f"|- ( {P} -> K = K )")
    b = S.add("iftrued", e, f"|- ( {P} -> {inner} = U )")
    c = S.add("eqtrd", f"{v} {a}")
    S.add("eqtrd", f"{c} {b}")
    return thm("lsubvareq", "Substituting for the variable with index "
               "` K ` gives the substituted term.",
               f"|- ( {P} -> {LSV.replace('N', 'K')} = U )", S.steps)


def lsubvarlt():
    P = "( ( N e. NN0 /\\ K e. NN0 /\\ U e. NN0 ) /\\ N < K )"
    S = Steps()
    a = S.add("simpl", "", f"|- ( {P} -> ( N e. NN0 /\\ K e. NN0 /\\ "
              "U e. NN0 ) )")
    v = S.via("syl", a, "lsubvar", f"( ( N e. NN0 /\\ K e. NN0 /\\ "
              f"U e. NN0 ) -> {LSV} = {LSVR} )")
    lt = S.add("simpr", "", f"|- ( {P} -> N < K )")
    b = S.add("iftrued", lt, f"|- ( {P} -> {LSVR} = ( LVar ` N ) )")
    S.add("eqtrd", f"{v} {b}")
    return thm("lsubvarlt", "Substitution leaves a variable with a smaller "
               "index unchanged.", f"|- ( {P} -> {LSV} = ( LVar ` N ) )",
               S.steps)


def lsubvargt():
    P = "( ( N e. NN0 /\\ K e. NN0 /\\ U e. NN0 ) /\\ K < N )"
    S = Steps()
    a = S.add("simpl", "", f"|- ( {P} -> ( N e. NN0 /\\ K e. NN0 /\\ "
              "U e. NN0 ) )")
    v = S.via("syl", a, "lsubvar", f"( ( N e. NN0 /\\ K e. NN0 /\\ "
              f"U e. NN0 ) -> {LSV} = {LSVR} )")
    n = S.add("simpl1", "", f"|- ( {P} -> N e. NN0 )")
    k = S.add("simpl2", "", f"|- ( {P} -> K e. NN0 )")
    lt = S.add("simpr", "", f"|- ( {P} -> K < N )")
    nr = S.add("nn0red", n)
    kr = S.add("nn0red", k)
    nl = S.add("ltnsymd", f"{kr} {nr} {lt}")
    inner = "if ( N = K , U , ( LVar ` ( N - 1 ) ) )"
    b = S.add("iffalsed", nl, f"|- ( {P} -> {LSVR} = {inner} )")
    ne = S.add("gtned", f"{kr} {lt}")
    nq = S.add("neneqd", ne)
    c = S.add("iffalsed", nq, f"|- ( {P} -> {inner} = "
              "( LVar ` ( N - 1 ) ) )")
    d = S.add("eqtrd", f"{v} {b}")
    S.add("eqtrd", f"{d} {c}")
    return thm("lsubvargt", "Substitution lowers the index of a variable "
               "above the substituted index.",
               f"|- ( {P} -> {LSV} = ( LVar ` ( N - 1 ) ) )", S.steps)


ALL = [
    modlem(),
    fllem(),
    inst("nn0mod3a", "mod", "0", None),
    inst("nn0mod3b", "mod", "1", None),
    inst("nn0mod3c", "mod", "2", None),
    inst("nn0fl3a", "fl", "0", None),
    inst("nn0fl3b", "fl", "1", None),
    inst("nn0fl3c", "fl", "2", None),
    cases(),
    fl3cl(),
    ltlem(),
    ctorlem("lliftlemvar", "df-lvar", "n", "LVar", "a variable"),
    ctorlem("lliftlemabs", "df-labs", "x", "LAbs", "an abstraction"),
    fnthm("lliftfn", "LLift", "df-llift"),
    valthm("lliftval", "LLift", LLB, "df-llift", ["$d c h q t T $."],
           "the lifting ` LLift `"),
    lliftlemval(),
    case("lliftvar", "llift", "var",
         "Lifting a variable:  the index ` N ` is raised by one if it is "
         "at least the cutoff ` C ` ."),
    case("lliftabs", "llift", "abs",
         "Lifting an abstraction lifts its body with the cutoff raised by "
         "one."),
    case("lliftapplem", "llift", "app",
         "Lifting an application lifts both parts, stated with the bounds "
         "on ` NC1st ` and ` NC2nd ` as antecedents."),
    fnthm("lsubfn", "LSub", "df-lsub"),
    valthm("lsubval", "LSub", LSB, "df-lsub", ["$d h k q t u T $."],
           "the substitution ` LSub `"),
    lsublemval(),
    case("lsubvar", "lsub", "var",
         "Substitution in a variable:  ` U ` for the index ` K ` , smaller "
         "indices stay and larger ones are lowered by one."),
    case("lsubabs", "lsub", "abs",
         "Substitution in an abstraction substitutes in the body for the "
         "next index the term ` U ` lifted at cutoff 0."),
    case("lsubapplem", "lsub", "app",
         "Substitution in an application substitutes in both parts, stated "
         "with the bounds on ` NC1st ` and ` NC2nd ` as antecedents."),
    lsubvareq(),
    lsubvarlt(),
    lsubvargt(),
]
