"""Negation ` FNeg ` of codes of formulas in negation normal form:
the unfolding of ~ df-fneg , its value at each of the ten constructors and
double negation for each constructor, stated as steps for a later
induction."""
AUTHOR = "opus"
INFRA = (
    "This is set.mm infrastructure for codes of formulas, with no Lean "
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
    raise ValueError(k)


def sub(t, m):
    """Replaces subterms whose rendering is a key of ` m ` ."""
    if R(t) in m:
        return m[R(t)]
    if isinstance(t, str):
        return t
    return (t[0],) + tuple(sub(x, m) for x in t[1:])


class Steps:
    """Collects worksheet steps with fresh names."""

    def __init__(self):
        self.steps = []
        self.n = 0

    def add(self, ref, hyps, formula=None):
        """Adds a step and returns its name."""
        self.n += 1
        name = f"s{self.n}"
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
        if k == "ov":
            parts = [t[1], t[3]]
        else:
            parts = list(t[1:])
        res = [self.cong(ctx, p, m) for p in parts]
        if all(s is None for _, s in res):
            return t, None
        if k == "ov":
            new = ("ov", res[0][0], t[2], res[1][0])
            ref = "oveq12d"
        elif k == "fv":
            new = ("fv", res[0][0], res[1][0])
            if res[0][1] is None:
                res = res[1:]
                parts = parts[1:]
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
        for old, (_, s) in zip(parts, res):
            if s is None:
                if isinstance(old, tuple) and old[0] == "eq":
                    s = self.add("biidd", "",
                                 f"|- ( {ctx} -> ( {R(old)} <-> {R(old)} ) )")
                else:
                    s = self.add("eqidd", "",
                                 f"|- ( {ctx} -> {R(old)} = {R(old)} )")
            names.append(s)
        return new, self.add(ref, " ".join(names), self.eqf(ctx, t, new))

    def eqf(self, ctx, a, b):
        """Formula of an equality or biconditional under a context."""
        if isinstance(a, tuple) and a[0] == "eq":
            return f"|- ( {ctx} -> ( {R(a)} <-> {R(b)} ) )"
        return f"|- ( {ctx} -> {R(a)} = {R(b)} )"


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem with no Lean counterpart."""
    out = dict(label=label, lean=None, text=f"{text}  {INFRA}", hyps=[],
               concl=concl, steps=steps)
    if dv:
        out["dvlines"] = dv
    return out


def code(t, a):
    """The code tree ` ( ( t NPair a ) + 1 ) ` ."""
    return ("ov", ("ov", t, "NPair", a), "+", "1")


def fv(f, a):
    return ("fv", f, a)


CT = fv("CTag", "x")
CA = fv("CArg", "x")
GF = fv("g", fv("CFst", "x"))
GS = fv("g", fv("CSnd", "x"))
GA = fv("g", CA)
# Branches of df-fneg by tag.
BRANCH = [
    code("1", CA), code("0", CA), code("3", CA), code("2", CA),
    code("5", CA), code("4", CA),
    code("7", ("ov", GF, "NPair", GS)), code("6", ("ov", GF, "NPair", GS)),
    code("9", GA), code("8", GA),
]


def body():
    t = "x"
    for k in range(9, -1, -1):
        t = ("if", ("eq", CT, str(k)), BRANCH[k], t)
    return t


BODY = body()
DF = f"|- FNeg = frecs ( < , NN0 , ( x e. _V , g e. _V |-> {R(BODY)} ) )"


def H(n):
    """The restriction of ` FNeg ` below ` n ` ."""
    return f"( FNeg |` ( 0 ..^ {n} ) )"


def D(n):
    """The recursion step of ~ df-fneg at ` n ` ."""
    return sub(BODY, {"x": n, "g": H(n)})


def fnegfn():
    S = Steps()
    d = S.add("df-fneg", "", DF)
    S.add("nn0frecs1", d)
    return thm("fnegfn", "The negation ` FNeg ` of ~ df-fneg is a function "
               "on all nonnegative integers.", "|- FNeg Fn NN0", S.steps,
               ["$d g x $."])


def exsteps(S, ctx, t, base):
    """Proves ` ( ctx -> t e. _V ) ` for an if tree of values."""
    if isinstance(t, tuple) and t[0] == "if":
        a = exsteps(S, ctx, t[2], base)
        b = exsteps(S, ctx, t[3], base)
        return S.add("ifexd", f"{a} {b}", f"|- ( {ctx} -> {R(t)} e. _V )")
    if isinstance(t, tuple) and t[0] == "ov":
        return S.add("ovexd", "", f"|- ( {ctx} -> {R(t)} e. _V )")
    return base


def fnegval():
    S = Steps()
    P0 = f"( x = N /\\ g = {H('N')} )"
    sx = S.add("simpl", "", f"|- ( {P0} -> x = N )")
    sg = S.add("simpr", "", f"|- ( {P0} -> g = {H('N')} )")
    new, c = S.cong(P0, BODY, {"x": ("N", sx), "g": (H("N"), sg)})
    assert R(new) == R(D("N"))
    d = S.add("df-fneg", "", DF)
    v = S.add("nn0frecsval", f"{d} {c}",
              f"|- ( ( N e. NN0 /\\ {R(new)} e. _V ) -> "
              f"( FNeg ` N ) = {R(new)} )")
    n = S.add("id", "", "|- ( N e. NN0 -> N e. NN0 )")
    nv = S.add("elexd", n, "|- ( N e. NN0 -> N e. _V )")
    ex = exsteps(S, "N e. NN0", new, nv)
    S.add("syl2anc", f"{n} {ex} {v}")
    return thm("fnegval", "The value of ` FNeg ` at a nonnegative integer "
               "` N ` , unfolded from its definition ~ df-fneg with "
               "~ nn0frecsval .",
               f"|- ( N e. NN0 -> ( FNeg ` N ) = {R(new)} )", S.steps,
               ["$d g x N $."])


def ltlab(a, b):
    if a == 0:
        return "0lt1" if b == 1 else f"{b}pos"
    return f"{a}lt{b}"


def walk(S, P, C, tag, tagstep):
    """Selects the branch of tag ` tag ` in the recursion step at ` C ` .

    Returns the branch tree and a step ` ( P -> D(C) = branch ) ` .
    """
    E = D(C)
    prev = None
    for k in range(tag + 1):
        if k == tag:
            st = S.add("iftrued", tagstep,
                       f"|- ( {P} -> {R(E)} = {R(E[2])} )")
            E = E[2]
        else:
            r = S.add(f"{k}re", "")
            lt = S.add(ltlab(k, tag), "", f"|- {k} < {tag}")
            ne = S.add("gtneii", f"{r} {lt}", f"|- {tag} =/= {k}")
            nd = S.add("a1i", ne, f"|- ( {P} -> {tag} =/= {k} )")
            n1 = S.add("eqnetrd", f"{tagstep} {nd}")
            n2 = S.add("neneqd", n1)
            st = S.add("iffalsed", n2, f"|- ( {P} -> {R(E)} = {R(E[3])} )")
            E = E[3]
        prev = st if prev is None else S.add("eqtrd", f"{prev} {st}")
    return E, prev


AB = "( A e. NN0 /\\ B e. NN0 )"
# (stem, symbol, tag, stem and symbol of the negation).
ATOMS = [
    ("eq", "=n", 0, "ne", "=/=n"), ("ne", "=/=n", 1, "eq", "=n"),
    ("lt", "<n", 2, "nlt", "-.<n"), ("nlt", "-.<n", 3, "lt", "<n"),
]
BINS = [("an", "/\\n", 6, "or", "\\/n"), ("or", "\\/n", 7, "an", "/\\n")]
UNS = [("al", "A.n", 8, "ex", "E.n"), ("ex", "E.n", 9, "al", "A.n")]
CONSTS = [("top", "T.n", 4, "bot", "F.n"), ("bot", "F.n", 5, "top", "T.n")]
WORD = {"eq": "an equation", "ne": "a negated equation",
        "lt": "an order comparison", "nlt": "a negated order comparison",
        "an": "a conjunction", "or": "a disjunction",
        "al": "a universal quantification",
        "ex": "an existential quantification", "top": "true",
        "bot": "false"}


def start(S, P, C, s, t):
    """Steps ` ( P -> ( FNeg ` C ) = branch ) ` for a constructor."""
    cn = S.add(f"fc{s}nn0", "", f"|- ( {P} -> {C} e. NN0 )")
    v = S.via("syl", cn, "fnegval",
              f"( {C} e. NN0 -> ( FNeg ` {C} ) = {R(D(C))} )")
    tg = S.add(f"fc{s}tag", "", f"|- ( {P} -> ( CTag ` {C} ) = {t} )")
    br, w = walk(S, P, C, t, tg)
    return cn, br, S.add("eqtrd", f"{v} {w}")


def atom(s, op, t, ns, nop):
    S = Steps()
    P = AB
    C = f"( A {op} B )"
    cn, br, e = start(S, P, C, s, t)
    v = S.add(f"fc{s}val", "", f"|- ( {P} -> {C} = "
              f"( ( {t} NPair ( A NPair B ) ) + 1 ) )")
    a1 = S.add("fveq2d", v, f"|- ( {P} -> ( CArg ` {C} ) = ( CArg ` "
               f"( ( {t} NPair ( A NPair B ) ) + 1 ) ) )")
    tn = S.a1(P, f"{t}nn0", f"{t} e. NN0")
    pn = S.add("npaircl", "", f"|- ( {P} -> ( A NPair B ) e. NN0 )")
    a2 = S.via("syl2anc", f"{tn} {pn}", "cargcode",
               f"( ( {t} e. NN0 /\\ ( A NPair B ) e. NN0 ) -> ( CArg ` "
               f"( ( {t} NPair ( A NPair B ) ) + 1 ) ) = ( A NPair B ) )")
    a = S.add("eqtrd", f"{a1} {a2}")
    _, c = S.cong(P, br, {R(fv("CArg", C)): ("( A NPair B )", a)})
    nt = BRANCH[t][1][1]
    w = S.add(f"fc{ns}val", "", f"|- ( {P} -> ( A {nop} B ) = "
              f"( ( {nt} NPair ( A NPair B ) ) + 1 ) )")
    e2 = S.add("eqtrd", f"{e} {c}")
    S.add("eqtr4d", f"{e2} {w}")
    return thm(f"fneg{s}", f"The negation of {WORD[s]} is {WORD[ns]}.",
               f"|- ( {P} -> ( FNeg ` {C} ) = ( A {nop} B ) )", S.steps)


def const(s, op, t, ns, nop):
    S = Steps()
    P = f"{op} e. NN0"
    C = op
    tn = S.add(f"fc{s}nn0", "")
    cn = S.add("id", "", f"|- ( {P} -> {P} )")
    v = S.via("syl", cn, "fnegval",
              f"( {C} e. NN0 -> ( FNeg ` {C} ) = {R(D(C))} )")
    tg = S.a1(P, f"fc{s}tag", f"( CTag ` {C} ) = {t}")
    br, w = walk(S, P, C, t, tg)
    e = S.add("eqtrd", f"{v} {w}")
    a = S.a1(P, f"fc{s}arg", f"( CArg ` {C} ) = 0")
    _, c = S.cong(P, br, {R(fv("CArg", C)): ("0", a)})
    nt = BRANCH[t][1][1]
    df = "df-botn0" if ns == "bot" else "df-topn0"
    d = S.a1(P, df, f"{nop} = ( ( {nt} NPair 0 ) + 1 )")
    e2 = S.add("eqtrd", f"{e} {c}")
    e3 = S.add("eqtr4d", f"{e2} {d}")
    S.add("ax-mp", f"{tn} {e3}")
    return thm(f"fneg{s}", f"The negation of {WORD[s]} is {WORD[ns]}.",
               f"|- ( FNeg ` {C} ) = {nop}", S.steps)


def codelem(s, op, t, unary):
    """` ( ( t NPair ... ) + 1 ) ` equals the constructor for all classes."""
    S = Steps()
    df = f"df-{s}n"
    if unary:
        c = "A e. NN0"
        con = f"( {op} ` A )"
        pay = "A"
        dft = f"|- {op} = ( x e. NN0 |-> ( ( {t} NPair x ) + 1 ) )"
    else:
        c = AB
        con = f"( A {op} B )"
        pay = "( A NPair B )"
        dft = (f"|- {op} = ( x e. NN0 , y e. NN0 |-> ( ( {t} NPair "
               "( x NPair y ) ) + 1 ) )")
    cd = f"( ( {t} NPair {pay} ) + 1 )"
    v = S.add(f"fc{s}val", "", f"|- ( {c} -> {con} = {cd} )")
    pos = S.add("eqcomd", v)
    nc = f"-. {c}"
    npd = S.add("df-npair", "", "|- NPair = ( x e. NN0 , y e. NN0 |-> "
                "( ( ( x + y ) x. ( x + y ) ) + y ) )")
    dd = S.add(df, "", dft)
    if unary:
        h = S.add("id", "", f"|- ( {nc} -> {nc} )")
        i1 = S.add("intnand", h, f"|- ( {nc} -> -. ( {t} e. NN0 /\\ "
                   "A e. NN0 ) )")
        m = S.add("mpondm0", npd, f"|- ( -. ( {t} e. NN0 /\\ "
                  f"A e. NN0 ) -> ( {t} NPair A ) = (/) )")
        m0 = S.add("syl", f"{i1} {m}")
        rhs = S.add("fvmptndm", dd, f"|- ( {nc} -> {con} = (/) )")
        a1 = S.add("oveq1d", m0, f"|- ( {nc} -> {cd} = ( (/) + 1 ) )")
    else:
        m1 = S.add("mpondm0", npd, f"|- ( {nc} -> ( A NPair B ) = (/) )")
        rhs = S.add("mpondm0", dd, f"|- ( {nc} -> {con} = (/) )")
        o = S.add("oveq2d", m1, f"|- ( {nc} -> ( {t} NPair ( A NPair B ) ) "
                  f"= ( {t} NPair (/) ) )")
        # ( t NPair (/) ) = (/)
        z0 = S.add("0ncn", "")
        z1 = S.add("nn0cn", "", "|- ( (/) e. NN0 -> (/) e. CC )")
        z2 = S.add("mto", f"{z0} {z1}", "|- -. (/) e. NN0")
        z3 = S.add("intnan", z2, f"|- -. ( {t} e. NN0 /\\ (/) e. NN0 )")
        z4 = S.add("mpondm0", npd, f"|- ( -. ( {t} e. NN0 /\\ (/) e. NN0 ) "
                   f"-> ( {t} NPair (/) ) = (/) )")
        z5 = S.add("ax-mp", f"{z3} {z4}")
        z6 = S.add("a1i", z5, f"|- ( {nc} -> ( {t} NPair (/) ) = (/) )")
        z7 = S.add("eqtrd", f"{o} {z6}")
        a1 = S.add("oveq1d", z7, f"|- ( {nc} -> {cd} = ( (/) + 1 ) )")
    # ( (/) + 1 ) = (/)
    f0 = S.add("ax-addf", "")
    f1 = S.add("fdmi", f0, "|- dom + = ( CC X. CC )")
    g0 = S.add("0ncn", "")
    g1 = S.add("intnanr", g0, "|- -. ( (/) e. CC /\\ 1 e. CC )")
    g2 = S.add("ndmov", f1, "|- ( -. ( (/) e. CC /\\ 1 e. CC ) -> "
               "( (/) + 1 ) = (/) )")
    g3 = S.add("ax-mp", f"{g1} {g2}")
    g4 = S.add("a1i", g3, f"|- ( {nc} -> ( (/) + 1 ) = (/) )")
    a2 = S.add("eqtrd", f"{a1} {g4}")
    neg = S.add("eqtr4d", f"{a2} {rhs}")
    S.add("pm2.61i", f"{pos} {neg}")
    dv = ["$d x y A $."] if unary else ["$d x y A $.", "$d x y B $."]
    user = {"an": "or", "or": "an", "al": "ex", "ex": "al"}[s]
    cm = con.replace("`", "``")
    return thm(f"fnegcode{s}", f"The code ` {cd} ` is {WORD[s]} "
               f"` {cm} ` for all classes, both sides being empty outside "
               f"the nonnegative integers.  Lemma for ~ fneg{user} .",
               f"|- {cd} = {con}", S.steps, dv)


def binary(s, op, t, ns, nop):
    S = Steps()
    P = AB
    C = f"( A {op} B )"
    cn, br, e = start(S, P, C, s, t)
    a = S.add("simpl", "", f"|- ( {P} -> A e. NN0 )")
    b = S.add("simpr", "", f"|- ( {P} -> B e. NN0 )")
    mp = {}
    for pr, x, xs in (("fst", "A", a), ("snd", "B", b)):
        PR = "CFst" if pr == "fst" else "CSnd"
        HF = f"( {H(C)} ` ( {PR} ` {C} ) )"
        f1 = S.add(f"fc{s}{pr}", "", f"|- ( {P} -> ( {PR} ` {C} ) = {x} )")
        h1 = S.add("fveq2d", f1, f"|- ( {P} -> {HF} = ( {H(C)} ` {x} ) )")
        lt = S.add(f"fc{s}lt{1 if pr == 'fst' else 2}", "",
                   f"|- ( {P} -> {x} < {C} )")
        h2 = S.via("syl3anc", f"{cn} {xs} {lt}", "nn0frecsres",
                   f"( ( {C} e. NN0 /\\ {x} e. NN0 /\\ {x} < {C} ) -> "
                   f"( {H(C)} ` {x} ) = ( FNeg ` {x} ) )")
        mp[HF] = (f"( FNeg ` {x} )", S.add("eqtrd", f"{h1} {h2}"))
    new, c = S.cong(P, br, mp)
    res = f"( ( FNeg ` A ) {nop} ( FNeg ` B ) )"
    w = S.a1(P, f"fnegcode{ns}", f"{R(new)} = {res}")
    e2 = S.add("eqtrd", f"{e} {c}")
    S.add("eqtrd", f"{e2} {w}")
    return thm(f"fneg{s}", f"The negation of {WORD[s]} is {WORD[ns]} of "
               "the negations of the parts.",
               f"|- ( {P} -> ( FNeg ` {C} ) = {res} )", S.steps)


def unary(s, op, t, ns, nop):
    S = Steps()
    P = "A e. NN0"
    C = f"( {op} ` A )"
    cn, br, e = start(S, P, C, s, t)
    a = S.add("id", "", f"|- ( {P} -> A e. NN0 )")
    HF = f"( {H(C)} ` ( CArg ` {C} ) )"
    f1 = S.add(f"fc{s}arg", "", f"|- ( {P} -> ( CArg ` {C} ) = A )")
    h1 = S.add("fveq2d", f1, f"|- ( {P} -> {HF} = ( {H(C)} ` A ) )")
    lt = S.add(f"fc{s}lt", "", f"|- ( {P} -> A < {C} )")
    h2 = S.via("syl3anc", f"{cn} {a} {lt}", "nn0frecsres",
               f"( ( {C} e. NN0 /\\ A e. NN0 /\\ A < {C} ) -> "
               f"( {H(C)} ` A ) = ( FNeg ` A ) )")
    h = S.add("eqtrd", f"{h1} {h2}")
    new, c = S.cong(P, br, {HF: ("( FNeg ` A )", h)})
    res = f"( {nop} ` ( FNeg ` A ) )"
    w = S.a1(P, f"fnegcode{ns}", f"{R(new)} = {res}")
    e2 = S.add("eqtrd", f"{e} {c}")
    S.add("eqtrd", f"{e2} {w}")
    return thm(f"fneg{s}", f"The negation of {WORD[s]} is {WORD[ns]} of "
               "the negation of the body.",
               f"|- ( {P} -> ( FNeg ` {C} ) = {res} )", S.steps)


DN = ("  This is a step of the proof by induction that ` FNeg ` is an "
      "involution on formulas in negation normal form.")


def negatom(s, op, t, ns, nop):
    S = Steps()
    P = AB
    C = f"( A {op} B )"
    N = f"( A {nop} B )"
    a = S.add(f"fneg{s}", "", f"|- ( {P} -> ( FNeg ` {C} ) = {N} )")
    b = S.add("fveq2d", a, f"|- ( {P} -> ( FNeg ` ( FNeg ` {C} ) ) = "
              f"( FNeg ` {N} ) )")
    c = S.add(f"fneg{ns}", "", f"|- ( {P} -> ( FNeg ` {N} ) = {C} )")
    S.add("eqtrd", f"{b} {c}")
    return thm(f"fnegneg{s}", f"Double negation of {WORD[s]}." + DN,
               f"|- ( {P} -> ( FNeg ` ( FNeg ` {C} ) ) = {C} )", S.steps)


def negconst(s, op, t, ns, nop):
    S = Steps()
    a = S.add(f"fneg{s}", "")
    b = S.add("fveq2i", a, f"|- ( FNeg ` ( FNeg ` {op} ) ) = "
              f"( FNeg ` {nop} )")
    c = S.add(f"fneg{ns}", "")
    S.add("eqtri", f"{b} {c}")
    return thm(f"fnegneg{s}", f"Double negation of {WORD[s]}." + DN,
               f"|- ( FNeg ` ( FNeg ` {op} ) ) = {op}", S.steps)


def NA(x):
    return f"( FNeg ` {x} )"


def negbin(s, op, t, ns, nop):
    S = Steps()
    P = (f"( {AB} /\\ ( {NA('A')} e. NN0 /\\ {NA('B')} e. NN0 ) /\\ "
         f"( {NA(NA('A'))} = A /\\ {NA(NA('B'))} = B ) )")
    C = f"( A {op} B )"
    M = f"( {NA('A')} {nop} {NA('B')} )"
    p1 = S.add("simp1", "", f"|- ( {P} -> {AB} )")
    a = S.via("syl", p1, f"fneg{s}", f"( {AB} -> {NA(C)} = {M} )")
    b = S.add("fveq2d", a, f"|- ( {P} -> {NA(NA(C))} = {NA(M)} )")
    p2 = S.add("simp2", "", f"|- ( {P} -> ( {NA('A')} e. NN0 /\\ "
               f"{NA('B')} e. NN0 ) )")
    c = S.via("syl", p2, f"fneg{ns}",
              f"( ( {NA('A')} e. NN0 /\\ {NA('B')} e. NN0 ) -> {NA(M)} = "
              f"( {NA(NA('A'))} {op} {NA(NA('B'))} ) )")
    l = S.add("simp3l", "", f"|- ( {P} -> {NA(NA('A'))} = A )")
    r = S.add("simp3r", "", f"|- ( {P} -> {NA(NA('B'))} = B )")
    d = S.add("oveq12d", f"{l} {r}", f"|- ( {P} -> ( {NA(NA('A'))} {op} "
              f"{NA(NA('B'))} ) = {C} )")
    e = S.add("eqtrd", f"{b} {c}")
    S.add("eqtrd", f"{e} {d}")
    return thm(f"fnegneg{s}", f"Double negation of {WORD[s]}, given double "
               "negation of the parts and that their negations are "
               "nonnegative integers." + DN,
               f"|- ( {P} -> {NA(NA(C))} = {C} )", S.steps)


def negun(s, op, t, ns, nop):
    S = Steps()
    P = f"( A e. NN0 /\\ {NA('A')} e. NN0 /\\ {NA(NA('A'))} = A )"
    C = f"( {op} ` A )"
    M = f"( {nop} ` {NA('A')} )"
    p1 = S.add("simp1", "", f"|- ( {P} -> A e. NN0 )")
    a = S.via("syl", p1, f"fneg{s}", f"( A e. NN0 -> {NA(C)} = {M} )")
    b = S.add("fveq2d", a, f"|- ( {P} -> {NA(NA(C))} = {NA(M)} )")
    p2 = S.add("simp2", "", f"|- ( {P} -> {NA('A')} e. NN0 )")
    c = S.via("syl", p2, f"fneg{ns}",
              f"( {NA('A')} e. NN0 -> {NA(M)} = ( {op} ` {NA(NA('A'))} ) )")
    l = S.add("simp3", "", f"|- ( {P} -> {NA(NA('A'))} = A )")
    d = S.add("fveq2d", l, f"|- ( {P} -> ( {op} ` {NA(NA('A'))} ) = {C} )")
    e = S.add("eqtrd", f"{b} {c}")
    S.add("eqtrd", f"{e} {d}")
    return thm(f"fnegneg{s}", f"Double negation of {WORD[s]}, given double "
               "negation of the body and that its negation is a nonnegative "
               "integer." + DN,
               f"|- ( {P} -> {NA(NA(C))} = {C} )", S.steps)


ALL = (
    [fnegfn(), fnegval()]
    + [codelem(s, op, t, False) for s, op, t, _, _ in BINS]
    + [codelem(s, op, t, True) for s, op, t, _, _ in UNS]
    + [atom(*a) for a in ATOMS]
    + [const(*a) for a in CONSTS]
    + [binary(*a) for a in BINS]
    + [unary(*a) for a in UNS]
    + [negatom(*a) for a in ATOMS]
    + [negconst(*a) for a in CONSTS]
    + [negbin(*a) for a in BINS]
    + [negun(*a) for a in UNS]
)
