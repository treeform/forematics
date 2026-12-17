"""Levels of codes of terms ` TLv ` and codes of semiterms ` STerm ` :
unfolding, constructor equations, membership, inversion, structural
induction and monotonicity."""
AUTHOR = "opus"
MOD = None
INFRA = ("This is set.mm infrastructure for codes of terms, with no Lean "
         "counterpart.")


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
    if k == "or":
        return f"( {R(t[1])} \\/ {R(t[2])} )"
    if k == "in":
        return f"( {R(t[1])} i^i {R(t[2])} )"
    raise ValueError(k)


def sub(t, m):
    """Replaces atoms that are keys of ` m ` ."""
    if isinstance(t, str):
        return m.get(t, t)
    return (t[0],) + tuple(sub(x, m) for x in t[1:])


WFF = ("eq", "or")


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
            if not formula.startswith("|- "):
                formula = "|- " + formula
            self.steps.append((name, ref, hyps, formula))
        else:
            self.steps.append((name, ref, hyps))
        return name

    def via(self, syl, hyps, ref, stmt):
        """Applies ` syl ` to steps ` hyps ` and an instance of ` ref ` ."""
        r = self.add(ref, "", stmt)
        return self.add(syl, f"{hyps} {r}")

    def a1(self, ctx, ref, stmt):
        """Adds a closed fact ` stmt ` under the context ` ctx ` ."""
        s = self.add(ref, "", stmt)
        return self.add("a1i", s, f"( {ctx} -> {stmt} )")

    def cong(self, ctx, t, m):
        """Proves ` ( ctx -> t = t' ) ` , or a biconditional for a wff.

        ` m ` maps atoms to pairs of the new term and the name of a step
        proving the equality.  Returns the new term and the step name, or
        the old term and None when nothing changes.
        """
        if isinstance(t, str):
            if t in m:
                return m[t]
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
        elif k == "eq":
            new = ("eq", res[0][0], res[1][0])
            ref = "eqeq12d"
        elif k == "or":
            new = ("or", res[0][0], res[1][0])
            ref = "orbi12d"
        elif k == "in":
            new = ("in", res[0][0], res[1][0])
            ref = "ineq12d"
        names = []
        for old, (nt, s) in zip(parts, res):
            if s is None:
                if isinstance(old, tuple) and old[0] in WFF:
                    s = self.add("biidd", "",
                                 f"( {ctx} -> ( {R(old)} <-> {R(old)} ) )")
                else:
                    s = self.add("eqidd", "",
                                 f"( {ctx} -> {R(old)} = {R(old)} )")
            names.append(s)
        return new, self.add(ref, " ".join(names), self.eqf(ctx, t, new))

    def eqf(self, ctx, a, b):
        """Formula of an equality or biconditional under a context."""
        if isinstance(a, tuple) and a[0] in WFF:
            return f"( {ctx} -> ( {R(a)} <-> {R(b)} ) )"
        return f"( {ctx} -> {R(a)} = {R(b)} )"


class Ctx:
    """A context antecedent with facts proved under it, lifted on demand."""

    def __init__(self, S, s, parent=None):
        self.S = S
        self.s = s
        self.parent = parent
        self.facts = {}

    def put(self, key, formula, step):
        """Records that ` step ` proves ` ( s -> formula ) ` ."""
        self.facts[key] = (formula, step)
        return step

    def has(self, key):
        """Tells whether the fact is known here or in a parent."""
        return key in self.facts or (
            self.parent is not None and self.parent.has(key))

    def f(self, key):
        """The formula of a fact."""
        if key in self.facts:
            return self.facts[key][0]
        return self.parent.f(key)

    def get(self, key):
        """The step proving a fact under this context."""
        if key in self.facts:
            return self.facts[key][1]
        p = self.parent.get(key)
        form = self.parent.f(key)
        st = self.S.add("adantr", p, f"( {self.s} -> {form} )")
        self.facts[key] = (form, st)
        return st

    def add(self, key, ref, hyps, formula):
        """Adds a step proving ` ( s -> formula ) ` as a fact."""
        st = self.S.add(ref, hyps, f"( {self.s} -> {formula} )")
        return self.put(key, formula, st)

    def ext(self, cond):
        """The context ` ( s /\\ cond ) ` with fact ` cond ` ."""
        c = Ctx(self.S, f"( {self.s} /\\ {cond} )", self)
        c.add("cond", "simpr", "", cond)
        return c


def thm(label, text, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(label=label, lean=None, module=MOD, text=f"{text}  {INFRA}",
               hyps=[], concl=concl, steps=steps)
    if dv:
        out["dvlines"] = dv
    return out


def numne(S, a, b):
    """Proves ` a =/= b ` for distinct numerals up to 5."""
    lo, hi = min(a, b), max(a, b)
    lt = "0lt1" if (lo, hi) == (0, 1) else (
        f"{hi}pos" if lo == 0 else f"{lo}lt{hi}")
    l = S.add(lt, "")
    r = S.add(f"{lo}re", "")
    n = S.add("ltneii", f"{r} {l}")
    if a < b:
        return n
    return S.add("necomi", n)


# The body of ~ df-tlv .
CT = ("fv", "CTag", "x")
BODY = (
    "if", ("eq", CT, "0"), ("fv", "ZZ>=", ("ov", ("fv", "CArg", "x"), "+",
                                               "1")),
    ("if", ("eq", CT, "1"), "NN0",
     ("if", ("or", ("eq", "x", "0n"), ("eq", "x", "1n")), "NN0",
      ("if", ("or", ("eq", CT, "4"), ("eq", CT, "5")),
       ("in", ("fv", "g", ("fv", "CFst", "x")),
        ("fv", "g", ("fv", "CSnd", "x"))),
       "(/)"))))
DFTLV = f"|- TLv = frecs ( < , NN0 , ( x e. _V , g e. _V |-> {R(BODY)} ) )"


def RN(P):
    """The restriction of ` TLv ` below ` P ` ."""
    return f"( TLv |` ( 0 ..^ {P} ) )"


def D(P):
    """The unfolded value of ` TLv ` at ` P ` ."""
    return sub(BODY, {"x": P, "g": RN(P)})


def exsteps(S, t):
    """Proves ` t e. _V ` for a closed if tree of values."""
    if isinstance(t, str):
        return S.add({"NN0": "nn0ex", "(/)": "0ex"}[t], "")
    if t[0] == "if":
        a = exsteps(S, t[2])
        b = exsteps(S, t[3])
        return S.add("ifex", f"{a} {b}", f"{R(t)} e. _V")
    if t[0] == "fv":
        return S.add("fvex", "", f"{R(t)} e. _V")
    if t[0] == "in":
        a = exsteps(S, t[1])
        return S.add("inex1", a, f"{R(t)} e. _V")
    raise ValueError(t)


def tlvval():
    S = Steps()
    H = RN("N")
    P0 = f"( x = N /\\ g = {H} )"
    sx = S.add("simpl", "", f"( {P0} -> x = N )")
    sg = S.add("simpr", "", f"( {P0} -> g = {H} )")
    new, sb = S.cong(P0, BODY, {"x": ("N", sx), "g": (H, sg)})
    assert R(new) == R(D("N"))
    dd = S.add("df-tlv", "", DFTLV)
    v = S.add("nn0frecsval", f"{dd} {sb}",
              f"( ( N e. NN0 /\\ {R(new)} e. _V ) -> ( TLv ` N ) = "
              f"{R(new)} )")
    ex = exsteps(S, new)
    S.add("mpan2", f"{ex} {v}")
    return thm(
        "tlvval",
        "Unfolding lemma for the levels ` TLv ` of a code: the value at a "
        "nonnegative integer is computed from the values below it, from "
        "~ df-tlv with ~ nn0frecsval .",
        f"|- ( N e. NN0 -> ( TLv ` N ) = {R(D('N'))} )", S.steps,
        ["$d g x N $."])


def tlvbinlem():
    X = "X"
    r = RN(X)
    H = f"N e. ( ( {r} ` A ) i^i ( {r} ` B ) )"
    S = Steps()
    out = {}
    for v, el in (("A", "elinel1"), ("B", "elinel2")):
        i = S.add(el, "", f"( {H} -> N e. ( {r} ` {v} ) )")
        d = S.via("syl", i, "elfvdm",
                  f"( N e. ( {r} ` {v} ) -> {v} e. dom {r} )")
        dm = S.add("dmres", "", f"dom {r} = ( ( 0 ..^ X ) i^i dom TLv )")
        d2 = S.add("eleqtrdi", f"{d} {dm}")
        f = S.via("syl", d2, "elinel1",
                  f"( {v} e. ( ( 0 ..^ X ) i^i dom TLv ) -> "
                  f"{v} e. ( 0 ..^ X ) )")
        rv = S.via("syl", f, "fvres",
                   f"( {v} e. ( 0 ..^ X ) -> ( {r} ` {v} ) = "
                   f"( TLv ` {v} ) )")
        n = S.add("eleqtrd", f"{i} {rv}")
        out[v] = (f, n)
    j1 = S.add("jca", f"{out['A'][0]} {out['B'][0]}")
    j2 = S.add("jca", f"{out['A'][1]} {out['B'][1]}")
    S.add("jca", f"{j1} {j2}")
    return thm(
        "tlvbinlem",
        "If ` N ` is in both values of the restriction of ` TLv ` below "
        "` X ` at ` A ` and ` B ` , then ` A ` and ` B ` are below ` X ` "
        "and ` N ` is in ` ( TLv `` A ) ` and ` ( TLv `` B ) ` .  Lemma for "
        "~ tlvss and ~ sterminv .",
        f"|- ( {H} -> ( ( A e. ( 0 ..^ X ) /\\ B e. ( 0 ..^ X ) ) /\\ "
        "( N e. ( TLv ` A ) /\\ N e. ( TLv ` B ) ) ) )", S.steps)


def walk(S, ctx, tree, path):
    """Evaluates an if tree along ` path ` .

    ` path ` lists steps proving ` ( ctx -> c ) ` or ` ( ctx -> -. c ) `
    together with the polarity.  Returns the leaf and a step proving
    ` ( ctx -> tree = leaf ) ` .
    """
    st = None
    for pol, p in path:
        nxt = tree[2] if pol else tree[3]
        ref = "iftrued" if pol else "iffalsed"
        e = S.add(ref, p, f"( {ctx} -> {R(tree)} = {R(nxt)} )")
        st = e if st is None else S.add("eqtrd", f"{st} {e}")
        tree = nxt
    return tree, st


def notnum(S, ctx, tagstep, lhs, t, c):
    """From ` ( ctx -> lhs = t ) ` proves ` ( ctx -> -. lhs = c ) ` ."""
    ne = S.add("a1i", numne(S, t, c), f"( {ctx} -> {t} =/= {c} )")
    e = S.add("eqnetrd", f"{tagstep} {ne}")
    return S.add("neneqd", e)


def unfoldat(S, ctx, P, pcl):
    """Proves ` ( ctx -> ( TLv ` P ) = D(P) ) ` from ` ( ctx -> P e. NN0 ) ` ."""
    return S.via("syl", pcl, "tlvval",
                 f"( {P} e. NN0 -> ( TLv ` {P} ) = {R(D(P))} )")


def tlvbvar():
    S = Steps()
    c = "A e. NN0"
    P = "( BVar ` A )"
    a = S.add("id", "", f"( {c} -> {c} )")
    pcl = S.add("tcbvarcl", "", f"( {c} -> {P} e. NN0 )")
    u = unfoldat(S, c, P, pcl)
    tag = S.add("tcbvartag", "", f"( {c} -> ( CTag ` {P} ) = 0 )")
    leaf, w = walk(S, c, D(P), [(True, tag)])
    ar = S.add("tcbvararg", "", f"( {c} -> ( CArg ` {P} ) = A )")
    o = S.add("oveq1d", ar, f"( {c} -> ( ( CArg ` {P} ) + 1 ) = "
              "( A + 1 ) )")
    f = S.add("fveq2d", o, f"( {c} -> {R(leaf)} = "
              "( ZZ>= ` ( A + 1 ) ) )")
    e = S.add("eqtrd", f"{u} {w}")
    S.add("eqtrd", f"{e} {f}")
    return thm(
        "tlvbvar",
        "The levels of the code of a bound variable of index ` A ` are the "
        "numbers greater than ` A ` .",
        f"|- ( {c} -> ( TLv ` {P} ) = ( ZZ>= ` ( A + 1 ) ) )", S.steps)


def tlvfvar():
    S = Steps()
    c = "A e. NN0"
    P = "( FVar ` A )"
    pcl = S.add("tcfvarcl", "", f"( {c} -> {P} e. NN0 )")
    u = unfoldat(S, c, P, pcl)
    tag = S.add("tcfvartag", "", f"( {c} -> ( CTag ` {P} ) = 1 )")
    n0 = notnum(S, c, tag, f"( CTag ` {P} )", 1, 0)
    leaf, w = walk(S, c, D(P), [(False, n0), (True, tag)])
    S.add("eqtrd", f"{u} {w}")
    return thm(
        "tlvfvar",
        "Every nonnegative integer is a level of the code of a free "
        "variable.",
        f"|- ( {c} -> ( TLv ` {P} ) = NN0 )", S.steps)


def tlvconst(label, P, t, df, word, first):
    S = Steps()
    pcl0 = S.add(f"tc{df}nn0", "", f"{P} e. NN0")
    u0 = S.add("tlvval", "", f"( {P} e. NN0 -> ( TLv ` {P} ) = "
               f"{R(D(P))} )")
    u = S.add("ax-mp", f"{pcl0} {u0}")
    tag = S.add(f"tc{df}tag", "", f"( CTag ` {P} ) = {t}")
    path = []
    for cnum in (0, 1):
        ne = numne(S, t, cnum)
        e = S.add("eqnetri", f"{tag} {ne}")
        nn = S.add("neii", e)
        path.append((False, nn))
    q = S.add("eqid", "", f"{P} = {P}")
    o = S.add("orci" if first else "olci", q,
              f"( {P} = 0n \\/ {P} = 1n )")
    # Evaluate the closed if tree step by step.
    tree = D(P)
    st = u
    for pol, p in path + [(True, o)]:
        nxt = tree[2] if pol else tree[3]
        ref = "iftruei" if pol else "iffalsei"
        e = S.add(ref, p, f"{R(tree)} = {R(nxt)}")
        st = S.add("eqtri", f"{st} {e}")
        tree = nxt
    return thm(label, f"Every nonnegative integer is a level of the code "
               f"` {P} ` of {word}.", f"|- ( TLv ` {P} ) = NN0", S.steps)


def tlvbin(label, op, t, st, word):
    S = Steps()
    c = "( A e. NN0 /\\ B e. NN0 )"
    P = f"( A {op} B )"
    pcl = S.add(f"{st}cl", "", f"( {c} -> {P} e. NN0 )")
    u = unfoldat(S, c, P, pcl)
    tag = S.add(f"{st}tag", "", f"( {c} -> ( CTag ` {P} ) = {t} )")
    n0 = notnum(S, c, tag, "", t, 0)
    n1 = notnum(S, c, tag, "", t, 1)
    z = S.add(f"{st}ne0", "", f"( {c} -> {P} =/= 0n )")
    o = S.add(f"{st}ne1", "", f"( {c} -> {P} =/= 1n )")
    j = S.add("jca", f"{z} {o}")
    na = S.add("neanior", "", f"( ( {P} =/= 0n /\\ {P} =/= 1n ) <-> "
               f"-. ( {P} = 0n \\/ {P} = 1n ) )")
    nc = S.add("sylib", f"{j} {na}")
    c4 = (f"( ( CTag ` {P} ) = 4 \\/ ( CTag ` {P} ) = 5 )")
    tg = S.add("orcd" if t == 4 else "olcd", tag, f"( {c} -> {c4} )")
    leaf, w = walk(S, c, D(P), [(False, n0), (False, n1), (False, nc),
                                (True, tg)])
    e = S.add("eqtrd", f"{u} {w}")
    r = RN(P)
    parts = []
    for acc, v, gt, sel in (("CFst", "A", "gt1", "simpl"),
                            ("CSnd", "B", "gt2", "simpr")):
        f = S.add(f"{st}{acc[1:].lower()}", "",
                  f"( {c} -> ( {acc} ` {P} ) = {v} )")
        g = S.add("fveq2d", f, f"( {c} -> ( {r} ` ( {acc} ` {P} ) ) = "
                  f"( {r} ` {v} ) )")
        vv = S.add(sel, "", f"( {c} -> {v} e. NN0 )")
        lt = S.add(f"{st}{gt}", "", f"( {c} -> {v} < {P} )")
        rs = S.via("syl3anc", f"{pcl} {vv} {lt}", "nn0frecsres",
                   f"( ( {P} e. NN0 /\\ {v} e. NN0 /\\ {v} < {P} ) -> "
                   f"( {r} ` {v} ) = ( TLv ` {v} ) )")
        parts.append(S.add("eqtrd", f"{g} {rs}"))
    i = S.add("ineq12d", " ".join(parts))
    S.add("eqtrd", f"{e} {i}")
    return thm(
        label,
        f"The levels of the code ` {P} ` of a {word} are the common levels "
        "of its two arguments.",
        f"|- ( {c} -> ( TLv ` {P} ) = ( ( TLv ` A ) i^i ( TLv ` B ) ) )",
        S.steps)


def split(S, ctx, tree, leaf, path=()):
    """Case analysis over the if tree whose value ` ctx ` knows as fact
    ` eq ` .  ` leaf ` gives a step proving the goal in each leaf."""
    if not (isinstance(tree, tuple) and tree[0] == "if"):
        return leaf(ctx, tree, path)
    c = R(tree[1])
    lhs = ctx.f("eq").split(" = ")[0]
    outs = []
    for pol in (True, False):
        sub_ = ctx.ext(c if pol else f"-. {c}")
        nxt = tree[2] if pol else tree[3]
        ref = "iftrued" if pol else "iffalsed"
        t = S.add(ref, sub_.get("cond"),
                  f"( {sub_.s} -> {R(tree)} = {R(nxt)} )")
        e = S.add("eqtrd", f"{sub_.get('eq')} {t}")
        sub_.put("eq", f"{lhs} = {R(nxt)}", e)
        outs.append(split(S, sub_, nxt, leaf, path + (pol,)))
    return S.add("pm2.61dan", " ".join(outs))


def eqfact(ctx, P):
    """Puts the unfolding of ` ( TLv ` P ) ` as fact ` eq ` ."""
    S = ctx.S
    st = unfoldat(S, ctx.s, P, ctx.get("p0"))
    ctx.put("eq", f"( TLv ` {P} ) = {R(D(P))}", st)


def tagcode(ctx, P, t, cn):
    """Under ` ( CTag ` P ) = t ` as fact cond, proves ` ( CArg ` P ) e.
    NN0 ` and ` P = ( ( t NPair ( CArg ` P ) ) + 1 ) ` ."""
    S = ctx.S
    s = ctx.s
    A = f"( CArg ` {P} )"
    z = S.a1(s, cn, f"{t} e. CC")
    r = S.via("syl3anc", f"{ctx.get('p0')} {ctx.get('cond')} {z}",
              "ccodetageq",
              f"( ( {P} e. NN0 /\\ ( CTag ` {P} ) = {t} /\\ {t} e. CC ) -> "
              f"( ( CTag ` {P} ) e. NN0 /\\ {A} e. NN0 /\\ {P} = ( ( ( "
              f"CTag ` {P} ) NPair {A} ) + 1 ) ) )")
    an = S.add("simp2d", r)
    xe = S.add("simp3d", r)
    p1 = S.add("oveq1d", ctx.get("cond"),
               f"( {s} -> ( ( CTag ` {P} ) NPair {A} ) = ( {t} NPair {A} ) )")
    p2 = S.add("oveq1d", p1, f"( {s} -> ( ( ( CTag ` {P} ) NPair {A} ) + 1 "
               f") = ( ( {t} NPair {A} ) + 1 ) )")
    xe2 = S.add("eqtrd", f"{xe} {p2}")
    return A, an, xe2


def tlvss():
    S = Steps()
    T = "{ x e. NN0 | ( TLv ` x ) C_ NN0 }"
    base = Ctx(S, f"( n e. NN0 /\\ ( 0 ..^ n ) C_ {T} )")
    base.add("p0", "simpl", "", "n e. NN0")
    base.add("sub", "simpr", "", f"( 0 ..^ n ) C_ {T}")
    M = base.ext("m e. ( TLv ` n )")
    M.put("mem", "m e. ( TLv ` n )", M.get("cond"))
    eqfact(M, "n")

    def tin(v):
        """Membership of ` v ` in ` T ` ."""
        f = S.add("fveq2", "", f"( x = {v} -> ( TLv ` x ) = ( TLv ` {v} ) )")
        s = S.add("sseq1d", f, f"( x = {v} -> ( ( TLv ` x ) C_ NN0 <-> "
                  f"( TLv ` {v} ) C_ NN0 ) )")
        return S.add("elrab", s, f"( {v} e. {T} <-> ( {v} e. NN0 /\\ "
                     f"( TLv ` {v} ) C_ NN0 ) )")

    def leaf(c, tree, path):
        m = S.add("eleqtrd", f"{c.get('mem')} {c.get('eq')}")
        if path == (True,):
            A, an, _ = tagcode(c, "n", "0", "0cn")
            p = S.via("syl", an, "peano2nn0",
                      f"( {A} e. NN0 -> ( {A} + 1 ) e. NN0 )")
            return S.via("syl2anc", f"{p} {m}", "eluznn0",
                         f"( ( ( {A} + 1 ) e. NN0 /\\ m e. ( ZZ>= ` ( {A} "
                         f"+ 1 ) ) ) -> m e. NN0 )")
        if path in ((False, True), (False, False, True)):
            return m
        if path == (False, False, False, True):
            A, B = "( CFst ` n )", "( CSnd ` n )"
            bl = S.via("syl", m, "tlvbinlem",
                       f"( m e. ( ( {RN('n')} ` {A} ) i^i ( {RN('n')} ` "
                       f"{B} ) ) -> ( ( {A} e. ( 0 ..^ n ) /\\ {B} e. ( 0 "
                       f"..^ n ) ) /\\ ( m e. ( TLv ` {A} ) /\\ m e. ( TLv "
                       f"` {B} ) ) ) )")
            fa = S.add("simpld", S.add("simpld", bl))
            ma = S.add("simpld", S.add("simprd", bl))
            at = S.add("sseldd", f"{c.get('sub')} {fa}",
                       f"( {c.s} -> {A} e. {T} )")
            a2 = S.add("sylib", f"{at} {tin(A)}")
            ss = S.add("simprd", a2)
            return S.add("sseldd", f"{ss} {ma}")
        no = S.a1(c.s, "noel", "-. m e. (/)")
        x = S.add("pm2.21d", no, f"( {c.s} -> ( m e. (/) -> m e. NN0 ) )")
        return S.add("mpd", f"{m} {x}")

    r = split(S, M, D("n"), leaf)
    e = S.add("ex", r)
    ss = S.add("ssrdv", e, f"( {base.s} -> ( TLv ` n ) C_ NN0 )")
    j = S.add("jca", f"{base.get('p0')} {ss}")
    nt = S.add("sylibr", f"{j} {tin('n')}")
    e2 = S.add("ex", nt)
    rg = S.add("rgen", e2)
    sr = S.add("ssrab2", "", f"{T} C_ NN0")
    ind = S.add("nn0frecsind", "", f"( ( {T} C_ NN0 /\\ A. n e. NN0 ( ( 0 "
                f"..^ n ) C_ {T} -> n e. {T} ) ) -> {T} = NN0 )")
    teq = S.add("mp2an", f"{sr} {rg} {ind}")
    xt = S.add("eleqtrrdi", f"{S.add('id', '', '( X e. NN0 -> X e. NN0 )')}"
               f" {teq}", f"( X e. NN0 -> X e. {T} )")
    x2 = S.add("sylib", f"{xt} {tin('X')}")
    S.add("simprd", x2)
    return thm(
        "tlvss",
        "The levels of a number are nonnegative integers.  Proved by strong "
        "induction with ~ nn0frecsind .",
        "|- ( X e. NN0 -> ( TLv ` X ) C_ NN0 )", S.steps,
        ["$d m n x X $."])


STB = "{ t e. NN0 | n e. ( TLv ` t ) }"


def stermval():
    S = Steps()
    e1 = S.add("eleq1", "", "( n = N -> ( n e. ( TLv ` t ) <-> "
               "N e. ( TLv ` t ) ) )")
    e2 = S.add("rabbidv", e1, f"( n = N -> {STB} = "
               "{ t e. NN0 | N e. ( TLv ` t ) } )")
    df = S.add("df-sterm", "", f"STerm = ( n e. NN0 |-> {STB} )")
    ex = S.add("nn0ex", "")
    rx = S.add("rabex", ex, "{ t e. NN0 | N e. ( TLv ` t ) } e. _V")
    S.add("fvmpt", f"{e2} {df} {rx}")
    return thm(
        "stermval",
        "The value of ` STerm ` of ~ df-sterm : the codes having ` N ` as a "
        "level.",
        "|- ( N e. NN0 -> ( STerm ` N ) = { t e. NN0 | N e. ( TLv ` t ) } )",
        S.steps, ["$d n t N $."])


def stermfn():
    S = Steps()
    ex = S.add("nn0ex", "")
    rx = S.add("rabex", ex, f"{STB} e. _V")
    df = S.add("df-sterm", "", f"STerm = ( n e. NN0 |-> {STB} )")
    S.add("fnmpti", f"{rx} {df}")
    return thm("stermfn", "The function ` STerm ` is defined on the "
               "nonnegative integers.", "|- STerm Fn NN0", S.steps,
               ["$d n t $."])


def stermel():
    S = Steps()
    v = S.add("stermval", "", "( N e. NN0 -> ( STerm ` N ) = "
              "{ t e. NN0 | N e. ( TLv ` t ) } )")
    e = S.add("eleq2d", v, "( N e. NN0 -> ( A e. ( STerm ` N ) <-> "
              "A e. { t e. NN0 | N e. ( TLv ` t ) } ) )")
    r1 = S.add("fveq2", "", "( t = A -> ( TLv ` t ) = ( TLv ` A ) )")
    r2 = S.add("eleq2d", r1, "( t = A -> ( N e. ( TLv ` t ) <-> "
               "N e. ( TLv ` A ) ) )")
    r = S.add("elrab", r2, "( A e. { t e. NN0 | N e. ( TLv ` t ) } <-> "
              "( A e. NN0 /\\ N e. ( TLv ` A ) ) )")
    S.add("bitrdi", f"{e} {r}")
    return thm(
        "stermel",
        "Membership in ` ( STerm `` N ) ` : a nonnegative integer that has "
        "` N ` as a level.",
        "|- ( N e. NN0 -> ( A e. ( STerm ` N ) <-> ( A e. NN0 /\\ "
        "N e. ( TLv ` A ) ) ) )", S.steps, ["$d t A $.", "$d t N $."])


def stermel2():
    S = Steps()
    c = "( N e. NN0 /\\ A e. NN0 )"
    n = S.add("simpl", "", f"( {c} -> N e. NN0 )")
    a = S.add("simpr", "", f"( {c} -> A e. NN0 )")
    e = S.via("syl", n, "stermel", "( N e. NN0 -> ( A e. ( STerm ` N ) "
              "<-> ( A e. NN0 /\\ N e. ( TLv ` A ) ) ) )")
    b = S.add("biantrurd", a, f"( {c} -> ( N e. ( TLv ` A ) <-> "
              "( A e. NN0 /\\ N e. ( TLv ` A ) ) ) )")
    S.add("bitr4d", f"{e} {b}")
    return thm(
        "stermel2",
        "Membership of a nonnegative integer in ` ( STerm `` N ) ` .",
        f"|- ( {c} -> ( A e. ( STerm ` N ) <-> N e. ( TLv ` A ) ) )",
        S.steps)


def stermss():
    S = Steps()
    s = S.add("ssrab2", "", f"{STB} C_ NN0")
    s1 = S.add("a1i", s, f"( n e. NN0 -> {STB} C_ NN0 )")
    r = S.add("rgen", s1)
    df = S.add("df-sterm", "", f"STerm = ( n e. NN0 |-> {STB} )")
    f = S.add("fvmptss", df, f"( A. n e. NN0 {STB} C_ NN0 -> "
              "( STerm ` N ) C_ NN0 )")
    S.add("ax-mp", f"{r} {f}")
    return thm("stermss", "The codes of semiterms are nonnegative "
               "integers.", "|- ( STerm ` N ) C_ NN0", S.steps,
               ["$d n t N $."])


def stermdm():
    S = Steps()
    d = S.add("elfvdm", "", "( A e. ( STerm ` N ) -> N e. dom STerm )")
    f = S.add("stermfn", "")
    m = S.via("ax-mp", f, "fndm", "( STerm Fn NN0 -> dom STerm = NN0 )")
    S.add("eleqtrdi", f"{d} {m}")
    return thm("stermdm", "If ` ( STerm `` N ) ` has an element then ` N ` "
               "is a nonnegative integer.",
               "|- ( A e. ( STerm ` N ) -> N e. NN0 )", S.steps)


def stermelnn0():
    S = Steps()
    s = S.add("stermss", "", "( STerm ` N ) C_ NN0")
    S.add("sseli", s, "( A e. ( STerm ` N ) -> A e. NN0 )")
    return thm("stermelnn0", "An element of ` ( STerm `` N ) ` is a "
               "nonnegative integer.",
               "|- ( A e. ( STerm ` N ) -> A e. NN0 )", S.steps)


def el2(S, ctx, nstep, X, xstep):
    """Proves ` ( ctx -> ( X e. ( STerm ` N ) <-> N e. ( TLv ` X ) ) ) ` ."""
    return S.via("syl2anc", f"{nstep} {xstep}", "stermel2",
                 f"( ( N e. NN0 /\\ {X} e. NN0 ) -> ( {X} e. ( STerm ` N ) "
                 f"<-> N e. ( TLv ` {X} ) ) )")


def stermbvar():
    S = Steps()
    c = "( N e. NN0 /\\ A e. NN0 )"
    P = "( BVar ` A )"
    n = S.add("simpl", "", f"( {c} -> N e. NN0 )")
    a = S.add("simpr", "", f"( {c} -> A e. NN0 )")
    pc = S.via("syl", a, "tcbvarcl", f"( A e. NN0 -> {P} e. NN0 )")
    e = el2(S, c, n, P, pc)
    t = S.via("syl", a, "tlvbvar", f"( A e. NN0 -> ( TLv ` {P} ) = "
              "( ZZ>= ` ( A + 1 ) ) )")
    t2 = S.add("eleq2d", t, f"( {c} -> ( N e. ( TLv ` {P} ) <-> "
               "N e. ( ZZ>= ` ( A + 1 ) ) ) )")
    p = S.via("syl", a, "peano2nn0", "( A e. NN0 -> ( A + 1 ) e. NN0 )")
    pz = S.add("nn0zd", p)
    nz = S.add("nn0zd", n)
    u = S.via("syl2anc", f"{pz} {nz}", "eluz", "( ( ( A + 1 ) e. ZZ /\\ "
              "N e. ZZ ) -> ( N e. ( ZZ>= ` ( A + 1 ) ) <-> ( A + 1 ) <_ N "
              ") )")
    l = S.via("syl2anc", f"{a} {n}", "nn0ltp1le", "( ( A e. NN0 /\\ N e. "
              "NN0 ) -> ( A < N <-> ( A + 1 ) <_ N ) )")
    b1 = S.add("bitrd", f"{e} {t2}")
    b2 = S.add("bitrd", f"{b1} {u}")
    S.add("bitr4d", f"{b2} {l}")
    return thm(
        "stermbvar",
        "The code of a bound variable of index ` A ` is a semiterm with "
        "` N ` bound variables if and only if ` A < N ` .",
        f"|- ( {c} -> ( {P} e. ( STerm ` N ) <-> A < N ) )", S.steps)


def stermfvar():
    S = Steps()
    c = "( N e. NN0 /\\ A e. NN0 )"
    P = "( FVar ` A )"
    n = S.add("simpl", "", f"( {c} -> N e. NN0 )")
    a = S.add("simpr", "", f"( {c} -> A e. NN0 )")
    pc = S.via("syl", a, "tcfvarcl", f"( A e. NN0 -> {P} e. NN0 )")
    e = el2(S, c, n, P, pc)
    t = S.via("syl", a, "tlvfvar", f"( A e. NN0 -> ( TLv ` {P} ) = NN0 )")
    m = S.add("eleqtrrd", f"{n} {t}")
    S.add("mpbird", f"{m} {e}")
    return thm(
        "stermfvar",
        "The code of a free variable is a semiterm with any number of bound "
        "variables.", f"|- ( {c} -> {P} e. ( STerm ` N ) )", S.steps)


def stermconst(label, P, df, word):
    S = Steps()
    c = "N e. NN0"
    n = S.add("id", "", f"( {c} -> {c} )")
    pc = S.a1(c, f"tc{df}nn0", f"{P} e. NN0")
    e = el2(S, c, n, P, pc)
    t = S.a1(c, f"tlv{df}", f"( TLv ` {P} ) = NN0")
    m = S.add("eleqtrrd", f"{n} {t}")
    S.add("mpbird", f"{m} {e}")
    return thm(
        label,
        f"The code ` {P} ` of {word} is a semiterm with any number of bound "
        "variables.", f"|- ( {c} -> {P} e. ( STerm ` N ) )", S.steps)


def stermbin(label, op, st, word):
    S = Steps()
    c = "( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 )"
    P = f"( A {op} B )"
    n = S.add("simp1", "", f"( {c} -> N e. NN0 )")
    a = S.add("simp2", "", f"( {c} -> A e. NN0 )")
    b = S.add("simp3", "", f"( {c} -> B e. NN0 )")
    pc = S.via("syl2anc", f"{a} {b}", f"{st}cl",
               f"( ( A e. NN0 /\\ B e. NN0 ) -> {P} e. NN0 )")
    e = el2(S, c, n, P, pc)
    t = S.via("syl2anc", f"{a} {b}", f"tlv{st[2:]}",
              f"( ( A e. NN0 /\\ B e. NN0 ) -> ( TLv ` {P} ) = ( ( TLv ` A "
              ") i^i ( TLv ` B ) ) )")
    t2 = S.add("eleq2d", t, f"( {c} -> ( N e. ( TLv ` {P} ) <-> N e. ( ( "
               "TLv ` A ) i^i ( TLv ` B ) ) ) )")
    i = S.add("elin", "", "( N e. ( ( TLv ` A ) i^i ( TLv ` B ) ) <-> ( "
              "N e. ( TLv ` A ) /\\ N e. ( TLv ` B ) ) )")
    l = S.add("bitrd", f"{e} {t2}")
    l2 = S.add("bitrdi", f"{l} {i}")
    ea = el2(S, c, n, "A", a)
    eb = el2(S, c, n, "B", b)
    r = S.add("anbi12d", f"{ea} {eb}")
    S.add("bitr4d", f"{l2} {r}")
    return thm(
        label,
        f"The code ` {P} ` of a {word} is a semiterm with ` N ` bound "
        "variables if and only if both arguments are.",
        f"|- ( {c} -> ( {P} e. ( STerm ` N ) <-> ( A e. ( STerm ` N ) /\\ "
        "B e. ( STerm ` N ) ) ) )", S.steps)


def stermbincl(label, op, base, word):
    S = Steps()
    c = "( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) )"
    P = f"( A {op} B )"
    sa = S.add("simpl", "", f"( {c} -> A e. ( STerm ` N ) )")
    sb = S.add("simpr", "", f"( {c} -> B e. ( STerm ` N ) )")
    n = S.via("syl", sa, "stermdm", "( A e. ( STerm ` N ) -> N e. NN0 )")
    a = S.via("syl", sa, "stermelnn0", "( A e. ( STerm ` N ) -> A e. NN0 )")
    b = S.via("syl", sb, "stermelnn0", "( B e. ( STerm ` N ) -> B e. NN0 )")
    e = S.via("syl3anc", f"{n} {a} {b}", base,
              f"( ( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 ) -> ( {P} e. ( STerm"
              " ` N ) <-> ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) ) )")
    i = S.add("id", "", f"( {c} -> {c} )")
    S.add("mpbird", f"{i} {e}")
    return thm(
        label,
        f"The semiterms with ` N ` bound variables are closed under the "
        f"code ` {op} ` of a {word}.",
        f"|- ( {c} -> {P} e. ( STerm ` N ) )", S.steps)


def goal(X, a="a", b="b"):
    """The conclusion of ~ sterminv for ` X ` with bound ` a ` , ` b ` ."""
    return (f"( ( E. {a} e. NN0 ( {a} < N /\\ {X} = ( BVar ` {a} ) ) \\/ "
            f"E. {a} e. NN0 {X} = ( FVar ` {a} ) ) \\/ ( {X} = 0n \\/ {X} = "
            f"1n ) \\/ E. {a} e. ( STerm ` N ) E. {b} e. ( STerm ` N ) ( {X} "
            f"= ( {a} +n {b} ) \\/ {X} = ( {a} .n {b} ) ) )")


def sterminv():
    S = Steps()
    X = "X"
    G = goal(X)
    EB = f"E. a e. NN0 ( a < N /\\ {X} = ( BVar ` a ) )"
    EF = f"E. a e. NN0 {X} = ( FVar ` a )"
    EO = (f"E. a e. ( STerm ` N ) E. b e. ( STerm ` N ) ( {X} = ( a +n b ) "
          f"\\/ {X} = ( a .n b ) )")
    base = Ctx(S, "( N e. NN0 /\\ X e. ( STerm ` N ) )")
    n = base.add("n", "simpl", "", "N e. NN0")
    xs = base.add("xs", "simpr", "", "X e. ( STerm ` N )")
    x0 = S.via("syl", xs, "stermelnn0",
               "( X e. ( STerm ` N ) -> X e. NN0 )")
    base.put("p0", "X e. NN0", x0)
    e = el2(S, base.s, n, X, x0)
    base.put("mem", "N e. ( TLv ` X )", S.add("mpbid", f"{xs} {e}"))
    eqfact(base, X)

    def leaf(c, tree, path):
        s = c.s
        m = S.add("eleqtrd", f"{c.get('mem')} {c.get('eq')}")
        if path in ((True,), (False, True)):
            bv = path == (True,)
            t = "0" if bv else "1"
            A, an, xe = tagcode(c, X, t, "0cn" if bv else "ax-1cn")
            k = "BVar" if bv else "FVar"
            cv = S.via("syl", an, f"tc{k.lower()}val",
                       f"( {A} e. NN0 -> ( {k} ` {A} ) = ( ( {t} NPair {A} )"
                       f" + 1 ) )")
            xb = S.add("eqtr4d", f"{xe} {cv}")
            f = S.add("fveq2", "", f"( a = {A} -> ( {k} ` a ) = ( {k} ` "
                      f"{A} ) )")
            h = S.add("eqeq2d", f, f"( a = {A} -> ( {X} = ( {k} ` a ) <-> "
                      f"{X} = ( {k} ` {A} ) ) )")
            if bv:
                le = S.via("syl", m, "eluzle",
                           f"( N e. ( ZZ>= ` ( {A} + 1 ) ) -> ( {A} + 1 ) "
                           "<_ N )")
                lt = S.via("syl2anc", f"{an} {c.get('n')}", "nn0ltp1le",
                           f"( ( {A} e. NN0 /\\ N e. NN0 ) -> ( {A} < N <-> "
                           f"( {A} + 1 ) <_ N ) )")
                l = S.add("mpbird", f"{le} {lt}")
                xb = S.add("jca", f"{l} {xb}")
                b = S.add("breq1", "", f"( a = {A} -> ( a < N <-> {A} < N )"
                          " )")
                h = S.add("anbi12d", f"{b} {h}")
                body = f"( a < N /\\ {X} = ( BVar ` a ) )"
                inst = f"( {A} < N /\\ {X} = ( BVar ` {A} ) )"
                ex = EB
            else:
                body = f"{X} = ( FVar ` a )"
                inst = f"{X} = ( FVar ` {A} )"
                ex = EF
            rv = S.add("rspcev", h, f"( ( {A} e. NN0 /\\ {inst} ) -> {ex} )")
            r = S.add("syl2anc", f"{an} {xb} {rv}")
            o = S.add("orcd" if bv else "olcd", r,
                      f"( {s} -> ( {EB} \\/ {EF} ) )")
            return S.add("3mix1d", o, f"( {s} -> {G} )")
        if path == (False, False, True):
            return S.add("3mix2d", c.get("cond"), f"( {s} -> {G} )")
        if path == (False, False, False, True):
            A, B = f"( CFst ` {X} )", f"( CSnd ` {X} )"
            r = RN(X)
            bl = S.via("syl", m, "tlvbinlem",
                       f"( N e. ( ( {r} ` {A} ) i^i ( {r} ` {B} ) ) -> ( ( "
                       f"{A} e. ( 0 ..^ {X} ) /\\ {B} e. ( 0 ..^ {X} ) ) /\\ "
                       f"( N e. ( TLv ` {A} ) /\\ N e. ( TLv ` {B} ) ) ) )")
            l = S.add("simpld", bl)
            rr = S.add("simprd", bl)
            fins = []
            for v, sel in ((A, "simpld"), (B, "simprd")):
                fz = S.add(sel, l)
                f0 = S.via("syl", fz, "elfzonn0",
                           f"( {v} e. ( 0 ..^ {X} ) -> {v} e. NN0 )")
                nv = S.add(sel, rr)
                ev = el2(S, s, c.get("n"), v, f0)
                sv = S.add("mpbird", f"{nv} {ev}")
                fins.append((f0, sv))
            c.put("fa0", f"{A} e. NN0", fins[0][0])
            c.put("fb0", f"{B} e. NN0", fins[1][0])
            c.put("sa", f"{A} e. ( STerm ` N )", fins[0][1])
            c.put("sb", f"{B} e. ( STerm ` N )", fins[1][1])
            OR = f"( {X} = ( {A} +n {B} ) \\/ {X} = ( {A} .n {B} ) )"
            subs = []
            for t, op, st in ((4, "+n", "tcpln"), (5, ".n", "tcmun")):
                d = c.ext(f"( CTag ` {X} ) = {t}")
                ds = d.s
                tc = S.add("eqeltrd", f"{d.get('cond')} "
                           + S.a1(ds, f"{t}cn", f"{t} e. CC"))
                fc = S.add("nn0cnd", d.get("fa0"))
                Q = f"( {A} NPair {B} )"
                cp = S.via("syl3anc", f"{d.get('p0')} {tc} {fc}", "ccodepair",
                           f"( ( {X} e. NN0 /\\ ( CTag ` {X} ) e. CC /\\ {A} "
                           f"e. CC ) -> ( {A} e. NN0 /\\ {B} e. NN0 /\\ {X} = "
                           f"( ( ( CTag ` {X} ) NPair {Q} ) + 1 ) ) )")
                xe = S.add("simp3d", cp)
                p1 = S.add("oveq1d", d.get("cond"),
                           f"( {ds} -> ( ( CTag ` {X} ) NPair {Q} ) = "
                           f"( {t} NPair {Q} ) )")
                p2 = S.add("oveq1d", p1,
                           f"( {ds} -> ( ( ( CTag ` {X} ) NPair {Q} ) + 1 ) "
                           f"= ( ( {t} NPair {Q} ) + 1 ) )")
                xe2 = S.add("eqtrd", f"{xe} {p2}")
                cv = S.via("syl2anc", f"{d.get('fa0')} {d.get('fb0')}",
                           f"{st}val",
                           f"( ( {A} e. NN0 /\\ {B} e. NN0 ) -> ( {A} {op} "
                           f"{B} ) = ( ( {t} NPair {Q} ) + 1 ) )")
                xb = S.add("eqtr4d", f"{xe2} {cv}")
                o = S.add("orcd" if t == 4 else "olcd", xb,
                          f"( {ds} -> {OR} )")
                h1 = []
                for o2 in ("+n", ".n"):
                    q = S.add("oveq1", "", f"( a = {A} -> ( a {o2} b ) = "
                              f"( {A} {o2} b ) )")
                    h1.append(S.add("eqeq2d", q, f"( a = {A} -> ( {X} = "
                                    f"( a {o2} b ) <-> {X} = ( {A} {o2} b )"
                                    " ) )"))
                ha = S.add("orbi12d", " ".join(h1))
                h2 = []
                for o2 in ("+n", ".n"):
                    q = S.add("oveq2", "", f"( b = {B} -> ( {A} {o2} b ) = "
                              f"( {A} {o2} {B} ) )")
                    h2.append(S.add("eqeq2d", q, f"( b = {B} -> ( {X} = "
                                    f"( {A} {o2} b ) <-> {X} = ( {A} {o2} "
                                    f"{B} ) ) )"))
                hb = S.add("orbi12d", " ".join(h2))
                rv = S.add("rspc2ev", f"{ha} {hb}",
                           f"( ( {A} e. ( STerm ` N ) /\\ {B} e. ( STerm ` N "
                           f") /\\ {OR} ) -> {EO} )")
                subs.append(S.add("syl3anc",
                                  f"{d.get('sa')} {d.get('sb')} {o} {rv}"))
            j = S.add("mpjaodan", f"{subs[0]} {subs[1]} {c.get('cond')}")
            return S.add("3mix3d", j, f"( {s} -> {G} )")
        no = S.a1(s, "noel", "-. N e. (/)")
        x = S.add("pm2.21d", no, f"( {s} -> ( N e. (/) -> {G} ) )")
        return S.add("mpd", f"{m} {x}")

    split(S, base, D(X), leaf)
    return thm(
        "sterminv",
        "Inversion for semiterms: a semiterm with ` N ` bound variables is "
        "the code of a bound variable of index below ` N ` , of a free "
        "variable, of zero or one, or a sum or product of two such "
        "semiterms.",
        f"|- ( ( N e. NN0 /\\ X e. ( STerm ` N ) ) -> {G} )", S.steps,
        ["$d a b N $.", "$d a b X $."])


U = "( S i^i ( STerm ` N ) )"
HB = "A. a e. NN0 ( a < N -> ( BVar ` a ) e. S )"
HF = "A. a e. NN0 ( FVar ` a ) e. S"
HC = "( 0n e. S /\\ 1n e. S )"
HO = (f"A. a e. {U} A. b e. {U} ( ( a +n b ) e. S /\\ "
      "( a .n b ) e. S )")
PH = f"( N e. NN0 /\\ ( ( {HB} /\\ {HF} ) /\\ {HC} /\\ {HO} ) )"


def stermind():
    S = Steps()
    T = "{ x e. NN0 | ( x e. ( STerm ` N ) -> x e. S ) }"
    base = Ctx(S, PH)
    base.add("n", "simpl", "", "N e. NN0")
    h = base.add("h", "simpr", "", f"( ( {HB} /\\ {HF} ) /\\ {HC} /\\ {HO} )")
    h1 = base.add("h1", "simp1d", h, f"( {HB} /\\ {HF} )")
    base.add("hb", "simpld", h1, HB)
    base.add("hf", "simprd", h1, HF)
    h2 = base.add("h2", "simp2d", h, HC)
    base.add("h0", "simpld", h2, "0n e. S")
    base.add("h1n", "simprd", h2, "1n e. S")
    base.add("ho", "simp3d", h, HO)

    def tin(v):
        """Membership of ` v ` in ` T ` ."""
        a = S.add("eleq1", "", f"( x = {v} -> ( x e. ( STerm ` N ) <-> "
                  f"{v} e. ( STerm ` N ) ) )")
        b = S.add("eleq1", "", f"( x = {v} -> ( x e. S <-> {v} e. S ) )")
        i = S.add("imbi12d", f"{a} {b}")
        return S.add("elrab", i, f"( {v} e. {T} <-> ( {v} e. NN0 /\\ ( {v} "
                     f"e. ( STerm ` N ) -> {v} e. S ) ) )")

    Cn = base.ext("n e. NN0")
    Cn.put("n0", "n e. NN0", Cn.get("cond"))
    C = Cn.ext(f"( 0 ..^ n ) C_ {T}")
    C.put("sub", f"( 0 ..^ n ) C_ {T}", C.get("cond"))
    Dc = C.ext("n e. ( STerm ` N )")
    inv = S.via("syl2anc", f"{Dc.get('n')} {Dc.get('cond')}", "sterminv",
                f"( ( N e. NN0 /\\ n e. ( STerm ` N ) ) -> {goal('n', 'y', 'z')} )")
    ds = Dc.s
    # Bound variables.
    Ea = Dc.ext("y e. NN0")
    q1 = S.add("breq1", "", "( a = y -> ( a < N <-> y < N ) )")
    q2 = S.add("fveq2", "", "( a = y -> ( BVar ` a ) = ( BVar ` y ) )")
    q3 = S.add("eleq1d", q2, "( a = y -> ( ( BVar ` a ) e. S <-> "
               "( BVar ` y ) e. S ) )")
    q4 = S.add("imbi12d", f"{q1} {q3}")
    q5 = S.add("rspcv", q4, f"( y e. NN0 -> ( {HB} -> ( y < N -> "
               "( BVar ` y ) e. S ) ) )")
    rb = S.add("mpd", f"{Ea.get('hb')} {S.add('syl', Ea.get('cond') + ' ' + q5)}")
    Ea.put("rb", "( y < N -> ( BVar ` y ) e. S )", rb)
    q2 = S.add("fveq2", "", "( a = y -> ( FVar ` a ) = ( FVar ` y ) )")
    q3 = S.add("eleq1d", q2, "( a = y -> ( ( FVar ` a ) e. S <-> "
               "( FVar ` y ) e. S ) )")
    q5 = S.add("rspcv", q3, f"( y e. NN0 -> ( {HF} -> ( FVar ` y ) e. S ) )")
    rf = S.add("mpd", f"{Ea.get('hf')} {S.add('syl', Ea.get('cond') + ' ' + q5)}")
    Ea.put("rf", "( FVar ` y ) e. S", rf)
    E1 = Ea.ext("( y < N /\\ n = ( BVar ` y ) )")
    lt = S.add("simpld", E1.get("cond"))
    eq = S.add("simprd", E1.get("cond"))
    bs = S.add("mpd", f"{lt} {E1.get('rb')}")
    x1 = S.add("ex", S.add("eqeltrd", f"{eq} {bs}"))
    j1 = S.add("rexlimdva", x1)
    E2 = Ea.ext("n = ( FVar ` y )")
    x2 = S.add("ex", S.add("eqeltrd", f"{E2.get('cond')} {E2.get('rf')}"))
    j2 = S.add("rexlimdva", x2)
    c1 = S.add("jaod", f"{j1} {j2}")
    # Constants.
    k = []
    for cst, key in (("0n", "h0"), ("1n", "h1n")):
        E = Dc.ext(f"n = {cst}")
        k.append(S.add("ex", S.add("eqeltrd", f"{E.get('cond')} "
                                   f"{E.get(key)}")))
    c2 = S.add("jaod", " ".join(k))
    # Sums and products.
    Eo = Dc.ext("( y e. ( STerm ` N ) /\\ z e. ( STerm ` N ) )")
    sa = Eo.add("sy", "simpld", Eo.get("cond"), "y e. ( STerm ` N )")
    sb = Eo.add("sz", "simprd", Eo.get("cond"), "z e. ( STerm ` N )")
    Eo.put("y0", "y e. NN0", S.via("syl", sa, "stermelnn0",
           "( y e. ( STerm ` N ) -> y e. NN0 )"))
    Eo.put("z0", "z e. NN0", S.via("syl", sb, "stermelnn0",
           "( z e. ( STerm ` N ) -> z e. NN0 )"))
    h1 = []
    h2 = []
    for op in ("+n", ".n"):
        q = S.add("oveq1", "", f"( a = y -> ( a {op} b ) = ( y {op} b ) )")
        h1.append(S.add("eleq1d", q, f"( a = y -> ( ( a {op} b ) e. S <-> "
                        f"( y {op} b ) e. S ) )"))
        q = S.add("oveq2", "", f"( b = z -> ( y {op} b ) = ( y {op} z ) )")
        h2.append(S.add("eleq1d", q, f"( b = z -> ( ( y {op} b ) e. S <-> "
                        f"( y {op} z ) e. S ) )"))
    ha = S.add("anbi12d", " ".join(h1))
    hb = S.add("anbi12d", " ".join(h2))
    r2 = S.add("rspc2v", f"{ha} {hb}",
               f"( ( y e. {U} /\\ z e. {U} ) -> ( {HO} -> ( ( y +n z ) e. "
               "S /\\ ( y .n z ) e. S ) ) )")
    k = []
    for op, st, sel in (("+n", "tcpln", "simpld"), (".n", "tcmun", "simprd")):
        E = Eo.ext(f"n = ( y {op} z )")
        es = E.s
        nz = S.add("nn0zd", E.get("n0"))
        us = []
        for v, gt in (("y", "gt1"), ("z", "gt2")):
            l = S.via("syl2anc", f"{E.get('y0')} {E.get('z0')}", f"{st}{gt}",
                      f"( ( y e. NN0 /\\ z e. NN0 ) -> {v} < ( y {op} z ) )")
            l2 = S.add("breqtrrd", f"{l} {E.get('cond')}",
                       f"( {es} -> {v} < n )")
            j = S.add("3jca", f"{E.get(v + '0')} {nz} {l2}")
            fz = S.add("elfzo0z", "", f"( {v} e. ( 0 ..^ n ) <-> ( {v} e. "
                       f"NN0 /\\ n e. ZZ /\\ {v} < n ) )")
            f = S.add("sylibr", f"{j} {fz}")
            vt = S.add("sseldd", f"{E.get('sub')} {f}",
                       f"( {es} -> {v} e. {T} )")
            v2 = S.add("simprd", S.add("sylib", f"{vt} {tin(v)}"))
            vs = S.add("mpd", f"{E.get('s' + v)} {v2}")
            us.append(S.add("elind", f"{vs} {E.get('s' + v)}",
                            f"( {es} -> {v} e. {U} )"))
        r = S.add("syl", f"{S.add('jca', ' '.join(us))} {r2}")
        p = S.add("mpd", f"{E.get('ho')} {r}")
        ps = S.add(sel, p)
        k.append(S.add("ex", S.add("eqeltrd", f"{E.get('cond')} {ps}")))
    c3 = S.add("rexlimdvva", S.add("jaod", " ".join(k)))
    all3 = S.add("3jaod", f"{c1} {c2} {c3}")
    ns = S.add("mpd", f"{inv} {all3}")
    e1 = S.add("ex", ns)
    j = S.add("jca", f"{C.get('n0')} {e1}")
    nt = S.add("sylibr", f"{j} {tin('n')}")
    e2 = S.add("ex", nt)
    rg = S.add("ralrimiva", e2)
    sr = S.a1(PH, "ssrab2", f"{T} C_ NN0")
    ind = S.via("syl2anc", f"{sr} {rg}", "nn0frecsind",
                f"( ( {T} C_ NN0 /\\ A. n e. NN0 ( ( 0 ..^ n ) C_ {T} -> "
                f"n e. {T} ) ) -> {T} = NN0 )")
    F = base.ext("x e. ( STerm ` N )")
    x0 = S.via("syl", F.get("cond"), "stermelnn0",
               "( x e. ( STerm ` N ) -> x e. NN0 )")
    ti = S.add("adantr", ind, f"( {F.s} -> {T} = NN0 )")
    xt = S.add("eleqtrrd", f"{x0} {ti}", f"( {F.s} -> x e. {T} )")
    rab = S.add("rabid", "", f"( x e. {T} <-> ( x e. NN0 /\\ ( x e. ( STerm "
                "` N ) -> x e. S ) ) )")
    xi = S.add("simprd", S.add("sylib", f"{xt} {rab}"))
    xs = S.add("mpd", f"{F.get('cond')} {xi}")
    S.add("ssrdv", S.add("ex", xs), f"( {PH} -> ( STerm ` N ) C_ S )")
    return thm(
        "stermind",
        "Structural induction for semiterms with ` N ` bound variables, in "
        "set form: a set ` S ` that contains the codes of the bound "
        "variables of index below ` N ` , of all free variables, of zero "
        "and one, and that is closed under sums and products of its "
        "semiterms, contains all semiterms.  Proved by strong induction "
        "with ~ nn0frecsind and ~ sterminv .",
        f"|- ( {PH} -> ( STerm ` N ) C_ S )", S.steps,
        ["$d a b n x y z N $.", "$d a b n x y z S $."])


def stermmono():
    S = Steps()
    M = "( STerm ` M )"
    base = Ctx(S, "( N e. NN0 /\\ M e. ( ZZ>= ` N ) )")
    n = base.add("n", "simpl", "", "N e. NN0")
    mz = base.add("mz", "simpr", "", "M e. ( ZZ>= ` N )")
    m0 = base.put("m0", "M e. NN0", S.via(
        "syl2anc", f"{n} {mz}", "eluznn0",
        "( ( N e. NN0 /\\ M e. ( ZZ>= ` N ) ) -> M e. NN0 )"))
    Ea = base.ext("a e. NN0")
    E1 = Ea.ext("a < N")
    es = E1.s
    ar = S.add("nn0red", Ea.get("cond"))
    a = S.add("adantr", ar, f"( {es} -> a e. RR )")
    nr = S.add("nn0red", E1.get("n"))
    mr = S.add("nn0red", E1.get("m0"))
    le = S.via("syl", E1.get("mz"), "eluzle",
               "( M e. ( ZZ>= ` N ) -> N <_ M )")
    lt = S.add("ltletrd", f"{a} {nr} {mr} {E1.get('cond')} {le}")
    a0 = S.add("adantr", Ea.get("cond"), f"( {es} -> a e. NN0 )")
    b = S.via("syl2anc", f"{E1.get('m0')} {a0}",
              "stermbvar", f"( ( M e. NN0 /\\ a e. NN0 ) -> ( ( BVar ` a ) "
              f"e. {M} <-> a < M ) )")
    bx = S.add("ex", S.add("mpbird", f"{lt} {b}"))
    hb = S.add("ralrimiva", bx, f"( {base.s} -> A. a e. NN0 ( a < N -> "
               f"( BVar ` a ) e. {M} ) )")
    hf = S.add("ralrimiva", S.via(
        "syl2anc", f"{Ea.get('m0')} {Ea.get('cond')}", "stermfvar",
        f"( ( M e. NN0 /\\ a e. NN0 ) -> ( FVar ` a ) e. {M} )"),
        f"( {base.s} -> A. a e. NN0 ( FVar ` a ) e. {M} )")
    h0 = S.via("syl", m0, "stermzero", f"( M e. NN0 -> 0n e. {M} )")
    h1 = S.via("syl", m0, "stermone", f"( M e. NN0 -> 1n e. {M} )")
    UM = f"( {M} i^i ( STerm ` N ) )"
    Eo = base.ext(f"( a e. {UM} /\\ b e. {UM} )")
    os_ = []
    for v, sel in (("a", "simpld"), ("b", "simprd")):
        x = S.add(sel, Eo.get("cond"))
        os_.append(S.via("syl", x, "elinel1",
                         f"( {v} e. {UM} -> {v} e. {M} )"))
    cl = []
    for op, lab in (("+n", "stermplncl"), (".n", "stermmuncl")):
        cl.append(S.via("syl2anc", " ".join(os_), lab,
                        f"( ( a e. {M} /\\ b e. {M} ) -> ( a {op} b ) e. "
                        f"{M} )"))
    ho = S.add("ralrimivva", S.add("jca", " ".join(cl)),
               f"( {base.s} -> A. a e. {UM} A. b e. {UM} ( ( a +n b ) e. "
               f"{M} /\\ ( a .n b ) e. {M} ) )")
    j1 = S.add("jca", f"{hb} {hf}")
    j2 = S.add("jca", f"{h0} {h1}")
    j3 = S.add("3jca", f"{j1} {j2} {ho}")
    j = S.add("jca", f"{n} {j3}")
    ph = PH.replace(" S ", f" {M} ").replace(" S )", f" {M} )")
    S.via("syl", j, "stermind", f"( {ph} -> ( STerm ` N ) C_ {M} )")
    return thm(
        "stermmono",
        "A semiterm with ` N ` bound variables is a semiterm with any "
        "larger number ` M ` of bound variables.  Proved with ~ stermind .",
        f"|- ( ( N e. NN0 /\\ M e. ( ZZ>= ` N ) ) -> ( STerm ` N ) C_ {M} )",
        S.steps, ["$d a b M $.", "$d a b N $."])


ALL = [
    tlvval(), tlvbinlem(),
    tlvbvar(), tlvfvar(),
    tlvconst("tlvzero", "0n", 2, "zero", "zero", True),
    tlvconst("tlvone", "1n", 3, "one", "one", False),
    tlvbin("tlvpln", "+n", 4, "tcpln", "sum"),
    tlvbin("tlvmun", ".n", 5, "tcmun", "product"),
    tlvss(),
    stermval(), stermfn(), stermel(), stermel2(), stermss(), stermdm(),
    stermelnn0(), stermbvar(), stermfvar(),
    stermconst("stermzero", "0n", "zero", "zero"),
    stermconst("stermone", "1n", "one", "one"),
    stermbin("stermpln", "+n", "tcpln", "sum"),
    stermbin("stermmun", ".n", "tcmun", "product"),
    stermbincl("stermplncl", "+n", "stermpln", "sum"),
    stermbincl("stermmuncl", ".n", "stermmun", "product"),
    sterminv(), stermind(), stermmono(),
]
