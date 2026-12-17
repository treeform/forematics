"""Semantics of terms under changes of syntax: the value ~ df-tvaln of a
term after raising bound indices with ` TBSh ` , after raising free
variable numbers with ` TSh ` and after substituting a term for a bound
variable with ` TSubst ` , each proved by induction on semiterms with
~ stermind , and the bookkeeping of updated assignments that the
quantifier cases of the formula lemmas use."""
AUTHOR = "opus"
MOD = None
INFRA = ("This is set.mm infrastructure for the semantics of arithmetic, "
         "with no Lean counterpart.")


def R(t):
    """Renders a term or formula tree as set.mm tokens."""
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
    if k == "el":
        return f"{R(t[1])} e. {R(t[2])}"
    raise ValueError(k)


def sub(t, m):
    """Replaces subterms whose rendering is a key of ` m ` ."""
    if R(t) in m:
        return m[R(t)]
    if isinstance(t, str):
        return t
    return (t[0],) + tuple(sub(x, m) for x in t[1:])


WFF = ("eq", "el")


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

    def same(self, ctx, t):
        """Proves ` ( ctx -> t = t ) ` or the biconditional for a wff."""
        if isinstance(t, tuple) and t[0] in WFF:
            return self.add("biidd", "", f"( {ctx} -> ( {R(t)} <-> {R(t)} ) )")
        return self.add("eqidd", "", f"( {ctx} -> {R(t)} = {R(t)} )")

    def cong(self, ctx, t, m):
        """Proves ` ( ctx -> t = t' ) ` , or a biconditional for a wff,
        where ` m ` maps renderings of subterms to pairs of the new term
        and a step proving the equality.  Returns the new term and the
        step name, or the old term and None when nothing changes."""
        key = R(t)
        if key in m:
            return m[key]
        if isinstance(t, str):
            return t, None
        k = t[0]
        if k == "ov":
            parts = [t[2], t[1], t[3]]
        elif k == "fv":
            parts = [t[1], t[2]]
        elif k == "if":
            parts = [t[1], t[2], t[3]]
        else:
            parts = [t[1], t[2]]
        res = [self.cong(ctx, p, m) for p in parts]
        if all(s is None for _, s in res):
            return t, None
        olds = list(parts)
        if k == "ov":
            new = ("ov", res[1][0], res[0][0], res[2][0])
            ref = "oveq123d"
            if res[0][1] is None:
                res, olds, ref = res[1:], olds[1:], "oveq12d"
        elif k == "fv":
            new = ("fv", res[0][0], res[1][0])
            ref = "fveq12d"
            if res[0][1] is None:
                res, olds, ref = res[1:], olds[1:], "fveq2d"
        elif k == "if":
            new = ("if", res[0][0], res[1][0], res[2][0])
            ref = "ifbieq12d"
        else:
            new = (k, res[0][0], res[1][0])
            ref = {"eq": "eqeq12d", "el": "eleq12d"}[k]
        names = [s or self.same(ctx, old) for old, (_, s) in zip(olds, res)]
        return new, self.add(ref, " ".join(names), self.eqf(ctx, t, new))

    def eqf(self, ctx, a, b):
        """Formula of an equality or biconditional under a context."""
        if isinstance(a, tuple) and a[0] in WFF:
            return f"( {ctx} -> ( {R(a)} <-> {R(b)} ) )"
        return f"( {ctx} -> {R(a)} = {R(b)} )"


def eqt(S, *steps):
    """Chains equalities with ~ eqtrd ."""
    acc = steps[0]
    for s in steps[1:]:
        acc = S.add("eqtrd", f"{acc} {s}")
    return acc


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem with no Lean counterpart."""
    if not concl.startswith("|- "):
        concl = "|- " + concl
    out = dict(label=label, lean=None, module=MOD, text=f"{text}  {INFRA}",
               hyps=[], concl=concl, steps=steps)
    if dv:
        out["dvlines"] = dv
    return out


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


def concl(stmt):
    """The consequent of an implication, or the statement itself."""
    t = stmt.split()
    if t[0] != "(":
        return stmt
    depth = 0
    for i, x in enumerate(t):
        if x in ("(", "{"):
            depth += 1
        elif x in (")", "}"):
            depth -= 1
        elif x == "->" and depth == 1:
            return " ".join(t[i + 1:-1])
    return stmt


SYL = {1: "syl", 2: "syl2anc", 3: "syl3anc"}


def ap(c, keys, ref, stmt, key=None):
    """Applies the instance ` stmt ` of ` ref ` under context ` c ` to the
    facts or steps ` keys ` ."""
    S = c.S
    if keys:
        hs = " ".join(c.get(k) if c.has(k) else k for k in keys)
        r = S.via(SYL[len(keys)], hs, ref, stmt)
        form = concl(stmt)
    else:
        r = S.a1(c.s, ref, stmt)
        form = stmt
    if key:
        c.put(key, form, r)
    return r


def BVr(x):
    return f"( BVar ` {x} )"


def FVr(x):
    return f"( FVar ` {x} )"


OPS = (("+n", "pln"), (".n", "mun"))


def induct(S, base, N, P, cases, A, astep):
    """Structural induction with ~ stermind on the property tree ` P ` in
    the atom ` t ` , copied from ` agent_gtv ` .  In the cases for sums
    and products the facts ` aS ` and ` bS ` state that the parts are
    semiterms."""
    SET = f"{{ t e. NN0 | {R(P)} }}"

    def px(X):
        return R(sub(P, {"t": X}))

    def tin(X):
        cs = f"t = {X}"
        i = S.add("id", "", f"( {cs} -> {cs} )")
        new, st = S.cong(cs, P, {"t": (X, i)})
        assert R(new) == px(X)
        return S.add("elrab", st, f"( {X} e. {SET} <-> ( {X} e. NN0 /\\ "
                     f"{R(new)} ) )")

    def memb(c, X, cl, p):
        j = S.add("jca", f"{cl} {p}")
        return S.add("sylibr", f"{j} {tin(X)}")

    Ea = base.ext("a e. NN0")
    Ea.put("a0", "a e. NN0", Ea.get("cond"))
    E1 = Ea.ext(f"a < {N}")
    E1.put("lt", f"a < {N}", E1.get("cond"))
    p = cases["bv"](E1)
    cl = ap(E1, ["a0"], "tcbvarcl", f"( a e. NN0 -> {BVr('a')} e. NN0 )")
    hb = S.add("ralrimiva", S.add("ex", memb(E1, BVr("a"), cl, p)))
    p = cases["fv"](Ea)
    cl = ap(Ea, ["a0"], "tcfvarcl", f"( a e. NN0 -> {FVr('a')} e. NN0 )")
    hf = S.add("ralrimiva", memb(Ea, FVr("a"), cl, p))
    hc = []
    for X, k in (("0n", "zero"), ("1n", "one")):
        p = cases[k](base)
        cl = ap(base, [], f"tc{k}nn0", f"{X} e. NN0")
        hc.append(memb(base, X, cl, p))
    UU = f"( {SET} i^i ( STerm ` {N} ) )"
    Eo = base.ext(f"( a e. {UU} /\\ b e. {UU} )")
    for v, sel in (("a", "simpld"), ("b", "simprd")):
        x = S.add(sel, Eo.get("cond"), f"( {Eo.s} -> {v} e. {UU} )")
        i1 = S.via("syl", x, "elinel1", f"( {v} e. {UU} -> {v} e. {SET} )")
        i2 = S.via("syl", x, "elinel2",
                   f"( {v} e. {UU} -> {v} e. ( STerm ` {N} ) )")
        Eo.put(v + "S", f"{v} e. ( STerm ` {N} )", i2)
        r = S.add("sylib", f"{i1} {tin(v)}")
        Eo.put(v + "0", f"{v} e. NN0", S.add("simpld", r))
        Eo.put("p" + v, px(v), S.add("simprd", r))
    ms = []
    for op, k in OPS:
        p = cases[k](Eo)
        cl = ap(Eo, ["a0", "b0"], f"tc{k}cl",
                f"( ( a e. NN0 /\\ b e. NN0 ) -> ( a {op} b ) e. NN0 )")
        ms.append(memb(Eo, f"( a {op} b )", cl, p))
    ho = S.add("ralrimivva", S.add("jca", " ".join(ms)))
    j1 = S.add("jca", f"{hb} {hf}")
    j2 = S.add("jca", " ".join(hc))
    j3 = S.add("3jca", f"{j1} {j2} {ho}")
    j = S.add("jca", f"{base.get('n')} {j3}")
    ind = S.via("syl", j, "stermind",
                f"( ( {N} e. NN0 /\\ ( ( A. a e. NN0 ( a < {N} -> "
                f"( BVar ` a ) e. {SET} ) /\\ A. a e. NN0 ( FVar ` a ) e. "
                f"{SET} ) /\\ ( 0n e. {SET} /\\ 1n e. {SET} ) /\\ "
                f"A. a e. {UU} A. b e. {UU} ( ( a +n b ) e. {SET} /\\ "
                f"( a .n b ) e. {SET} ) ) ) -> ( STerm ` {N} ) C_ {SET} )")
    el = S.add("sseldd", f"{ind} {astep}", f"( {base.s} -> {A} e. {SET} )")
    r = S.add("sylib", f"{el} {tin(A)}")
    return S.add("simprd", r)


def dvs(vs):
    """Distinct variable lines for the induction dummies and ` k ` ."""
    out = ["$d a b t k $."] + [f"$d a b t k {v} $." for v in vs]
    return out


# Values of terms.

M = "( ( Base ` W ) ^m NN0 )"
BW = "( Base ` W )"
TV = "( TValn ` W )"
TVT = ("fv", "TValn", "W")


def vt(Bv, x, Fv="F"):
    """The value of the term ` x ` under assignments ` Bv ` and ` Fv ` ."""
    return f"( {Bv} ( {TV} ` {x} ) {Fv} )"


def vtree(Bv, x, Fv="F"):
    return ("ov", Bv, ("fv", TVT, x), Fv)


def inst(stmt, m):
    """Replaces whole tokens of ` stmt ` by the map ` m ` ."""
    return " ".join(m.get(x, x) for x in stmt.split())


PRE1 = "( W e. V /\\ ( B e. M /\\ F e. M ) /\\ A e. NN0 )"
PRE0 = "( W e. V /\\ ( B e. M /\\ F e. M ) )"
PRE2 = "( W e. V /\\ ( B e. M /\\ F e. M ) /\\ ( A e. NN0 /\\ C e. NN0 ) )"
TVS = {
    "bvar": f"( {PRE1} -> ( B ( TV ` ( BVar ` A ) ) F ) = ( B ` A ) )",
    "fvar": f"( {PRE1} -> ( B ( TV ` ( FVar ` A ) ) F ) = ( F ` A ) )",
    "zero": f"( {PRE0} -> ( B ( TV ` 0n ) F ) = ( 0g ` W ) )",
    "one": f"( {PRE0} -> ( B ( TV ` 1n ) F ) = ( 1r ` W ) )",
    "pln": f"( {PRE2} -> ( B ( TV ` ( A +n C ) ) F ) = ( ( B ( TV ` A ) F ) "
           "( +g ` W ) ( B ( TV ` C ) F ) ) )",
    "mun": f"( {PRE2} -> ( B ( TV ` ( A .n C ) ) F ) = ( ( B ( TV ` A ) F ) "
           "( .r ` W ) ( B ( TV ` C ) F ) ) )",
}
OPW = {"pln": "( +g ` W )", "mun": "( .r ` W )"}


def tvi(c, Bv, Fv, args):
    """The instance of ~ tvaln<c> for the assignments and arguments."""
    m = {"V": "V", "B": Bv, "F": Fv, "M": M, "TV": TV}
    m.update(dict(zip(["A", "C"], args)))
    return inst(TVS[c], m)


def cterm(c, args):
    return {"zero": "0n", "one": "1n",
            "pln": "( {} +n {} )", "mun": "( {} .n {} )"}[c].format(*args)


def sidev(c, sd, ctor, args):
    """Proves that the value of the constructor term ` ctor ` ( ` args ` )
    under the side ` sd ` (assignments, a fact key for them, and an
    optional syntactic transformation) is the constructor's value."""
    S = c.S
    Bv, Fv, bfk, T = sd
    X = cterm(ctor, args)
    if T:
        x2 = [T["wrap"](a) for a in args]
        e0 = T["eq"](c, ctor, args)
        _, s0 = S.cong(c.s, vtree(Bv, T["wrap"](X), Fv),
                       {T["wrap"](X): (cterm(ctor, x2), e0)})
        nns = [T["nn"](c, a) for a in args]
    else:
        x2, s0, nns = args, None, [c.get(a + "0") for a in args]
    keys = ["w", bfk]
    if nns:
        keys.append(c.S.add("jca", " ".join(nns)))
    e = ap(c, keys, "tvaln" + ctor, tvi(ctor, Bv, Fv, x2))
    return S.add("eqtrd", f"{s0} {e}") if s0 else e


def wrapped(sd, args):
    T = sd[3]
    return [T["wrap"](a) for a in args] if T else list(args)


def gconst(Ls, Rs, ctor):
    def f(c):
        l = sidev(c, Ls, ctor, [])
        r = sidev(c, Rs, ctor, [])
        return c.S.add("eqtr4d", f"{l} {r}")
    return f


def gop(Ls, Rs, ctor):
    def f(c):
        S = c.S
        l = sidev(c, Ls, ctor, ["a", "b"])
        r = sidev(c, Rs, ctor, ["a", "b"])
        la, lb = wrapped(Ls, ["a", "b"])
        ra, rb = wrapped(Rs, ["a", "b"])
        o = OPW[ctor]
        m = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                  f"( {c.s} -> ( {vt(Ls[0], la, Ls[1])} {o} "
                  f"{vt(Ls[0], lb, Ls[1])} ) = ( {vt(Rs[0], ra, Rs[1])} {o} "
                  f"{vt(Rs[0], rb, Rs[1])} ) )")
        return S.add("eqtr4d", f"{S.add('eqtrd', f'{l} {m}')} {r}")
    return f


def generic(Ls, Rs):
    return dict(zero=gconst(Ls, Rs, "zero"), one=gconst(Ls, Rs, "one"),
                pln=gop(Ls, Rs, "pln"), mun=gop(Ls, Rs, "mun"))


def shtrans(F, cl, lvl):
    """The transformation ` TBSh ` or ` TSh ` ."""
    lo = F.lower()

    def wrap(x):
        return f"( {F} ` {x} )"

    def eq(c, ctor, args):
        if not args:
            X = cterm(ctor, [])
            return ap(c, [], f"{lo}{ctor}", f"{wrap(X)} = {X}")
        ab = c.S.add("jca", f"{c.get('a0')} {c.get('b0')}")
        return ap(c, [ab], f"{lo}{ctor}",
                  f"( ( a e. NN0 /\\ b e. NN0 ) -> "
                  f"{wrap(cterm(ctor, ['a', 'b']))} = "
                  f"{cterm(ctor, [wrap('a'), wrap('b')])} )")

    def nn(c, v):
        s = ap(c, [v + "S"], cl, f"( {v} e. ( STerm ` N ) -> {wrap(v)} e. "
               f"( STerm ` {lvl} ) )")
        return ap(c, [s], "stermelnn0", f"( {wrap(v)} e. ( STerm ` {lvl} ) "
                  f"-> {wrap(v)} e. NN0 )")
    return dict(wrap=wrap, eq=eq, nn=nn)


def base3(S, ph, third):
    """The context ` ( W e. V /\\ ( B e. M /\\ F e. M ) /\\ third ) ` ."""
    base = Ctx(S, ph)
    base.add("w", "simp1", "", "W e. V")
    base.add("bf", "simp2", "", f"( B e. {M} /\\ F e. {M} )")
    base.add("bm", "simpld", base.get("bf"), f"B e. {M}")
    base.add("fm", "simprd", base.get("bf"), f"F e. {M}")
    return base


def tvalnsbsh():
    S = Steps()
    XB = "( X Consn B )"
    ph = (f"( W e. V /\\ ( B e. {M} /\\ F e. {M} ) /\\ ( X e. {BW} /\\ "
          "A e. ( STerm ` N ) ) )")
    base = base3(S, ph, None)
    base.add("x", "simp3l", "", f"X e. {BW}")
    base.add("hA", "simp3r", "", "A e. ( STerm ` N )")
    ap(base, ["hA"], "stermdm", "( A e. ( STerm ` N ) -> N e. NN0 )", "n")
    ap(base, ["x", "bm"], "consncl",
       f"( ( X e. {BW} /\\ B e. {M} ) -> {XB} e. {M} )", "xbm")
    base.add("xbf", "jca", f"{base.get('xbm')} {base.get('fm')}",
             f"( {XB} e. {M} /\\ F e. {M} )")
    TB = shtrans("TBSh", "stermoptbshcl", "( N + 1 )")
    Ls = ("B", "F", "bf", None)
    Rs = (XB, "F", "xbf", TB)
    P = ("eq", vtree("B", "t"), vtree(XB, ("fv", "TBSh", "t")))

    def bv(c):
        e1 = ap(c, ["w", "bf", "a0"], "tvalnbvar", tvi("bvar", "B", "F",
                                                        ["a"]))
        sh = ap(c, ["a0"], "tbshbvar", "( a e. NN0 -> ( TBSh ` ( BVar ` a ) "
                ") = ( BVar ` ( a + 1 ) ) )")
        k = "( TBSh ` ( BVar ` a ) )"
        _, s0 = S.cong(c.s, vtree(XB, k), {k: ("( BVar ` ( a + 1 ) )", sh)})
        a1 = ap(c, ["a0"], "peano2nn0", "( a e. NN0 -> ( a + 1 ) e. NN0 )")
        e2 = ap(c, ["w", "xbf", a1], "tvalnbvar",
                tvi("bvar", XB, "F", ["( a + 1 )"]))
        e3 = ap(c, ["x", "bm", "a0"], "consnp1",
                f"( ( X e. {BW} /\\ B e. {M} /\\ a e. NN0 ) -> "
                f"( {XB} ` ( a + 1 ) ) = ( B ` a ) )")
        return S.add("eqtr4d", f"{e1} {eqt(S, s0, e2, e3)}")

    def fv(c):
        e1 = ap(c, ["w", "bf", "a0"], "tvalnfvar", tvi("fvar", "B", "F",
                                                        ["a"]))
        sh = ap(c, ["a0"], "tbshfvar", "( a e. NN0 -> ( TBSh ` ( FVar ` a ) "
                ") = ( FVar ` a ) )")
        k = "( TBSh ` ( FVar ` a ) )"
        _, s0 = S.cong(c.s, vtree(XB, k), {k: ("( FVar ` a )", sh)})
        e2 = ap(c, ["w", "xbf", "a0"], "tvalnfvar",
                tvi("fvar", XB, "F", ["a"]))
        return S.add("eqtr4d", f"{e1} {eqt(S, s0, e2)}")

    cases = dict(bv=bv, fv=fv, **generic(Ls, Rs))
    induct(S, base, "N", P, cases, "A", base.get("hA"))
    return thm("tvalnsbsh", "Raising the bound indices of a semiterm with "
               "` TBSh ` and extending the assignment of bound variables "
               "with ~ df-consn does not change its value ~ df-tvaln .  "
               "Proved by structural induction with ~ stermind .",
               f"( {ph} -> {R(sub(P, {'t': 'A'}))} )", S.steps,
               dvs(["W", "V", "B", "F", "X", "A", "N"]))


G = "( k e. NN0 |-> ( F ` ( k + 1 ) ) )"


def tvalnstailcl():
    S = Steps()
    ph = "F e. ( X ^m NN0 )"
    base = Ctx(S, ph)
    base.put("fm", ph, S.add("id", "", f"( {ph} -> {ph} )"))
    ap(base, ["fm"], "elmapi", f"( {ph} -> F : NN0 --> X )", "fmap")
    c = base.ext("k e. NN0")
    k1 = ap(c, ["cond"], "peano2nn0", "( k e. NN0 -> ( k + 1 ) e. NN0 )")
    v = S.add("ffvelcdmd", f"{c.get('fmap')} {k1}")
    fm = S.add("fmptd", f"{v} " + S.add("eqid", "", f"{G} = {G}"),
               f"( {ph} -> {G} : NN0 --> X )")
    xv = ap(base, ["fm"], "elmapex",
            f"( {ph} -> ( X e. _V /\\ NN0 e. _V ) )")
    xv = S.add("simpld", xv)
    nv = S.a1(ph, "nn0ex", "NN0 e. _V")
    S.add("elmapdd", f"{xv} {nv} {fm}", f"( {ph} -> {G} e. ( X ^m NN0 ) )")
    return thm("tvalnstailcl", "The assignment of free variables shifted "
               "down by one, as used by ~ tvalnssh , is again an "
               "assignment.", f"( {ph} -> {G} e. ( X ^m NN0 ) )", S.steps,
               ["$d k F $.", "$d k X $."])


def tvalnssh():
    S = Steps()
    ph = f"( W e. V /\\ ( B e. {M} /\\ F e. {M} ) /\\ A e. ( STerm ` N ) )"
    base = base3(S, ph, None)
    base.add("hA", "simp3", "", "A e. ( STerm ` N )")
    ap(base, ["hA"], "stermdm", "( A e. ( STerm ` N ) -> N e. NN0 )", "n")
    ap(base, ["fm"], "tvalnstailcl", f"( F e. {M} -> {G} e. {M} )", "gm")
    base.add("bg", "jca", f"{base.get('bm')} {base.get('gm')}",
             f"( B e. {M} /\\ {G} e. {M} )")
    TS = shtrans("TSh", "stermoptshcl", "N")
    Ls = ("B", "F", "bf", TS)
    Rs = ("B", G, "bg", None)
    P = ("eq", vtree("B", ("fv", "TSh", "t")), vtree("B", "t", G))

    def bv(c):
        sh = ap(c, ["a0"], "tshbvar", "( a e. NN0 -> ( TSh ` ( BVar ` a ) "
                ") = ( BVar ` a ) )")
        k = "( TSh ` ( BVar ` a ) )"
        _, s0 = S.cong(c.s, vtree("B", k), {k: ("( BVar ` a )", sh)})
        e1 = ap(c, ["w", "bf", "a0"], "tvalnbvar",
                tvi("bvar", "B", "F", ["a"]))
        e2 = ap(c, ["w", "bg", "a0"], "tvalnbvar",
                tvi("bvar", "B", G, ["a"]))
        return S.add("eqtr4d", f"{eqt(S, s0, e1)} {e2}")

    def fv(c):
        sh = ap(c, ["a0"], "tshfvar", "( a e. NN0 -> ( TSh ` ( FVar ` a ) "
                ") = ( FVar ` ( a + 1 ) ) )")
        k = "( TSh ` ( FVar ` a ) )"
        _, s0 = S.cong(c.s, vtree("B", k), {k: ("( FVar ` ( a + 1 ) )", sh)})
        a1 = ap(c, ["a0"], "peano2nn0", "( a e. NN0 -> ( a + 1 ) e. NN0 )")
        e1 = ap(c, ["w", "bf", a1], "tvalnfvar",
                tvi("fvar", "B", "F", ["( a + 1 )"]))
        e2 = ap(c, ["w", "bg", "a0"], "tvalnfvar",
                tvi("fvar", "B", G, ["a"]))
        q = S.add("eqid", "", f"{G} = {G}")
        o = S.add("oveq1", "", "( k = a -> ( k + 1 ) = ( a + 1 ) )")
        o = S.add("fveq2d", o, "( k = a -> ( F ` ( k + 1 ) ) = "
                  "( F ` ( a + 1 ) ) )")
        x = S.add("fvexd", "", f"( {c.s} -> ( F ` ( a + 1 ) ) e. _V )")
        t = S.add("fvmptd3", f"{q} {o} {c.get('a0')} {x}",
                  f"( {c.s} -> ( {G} ` a ) = ( F ` ( a + 1 ) ) )")
        return S.add("eqtr4d", f"{eqt(S, s0, e1)} {eqt(S, e2, t)}")

    cases = dict(bv=bv, fv=fv, **generic(Ls, Rs))
    induct(S, base, "N", P, cases, "A", base.get("hA"))
    return thm("tvalnssh", "Raising the free variable numbers of a semiterm "
               "with ` TSh ` amounts to shifting the assignment of free "
               "variables down by one in the value ~ df-tvaln .  Proved by "
               "structural induction with ~ stermind .",
               f"( {ph} -> {R(sub(P, {'t': 'A'}))} )", S.steps,
               dvs(["W", "V", "B", "F", "A", "N"]))


def tvalnsshconsn():
    S = Steps()
    XF = "( X Consn F )"
    ph = (f"( W e. V /\\ ( B e. {M} /\\ F e. {M} ) /\\ ( X e. {BW} /\\ "
          "A e. ( STerm ` N ) ) )")
    base = base3(S, ph, None)
    base.add("x", "simp3l", "", f"X e. {BW}")
    base.add("hA", "simp3r", "", "A e. ( STerm ` N )")
    xf = ap(base, ["x", "fm"], "consncl",
            f"( ( X e. {BW} /\\ F e. {M} ) -> {XF} e. {M} )")
    bxf = S.add("jca", f"{base.get('bm')} {xf}")
    G2 = f"( k e. NN0 |-> ( {XF} ` ( k + 1 ) ) )"
    e = ap(base, ["w", bxf, "hA"], "tvalnssh",
           f"( ( W e. V /\\ ( B e. {M} /\\ {XF} e. {M} ) /\\ "
           f"A e. ( STerm ` N ) ) -> {vt('B', '( TSh ` A )', XF)} = "
           f"{vt('B', 'A', G2)} )")
    c = base.ext("k e. NN0")
    p = ap(c, ["x", "fm", "cond"], "consnp1",
           f"( ( X e. {BW} /\\ F e. {M} /\\ k e. NN0 ) -> "
           f"( {XF} ` ( k + 1 ) ) = ( F ` k ) )")
    m1 = S.add("mpteq2dva", p,
               f"( {ph} -> {G2} = ( k e. NN0 |-> ( F ` k ) ) )")
    fmap = ap(base, ["fm"], "elmapi", f"( F e. {M} -> F : NN0 --> {BW} )")
    m2 = S.add("feqmptd", fmap,
               f"( {ph} -> F = ( k e. NN0 |-> ( F ` k ) ) )")
    g = S.add("eqtr4d", f"{m1} {m2}")
    o = S.add("oveq2d", g,
              f"( {ph} -> {vt('B', 'A', G2)} = {vt('B', 'A', 'F')} )")
    S.add("eqtrd", f"{e} {o}")
    return thm("tvalnsshconsn", "The value ~ df-tvaln of a semiterm raised "
               "with ` TSh ` under the free assignment ` F ` extended by "
               "` X ` with ~ df-consn is the value of the semiterm under "
               "` F ` .  This is the form of ~ tvalnssh used for "
               "quantifiers.",
               f"( {ph} -> {vt('B', '( TSh ` A )', XF)} = "
               f"{vt('B', 'A', 'F')} )", S.steps,
               [f"$d k {v} $." for v in "W V B F X A N".split()])


def UPD(K, Y):
    return f"( k e. NN0 |-> if ( k = {K} , {Y} , ( B ` k ) ) )"


UPDDV = ["$d k A $.", "$d k B $.", "$d k K $.", "$d k Y $.", "$d k V $.",
         "$d k X $."]


def tvalnsupdval():
    S = Steps()
    ph = "( A e. NN0 /\\ Y e. V )"
    C = UPD("K", "Y")
    q = S.add("eqid", "", f"{C} = {C}")
    i = S.add("id", "", "( k = A -> k = A )")
    tr = ("if", ("eq", "k", "K"), "Y", ("fv", "B", "k"))
    new, cs = S.cong("k = A", tr, {"k": ("A", i)})
    a = S.add("simpl", "", f"( {ph} -> A e. NN0 )")
    y = S.add("simpr", "", f"( {ph} -> Y e. V )")
    b = S.add("fvexd", "", f"( {ph} -> ( B ` A ) e. _V )")
    x = S.add("ifexd", f"{y} {b}", f"( {ph} -> {R(new)} e. _V )")
    S.add("fvmptd3", f"{q} {cs} {a} {x}",
          f"( {ph} -> ( {C} ` A ) = {R(new)} )")
    return thm("tvalnsupdval", "The value at ` A ` of the assignment ` B ` "
               "updated at index ` K ` to ` Y ` .",
               f"( {ph} -> ( {C} ` A ) = {R(new)} )", S.steps,
               UPDDV[:5])


def tvalnsupdcl():
    S = Steps()
    ph = "( B e. ( X ^m NN0 ) /\\ Y e. X )"
    C = UPD("K", "Y")
    base = Ctx(S, ph)
    base.add("bm", "simpl", "", "B e. ( X ^m NN0 )")
    base.add("y", "simpr", "", "Y e. X")
    ap(base, ["bm"], "elmapi", "( B e. ( X ^m NN0 ) -> B : NN0 --> X )",
       "bmap")
    c = base.ext("k e. NN0")
    bk = S.add("ffvelcdmd", f"{c.get('bmap')} {c.get('cond')}")
    ic = S.add("ifcld", f"{c.get('y')} {bk}",
               f"( {c.s} -> if ( k = K , Y , ( B ` k ) ) e. X )")
    fm = S.add("fmptd", f"{ic} " + S.add("eqid", "", f"{C} = {C}"),
               f"( {ph} -> {C} : NN0 --> X )")
    xv = ap(base, ["bm"], "elmapex",
            "( B e. ( X ^m NN0 ) -> ( X e. _V /\\ NN0 e. _V ) )")
    xv = S.add("simpld", xv)
    nv = S.a1(ph, "nn0ex", "NN0 e. _V")
    S.add("elmapdd", f"{xv} {nv} {fm}", f"( {ph} -> {C} e. ( X ^m NN0 ) )")
    return thm("tvalnsupdcl", "Updating an assignment of values in ` X ` at "
               "index ` K ` to a value in ` X ` gives an assignment of "
               "values in ` X ` .",
               f"( {ph} -> {C} e. ( X ^m NN0 ) )", S.steps,
               ["$d k B $.", "$d k K $.", "$d k X $.", "$d k Y $."])


KU = "( K TSubst U )"


def kuwrap(x):
    return f"( {KU} ` {x} )"


def kueq(c, ctor, args):
    if not args:
        X = cterm(ctor, [])
        return ap(c, ["k", "u"], f"tsubst{ctor}",
                  f"( ( K e. NN0 /\\ U e. NN0 ) -> {kuwrap(X)} = {X} )")
    ab = c.S.add("jca", f"{c.get('a0')} {c.get('b0')}")
    return ap(c, ["ku", ab], f"tsubst{ctor}",
              f"( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( a e. NN0 /\\ b e. NN0 ) "
              f") -> {kuwrap(cterm(ctor, ['a', 'b']))} = "
              f"{cterm(ctor, [kuwrap('a'), kuwrap('b')])} )")


def kunn(c, v):
    return ap(c, ["k", "u", v + "S"], "tvalnssubstnn0",
              f"( ( K e. NN0 /\\ U e. NN0 /\\ {v} e. ( STerm ` N ) ) -> "
              f"{kuwrap(v)} e. NN0 )")


KUT = dict(wrap=kuwrap, eq=kueq, nn=kunn)


def bvsplit(c, yes, no):
    """Case split on ` a = K ` in the bound variable case."""
    r1 = yes(c.ext("a = K"))
    r2 = no(c.ext("a =/= K"))
    return c.S.add("pm2.61dane", f"{r1} {r2}")


def kubvar(c, cK):
    """Under ` a = K ` : the substitution at ` ( BVar `` a ) ` is ` U ` ."""
    S = c.S
    tr = ("fv", KU, ("fv", "BVar", "a"))
    _, s = S.cong(c.s, tr, {"a": ("K", cK)})
    t = ap(c, ["k", "u"], "tsubstbvar", f"( ( K e. NN0 /\\ U e. NN0 ) -> "
           f"{kuwrap(BVr('K'))} = U )")
    return S.add("eqtrd", f"{s} {t}")


def kubvarne(c):
    """Under ` a =/= K ` : the substitution fixes ` ( BVar `` a ) ` ."""
    S = c.S
    t = ap(c, ["k", "u", "a0"], "tsubstbvarne",
           f"( ( K e. NN0 /\\ U e. NN0 /\\ a e. NN0 ) -> ( a =/= K -> "
           f"{kuwrap(BVr('a'))} = {BVr('a')} ) )")
    return S.add("mpd", f"{c.get('cond')} {t}")


def tvalnssubstnn0():
    S = Steps()
    ph = "( K e. NN0 /\\ U e. NN0 /\\ A e. ( STerm ` N ) )"
    base = Ctx(S, ph)
    base.add("k", "simp1", "", "K e. NN0")
    base.add("u", "simp2", "", "U e. NN0")
    base.add("hA", "simp3", "", "A e. ( STerm ` N )")
    base.add("ku", "jca", f"{base.get('k')} {base.get('u')}",
             "( K e. NN0 /\\ U e. NN0 )")
    ap(base, ["hA"], "stermdm", "( A e. ( STerm ` N ) -> N e. NN0 )", "n")
    P = ("el", ("fv", KU, "t"), "NN0")

    def bv(c):
        def yes(c1):
            e = kubvar(c1, c1.get("cond"))
            return S.add("eqeltrd", f"{e} {c1.get('u')}")

        def no(c2):
            e = kubvarne(c2)
            cl = ap(c2, ["a0"], "tcbvarcl", "( a e. NN0 -> ( BVar ` a ) e. "
                    "NN0 )")
            return S.add("eqeltrd", f"{e} {cl}")
        return bvsplit(c, yes, no)

    def fv(c):
        e = ap(c, ["k", "u", "a0"], "tsubstfvar",
               f"( ( K e. NN0 /\\ U e. NN0 /\\ a e. NN0 ) -> "
               f"{kuwrap(FVr('a'))} = {FVr('a')} )")
        cl = ap(c, ["a0"], "tcfvarcl", "( a e. NN0 -> ( FVar ` a ) e. NN0 )")
        return S.add("eqeltrd", f"{e} {cl}")

    def const(ctor):
        def f(c):
            e = kueq(c, ctor, [])
            X = cterm(ctor, [])
            cl = ap(c, [], f"tc{ctor}nn0", f"{X} e. NN0")
            return S.add("eqeltrd", f"{e} {cl}")
        return f

    def op(ctor):
        def f(c):
            e = kueq(c, ctor, ["a", "b"])
            X2 = cterm(ctor, [kuwrap("a"), kuwrap("b")])
            cl = ap(c, ["pa", "pb"], f"tc{ctor}cl",
                    f"( ( {kuwrap('a')} e. NN0 /\\ {kuwrap('b')} e. NN0 ) "
                    f"-> {X2} e. NN0 )")
            return S.add("eqeltrd", f"{e} {cl}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln"), mun=op("mun"))
    induct(S, base, "N", P, cases, "A", base.get("hA"))
    return thm("tvalnssubstnn0", "Substituting a code ` U ` for a bound "
               "variable in a semiterm with ~ df-tsubst gives a code.  "
               "Proved by structural induction with ~ stermind .",
               f"( {ph} -> {kuwrap('A')} e. NN0 )", S.steps,
               dvs(["K", "U", "A", "N"]))


Y0 = vt("B", "U", "F")


def substph(K, N):
    return (f"( W e. V /\\ ( B e. {M} /\\ F e. {M} ) /\\ ( {K} e. NN0 /\\ "
            f"( U e. NN0 /\\ {Y0} e. {BW} ) /\\ A e. ( STerm ` {N} ) ) )")


def substconcl(K, N):
    C = UPD(K, Y0)
    return (f"( {substph(K, N)} -> {vt('B', f'( ( {K} TSubst U ) ` A )')} "
            f"= {vt(C, 'A')} )")


def tvalnssubst():
    S = Steps()
    C = UPD("K", Y0)
    ph = substph("K", "N")
    base = base3(S, ph, None)
    base.add("k", "simp31", "", "K e. NN0")
    base.add("uy", "simp32", "", f"( U e. NN0 /\\ {Y0} e. {BW} )")
    base.add("hA", "simp33", "", "A e. ( STerm ` N )")
    base.add("u", "simpld", base.get("uy"), "U e. NN0")
    base.add("y", "simprd", base.get("uy"), f"{Y0} e. {BW}")
    base.add("ku", "jca", f"{base.get('k')} {base.get('u')}",
             "( K e. NN0 /\\ U e. NN0 )")
    ap(base, ["hA"], "stermdm", "( A e. ( STerm ` N ) -> N e. NN0 )", "n")
    ap(base, ["bm", "y"], "tvalnsupdcl",
       f"( ( B e. {M} /\\ {Y0} e. {BW} ) -> {C} e. {M} )", "cm")
    base.add("cf", "jca", f"{base.get('cm')} {base.get('fm')}",
             f"( {C} e. {M} /\\ F e. {M} )")
    Ls = ("B", "F", "bf", KUT)
    Rs = (C, "F", "cf", None)
    P = ("eq", vtree("B", ("fv", KU, "t")), vtree(C, "t"))
    IFa = f"if ( a = K , {Y0} , ( B ` a ) )"

    def bv(c):
        upd = ap(c, ["a0", "y"], "tvalnsupdval",
                 f"( ( a e. NN0 /\\ {Y0} e. {BW} ) -> ( {C} ` a ) = "
                 f"{IFa} )")
        rv = ap(c, ["w", "cf", "a0"], "tvalnbvar",
                tvi("bvar", C, "F", ["a"]))
        c.put("rr", f"{vt(C, BVr('a'))} = {IFa}", S.add("eqtrd",
                                                         f"{rv} {upd}"))

        def yes(c1):
            k = kuwrap(BVr("a"))
            e = kubvar(c1, c1.get("cond"))
            _, l = S.cong(c1.s, vtree("B", k), {k: ("U", e)})
            it = S.add("iftrued", c1.get("cond"),
                       f"( {c1.s} -> {IFa} = {Y0} )")
            r = S.add("eqtrd", f"{c1.get('rr')} {it}")
            return S.add("eqtr4d", f"{l} {r}")

        def no(c2):
            k = kuwrap(BVr("a"))
            e = kubvarne(c2)
            _, s = S.cong(c2.s, vtree("B", k), {k: (BVr("a"), e)})
            e1 = ap(c2, ["w", "bf", "a0"], "tvalnbvar",
                    tvi("bvar", "B", "F", ["a"]))
            nq = S.add("neneqd", c2.get("cond"))
            it = S.add("iffalsed", nq, f"( {c2.s} -> {IFa} = ( B ` a ) )")
            r = S.add("eqtrd", f"{c2.get('rr')} {it}")
            return S.add("eqtr4d", f"{eqt(S, s, e1)} {r}")
        return bvsplit(c, yes, no)

    def fv(c):
        k = kuwrap(FVr("a"))
        e = ap(c, ["k", "u", "a0"], "tsubstfvar",
               f"( ( K e. NN0 /\\ U e. NN0 /\\ a e. NN0 ) -> "
               f"{k} = {FVr('a')} )")
        _, s = S.cong(c.s, vtree("B", k), {k: (FVr("a"), e)})
        e1 = ap(c, ["w", "bf", "a0"], "tvalnfvar",
                tvi("fvar", "B", "F", ["a"]))
        e2 = ap(c, ["w", "cf", "a0"], "tvalnfvar",
                tvi("fvar", C, "F", ["a"]))
        return S.add("eqtr4d", f"{eqt(S, s, e1)} {e2}")

    cases = dict(bv=bv, fv=fv, **generic(Ls, Rs))
    induct(S, base, "N", P, cases, "A", base.get("hA"))
    return thm("tvalnssubst", "Substitution lemma for terms: the value "
               "~ df-tvaln of a semiterm after substituting ` U ` for the "
               "bound variable ` K ` with ~ df-tsubst is its value under the "
               "assignment of bound variables updated at ` K ` to the value "
               "of ` U ` .  Proved by structural induction with ~ stermind .",
               substconcl("K", "N"), S.steps,
               dvs(["W", "V", "B", "F", "K", "U", "A", "N"]))


CONSB = "if ( k = 0 , A , ( B ` ( k - 1 ) ) )"
CONSM = f"( k e. NN0 |-> {CONSB} )"


def tvalnsconsnfv():
    S = Steps()
    ph = "( A e. V /\\ B e. W /\\ J e. NN0 )"
    a = S.add("simp1", "", f"( {ph} -> A e. V )")
    b = S.add("simp2", "", f"( {ph} -> B e. W )")
    j = S.add("simp3", "", f"( {ph} -> J e. NN0 )")
    h1 = S.via("syl2anc", f"{a} {b}", "consnval",
               f"( ( A e. V /\\ B e. W ) -> ( A Consn B ) = {CONSM} )")
    Q = f"( {ph} /\\ k = J )"
    sk = S.add("simpr", "", f"( {Q} -> k = J )")
    tr = ("if", ("eq", "k", "0"), "A", ("fv", "B", ("ov", "k", "-", "1")))
    new, h2 = S.cong(Q, tr, {"k": ("J", sk)})
    bx = S.add("fvexd", "", f"( {ph} -> ( B ` ( J - 1 ) ) e. _V )")
    h4 = S.add("ifexd", f"{a} {bx}", f"( {ph} -> {R(new)} e. _V )")
    S.add("fvmptd", f"{h1} {h2} {j} {h4}",
          f"( {ph} -> ( ( A Consn B ) ` J ) = {R(new)} )")
    return thm("tvalnsconsnfv", "The value of the extension ~ df-consn of an "
               "assignment at any index, as a case distinction.",
               f"( {ph} -> ( ( A Consn B ) ` J ) = {R(new)} )", S.steps,
               [f"$d k {v} $." for v in "A B J V W".split()])


def tvalnsupdconsn():
    S = Steps()
    ph = f"( ( X e. {BW} /\\ Y e. {BW} ) /\\ ( B e. {M} /\\ K e. NN0 ) )"
    C = UPD("K", "Y")
    XB = "( X Consn B )"
    LF = f"( X Consn {C} )"
    RB = f"if ( k = ( K + 1 ) , Y , ( {XB} ` k ) )"
    RF = f"( k e. NN0 |-> {RB} )"
    base = Ctx(S, ph)
    base.add("x", "simpll", "", f"X e. {BW}")
    base.add("y", "simplr", "", f"Y e. {BW}")
    base.add("bm", "simprl", "", f"B e. {M}")
    base.add("kk", "simprr", "", "K e. NN0")
    ap(base, ["bm", "y"], "tvalnsupdcl",
       f"( ( B e. {M} /\\ Y e. {BW} ) -> {C} e. {M} )", "cm")
    lm = ap(base, ["x", "cm"], "consncl",
            f"( ( X e. {BW} /\\ {C} e. {M} ) -> {LF} e. {M} )")
    lmap = ap(base, [lm], "elmapi", f"( {LF} e. {M} -> {LF} : NN0 --> {BW} )")
    lfn = S.add("ffnd", lmap)
    xbm = ap(base, ["x", "bm"], "consncl",
             f"( ( X e. {BW} /\\ B e. {M} ) -> {XB} e. {M} )")
    ap(base, [xbm], "elmapi", f"( {XB} e. {M} -> {XB} : NN0 --> {BW} )",
       "xbmap")
    c = base.ext("k e. NN0")
    v = S.add("ffvelcdmd", f"{c.get('xbmap')} {c.get('cond')}")
    ic = S.add("ifcld", f"{c.get('y')} {v}", f"( {c.s} -> {RB} e. {BW} )")
    rq = S.add("eqid", "", f"{RF} = {RF}")
    rmap = S.add("fmptd", f"{ic} {rq}", f"( {ph} -> {RF} : NN0 --> {BW} )")
    rfn = S.add("ffnd", rmap)
    cj = base.ext("j e. NN0")
    cj.put("j0", "j e. NN0", cj.get("cond"))
    IFL = f"if ( j = 0 , X , ( {C} ` ( j - 1 ) ) )"
    ap(cj, ["x", "cm", "j0"], "tvalnsconsnfv",
       f"( ( X e. {BW} /\\ {C} e. {M} /\\ j e. NN0 ) -> ( {LF} ` j ) = "
       f"{IFL} )", "Lj")
    IFX = "if ( j = 0 , X , ( B ` ( j - 1 ) ) )"
    ap(cj, ["x", "bm", "j0"], "tvalnsconsnfv",
       f"( ( X e. {BW} /\\ B e. {M} /\\ j e. NN0 ) -> ( {XB} ` j ) = "
       f"{IFX} )", "XBj")
    i = S.add("id", "", "( k = j -> k = j )")
    tr = ("if", ("eq", "k", "( K + 1 )"), "Y", ("fv", XB, "k"))
    new, cs = S.cong("k = j", tr, {"k": ("j", i)})
    yx = cj.get("y")
    fx = S.add("fvexd", "", f"( {cj.s} -> ( {XB} ` j ) e. _V )")
    ex = S.add("ifexd", f"{yx} {fx}", f"( {cj.s} -> {R(new)} e. _V )")
    cj.put("Rj", f"( {RF} ` j ) = {R(new)}",
           S.add("fvmptd3", f"{rq} {cs} {cj.get('j0')} {ex}",
                 f"( {cj.s} -> ( {RF} ` j ) = {R(new)} )"))
    RJ = R(new)

    def zero(c0):
        it = S.add("iftrued", c0.get("cond"), f"( {c0.s} -> {IFL} = X )")
        l = S.add("eqtrd", f"{c0.get('Lj')} {it}")
        kp = ap(c0, ["kk"], "nn0p1nn", "( K e. NN0 -> ( K + 1 ) e. NN )")
        nz = ap(c0, [kp], "nnne0", "( ( K + 1 ) e. NN -> ( K + 1 ) =/= 0 )")
        nz = S.add("necomd", nz)
        ne = S.add("eqnetrd", f"{c0.get('cond')} {nz}")
        nq = S.add("neneqd", ne)
        r1 = S.add("iffalsed", nq, f"( {c0.s} -> {RJ} = ( {XB} ` j ) )")
        r2 = S.add("iftrued", c0.get("cond"), f"( {c0.s} -> {IFX} = X )")
        r = eqt(S, c0.get("Rj"), r1, c0.get("XBj"), r2)
        return S.add("eqtr4d", f"{l} {r}")

    def pos(c1):
        nq = S.add("neneqd", c1.get("cond"))
        l1 = S.add("iffalsed", nq,
                   f"( {c1.s} -> {IFL} = ( {C} ` ( j - 1 ) ) )")
        jj = S.add("jca", f"{c1.get('j0')} {c1.get('cond')}")
        jn = S.add("sylibr", f"{jj} " + S.add(
            "elnnne0", "", "( j e. NN <-> ( j e. NN0 /\\ j =/= 0 ) )"))
        jm = ap(c1, [jn], "nnm1nn0", "( j e. NN -> ( j - 1 ) e. NN0 )")
        IFM = "if ( ( j - 1 ) = K , Y , ( B ` ( j - 1 ) ) )"
        u = ap(c1, [jm, "y"], "tvalnsupdval",
               f"( ( ( j - 1 ) e. NN0 /\\ Y e. {BW} ) -> "
               f"( {C} ` ( j - 1 ) ) = {IFM} )")
        jc = S.add("nn0cnd", c1.get("j0"), f"( {c1.s} -> j e. CC )")
        kc = S.add("nn0cnd", c1.get("kk"), f"( {c1.s} -> K e. CC )")
        one = S.a1(c1.s, "ax-1cn", "1 e. CC")
        sa = ap(c1, [jc, one, kc], "subadd2",
                "( ( j e. CC /\\ 1 e. CC /\\ K e. CC ) -> ( ( j - 1 ) = K "
                "<-> ( K + 1 ) = j ) )")
        ec = S.add("eqcom", "", "( ( K + 1 ) = j <-> j = ( K + 1 ) )")
        bb = S.add("bitrdi", f"{sa} {ec}")
        IFN = "if ( j = ( K + 1 ) , Y , ( B ` ( j - 1 ) ) )"
        ib = S.add("ifbid", bb, f"( {c1.s} -> {IFM} = {IFN} )")
        l = eqt(S, c1.get("Lj"), l1, u, ib)
        x1 = S.add("iffalsed", nq,
                   f"( {c1.s} -> {IFX} = ( B ` ( j - 1 ) ) )")
        xb = S.add("eqtrd", f"{c1.get('XBj')} {x1}")
        _, r2 = S.cong(c1.s, new, {f"( {XB} ` j )":
                                   ("( B ` ( j - 1 ) )", xb)})
        r = S.add("eqtrd", f"{c1.get('Rj')} {r2}")
        return S.add("eqtr4d", f"{l} {r}")

    r0 = zero(cj.ext("j = 0"))
    r1 = pos(cj.ext("j =/= 0"))
    pt = S.add("pm2.61dane", f"{r0} {r1}")
    S.add("eqfnfvd", f"{lfn} {rfn} {pt}", f"( {ph} -> {LF} = {RF} )")
    vs = "W B K X Y".split()
    return thm("tvalnsupdconsn", "Extending with ~ df-consn an assignment "
               "updated at index ` K ` is updating the extended assignment "
               "at index ` K + 1 ` .  Used for quantifiers in the "
               "substitution lemma for formulas.",
               f"( {ph} -> {LF} = {RF} )", S.steps,
               ["$d j k $."] + [f"$d j k {v} $." for v in vs])


def tvalnsupdres():
    S = Steps()
    ph = "( B e. ( X ^m NN0 ) /\\ Y e. X )"
    C0 = UPD("0", "Y")
    YB = "( Y Consn B )"
    I = "( 0 ..^ 1 )"
    bm = S.add("simpl", "", f"( {ph} -> B e. ( X ^m NN0 ) )")
    y = S.add("simpr", "", f"( {ph} -> Y e. X )")
    z = S.a1(ph, "0nn0", "0 e. NN0")
    fz = S.add("fzo01", "")
    sides = []
    for F, mk, val in (
            (C0, ("tvalnsupdcl", f"( {ph} -> {C0} e. ( X ^m NN0 ) )"),
             "upd"),
            (YB, ("consncl", f"( ( Y e. X /\\ B e. ( X ^m NN0 ) ) -> {YB} "
                  "e. ( X ^m NN0 ) )"), "cons")):
        r0 = S.add("reseq2i", fz, f"( {F} |` {I} ) = ( {F} |` {{ 0 }} )")
        r0 = S.add("a1i", r0, f"( {ph} -> ( {F} |` {I} ) = "
                   f"( {F} |` {{ 0 }} ) )")
        if val == "upd":
            m = S.add(mk[0], "", mk[1])
        else:
            m = S.via("syl2anc", f"{y} {bm}", mk[0], mk[1])
        mp = S.via("syl", m, "elmapi", f"( {F} e. ( X ^m NN0 ) -> {F} : "
                   "NN0 --> X )")
        fn = S.add("ffnd", mp)
        fr = S.via("syl2anc", f"{fn} {z}", "fnressn",
                   f"( ( {F} Fn NN0 /\\ 0 e. NN0 ) -> ( {F} |` {{ 0 }} ) = "
                   f"{{ <. 0 , ( {F} ` 0 ) >. }} )")
        if val == "upd":
            v = S.via("syl2anc", f"{z} {y}", "tvalnsupdval",
                      f"( ( 0 e. NN0 /\\ Y e. X ) -> ( {C0} ` 0 ) = "
                      "if ( 0 = 0 , Y , ( B ` 0 ) ) )")
            e0 = S.add("eqidd", "", f"( {ph} -> 0 = 0 )")
            it = S.add("iftrued", e0, f"( {ph} -> if ( 0 = 0 , Y , "
                       "( B ` 0 ) ) = Y )")
            v = S.add("eqtrd", f"{v} {it}")
        else:
            v = S.via("syl2anc", f"{y} {bm}", "consn0",
                      f"( ( Y e. X /\\ B e. ( X ^m NN0 ) ) -> ( {YB} ` 0 ) "
                      "= Y )")
        o = S.add("opeq2d", v, f"( {ph} -> <. 0 , ( {F} ` 0 ) >. = "
                  "<. 0 , Y >. )")
        sn = S.add("sneqd", o)
        sides.append(eqt(S, r0, fr, sn))
    S.add("eqtr4d", f"{sides[0]} {sides[1]}")
    return thm("tvalnsupdres", "Updating an assignment at index zero agrees "
               "below one with extending it by ~ df-consn .",
               f"( {ph} -> ( {C0} |` {I} ) = ( {YB} |` {I} ) )", S.steps,
               ["$d k B $.", "$d k X $.", "$d k Y $."])


def tvalnssubst0():
    S = Steps()
    C0 = UPD("0", Y0)
    YB = f"( {Y0} Consn B )"
    I = "( 0 ..^ 1 )"
    ph = (f"( W e. V /\\ ( B e. {M} /\\ F e. {M} ) /\\ ( ( U e. NN0 /\\ "
          f"{Y0} e. {BW} ) /\\ A e. ( STerm ` 1 ) ) )")
    base = base3(S, ph, None)
    base.add("uy", "simp3l", "", f"( U e. NN0 /\\ {Y0} e. {BW} )")
    base.add("hA", "simp3r", "", "A e. ( STerm ` 1 )")
    base.add("y", "simprd", base.get("uy"), f"{Y0} e. {BW}")
    z = S.a1(ph, "0nn0", "0 e. NN0")
    j3 = S.add("3jca", f"{z} {base.get('uy')} {base.get('hA')}")
    e1 = ap(base, ["w", "bf", j3], "tvalnssubst", substconcl("0", "1"))
    cm = ap(base, ["bm", "y"], "tvalnsupdcl",
            f"( ( B e. {M} /\\ {Y0} e. {BW} ) -> {C0} e. {M} )")
    ybm = ap(base, ["y", "bm"], "consncl",
             f"( ( {Y0} e. {BW} /\\ B e. {M} ) -> {YB} e. {M} )")
    j = S.add("3jca", f"{cm} {ybm} {base.get('fm')}")
    rq = ap(base, ["bm", "y"], "tvalnsupdres",
            f"( ( B e. {M} /\\ {Y0} e. {BW} ) -> ( {C0} |` {I} ) = "
            f"( {YB} |` {I} ) )")
    j2 = S.add("jca", f"{base.get('hA')} {rq}")
    e2 = ap(base, ["w", j, j2], "tvalnreseq",
            f"( ( W e. V /\\ ( {C0} e. {M} /\\ {YB} e. {M} /\\ F e. {M} ) "
            f"/\\ ( A e. ( STerm ` 1 ) /\\ ( {C0} |` {I} ) = ( {YB} |` {I} "
            f") ) ) -> {vt(C0, 'A')} = {vt(YB, 'A')} )")
    S.add("eqtrd", f"{e1} {e2}")
    return thm("tvalnssubst0", "Substitution lemma for terms with one bound "
               "variable: the value ~ df-tvaln of a semiterm of level one "
               "after substituting ` U ` for the bound variable zero is its "
               "value under the assignment of bound variables extended by "
               "the value of ` U ` with ~ df-consn .",
               f"( {ph} -> {vt('B', '( ( 0 TSubst U ) ` A )')} = "
               f"{vt(YB, 'A')} )", S.steps,
               [f"$d k {v} $." for v in "W V B F U A".split()])


ALL = [
    tvalnsbsh(), tvalnstailcl(), tvalnssh(), tvalnsshconsn(),
    tvalnsupdval(), tvalnsupdcl(), tvalnssubstnn0(), tvalnssubst(),
    tvalnsconsnfv(), tvalnsupdconsn(), tvalnsupdres(), tvalnssubst0(),
]
