"""Closure of semiterms ` STerm ` under the term operations ` TBSh ` ,
` TSh ` and ` TSubst ` , substitution above the level, commutation of the
shifts and substitution, and injectivity of ` TSh ` on semiterms.  Every
proof is a structural induction with ~ stermind ."""
AUTHOR = "opus"
MOD = None
INFRA = ("This is set.mm infrastructure for codes of terms, with no Lean "
         "counterpart.")


def R(t):
    """Renders a term or formula tree as set.mm tokens."""
    if isinstance(t, str):
        return t
    k = t[0]
    if k == "ov":
        return f"( {R(t[1])} {R(t[2])} {R(t[3])} )"
    if k == "fv":
        return f"( {R(t[1])} ` {R(t[2])} )"
    if k == "eq":
        return f"{R(t[1])} = {R(t[2])}"
    if k == "el":
        return f"{R(t[1])} e. {R(t[2])}"
    if k == "imp":
        return f"( {R(t[1])} -> {R(t[2])} )"
    if k == "ral":
        return f"A. {t[1]} e. {R(t[2])} {R(t[3])}"
    raise ValueError(k)


def sub(t, m):
    """Replaces atoms that are keys of ` m ` ."""
    if isinstance(t, str):
        return m.get(t, t)
    if t[0] == "ral":
        return ("ral", t[1], sub(t[2], m), sub(t[3], m))
    return (t[0],) + tuple(sub(x, m) for x in t[1:])


WFF = ("eq", "el", "imp", "ral")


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
        proving the equality.  Returns the new tree and the step name, or
        the old tree and None when nothing changes.
        """
        if isinstance(t, str):
            if t in m:
                return m[t]
            return t, None
        k = t[0]
        if k == "ral":
            nb, s = self.cong(ctx, t[3], m)
            if s is None:
                return t, None
            new = ("ral", t[1], t[2], nb)
            return new, self.add("ralbidv", s, self.eqf(ctx, t, new))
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
        else:
            new = (k, res[0][0], res[1][0])
            ref = {"eq": "eqeq12d", "el": "eleq12d", "imp": "imbi12d"}[k]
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


BV = ["a", "b", "c", "d", "t", "y", "z"]


def thm(label, text, concl, steps, dvars, bound=BV):
    """Packs one closed theorem with its bound variables ` bound ` distinct
    from each other and from the statement variables ` dvars ` ."""
    dv = " ".join(bound)
    lines = []
    if bound:
        lines = [f"$d {dv} {v} $." for v in dvars]
        if len(bound) > 1:
            lines.insert(0, f"$d {dv} $.")
    return dict(label=label, lean=None, module=MOD, text=f"{text}  {INFRA}",
                hyps=[], concl=concl, steps=steps, dvlines=lines)


# Statements of the lemmas used, for instantiation by token substitution.
LEM = {
    "tbshbvar": "( A e. NN0 -> ( TBSh ` ( BVar ` A ) ) = ( BVar ` ( A + 1 "
                ") ) )",
    "tbshfvar": "( A e. NN0 -> ( TBSh ` ( FVar ` A ) ) = ( FVar ` A ) )",
    "tbshzero": "( TBSh ` 0n ) = 0n",
    "tbshone": "( TBSh ` 1n ) = 1n",
    "tbshpln": "( ( A e. NN0 /\\ B e. NN0 ) -> ( TBSh ` ( A +n B ) ) = ( ( "
               "TBSh ` A ) +n ( TBSh ` B ) ) )",
    "tbshmun": "( ( A e. NN0 /\\ B e. NN0 ) -> ( TBSh ` ( A .n B ) ) = ( ( "
               "TBSh ` A ) .n ( TBSh ` B ) ) )",
    "tshbvar": "( A e. NN0 -> ( TSh ` ( BVar ` A ) ) = ( BVar ` A ) )",
    "tshfvar": "( A e. NN0 -> ( TSh ` ( FVar ` A ) ) = ( FVar ` ( A + 1 ) "
               ") )",
    "tshzero": "( TSh ` 0n ) = 0n",
    "tshone": "( TSh ` 1n ) = 1n",
    "tshpln": "( ( A e. NN0 /\\ B e. NN0 ) -> ( TSh ` ( A +n B ) ) = ( ( "
              "TSh ` A ) +n ( TSh ` B ) ) )",
    "tshmun": "( ( A e. NN0 /\\ B e. NN0 ) -> ( TSh ` ( A .n B ) ) = ( ( "
              "TSh ` A ) .n ( TSh ` B ) ) )",
    "tsubstbvar": "( ( K e. NN0 /\\ U e. NN0 ) -> ( ( K TSubst U ) ` ( "
                  "BVar ` K ) ) = U )",
    "tsubstbvarne": "( ( K e. NN0 /\\ U e. NN0 /\\ A e. NN0 ) -> ( A =/= K "
                    "-> ( ( K TSubst U ) ` ( BVar ` A ) ) = ( BVar ` A ) ) )",
    "tsubstfvar": "( ( K e. NN0 /\\ U e. NN0 /\\ A e. NN0 ) -> ( ( K TSubst "
                  "U ) ` ( FVar ` A ) ) = ( FVar ` A ) )",
    "tsubstzero": "( ( K e. NN0 /\\ U e. NN0 ) -> ( ( K TSubst U ) ` 0n ) "
                  "= 0n )",
    "tsubstone": "( ( K e. NN0 /\\ U e. NN0 ) -> ( ( K TSubst U ) ` 1n ) "
                 "= 1n )",
    "tsubstpln": "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 "
                 ") ) -> ( ( K TSubst U ) ` ( A +n B ) ) = ( ( ( K TSubst U "
                 ") ` A ) +n ( ( K TSubst U ) ` B ) ) )",
    "tsubstmun": "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 "
                 ") ) -> ( ( K TSubst U ) ` ( A .n B ) ) = ( ( ( K TSubst U "
                 ") ` A ) .n ( ( K TSubst U ) ` B ) ) )",
    "stermbvar": "( ( N e. NN0 /\\ A e. NN0 ) -> ( ( BVar ` A ) e. ( STerm "
                 "` N ) <-> A < N ) )",
    "stermfvar": "( ( N e. NN0 /\\ A e. NN0 ) -> ( FVar ` A ) e. ( STerm ` "
                 "N ) )",
    "stermzero": "( N e. NN0 -> 0n e. ( STerm ` N ) )",
    "stermone": "( N e. NN0 -> 1n e. ( STerm ` N ) )",
    "stermplncl": "( ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) -> ( A "
                  "+n B ) e. ( STerm ` N ) )",
    "stermmuncl": "( ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) -> ( A "
                  ".n B ) e. ( STerm ` N ) )",
    "stermdm": "( A e. ( STerm ` N ) -> N e. NN0 )",
    "stermelnn0": "( A e. ( STerm ` N ) -> A e. NN0 )",
    "sterminv": "( ( N e. NN0 /\\ X e. ( STerm ` N ) ) -> ( ( E. a e. NN0 "
                "( a < N /\\ X = ( BVar ` a ) ) \\/ E. a e. NN0 X = ( FVar ` "
                "a ) ) \\/ ( X = 0n \\/ X = 1n ) \\/ E. a e. ( STerm ` N ) E. "
                "b e. ( STerm ` N ) ( X = ( a +n b ) \\/ X = ( a .n b ) ) ) )",
    "stermind": "( ( N e. NN0 /\\ ( ( A. a e. NN0 ( a < N -> ( BVar ` a ) "
                "e. S ) /\\ A. a e. NN0 ( FVar ` a ) e. S ) /\\ ( 0n e. S /\\ "
                "1n e. S ) /\\ A. a e. ( S i^i ( STerm ` N ) ) A. b e. ( S "
                "i^i ( STerm ` N ) ) ( ( a +n b ) e. S /\\ ( a .n b ) e. S ) "
                ") ) -> ( STerm ` N ) C_ S )",
    "tcbvarcl": "( A e. NN0 -> ( BVar ` A ) e. NN0 )",
    "tcfvarcl": "( A e. NN0 -> ( FVar ` A ) e. NN0 )",
    "tczeronn0": "0n e. NN0",
    "tconenn0": "1n e. NN0",
    "tcplncl": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A +n B ) e. NN0 )",
    "tcmuncl": "( ( A e. NN0 /\\ B e. NN0 ) -> ( A .n B ) e. NN0 )",
    "tcbvareq": "( ( A e. NN0 /\\ B e. NN0 ) -> ( ( BVar ` A ) = ( BVar ` "
                "B ) <-> A = B ) )",
    "tcfvareq": "( ( A e. NN0 /\\ B e. NN0 ) -> ( ( FVar ` A ) = ( FVar ` "
                "B ) <-> A = B ) )",
    "tcplneq": "( ( ( A e. NN0 /\\ B e. NN0 ) /\\ ( C e. NN0 /\\ D e. NN0 "
               ") ) -> ( ( A +n B ) = ( C +n D ) <-> ( A = C /\\ B = D ) ) )",
    "tcmuneq": "( ( ( A e. NN0 /\\ B e. NN0 ) /\\ ( C e. NN0 /\\ D e. NN0 "
               ") ) -> ( ( A .n B ) = ( C .n D ) <-> ( A = C /\\ B = D ) ) )",
    "tcbvartag": "( A e. NN0 -> ( CTag ` ( BVar ` A ) ) = 0 )",
    "tcfvartag": "( A e. NN0 -> ( CTag ` ( FVar ` A ) ) = 1 )",
    "tczerotag": "( CTag ` 0n ) = 2",
    "tconetag": "( CTag ` 1n ) = 3",
    "tcplntag": "( ( A e. NN0 /\\ B e. NN0 ) -> ( CTag ` ( A +n B ) ) = 4 )",
    "tcmuntag": "( ( A e. NN0 /\\ B e. NN0 ) -> ( CTag ` ( A .n B ) ) = 5 )",
    "peano2nn0": "( N e. NN0 -> ( N + 1 ) e. NN0 )",
    "eluznn0": "( ( N e. NN0 /\\ M e. ( ZZ>= ` N ) ) -> M e. NN0 )",
    "eluzle": "( N e. ( ZZ>= ` M ) -> M <_ N )",
    "uzid": "( M e. ZZ -> M e. ( ZZ>= ` M ) )",
    "nn0leltp1": "( ( M e. NN0 /\\ N e. NN0 ) -> ( M <_ N <-> M < ( N + 1 "
                 ") ) )",
    "leltne": "( ( A e. RR /\\ B e. RR /\\ A <_ B ) -> ( A < B <-> B =/= A "
              ") )",
}


def toks(s):
    return s.split()


def inst(label, **m):
    """The statement of ` label ` with variables replaced by ` m ` ."""
    return " ".join(m.get(x, x) for x in toks(LEM[label]))


def concl(stmt):
    """The consequent of an implication, or the statement itself."""
    t = toks(stmt)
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


SYL = {1: "syl", 2: "syl2anc", 3: "syl3anc", 4: "syl22anc"}


def ap(c, label, keys, key=None, **m):
    """Applies ` label ` under context ` c ` to facts or steps ` keys ` ."""
    S = c.S
    st = inst(label, **m)
    if keys:
        hs = " ".join(c.get(k) if c.has(k) else k for k in keys)
        r = S.via(SYL[len(keys)], hs, label, st)
        form = concl(st)
    else:
        r = S.a1(c.s, label, st)
        form = st
    if key:
        c.put(key, form, r)
    return r


def fv2(c, F, e, X, Y):
    """From ` e : ( c -> X = Y ) ` proves ` ( c -> ( F ` X ) = ( F ` Y ) ) ` ."""
    return c.S.add("fveq2d", e, f"( {c.s} -> ( {F} ` {X} ) = ( {F} ` {Y} ) )")


def eqt(S, *steps):
    """Chains equalities with ~ eqtrd ."""
    r = steps[0]
    for s in steps[1:]:
        r = S.add("eqtrd", f"{r} {s}")
    return r


def p1(c, v):
    """Fact ` ( v + 1 ) e. NN0 ` under ` c ` from fact ` v0 ` ."""
    k = f"{v}1"
    if not c.has(k):
        ap(c, "peano2nn0", [f"{v}0"], key=k, N=v)
    return k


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


def TSH(x):
    return f"( TSh ` {x} )"


def TB(x):
    return f"( TBSh ` {x} )"


def BVr(x):
    return f"( BVar ` {x} )"


def FVr(x):
    return f"( FVar ` {x} )"


def TS(x, K="K", U="U"):
    return f"( ( {K} TSubst {U} ) ` {x} )"


OPS = (("+n", "pln"), (".n", "mun"))


def induct(S, base, N, P, cases, A, astep):
    """Structural induction with ~ stermind on the property tree ` P ` in
    the atom ` t ` .  ` base ` is the context, with fact ` n ` stating
    ` N e. NN0 ` , ` cases ` maps "bv", "fv", "zero", "one", "pln", "mun"
    to functions of a context returning a step proving the property for
    the corresponding shape, and ` astep ` proves ` A e. ( STerm `` N ) ` .
    Returns a step proving ` ( base -> P(A) ) ` ."""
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
    cl = ap(E1, "tcbvarcl", ["a0"], A="a")
    hb = S.add("ralrimiva", S.add("ex", memb(E1, BVr("a"), cl, p)))
    p = cases["fv"](Ea)
    cl = ap(Ea, "tcfvarcl", ["a0"], A="a")
    hf = S.add("ralrimiva", memb(Ea, FVr("a"), cl, p))
    hc = []
    for X, k in (("0n", "zero"), ("1n", "one")):
        p = cases[k](base)
        cl = ap(base, f"tc{k}nn0", [])
        hc.append(memb(base, X, cl, p))
    UU = f"( {SET} i^i ( STerm ` {N} ) )"
    Eo = base.ext(f"( a e. {UU} /\\ b e. {UU} )")
    for v, sel in (("a", "simpld"), ("b", "simprd")):
        x = S.add(sel, Eo.get("cond"), f"( {Eo.s} -> {v} e. {UU} )")
        i1 = S.via("syl", x, "elinel1", f"( {v} e. {UU} -> {v} e. {SET} )")
        i2 = S.via("syl", x, "elinel2",
                   f"( {v} e. {UU} -> {v} e. ( STerm ` {N} ) )")
        Eo.put("s" + v, f"{v} e. ( STerm ` {N} )", i2)
        r = S.add("sylib", f"{i1} {tin(v)}")
        Eo.put(v + "0", f"{v} e. NN0", S.add("simpld", r))
        Eo.put("p" + v, px(v), S.add("simprd", r))
    ms = []
    for op, k in OPS:
        p = cases[k](Eo)
        cl = ap(Eo, f"tc{k}cl", ["a0", "b0"], A="a", B="b")
        ms.append(memb(Eo, f"( a {op} b )", cl, p))
    ho = S.add("ralrimivva", S.add("jca", " ".join(ms)))
    j1 = S.add("jca", f"{hb} {hf}")
    j2 = S.add("jca", " ".join(hc))
    j3 = S.add("3jca", f"{j1} {j2} {ho}")
    j = S.add("jca", f"{base.get('n')} {j3}")
    ind = S.via("syl", j, "stermind", inst("stermind", S=SET, N=N))
    el = S.add("sseldd", f"{ind} {astep}", f"( {base.s} -> {A} e. {SET} )")
    r = S.add("sylib", f"{el} {tin(A)}")
    return S.add("simprd", r)


def stermoptbshcl():
    S = Steps()
    ph = "A e. ( STerm ` N )"
    base = Ctx(S, ph)
    base.add("as", "id", "", ph)
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    N1 = "( N + 1 )"
    ap(base, "peano2nn0", ["n"], key="n1", N="N")
    L = f"( STerm ` {N1} )"
    P = ("el", ("fv", "TBSh", "t"), L)

    def bv(c):
        e = ap(c, "tbshbvar", ["a0"], A="a")
        b = ap(c, "stermbvar", ["n1", p1(c, "a")], N=N1, A="( a + 1 )")
        ar = S.add("nn0red", c.get("a0"))
        nr = S.add("nn0red", c.get("n"))
        one = S.a1(c.s, "1re", "1 e. RR")
        l = S.add("ltadd1d", f"{ar} {nr} {one}",
                  f"( {c.s} -> ( a < N <-> ( a + 1 ) < {N1} ) )")
        l2 = S.add("mpbid", f"{c.get('lt')} {l}")
        m = S.add("mpbird", f"{l2} {b}")
        return S.add("eqeltrd", f"{e} {m}")

    def fv(c):
        e = ap(c, "tbshfvar", ["a0"], A="a")
        m = ap(c, "stermfvar", ["n1", "a0"], N=N1, A="a")
        return S.add("eqeltrd", f"{e} {m}")

    def const(k):
        def f(c):
            e = ap(c, f"tbsh{k}", [])
            m = ap(c, f"sterm{k}", ["n1"], N=N1)
            return S.add("eqeltrd", f"{e} {m}")
        return f

    def op(k):
        def f(c):
            e = ap(c, f"tbsh{k}", ["a0", "b0"], A="a", B="b")
            m = ap(c, f"sterm{k}cl", ["pa", "pb"], A=TB("a"), B=TB("b"),
                   N=N1)
            return S.add("eqeltrd", f"{e} {m}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln"), mun=op("mun"))
    induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm(
        "stermoptbshcl",
        "Shifting the bound variables of a semiterm with ` N ` bound "
        "variables gives a semiterm with ` N + 1 ` bound variables.  Proved "
        "by structural induction with ~ stermind .",
        f"|- ( {ph} -> ( TBSh ` A ) e. {L} )", S.steps, ["A", "N"])


def stermoptshcl():
    S = Steps()
    ph = "A e. ( STerm ` N )"
    base = Ctx(S, ph)
    base.add("as", "id", "", ph)
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    L = "( STerm ` N )"
    P = ("el", ("fv", "TSh", "t"), L)

    def bv(c):
        e = ap(c, "tshbvar", ["a0"], A="a")
        b = ap(c, "stermbvar", ["n", "a0"], N="N", A="a")
        m = S.add("mpbird", f"{c.get('lt')} {b}")
        return S.add("eqeltrd", f"{e} {m}")

    def fv(c):
        e = ap(c, "tshfvar", ["a0"], A="a")
        m = ap(c, "stermfvar", ["n", p1(c, "a")], N="N", A="( a + 1 )")
        return S.add("eqeltrd", f"{e} {m}")

    def const(k):
        def f(c):
            e = ap(c, f"tsh{k}", [])
            m = ap(c, f"sterm{k}", ["n"], N="N")
            return S.add("eqeltrd", f"{e} {m}")
        return f

    def op(k):
        def f(c):
            e = ap(c, f"tsh{k}", ["a0", "b0"], A="a", B="b")
            m = ap(c, f"sterm{k}cl", ["pa", "pb"], A=TSH("a"), B=TSH("b"),
                   N="N")
            return S.add("eqeltrd", f"{e} {m}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln"), mun=op("mun"))
    induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm(
        "stermoptshcl",
        "Shifting the free variables of a semiterm with ` N ` bound "
        "variables gives a semiterm with ` N ` bound variables.  Proved by "
        "structural induction with ~ stermind .",
        f"|- ( {ph} -> ( TSh ` A ) e. {L} )", S.steps, ["A", "N"])


def substcl(low):
    """Closure of semiterms under substitution; with ` low ` the level
    drops from ` K + 1 ` to ` K ` ."""
    S = Steps()
    if low:
        N, Lv, lk = "( K + 1 )", "K", "k0"
        ph = (f"( A e. ( STerm ` {N} ) /\\ U e. ( STerm ` K ) )")
        base = Ctx(S, ph)
        base.add("as", "simpl", "", f"A e. ( STerm ` {N} )")
        base.add("us", "simpr", "", "U e. ( STerm ` K )")
        ap(base, "stermdm", ["us"], key="k0", A="U", N="K")
        ap(base, "peano2nn0", ["k0"], key="n", N="K")
    else:
        N, Lv, lk = "N", "N", "n"
        ph = ("( A e. ( STerm ` N ) /\\ U e. ( STerm ` N ) /\\ K e. NN0 )")
        base = Ctx(S, ph)
        base.add("as", "simp1", "", "A e. ( STerm ` N )")
        base.add("us", "simp2", "", "U e. ( STerm ` N )")
        base.add("k0", "simp3", "", "K e. NN0")
        ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    ap(base, "stermelnn0", ["us"], key="u0", A="U", N=Lv)
    L = f"( STerm ` {Lv} )"
    P = ("el", ("fv", ("ov", "K", "TSubst", "U"), "t"), L)

    def bv(c):
        q = c.ext("a = K")
        e1 = fv2(q, "BVar", q.get("cond"), "a", "K")
        e2 = fv2(q, "( K TSubst U )", e1, BVr("a"), BVr("K"))
        e3 = ap(q, "tsubstbvar", ["k0", "u0"], K="K", U="U")
        r1 = S.add("eqeltrd", f"{eqt(S, e2, e3)} {q.get('us')}")
        ne = c.ext("a =/= K")
        f1 = ap(ne, "tsubstbvarne", ["k0", "u0", "a0"], K="K", U="U", A="a")
        f2 = S.add("mpd", f"{ne.get('cond')} {f1}")
        if low:
            le0 = ap(ne, "nn0leltp1", ["a0", "k0"], M="a", N="K")
            le = S.add("mpbird", f"{ne.get('lt')} {le0}")
            ar = S.add("nn0red", ne.get("a0"))
            kr = S.add("nn0red", ne.get("k0"))
            ll = ap(ne, "leltne", [ar, kr, le], A="a", B="K")
            nc = S.add("necomd", ne.get("cond"))
            lt = S.add("mpbird", f"{nc} {ll}")
        else:
            lt = ne.get("lt")
        b = ap(ne, "stermbvar", [lk, "a0"], N=Lv, A="a")
        m = S.add("mpbird", f"{lt} {b}")
        r2 = S.add("eqeltrd", f"{f2} {m}")
        return S.add("pm2.61dane", f"{r1} {r2}")

    def fv(c):
        e = ap(c, "tsubstfvar", ["k0", "u0", "a0"], K="K", U="U", A="a")
        m = ap(c, "stermfvar", [lk, "a0"], N=Lv, A="a")
        return S.add("eqeltrd", f"{e} {m}")

    def const(k):
        def f(c):
            e = ap(c, f"tsubst{k}", ["k0", "u0"], K="K", U="U")
            m = ap(c, f"sterm{k}", [lk], N=Lv)
            return S.add("eqeltrd", f"{e} {m}")
        return f

    def op(k):
        def f(c):
            e = ap(c, f"tsubst{k}", ["k0", "u0", "a0", "b0"], K="K", U="U",
                   A="a", B="b")
            m = ap(c, f"sterm{k}cl", ["pa", "pb"], A=TS("a"), B=TS("b"),
                   N=Lv)
            return S.add("eqeltrd", f"{e} {m}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln"), mun=op("mun"))
    induct(S, base, N, P, cases, "A", base.get("as"))
    concl_ = f"|- ( {ph} -> {TS('A')} e. {L} )"
    if low:
        return thm(
            "stermoptsubstlw",
            "Substituting a semiterm with ` K ` bound variables for the bound "
            "variable of index ` K ` in a semiterm with ` K + 1 ` bound "
            "variables gives a semiterm with ` K ` bound variables.  Proved "
            "by structural induction with ~ stermind .",
            concl_, S.steps, ["A", "K", "U"])
    return thm(
        "stermoptsubstcl",
        "Substituting a semiterm with ` N ` bound variables for a bound "
        "variable in a semiterm with ` N ` bound variables gives a semiterm "
        "with ` N ` bound variables.  Proved by structural induction with "
        "~ stermind .",
        concl_, S.steps, ["A", "K", "N", "U"])


def stermoptsubstidg():
    S = Steps()
    ph = ("( A e. ( STerm ` N ) /\\ U e. NN0 /\\ K e. ( ZZ>= ` N ) )")
    base = Ctx(S, ph)
    base.add("as", "simp1", "", "A e. ( STerm ` N )")
    base.add("u0", "simp2", "", "U e. NN0")
    base.add("kz", "simp3", "", "K e. ( ZZ>= ` N )")
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    ap(base, "eluznn0", ["n", "kz"], key="k0", N="N", M="K")
    P = ("eq", ("fv", ("ov", "K", "TSubst", "U"), "t"), "t")

    def bv(c):
        le = ap(c, "eluzle", ["kz"], N="K", M="N")
        ar = S.add("nn0red", c.get("a0"))
        nr = S.add("nn0red", c.get("n"))
        kr = S.add("nn0red", c.get("k0"))
        lt = S.add("ltletrd", f"{ar} {nr} {kr} {c.get('lt')} {le}")
        ne = S.add("ltned", f"{ar} {lt}")
        f = ap(c, "tsubstbvarne", ["k0", "u0", "a0"], K="K", U="U", A="a")
        return S.add("mpd", f"{ne} {f}")

    def fv(c):
        return ap(c, "tsubstfvar", ["k0", "u0", "a0"], K="K", U="U", A="a")

    def const(k):
        return lambda c: ap(c, f"tsubst{k}", ["k0", "u0"], K="K", U="U")

    def op(o, k):
        def f(c):
            e = ap(c, f"tsubst{k}", ["k0", "u0", "a0", "b0"], K="K", U="U",
                   A="a", B="b")
            m = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                      f"( {c.s} -> ( {TS('a')} {o} {TS('b')} ) = "
                      f"( a {o} b ) )")
            return eqt(S, e, m)
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("+n", "pln"), mun=op(".n", "mun"))
    induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm(
        "stermoptsubstidg",
        "Substitution for a bound variable of index ` K ` at least ` N ` "
        "does not change a semiterm with ` N ` bound variables.  Proved by "
        "structural induction with ~ stermind .",
        f"|- ( {ph} -> {TS('A')} = A )", S.steps, ["A", "K", "N", "U"])


def stermoptsubstid():
    S = Steps()
    c = "( A e. ( STerm ` K ) /\\ U e. NN0 )"
    a = S.add("simpl", "", f"( {c} -> A e. ( STerm ` K ) )")
    u = S.add("simpr", "", f"( {c} -> U e. NN0 )")
    k0 = S.via("syl", a, "stermdm", "( A e. ( STerm ` K ) -> K e. NN0 )")
    kz = S.add("nn0zd", k0)
    ku = S.via("syl", kz, "uzid", "( K e. ZZ -> K e. ( ZZ>= ` K ) )")
    S.via("syl3anc", f"{a} {u} {ku}", "stermoptsubstidg",
          "( ( A e. ( STerm ` K ) /\\ U e. NN0 /\\ K e. ( ZZ>= ` K ) ) -> "
          f"{TS('A')} = A )")
    return thm(
        "stermoptsubstid",
        "Substitution for the bound variable of index ` K ` does not change "
        "a semiterm with ` K ` bound variables, special case of "
        "~ stermoptsubstidg .",
        f"|- ( {c} -> {TS('A')} = A )", S.steps, ["A", "K", "U"], [])


def shn0(c, v, N="N"):
    """Fact ` ( TSh ` v ) e. NN0 ` from fact ` sv ` ."""
    k = f"h{v}"
    if not c.has(k):
        x = ap(c, "stermoptshcl", [f"s{v}"], A=v, N=N)
        ap(c, "stermelnn0", [x], key=k, A=TSH(v), N=N)
    return k


def stermoptshtbsh():
    S = Steps()
    ph = "A e. ( STerm ` N )"
    base = Ctx(S, ph)
    base.add("as", "id", "", ph)
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    P = ("eq", ("fv", "TSh", ("fv", "TBSh", "t")),
         ("fv", "TBSh", ("fv", "TSh", "t")))

    def bv(c):
        a1 = p1(c, "a")
        l1 = ap(c, "tbshbvar", ["a0"], A="a")
        l2 = fv2(c, "TSh", l1, TB(BVr("a")), BVr("( a + 1 )"))
        l3 = ap(c, "tshbvar", [a1], A="( a + 1 )")
        r1 = ap(c, "tshbvar", ["a0"], A="a")
        r2 = fv2(c, "TBSh", r1, TSH(BVr("a")), BVr("a"))
        r3 = ap(c, "tbshbvar", ["a0"], A="a")
        return S.add("eqtr4d", f"{eqt(S, l2, l3)} {eqt(S, r2, r3)}")

    def fv(c):
        a1 = p1(c, "a")
        l1 = ap(c, "tbshfvar", ["a0"], A="a")
        l2 = fv2(c, "TSh", l1, TB(FVr("a")), FVr("a"))
        l3 = ap(c, "tshfvar", ["a0"], A="a")
        r1 = ap(c, "tshfvar", ["a0"], A="a")
        r2 = fv2(c, "TBSh", r1, TSH(FVr("a")), FVr("( a + 1 )"))
        r3 = ap(c, "tbshfvar", [a1], A="( a + 1 )")
        return S.add("eqtr4d", f"{eqt(S, l2, l3)} {eqt(S, r2, r3)}")

    def const(k, X):
        def f(c):
            l1 = ap(c, f"tbsh{k}", [])
            l2 = fv2(c, "TSh", l1, TB(X), X)
            l3 = ap(c, f"tsh{k}", [])
            r1 = ap(c, f"tsh{k}", [])
            r2 = fv2(c, "TBSh", r1, TSH(X), X)
            r3 = ap(c, f"tbsh{k}", [])
            return S.add("eqtr4d", f"{eqt(S, l2, l3)} {eqt(S, r2, r3)}")
        return f

    def op(o, k):
        def f(c):
            tb = []
            for v in ("a", "b"):
                x = ap(c, "stermoptbshcl", [f"s{v}"], A=v, N="N")
                tb.append(ap(c, "stermelnn0", [x], A=TB(v), N="( N + 1 )"))
            sh = [shn0(c, "a"), shn0(c, "b")]
            l1 = ap(c, f"tbsh{k}", ["a0", "b0"], A="a", B="b")
            l2 = fv2(c, "TSh", l1, TB(f"( a {o} b )"),
                     f"( {TB('a')} {o} {TB('b')} )")
            l3 = ap(c, f"tsh{k}", tb, A=TB("a"), B=TB("b"))
            l4 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( {TSH(TB('a'))} {o} {TSH(TB('b'))} ) = "
                       f"( {TB(TSH('a'))} {o} {TB(TSH('b'))} ) )")
            r1 = ap(c, f"tsh{k}", ["a0", "b0"], A="a", B="b")
            r2 = fv2(c, "TBSh", r1, TSH(f"( a {o} b )"),
                     f"( {TSH('a')} {o} {TSH('b')} )")
            r3 = ap(c, f"tbsh{k}", sh, A=TSH("a"), B=TSH("b"))
            return S.add("eqtr4d",
                         f"{eqt(S, l2, l3, l4)} {eqt(S, r2, r3)}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("+n", "pln"),
                 mun=op(".n", "mun"))
    induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm(
        "stermoptshtbsh",
        "The shifts of free and of bound variables commute on semiterms.  "
        "Proved by structural induction with ~ stermind .",
        f"|- ( {ph} -> ( TSh ` ( TBSh ` A ) ) = ( TBSh ` ( TSh ` A ) ) )",
        S.steps, ["A", "N"])


def stermoptshtsubst():
    S = Steps()
    ph = ("( A e. ( STerm ` N ) /\\ U e. ( STerm ` N ) /\\ K e. NN0 )")
    base = Ctx(S, ph)
    base.add("as", "simp1", "", "A e. ( STerm ` N )")
    base.add("us", "simp2", "", "U e. ( STerm ` N )")
    base.add("k0", "simp3", "", "K e. NN0")
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    ap(base, "stermelnn0", ["us"], key="u0", A="U", N="N")
    x = ap(base, "stermoptshcl", ["us"], A="U", N="N")
    ap(base, "stermelnn0", [x], key="tu0", A=TSH("U"), N="N")
    TU = TSH("U")

    def T2(x):
        return TS(x, U=TU)

    KTU = f"( K TSubst {TU} )"
    P = ("eq", ("fv", "TSh", ("fv", ("ov", "K", "TSubst", "U"), "t")),
         ("fv", ("ov", "K", "TSubst", ("fv", "TSh", "U")),
          ("fv", "TSh", "t")))

    def bv(c):
        q = c.ext("a = K")
        e1 = fv2(q, "BVar", q.get("cond"), "a", "K")
        l1 = fv2(q, "( K TSubst U )", e1, BVr("a"), BVr("K"))
        l2 = ap(q, "tsubstbvar", ["k0", "u0"], K="K", U="U")
        l3 = fv2(q, "TSh", eqt(S, l1, l2), TS(BVr("a")), "U")
        r1 = ap(q, "tshbvar", ["a0"], A="a")
        r2 = fv2(q, KTU, r1, TSH(BVr("a")), BVr("a"))
        r3 = fv2(q, KTU, e1, BVr("a"), BVr("K"))
        r4 = ap(q, "tsubstbvar", ["k0", "tu0"], K="K", U=TU)
        s1 = S.add("eqtr4d", f"{l3} {eqt(S, r2, r3, r4)}")
        ne = c.ext("a =/= K")
        f1 = ap(ne, "tsubstbvarne", ["k0", "u0", "a0"], K="K", U="U", A="a")
        f2 = S.add("mpd", f"{ne.get('cond')} {f1}")
        l3 = fv2(ne, "TSh", f2, TS(BVr("a")), BVr("a"))
        l4 = ap(ne, "tshbvar", ["a0"], A="a")
        r1 = ap(ne, "tshbvar", ["a0"], A="a")
        r2 = fv2(ne, KTU, r1, TSH(BVr("a")), BVr("a"))
        g1 = ap(ne, "tsubstbvarne", ["k0", "tu0", "a0"], K="K", U=TU, A="a")
        g2 = S.add("mpd", f"{ne.get('cond')} {g1}")
        s2 = S.add("eqtr4d", f"{eqt(S, l3, l4)} {eqt(S, r2, g2)}")
        return S.add("pm2.61dane", f"{s1} {s2}")

    def fv(c):
        a1 = p1(c, "a")
        l1 = ap(c, "tsubstfvar", ["k0", "u0", "a0"], K="K", U="U", A="a")
        l2 = fv2(c, "TSh", l1, TS(FVr("a")), FVr("a"))
        l3 = ap(c, "tshfvar", ["a0"], A="a")
        r1 = ap(c, "tshfvar", ["a0"], A="a")
        r2 = fv2(c, KTU, r1, TSH(FVr("a")), FVr("( a + 1 )"))
        r3 = ap(c, "tsubstfvar", ["k0", "tu0", a1], K="K", U=TU,
                A="( a + 1 )")
        return S.add("eqtr4d", f"{eqt(S, l2, l3)} {eqt(S, r2, r3)}")

    def const(k, X):
        def f(c):
            l1 = ap(c, f"tsubst{k}", ["k0", "u0"], K="K", U="U")
            l2 = fv2(c, "TSh", l1, TS(X), X)
            l3 = ap(c, f"tsh{k}", [])
            r1 = ap(c, f"tsh{k}", [])
            r2 = fv2(c, KTU, r1, TSH(X), X)
            r3 = ap(c, f"tsubst{k}", ["k0", "tu0"], K="K", U=TU)
            return S.add("eqtr4d", f"{eqt(S, l2, l3)} {eqt(S, r2, r3)}")
        return f

    def op(o, k):
        def f(c):
            ts = []
            for v in ("a", "b"):
                x = ap(c, "stermoptsubstcl", [f"s{v}", "us", "k0"], A=v,
                       N="N", K="K", U="U")
                ts.append(ap(c, "stermelnn0", [x], A=TS(v), N="N"))
            sh = [shn0(c, "a"), shn0(c, "b")]
            l1 = ap(c, f"tsubst{k}", ["k0", "u0", "a0", "b0"], K="K", U="U",
                    A="a", B="b")
            l2 = fv2(c, "TSh", l1, TS(f"( a {o} b )"),
                     f"( {TS('a')} {o} {TS('b')} )")
            l3 = ap(c, f"tsh{k}", ts, A=TS("a"), B=TS("b"))
            l4 = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                       f"( {c.s} -> ( {TSH(TS('a'))} {o} {TSH(TS('b'))} ) = "
                       f"( {T2(TSH('a'))} {o} {T2(TSH('b'))} ) )")
            r1 = ap(c, f"tsh{k}", ["a0", "b0"], A="a", B="b")
            r2 = fv2(c, KTU, r1, TSH(f"( a {o} b )"),
                     f"( {TSH('a')} {o} {TSH('b')} )")
            r3 = ap(c, f"tsubst{k}", ["k0", "tu0"] + sh, K="K", U=TU,
                    A=TSH("a"), B=TSH("b"))
            return S.add("eqtr4d",
                         f"{eqt(S, l2, l3, l4)} {eqt(S, r2, r3)}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero", "0n"),
                 one=const("one", "1n"), pln=op("+n", "pln"),
                 mun=op(".n", "mun"))
    induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm(
        "stermoptshtsubst",
        "Shifting the free variables commutes with substitution for a bound "
        "variable in semiterms, when the substituted term is shifted too.  "
        "Proved by structural induction with ~ stermind .",
        f"|- ( {ph} -> ( TSh ` {TS('A')} ) = ( {KTU} ` ( TSh ` A ) ) )",
        S.steps, ["A", "K", "N", "U"])


LEM["stermoptshcl"] = ("( A e. ( STerm ` N ) -> ( TSh ` A ) e. ( STerm ` "
                       "N ) )")
LEM["stermoptbshcl"] = ("( A e. ( STerm ` N ) -> ( TBSh ` A ) e. ( STerm "
                        "` ( N + 1 ) ) )")
LEM["stermoptsubstcl"] = ("( ( A e. ( STerm ` N ) /\\ U e. ( STerm ` N ) "
                          "/\\ K e. NN0 ) -> ( ( K TSubst U ) ` A ) e. ( "
                          "STerm ` N ) )")


def G(X, v):
    """The tree of ` ( ( TSh ` X ) = ( TSh ` v ) -> X = v ) ` ."""
    return ("imp", ("eq", ("fv", "TSh", X), ("fv", "TSh", v)), ("eq", X, v))


TAGS = dict(bv=0, fv=1, zero=2, one=3, pln=4, mun=5)


def side(c, kind, u, v):
    """For a shape with arguments ` u ` , ` v ` under ` c ` : the code X,
    its shift X', a step for ` ( TSh ` X ) = X' ` , and a step for
    ` ( CTag ` X' ) = n ` ."""
    if kind == "bv":
        X = BVr(u)
        return (X, X, ap(c, "tshbvar", [f"{u}0"], A=u),
                ap(c, "tcbvartag", [f"{u}0"], A=u))
    if kind == "fv":
        u1 = f"( {u} + 1 )"
        return (FVr(u), FVr(u1), ap(c, "tshfvar", [f"{u}0"], A=u),
                ap(c, "tcfvartag", [p1(c, u)], A=u1))
    if kind in ("zero", "one"):
        X = "0n" if kind == "zero" else "1n"
        return X, X, ap(c, f"tsh{kind}", []), ap(c, f"tc{kind}tag", [])
    o = "+n" if kind == "pln" else ".n"
    h = [shn0(c, u), shn0(c, v)]
    return (f"( {u} {o} {v} )", f"( {TSH(u)} {o} {TSH(v)} )",
            ap(c, f"tsh{kind}", [f"{u}0", f"{v}0"], A=u, B=v),
            ap(c, f"tc{kind}tag", h, A=TSH(u), B=TSH(v)))


def leaf(c, xk, yk):
    """Under ` c ` with fact ` yeq ` stating ` z = Y ` , proves
    ` ( c -> ( ( TSh ` X ) = ( TSh ` z ) -> X = z ) ) ` ."""
    S = c.S
    X = side(c, xk, "a", "b")[0]
    L = c.ext(f"{TSH(X)} = {TSH('z')}")
    X, Xp, xe, xt = side(L, xk, "a", "b")
    Y, Yp, ye, yt = side(L, yk, "c", "d")
    zy = fv2(L, "TSh", L.get("yeq"), "z", Y)
    e = S.add("eqtr3d", f"{xe} {L.get('cond')}")
    e2 = eqt(S, e, zy, ye)
    goal = f"( {L.s} -> {X} = z )"
    if xk != yk:
        xn, yn = TAGS[xk], TAGS[yk]
        tg = fv2(L, "CTag", e2, Xp, Yp)
        q = eqt(S, S.add("eqtr3d", f"{xt} {tg}"), yt)
        ne = S.add("a1i", numne(S, xn, yn), f"( {L.s} -> {xn} =/= {yn} )")
        r = S.add("pm2.21dd", f"{q} {S.add('neneqd', ne)}", goal)
        return S.add("ex", r)
    if xk == "bv":
        eqv = ap(L, "tcbvareq", ["a0", "c0"], A="a", B="c")
        ac = S.add("mpbid", f"{e2} {eqv}")
        xy = fv2(L, "BVar", ac, "a", "c")
    elif xk == "fv":
        eqv = ap(L, "tcfvareq", [p1(L, "a"), p1(L, "c")], A="( a + 1 )",
                 B="( c + 1 )")
        ac1 = S.add("mpbid", f"{e2} {eqv}")
        an = S.add("nn0cnd", L.get("a0"))
        cn = S.add("nn0cnd", L.get("c0"))
        one = S.a1(L.s, "ax-1cn", "1 e. CC")
        cancel = S.add("addcan2d", f"{an} {cn} {one}")
        ac = S.add("mpbid", f"{ac1} {cancel}")
        xy = fv2(L, "FVar", ac, "a", "c")
    elif xk in ("zero", "one"):
        xy = S.add("eqidd", "", f"( {L.s} -> {X} = {X} )")
    else:
        o = "+n" if xk == "pln" else ".n"
        eqv = ap(L, f"tc{xk}eq", [shn0(L, "a"), shn0(L, "b"), shn0(L, "c"),
                                  shn0(L, "d")],
                 A=TSH("a"), B=TSH("b"), C=TSH("c"), D=TSH("d"))
        m = S.add("mpbid", f"{e2} {eqv}")
        res = []
        for u, w, sel in (("a", "c", "simpld"), ("b", "d", "simprd")):
            mi = S.add(sel, m)
            cs = f"y = {w}"
            i = S.add("id", "", f"( {cs} -> {cs} )")
            new, st = S.cong(cs, G(u, "y"), {"y": (w, i)})
            rs = S.add("rspcv", st,
                       f"( {w} e. ( STerm ` N ) -> ( A. y e. ( STerm ` N ) "
                       f"{R(G(u, 'y'))} -> {R(new)} ) )")
            r = S.add("syl", f"{L.get('s' + w)} {rs}")
            r2 = S.add("mpd", f"{L.get('p' + u)} {r}")
            res.append(S.add("mpd", f"{mi} {r2}"))
        xy = S.add("oveq12d", " ".join(res),
                   f"( {L.s} -> ( a {o} b ) = ( c {o} d ) )")
    r = S.add("eqtr4d", f"{xy} {L.get('yeq')}")
    return S.add("ex", r)


def yall(c, xk):
    """Proves ` ( c -> A. y e. ( STerm ` N ) ( ( TSh ` X ) = ( TSh ` y )
    -> X = y ) ) ` for the shape ` xk ` by inversion of ` y ` ."""
    S = c.S
    X = side(c, xk, "a", "b")[0] if xk in ("zero", "one") else (
        BVr("a") if xk == "bv" else FVr("a") if xk == "fv" else
        f"( a {'+n' if xk == 'pln' else '.n'} b )")
    Ez = c.ext("z e. ( STerm ` N )")
    Ez.put("sz", "z e. ( STerm ` N )", Ez.get("cond"))
    inv = ap(Ez, "sterminv", ["n", "sz"], N="N", X="z", a="c", b="d")
    Ec = Ez.ext("c e. NN0")
    Ec.put("c0", "c e. NN0", Ec.get("cond"))
    Lb = Ec.ext("( c < N /\\ z = ( BVar ` c ) )")
    Lb.put("yeq", "z = ( BVar ` c )", S.add("simprd", Lb.get("cond")))
    j1 = S.add("rexlimdva", S.add("ex", leaf(Lb, xk, "bv")))
    Lf = Ec.ext("z = ( FVar ` c )")
    Lf.put("yeq", "z = ( FVar ` c )", Lf.get("cond"))
    j2 = S.add("rexlimdva", S.add("ex", leaf(Lf, xk, "fv")))
    c1 = S.add("jaod", f"{j1} {j2}")
    k = []
    for Y, yk in (("0n", "zero"), ("1n", "one")):
        L = Ez.ext(f"z = {Y}")
        L.put("yeq", f"z = {Y}", L.get("cond"))
        k.append(S.add("ex", leaf(L, xk, yk)))
    c2 = S.add("jaod", " ".join(k))
    Eo = Ez.ext("( c e. ( STerm ` N ) /\\ d e. ( STerm ` N ) )")
    for w, sel in (("c", "simpld"), ("d", "simprd")):
        Eo.put("s" + w, f"{w} e. ( STerm ` N )", S.add(sel, Eo.get("cond")))
        ap(Eo, "stermelnn0", ["s" + w], key=w + "0", A=w, N="N")
    k = []
    for o, yk in OPS:
        L = Eo.ext(f"z = ( c {o} d )")
        L.put("yeq", f"z = ( c {o} d )", L.get("cond"))
        k.append(S.add("ex", leaf(L, xk, yk)))
    c3 = S.add("rexlimdvva", S.add("jaod", " ".join(k)))
    a3 = S.add("3jaod", f"{c1} {c2} {c3}")
    g = S.add("mpd", f"{inv} {a3}")
    rz = S.add("ralrimiva", g)
    cs = "z = y"
    i = S.add("id", "", f"( {cs} -> {cs} )")
    new, st = S.cong(cs, G(X, "z"), {"z": ("y", i)})
    cb = S.add("cbvralvw", st, f"( A. z e. ( STerm ` N ) {R(G(X, 'z'))} <-> "
               f"A. y e. ( STerm ` N ) {R(new)} )")
    return S.add("sylib", f"{rz} {cb}")


def stermoptsheqlem():
    S = Steps()
    ph = "A e. ( STerm ` N )"
    base = Ctx(S, ph)
    base.add("as", "id", "", ph)
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    P = ("ral", "y", "( STerm ` N )", G("t", "y"))
    cases = {k: (lambda kk: lambda c: yall(c, kk))(k) for k in TAGS}
    induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm(
        "stermoptsheqlem",
        "Lemma for ~ stermoptsheq : a semiterm is determined by its shift "
        "among the semiterms with the same bound.  Proved by structural "
        "induction with ~ stermind and inversion with ~ sterminv .",
        f"|- ( {ph} -> A. y e. ( STerm ` N ) {R(G('A', 'y'))} )", S.steps,
        ["A", "N"])


def stermoptsheq():
    S = Steps()
    c = "( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) )"
    a = S.add("simpl", "", f"( {c} -> A e. ( STerm ` N ) )")
    b = S.add("simpr", "", f"( {c} -> B e. ( STerm ` N ) )")
    AL = f"A. y e. ( STerm ` N ) {R(G('A', 'y'))}"
    l = S.via("syl", a, "stermoptsheqlem", f"( A e. ( STerm ` N ) -> {AL} )")
    cs = "y = B"
    i = S.add("id", "", f"( {cs} -> {cs} )")
    new, st = S.cong(cs, G("A", "y"), {"y": ("B", i)})
    rs = S.add("rspcv", st, f"( B e. ( STerm ` N ) -> ( {AL} -> {R(new)} ) )")
    r = S.add("mpd", f"{l} {S.add('syl', f'{b} {rs}')}")
    f = S.a1(c, "fveq2", "( A = B -> ( TSh ` A ) = ( TSh ` B ) )")
    S.add("impbid", f"{r} {f}")
    return thm(
        "stermoptsheq",
        "The shift ` TSh ` of free variables is one-to-one on the semiterms "
        "with ` N ` bound variables.",
        f"|- ( {c} -> ( ( TSh ` A ) = ( TSh ` B ) <-> A = B ) )", S.steps,
        ["A", "B", "N"], ["y"])


ALL = [
    stermoptbshcl(), stermoptshcl(), substcl(False), substcl(True),
    stermoptsubstidg(), stermoptsubstid(), stermoptshtbsh(),
    stermoptshtsubst(), stermoptsheqlem(), stermoptsheq(),
]
