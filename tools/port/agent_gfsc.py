"""Closure of semiformulas ` SForm ` under the shift ` FSh ` of free
variables and the substitution ` FSubst ` , substitution above the level,
commutation of ` FSh ` with substitution and injectivity of ` FSh ` .  Every
proof is a structural induction with ~ sformind on a class of pairs of a
level and a code."""
from agent_gtcl import Ctx, LEM as TLEM, concl, SYL, eqt

AUTHOR = "opus"
MOD = None
INFRA = ("This is set.mm infrastructure for codes of formulas, with no Lean "
         "counterpart.")

WFF = ("eq", "el", "imp", "ral", "an")


def R(t):
    """Renders a tree as set.mm tokens."""
    if isinstance(t, str):
        return t
    k = t[0]
    if k == "ov":
        return f"( {R(t[1])} {R(t[2])} {R(t[3])} )"
    if k == "fv":
        return f"( {R(t[1])} ` {R(t[2])} )"
    if k == "op":
        return f"<. {R(t[1])} , {R(t[2])} >."
    if k == "eq":
        return f"{R(t[1])} = {R(t[2])}"
    if k == "el":
        return f"{R(t[1])} e. {R(t[2])}"
    if k == "imp":
        return f"( {R(t[1])} -> {R(t[2])} )"
    if k == "an":
        return f"( {R(t[1])} /\\ {R(t[2])} )"
    if k == "ral":
        return f"A. {t[1]} e. {R(t[2])} {R(t[3])}"
    raise ValueError(k)


def sub(t, m):
    """Replaces atoms that are keys of ` m ` , also bound variables."""
    if isinstance(t, str):
        return m.get(t, t)
    if t[0] == "ral":
        return ("ral", m.get(t[1], t[1]), sub(t[2], m), sub(t[3], m))
    return (t[0],) + tuple(sub(x, m) for x in t[1:])


def iswff(t):
    return isinstance(t, tuple) and t[0] in WFF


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

    def refl(self, ctx, t):
        """Reflexivity of a class or a wff under ` ctx ` ."""
        if iswff(t):
            return self.add("biidd", "", f"( {ctx} -> ( {R(t)} <-> {R(t)} ) )")
        return self.add("eqidd", "", f"( {ctx} -> {R(t)} = {R(t)} )")

    def eqf(self, ctx, a, b):
        """Formula of an equality or biconditional under a context."""
        if iswff(a):
            return f"( {ctx} -> ( {R(a)} <-> {R(b)} ) )"
        return f"( {ctx} -> {R(a)} = {R(b)} )"

    def cong(self, ctx, t, m):
        """Proves ` ( ctx -> t = t' ) ` , or a biconditional for a wff, where
        ` m ` maps atoms to pairs of the new term and a step proving the
        equality.  Returns the new tree and the step, or None for no
        change."""
        if isinstance(t, str):
            if t in m:
                return m[t]
            return t, None
        k = t[0]
        if k == "ral":
            nd, sd = self.cong(ctx, t[2], m)
            nb, sb = self.cong(ctx, t[3], m)
            if sd is None and sb is None:
                return t, None
            new = ("ral", t[1], nd, nb)
            if sd is None:
                return new, self.add("ralbidv", sb, self.eqf(ctx, t, new))
            if sb is None:
                sb = self.refl(ctx, t[3])
            return new, self.add("raleqbidv", f"{sd} {sb}",
                                 self.eqf(ctx, t, new))
        parts = list(t[1:])
        res = [self.cong(ctx, p, m) for p in parts]
        if all(s is None for _, s in res):
            return t, None
        new = (k,) + tuple(x for x, _ in res)
        if k == "ov":
            if res[1][1] is None:
                ref = "oveq12d"
                res = [res[0], res[2]]
                parts = [parts[0], parts[2]]
            else:
                ref = "oveq123d"
                res = [res[1], res[0], res[2]]
                parts = [parts[1], parts[0], parts[2]]
        elif k == "fv":
            if res[0][1] is None:
                res = res[1:]
                parts = parts[1:]
                ref = "fveq2d"
            else:
                ref = "fveq12d"
        else:
            ref = {"eq": "eqeq12d", "el": "eleq12d", "imp": "imbi12d",
                   "an": "anbi12d", "op": "opeq12d"}[k]
        names = []
        for old, (nt, s) in zip(parts, res):
            names.append(s if s is not None else self.refl(ctx, old))
        return new, self.add(ref, " ".join(names), self.eqf(ctx, t, new))

    def eqv(self, var, val, t):
        """Proves ` ( var = val -> ( t <-> t' ) ) ` ; returns tree, step."""
        cs = f"{var} = {val}"
        i = self.add("id", "", f"( {cs} -> {cs} )")
        new, st = self.cong(cs, t, {var: (val, i)})
        if st is None:
            st = self.refl(cs, t)
        return new, st


ATOMS = [("eq", "=n"), ("ne", "=/=n"), ("lt", "<n"), ("nlt", "-.<n")]
BINS = [("an", "/\\n"), ("or", "\\/n")]
QS = [("al", "A.n", "aln"), ("ex", "E.n", "exn")]
CONSTS = [("top", "T.n"), ("bot", "F.n")]

LEM = dict(TLEM)
for k, o in ATOMS:
    LEM[f"fsh{k}"] = (
        "( ( ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( TSh ` A ) e. NN0 /\\ ( TSh ` "
        f"B ) e. NN0 ) ) -> ( FSh ` ( A {o} B ) ) = ( ( TSh ` A ) {o} ( "
        "TSh ` B ) ) )")
    LEM[f"fsubst{k}"] = (
        "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( "
        "( ( K TSubst U ) ` A ) e. NN0 /\\ ( ( K TSubst U ) ` B ) e. NN0 ) "
        f") -> ( K ( FSubst ` ( A {o} B ) ) U ) = ( ( ( K TSubst U ) ` A ) "
        f"{o} ( ( K TSubst U ) ` B ) ) )")
    LEM[f"sform{k}"] = (
        f"( ( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 ) -> ( ( A {o} B ) e. ( "
        "SForm ` N ) <-> ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) ) )")
for k, o in ATOMS + BINS:
    LEM[f"fc{k}nn0"] = f"( ( A e. NN0 /\\ B e. NN0 ) -> ( A {o} B ) e. NN0 )"
for k, o in BINS:
    LEM[f"fsh{k}"] = (
        "( ( ( A e. NN0 /\\ B e. NN0 ) /\\ ( ( FSh ` A ) e. NN0 /\\ ( FSh ` "
        f"B ) e. NN0 ) ) -> ( FSh ` ( A {o} B ) ) = ( ( FSh ` A ) {o} ( "
        "FSh ` B ) ) )")
    LEM[f"fsubst{k}"] = (
        "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ ( A e. NN0 /\\ B e. NN0 ) /\\ ( "
        "( K ( FSubst ` A ) U ) e. NN0 /\\ ( K ( FSubst ` B ) U ) e. NN0 ) "
        f") -> ( K ( FSubst ` ( A {o} B ) ) U ) = ( ( K ( FSubst ` A ) U ) "
        f"{o} ( K ( FSubst ` B ) U ) ) )")
    LEM[f"sform{k}"] = (
        f"( ( N e. NN0 /\\ A e. NN0 /\\ B e. NN0 ) -> ( ( A {o} B ) e. ( "
        "SForm ` N ) <-> ( A e. ( SForm ` N ) /\\ B e. ( SForm ` N ) ) ) )")
for k, q, sk in QS:
    LEM[f"fc{k}nn0"] = f"( A e. NN0 -> ( {q} ` A ) e. NN0 )"
    LEM[f"fsh{k}"] = (
        f"( ( A e. NN0 /\\ ( FSh ` A ) e. NN0 ) -> ( FSh ` ( {q} ` A ) ) = "
        f"( {q} ` ( FSh ` A ) ) )")
    LEM[f"fsubst{k}"] = (
        "( ( ( K e. NN0 /\\ U e. NN0 ) /\\ A e. NN0 /\\ ( ( K + 1 ) ( FSubst "
        f"` A ) ( TBSh ` U ) ) e. NN0 ) -> ( K ( FSubst ` ( {q} ` A ) ) U ) "
        f"= ( {q} ` ( ( K + 1 ) ( FSubst ` A ) ( TBSh ` U ) ) ) )")
    LEM[f"sform{sk}"] = (
        f"( ( N e. NN0 /\\ A e. NN0 ) -> ( ( {q} ` A ) e. ( SForm ` N ) <-> "
        "A e. ( SForm ` ( N + 1 ) ) ) )")
for k, X in CONSTS:
    LEM[f"fc{k}nn0"] = f"{X} e. NN0"
    LEM[f"fsh{k}"] = f"( FSh ` {X} ) = {X}"
    LEM[f"fsubst{k}"] = (f"( ( K e. NN0 /\\ U e. NN0 ) -> ( K ( FSubst ` {X} "
                         f") U ) = {X} )")
    LEM[f"sform{k}"] = f"( N e. NN0 -> {X} e. ( SForm ` N ) )"
LEM.update({
    "stermoptsubstidg": "( ( A e. ( STerm ` N ) /\\ U e. NN0 /\\ K e. ( ZZ>= "
                        "` N ) ) -> ( ( K TSubst U ) ` A ) = A )",
    "stermoptsubstlw": "( ( A e. ( STerm ` ( K + 1 ) ) /\\ U e. ( STerm ` K "
                       ") ) -> ( ( K TSubst U ) ` A ) e. ( STerm ` K ) )",
    "stermoptshtbsh": "( A e. ( STerm ` N ) -> ( TSh ` ( TBSh ` A ) ) = ( "
                      "TBSh ` ( TSh ` A ) ) )",
    "stermoptshtsubst": "( ( A e. ( STerm ` N ) /\\ U e. ( STerm ` N ) /\\ K "
                        "e. NN0 ) -> ( TSh ` ( ( K TSubst U ) ` A ) ) = ( ( K "
                        "TSubst ( TSh ` U ) ) ` ( TSh ` A ) ) )",
    "eluzp1p1": "( N e. ( ZZ>= ` M ) -> ( N + 1 ) e. ( ZZ>= ` ( M + 1 ) ) )",
    "sfnegdm": "( A e. ( SForm ` N ) -> N e. NN0 )",
    "sformopshcl": "( A e. ( SForm ` N ) -> ( FSh ` A ) e. ( SForm ` N ) )",
    "sformopsubstcl": "( ( A e. ( SForm ` N ) /\\ U e. ( STerm ` N ) /\\ K "
                      "e. NN0 ) -> ( K ( FSubst ` A ) U ) e. ( SForm ` N ) )",
})


def inst(label, **m):
    """The statement of ` label ` with variables replaced by ` m ` ."""
    return " ".join(m.get(x, x) for x in LEM[label].split())


def ap(c, label, spec, key=None, **m):
    """Applies ` label ` under context ` c ` .  Each item of ` spec ` is a
    fact key or step, or a list of two of them joined with ~ jca ."""
    S = c.S

    def g(x):
        return c.get(x) if c.has(x) else x

    st = inst(label, **m)
    if spec:
        hs = []
        for it in spec:
            if isinstance(it, list):
                hs.append(S.add("jca", " ".join(g(x) for x in it)))
            else:
                hs.append(g(it))
        r = S.via(SYL[len(hs)], " ".join(hs), label, st)
        form = concl(st)
    else:
        r = S.a1(c.s, label, st)
        form = st
    if key:
        c.put(key, form, r)
    return r


def fact(c, key, fn):
    """Returns the fact ` key ` , computing it with ` fn ` when missing."""
    if not c.has(key):
        fn()
    return key


def TSH(x):
    return f"( TSh ` {x} )"


def TB(x):
    return f"( TBSh ` {x} )"


def FSH(x):
    return f"( FSh ` {x} )"


def TS(x, K, U):
    return f"( ( {K} TSubst {U} ) ` {x} )"


def FS(x, K, U):
    return f"( {K} ( FSubst ` {x} ) {U} )"


def fnn0(c, v, L, fk, key):
    """Fact ` v e. NN0 ` from fact ` fk ` stating ` v e. ( SForm ` L ) ` ."""
    if c.has(key):
        return key
    S = c.S
    ss = S.add("sformss", "", f"( SForm ` {L} ) C_ NN0")
    i = S.add("sseli", ss, f"( {v} e. ( SForm ` {L} ) -> {v} e. NN0 )")
    c.put(key, f"{v} e. NN0", S.add("syl", f"{c.get(fk)} {i}"))
    return key


def tnn0(c, v, L, sk, key):
    """Fact ` v e. NN0 ` from fact ` sk ` stating ` v e. ( STerm ` L ) ` ."""
    if not c.has(key):
        ap(c, "stermelnn0", [sk], key=key, A=v, N=L)
    return key


class Inst:
    """Instantiation of a universally quantified fact under a context."""

    def __init__(self, c, tree, step):
        self.c, self.t, self.st = c, tree, step

    def ral(self, val, mem):
        c, S, t = self.c, self.c.S, self.t
        assert t[0] == "ral", t
        v, D, B = t[1], t[2], t[3]
        new, h = S.eqv(v, val, B)
        r = S.add("rspcv", h, f"( {val} e. {R(D)} -> ( {R(t)} -> {R(new)} "
                  ") )")
        m = c.get(mem) if c.has(mem) else mem
        r = S.add("syl", f"{m} {r}")
        self.st = S.add("mpd", f"{self.st} {r}")
        self.t = new
        return self

    def imp(self, ant):
        c, S, t = self.c, self.c.S, self.t
        assert t[0] == "imp", t
        a = c.get(ant) if c.has(ant) else ant
        self.st = S.add("mpd", f"{a} {self.st}")
        self.t = t[2]
        return self


def renamebi(S, t, mp):
    """Closed biconditional renaming the bound variables of the ` ral `
    and ` imp ` spine of ` t ` by ` mp ` .  Returns tree and step."""
    if isinstance(t, str):
        return t, None
    if t[0] == "ral":
        z, D, B = t[1], t[2], t[3]
        k = mp[z]
        B1, h = S.eqv(z, k, B)
        c1 = S.add("cbvralvw", h, f"( {R(t)} <-> A. {k} e. {R(D)} {R(B1)} )")
        B2, s2 = renamebi(S, B1, mp)
        if s2 is None:
            return ("ral", k, D, B1), c1
        c2 = S.add("ralbii", s2, f"( A. {k} e. {R(D)} {R(B1)} <-> A. {k} e. "
                   f"{R(D)} {R(B2)} )")
        return ("ral", k, D, B2), S.add("bitri", f"{c1} {c2}")
    if t[0] == "imp":
        B2, s2 = renamebi(S, t[2], mp)
        if s2 is None:
            return t, None
        new = ("imp", t[1], B2)
        return new, S.add("imbi2i", s2, f"( {R(t)} <-> {R(new)} )")
    return t, None


REN = {"z": "k", "w": "u", "v": "j", "q": "r"}


def use(c, tree, key):
    """An ` Inst ` of the fact ` key ` with tree ` tree ` , bound variables
    renamed by ` REN ` ."""
    S = c.S
    new, b = renamebi(S, tree, REN)
    st = c.get(key)
    if b is not None:
        st = S.add("sylib", f"{st} {b}")
    return Inst(c, new, st)


def intro(c, tree, body):
    """Proves ` ( c -> tree ) ` by introducing the ` ral ` and ` imp ` spine
    of ` tree ` and calling ` body ` on the inner context."""
    S = c.S
    if isinstance(tree, tuple) and tree[0] == "ral":
        e = c.ext(f"{tree[1]} e. {R(tree[2])}")
        e.put("m_" + tree[1], f"{tree[1]} e. {R(tree[2])}", e.get("cond"))
        return S.add("ralrimiva", intro(e, tree[3], body))
    if isinstance(tree, tuple) and tree[0] == "imp":
        e = c.ext(R(tree[1]))
        e.put("h", R(tree[1]), e.get("cond"))
        return S.add("ex", intro(e, tree[2], body))
    return body(c)


class Ind:
    """Structural induction with ~ sformind on the property tree ` P ` in
    the level ` x ` and the code ` y ` ."""

    def __init__(self, S, P):
        self.S, self.P = S, P
        self.PR = sub(P, REN)
        self.Rs = f"{{ <. x , y >. | {R(self.PR)} }}"
        self.cache = {}

    def px(self, L, X):
        return sub(self.P, {"x": L, "y": X})

    def opel(self, L, X):
        """Step ` ( ( L e. NN0 /\\ X e. NN0 ) -> ( <. L , X >. e. R <->
        P(L,X) ) ) ` ."""
        if (L, X) in self.cache:
            return self.cache[(L, X)]
        S = self.S
        cs = f"( x = {L} /\\ y = {X} )"
        e1 = S.add("simpl", "", f"( {cs} -> x = {L} )")
        e2 = S.add("simpr", "", f"( {cs} -> y = {X} )")
        new, st = S.cong(cs, self.PR, {"x": (L, e1), "y": (X, e2)})
        back, b = renamebi(S, new, {v: k for k, v in REN.items()})
        if b is not None:
            st = S.add("bitrdi", f"{st} {b}")
        new = back
        assert R(new) == R(self.px(L, X))
        r = S.add("opelopabga", st, f"( ( {L} e. NN0 /\\ {X} e. NN0 ) -> ( "
                  f"<. {L} , {X} >. e. {self.Rs} <-> {R(new)} ) )")
        self.cache[(L, X)] = r
        return r

    def bi(self, c, L, X, lk, xk):
        S = self.S
        g = [c.get(k) if c.has(k) else k for k in (lk, xk)]
        j = S.add("jca", " ".join(g))
        return S.add("syl", f"{j} {self.opel(L, X)}")

    def mem(self, c, L, X, lk, xk, p):
        """From ` p : ( c -> P(L,X) ) ` proves ` <. L , X >. e. R ` ."""
        return self.S.add("mpbird", f"{p} {self.bi(c, L, X, lk, xk)}")

    def unmem(self, c, L, X, lk, xk, r):
        return self.S.add("mpbid", f"{r} {self.bi(c, L, X, lk, xk)}")

    def run(self, base, cases, N, A, nk, fk, ak):
        """` cases ` has functions atom(c, k, op), const(c, k, X),
        bin(c, k, op), quant(c, k, q, sk) proving the property for each
        shape.  ` nk ` , ` fk ` , ` ak ` are facts of ` base ` stating
        ` N e. NN0 ` , ` A e. ( SForm `` N ) ` and ` A e. NN0 ` .  Returns
        a step proving ` ( base -> P(N,A) ) ` ."""
        S, Rs = self.S, self.Rs
        En = base.ext("n e. NN0")
        En.put("n0", "n e. NN0", En.get("cond"))
        # Atoms.
        Ea = En.ext("( a e. ( STerm ` n ) /\\ b e. ( STerm ` n ) )")
        for v, sel in (("a", "simpld"), ("b", "simprd")):
            Ea.put("s" + v, f"{v} e. ( STerm ` n )",
                   S.add(sel, Ea.get("cond")))
            tnn0(Ea, v, "n", "s" + v, v + "0")
        ms = []
        for k, o in ATOMS:
            p = cases["atom"](Ea, k, o)
            X = f"( a {o} b )"
            x0 = ap(Ea, f"fc{k}nn0", ["a0", "b0"], A="a", B="b")
            ms.append(self.mem(Ea, "n", X, "n0", x0, p))
        j = S.add("jca", f"{S.add('jca', f'{ms[0]} {ms[1]}')} "
                  f"{S.add('jca', f'{ms[2]} {ms[3]}')}")
        h1 = S.add("ralrimiva", S.add("ralrimivva", j))
        # Constants.
        ms = []
        for k, X in CONSTS:
            p = cases["const"](En, k, X)
            x0 = ap(En, f"fc{k}nn0", [])
            ms.append(self.mem(En, "n", X, "n0", x0, p))
        h2 = S.add("ralrimiva", S.add("jca", " ".join(ms)))
        # Binary connectives.
        Eb = En.ext("( a e. ( SForm ` n ) /\\ b e. ( SForm ` n ) )")
        for v, sel in (("a", "simpld"), ("b", "simprd")):
            Eb.put("f" + v, f"{v} e. ( SForm ` n )",
                   S.add(sel, Eb.get("cond")))
            fnn0(Eb, v, "n", "f" + v, v + "0")
        Eh = Eb.ext(f"( <. n , a >. e. {Rs} /\\ <. n , b >. e. {Rs} )")
        for v, sel in (("a", "simpld"), ("b", "simprd")):
            r = S.add(sel, Eh.get("cond"))
            Eh.put("p" + v, R(self.px("n", v)),
                   self.unmem(Eh, "n", v, "n0", v + "0", r))
        ms = []
        for k, o in BINS:
            p = cases["bin"](Eh, k, o)
            X = f"( a {o} b )"
            x0 = ap(Eh, f"fc{k}nn0", ["a0", "b0"], A="a", B="b")
            ms.append(self.mem(Eh, "n", X, "n0", x0, p))
        h3 = S.add("ralrimiva", S.add("ralrimivva", S.add(
            "ex", S.add("jca", " ".join(ms)))))
        # Quantifiers.
        N1 = "( n + 1 )"
        Eq = En.ext(f"a e. ( SForm ` {N1} )")
        Eq.put("fa", f"a e. ( SForm ` {N1} )", Eq.get("cond"))
        fnn0(Eq, "a", N1, "fa", "a0")
        ap(Eq, "peano2nn0", ["n0"], key="n1", N="n")
        Eh = Eq.ext(f"<. {N1} , a >. e. {Rs}")
        Eh.put("pa", R(self.px(N1, "a")),
               self.unmem(Eh, N1, "a", "n1", "a0", Eh.get("cond")))
        ms = []
        for k, q, sk in QS:
            p = cases["quant"](Eh, k, q, sk)
            X = f"( {q} ` a )"
            x0 = ap(Eh, f"fc{k}nn0", ["a0"], A="a")
            ms.append(self.mem(Eh, "n", X, "n0", x0, p))
        h4 = S.add("ralrimiva", S.add("ralrimiva", S.add(
            "ex", S.add("jca", " ".join(ms)))))
        j = S.add("jca", f"{S.add('jca', f'{h1} {h2}')} "
                  f"{S.add('jca', f'{h3} {h4}')}")
        G = f"A. n e. NN0 A. p e. ( SForm ` n ) <. n , p >. e. {Rs}"
        allst = S.add("syl", f"{j} {S.add('sformind', '', self.sformind())}")
        T = ("ral", "p", ("fv", "SForm", "n"), ("el", ("op", "n", "p"), Rs))
        new, h = S.eqv("n", N, T)
        r = S.add("rspcv", h, f"( {N} e. NN0 -> ( {G} -> {R(new)} ) )")
        i1 = S.add("mpd", f"{allst} {S.add('syl', f'{base.get(nk)} {r}')}")
        new2, h = S.eqv("p", A, new[3])
        r = S.add("rspcv", h, f"( {A} e. ( SForm ` {N} ) -> ( {R(new)} -> "
                  f"{R(new2)} ) )")
        i2 = S.add("mpd", f"{i1} {S.add('syl', f'{base.get(fk)} {r}')}")
        return self.unmem(base, N, A, nk, ak, i2)

    def sformind(self):
        Rs = self.Rs
        return (
            "( ( ( A. n e. NN0 A. a e. ( STerm ` n ) A. b e. ( STerm ` n ) ( "
            f"( <. n , ( a =n b ) >. e. {Rs} /\\ <. n , ( a =/=n b ) >. e. "
            f"{Rs} ) /\\ ( <. n , ( a <n b ) >. e. {Rs} /\\ <. n , ( a -.<n "
            f"b ) >. e. {Rs} ) ) /\\ A. n e. NN0 ( <. n , T.n >. e. {Rs} /\\ "
            f"<. n , F.n >. e. {Rs} ) ) /\\ ( A. n e. NN0 A. a e. ( SForm ` "
            f"n ) A. b e. ( SForm ` n ) ( ( <. n , a >. e. {Rs} /\\ <. n , b "
            f">. e. {Rs} ) -> ( <. n , ( a /\\n b ) >. e. {Rs} /\\ <. n , ( "
            f"a \\/n b ) >. e. {Rs} ) ) /\\ A. n e. NN0 A. a e. ( SForm ` ( n "
            f"+ 1 ) ) ( <. ( n + 1 ) , a >. e. {Rs} -> ( <. n , ( A.n ` a ) "
            f">. e. {Rs} /\\ <. n , ( E.n ` a ) >. e. {Rs} ) ) ) ) -> A. n "
            f"e. NN0 A. p e. ( SForm ` n ) <. n , p >. e. {Rs} )")


BV = ["a", "b", "n", "p", "x", "y", "z", "w", "v", "k", "u", "j"]


def thm(label, text, concl_, steps, dvars, bound=BV):
    """Packs one closed theorem with its bound variables ` bound ` distinct
    from each other and from the statement variables ` dvars ` ."""
    lines = []
    if bound:
        dv = " ".join(bound)
        lines = [f"$d {dv} {v} $." for v in dvars]
        if len(bound) > 1:
            lines.insert(0, f"$d {dv} $.")
    return dict(label=label, lean=None, module=MOD, text=f"{text}  {INFRA}",
                hyps=[], concl=concl_, steps=steps, dvlines=lines)


def sformopdm():
    S = Steps()
    d = "SForm = ( n e. NN0 |-> { p e. NN0 | n e. ( FLv ` p ) } )"
    s1 = S.add("df-sform", "", d)
    s2 = S.add("dmmptss", s1, "dom SForm C_ NN0")
    s3 = S.add("elfvdm", "", "( A e. ( SForm ` N ) -> N e. dom SForm )")
    s4 = S.add("sseli", s2, "( N e. dom SForm -> N e. NN0 )")
    S.add("syl", f"{s3} {s4}")
    return thm(
        "sformopdm",
        "The level of a semiformula is a nonnegative integer.",
        "|- ( A e. ( SForm ` N ) -> N e. NN0 )", S.steps, ["A", "N"],
        ["n", "p"])


def start(S, ph, keys):
    """A base context for ` ph ` with facts ` keys ` : pairs of a key and a
    formula, taken from the conjuncts of ` ph ` in order."""
    base = Ctx(S, ph)
    n = len(keys)
    for i, (k, f) in enumerate(keys):
        ref = "id" if n == 1 else (
            ["simpl", "simpr"][i] if n == 2 else ["simp1", "simp2",
                                                    "simp3"][i])
        base.add(k, ref, "", f)
    return base


def sformopshcl():
    S = Steps()
    ph = "A e. ( SForm ` N )"
    base = start(S, ph, [("fA", ph)])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    fnn0(base, "A", "N", "fA", "A0")
    P = ("el", ("fv", "FSh", "y"), ("fv", "SForm", "x"))

    def shs(c, v):
        key = "shs" + v
        if not c.has(key):
            ap(c, "stermoptshcl", ["s" + v], key=key, A=v, N="n")
        return key

    def sh0(c, v):
        return tnn0(c, TSH(v), "n", shs(c, v), "sh0" + v)

    def atom(c, k, o):
        e = ap(c, f"fsh{k}", [["a0", "b0"], [sh0(c, "a"), sh0(c, "b")]],
               A="a", B="b")
        m = ap(c, f"sform{k}", ["n0", sh0(c, "a"), sh0(c, "b")], N="n",
               A=TSH("a"), B=TSH("b"))
        j = S.add("jca", f"{c.get(shs(c, 'a'))} {c.get(shs(c, 'b'))}")
        return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{j} {m}')}")

    def const(c, k, X):
        e = ap(c, f"fsh{k}", [])
        m = ap(c, f"sform{k}", ["n0"], N="n")
        return S.add("eqeltrd", f"{e} {m}")

    def bin_(c, k, o):
        fa = fnn0(c, FSH("a"), "n", "pa", "Fa0")
        fb = fnn0(c, FSH("b"), "n", "pb", "Fb0")
        e = ap(c, f"fsh{k}", [["a0", "b0"], [fa, fb]], A="a", B="b")
        m = ap(c, f"sform{k}", ["n0", fa, fb], N="n", A=FSH("a"), B=FSH("b"))
        j = S.add("jca", f"{c.get('pa')} {c.get('pb')}")
        return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{j} {m}')}")

    def quant(c, k, q, sk):
        fa = fnn0(c, FSH("a"), "( n + 1 )", "pa", "Fa0")
        e = ap(c, f"fsh{k}", ["a0", fa], A="a")
        m = ap(c, f"sform{sk}", ["n0", fa], N="n", A=FSH("a"))
        pk = "pa"
        return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{c.get(pk)} {m}')}")

    I = Ind(S, P)
    I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant), "N",
          "A", "nN", "fA", "A0")
    return thm(
        "sformopshcl",
        "Shifting the free variables of a semiformula with ` N ` bound "
        "variables gives a semiformula with ` N ` bound variables.  Proved by "
        "structural induction with ~ sformind .",
        f"|- ( {ph} -> ( FSh ` A ) e. ( SForm ` N ) )", S.steps, ["A", "N"])




def fv2(c, F, e, X, Y):
    """From ` e : ( c -> X = Y ) ` proves ` ( c -> ( F ` X ) = ( F ` Y ) ) ` ."""
    return c.S.add("fveq2d", e, f"( {c.s} -> ( {F} ` {X} ) = ( {F} ` {Y} ) )")


def opcong(c, K, F, U, step, new):
    """From ` step : ( c -> F = new ) ` , with ` F ` a code, proves
    ` ( c -> ( K ( FSubst ` F ) U ) = ( K ( FSubst ` new ) U ) ) ` ."""
    t = ("ov", K, ("fv", "FSubst", F), U)
    return c.S.cong(c.s, t, {F: (new, step)})[1]


def substcl():
    S = Steps()
    ph = "( A e. ( SForm ` N ) /\\ U e. ( STerm ` N ) /\\ K e. NN0 )"
    base = start(S, ph, [("fA", "A e. ( SForm ` N )"),
                         ("uU", "U e. ( STerm ` N )"), ("kK", "K e. NN0")])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    fnn0(base, "A", "N", "fA", "A0")
    P = ("ral", "z", "NN0", ("ral", "w", ("fv", "STerm", "x"),
         ("el", ("ov", "z", ("fv", "FSubst", "y"), "w"),
          ("fv", "SForm", "x"))))
    I = Ind(S, P)

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            w0 = tnn0(d, "w", "n", "m_w", "w0")
            ts, t0 = [], []
            for v in ("a", "b"):
                x = ap(d, "stermoptsubstcl", ["s" + v, "m_w", "m_z"], A=v,
                       N="n", K="z", U="w", key="ts" + v)
                ts.append(x)
                t0.append(tnn0(d, TS(v, "z", "w"), "n", "ts" + v, "t0" + v))
            e = ap(d, f"fsubst{k}", [["m_z", w0], ["a0", "b0"], t0], K="z",
                   U="w", A="a", B="b")
            m = ap(d, f"sform{k}", ["n0"] + t0, N="n", A=TS("a", "z", "w"),
                   B=TS("b", "z", "w"))
            j = S.add("jca", " ".join(ts))
            return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{j} {m}')}")
        return intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            w0 = tnn0(d, "w", "n", "m_w", "w0")
            e = ap(d, f"fsubst{k}", [["m_z", w0]], K="z", U="w")
            m = ap(d, f"sform{k}", ["n0"], N="n")
            return S.add("eqeltrd", f"{e} {m}")
        return intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            w0 = tnn0(d, "w", "n", "m_w", "w0")
            t0, ih = [], []
            for v in ("a", "b"):
                u = use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "w", "m_w")
                d.put("i" + v, R(u.t), u.st)
                ih.append(u.st)
                t0.append(fnn0(d, FS(v, "z", "w"), "n", "i" + v, "x0" + v))
            e = ap(d, f"fsubst{k}", [["m_z", w0], ["a0", "b0"], t0], K="z",
                   U="w", A="a", B="b")
            m = ap(d, f"sform{k}", ["n0"] + t0, N="n", A=FS("a", "z", "w"),
                   B=FS("b", "z", "w"))
            j = S.add("jca", " ".join(ih))
            return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{j} {m}')}")
        return intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"

        def body(d):
            w0 = tnn0(d, "w", "n", "m_w", "w0")
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            ap(d, "stermoptbshcl", ["m_w"], key="bw", A="w", N="n")
            u = use(d, I.px("( n + 1 )", "a"), "pa").ral(
                "( z + 1 )", "z1").ral(TB("w"), "bw")
            d.put("ia", R(u.t), u.st)
            Y = FS("a", "( z + 1 )", TB("w"))
            y0 = fnn0(d, Y, "( n + 1 )", "ia", "y0")
            e = ap(d, f"fsubst{k}", [["m_z", w0], "a0", y0], K="z", U="w",
                   A="a")
            m = ap(d, f"sform{sk}", ["n0", y0], N="n", A=Y)
            return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{u.st} {m}')}")
        return intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    Inst(base, I.px("N", "A"), st).ral("K", "kK").ral("U", "uU")
    return thm(
        "sformopsubstcl",
        "Substituting a semiterm with ` N ` bound variables for a bound "
        "variable in a semiformula with ` N ` bound variables gives a "
        "semiformula with ` N ` bound variables.  Proved by structural "
        "induction with ~ sformind .",
        f"|- ( {ph} -> {FS('A', 'K', 'U')} e. ( SForm ` N ) )", S.steps,
        ["A", "K", "N", "U"])




def substlw():
    S = Steps()
    N = "( K + 1 )"
    ph = f"( A e. ( SForm ` {N} ) /\\ U e. ( STerm ` K ) )"
    base = start(S, ph, [("fA", f"A e. ( SForm ` {N} )"),
                         ("uU", "U e. ( STerm ` K )")])
    ap(base, "stermdm", ["uU"], key="kK", A="U", N="K")
    ap(base, "peano2nn0", ["kK"], key="nN", N="K")
    fnn0(base, "A", N, "fA", "A0")
    P = ("ral", "z", "NN0", ("imp", ("eq", "x", ("ov", "z", "+", "1")),
         ("ral", "w", ("fv", "STerm", "z"),
          ("el", ("ov", "z", ("fv", "FSubst", "y"), "w"),
           ("fv", "SForm", "z")))))
    I = Ind(S, P)

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            w0 = tnn0(d, "w", "z", "m_w", "w0")
            ee = fv2(d, "STerm", d.get("h"), "n", "( z + 1 )")
            ts, t0 = [], []
            for v in ("a", "b"):
                sv = S.add("eleqtrd", f"{d.get('s' + v)} {ee}",
                           f"( {d.s} -> {v} e. ( STerm ` ( z + 1 ) ) )")
                x = ap(d, "stermoptsubstlw", [sv, "m_w"], A=v, K="z", U="w",
                       key="ts" + v)
                ts.append(x)
                t0.append(tnn0(d, TS(v, "z", "w"), "z", "ts" + v, "t0" + v))
            e = ap(d, f"fsubst{k}", [["m_z", w0], ["a0", "b0"], t0], K="z",
                   U="w", A="a", B="b")
            m = ap(d, f"sform{k}", ["m_z"] + t0, N="z", A=TS("a", "z", "w"),
                   B=TS("b", "z", "w"))
            j = S.add("jca", " ".join(ts))
            return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{j} {m}')}")
        return intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            w0 = tnn0(d, "w", "z", "m_w", "w0")
            e = ap(d, f"fsubst{k}", [["m_z", w0]], K="z", U="w")
            m = ap(d, f"sform{k}", ["m_z"], N="z")
            return S.add("eqeltrd", f"{e} {m}")
        return intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            w0 = tnn0(d, "w", "z", "m_w", "w0")
            t0, ih = [], []
            for v in ("a", "b"):
                u = use(d, I.px("n", v), "p" + v).ral("z", "m_z").imp(
                    "h").ral("w", "m_w")
                d.put("i" + v, R(u.t), u.st)
                ih.append(u.st)
                t0.append(fnn0(d, FS(v, "z", "w"), "z", "i" + v, "x0" + v))
            e = ap(d, f"fsubst{k}", [["m_z", w0], ["a0", "b0"], t0], K="z",
                   U="w", A="a", B="b")
            m = ap(d, f"sform{k}", ["m_z"] + t0, N="z", A=FS("a", "z", "w"),
                   B=FS("b", "z", "w"))
            j = S.add("jca", " ".join(ih))
            return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{j} {m}')}")
        return intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"

        def body(d):
            w0 = tnn0(d, "w", "z", "m_w", "w0")
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            ap(d, "stermoptbshcl", ["m_w"], key="bw", A="w", N="z")
            h1 = S.add("oveq1d", d.get("h"),
                       f"( {d.s} -> ( n + 1 ) = ( ( z + 1 ) + 1 ) )")
            u = use(d, I.px("( n + 1 )", "a"), "pa").ral(
                "( z + 1 )", "z1").imp(h1).ral(TB("w"), "bw")
            d.put("ia", R(u.t), u.st)
            Y = FS("a", "( z + 1 )", TB("w"))
            y0 = fnn0(d, Y, "( z + 1 )", "ia", "y0")
            e = ap(d, f"fsubst{k}", [["m_z", w0], "a0", y0], K="z", U="w",
                   A="a")
            m = ap(d, f"sform{sk}", ["m_z", y0], N="z", A=Y)
            return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{u.st} {m}')}")
        return intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               N, "A", "nN", "fA", "A0")
    rf = S.add("eqidd", "", f"( {ph} -> {N} = {N} )")
    Inst(base, I.px(N, "A"), st).ral("K", "kK").imp(rf).ral("U", "uU")
    return thm(
        "sformopsubstlw",
        "Substituting a semiterm with ` K ` bound variables for the bound "
        "variable of index ` K ` in a semiformula with ` K + 1 ` bound "
        "variables gives a semiformula with ` K ` bound variables.  Proved by "
        "structural induction with ~ sformind .",
        f"|- ( {ph} -> {FS('A', 'K', 'U')} e. ( SForm ` K ) )", S.steps,
        ["A", "K", "U"])


def substidg():
    S = Steps()
    ph = ("( A e. ( SForm ` N ) /\\ U e. ( STerm ` M ) /\\ K e. ( ZZ>= ` N "
          ") )")
    base = start(S, ph, [("fA", "A e. ( SForm ` N )"),
                         ("uU", "U e. ( STerm ` M )"),
                         ("kK", "K e. ( ZZ>= ` N )")])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    ap(base, "stermdm", ["uU"], key="mM", A="U", N="M")
    fnn0(base, "A", "N", "fA", "A0")
    P = ("ral", "z", ("fv", "ZZ>=", "x"), ("ral", "v", "NN0",
         ("ral", "w", ("fv", "STerm", "v"),
          ("eq", ("ov", "z", ("fv", "FSubst", "y"), "w"), "y"))))
    I = Ind(S, P)

    def pre(d):
        w0 = tnn0(d, "w", "v", "m_w", "w0")
        ap(d, "eluznn0", ["n0", "m_z"], key="z0", N="n", M="z")
        return w0

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            w0 = pre(d)
            ids, t0 = [], []
            for v in ("a", "b"):
                i = ap(d, "stermoptsubstidg", ["s" + v, w0, "m_z"], A=v,
                       N="n", U="w", K="z")
                ids.append(i)
                d.put("t0" + v, f"{TS(v, 'z', 'w')} e. NN0",
                      S.add("eqeltrd", f"{i} {d.get(v + '0')}"))
            e = ap(d, f"fsubst{k}", [["z0", w0], ["a0", "b0"],
                                    ["t0a", "t0b"]], K="z", U="w", A="a",
                   B="b")
            m = S.add("oveq12d", " ".join(ids),
                      f"( {d.s} -> ( {TS('a', 'z', 'w')} {o} "
                      f"{TS('b', 'z', 'w')} ) = {X} )")
            return S.add("eqtrd", f"{e} {m}")
        return intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            w0 = pre(d)
            return ap(d, f"fsubst{k}", [["z0", w0]], K="z", U="w")
        return intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            w0 = pre(d)
            ih = []
            for v in ("a", "b"):
                u = use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "v", "m_v").ral("w", "m_w")
                ih.append(u.st)
                d.put("x0" + v, f"{FS(v, 'z', 'w')} e. NN0",
                      S.add("eqeltrd", f"{u.st} {d.get(v + '0')}"))
            e = ap(d, f"fsubst{k}", [["z0", w0], ["a0", "b0"],
                                    ["x0a", "x0b"]], K="z", U="w", A="a",
                   B="b")
            m = S.add("oveq12d", " ".join(ih),
                      f"( {d.s} -> ( {FS('a', 'z', 'w')} {o} "
                      f"{FS('b', 'z', 'w')} ) = {X} )")
            return S.add("eqtrd", f"{e} {m}")
        return intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"

        def body(d):
            w0 = pre(d)
            ap(d, "eluzp1p1", ["m_z"], key="z1", N="z", M="n")
            ap(d, "peano2nn0", ["m_v"], key="v1", N="v")
            ap(d, "stermoptbshcl", ["m_w"], key="bw", A="w", N="v")
            u = use(d, I.px("( n + 1 )", "a"), "pa").ral(
                "( z + 1 )", "z1").ral("( v + 1 )", "v1").ral(TB("w"), "bw")
            Y = FS("a", "( z + 1 )", TB("w"))
            y0 = S.add("eqeltrd", f"{u.st} {d.get('a0')}")
            e = ap(d, f"fsubst{k}", [["z0", w0], "a0", y0], K="z", U="w",
                   A="a")
            m = fv2(d, q, u.st, Y, "a")
            return S.add("eqtrd", f"{e} {m}")
        return intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    Inst(base, I.px("N", "A"), st).ral("K", "kK").ral("M", "mM").ral(
        "U", "uU")
    return thm(
        "sformopsubstidg",
        "Substitution of a semiterm for a bound variable of index ` K ` at "
        "least ` N ` does not change a semiformula with ` N ` bound "
        "variables.  Proved by structural induction with ~ sformind .",
        f"|- ( {ph} -> {FS('A', 'K', 'U')} = A )", S.steps,
        ["A", "K", "M", "N", "U"])


def substid():
    S = Steps()
    c = "( A e. ( SForm ` K ) /\\ U e. ( STerm ` M ) )"
    a = S.add("simpl", "", f"( {c} -> A e. ( SForm ` K ) )")
    u = S.add("simpr", "", f"( {c} -> U e. ( STerm ` M ) )")
    k0 = S.via("syl", a, "sfnegdm", "( A e. ( SForm ` K ) -> K e. NN0 )")
    kz = S.add("nn0zd", k0)
    ku = S.via("syl", kz, "uzid", "( K e. ZZ -> K e. ( ZZ>= ` K ) )")
    S.via("syl3anc", f"{a} {u} {ku}", "sformopsubstidg",
          "( ( A e. ( SForm ` K ) /\\ U e. ( STerm ` M ) /\\ K e. ( ZZ>= ` K "
          f") ) -> {FS('A', 'K', 'U')} = A )")
    return thm(
        "sformopsubstid",
        "Substitution for the bound variable of index ` K ` does not change "
        "a semiformula with ` K ` bound variables, special case of "
        "~ sformopsubstidg .",
        f"|- ( {c} -> {FS('A', 'K', 'U')} = A )", S.steps, ["A", "K", "M", "U"],
        [])


def shsubst():
    S = Steps()
    ph = "( A e. ( SForm ` N ) /\\ U e. ( STerm ` N ) /\\ K e. NN0 )"
    base = start(S, ph, [("fA", "A e. ( SForm ` N )"),
                         ("uU", "U e. ( STerm ` N )"), ("kK", "K e. NN0")])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    fnn0(base, "A", "N", "fA", "A0")
    P = ("ral", "z", "NN0", ("ral", "w", ("fv", "STerm", "x"),
         ("eq", ("fv", "FSh", ("ov", "z", ("fv", "FSubst", "y"), "w")),
          ("ov", "z", ("fv", "FSubst", ("fv", "FSh", "y")),
           ("fv", "TSh", "w")))))
    I = Ind(S, P)
    TW = TSH("w")

    def pre(d):
        w0 = tnn0(d, "w", "n", "m_w", "w0")
        ap(d, "stermoptshcl", ["m_w"], key="tw", A="w", N="n")
        tw0 = tnn0(d, TW, "n", "tw", "tw0")
        return w0, tw0

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            w0, tw0 = pre(d)
            ts0, shts0, eqs, sh0, t20 = [], [], [], [], []
            for v in ("a", "b"):
                x = ap(d, "stermoptsubstcl", ["s" + v, "m_w", "m_z"], A=v,
                       N="n", K="z", U="w", key="ts" + v)
                ts0.append(tnn0(d, TS(v, "z", "w"), "n", "ts" + v,
                                "ts0" + v))
                ap(d, "stermoptshcl", [x], key="shts" + v, A=TS(v, "z", "w"),
                   N="n")
                shts0.append(tnn0(d, TSH(TS(v, "z", "w")), "n", "shts" + v,
                                  "shts0" + v))
                eqs.append(ap(d, "stermoptshtsubst", ["s" + v, "m_w", "m_z"],
                              A=v, N="n", K="z", U="w"))
                ap(d, "stermoptshcl", ["s" + v], key="sh" + v, A=v, N="n")
                sh0.append(tnn0(d, TSH(v), "n", "sh" + v, "sh0" + v))
                ap(d, "stermoptsubstcl", ["sh" + v, "tw", "m_z"], A=TSH(v),
                   N="n", K="z", U=TW, key="t2" + v)
                t20.append(tnn0(d, TS(TSH(v), "z", TW), "n", "t2" + v,
                                "t20" + v))
            A2 = f"( {TS('a', 'z', 'w')} {o} {TS('b', 'z', 'w')} )"
            l1 = ap(d, f"fsubst{k}", [["m_z", w0], ["a0", "b0"], ts0], K="z",
                    U="w", A="a", B="b")
            l2 = fv2(d, "FSh", l1, FS(X, "z", "w"), A2)
            l3 = ap(d, f"fsh{k}", [ts0, shts0], A=TS("a", "z", "w"),
                    B=TS("b", "z", "w"))
            T2 = f"( {TS(TSH('a'), 'z', TW)} {o} {TS(TSH('b'), 'z', TW)} )"
            l4 = S.add("oveq12d", " ".join(eqs),
                       f"( {d.s} -> ( {TSH(TS('a', 'z', 'w'))} {o} "
                       f"{TSH(TS('b', 'z', 'w'))} ) = {T2} )")
            r1 = ap(d, f"fsh{k}", [["a0", "b0"], sh0], A="a", B="b")
            r2 = opcong(d, "z", FSH(X), TW, r1,
                        f"( {TSH('a')} {o} {TSH('b')} )")
            r3 = ap(d, f"fsubst{k}", [["m_z", tw0], sh0, t20], K="z", U=TW,
                    A=TSH("a"), B=TSH("b"))
            return S.add("eqtr4d", f"{eqt(S, l2, l3, l4)} {eqt(S, r2, r3)}")
        return intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            w0, tw0 = pre(d)
            l1 = ap(d, f"fsubst{k}", [["m_z", w0]], K="z", U="w")
            l2 = fv2(d, "FSh", l1, FS(X, "z", "w"), X)
            l3 = ap(d, f"fsh{k}", [])
            r1 = ap(d, f"fsh{k}", [])
            r2 = opcong(d, "z", FSH(X), TW, r1, X)
            r3 = ap(d, f"fsubst{k}", [["m_z", tw0]], K="z", U=TW)
            return S.add("eqtr4d", f"{eqt(S, l2, l3)} {eqt(S, r2, r3)}")
        return intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            w0, tw0 = pre(d)
            x0, fx0, f0, y0, ih = [], [], [], [], []
            for v in ("a", "b"):
                Xv = FS(v, "z", "w")
                ap(d, "sformopsubstcl", ["f" + v, "m_w", "m_z"], key="x" + v,
                   A=v, N="n", U="w", K="z")
                x0.append(fnn0(d, Xv, "n", "x" + v, "x0" + v))
                ap(d, "sformopshcl", ["x" + v], key="fx" + v, A=Xv, N="n")
                fx0.append(fnn0(d, FSH(Xv), "n", "fx" + v, "fx0" + v))
                ap(d, "sformopshcl", ["f" + v], key="F" + v, A=v, N="n")
                f0.append(fnn0(d, FSH(v), "n", "F" + v, "F0" + v))
                Yv = FS(FSH(v), "z", TW)
                ap(d, "sformopsubstcl", ["F" + v, "tw", "m_z"], key="y" + v,
                   A=FSH(v), N="n", U=TW, K="z")
                y0.append(fnn0(d, Yv, "n", "y" + v, "y0" + v))
                u = use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "w", "m_w")
                ih.append(u.st)
            XX = f"( {FS('a', 'z', 'w')} {o} {FS('b', 'z', 'w')} )"
            l1 = ap(d, f"fsubst{k}", [["m_z", w0], ["a0", "b0"], x0], K="z",
                    U="w", A="a", B="b")
            l2 = fv2(d, "FSh", l1, FS(X, "z", "w"), XX)
            l3 = ap(d, f"fsh{k}", [x0, fx0], A=FS("a", "z", "w"),
                    B=FS("b", "z", "w"))
            YY = f"( {FS(FSH('a'), 'z', TW)} {o} {FS(FSH('b'), 'z', TW)} )"
            l4 = S.add("oveq12d", " ".join(ih),
                       f"( {d.s} -> ( {FSH(FS('a', 'z', 'w'))} {o} "
                       f"{FSH(FS('b', 'z', 'w'))} ) = {YY} )")
            r1 = ap(d, f"fsh{k}", [["a0", "b0"], f0], A="a", B="b")
            r2 = opcong(d, "z", FSH(X), TW, r1,
                        f"( {FSH('a')} {o} {FSH('b')} )")
            r3 = ap(d, f"fsubst{k}", [["m_z", tw0], f0, y0], K="z", U=TW,
                    A=FSH("a"), B=FSH("b"))
            return S.add("eqtr4d", f"{eqt(S, l2, l3, l4)} {eqt(S, r2, r3)}")
        return intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"
        N1 = "( n + 1 )"

        def body(d):
            w0, tw0 = pre(d)
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            ap(d, "stermoptbshcl", ["m_w"], key="bw", A="w", N="n")
            Xa = FS("a", "( z + 1 )", TB("w"))
            ap(d, "sformopsubstcl", ["fa", "bw", "z1"], key="xa", A="a",
               N=N1, U=TB("w"), K="( z + 1 )")
            x0 = fnn0(d, Xa, N1, "xa", "x0a")
            ap(d, "sformopshcl", ["xa"], key="fxa", A=Xa, N=N1)
            fx0 = fnn0(d, FSH(Xa), N1, "fxa", "fx0a")
            ap(d, "sformopshcl", ["fa"], key="Fa", A="a", N=N1)
            f0 = fnn0(d, FSH("a"), N1, "Fa", "F0a")
            ap(d, "stermoptbshcl", ["tw"], key="tbw", A=TW, N="n")
            Y = FS(FSH("a"), "( z + 1 )", TB(TW))
            ap(d, "sformopsubstcl", ["Fa", "tbw", "z1"], key="ya",
               A=FSH("a"), N=N1, U=TB(TW), K="( z + 1 )")
            y0 = fnn0(d, Y, N1, "ya", "y0a")
            u = use(d, I.px(N1, "a"), "pa").ral("( z + 1 )", "z1").ral(
                TB("w"), "bw")
            cm = ap(d, "stermoptshtbsh", ["m_w"], A="w", N="n")
            t = ("ov", "( z + 1 )", ("fv", "FSubst", FSH("a")), TSH(TB("w")))
            ih2 = S.cong(d.s, t, {TSH(TB("w")): (TB(TW), cm)})[1]
            ih = S.add("eqtrd", f"{u.st} {ih2}")
            l1 = ap(d, f"fsubst{k}", [["m_z", w0], "a0", x0], K="z", U="w",
                    A="a")
            l2 = fv2(d, "FSh", l1, FS(X, "z", "w"), f"( {q} ` {Xa} )")
            l3 = ap(d, f"fsh{k}", [x0, fx0], A=Xa)
            l4 = fv2(d, q, ih, FSH(Xa), Y)
            r1 = ap(d, f"fsh{k}", ["a0", f0], A="a")
            r2 = opcong(d, "z", FSH(X), TW, r1, f"( {q} ` {FSH('a')} )")
            r3 = ap(d, f"fsubst{k}", [["m_z", tw0], f0, y0], K="z", U=TW,
                    A=FSH("a"))
            return S.add("eqtr4d", f"{eqt(S, l2, l3, l4)} {eqt(S, r2, r3)}")
        return intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    Inst(base, I.px("N", "A"), st).ral("K", "kK").ral("U", "uU")
    return thm(
        "sformopshsubst",
        "Shifting the free variables commutes with substitution for a bound "
        "variable in semiformulas, when the substituted term is shifted "
        "too.  Proved by structural induction with ~ sformind .",
        f"|- ( {ph} -> ( FSh ` {FS('A', 'K', 'U')} ) = "
        f"{FS(FSH('A'), 'K', TSH('U'))} )", S.steps, ["A", "K", "N", "U"])


TAG = {"eq": 0, "ne": 1, "lt": 2, "nlt": 3, "top": 4, "bot": 5, "an": 6,
       "or": 7, "al": 8, "ex": 9}
OPS = dict(ATOMS + BINS)
QN = {k: q for k, q, sk in QS}
CN = dict(CONSTS)
for k, o in ATOMS + BINS:
    LEM[f"fc{k}eq"] = (
        "( ( ( A e. NN0 /\\ B e. NN0 ) /\\ ( C e. NN0 /\\ D e. NN0 ) ) -> ( "
        f"( A {o} B ) = ( C {o} D ) <-> ( A = C /\\ B = D ) ) )")
    LEM[f"fc{k}tag"] = (f"( ( A e. NN0 /\\ B e. NN0 ) -> ( CTag ` ( A {o} B "
                        f") ) = {TAG[k]} )")
for k, q, sk in QS:
    LEM[f"fc{k}eq"] = (f"( ( A e. NN0 /\\ B e. NN0 ) -> ( ( {q} ` A ) = ( {q} "
                       "` B ) <-> A = B ) )")
    LEM[f"fc{k}tag"] = f"( A e. NN0 -> ( CTag ` ( {q} ` A ) ) = {TAG[k]} )"
for k, X in CONSTS:
    LEM[f"fc{k}tag"] = f"( CTag ` {X} ) = {TAG[k]}"
LEM["stermoptsheq"] = ("( ( A e. ( STerm ` N ) /\\ B e. ( STerm ` N ) ) -> ( "
                       "( TSh ` A ) = ( TSh ` B ) <-> A = B ) )")
LEM["sforminv"] = (
    "( ( N e. NN0 /\\ X e. ( SForm ` N ) ) -> ( ( E. a e. ( STerm ` N ) E. "
    "b e. ( STerm ` N ) ( ( X = ( a =n b ) \\/ X = ( a =/=n b ) ) \\/ ( X = "
    "( a <n b ) \\/ X = ( a -.<n b ) ) ) \\/ ( X = T.n \\/ X = F.n ) ) \\/ ( "
    "E. a e. ( SForm ` N ) E. b e. ( SForm ` N ) ( X = ( a /\\n b ) \\/ X = "
    "( a \\/n b ) ) \\/ E. a e. ( SForm ` ( N + 1 ) ) ( X = ( A.n ` a ) \\/ "
    "X = ( E.n ` a ) ) ) ) )")


def numne(S, a, b):
    """Proves ` a =/= b ` for distinct digits."""
    lo, hi = min(a, b), max(a, b)
    lt = "0lt1" if (lo, hi) == (0, 1) else (
        f"{hi}pos" if lo == 0 else f"{lo}lt{hi}")
    l = S.add(lt, "")
    r = S.add(f"{lo}re", "")
    n = S.add("ltneii", f"{r} {l}")
    if a < b:
        return n
    return S.add("necomi", n)


def kind(k):
    if k in dict(ATOMS):
        return "atom"
    if k in OPS:
        return "bin"
    if k in QN:
        return "quant"
    return "const"


def code(k, u, v):
    if k in OPS:
        return f"( {u} {OPS[k]} {v} )"
    if k in QN:
        return f"( {QN[k]} ` {u} )"
    return CN[k]


def side(c, k, u, v):
    """For the shape ` k ` with arguments ` u ` , ` v ` under ` c ` : the
    code X, its shift X', a step for ` ( FSh ` X ) = X' ` and a step for
    ` ( CTag ` X' ) = tag ` ."""
    X = code(k, u, v)
    kd = kind(k)
    if kd == "const":
        return X, X, ap(c, f"fsh{k}", []), ap(c, f"fc{k}tag", [])
    if kd == "atom":
        h = []
        for w in (u, v):
            if not c.has("shs" + w):
                ap(c, "stermoptshcl", ["s" + w], key="shs" + w, A=w, N="n")
            h.append(tnn0(c, TSH(w), "n", "shs" + w, "sh0" + w))
        Xp = f"( {TSH(u)} {OPS[k]} {TSH(v)} )"
        return (X, Xp, ap(c, f"fsh{k}", [[u + "0", v + "0"], h], A=u, B=v),
                ap(c, f"fc{k}tag", h, A=TSH(u), B=TSH(v)))
    L = "n" if kd == "bin" else "( n + 1 )"
    h = []
    for w in ((u, v) if kd == "bin" else (u,)):
        if not c.has("F" + w):
            ap(c, "sformopshcl", ["f" + w], key="F" + w, A=w, N=L)
        h.append(fnn0(c, FSH(w), L, "F" + w, "F0" + w))
    if kd == "bin":
        Xp = f"( {FSH(u)} {OPS[k]} {FSH(v)} )"
        return (X, Xp, ap(c, f"fsh{k}", [[u + "0", v + "0"], h], A=u, B=v),
                ap(c, f"fc{k}tag", h, A=FSH(u), B=FSH(v)))
    Xp = f"( {QN[k]} ` {FSH(u)} )"
    return (X, Xp, ap(c, f"fsh{k}", [u + "0", h[0]], A=u),
            ap(c, f"fc{k}tag", h, A=FSH(u)))


def leaf(c, xk, yk, I):
    """Under ` c ` proves ` ( c -> ( q = Y -> X = q ) ) ` , where ` c `
    has the fact ` h ` stating ` ( FSh ` X ) = ( FSh ` q ) ` ."""
    S = c.S
    Y = code(yk, "c", "d")
    L = c.ext(f"q = {Y}")
    X, Xp, xe, xt = side(L, xk, "a", "b")
    Y, Yp, ye, yt = side(L, yk, "c", "d")
    zy = fv2(L, "FSh", L.get("cond"), "q", Y)
    e = S.add("eqtr3d", f"{xe} {L.get('h')}")
    e2 = eqt(S, e, zy, ye)
    goal = f"( {L.s} -> {X} = q )"
    if xk != yk:
        xn, yn = TAG[xk], TAG[yk]
        tg = fv2(L, "CTag", e2, Xp, Yp)
        qq = eqt(S, S.add("eqtr3d", f"{xt} {tg}"), yt)
        ne = S.add("a1i", numne(S, xn, yn), f"( {L.s} -> {xn} =/= {yn} )")
        r = S.add("pm2.21dd", f"{qq} {S.add('neneqd', ne)}", goal)
        return S.add("ex", r)
    kd = kind(xk)
    if kd == "const":
        xy = S.add("eqidd", "", f"( {L.s} -> {X} = {X} )")
    elif kd == "atom":
        eqv = ap(L, f"fc{xk}eq", [["sh0a", "sh0b"], ["sh0c", "sh0d"]],
                 A=TSH("a"), B=TSH("b"), C=TSH("c"), D=TSH("d"))
        m = S.add("mpbid", f"{e2} {eqv}")
        res = []
        for u, w, sel in (("a", "c", "simpld"), ("b", "d", "simprd")):
            i = ap(L, "stermoptsheq", ["s" + u, "s" + w], A=u, B=w, N="n")
            res.append(S.add("mpbid", f"{S.add(sel, m)} {i}"))
        xy = S.add("oveq12d", " ".join(res),
                   f"( {L.s} -> {X} = {Y} )")
    else:
        lv = "n" if kd == "bin" else "( n + 1 )"
        pairs = (("a", "c"), ("b", "d")) if kd == "bin" else (("a", "c"),)
        if kd == "bin":
            eqv = ap(L, f"fc{xk}eq", [["F0a", "F0b"], ["F0c", "F0d"]],
                     A=FSH("a"), B=FSH("b"), C=FSH("c"), D=FSH("d"))
        else:
            eqv = ap(L, f"fc{xk}eq", ["F0a", "F0c"], A=FSH("a"), B=FSH("c"))
        m = S.add("mpbid", f"{e2} {eqv}")
        res = []
        for (u, w), sel in zip(pairs, ("simpld", "simprd")):
            mi = S.add(sel, m) if kd == "bin" else m
            iu = use(L, I.px(lv, u), "p" + u).ral(w, "f" + w).imp(mi)
            res.append(iu.st)
        if kd == "bin":
            xy = S.add("oveq12d", " ".join(res), f"( {L.s} -> {X} = {Y} )")
        else:
            xy = fv2(L, QN[xk], res[0], "a", "c")
    r = S.add("eqtr4d", f"{xy} {L.get('cond')}")
    return S.add("ex", r)


def qall(c, xk, I):
    """Proves ` ( c -> P(n, X) ) ` for the shape ` xk ` by inversion of
    ` q ` with ~ sforminv ."""
    S = c.S
    X = code(xk, "a", "b")

    def body(d):
        inv = ap(d, "sforminv", ["n0", "m_q"], N="n", X="q", a="c", b="d")
        Eo = d.ext("( c e. ( STerm ` n ) /\\ d e. ( STerm ` n ) )")
        for w, sel in (("c", "simpld"), ("d", "simprd")):
            Eo.put("s" + w, f"{w} e. ( STerm ` n )",
                   S.add(sel, Eo.get("cond")))
            tnn0(Eo, w, "n", "s" + w, w + "0")
        lv = [leaf(Eo, xk, k, I) for k, o in ATOMS]
        j = S.add("jaod", f"{S.add('jaod', f'{lv[0]} {lv[1]}')} "
                  f"{S.add('jaod', f'{lv[2]} {lv[3]}')}")
        c1 = S.add("rexlimdvva", j)
        c2 = S.add("jaod", " ".join(leaf(d, xk, k, I) for k, X in CONSTS))
        Eb = d.ext("( c e. ( SForm ` n ) /\\ d e. ( SForm ` n ) )")
        for w, sel in (("c", "simpld"), ("d", "simprd")):
            Eb.put("f" + w, f"{w} e. ( SForm ` n )",
                   S.add(sel, Eb.get("cond")))
            fnn0(Eb, w, "n", "f" + w, w + "0")
        c3 = S.add("rexlimdvva", S.add("jaod", " ".join(
            leaf(Eb, xk, k, I) for k, o in BINS)))
        Eq = d.ext("c e. ( SForm ` ( n + 1 ) )")
        Eq.put("fc", "c e. ( SForm ` ( n + 1 ) )", Eq.get("cond"))
        fnn0(Eq, "c", "( n + 1 )", "fc", "c0")
        c4 = S.add("rexlimdva", S.add("jaod", " ".join(
            leaf(Eq, xk, k, I) for k, q, sk in QS)))
        a = S.add("jaod", f"{S.add('jaod', f'{c1} {c2}')} "
                  f"{S.add('jaod', f'{c3} {c4}')}")
        return S.add("mpd", f"{inv} {a}")
    return intro(c, I.px("n", X), body)


def sheq():
    S = Steps()
    ph = "( A e. ( SForm ` N ) /\\ B e. ( SForm ` N ) )"
    base = start(S, ph, [("fA", "A e. ( SForm ` N )"),
                         ("fB", "B e. ( SForm ` N )")])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    fnn0(base, "A", "N", "fA", "A0")
    P = ("ral", "q", ("fv", "SForm", "x"),
         ("imp", ("eq", ("fv", "FSh", "y"), ("fv", "FSh", "q")),
          ("eq", "y", "q")))
    I = Ind(S, P)
    cases = dict(atom=lambda c, k, o: qall(c, k, I),
                 const=lambda c, k, X: qall(c, k, I),
                 bin=lambda c, k, o: qall(c, k, I),
                 quant=lambda c, k, q, sk: qall(c, k, I))
    st = I.run(base, cases, "N", "A", "nN", "fA", "A0")
    r = Inst(base, I.px("N", "A"), st).ral("B", "fB").st
    f = S.a1(ph, "fveq2", "( A = B -> ( FSh ` A ) = ( FSh ` B ) )")
    S.add("impbid", f"{r} {f}")
    return thm(
        "sformopsheq",
        "The shift ` FSh ` of free variables is one-to-one on the "
        "semiformulas with ` N ` bound variables.  Proved by structural "
        "induction with ~ sformind and inversion with ~ sforminv , using "
        "~ stermoptsheq for the atoms.",
        f"|- ( {ph} -> ( ( FSh ` A ) = ( FSh ` B ) <-> A = B ) )", S.steps,
        ["A", "B", "N"], BV + ["c", "d", "q", "r"])


ALL = [sformopshcl(), substcl(), substlw(), substidg(),
       substid(), shsubst(), sheq()]
