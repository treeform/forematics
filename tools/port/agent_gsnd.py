"""Semantics of the free shift and of substitution for semiformulas, by
induction with ~ sformind , and soundness of the sequent calculus ` LKn `
with respect to ` Satn ` , by rule induction with ~ lknind2 , with its
consequences for provability ` |-n ` and consistency."""
AUTHOR = "opus"
INFRA = (
    "This is set.mm infrastructure for the semantics of arithmetic, with no "
    "Lean counterpart."
)

M = "( ( Base ` W ) ^m NN0 )"
BW = "( Base ` W )"
SW = "( Satn ` W )"
BOUND = "a b c d e f g h i j k m n o p q r s t u v w x y z"
CLASSES = "A B C D F K N S T U W V X Y"
DV = [f"$d {BOUND} $."] + [f"$d {BOUND} {c} $." for c in CLASSES.split()]


def SAT(X):
    return f"( {SW} ` {X} )"


def SATT(X):
    return ("fv", ("fv", "Satn", "W"), X)


def TV(b, X, f):
    return f"( {b} ( ( TValn ` W ) ` {X} ) {f} )"


def TVT(b, X, f):
    return ("ov", b, ("fv", ("fv", "TValn", "W"), X), f)


def ST(X, N="N"):
    return f"{X} e. ( STerm ` {N} )"


def SF(X, N="N"):
    return f"{X} e. ( SForm ` {N} )"


def MB(X):
    return f"{X} e. {M}"


def R(t):
    """Renders a tree as set.mm tokens."""
    if isinstance(t, str):
        return t
    k = t[0]
    if k == "ral":
        return f"A. {t[1]} e. {R(t[2])} {R(t[3])}"
    if k == "rex":
        return f"E. {t[1]} e. {R(t[2])} {R(t[3])}"
    if k == "imp":
        return f"( {R(t[1])} -> {R(t[2])} )"
    if k == "bi":
        return f"( {R(t[1])} <-> {R(t[2])} )"
    if k == "an":
        return f"( {R(t[1])} /\\ {R(t[2])} )"
    if k == "or":
        return f"( {R(t[1])} \\/ {R(t[2])} )"
    if k == "not":
        return f"-. {R(t[1])}"
    if k == "eq":
        return f"{R(t[1])} = {R(t[2])}"
    if k == "el":
        return f"{R(t[1])} e. {R(t[2])}"
    if k == "br":
        return f"{R(t[1])} {R(t[2])} {R(t[3])}"
    if k == "fv":
        return f"( {R(t[1])} ` {R(t[2])} )"
    if k == "ov":
        return f"( {R(t[1])} {R(t[2])} {R(t[3])} )"
    if k == "res":
        return f"( {R(t[1])} |` {R(t[2])} )"
    if k == "mpt":
        return f"( {t[1]} e. {R(t[2])} |-> {R(t[3])} )"
    if k == "if":
        return f"if ( {R(t[1])} , {R(t[2])} , {R(t[3])} )"
    raise ValueError(k)


WFF = ("ral", "rex", "imp", "bi", "an", "or", "not", "eq", "el", "br")


class Steps:
    """Collects worksheet steps with fresh names."""

    def __init__(self):
        self.steps = []
        self.n = 0

    def add(self, ref, hyps, formula=None):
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
        r = self.add(ref, "", stmt)
        return self.add(syl, f"{hyps} {r}")

    def refl(self, ctx, t):
        if isinstance(t, tuple) and t[0] in WFF:
            return self.add("biidd", "", f"( {ctx} -> ( {R(t)} <-> {R(t)} ) )")
        return self.add("eqidd", "", f"( {ctx} -> {R(t)} = {R(t)} )")

    def eqf(self, ctx, a, b):
        if isinstance(a, tuple) and a[0] in WFF:
            return f"( {ctx} -> ( {R(a)} <-> {R(b)} ) )"
        return f"( {ctx} -> {R(a)} = {R(b)} )"

    def cong(self, ctx, t, m):
        """Proves ` ( ctx -> t = t' ) ` or a biconditional, where ` m ` maps
        atoms to pairs of a new term and a step.  Returns tree and step."""
        if isinstance(t, str):
            return m.get(t, (t, None))
        k = t[0]
        if k in ("ral", "rex", "mpt"):
            assert t[1] not in m
            nd, sd = self.cong(ctx, t[2], m)
            nb, sb = self.cong(ctx, t[3], m)
            if sd is None and sb is None:
                return t, None
            new = (k, t[1], nd, nb)
            if k == "mpt":
                assert sd is None
                return new, self.add("mpteq2dv", sb, self.eqf(ctx, t, new))
            if sd is None:
                return new, self.add(k + "bidv", sb, self.eqf(ctx, t, new))
            if sb is None:
                sb = self.refl(ctx, t[3])
            return new, self.add(k + "eqbidv", f"{sd} {sb}",
                                 self.eqf(ctx, t, new))
        parts = list(t[1:])
        res = [self.cong(ctx, p, m) for p in parts]
        if all(s is None for _, s in res):
            return t, None
        new = (k,) + tuple(x for x, _ in res)
        if k == "ov":
            if res[1][1] is None:
                ref, idx = "oveq12d", [0, 2]
            else:
                ref, idx = "oveq123d", [1, 0, 2]
        elif k == "br":
            if res[1][1] is None:
                ref, idx = "breq12d", [0, 2]
            else:
                ref, idx = "breq123d", [0, 1, 2]
        elif k == "fv":
            if res[0][1] is None:
                ref, idx = "fveq2d", [1]
            else:
                ref, idx = "fveq12d", [0, 1]
        elif k == "not":
            ref, idx = "notbid", [0]
        elif k == "if":
            ref, idx = "ifbieq12d", [0, 1, 2]
        else:
            ref = {"imp": "imbi12d", "bi": "bibi12d", "an": "anbi12d",
                   "or": "orbi12d", "eq": "eqeq12d", "el": "eleq12d",
                   "res": "reseq12d"}[k]
            idx = list(range(len(parts)))
        names = [res[i][1] if res[i][1] is not None
                 else self.refl(ctx, parts[i]) for i in idx]
        return new, self.add(ref, " ".join(names), self.eqf(ctx, t, new))

    def eqv(self, var, val, t):
        """Proves ` ( var = val -> ( t <-> t' ) ) ` ; returns tree, step."""
        cs = f"{var} = {val}"
        i = self.add("id", "", f"( {cs} -> {cs} )")
        new, st = self.cong(cs, t, {var: (val, i)})
        if st is None:
            st = self.refl(cs, t)
        return new, st


class Ctx:
    """A context antecedent with facts proved under it, lifted on demand."""

    def __init__(self, S, s, parent=None):
        self.S, self.s, self.parent, self.facts = S, s, parent, {}

    def put(self, key, formula, step):
        self.facts[key] = (formula, step)
        return step

    def has(self, key):
        return key in self.facts or (
            self.parent is not None and self.parent.has(key))

    def f(self, key):
        if key in self.facts:
            return self.facts[key][0]
        return self.parent.f(key)

    def get(self, key):
        if key in self.facts:
            return self.facts[key][1]
        p = self.parent.get(key)
        form = self.parent.f(key)
        st = self.S.add("adantr", p, f"( {self.s} -> {form} )")
        self.facts[key] = (form, st)
        return st

    def add(self, key, ref, hyps, formula):
        st = self.S.add(ref, hyps, f"( {self.s} -> {formula} )")
        return self.put(key, formula, st)

    def ext(self, cond, key="cond"):
        c = Ctx(self.S, f"( {self.s} /\\ {cond} )", self)
        c.add(key, "simpr", "", cond)
        return c

    def g(self, *keys):
        return " ".join(self.get(k) for k in keys)

    def thm(self, key, ref, keys, stmt, formula):
        """Applies the closed theorem ` stmt ` (an implication from the
        conjunction of the facts ` keys ` ) and stores ` formula ` ."""
        S = self.S
        r = S.add(ref, "", stmt)
        n = len(keys)
        syl = {1: "syl", 2: "syl2anc", 3: "syl3anc"}[n]
        st = S.add(syl, f"{self.g(*keys)} {r}", f"( {self.s} -> {formula} )")
        return self.put(key, formula, st)

    def pair(self, key, a, b):
        return self.add(key, "jca", self.g(a, b),
                        f"( {self.f(a)} /\\ {self.f(b)} )")

    def trip(self, key, a, b, c):
        return self.add(key, "3jca", self.g(a, b, c),
                        f"( {self.f(a)} /\\ {self.f(b)} /\\ {self.f(c)} )")


def thm(label, text, concl, steps, dv=None, infra=True):
    if not concl.startswith("|- "):
        concl = "|- " + concl
    if infra:
        text = f"{text}  {INFRA}"
    return dict(label=label, lean=None, text=text, hyps=[],
                concl=concl, steps=steps, dvlines=DV if dv is None else dv)


# Generic helpers for properties given as trees of bounded quantifiers.

def rename(S, t, new):
    """Proves ` ( t <-> t' ) ` renaming the outer bound variables of ` t ` to
    ` new ` ; returns the new tree and the step."""
    if not new:
        return t, None
    k, x, D, B = t
    B1, h = S.eqv(x, new[0], B)
    t1 = (k, new[0], D, B1)
    c = S.add("cbvralvw" if k == "ral" else "cbvrexvw", h,
              f"( {R(t)} <-> {R(t1)} )")
    t2, r = rename(S, B1, new[1:])
    if r is None:
        return t1, c
    t3 = (k, new[0], D, t2)
    r2 = S.add("ralbii" if k == "ral" else "rexbii", r,
               f"( {R(t1)} <-> {R(t3)} )")
    return t3, S.add("bitri", f"{c} {r2}")


def inst(c, qstep, t, vals):
    """From ` qstep ` proving ` ( c -> t ) ` , instantiates the outer bound
    variables of ` t ` at the terms of ` vals ` , pairs of a term and a step
    proving its membership in the domain.  Returns step and tree."""
    S = c.S
    for val, mem in vals:
        k, x, D, B = t
        assert k == "ral"
        B1, h = S.eqv(x, val, B)
        r = S.add("rspcv", h, f"( {val} e. {R(D)} -> ( {R(t)} -> "
                  f"{R(B1)} ) )")
        qstep = S.add("sylc", f"{mem} {qstep} {r}", f"( {c.s} -> {R(B1)} )")
        t = B1
    return qstep, t


def intro(c, t, n):
    """Opens ` n ` nested contexts for the outer bound variables of ` t ` ,
    with the membership facts under the keys ` x + "m" ` ."""
    for _ in range(n):
        k, x, D, B = t
        c = c.ext(f"{x} e. {R(D)}", x + "m")
        t = B
    return c, t


def close(S, step, n):
    for _ in range(n):
        step = S.add("ralrimiva", step)
    return step


def drop(c, eqv, mem, X):
    """From ` eqv : ( c -> ( L <-> ( m /\\ X ) ) ) ` and the fact key ` mem `
    for ` m ` gives ` ( c -> ( L <-> X ) ) ` ."""
    S = c.S
    i = S.via("syl", c.get(mem), "ibar", f"( {c.f(mem)} -> ( {X} <-> ( "
              f"{c.f(mem)} /\\ {X} ) ) )")
    return S.add("bitr4d", f"{eqv} {i}")


def chain(S, *steps):
    """Chains biconditionals ` ( a <-> b ) ` , ` ( b <-> c ) ` , ... and a
    last one stated backwards ` ( z <-> y ) ` ."""
    cur = steps[0]
    for s in steps[1:-1]:
        cur = S.add("bitrd", f"{cur} {s}")
    return S.add("bitr4d", f"{cur} {steps[-1]}")


def conj4(S, r):
    j1 = S.add("jca", f"{r[0]} {r[1]}")
    j2 = S.add("jca", f"{r[2]} {r[3]}")
    return S.add("jca", f"{j1} {j2}")


ATOMS = [("eq", "=n"), ("ne", "=/=n"), ("lt", "<n"), ("nlt", "-.<n")]
BINS = [("an", "/\\n", "anbi12d"), ("or", "\\/n", "orbi12d")]
QS = [("al", "A.n", "ralbidva", "A."), ("ex", "E.n", "rexbidva", "E.")]


def XATOM(k, a, d):
    return {"eq": f"{a} = {d}", "ne": f"{a} =/= {d}",
            "lt": f"{a} ( lt ` W ) {d}", "nlt": f"-. {a} ( lt ` W ) {d}"}[k]


def satb(k, op, b, f, A, C, V="V"):
    """The statement of ~ satn<k>b for the assignments ` b ` and ` f ` ."""
    X = f"( {A} {op} {C} )"
    H = f"( W e. {V} /\\ {A} e. NN0 /\\ {C} e. NN0 )"
    if k in ("an", "or"):
        con = "/\\" if k == "an" else "\\/"
        return (f"( {H} -> ( {b} {SAT(X)} {f} <-> ( {b} {SAT(A)} {f} {con} "
                f"{b} {SAT(C)} {f} ) ) )")
    return (f"( {H} -> ( {b} {SAT(X)} {f} <-> ( ( {MB(b)} /\\ {MB(f)} ) "
            f"/\\ {XATOM(k, TV(b, A, f), TV(b, C, f))} ) ) )")


def satq(k, q, b, f, A, V="V"):
    """The statement of ~ satn<k>b and the body of its quantifier."""
    qq = "A." if k == "al" else "E."
    body = f"{qq} a e. {BW} ( a Consn {b} ) {SAT(A)} {f}"
    return body, (f"( ( W e. {V} /\\ {A} e. NN0 ) -> ( {b} "
                  f"{SAT(f'( {q} ` {A} )')} {f} <-> ( ( {MB(b)} /\\ "
                  f"{MB(f)} ) /\\ {body} ) ) )")


def atomrel(c, k, tva, tvc, X0, X1):
    """From equalities ` tva ` , ` tvc ` of term values proves the atom with
    the old values equivalent to the atom with the new ones."""
    S = c.S
    if k == "nlt":
        x = S.add("breq12d", f"{tva} {tvc}", f"( {c.s} -> ( "
                  f"{XATOM('lt', *X0)} <-> {XATOM('lt', *X1)} ) )")
        return S.add("notbid", x)
    ref = {"eq": "eqeq12d", "ne": "neeq12d", "lt": "breq12d"}[k]
    return S.add(ref, f"{tva} {tvc}", f"( {c.s} -> ( {XATOM(k, *X0)} <-> "
                 f"{XATOM(k, *X1)} ) )")


def rewsat(c, eqn, b, X, Y, f):
    """From ` eqn : ( c -> X = Y ) ` proves ` ( c -> ( b S(X) f <-> b S(Y)
    f ) ) ` ."""
    S = c.S
    f1 = S.add("fveq2d", eqn, f"( {c.s} -> {SAT(X)} = {SAT(Y)} )")
    return S.add("breqd", f1, f"( {c.s} -> ( {b} {SAT(X)} {f} <-> {b} "
                 f"{SAT(Y)} {f} ) )")


def nn0of(c, key, X, n, new):
    """From the fact ` X e. ( SForm ` n ) ` gives ` X e. NN0 ` ."""
    S = c.S
    ss = S.add("sformss", "", f"( SForm ` {n} ) C_ NN0")
    i = S.add("sseli", ss, f"( {X} e. ( SForm ` {n} ) -> {X} e. NN0 )")
    return c.add(new, "syl", f"{c.get(key)} {i}", f"{X} e. NN0")


def tnn0(c, key, X, n, new):
    """From the fact ` X e. ( STerm ` n ) ` gives ` X e. NN0 ` ."""
    return c.thm(new, "stermelnn0", [key], f"( {ST(X, n)} -> {X} e. NN0 )",
                 f"{X} e. NN0")


# Induction on semiformulas for a property ` QT(L,X) ` of a level and a
# code: the class of pairs, the membership lemma and the assembly with
# ~ sformind from four case lemmas.

def RRof(QT):
    return f"{{ <. x , y >. | {R(QT('x', 'y'))} }}"


def Mm(QT, L, X):
    return f"<. {L} , {X} >. e. {RRof(QT)}"


def mklem(label, QT, what):
    S = Steps()
    c = "( x = N /\\ y = A )"
    sx = S.add("simpl", "", f"( {c} -> x = N )")
    sy = S.add("simpr", "", f"( {c} -> y = A )")
    new, b = S.cong(c, QT("x", "y"), {"x": ("N", sx), "y": ("A", sy)})
    assert R(new) == R(QT("N", "A"))
    S.add("opelopabga", b, f"( ( N e. _V /\\ A e. _V ) -> ( "
          f"{Mm(QT, 'N', 'A')} <-> {R(QT('N', 'A'))} ) )")
    return thm(label, "Membership of a pair ` <. N , A >. ` in the class of "
               f"pairs of a level and a code with the property proved by "
               f"induction in ~ {what} .",
               f"( ( N e. _V /\\ A e. _V ) -> ( {Mm(QT, 'N', 'A')} <-> "
               f"{R(QT('N', 'A'))} ) )", S.steps)


def rd(t):
    if isinstance(t, str):
        return t
    return "( " + " /\\ ".join(rd(x) for x in t) + " )"


def proj(S, ctx, path, cache):
    key = (rd(ctx), tuple(path))
    if key in cache:
        return cache[key]
    c = rd(ctx)
    s = S.add("id", "", f"( {c} -> {c} )")
    t = ctx
    for i in path:
        if len(t) == 2:
            s = S.add(["simpld", "simprd"][i], s)
        else:
            s = S.add(["simp1d", "simp2d", "simp3d"][i], s)
        t = t[i]
    cache[key] = s
    return s


def setex(S, C, cache):
    key = ("ex", C)
    if key in cache:
        return cache[key]
    if C in ("T.n", "F.n"):
        n = S.add("fctopnn0" if C == "T.n" else "fcbotnn0", "")
        r = S.add("elexi", n, f"{C} e. _V")
    elif C.startswith("( A.n") or C.startswith("( E.n"):
        r = S.add("fvex", "", f"{C} e. _V")
    elif len(C.split()) == 1:
        r = S.add("vex", "", f"{C} e. _V")
    else:
        r = S.add("ovex", "", f"{C} e. _V")
    cache[key] = r
    return r


def memb(S, QT, lem, L, C, cache):
    """Proves ` ( <. L , C >. e. RR <-> Q(L,C) ) ` ."""
    key = ("memb", L, C)
    if key in cache:
        return cache[key]
    a = setex(S, L, cache)
    b = setex(S, C, cache)
    l = S.add(lem, "", f"( ( {L} e. _V /\\ {C} e. _V ) -> ( "
              f"{Mm(QT, L, C)} <-> {R(QT(L, C))} ) )")
    r = S.add("mp2an", f"{a} {b} {l}")
    cache[key] = r
    return r


G1 = ("n e. NN0", "a e. ( STerm ` n )", "b e. ( STerm ` n )")
G3 = ("n e. NN0", "a e. ( SForm ` n )", "b e. ( SForm ` n )")
G4 = ("n e. NN0", "a e. ( SForm ` ( n + 1 ) )")


def assemble(label, text, H, QT, lem, latom, lconst, lbin, lquant):
    """Proves ` ( ( H /\\ A e. ( SForm ` N ) ) -> Q(N,A) ) ` from the case
    lemmas with the shapes ` ( ( H /\\ a e. ST /\\ b e. ST ) -> atoms ) ` ,
    ` ( H -> consts ) ` , ` ( ( H /\\ a e. SF /\\ b e. SF ) -> ( ih -> bins
    ) ) ` and ` ( ( H /\\ n e. NN0 /\\ a e. SF(n+1) ) -> ( ih -> quants ) ) `
    and the membership lemma ` lem ` ."""
    S = Steps()
    cache = {}

    def Q(L, X):
        return R(QT(L, X))

    def mb(L, C):
        return memb(S, QT, lem, L, C, cache)

    def MM(L, X):
        return Mm(QT, L, X)
    N1 = "( n + 1 )"
    # Atoms.
    ctx = (H, G1)
    h = proj(S, ctx, [0], cache)
    sa = proj(S, ctx, [1, 1], cache)
    sb = proj(S, ctx, [1, 2], cache)
    ats = [f"( a {o} b )" for _, o in ATOMS]
    QA = (f"( ( {Q('n', ats[0])} /\\ {Q('n', ats[1])} ) /\\ ( "
          f"{Q('n', ats[2])} /\\ {Q('n', ats[3])} ) )")
    g = S.via("syl3anc", f"{h} {sa} {sb}", latom,
              f"( ( {H} /\\ a e. ( STerm ` n ) /\\ b e. ( STerm ` n ) ) "
              f"-> {QA} )")
    m = [mb("n", C) for C in ats]
    m1 = S.add("anbi12i", f"{m[0]} {m[1]}")
    m2 = S.add("anbi12i", f"{m[2]} {m[3]}")
    mm = S.add("anbi12i", f"{m1} {m2}")
    r = S.add("sylibr", f"{g} {mm}")
    h1 = S.add("ralrimivvva", r)
    # Constants.
    QC = f"( {Q('n', 'T.n')} /\\ {Q('n', 'F.n')} )"
    c = S.add(lconst, "", f"( {H} -> {QC} )")
    c2 = S.add("adantr", c, f"( ( {H} /\\ n e. NN0 ) -> {QC} )")
    mm = S.add("anbi12i", f"{mb('n', 'T.n')} {mb('n', 'F.n')}")
    r = S.add("sylibr", f"{c2} {mm}")
    h2 = S.add("ralrimiva", r)
    # Binary connectives.
    ctx = (H, G3)
    h = proj(S, ctx, [0], cache)
    a = proj(S, ctx, [1, 1], cache)
    b = proj(S, ctx, [1, 2], cache)
    bs = [f"( a {o} b )" for _, o, _ in BINS]
    g = S.via("syl3anc", f"{h} {a} {b}", lbin,
              f"( ( {H} /\\ a e. ( SForm ` n ) /\\ b e. ( SForm ` n ) ) -> "
              f"( ( {Q('n', 'a')} /\\ {Q('n', 'b')} ) -> ( {Q('n', bs[0])} "
              f"/\\ {Q('n', bs[1])} ) ) )")
    b1 = S.add("anbi12i", f"{mb('n', 'a')} {mb('n', 'b')}")
    b2 = S.add("anbi12i", f"{mb('n', bs[0])} {mb('n', bs[1])}")
    bb = S.add("imbi12i", f"{b1} {b2}")
    r = S.add("sylibr", f"{g} {bb}")
    h3 = S.add("ralrimivvva", r)
    # Quantifiers.
    ctx = (H, G4)
    h = proj(S, ctx, [0], cache)
    n = proj(S, ctx, [1, 0], cache)
    a = proj(S, ctx, [1, 1], cache)
    us = [f"( {q} ` a )" for _, q, _, _ in QS]
    g = S.via("syl3anc", f"{h} {n} {a}", lquant,
              f"( ( {H} /\\ n e. NN0 /\\ a e. ( SForm ` {N1} ) ) -> ( "
              f"{Q(N1, 'a')} -> ( {Q('n', us[0])} /\\ {Q('n', us[1])} ) ) )")
    b2 = S.add("anbi12i", f"{mb('n', us[0])} {mb('n', us[1])}")
    bb = S.add("imbi12i", f"{mb(N1, 'a')} {b2}")
    r = S.add("sylibr", f"{g} {bb}")
    h4 = S.add("ralrimivva", r)
    # The induction principle.
    k1 = S.add("jca", f"{h1} {h2}")
    k2 = S.add("jca", f"{h3} {h4}")
    k = S.add("jca", f"{k1} {k2}")
    G = f"A. n e. NN0 A. p e. ( SForm ` n ) {MM('n', 'p')}"
    ind = S.add("sformind", "", (
        f"( ( ( A. n e. NN0 A. a e. ( STerm ` n ) A. b e. ( STerm ` n ) "
        f"( ( {MM('n', ats[0])} /\\ {MM('n', ats[1])} ) /\\ ( "
        f"{MM('n', ats[2])} /\\ {MM('n', ats[3])} ) ) /\\ A. n e. NN0 ( "
        f"{MM('n', 'T.n')} /\\ {MM('n', 'F.n')} ) ) /\\ ( A. n e. NN0 "
        f"A. a e. ( SForm ` n ) A. b e. ( SForm ` n ) ( ( {MM('n', 'a')} "
        f"/\\ {MM('n', 'b')} ) -> ( {MM('n', bs[0])} /\\ {MM('n', bs[1])} "
        f") ) /\\ A. n e. NN0 A. a e. ( SForm ` ( n + 1 ) ) ( "
        f"{MM(N1, 'a')} -> ( {MM('n', us[0])} /\\ {MM('n', us[1])} ) ) ) "
        f") -> {G} )"))
    gall = S.add("syl", f"{k} {ind}")
    # Specialize to N and A.
    P2 = f"( {H} /\\ A e. ( SForm ` N ) )"
    g1 = S.add("adantr", gall, f"( {P2} -> {G} )")
    ap = S.add("simpr", "", f"( {P2} -> A e. ( SForm ` N ) )")
    n1 = S.via("syl", ap, "sfnegdm", "( A e. ( SForm ` N ) -> N e. NN0 )")
    e0 = S.add("id", "", "( n = N -> n = N )")
    e1 = S.add("fveq2d", e0, "( n = N -> ( SForm ` n ) = ( SForm ` N ) )")
    e2 = S.add("opeq1d", e0, "( n = N -> <. n , p >. = <. N , p >. )")
    e3 = S.add("eleq1d", e2, f"( n = N -> ( {MM('n', 'p')} <-> "
               f"{MM('N', 'p')} ) )")
    GN = f"A. p e. ( SForm ` N ) {MM('N', 'p')}"
    e4 = S.add("raleqbidv", f"{e1} {e3}", f"( n = N -> ( A. p e. ( SForm "
               f"` n ) {MM('n', 'p')} <-> {GN} ) )")
    r1 = S.add("rspcv", e4, f"( N e. NN0 -> ( {G} -> {GN} ) )")
    r2 = S.add("sylc", f"{n1} {g1} {r1}")
    o = S.add("opeq2", "", "( p = A -> <. N , p >. = <. N , A >. )")
    q = S.add("eleq1d", o, f"( p = A -> ( {MM('N', 'p')} <-> "
              f"{MM('N', 'A')} ) )")
    r4 = S.add("rspcv", q, f"( A e. ( SForm ` N ) -> ( {GN} -> "
               f"{MM('N', 'A')} ) )")
    r5 = S.add("sylc", f"{ap} {r2} {r4}")
    nv = S.add("elexd", n1)
    av = S.add("elexd", ap)
    l = S.via("syl2anc", f"{nv} {av}", lem,
              f"( ( N e. _V /\\ A e. _V ) -> ( {MM('N', 'A')} <-> "
              f"{Q('N', 'A')} ) )")
    S.add("mpbid", f"{r5} {l}")
    return thm(label, text, f"( {P2} -> {Q('N', 'A')} )", S.steps)


# 1. The free shift.  The property: for all bound assignments ` u ` , free
# assignments ` t ` and values ` v ` , extending the free assignment by ` v `
# satisfies the shifted code exactly when ` t ` satisfies the code.

def Q1T(L, X, vs=("u", "t", "v")):
    u, t, v = vs
    return ("ral", u, M, ("ral", t, M, ("ral", v, BW, (
        "bi", ("br", u, SATT(("fv", "FSh", X)), ("ov", v, "Consn", t)),
        ("br", u, SATT(X), t)))))


def Q1(L, X):
    return R(Q1T(L, X))


F1 = ("c", "d", "g")


def sh_open(base):
    """Contexts for ` u ` , ` t ` , ` v ` with the extended assignment."""
    c, _ = intro(base, Q1T("N", "A"), 3)
    c.thm("vt", "consncl", ["vm", "tm"], f"( ( v e. {BW} /\\ {MB('t')} ) -> "
          f"{MB('( v Consn t )')} )", MB("( v Consn t )"))
    c.pair("ut", "um", "tm")
    c.pair("uvt", "um", "vt")
    return c


def sh_atom():
    S = Steps()
    P = f"( W e. V /\\ {ST('A')} /\\ {ST('C')} )"
    base = Ctx(S, P)
    base.add("w", "simp1", "", "W e. V")
    base.add("sA", "simp2", "", ST("A"))
    base.add("sC", "simp3", "", ST("C"))
    for X in "AC":
        tnn0(base, "s" + X, X, "N", X + "0")
        base.thm("h" + X, "stermoptshcl", ["s" + X], f"( {ST(X)} -> "
                 f"{ST(f'( TSh ` {X} )')} )", ST(f"( TSh ` {X} )"))
        tnn0(base, "h" + X, f"( TSh ` {X} )", "N", "h0" + X)
    base.pair("AC", "A0", "C0")
    base.pair("hAC", "h0A", "h0C")
    c = sh_open(base)
    VT = "( v Consn t )"
    tv = {}
    for X in "AC":
        c.pair("vs" + X, "vm", "s" + X)
        tv[X] = c.thm("tv" + X, "tvalnsshconsn", ["w", "ut", "vs" + X],
                      f"( ( W e. V /\\ ( {MB('u')} /\\ {MB('t')} ) /\\ ( "
                      f"v e. {BW} /\\ {ST(X)} ) ) -> "
                      f"{TV('u', f'( TSh ` {X} )', VT)} = {TV('u', X, 't')} )",
                      f"{TV('u', f'( TSh ` {X} )', VT)} = {TV('u', X, 't')}")
    res = []
    for k, op in ATOMS:
        X = f"( A {op} C )"
        Y = f"( ( TSh ` A ) {op} ( TSh ` C ) )"
        eqn = base.thm("e" + k, f"fsh{k}", ["AC", "hAC"],
                       f"( ( ( A e. NN0 /\\ C e. NN0 ) /\\ ( ( TSh ` A ) e. "
                       f"NN0 /\\ ( TSh ` C ) e. NN0 ) ) -> ( FSh ` {X} ) = "
                       f"{Y} )", f"( FSh ` {X} ) = {Y}")
        l1 = rewsat(c, c.get("e" + k), "u", f"( FSh ` {X} )", Y, VT)
        e = S.via("syl3anc", c.g("w", "h0A", "h0C"), f"satn{k}b",
                  satb(k, op, "u", VT, "( TSh ` A )", "( TSh ` C )"))
        X0 = (TV("u", "( TSh ` A )", VT), TV("u", "( TSh ` C )", VT))
        X1 = (TV("u", "A", "t"), TV("u", "C", "t"))
        l2 = drop(c, e, "uvt", XATOM(k, *X0))
        mid = atomrel(c, k, tv["A"], tv["C"], X0, X1)
        e = S.via("syl3anc", c.g("w", "A0", "C0"), f"satn{k}b",
                  satb(k, op, "u", "t", "A", "C"))
        rr = drop(c, e, "ut", XATOM(k, *X1))
        res.append(close(S, chain(S, l1, l2, mid, rr), 3))
    conj4(S, res)
    Xs = [Q1("N", f"( A {op} C )") for _, op in ATOMS]
    return thm("satnsshatom", "The free shift of an atom is satisfied with "
               "an extended free assignment exactly when the atom is "
               "satisfied, by ~ tvalnsshconsn .  Lemma for ~ satnsshind .",
               f"( {P} -> ( ( {Xs[0]} /\\ {Xs[1]} ) /\\ ( {Xs[2]} /\\ "
               f"{Xs[3]} ) ) )", S.steps)


def sh_const():
    S = Steps()
    P = "W e. V"
    base = Ctx(S, P)
    base.add("w", "id", "", "W e. V")
    c = sh_open(base)
    VT = "( v Consn t )"
    res = []
    for C, ref in (("T.n", "fshtop"), ("F.n", "fshbot")):
        e = S.add(ref, "")
        f1 = S.add("fveq2i", e, f"{SAT(f'( FSh ` {C} )')} = {SAT(C)}")
        f2 = S.add("breqi", f1, f"( u {SAT(f'( FSh ` {C} )')} {VT} <-> "
                   f"u {SAT(C)} {VT} )")
        f3 = S.add("a1i", f2, f"( {c.s} -> ( u {SAT(f'( FSh ` {C} )')} "
                   f"{VT} <-> u {SAT(C)} {VT} ) )")
        if C == "T.n":
            sides = []
            for f, mk in ((VT, "uvt"), ("t", "ut")):
                e = S.via("syl", c.get("w"), "satntopb", f"( W e. V -> ( u "
                          f"{SAT(C)} {f} <-> ( {MB('u')} /\\ {MB(f)} ) ) )")
                sides.append(S.add("mpbird", f"{c.get(mk)} {e}"))
            x = S.add("2thd", " ".join(sides))
        else:
            sides = [S.via("syl", c.get("w"), "satnbotb", f"( W e. V -> -. "
                           f"u {SAT(C)} {f} )") for f in (VT, "t")]
            x = S.add("2falsed", " ".join(sides))
        res.append(close(S, S.add("bitrd", f"{f3} {x}"), 3))
    S.add("jca", " ".join(res))
    return thm("satnsshconst", "The free shift of true and false is "
               "satisfied with an extended free assignment exactly when the "
               "constant is satisfied.  Lemma for ~ satnsshind .",
               f"( {P} -> ( {Q1('N', 'T.n')} /\\ {Q1('N', 'F.n')} ) )",
               S.steps)


def ihren(S, QT, L, X, fresh):
    """Proves ` ( Q(L,X) <-> QR ) ` with fresh bound variables; returns the
    renamed tree and the step."""
    return rename(S, QT(L, X), list(fresh))


def sh_bin():
    S = Steps()
    P = f"( W e. V /\\ {SF('A')} /\\ {SF('C')} )"
    rA, hA = ihren(S, Q1T, "N", "A", F1)
    rC, hC = ihren(S, Q1T, "N", "C", F1)
    IH = f"( {Q1('N', 'A')} /\\ {Q1('N', 'C')} )"
    IHR = f"( {R(rA)} /\\ {R(rC)} )"
    base = Ctx(S, f"( {P} /\\ {IHR} )")
    base.add("P", "simpl", "", P)
    base.add("w", "simp1d", base.get("P"), "W e. V")
    base.add("fA", "simp2d", base.get("P"), SF("A"))
    base.add("fC", "simp3d", base.get("P"), SF("C"))
    base.add("ih", "simpr", "", IHR)
    base.add("ihA", "simpld", base.get("ih"), R(rA))
    base.add("ihC", "simprd", base.get("ih"), R(rC))
    for X in "AC":
        nn0of(base, "f" + X, X, "N", X + "0")
        base.thm("h" + X, "sformopshcl", ["f" + X], f"( {SF(X)} -> "
                 f"{SF(f'( FSh ` {X} )')} )", SF(f"( FSh ` {X} )"))
        nn0of(base, "h" + X, f"( FSh ` {X} )", "N", "h0" + X)
    base.pair("AC", "A0", "C0")
    base.pair("hAC", "h0A", "h0C")
    c, _ = intro(base, Q1T("N", "A"), 3)
    c.thm("vt", "consncl", ["vm", "tm"], f"( ( v e. {BW} /\\ {MB('t')} ) -> "
          f"{MB('( v Consn t )')} )", MB("( v Consn t )"))
    VT = "( v Consn t )"
    ih = {}
    for X, r in (("A", rA), ("C", rC)):
        ih[X], _ = inst(c, c.get("ih" + X), r, [
            ("u", c.get("um")), ("t", c.get("tm")), ("v", c.get("vm"))])
    res = []
    for k, op, ref in BINS:
        X = f"( A {op} C )"
        Y = f"( ( FSh ` A ) {op} ( FSh ` C ) )"
        base.thm("e" + k, f"fsh{k}", ["AC", "hAC"],
                 f"( ( ( A e. NN0 /\\ C e. NN0 ) /\\ ( ( FSh ` A ) e. "
                 f"NN0 /\\ ( FSh ` C ) e. NN0 ) ) -> ( FSh ` {X} ) = "
                 f"{Y} )", f"( FSh ` {X} ) = {Y}")
        l1 = rewsat(c, c.get("e" + k), "u", f"( FSh ` {X} )", Y, VT)
        l2 = S.via("syl3anc", c.g("w", "h0A", "h0C"), f"satn{k}b",
                   satb(k, op, "u", VT, "( FSh ` A )", "( FSh ` C )"))
        mid = S.add(ref, f"{ih['A']} {ih['C']}")
        rr = S.via("syl3anc", c.g("w", "A0", "C0"), f"satn{k}b",
                   satb(k, op, "u", "t", "A", "C"))
        res.append(close(S, chain(S, l1, l2, mid, rr), 3))
    fin = S.add("ex", S.add("jca", " ".join(res)))
    Xs = [Q1("N", f"( A {op} C )") for _, op, _ in BINS]
    CON = f"( {Xs[0]} /\\ {Xs[1]} )"
    bb = S.add("imbi1i", S.add("anbi12i", f"{hA} {hC}"),
               f"( ( {IH} -> {CON} ) <-> ( {IHR} -> {CON} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm("satnsshbin", "The free shift of a conjunction or a "
               "disjunction is satisfied with an extended free assignment "
               "exactly when the original is, if this holds for the parts.  "
               "Lemma for ~ satnsshind .",
               f"( {P} -> ( {IH} -> {CON} ) )", S.steps)


def sh_quant():
    S = Steps()
    N1 = "( N + 1 )"
    P = f"( W e. V /\\ N e. NN0 /\\ {SF('A', N1)} )"
    rA, hA = ihren(S, Q1T, N1, "A", F1)
    IH = Q1(N1, "A")
    base = Ctx(S, f"( {P} /\\ {R(rA)} )")
    base.add("P", "simpl", "", P)
    base.add("w", "simp1d", base.get("P"), "W e. V")
    base.add("fA", "simp3d", base.get("P"), SF("A", N1))
    base.add("ihA", "simpr", "", R(rA))
    nn0of(base, "fA", "A", N1, "A0")
    base.thm("hA", "sformopshcl", ["fA"], f"( {SF('A', N1)} -> "
             f"{SF('( FSh ` A )', N1)} )", SF("( FSh ` A )", N1))
    nn0of(base, "hA", "( FSh ` A )", N1, "h0A")
    c, _ = intro(base, Q1T("N", "A"), 3)
    c.thm("vt", "consncl", ["vm", "tm"], f"( ( v e. {BW} /\\ {MB('t')} ) -> "
          f"{MB('( v Consn t )')} )", MB("( v Consn t )"))
    c.pair("ut", "um", "tm")
    c.pair("uvt", "um", "vt")
    VT = "( v Consn t )"
    ca = c.ext(f"a e. {BW}", "a")
    ca.thm("au", "consncl", ["a", "um"], f"( ( a e. {BW} /\\ {MB('u')} ) -> "
           f"{MB('( a Consn u )')} )", MB("( a Consn u )"))
    ih, _ = inst(ca, ca.get("ihA"), rA, [
        ("( a Consn u )", ca.get("au")), ("t", ca.get("tm")),
        ("v", ca.get("vm"))])
    res = []
    for k, q, ref, _ in QS:
        X = f"( {q} ` A )"
        Y = f"( {q} ` ( FSh ` A ) )"
        base.thm("e" + k, f"fsh{k}", ["A0", "h0A"],
                 f"( ( A e. NN0 /\\ ( FSh ` A ) e. NN0 ) -> ( FSh ` {X} ) = "
                 f"{Y} )", f"( FSh ` {X} ) = {Y}")
        l1 = rewsat(c, c.get("e" + k), "u", f"( FSh ` {X} )", Y, VT)
        body, st = satq(k, q, "u", VT, "( FSh ` A )")
        e = S.via("syl2anc", c.g("w", "h0A"), f"satn{k}b", st)
        l2 = drop(c, e, "uvt", body)
        mid = S.add(ref, ih)
        body, st = satq(k, q, "u", "t", "A")
        e = S.via("syl2anc", c.g("w", "A0"), f"satn{k}b", st)
        rr = drop(c, e, "ut", body)
        res.append(close(S, chain(S, l1, l2, mid, rr), 3))
    fin = S.add("ex", S.add("jca", " ".join(res)))
    Xs = [Q1("N", f"( {q} ` A )") for _, q, _, _ in QS]
    CON = f"( {Xs[0]} /\\ {Xs[1]} )"
    bb = S.add("imbi1i", hA, f"( ( {IH} -> {CON} ) <-> ( {R(rA)} -> "
               f"{CON} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm("satnsshquant", "The free shift of a quantification is "
               "satisfied with an extended free assignment exactly when the "
               "original is, if this holds for the body.  Lemma for "
               "~ satnsshind .", f"( {P} -> ( {IH} -> {CON} ) )", S.steps)


def sh_final():
    S = Steps()
    H = f"( ( {MB('B')} /\\ {MB('F')} ) /\\ X e. {BW} )"
    P = f"( W e. V /\\ {SF('A')} /\\ {H} )"
    c = Ctx(S, P)
    c.add("w", "simp1", "", "W e. V")
    c.add("a", "simp2", "", SF("A"))
    c.add("h", "simp3", "", H)
    c.add("bf", "simpld", c.get("h"), f"( {MB('B')} /\\ {MB('F')} )")
    c.add("x", "simprd", c.get("h"), f"X e. {BW}")
    c.add("b", "simpld", c.get("bf"), MB("B"))
    c.add("f", "simprd", c.get("bf"), MB("F"))
    q = c.thm("q", "satnsshind", ["w", "a"], f"( ( W e. V /\\ {SF('A')} ) "
              f"-> {Q1('N', 'A')} )", Q1("N", "A"))
    inst(c, q, Q1T("N", "A"), [("B", c.get("b")), ("F", c.get("f")),
                               ("X", c.get("x"))])
    return thm("satnssh", "Satisfaction of the free shift ~ df-fsh of a "
               "semiformula with the free assignment extended by ` X ` with "
               "~ df-consn is satisfaction of the semiformula: the shift "
               "makes room for a new free variable 0.  This is the "
               "semantic counterpart of the shift of formulas in the "
               "universal rule of the sequent calculus ~ df-lkn .",
               f"( {P} -> ( B {SAT('( FSh ` A )')} ( X Consn F ) <-> B "
               f"{SAT('A')} F ) )", S.steps, infra=False)


# 2. Substitution.  The property at level ` L ` : for every index ` i ` , term
# ` u ` of level ` L ` and assignments ` v ` , ` t ` , the substituted code
# is satisfied exactly when the code is satisfied with the bound assignment
# updated at ` i ` by the value of ` u ` .

def UPDT(v, i, u, t):
    return ("mpt", "k", "NN0", ("if", ("eq", "k", i), TVT(v, u, t),
                                ("fv", v, "k")))


def UPD(v="v", i="i", u="u", t="t"):
    return R(UPDT(v, i, u, t))


def Q2T(L, X, vs=("i", "u", "v", "t")):
    i, u, v, t = vs
    return ("ral", i, "NN0", ("ral", u, ("fv", "STerm", L), (
        "ral", v, M, ("ral", t, M, (
            "bi", ("br", v, SATT(("ov", i, ("fv", "FSubst", X), u)), t),
            ("br", UPDT(v, i, u, t), SATT(X), t))))))


def Q2(L, X):
    return R(Q2T(L, X))


F2 = ("c", "d", "g", "h")
SR = "W e. SRing"


def sb_open(base, L="N"):
    """Contexts for ` i ` , ` u ` , ` v ` , ` t ` with the updated
    assignment and its membership."""
    c, _ = intro(base, Q2T(L, "A"), 4)
    tnn0(c, "um", "u", L, "un")
    c.pair("vt", "vm", "tm")
    c.pair("iu", "im", "un")
    c.thm("tvb", "tvalncl", ["w", "vt", "um"], f"( ( {SR} /\\ ( {MB('v')} "
          f"/\\ {MB('t')} ) /\\ {ST('u', L)} ) -> {TV('v', 'u', 't')} e. "
          f"{BW} )", f"{TV('v', 'u', 't')} e. {BW}")
    c.thm("upd", "tvalnsupdcl", ["vm", "tvb"], f"( ( {MB('v')} /\\ "
          f"{TV('v', 'u', 't')} e. {BW} ) -> {MB(UPD())} )", MB(UPD()))
    c.pair("updt", "upd", "tm")
    return c


def sb_upd():
    S = Steps()
    UB = f"( {MB('B')} /\\ {MB('F')} )"
    P = (f"( ( {SR} /\\ X e. {BW} ) /\\ {UB} /\\ ( K e. NN0 /\\ "
         f"{ST('U')} ) )")
    c = Ctx(S, P)
    c.add("wx", "simp1", "", f"( {SR} /\\ X e. {BW} )")
    c.add("w", "simpld", c.get("wx"), SR)
    c.add("x", "simprd", c.get("wx"), f"X e. {BW}")
    c.add("bf", "simp2", "", UB)
    c.add("b", "simpld", c.get("bf"), MB("B"))
    c.add("ku", "simp3", "", f"( K e. NN0 /\\ {ST('U')} )")
    c.add("k", "simpld", c.get("ku"), "K e. NN0")
    c.add("u", "simprd", c.get("ku"), ST("U"))
    c.pair("xu", "x", "u")
    XB = "( X Consn B )"
    Y = TV("B", "U", "F")
    Y1 = TV(XB, "( TBSh ` U )", "F")
    e = c.thm("e", "tvalnsbsh", ["w", "bf", "xu"], f"( ( {SR} /\\ {UB} /\\ "
              f"( X e. {BW} /\\ {ST('U')} ) ) -> {Y} = {Y1} )", f"{Y} = {Y1}")
    e1 = S.add("eqcomd", e)
    K1 = "( K + 1 )"
    e2 = S.add("ifeq1d", e1, f"( {P} -> if ( k = {K1} , {Y1} , ( {XB} ` k ) "
               f") = if ( k = {K1} , {Y} , ( {XB} ` k ) ) )")
    L = f"( k e. NN0 |-> if ( k = {K1} , {Y1} , ( {XB} ` k ) ) )"
    Mid = f"( k e. NN0 |-> if ( k = {K1} , {Y} , ( {XB} ` k ) ) )"
    e3 = S.add("mpteq2dv", e2, f"( {P} -> {L} = {Mid} )")
    c.thm("y", "tvalncl", ["w", "bf", "u"], f"( ( {SR} /\\ {UB} /\\ "
          f"{ST('U')} ) -> {Y} e. {BW} )", f"{Y} e. {BW}")
    c.pair("xy", "x", "y")
    c.pair("bk", "b", "k")
    RU = f"( X Consn {UPD('B', 'K', 'U', 'F')} )"
    e4 = c.thm("e4", "tvalnsupdconsn", ["xy", "bk"], f"( ( ( X e. {BW} /\\ "
               f"{Y} e. {BW} ) /\\ ( {MB('B')} /\\ K e. NN0 ) ) -> {RU} = "
               f"{Mid} )", f"{RU} = {Mid}")
    S.add("eqtr4d", f"{e3} {e4}")
    return thm("satnssbupd", "Updating the bound assignment at ` ( K + 1 ) ` "
               "by the value of the shifted term ` ( TBSh `` U ) ` in the "
               "extended assignment is extending the assignment updated at "
               "` K ` by the value of ` U ` , by ~ tvalnsbsh and "
               "~ tvalnsupdconsn .  Lemma for ~ satnssbquant .",
               f"( {P} -> {L} = {RU} )", S.steps)


def sb_atom():
    S = Steps()
    P = f"( {SR} /\\ {ST('A')} /\\ {ST('C')} )"
    base = Ctx(S, P)
    base.add("w", "simp1", "", SR)
    base.add("sA", "simp2", "", ST("A"))
    base.add("sC", "simp3", "", ST("C"))
    for X in "AC":
        tnn0(base, "s" + X, X, "N", X + "0")
    base.pair("AC", "A0", "C0")
    c = sb_open(base)
    T = {}
    for X in "AC":
        T[X] = f"( ( i TSubst u ) ` {X} )"
        c.thm("t" + X, "tvalnssubstnn0", ["im", "un", "s" + X],
              f"( ( i e. NN0 /\\ u e. NN0 /\\ {ST(X)} ) -> {T[X]} e. NN0 )",
              f"{T[X]} e. NN0")
    c.pair("tAC", "tA", "tC")
    c.pair("ub", "un", "tvb")
    tv = {}
    for X in "AC":
        c.trip("h" + X, "im", "ub", "s" + X)
        tv[X] = c.thm("tv" + X, "tvalnssubst", ["w", "vt", "h" + X],
                      f"( ( {SR} /\\ ( {MB('v')} /\\ {MB('t')} ) /\\ ( i e. "
                      f"NN0 /\\ ( u e. NN0 /\\ {TV('v', 'u', 't')} e. {BW} ) "
                      f"/\\ {ST(X)} ) ) -> {TV('v', T[X], 't')} = "
                      f"{TV(UPD(), X, 't')} )",
                      f"{TV('v', T[X], 't')} = {TV(UPD(), X, 't')}")
    res = []
    for k, op in ATOMS:
        X = f"( A {op} C )"
        Y = f"( {T['A']} {op} {T['C']} )"
        LX = f"( i ( FSubst ` {X} ) u )"
        c.thm("e" + k, f"fsubst{k}", ["iu", "AC", "tAC"],
              f"( ( ( i e. NN0 /\\ u e. NN0 ) /\\ ( A e. NN0 /\\ C e. NN0 ) "
              f"/\\ ( {T['A']} e. NN0 /\\ {T['C']} e. NN0 ) ) -> {LX} = {Y} )",
              f"{LX} = {Y}")
        l1 = rewsat(c, c.get("e" + k), "v", LX, Y, "t")
        e = S.via("syl3anc", c.g("w", "tA", "tC"), f"satn{k}b",
                  satb(k, op, "v", "t", T["A"], T["C"], "SRing"))
        X0 = (TV("v", T["A"], "t"), TV("v", T["C"], "t"))
        X1 = (TV(UPD(), "A", "t"), TV(UPD(), "C", "t"))
        l2 = drop(c, e, "vt", XATOM(k, *X0))
        mid = atomrel(c, k, tv["A"], tv["C"], X0, X1)
        e = S.via("syl3anc", c.g("w", "A0", "C0"), f"satn{k}b",
                  satb(k, op, UPD(), "t", "A", "C", "SRing"))
        rr = drop(c, e, "updt", XATOM(k, *X1))
        res.append(close(S, chain(S, l1, l2, mid, rr), 4))
    conj4(S, res)
    Xs = [Q2("N", f"( A {op} C )") for _, op in ATOMS]
    return thm("satnssbatom", "Satisfaction of the substitution in an atom "
               "is satisfaction of the atom with the updated bound "
               "assignment, by ~ tvalnssubst .  Lemma for ~ satnssbind .",
               f"( {P} -> ( ( {Xs[0]} /\\ {Xs[1]} ) /\\ ( {Xs[2]} /\\ "
               f"{Xs[3]} ) ) )", S.steps)


def sb_const():
    S = Steps()
    base = Ctx(S, SR)
    base.add("w", "id", "", SR)
    c = sb_open(base)
    res = []
    for C, ref in (("T.n", "fsubsttop"), ("F.n", "fsubstbot")):
        LX = f"( i ( FSubst ` {C} ) u )"
        c.thm("e" + C, ref, ["iu"], f"( ( i e. NN0 /\\ u e. NN0 ) -> {LX} = "
              f"{C} )", f"{LX} = {C}")
        l1 = rewsat(c, c.get("e" + C), "v", LX, C, "t")
        if C == "T.n":
            sides = []
            for b, mk in (("v", "vt"), (UPD(), "updt")):
                e = S.via("syl", c.get("w"), "satntopb", f"( {SR} -> ( {b} "
                          f"{SAT(C)} t <-> ( {MB(b)} /\\ {MB('t')} ) ) )")
                sides.append(S.add("mpbird", f"{c.get(mk)} {e}"))
            x = S.add("2thd", " ".join(sides))
        else:
            sides = [S.via("syl", c.get("w"), "satnbotb", f"( {SR} -> -. "
                           f"{b} {SAT(C)} t )") for b in ("v", UPD())]
            x = S.add("2falsed", " ".join(sides))
        res.append(close(S, S.add("bitrd", f"{l1} {x}"), 4))
    S.add("jca", " ".join(res))
    return thm("satnssbconst", "Substitution in true and false does not "
               "change them, and their satisfaction does not depend on the "
               "assignments.  Lemma for ~ satnssbind .",
               f"( {SR} -> ( {Q2('N', 'T.n')} /\\ {Q2('N', 'F.n')} ) )",
               S.steps)


def sb_bin():
    S = Steps()
    P = f"( {SR} /\\ {SF('A')} /\\ {SF('C')} )"
    rA, hA = ihren(S, Q2T, "N", "A", F2)
    rC, hC = ihren(S, Q2T, "N", "C", F2)
    IH = f"( {Q2('N', 'A')} /\\ {Q2('N', 'C')} )"
    IHR = f"( {R(rA)} /\\ {R(rC)} )"
    base = Ctx(S, f"( {P} /\\ {IHR} )")
    base.add("P", "simpl", "", P)
    base.add("w", "simp1d", base.get("P"), SR)
    base.add("fA", "simp2d", base.get("P"), SF("A"))
    base.add("fC", "simp3d", base.get("P"), SF("C"))
    base.add("ih", "simpr", "", IHR)
    base.add("ihA", "simpld", base.get("ih"), R(rA))
    base.add("ihC", "simprd", base.get("ih"), R(rC))
    for X in "AC":
        nn0of(base, "f" + X, X, "N", X + "0")
    base.pair("AC", "A0", "C0")
    c = sb_open(base)
    T = {}
    for X in "AC":
        T[X] = f"( i ( FSubst ` {X} ) u )"
        c.thm("t" + X, "sformopsubstcl", ["f" + X, "um", "im"],
              f"( ( {SF(X)} /\\ {ST('u')} /\\ i e. NN0 ) -> {SF(T[X])} )",
              SF(T[X]))
        nn0of(c, "t" + X, T[X], "N", "t0" + X)
    c.pair("tAC", "t0A", "t0C")
    ih = {}
    for X, r in (("A", rA), ("C", rC)):
        ih[X], _ = inst(c, c.get("ih" + X), r, [
            ("i", c.get("im")), ("u", c.get("um")), ("v", c.get("vm")),
            ("t", c.get("tm"))])
    res = []
    for k, op, ref in BINS:
        X = f"( A {op} C )"
        Y = f"( {T['A']} {op} {T['C']} )"
        LX = f"( i ( FSubst ` {X} ) u )"
        c.thm("e" + k, f"fsubst{k}", ["iu", "AC", "tAC"],
              f"( ( ( i e. NN0 /\\ u e. NN0 ) /\\ ( A e. NN0 /\\ C e. NN0 ) "
              f"/\\ ( {T['A']} e. NN0 /\\ {T['C']} e. NN0 ) ) -> {LX} = {Y} )",
              f"{LX} = {Y}")
        l1 = rewsat(c, c.get("e" + k), "v", LX, Y, "t")
        l2 = S.via("syl3anc", c.g("w", "t0A", "t0C"), f"satn{k}b",
                   satb(k, op, "v", "t", T["A"], T["C"], "SRing"))
        mid = S.add(ref, f"{ih['A']} {ih['C']}")
        rr = S.via("syl3anc", c.g("w", "A0", "C0"), f"satn{k}b",
                   satb(k, op, UPD(), "t", "A", "C", "SRing"))
        res.append(close(S, chain(S, l1, l2, mid, rr), 4))
    fin = S.add("ex", S.add("jca", " ".join(res)))
    Xs = [Q2("N", f"( A {op} C )") for _, op, _ in BINS]
    CON = f"( {Xs[0]} /\\ {Xs[1]} )"
    bb = S.add("imbi1i", S.add("anbi12i", f"{hA} {hC}"),
               f"( ( {IH} -> {CON} ) <-> ( {IHR} -> {CON} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm("satnssbbin", "Satisfaction of the substitution in a "
               "conjunction or a disjunction is satisfaction with the "
               "updated bound assignment if this holds for the parts.  "
               "Lemma for ~ satnssbind .",
               f"( {P} -> ( {IH} -> {CON} ) )", S.steps)


def sb_quant():
    S = Steps()
    N1 = "( N + 1 )"
    P = f"( {SR} /\\ N e. NN0 /\\ {SF('A', N1)} )"
    rA, hA = ihren(S, Q2T, N1, "A", F2)
    IH = Q2(N1, "A")
    base = Ctx(S, f"( {P} /\\ {R(rA)} )")
    base.add("P", "simpl", "", P)
    base.add("w", "simp1d", base.get("P"), SR)
    base.add("fA", "simp3d", base.get("P"), SF("A", N1))
    base.add("ihA", "simpr", "", R(rA))
    nn0of(base, "fA", "A", N1, "A0")
    c = sb_open(base)
    I1, BU = "( i + 1 )", "( TBSh ` u )"
    Y = f"( {I1} ( FSubst ` A ) {BU} )"
    c.thm("i1", "peano2nn0", ["im"], f"( i e. NN0 -> {I1} e. NN0 )",
          f"{I1} e. NN0")
    c.thm("bu", "stermoptbshcl", ["um"], f"( {ST('u')} -> {ST(BU, N1)} )",
          ST(BU, N1))
    c.thm("y", "sformopsubstcl", ["fA", "bu", "i1"], f"( ( {SF('A', N1)} /\\ "
          f"{ST(BU, N1)} /\\ {I1} e. NN0 ) -> {SF(Y, N1)} )", SF(Y, N1))
    nn0of(c, "y", Y, N1, "y0")
    ca = c.ext(f"a e. {BW}", "a")
    AV = "( a Consn v )"
    ca.thm("av", "consncl", ["a", "vm"], f"( ( a e. {BW} /\\ {MB('v')} ) -> "
           f"{MB(AV)} )", MB(AV))
    ih, t = inst(ca, ca.get("ihA"), rA, [
        (I1, ca.get("i1")), (BU, ca.get("bu")), (AV, ca.get("av")),
        ("t", ca.get("tm"))])
    U1 = R(UPDT(AV, I1, BU, "t"))
    RU = f"( a Consn {UPD()} )"
    ca.pair("wa", "w", "a")
    ca.pair("iu2", "im", "um")
    ue = ca.thm("ue", "satnssbupd", ["wa", "vt", "iu2"],
                f"( ( ( {SR} /\\ a e. {BW} ) /\\ ( {MB('v')} /\\ {MB('t')} ) "
                f"/\\ ( i e. NN0 /\\ {ST('u')} ) ) -> {U1} = {RU} )",
                f"{U1} = {RU}")
    e2 = S.add("breq1d", ue, f"( {ca.s} -> ( {U1} {SAT('A')} t <-> {RU} "
               f"{SAT('A')} t ) )")
    mida = S.add("bitrd", f"{ih} {e2}")
    res = []
    for k, q, ref, _ in QS:
        X = f"( {q} ` A )"
        LX = f"( i ( FSubst ` {X} ) u )"
        QY = f"( {q} ` {Y} )"
        c.thm("e" + k, f"fsubst{k}", ["iu", "A0", "y0"],
              f"( ( ( i e. NN0 /\\ u e. NN0 ) /\\ A e. NN0 /\\ {Y} e. NN0 ) "
              f"-> {LX} = {QY} )", f"{LX} = {QY}")
        l1 = rewsat(c, c.get("e" + k), "v", LX, QY, "t")
        body, st = satq(k, q, "v", "t", Y, "SRing")
        e = S.via("syl2anc", c.g("w", "y0"), f"satn{k}b", st)
        l2 = drop(c, e, "vt", body)
        mid = S.add(ref, mida)
        body, st = satq(k, q, UPD(), "t", "A", "SRing")
        e = S.via("syl2anc", c.g("w", "A0"), f"satn{k}b", st)
        rr = drop(c, e, "updt", body)
        res.append(close(S, chain(S, l1, l2, mid, rr), 4))
    fin = S.add("ex", S.add("jca", " ".join(res)))
    Xs = [Q2("N", f"( {q} ` A )") for _, q, _, _ in QS]
    CON = f"( {Xs[0]} /\\ {Xs[1]} )"
    bb = S.add("imbi1i", hA, f"( ( {IH} -> {CON} ) <-> ( {R(rA)} -> "
               f"{CON} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm("satnssbquant", "Satisfaction of the substitution in a "
               "quantification is satisfaction with the updated bound "
               "assignment if this holds for the body at the next level, "
               "with the shifted term ~ df-tbsh and the next index, by "
               "~ satnssbupd .  Lemma for ~ satnssbind .",
               f"( {P} -> ( {IH} -> {CON} ) )", S.steps)


def sb_final():
    S = Steps()
    H = f"( ( K e. NN0 /\\ {ST('U')} ) /\\ ( {MB('B')} /\\ {MB('F')} ) )"
    P = f"( {SR} /\\ {SF('A')} /\\ {H} )"
    c = Ctx(S, P)
    c.add("w", "simp1", "", SR)
    c.add("a", "simp2", "", SF("A"))
    c.add("h", "simp3", "", H)
    c.add("ku", "simpld", c.get("h"), f"( K e. NN0 /\\ {ST('U')} )")
    c.add("bf", "simprd", c.get("h"), f"( {MB('B')} /\\ {MB('F')} )")
    c.add("k", "simpld", c.get("ku"), "K e. NN0")
    c.add("u", "simprd", c.get("ku"), ST("U"))
    c.add("b", "simpld", c.get("bf"), MB("B"))
    c.add("f", "simprd", c.get("bf"), MB("F"))
    q = c.thm("q", "satnssbind", ["w", "a"], f"( ( {SR} /\\ {SF('A')} ) "
              f"-> {Q2('N', 'A')} )", Q2("N", "A"))
    inst(c, q, Q2T("N", "A"), [("K", c.get("k")), ("U", c.get("u")),
                               ("B", c.get("b")), ("F", c.get("f"))])
    return thm("satnssubst", "Substitution lemma for semiformulas: the "
               "substitution ~ df-fsubst of a term ` U ` of the same level "
               "for the bound index ` K ` is satisfied exactly when the "
               "semiformula is satisfied with the bound assignment updated "
               "at ` K ` by the value of ` U ` .",
               f"( {P} -> ( B {SAT('( K ( FSubst ` A ) U )')} F <-> "
               f"{UPD('B', 'K', 'U', 'F')} {SAT('A')} F ) )", S.steps,
               infra=False)


def sb_zero():
    S = Steps()
    H = f"( {ST('U', '0')} /\\ ( {MB('B')} /\\ {MB('F')} ) )"
    P = f"( {SR} /\\ {SF('A', '1')} /\\ {H} )"
    c = Ctx(S, P)
    c.add("w", "simp1", "", SR)
    c.add("a", "simp2", "", SF("A", "1"))
    c.add("h", "simp3", "", H)
    c.add("u", "simpld", c.get("h"), ST("U", "0"))
    c.add("bf", "simprd", c.get("h"), f"( {MB('B')} /\\ {MB('F')} )")
    c.add("b", "simpld", c.get("bf"), MB("B"))
    c.add("f", "simprd", c.get("bf"), MB("F"))
    one = S.add("mpbi", S.add("1nn0", "") + " " + S.add(
        "elnn0uz", "", "( 1 e. NN0 <-> 1 e. ( ZZ>= ` 0 ) )"))
    ss = S.add("mp2an", S.add("0nn0", "") + " " + one + " " + S.add(
        "stermmono", "", "( ( 0 e. NN0 /\\ 1 e. ( ZZ>= ` 0 ) ) -> ( STerm "
        "` 0 ) C_ ( STerm ` 1 ) )"))
    c.add("u1", "sseldd", S.add("a1i", ss, f"( {P} -> ( STerm ` 0 ) C_ "
                                f"( STerm ` 1 ) )") + " " + c.get("u"),
          ST("U", "1"))
    c.add("z", "a1i", S.add("0nn0", ""), "0 e. NN0")
    c.pair("zu", "z", "u1")
    c.pair("hh", "zu", "bf")
    U0 = UPD("B", "0", "U", "F")
    Y = TV("B", "U", "F")
    s = c.thm("s", "satnssubst", ["w", "a", "hh"], f"( ( {SR} /\\ "
              f"{SF('A', '1')} /\\ ( ( 0 e. NN0 /\\ {ST('U', '1')} ) /\\ ( "
              f"{MB('B')} /\\ {MB('F')} ) ) ) -> ( B "
              f"{SAT('( 0 ( FSubst ` A ) U )')} F <-> {U0} {SAT('A')} F ) )",
              f"( B {SAT('( 0 ( FSubst ` A ) U )')} F <-> {U0} {SAT('A')} "
              "F )")
    c.thm("y", "tvalncl", ["w", "bf", "u"], f"( ( {SR} /\\ ( {MB('B')} /\\ "
          f"{MB('F')} ) /\\ {ST('U', '0')} ) -> {Y} e. {BW} )", f"{Y} e. {BW}")
    c.thm("u0", "tvalnsupdcl", ["b", "y"], f"( ( {MB('B')} /\\ {Y} e. {BW} ) "
          f"-> {MB(U0)} )", MB(U0))
    YB = f"( {Y} Consn B )"
    c.thm("yb", "consncl", ["y", "b"], f"( ( {Y} e. {BW} /\\ {MB('B')} ) "
          f"-> {MB(YB)} )", MB(YB))
    E = f"( {U0} |` ( 0 ..^ 1 ) ) = ( {YB} |` ( 0 ..^ 1 ) )"
    c.thm("r", "tvalnsupdres", ["b", "y"], f"( ( {MB('B')} /\\ {Y} e. {BW} "
          f") -> {E} )", E)
    c.trip("m3", "u0", "yb", "f")
    c.pair("m4", "m3", "r")
    t = c.thm("t", "satnireseq", ["w", "a", "m4"], f"( ( {SR} /\\ "
              f"{SF('A', '1')} /\\ ( ( {MB(U0)} /\\ {MB(YB)} /\\ {MB('F')} ) "
              f"/\\ {E} ) ) -> ( {U0} {SAT('A')} F <-> {YB} {SAT('A')} F ) )",
              f"( {U0} {SAT('A')} F <-> {YB} {SAT('A')} F )")
    S.add("bitrd", f"{s} {t}")
    return thm("satnssubst0", "Satisfaction of the substitution of a closed "
               "term ` U ` for the bound index 0 in a semiformula of level 1 "
               "is satisfaction of the semiformula with the value of ` U ` "
               "put in front of the bound assignment.  This is the instance "
               "of ~ satnssubst that the quantifier rules of the sequent "
               "calculus ~ df-lkn use.",
               f"( {P} -> ( B {SAT('( 0 ( FSubst ` A ) U )')} F <-> ( {Y} "
               f"Consn B ) {SAT('A')} F ) )", S.steps, infra=False)


PART2 = [sb_upd(), sb_atom(), sb_const(), sb_bin(), sb_quant(),
         mklem("satnssblem", Q2T, "satnssbind"),
         assemble("satnssbind", "Satisfaction of the substitution of a "
                  "term of the same level in a semiformula is satisfaction "
                  "with the updated bound assignment, for all indices, "
                  "terms and assignments.  The proof is by induction with "
                  "~ sformind .", SR, Q2T, "satnssblem", "satnssbatom",
                  "satnssbconst", "satnssbbin", "satnssbquant"),
         sb_final(), sb_zero()]


# 4. Soundness of the sequent calculus.  ` G(X) ` : every pair of
# assignments satisfies some member of the sequent ` X ` .

FS = "( ~P ( SForm ` 0 ) i^i Fin )"


def PHI(w="w", b="y", f="z"):
    return ("br", b, SATT(w), f)


def GT(X, vs=("y", "z", "w")):
    y, z, w = vs
    return ("ral", y, M, ("ral", z, M, ("rex", w, X, PHI(w, y, z))))


def G(X):
    return R(GT(X))


def EX(X, b="y", f="z", w="w"):
    return f"E. {w} e. {X} {R(PHI(w, b, f))}"


DSET = f"{{ x | {G('x')} }}"
DL = f"( {DSET} i^i LKn )"
F4 = ("c", "d", "g")
YZ = f"( {MB('y')} /\\ {MB('z')} )"


def sng(X):
    return "{ " + X + " }"


def unsng(c, X, Y, mem, b="y", f="z", w="w"):
    """Proves ` ( c -> ( E. w e. ( X u. { Y } ) phi <-> ( E. w e. X phi
    \\/ b S(Y) f ) ) ) ` where ` mem = ( step , cls ) ` proves
    ` ( c -> Y e. cls ) ` ."""
    S = c.S
    U = f"( {X} u. {sng(Y)} )"
    EU, EX0, ES = EX(U, b, f, w), EX(X, b, f, w), EX(sng(Y), b, f, w)
    u = S.add("rexun", "", f"( {EU} <-> ( {EX0} \\/ {ES} ) )")
    u = S.add("a1i", u, f"( {c.s} -> ( {EU} <-> ( {EX0} \\/ {ES} ) ) )")
    _, h = S.eqv(w, Y, PHI(w, b, f))
    r = S.add("rexsng", h, f"( {Y} e. {mem[1]} -> ( {ES} <-> {b} {SAT(Y)} "
              f"{f} ) )")
    r = S.add("syl", f"{mem[0]} {r}")
    o = S.add("orbi2d", r, f"( {c.s} -> ( ( {EX0} \\/ {ES} ) <-> ( {EX0} "
              f"\\/ {b} {SAT(Y)} {f} ) ) )")
    return S.add("bitrd", f"{u} {o}")


def vmem(c, Y, ref):
    """A pair for ` unsng ` : ` ( c -> Y e. _V ) ` from ~ ovex or ~ fvex ."""
    S = c.S
    e = S.add(ref, "", f"{Y} e. _V")
    return (S.add("a1i", e, f"( {c.s} -> {Y} e. _V )"), "_V")


def split(P):
    """Splits a conjunction ` ( a /\\ b ) ` or ` ( a /\\ b /\\ c ) ` ."""
    toks = P.split()[1:-1]
    out, cur, d = [], [], 0
    for t in toks:
        if t in ("(", "{"):
            d += 1
        elif t in (")", "}"):
            d -= 1
        if t == "/\\" and d == 0:
            out.append(" ".join(cur))
            cur = []
        else:
            cur.append(t)
    out.append(" ".join(cur))
    return out


def pw(S, P, keys):
    """Context ` ( P /\\ ( y e. M /\\ z e. M ) ) ` with the parts of the
    conjunction ` P ` under ` keys ` ."""
    c = Ctx(S, f"( {P} /\\ {YZ} )")
    c.add("P", "simpl", "", P)
    c.add("yz", "simpr", "", YZ)
    c.add("ym", "simpld", c.get("yz"), MB("y"))
    c.add("zm", "simprd", c.get("yz"), MB("z"))
    parts = split(P)
    sels = (["simpld", "simprd"] if len(parts) == 2 else
            ["simp1d", "simp2d", "simp3d"])
    for k, p, sel in zip(keys, parts, sels):
        c.add(k, sel, c.get("P"), p)
    return c


def el():
    S = Steps()
    s1 = S.add("elin", "", f"( X e. {DL} <-> ( X e. {DSET} /\\ X e. LKn ) )")
    _, h = S.eqv("x", "X", GT("x"))
    s2 = S.add("elabg", h, f"( X e. _V -> ( X e. {DSET} <-> {G('X')} ) )")
    s3 = S.add("elex", "", "( X e. LKn -> X e. _V )")
    s4 = S.add("syl", f"{s3} {s2}")
    s5 = S.add("pm5.32ri", s4, f"( ( X e. {DSET} /\\ X e. LKn ) <-> ( "
               f"{G('X')} /\\ X e. LKn ) )")
    S.add("bitri", f"{s1} {s5}")
    return thm("lknsndel", "Membership in the class of derivable sequents "
               "that are valid in ` W ` , used for the rule induction in "
               "~ lknsndss .", f"( X e. {DL} <-> ( {G('X')} /\\ X e. LKn ) )",
               S.steps)


def c_id():
    S = Steps()
    P = f"( {SR} /\\ {SF('A', '0')} )"
    c = pw(S, P, ["w", "A"])
    FA = "( FNeg ` A )"
    c.thm("nA", "sfnegcl", ["A"], f"( {SF('A', '0')} -> {SF(FA, '0')} )",
          SF(FA, "0"))
    SS = f"( y {SAT('A')} z \\/ y {SAT(FA)} z )"
    ex = c.thm("ex", "satniexmid", ["w", "A", "yz"], f"( ( {SR} /\\ "
               f"{SF('A', '0')} /\\ {YZ} ) -> {SS} )", SS)
    _, h1 = S.eqv("w", "A", PHI())
    _, h2 = S.eqv("w", FA, PHI())
    X = f"{{ A , {FA} }}"
    r = S.add("rexprg", f"{h1} {h2}", f"( ( {SF('A', '0')} /\\ "
              f"{SF(FA, '0')} ) -> ( {EX(X)} <-> {SS} ) )")
    r = S.add("syl2anc", f"{c.g('A', 'nA')} {r}")
    S.add("ralrimivva", S.add("mpbird", f"{ex} {r}"))
    return thm("lknsndid", "The axiom sequents ` { A , ( FNeg ` ` A ) } ` "
               "of ~ df-lkn are valid, by ~ satniexmid .  Lemma for "
               "~ lknsndss .", f"( {P} -> {G(X)} )", S.steps)


def c_top():
    S = Steps()
    c = Ctx(S, f"( {SR} /\\ {YZ} )")
    c.add("w", "simpl", "", SR)
    c.add("yz", "simpr", "", YZ)
    _, h = S.eqv("w", "T.n", PHI())
    r = S.add("rexsng", h, f"( T.n e. NN0 -> ( {EX('{ T.n }')} <-> y "
              f"{SAT('T.n')} z ) )")
    r = S.add("ax-mp", S.add("fctopnn0", "") + " " + r)
    t = S.via("syl", c.get("w"), "satntopb", f"( {SR} -> ( y {SAT('T.n')} z "
              f"<-> {YZ} ) )")
    t = S.add("mpbird", f"{c.get('yz')} {t}")
    S.add("ralrimivva", S.add("sylibr", f"{t} {r}"))
    return thm("lknsndtop", "The axiom sequent ` { T.n } ` of ~ df-lkn is "
               "valid, by ~ satntopb .  Lemma for ~ lknsndss .",
               f"( {SR} -> {G('{ T.n }')} )", S.steps)


def c_wk():
    S = Steps()
    P = "S C_ U"
    c = Ctx(S, f"( {P} /\\ {YZ} )")
    r = S.add("ssrexv", "", f"( S C_ U -> ( {EX('S')} -> {EX('U')} ) )")
    S.add("ralimdvva", S.add("adantr", r, f"( {c.s} -> ( {EX('S')} -> "
                             f"{EX('U')} ) )"))
    return thm("lknsndwk", "Weakening preserves validity of sequents.  "
               "Lemma for ~ lknsndss .", f"( {P} -> ( {G('S')} -> {G('U')} "
               ") )", S.steps)


def c_or():
    S = Steps()
    P = f"( {SR} /\\ {SF('A', '0')} /\\ {SF('C', '0')} )"
    c = pw(S, P, ["w", "A", "C"])
    for X in "AC":
        nn0of(c, X, X, "0", X + "0")
    PR = "{ A , C }"
    U1 = f"( S u. {PR} )"
    OR = "( A \\/n C )"
    ES = EX("S")
    u = S.add("rexun", "", f"( {EX(U1)} <-> ( {ES} \\/ {EX(PR)} ) )")
    _, h1 = S.eqv("w", "A", PHI())
    _, h2 = S.eqv("w", "C", PHI())
    SAC = f"( y {SAT('A')} z \\/ y {SAT('C')} z )"
    r = S.add("rexprg", f"{h1} {h2}", f"( ( {SF('A', '0')} /\\ "
              f"{SF('C', '0')} ) -> ( {EX(PR)} <-> {SAC} ) )")
    r = S.add("syl2anc", f"{c.g('A', 'C')} {r}")
    o = S.add("orbi2d", r, f"( {c.s} -> ( ( {ES} \\/ {EX(PR)} ) <-> ( "
              f"{ES} \\/ {SAC} ) ) )")
    l = S.add("bitrd", S.add("a1i", u, f"( {c.s} -> ( {EX(U1)} <-> ( "
                             f"{ES} \\/ {EX(PR)} ) ) )") + " " + o)
    u2 = unsng(c, "S", OR, vmem(c, OR, "ovex"))
    sb = S.via("syl3anc", c.g("w", "A0", "C0"), "satnorb",
               satb("or", "\\/n", "y", "z", "A", "C", "SRing"))
    o2 = S.add("orbi2d", sb, f"( {c.s} -> ( ( {ES} \\/ y {SAT(OR)} z ) "
               f"<-> ( {ES} \\/ {SAC} ) ) )")
    rr = S.add("bitrd", f"{u2} {o2}")
    b = S.add("bitr4d", f"{l} {rr}")
    S.add("ralimdvva", S.add("biimpd", b))
    return thm("lknsndor", "The disjunction rule of ~ df-lkn preserves "
               "validity of sequents, by ~ satnorb .  Lemma for "
               "~ lknsndss .", f"( {P} -> ( {G(U1)} -> "
               f"{G(f'( S u. {sng(OR)} )')} ) )", S.steps)


def both(S, P, ptw, G1, G2, G3):
    """From the pointwise ` ( c -> ( ( E1 /\\ E2 ) -> E3 ) ) ` proves
    ` ( P -> ( ( G1 /\\ G2 ) -> G3 ) ) ` ."""
    r = S.add("ralimdvva", ptw)
    e = S.add("r19.26-2", "", f"( A. y e. {M} A. z e. {M} ( "
              f"{EX(G1)} /\\ {EX(G2)} ) <-> ( {G(G1)} /\\ {G(G2)} ) )")
    return S.add("biimtrid", S.add("bicomi", e) + " " + r,
                 f"( {P} -> ( ( {G(G1)} /\\ {G(G2)} ) -> {G(G3)} ) )")


def c_an():
    S = Steps()
    P = f"( {SR} /\\ {SF('A', '0')} /\\ {SF('C', '0')} )"
    c = pw(S, P, ["w", "A", "C"])
    for X in "AC":
        nn0of(c, X, X, "0", X + "0")
    AN = "( A /\\n C )"
    u1 = unsng(c, "S", "A", (c.get("A"), "( SForm ` 0 )"))
    u2 = unsng(c, "S", "C", (c.get("C"), "( SForm ` 0 )"))
    u3 = unsng(c, "S", AN, vmem(c, AN, "ovex"))
    sb = S.via("syl3anc", c.g("w", "A0", "C0"), "satnanb",
               satb("an", "/\\n", "y", "z", "A", "C", "SRing"))
    SA, SC = f"y {SAT('A')} z", f"y {SAT('C')} z"
    ES = EX("S")
    o = S.add("orbi2d", sb, f"( {c.s} -> ( ( {ES} \\/ y {SAT(AN)} z ) <-> ( "
              f"{ES} \\/ ( {SA} /\\ {SC} ) ) ) )")
    OD = (f"( ( {ES} \\/ ( {SA} /\\ {SC} ) ) <-> ( ( {ES} \\/ {SA} ) /\\ ( "
          f"{ES} \\/ {SC} ) ) )")
    od = S.add("a1i", S.add("ordi", "", OD), f"( {c.s} -> {OD} )")
    ab = S.add("anbi12d", f"{u1} {u2}")
    b = chain(S, u3, o, od, ab)
    G1, G2, G3 = "( S u. { A } )", "( S u. { C } )", f"( S u. {sng(AN)} )"
    both(S, P, S.add("biimprd", b), G1, G2, G3)
    return thm("lknsndan", "The conjunction rule of ~ df-lkn preserves "
               "validity of sequents, by ~ satnanb .  Lemma for "
               "~ lknsndss .", f"( {P} -> ( ( {G(G1)} /\\ {G(G2)} ) -> "
               f"{G(G3)} ) )", S.steps)


def c_cut():
    S = Steps()
    P = f"( {SR} /\\ {SF('A', '0')} )"
    c = pw(S, P, ["w", "A"])
    FA = "( FNeg ` A )"
    c.thm("nA", "sfnegcl", ["A"], f"( {SF('A', '0')} -> {SF(FA, '0')} )",
          SF(FA, "0"))
    u1 = unsng(c, "S", "A", (c.get("A"), "( SForm ` 0 )"))
    u2 = unsng(c, "T", FA, (c.get("nA"), "( SForm ` 0 )"))
    ab = S.add("anbi12d", f"{u1} {u2}")
    ES, ET = EX("S"), EX("T")
    SA, SN = f"y {SAT('A')} z", f"y {SAT(FA)} z"
    H = f"( ( {ES} \\/ {SA} ) /\\ ( {ET} \\/ {SN} ) )"
    c2 = c.ext(H, "h")
    h1 = S.add("simpld", c2.get("h"))
    h2 = S.add("simprd", c2.get("h"))
    o1 = S.add("ord", h1)
    cn = c2.thm("cn", "satnicon", ["w", "A", "yz"], f"( ( {SR} /\\ "
                f"{SF('A', '0')} /\\ {YZ} ) -> -. ( {SA} /\\ {SN} ) )",
                f"-. ( {SA} /\\ {SN} )")
    im = S.add("sylibr", cn + " " + S.add("imnan", "", f"( ( {SA} -> -. {SN} "
                                          f") <-> -. ( {SA} /\\ {SN} ) )"))
    o2 = S.add("con1d", S.add("ord", h2))
    x = S.add("syld", S.add("syld", f"{o1} {im}") + " " + o2)
    e = S.add("ex", S.add("orrd", x))
    f = S.add("sylbid", f"{ab} {e}")
    un = S.add("rexun", "", f"( {EX('( S u. T )')} <-> ( {ES} \\/ {ET} ) )")
    G1, G2 = "( S u. { A } )", f"( T u. {sng(FA)} )"
    p = S.add("imbitrrdi", f"{f} {un}")
    both(S, P, p, G1, G2, "( S u. T )")
    return thm("lknsndcut", "The cut rule of ~ df-lkn preserves validity "
               "of sequents, by ~ satnicon .  Lemma for ~ lknsndss .",
               f"( {P} -> ( ( {G(G1)} /\\ {G(G2)} ) -> {G('( S u. T )')} ) )",
               S.steps)


SUBU = "( 0 ( FSubst ` A ) U )"


def c_ex():
    S = Steps()
    P = f"( {SR} /\\ {SF('A', '1')} /\\ {ST('U', '0')} )"
    c = pw(S, P, ["w", "A", "U"])
    nn0of(c, "A", "A", "1", "A0")
    EA = "( E.n ` A )"
    u1 = unsng(c, "S", SUBU, vmem(c, SUBU, "ovex"))
    u2 = unsng(c, "S", EA, vmem(c, EA, "fvex"))
    Y = TV("y", "U", "z")
    YY = f"( {Y} Consn y )"
    c2 = c.ext(f"y {SAT(SUBU)} z", "s")
    c2.pair("uyz", "U", "yz")
    s0 = c2.thm("s0", "satnssubst0", ["w", "A", "uyz"], f"( ( {SR} /\\ "
                f"{SF('A', '1')} /\\ ( {ST('U', '0')} /\\ {YZ} ) ) -> ( y "
                f"{SAT(SUBU)} z <-> {YY} {SAT('A')} z ) )", f"( y {SAT(SUBU)} "
                f"z <-> {YY} {SAT('A')} z )")
    s1 = S.add("mpbid", f"{c2.get('s')} {s0}")
    tv = c2.thm("tv", "tvalncl", ["w", "yz", "U"], f"( ( {SR} /\\ {YZ} /\\ "
                f"{ST('U', '0')} ) -> {Y} e. {BW} )", f"{Y} e. {BW}")
    _, h = S.eqv("a", Y, ("br", ("ov", "a", "Consn", "y"), SATT("A"), "z"))
    BODY = f"E. a e. {BW} ( a Consn y ) {SAT('A')} z"
    rv = S.add("rspcev", h, f"( ( {Y} e. {BW} /\\ {YY} {SAT('A')} z ) -> "
               f"{BODY} )")
    rv = S.add("syl2anc", f"{tv} {s1} {rv}")
    body, st = satq("ex", "E.n", "y", "z", "A", "SRing")
    e = S.via("syl2anc", c2.g("w", "A0"), "satnexb", st)
    sx = S.add("mpbird", S.add("jca", f"{c2.get('yz')} {rv}") + " " + e)
    imp = S.add("orim2d", S.add("ex", sx), f"( {c.s} -> ( ( {EX('S')} \\/ y "
                f"{SAT(SUBU)} z ) -> ( {EX('S')} \\/ y {SAT(EA)} z ) ) )")
    p = S.add("sylibrd", S.add("sylbid", f"{u1} {imp}") + " " + u2)
    S.add("ralimdvva", p)
    return thm("lknsndex", "The existential rule of ~ df-lkn preserves "
               "validity of sequents, by ~ satnssubst0 .  Lemma for "
               "~ lknsndss .", f"( {P} -> ( {G(f'( S u. {sng(SUBU)} )')} "
               f"-> {G(f'( S u. {sng(EA)} )')} ) )", S.steps)


SUBF = "( 0 ( FSubst ` ( FSh ` A ) ) ( FVar ` 0 ) )"


def c_al():
    S = Steps()
    P = f"( {SR} /\\ S e. {FS} /\\ {SF('A', '1')} )"
    PREM = f"( ( FSh \" S ) u. {sng(SUBF)} )"
    AA = "( A.n ` A )"
    CON = f"( S u. {sng(AA)} )"
    rP, hP = rename(S, GT(PREM), list(F4))
    base = Ctx(S, f"( {P} /\\ {R(rP)} )")
    base.add("P", "simpl", "", P)
    base.add("w", "simp1d", base.get("P"), SR)
    base.add("S", "simp2d", base.get("P"), f"S e. {FS}")
    base.add("A", "simp3d", base.get("P"), SF("A", "1"))
    base.add("prem", "simpr", "", R(rP))
    base.thm("pw", "elinel1", ["S"], f"( S e. {FS} -> S e. ~P ( SForm ` 0 ) "
             ")", "S e. ~P ( SForm ` 0 )")
    base.thm("sss", "elpwi", ["pw"], "( S e. ~P ( SForm ` 0 ) -> S C_ ( "
             "SForm ` 0 ) )", "S C_ ( SForm ` 0 )")
    ss = S.add("a1i", S.add("sformss", "", "( SForm ` 0 ) C_ NN0"),
               f"( {base.s} -> ( SForm ` 0 ) C_ NN0 )")
    base.add("sn", "sstrd", f"{base.get('sss')} {ss}", "S C_ NN0")
    nn0of(base, "A", "A", "1", "A0")
    base.thm("hA", "sformopshcl", ["A"], f"( {SF('A', '1')} -> "
             f"{SF('( FSh ` A )', '1')} )", SF("( FSh ` A )", "1"))
    z0 = S.add("0nn0", "")
    base.add("z0", "a1i", z0, "0 e. NN0")
    fv = S.add("mp2an", f"{z0} {z0} " + S.add(
        "stermfvar", "", "( ( 0 e. NN0 /\\ 0 e. NN0 ) -> ( FVar ` 0 ) e. ( "
        "STerm ` 0 ) )"))
    base.add("fv", "a1i", fv, ST("( FVar ` 0 )", "0"))
    base.add("fsh", "a1i", S.add("fshfn", ""), "FSh Fn NN0")
    c, _ = intro(base, GT(CON), 2)
    c.pair("yz", "ym", "zm")
    ES = EX("S")
    c2 = c.ext(f"-. {ES}", "nes")
    c3 = c2.ext(f"a e. {BW}", "a")
    AZ = "( a Consn z )"
    c3.thm("az", "consncl", ["a", "zm"], f"( ( a e. {BW} /\\ {MB('z')} ) -> "
           f"{MB(AZ)} )", MB(AZ))
    p1, t = inst(c3, c3.get("prem"), rP, [("y", c3.get("ym")),
                                          (AZ, c3.get("az"))])
    FSS = "( FSh \" S )"
    E1 = EX(FSS, "y", AZ, "g")
    E2 = EX(sng(SUBF), "y", AZ, "g")
    un = S.add("rexun", "", f"( {R(t)} <-> ( {E1} \\/ {E2} ) )")
    d1 = S.add("sylib", f"{p1} {un}")
    _, h = S.eqv("g", "( FSh ` e )", PHI("g", "y", AZ))
    E3 = f"E. e e. S y {SAT('( FSh ` e )')} {AZ}"
    ri = S.add("rexima", h, f"( ( FSh Fn NN0 /\\ S C_ NN0 ) -> ( {E1} <-> "
               f"{E3} ) )")
    ri = S.add("syl2anc", f"{c3.g('fsh', 'sn')} {ri}")
    c4 = c3.ext("e e. S", "e")
    c4.add("eF", "sseldd", c4.g("sss", "e"), SF("e", "0"))
    c4.pair("yza", "yz", "a")
    sh = c4.thm("sh", "satnssh", ["w", "eF", "yza"], f"( ( {SR} /\\ "
                f"{SF('e', '0')} /\\ ( {YZ} /\\ a e. {BW} ) ) -> ( y "
                f"{SAT('( FSh ` e )')} {AZ} <-> y {SAT('e')} z ) )",
                f"( y {SAT('( FSh ` e )')} {AZ} <-> y {SAT('e')} z )")
    EE = f"E. e e. S y {SAT('e')} z"
    rb = S.add("rexbidva", sh, f"( {c3.s} -> ( {E3} <-> {EE} ) )")
    _, h = S.eqv("e", "w", PHI("e"))
    cv = S.add("cbvrexvw", h, f"( {EE} <-> {ES} )")
    cv = S.add("a1i", cv, f"( {c3.s} -> ( {EE} <-> {ES} ) )")
    ch = S.add("bitrd", S.add("bitrd", f"{ri} {rb}") + " " + cv)
    nfs = S.add("mtbird", f"{c3.get('nes')} {ch}")
    s_ = S.add("mpd", f"{nfs} " + S.add("ord", d1))
    _, h = S.eqv("g", SUBF, PHI("g", "y", AZ))
    rs = S.add("rexsng", h, f"( {SUBF} e. _V -> ( {E2} <-> y {SAT(SUBF)} "
               f"{AZ} ) )")
    rs = S.add("ax-mp", S.add("ovex", "", f"{SUBF} e. _V") + " " + rs)
    s1 = S.add("mpbid", f"{s_} " + S.add("a1i", rs, f"( {c3.s} -> ( {E2} "
                                         f"<-> y {SAT(SUBF)} {AZ} ) )"))
    c3.pair("yaz", "ym", "az")
    c3.pair("fyaz", "fv", "yaz")
    V0 = TV("y", "( FVar ` 0 )", AZ)
    s0 = c3.thm("s0", "satnssubst0", ["w", "hA", "fyaz"], f"( ( {SR} /\\ "
                f"{SF('( FSh ` A )', '1')} /\\ ( {ST('( FVar ` 0 )', '0')} /\\ "
                f"( {MB('y')} /\\ {MB(AZ)} ) ) ) -> ( y {SAT(SUBF)} {AZ} <-> ( "
                f"{V0} Consn y ) {SAT('( FSh ` A )')} {AZ} ) )",
                f"( y {SAT(SUBF)} {AZ} <-> ( {V0} Consn y ) "
                f"{SAT('( FSh ` A )')} {AZ} )")
    tf = c3.thm("tf", "tvalnfvar", ["w", "yaz", "z0"], f"( ( {SR} /\\ ( "
                f"{MB('y')} /\\ {MB(AZ)} ) /\\ 0 e. NN0 ) -> {V0} = ( {AZ} ` "
                "0 ) )", f"{V0} = ( {AZ} ` 0 )")
    c0 = c3.thm("c0", "consn0", ["a", "zm"], f"( ( a e. {BW} /\\ {MB('z')} ) "
                f"-> ( {AZ} ` 0 ) = a )", f"( {AZ} ` 0 ) = a")
    o = S.add("oveq1d", S.add("eqtrd", f"{tf} {c0}"), f"( {c3.s} -> ( {V0} "
              "Consn y ) = ( a Consn y ) )")
    b1 = S.add("breq1d", o, f"( {c3.s} -> ( ( {V0} Consn y ) "
               f"{SAT('( FSh ` A )')} {AZ} <-> ( a Consn y ) "
               f"{SAT('( FSh ` A )')} {AZ} ) )")
    AY = "( a Consn y )"
    c3.thm("ay", "consncl", ["a", "ym"], f"( ( a e. {BW} /\\ {MB('y')} ) -> "
           f"{MB(AY)} )", MB(AY))
    c3.pair("ayz", "ay", "zm")
    c3.pair("ayza", "ayz", "a")
    s2 = c3.thm("s2", "satnssh", ["w", "A", "ayza"], f"( ( {SR} /\\ "
                f"{SF('A', '1')} /\\ ( ( {MB(AY)} /\\ {MB('z')} ) /\\ a e. "
                f"{BW} ) ) -> ( {AY} {SAT('( FSh ` A )')} {AZ} <-> {AY} "
                f"{SAT('A')} z ) )", f"( {AY} {SAT('( FSh ` A )')} {AZ} <-> "
                f"{AY} {SAT('A')} z )")
    f3 = S.add("mpbid", f"{s1} " + S.add("bitrd", S.add(
        "bitrd", f"{s0} {b1}") + " " + s2))
    al = S.add("ralrimiva", f3, f"( {c2.s} -> A. a e. {BW} {AY} {SAT('A')} "
               "z )")
    body, st = satq("al", "A.n", "y", "z", "A", "SRing")
    e = S.via("syl2anc", c2.g("w", "A0"), "satnalb", st)
    sa = S.add("mpbird", S.add("jca", f"{c2.get('yz')} {al}") + " " + e)
    o = S.add("orrd", S.add("ex", sa))
    u = unsng(c, "S", AA, vmem(c, AA, "fvex"))
    fin = close(S, S.add("mpbird", f"{o} {u}"), 2)
    fin = S.add("ex", fin)
    CC = G(CON)
    bb = S.add("imbi1i", hP, f"( ( {G(PREM)} -> {CC} ) <-> ( {R(rP)} -> "
               f"{CC} ) )")
    S.add("sylibr", f"{fin} {bb}")
    return thm("lknsndal", "The universal rule of ~ df-lkn preserves "
               "validity of sequents: if no member of ` S ` holds, then "
               "for every value ` a ` the premise at the free assignment "
               "extended by ` a ` gives the eigenvariable instance, by "
               "~ satnssh and ~ satnssubst0 .  Lemma for ~ lknsndss .",
               f"( {P} -> ( {G(PREM)} -> {CC} ) )", S.steps)


PART4 = [el(), c_id(), c_top(), c_wk(), c_or(), c_an(), c_cut(), c_ex(),
         c_al()]


# Assembly of the rule induction ~ lknind2 and the consequences.

SF0 = "( SForm ` 0 )"


def lknind2stmt(D):
    DLx = f"( {D} i^i LKn )"
    aid = f"A. p e. {SF0} {{ p , ( FNeg ` p ) }} e. {DLx}"
    atop = f"{{ T.n }} e. {DLx}"
    awk = f"A. s e. {DLx} A. t e. {FS} ( s C_ t -> t e. {DLx} )"
    xor = (f"( ( s u. {{ p , q }} ) e. {DLx} -> ( s u. {{ ( p \\/n q ) }} ) "
           f"e. {DLx} )")
    xand = (f"( ( ( s u. {{ p }} ) e. {DLx} /\\ ( s u. {{ q }} ) e. {DLx} ) "
            f"-> ( s u. {{ ( p /\\n q ) }} ) e. {DLx} )")
    bc = f"A. p e. {SF0} A. q e. {SF0} ( {xor} /\\ {xand} )"
    xal = (f"( ( ( FSh \" s ) u. {{ ( 0 ( FSubst ` ( FSh ` p ) ) ( FVar ` 0 "
           f") ) }} ) e. {DLx} -> ( s u. {{ ( A.n ` p ) }} ) e. {DLx} )")
    xex = (f"( ( s u. {{ ( 0 ( FSubst ` p ) u ) }} ) e. {DLx} -> ( s u. {{ "
           f"( E.n ` p ) }} ) e. {DLx} )")
    cc = f"A. p e. ( SForm ` 1 ) ( {xal} /\\ A. u e. ( STerm ` 0 ) {xex} )"
    xcut = (f"( ( ( s u. {{ p }} ) e. {DLx} /\\ ( t u. {{ ( FNeg ` p ) }} ) "
            f"e. {DLx} ) -> ( s u. t ) e. {DLx} )")
    dc = f"A. t e. {FS} A. p e. {SF0} {xcut}"
    prem = (f"( ( {aid} /\\ {atop} /\\ {awk} ) /\\ A. s e. {FS} ( {bc} /\\ "
            f"{cc} /\\ {dc} ) )")
    return dict(aid=aid, atop=atop, awk=awk, xor=xor, xand=xand, bc=bc,
                xal=xal, xex=xex, cc=cc, xcut=xcut, dc=dc, prem=prem,
                stmt=f"( {prem} -> LKn C_ {D} )")


def ss_asm():
    S = Steps()
    L = lknind2stmt(DSET)
    els = {}

    def elx(X):
        """Step ` ( X e. DL <-> ( G(X) /\\ X e. LKn ) ) ` ."""
        if X not in els:
            els[X] = S.add("lknsndel", "", f"( {X} e. {DL} <-> ( {G(X)} /\\ "
                           f"{X} e. LKn ) )")
        return els[X]

    def GL(X):
        return f"( {G(X)} /\\ {X} e. LKn )"

    def combine(c, g, l, pre, post):
        """From ` g : ( c -> ( G(pre) -> G(post) ) ) ` and ` l ` for ` LKn `
        proves ` ( c -> ( pre e. DL -> post e. DL ) ) ` ."""
        a = S.add("anim12d", f"{g} {l}", f"( {c.s} -> ( {GL(pre)} -> "
                  f"{GL(post)} ) )")
        bb = S.add("imbi12i", f"{elx(pre)} {elx(post)}")
        return S.add("sylibr", f"{a} {bb}")

    def combine2(c, g, l, p1, p2, post):
        """The same for two premises."""
        a = S.add("anim12d", f"{g} {l}", f"( {c.s} -> ( ( ( {G(p1)} /\\ "
                  f"{G(p2)} ) /\\ ( {p1} e. LKn /\\ {p2} e. LKn ) ) -> "
                  f"{GL(post)} ) )")
        a4 = S.add("an4", "", f"( ( {GL(p1)} /\\ {GL(p2)} ) <-> ( ( {G(p1)} "
                   f"/\\ {G(p2)} ) /\\ ( {p1} e. LKn /\\ {p2} e. LKn ) ) )")
        b = S.add("biimtrid", f"{a4} {a}")
        bb = S.add("imbi12i", S.add("anbi12i", f"{elx(p1)} {elx(p2)}") + " " +
                   elx(post))
        return S.add("sylibr", f"{b} {bb}")

    def ingl(c, g, l, X):
        """From ` ( c -> G(X) ) ` and ` ( c -> X e. LKn ) ` proves
        ` ( c -> X e. DL ) ` ."""
        return S.add("sylibr", S.add("jca", f"{g} {l}") + " " + elx(X))

    base = Ctx(S, SR)
    base.add("w", "id", "", SR)
    # The axioms.
    c = base.ext(f"p e. {SF0}", "p")
    X = "{ p , ( FNeg ` p ) }"
    g = c.thm("g", "lknsndid", ["w", "p"], f"( ( {SR} /\\ p e. {SF0} ) -> "
              f"{G(X)} )", G(X))
    l = c.thm("l", "lknid", ["p"], f"( p e. {SF0} -> {X} e. LKn )",
              f"{X} e. LKn")
    aid = S.add("ralrimiva", ingl(c, g, l, X))
    g = base.thm("gt", "lknsndtop", ["w"], f"( {SR} -> {G('{ T.n }')} )",
                 G("{ T.n }"))
    l = S.add("a1i", S.add("lkntop", ""), f"( {SR} -> {{ T.n }} e. LKn )")
    atop = ingl(base, g, l, "{ T.n }")
    # Weakening.
    c = base.ext(f"( s e. {DL} /\\ t e. {FS} )", "st")
    c.add("s", "simpld", c.get("st"), f"s e. {DL}")
    c.add("t", "simprd", c.get("st"), f"t e. {FS}")
    c.add("sg", "sylib", c.get("s") + " " + elx("s"), GL("s"))
    c2 = c.ext("s C_ t", "ss")
    g = S.add("mpd", S.add("simpld", c2.get("sg")) + " " + S.via(
        "syl", c2.get("ss"), "lknsndwk", f"( s C_ t -> ( {G('s')} -> "
        f"{G('t')} ) )"))
    c2.add("sl", "simprd", c2.get("sg"), "s e. LKn")
    l = c2.thm("l", "lknwk", ["sl", "t", "ss"], f"( ( s e. LKn /\\ t e. {FS} "
               "/\\ s C_ t ) -> t e. LKn )", "t e. LKn")
    awk = S.add("ralrimivva", S.add("ex", ingl(c2, g, l, "t")))
    # The rules, for a sequent ` s ` .
    cs = base.ext(f"s e. {FS}", "s")
    # Disjunction and conjunction.
    c = cs.ext(f"( p e. {SF0} /\\ q e. {SF0} )", "pq")
    c.add("p", "simpld", c.get("pq"), f"p e. {SF0}")
    c.add("q", "simprd", c.get("pq"), f"q e. {SF0}")
    pre, post = "( s u. { p , q } )", "( s u. { ( p \\/n q ) } )"
    g = c.thm("go", "lknsndor", ["w", "p", "q"], f"( ( {SR} /\\ p e. {SF0} "
              f"/\\ q e. {SF0} ) -> ( {G(pre)} -> {G(post)} ) )",
              f"( {G(pre)} -> {G(post)} )")
    l = c.thm("lo", "lknor", ["s", "p", "q"], f"( ( s e. {FS} /\\ p e. "
              f"{SF0} /\\ q e. {SF0} ) -> ( {pre} e. LKn -> {post} e. LKn ) )",
              f"( {pre} e. LKn -> {post} e. LKn )")
    xo = combine(c, g, l, pre, post)
    p1, p2 = "( s u. { p } )", "( s u. { q } )"
    post = "( s u. { ( p /\\n q ) } )"
    g = c.thm("ga", "lknsndan", ["w", "p", "q"], f"( ( {SR} /\\ p e. {SF0} "
              f"/\\ q e. {SF0} ) -> ( ( {G(p1)} /\\ {G(p2)} ) -> {G(post)} ) )",
              f"( ( {G(p1)} /\\ {G(p2)} ) -> {G(post)} )")
    l = c.thm("la", "lknan", ["s", "p", "q"], f"( ( s e. {FS} /\\ p e. "
              f"{SF0} /\\ q e. {SF0} ) -> ( ( {p1} e. LKn /\\ {p2} e. LKn ) -> "
              f"{post} e. LKn ) )", f"( ( {p1} e. LKn /\\ {p2} e. LKn ) -> "
              f"{post} e. LKn )")
    xa = combine2(c, g, l, p1, p2, post)
    bc = S.add("ralrimivva", S.add("jca", f"{xo} {xa}"))
    # The quantifier rules.
    c = cs.ext("p e. ( SForm ` 1 )", "p1")
    pre = "( ( FSh \" s ) u. { ( 0 ( FSubst ` ( FSh ` p ) ) ( FVar ` 0 ) ) } )"
    post = "( s u. { ( A.n ` p ) } )"
    SF1 = "( SForm ` 1 )"
    g = c.thm("gl", "lknsndal", ["w", "s", "p1"], f"( ( {SR} /\\ s e. {FS} "
              f"/\\ p e. {SF1} ) -> ( {G(pre)} -> {G(post)} ) )",
              f"( {G(pre)} -> {G(post)} )")
    l = c.thm("ll", "lknal", ["s", "p1"], f"( ( s e. {FS} /\\ p e. {SF1} ) "
              f"-> ( {pre} e. LKn -> {post} e. LKn ) )",
              f"( {pre} e. LKn -> {post} e. LKn )")
    xal = combine(c, g, l, pre, post)
    cu = c.ext("u e. ( STerm ` 0 )", "u")
    pre = "( s u. { ( 0 ( FSubst ` p ) u ) } )"
    post = "( s u. { ( E.n ` p ) } )"
    ST0 = "( STerm ` 0 )"
    g = cu.thm("ge", "lknsndex", ["w", "p1", "u"], f"( ( {SR} /\\ p e. {SF1} "
               f"/\\ u e. {ST0} ) -> ( {G(pre)} -> {G(post)} ) )",
               f"( {G(pre)} -> {G(post)} )")
    l = cu.thm("le", "lknexn", ["s", "p1", "u"], f"( ( s e. {FS} /\\ p e. "
               f"{SF1} /\\ u e. {ST0} ) -> ( {pre} e. LKn -> {post} e. LKn ) )",
               f"( {pre} e. LKn -> {post} e. LKn )")
    xex = S.add("ralrimiva", combine(cu, g, l, pre, post))
    cc = S.add("ralrimiva", S.add("jca", f"{xal} {xex}"))
    # Cut.
    c = cs.ext(f"( t e. {FS} /\\ p e. {SF0} )", "tp")
    c.add("t", "simpld", c.get("tp"), f"t e. {FS}")
    c.add("p", "simprd", c.get("tp"), f"p e. {SF0}")
    p1, p2 = "( s u. { p } )", "( t u. { ( FNeg ` p ) } )"
    post = "( s u. t )"
    g = c.thm("gc", "lknsndcut", ["w", "p"], f"( ( {SR} /\\ p e. {SF0} ) -> "
              f"( ( {G(p1)} /\\ {G(p2)} ) -> {G(post)} ) )",
              f"( ( {G(p1)} /\\ {G(p2)} ) -> {G(post)} )")
    l = c.thm("lc", "lkncut", ["s", "t", "p"], f"( ( s e. {FS} /\\ t e. {FS} "
              f"/\\ p e. {SF0} ) -> ( ( {p1} e. LKn /\\ {p2} e. LKn ) -> "
              f"{post} e. LKn ) )", f"( ( {p1} e. LKn /\\ {p2} e. LKn ) -> "
              f"{post} e. LKn )")
    dc = S.add("ralrimivva", combine2(c, g, l, p1, p2, post))
    rules = S.add("ralrimiva", S.add("3jca", f"{bc} {cc} {dc}"))
    prem = S.add("jca", S.add("3jca", f"{aid} {atop} {awk}") + " " + rules)
    ind = S.add("lknind2", "", L["stmt"])
    S.add("syl", f"{prem} {ind}")
    return thm("lknsndss", "Every derivable sequent ~ df-lkn is valid in "
               "the semiring ` W ` : the derivable sequents are contained "
               "in the class of sequents of which some member holds for "
               "every pair of assignments.  The proof is by the rule "
               "induction ~ lknind2 .", f"( {SR} -> LKn C_ {DSET} )", S.steps)


def snd():
    S = Steps()
    BF = f"( {MB('B')} /\\ {MB('F')} )"
    P = f"( {SR} /\\ S e. LKn /\\ {BF} )"
    c = Ctx(S, P)
    c.add("w", "simp1", "", SR)
    c.add("s", "simp2", "", "S e. LKn")
    c.add("bf", "simp3", "", BF)
    c.add("b", "simpld", c.get("bf"), MB("B"))
    c.add("f", "simprd", c.get("bf"), MB("F"))
    c.thm("ss", "lknsndss", ["w"], f"( {SR} -> LKn C_ {DSET} )",
          f"LKn C_ {DSET}")
    c.add("sd", "sseldd", c.g("ss", "s"), f"S e. {DSET}")
    c.add("sdl", "elind", c.g("sd", "s"), f"S e. {DL}")
    e = S.add("lknsndel", "", f"( S e. {DL} <-> ( {G('S')} /\\ S e. LKn ) )")
    c.add("gs", "simpld", S.add("sylib", f"{c.get('sdl')} {e}"), G("S"))
    q, t = inst(c, c.get("gs"), GT("S"), [("B", c.get("b")),
                                         ("F", c.get("f"))])
    _, h = S.eqv("w", "p", PHI("w", "B", "F"))
    cv = S.add("cbvrexvw", h, f"( {R(t)} <-> E. p e. S B {SAT('p')} F )")
    S.add("sylib", f"{q} {cv}")
    return thm("lknsnd", "Soundness of the sequent calculus ~ df-lkn : for "
               "every derivable sequent ` S ` and every pair of assignments, "
               "some member of ` S ` is satisfied in the semiring ` W ` .  "
               "This corresponds to soundness in the Foundation library for "
               "Lean, in FirstOrder/LK/Soundness.lean.",
               f"( {P} -> E. p e. S B {SAT('p')} F )", S.steps, infra=False)


TT = "( W e. SRing /\\ T C_ ( SForm ` 0 ) /\\ A. p e. T W |=n p )"


def prvsnd():
    S = Steps()
    P = TT
    c0 = Ctx(S, P)
    c0.add("w", "simp1", "", SR)
    c0.add("t", "simp2", "", f"T C_ {SF0}")
    c0.add("tr", "simp3", "", "A. p e. T W |=n p")
    c = c0.ext("T |-n A", "pr")
    c.thm("a", "prvnsf", ["pr"], f"( T |-n A -> A e. {SF0} )", f"A e. {SF0}")
    c.add("tv", "ssexd", S.add("a1i", S.add("fvex", "", f"{SF0} e. _V"),
                               f"( {c.s} -> {SF0} e. _V )") + " " +
          c.get("t"), "T e. _V")
    FSq = "( ( FNeg \" s ) u. { A } )"
    PI = "( ~P T i^i Fin )"
    br = c.thm("br", "prvnbr", ["tv", "a"], f"( ( T e. _V /\\ A e. {SF0} ) "
               f"-> ( T |-n A <-> E. s e. {PI} {FSq} e. LKn ) )",
               f"( T |-n A <-> E. s e. {PI} {FSq} e. LKn )")
    ex = S.add("mpbid", f"{c.get('pr')} {br}")
    c1 = c.ext(f"s e. {PI}", "s")
    c2 = c1.ext(f"{FSq} e. LKn", "l")
    MS = f"A. b e. {M} A. f e. {M} b {SAT('A')} f"
    ms = c2.thm("ms", "modnsform", ["w", "a"], f"( ( {SR} /\\ A e. {SF0} ) "
                f"-> ( W |=n A <-> {MS} ) )", f"( W |=n A <-> {MS} )")
    cb = c2.ext(MB("b"), "b")
    cf = cb.ext(MB("f"), "f")
    cf.pair("bf", "b", "f")
    sn = cf.thm("sn", "lknsnd", ["w", "l", "bf"], f"( ( {SR} /\\ {FSq} e. "
                f"LKn /\\ ( {MB('b')} /\\ {MB('f')} ) ) -> E. p e. {FSq} b "
                f"{SAT('p')} f )", f"E. p e. {FSq} b {SAT('p')} f")
    FN = "( FNeg \" s )"
    E1 = f"E. p e. {FN} b {SAT('p')} f"
    E2 = f"E. p e. {{ A }} b {SAT('p')} f"
    un = S.add("rexun", "", f"( E. p e. {FSq} b {SAT('p')} f <-> ( {E1} \\/ "
               f"{E2} ) )")
    d = S.add("sylib", f"{sn} {un}")
    # No member ` ( FNeg ` q ) ` with ` q ` in ` s ` holds.
    cf.thm("sp", "elinel1", ["s"], f"( s e. {PI} -> s e. ~P T )", "s e. ~P T")
    cf.thm("st", "elpwi", ["sp"], "( s e. ~P T -> s C_ T )", "s C_ T")
    cf.add("sf", "sstrd", cf.g("st", "t"), f"s C_ {SF0}")
    ss = S.add("a1i", S.add("sformss", "", f"{SF0} C_ NN0"),
               f"( {cf.s} -> {SF0} C_ NN0 )")
    cf.add("sn", "sstrd", f"{cf.get('sf')} {ss}", "s C_ NN0")
    cf.add("fn", "a1i", S.add("fnegfn", ""), "FNeg Fn NN0")
    _, h = S.eqv("p", "( FNeg ` q )", PHI("p", "b", "f"))
    E3 = f"E. q e. s b {SAT('( FNeg ` q )')} f"
    ri = S.add("rexima", h, f"( ( FNeg Fn NN0 /\\ s C_ NN0 ) -> ( {E1} <-> "
               f"{E3} ) )")
    ri = S.add("syl2anc", f"{cf.g('fn', 'sn')} {ri}")
    cq = cf.ext("q e. s", "q")
    cq.add("qt", "sseldd", cq.g("st", "q"), "q e. T")
    cq.add("qf", "sseldd", cq.g("sf", "q"), f"q e. {SF0}")
    tq, _ = inst(cq, cq.get("tr"), ("ral", "p", "T", ("br", "W", "|=n", "p")),
                 [("q", cq.get("qt"))])
    mq = cq.thm("mq", "modnsform", ["w", "qf"], f"( ( {SR} /\\ q e. {SF0} ) "
                f"-> ( W |=n q <-> A. b e. {M} A. f e. {M} b {SAT('q')} f ) )",
                f"( W |=n q <-> A. b e. {M} A. f e. {M} b {SAT('q')} f )")
    aq = S.add("mpbid", f"{tq} {mq}")
    r1 = S.add("rsp", "", f"( A. b e. {M} A. f e. {M} b {SAT('q')} f -> ( "
               f"{MB('b')} -> A. f e. {M} b {SAT('q')} f ) )")
    a1 = S.add("sylc", f"{aq} {cq.get('b')} {r1}")
    r2 = S.add("rsp", "", f"( A. f e. {M} b {SAT('q')} f -> ( {MB('f')} -> "
               f"b {SAT('q')} f ) )")
    sq = S.add("sylc", f"{a1} {cq.get('f')} {r2}")
    ng = cq.thm("ng", "satnfneg", ["w", "qf", "bf"], f"( ( {SR} /\\ q e. "
                f"{SF0} /\\ ( {MB('b')} /\\ {MB('f')} ) ) -> ( b "
                f"{SAT('( FNeg ` q )')} f <-> -. b {SAT('q')} f ) )",
                f"( b {SAT('( FNeg ` q )')} f <-> -. b {SAT('q')} f )")
    nq = S.add("mtbird", S.add("notnotd", sq) + " " + ng)
    n3 = S.add("nrexdv", nq, f"( {cf.s} -> -. {E3} )")
    n1 = S.add("mtbird", f"{n3} {ri}")
    e2 = S.add("mpd", f"{n1} " + S.add("ord", d))
    _, h = S.eqv("p", "A", PHI("p", "b", "f"))
    rs = S.add("rexsng", h, f"( A e. {SF0} -> ( {E2} <-> b {SAT('A')} f ) )")
    rs = S.add("syl", f"{cf.get('a')} {rs}")
    sa = S.add("mpbid", f"{e2} {rs}")
    al = close(S, sa, 2)
    t2 = S.add("mpbird", f"{al} {ms}")
    t3 = S.add("rexlimdva", S.add("ex", t2), f"( {c.s} -> ( E. s e. {PI} "
               f"{FSq} e. LKn -> W |=n A ) )")
    S.add("ex", S.add("mpd", f"{ex} {t3}"))
    return thm("prvnsnd", "Soundness of provability ~ df-prvn : a formula "
               "provable from a set ` T ` of formulas that are all true in "
               "the semiring ` W ` is true in ` W ` , by ~ lknsnd .",
               f"( {P} -> ( T |-n A -> W |=n A ) )", S.steps, infra=False)


def prvcon2():
    S = Steps()
    P = TT
    c = Ctx(S, P)
    c.add("w", "simp1", "", SR)
    s = S.add("prvnsnd", "", f"( {P} -> ( T |-n F.n -> W |=n F.n ) )")
    e1 = S.add("eqid", "", f"{BW} = {BW}")
    e2 = S.add("eqid", "", "( 0g ` W ) = ( 0g ` W )")
    z = S.add("srg0cl", f"{e1} {e2}", f"( {SR} -> ( 0g ` W ) e. {BW} )")
    n = S.via("syl", z, "ne0i", f"( ( 0g ` W ) e. {BW} -> {BW} =/= (/) )")
    c.add("ne", "syl", f"{c.get('w')} {n}", f"{BW} =/= (/)")
    b0 = S.add("mp1i", S.add("0nn0", "") + " " + S.add(
        "sformbot", "", f"( 0 e. NN0 -> F.n e. {SF0} )"),
        f"( {P} -> F.n e. {SF0} )")
    c.put("b0", f"F.n e. {SF0}", b0)
    BB = "( W |=n F.n /\\ W |=n ( FNeg ` F.n ) )"
    cn = c.thm("cn", "satnimodncon", ["w", "ne", "b0"], f"( ( {SR} /\\ {BW} "
               f"=/= (/) /\\ F.n e. {SF0} ) -> -. {BB} )", f"-. {BB}")
    im = S.add("sylibr", cn + " " + S.add(
        "imnan", "", f"( ( W |=n F.n -> -. W |=n ( FNeg ` F.n ) ) <-> -. "
        f"{BB} )"))
    t = S.via("syl", c.get("w"), "modntop", f"( {SR} -> W |=n T.n )")
    fb = S.add("breq2i", S.add("fnegbot", ""), "( W |=n ( FNeg ` F.n ) <-> "
               "W |=n T.n )")
    t = S.add("sylibr", f"{t} {fb}")
    nt = S.add("mt2d", f"{t} {im}")
    S.add("mtod", f"{nt} {s}")
    return thm("prvnsndcon", "A set ` T ` of formulas that are all true in "
               "a semiring ` W ` does not prove falsity ` F.n ` : a theory "
               "with a model is consistent, by ~ prvnsnd and "
               "~ satnimodncon .", f"( {P} -> -. T |-n F.n )", S.steps,
               infra=False)


PART5 = [ss_asm(), snd(), prvsnd(), prvcon2()]


ALL = [sh_atom(), sh_const(), sh_bin(), sh_quant(),
       mklem("satnsshlem", Q1T, "satnsshind"),
       assemble("satnsshind", "Satisfaction of the free shift of a "
                "semiformula with an extended free assignment is "
                "satisfaction of the semiformula, for all assignments.  The "
                "proof is by induction with ~ sformind .", "W e. V", Q1T,
                "satnsshlem", "satnsshatom", "satnsshconst", "satnsshbin",
                "satnsshquant"),
       sh_final()] + PART2 + PART4 + PART5
