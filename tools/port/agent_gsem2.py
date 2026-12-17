"""Satisfaction of semiformulas depends only on the bound values below the
level: extended assignments agree below the next level, induction with
~ sformind , the case of formulas without unbound indices, truth with one
bound assignment, and excluded middle and consistency for ` FNeg ` ."""
AUTHOR = "opus"
INFRA = (
    "This is set.mm infrastructure for the semantics of arithmetic, with no "
    "Lean counterpart."
)

M = "( ( Base ` W ) ^m NN0 )"
SW = "( Satn ` W )"
BOUND = "a b f i j k n p t u v x y z"
CLASSES = "A B C F N W V X Y"
DV = [f"$d {BOUND} $."] + [f"$d {BOUND} {c} $." for c in CLASSES.split()]


def SAT(X):
    return f"( {SW} ` {X} )"


def RES(b, L):
    return f"( {b} |` ( 0 ..^ {L} ) )"


def E(b, c, L):
    return f"{RES(b, L)} = {RES(c, L)}"


def TV(b, X, f):
    return f"( {b} ( ( TValn ` W ) ` {X} ) {f} )"


def R(t):
    """Renders a tree as set.mm tokens."""
    if isinstance(t, str):
        return t
    k = t[0]
    if k == "ral":
        return f"A. {t[1]} e. {R(t[2])} {R(t[3])}"
    if k == "imp":
        return f"( {R(t[1])} -> {R(t[2])} )"
    if k == "bi":
        return f"( {R(t[1])} <-> {R(t[2])} )"
    if k == "an":
        return f"( {R(t[1])} /\\ {R(t[2])} )"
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
    raise ValueError(k)


WFF = ("ral", "imp", "bi", "an", "eq", "el", "br")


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
        if k == "ral":
            assert t[1] not in m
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
        else:
            ref = {"imp": "imbi12d", "bi": "bibi12d", "an": "anbi12d",
                   "eq": "eqeq12d", "el": "eleq12d", "res": "reseq12d"}[k]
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


def thm(label, text, concl, steps, dv=None):
    if not concl.startswith("|- "):
        concl = "|- " + concl
    return dict(label=label, lean=None, text=f"{text}  {INFRA}", hyps=[],
                concl=concl, steps=steps, dvlines=DV if dv is None else dv)


# Extended assignments agree below the next level.

def consnres():
    S = Steps()
    YM = "( Y ^m NN0 )"
    H = f"( X e. Y /\\ ( B e. {YM} /\\ C e. {YM} ) /\\ N e. NN0 )"
    N1 = "( N + 1 )"
    XB, XC = "( X Consn B )", "( X Consn C )"
    P = Ctx(S, f"( {H} /\\ {E('B', 'C', 'N')} )")
    P.add("H", "simpl", "", H)
    P.add("e", "simpr", "", E("B", "C", "N"))
    P.add("x", "simp1d", P.get("H"), "X e. Y")
    P.add("bc", "simp2d", P.get("H"), f"( B e. {YM} /\\ C e. {YM} )")
    P.add("n", "simp3d", P.get("H"), "N e. NN0")
    P.add("b", "simpld", P.get("bc"), f"B e. {YM}")
    P.add("c", "simprd", P.get("bc"), f"C e. {YM}")
    D = f"( 0 ..^ {N1} )"
    ss = S.add("fzo0ssnn0", "", f"{D} C_ NN0")
    P.add("ss", "a1i", ss, f"{D} C_ NN0")
    fns = []
    for Z, z in ((XB, "b"), (XC, "c")):
        cl = S.via("syl2anc", P.g("x", z), "consncl",
                   f"( ( X e. Y /\\ {z.upper()} e. {YM} ) -> {Z} e. {YM} )")
        fm = S.via("syl", cl, "elmapi",
                   f"( {Z} e. {YM} -> {Z} : NN0 --> Y )")
        fn = S.add("ffnd", fm)
        fns.append(S.via("syl2anc", f"{fn} {P.get('ss')}", "fnssres",
                         f"( ( {Z} Fn NN0 /\\ {D} C_ NN0 ) -> ( {Z} |` {D} ) "
                         f"Fn {D} )"))
    K = P.ext(f"k e. {D}", "k")
    lr = [S.add("fvresd", K.get("k"), f"( {K.s} -> ( ( {Z} |` {D} ) ` k ) "
                f"= ( {Z} ` k ) )") for Z in (XB, XC)]
    # The case k = 0.
    K0 = K.ext("k = 0", "k0")
    vals = []
    for Z, z in ((XB, "b"), (XC, "c")):
        f1 = S.add("fveq2d", K0.get("k0"),
                   f"( {K0.s} -> ( {Z} ` k ) = ( {Z} ` 0 ) )")
        f2 = S.via("syl2anc", K0.g("x", z), "consn0",
                   f"( ( X e. Y /\\ {z.upper()} e. {YM} ) -> ( {Z} ` 0 ) "
                   "= X )")
        vals.append(S.add("eqtrd", f"{f1} {f2}"))
    m0 = S.add("eqtr4d", " ".join(vals))
    # The case k =/= 0: k is ( k - 1 ) + 1 with ( k - 1 ) below N.
    K1 = K.ext("k =/= 0", "kn")
    kk = S.add("jca", K1.g("k", "kn"))
    k1 = S.add("sylibr", f"{kk} " + S.add(
        "fzo1fzo0n0", "", f"( k e. ( 1 ..^ {N1} ) <-> ( k e. {D} /\\ "
        "k =/= 0 ) )"))
    j1 = S.via("syl", k1, "elfzo1elm1fzo0", f"( k e. ( 1 ..^ {N1} ) -> "
               f"( k - 1 ) e. ( 0 ..^ ( {N1} - 1 ) ) )")
    nc = S.via("syl", K1.get("n"), "nn0cn", "( N e. NN0 -> N e. CC )")
    pn = S.via("syl", nc, "pncan1", "( N e. CC -> ( ( N + 1 ) - 1 ) = N )")
    oz = S.add("oveq2d", pn, f"( {K1.s} -> ( 0 ..^ ( {N1} - 1 ) ) = "
               "( 0 ..^ N ) )")
    j = S.add("eleqtrd", f"{j1} {oz}")
    j0 = S.via("syl", j, "elfzonn0", "( ( k - 1 ) e. ( 0 ..^ N ) -> "
               "( k - 1 ) e. NN0 )")
    k0 = S.via("syl", K1.get("k"), "elfzonn0", f"( k e. {D} -> k e. NN0 )")
    kc = S.via("syl", k0, "nn0cn", "( k e. NN0 -> k e. CC )")
    np = S.via("syl", kc, "npcan1", "( k e. CC -> ( ( k - 1 ) + 1 ) = k )")
    sides = []
    for Z, z in ((XB, "b"), (XC, "c")):
        Zu = z.upper()
        p = S.via("syl3anc", f"{K1.g('x', z)} {j0}", "consnp1",
                  f"( ( X e. Y /\\ {Zu} e. {YM} /\\ ( k - 1 ) e. NN0 ) -> "
                  f"( {Z} ` ( ( k - 1 ) + 1 ) ) = ( {Zu} ` ( k - 1 ) ) )")
        f = S.add("fveq2d", np, f"( {K1.s} -> ( {Z} ` ( ( k - 1 ) + 1 ) ) "
                  f"= ( {Z} ` k ) )")
        v = S.add("eqtr3d", f"{f} {p}")
        r = S.add("fvresd", j, f"( {K1.s} -> ( {RES(Zu, 'N')} ` ( k - 1 ) ) "
                  f"= ( {Zu} ` ( k - 1 ) ) )")
        sides.append((v, r))
    e = S.add("fveq1d", K1.get("e"), f"( {K1.s} -> ( {RES('B', 'N')} ` "
              f"( k - 1 ) ) = ( {RES('C', 'N')} ` ( k - 1 ) ) )")
    bc = S.add("3eqtr3d", f"{e} {sides[0][1]} {sides[1][1]}")
    m1 = S.add("3eqtr4d", f"{bc} {sides[0][0]} {sides[1][0]}")
    m = S.add("pm2.61dane", f"{m0} {m1}")
    pt = S.add("3eqtr4d", f"{m} {lr[0]} {lr[1]}")
    q = S.add("eqfnfvd", f"{fns[0]} {fns[1]} {pt}")
    S.add("ex", q)
    return thm(
        "satniconsnres",
        "If two assignments ` B ` and ` C ` agree below ` N ` , then "
        "extending both by the same value ` X ` with ~ df-consn gives "
        "assignments that agree below ` ( N + 1 ) ` .",
        f"( {H} -> ( {E('B', 'C', 'N')} -> {E(XB, XC, N1)} ) )", S.steps)



# The property proved by induction: truth depends only on the bound values
# below the level ` L ` .

def SATT(X):
    return ("fv", ("fv", "Satn", "W"), X)


def BODY(L, X, u="u", v="v", t="t"):
    D = ("ov", "0", "..^", L)
    return ("imp", ("eq", ("res", u, D), ("res", v, D)),
            ("bi", ("br", u, SATT(X), t), ("br", v, SATT(X), t)))


def QT(L, X, vs=("u", "v", "t")):
    u, v, t = vs
    return ("ral", u, M, ("ral", v, M, ("ral", t, M, BODY(L, X, u, v, t))))


def Q(L, X, vs=("u", "v", "t")):
    return R(QT(L, X, vs))


RV = ("i", "j", "k")
UVT = f"( u e. {M} /\\ v e. {M} /\\ t e. {M} )"


def QR(L, X):
    return Q(L, X, RV)


def renq(S, L, X):
    """Proves ` ( Q(L,X) <-> QR(L,X) ) ` by renaming bound variables."""
    b = BODY(L, X)
    b1, h1 = S.eqv("u", "i", b)
    b2, h2 = S.eqv("v", "j", b1)
    b3, h3 = S.eqv("t", "k", b2)
    assert R(b3) == R(BODY(L, X, *RV))
    return S.add("cbvral3vw", f"{h1} {h2} {h3}", f"( {Q(L, X)} <-> "
                 f"{QR(L, X)} )")


def ihinst(c, L, X, qk, vals, mems):
    """From the fact ` qk ` stating ` QR(L,X) ` and membership facts for
    ` vals ` , proves ` ( c -> BODY(L,X) at vals ) ` ."""
    S = c.S
    b = BODY(L, X, *RV)
    b1, h1 = S.eqv("i", vals[0], b)
    b2, h2 = S.eqv("j", vals[1], b1)
    b3, h3 = S.eqv("k", vals[2], b2)
    r = S.add("rspc3v", f"{h1} {h2} {h3}", f"( ( {vals[0]} e. {M} /\\ "
              f"{vals[1]} e. {M} /\\ {vals[2]} e. {M} ) -> ( {QR(L, X)} -> "
              f"{R(b3)} ) )")
    m = S.add("3jca", " ".join(c.get(x) for x in mems))
    return S.add("sylc", f"{m} {c.get(qk)} {r}")


def uvt(S, P, L):
    """Contexts ` ( P /\\ UVT ) ` and ` ( that /\\ E(u,v,L) ) ` ."""
    base = Ctx(S, P)
    Pu = base.ext(UVT, "uvt")
    for x, sel in (("u", "simp1d"), ("v", "simp2d"), ("t", "simp3d")):
        Pu.add(x + "m", sel, Pu.get("uvt"), f"{x} e. {M}")
    Pe = Pu.ext(E("u", "v", L), "e")
    for x in "uv":
        Pe.add(x + "t", "jca", Pe.g(x + "m", "tm"), f"( {x} e. {M} /\\ "
               f"t e. {M} )")
    return base, Pu, Pe


def gen(S, step):
    """From ` ( ( ( P /\\ UVT ) /\\ E ) -> bi ) ` proves ` ( P -> Q ) ` ."""
    return S.add("ralrimivvva", S.add("ex", step))


def drop(c, eqv, stm, X):
    """From ` eqv : ( c -> ( L <-> ( stm /\\ X ) ) ) ` gives ` ( L <-> X ) `."""
    S = c.S
    i = S.via("syl", c.get(stm), "ibar", f"( {c.f(stm)} -> ( {X} <-> ( "
              f"{c.f(stm)} /\\ {X} ) ) )")
    return S.add("bitr4d", f"{eqv} {i}")


def chain(S, du, x, dv):
    """From ` ( uS <-> Xu ) ` , ` ( Xu <-> Xv ) ` , ` ( vS <-> Xv ) ` ."""
    return S.add("bitr4d", f"{S.add('bitrd', f'{du} {x}')} {dv}")


ATOMS = [("eq", "=n"), ("ne", "=/=n"), ("lt", "<n"), ("nlt", "-.<n")]


def XATOM(c, b, f):
    a, d = TV(b, "A", f), TV(b, "C", f)
    return {"eq": f"{a} = {d}", "ne": f"{a} =/= {d}",
            "lt": f"{a} ( lt ` W ) {d}", "nlt": f"-. {a} ( lt ` W ) {d}"}[c]


def satbstmt(k, op, b, f, A="A", C="C"):
    """The statement of ~ satn<k>b for the assignments ` b ` and ` f ` ."""
    X = f"( {A} {op} {C} )"
    if k in ("an", "or"):
        con = "/\\" if k == "an" else "\\/"
        return (f"( ( W e. V /\\ {A} e. NN0 /\\ {C} e. NN0 ) -> ( {b} "
                f"{SAT(X)} {f} <-> ( {b} {SAT(A)} {f} {con} {b} {SAT(C)} "
                f"{f} ) ) )")
    return (f"( ( W e. V /\\ {A} e. NN0 /\\ {C} e. NN0 ) -> ( {b} {SAT(X)} "
            f"{f} <-> ( ( {b} e. {M} /\\ {f} e. {M} ) /\\ "
            f"{XATOM(k, b, f)} ) ) )")


def conj4(S, r):
    j1 = S.add("jca", f"{r[0]} {r[1]}")
    j2 = S.add("jca", f"{r[2]} {r[3]}")
    return S.add("jca", f"{j1} {j2}")


def ST(X, N="N"):
    return f"{X} e. ( STerm ` {N} )"


def ratom():
    S = Steps()
    P = f"( W e. V /\\ {ST('A')} /\\ {ST('C')} )"
    base, Pu, Pe = uvt(S, P, "N")
    base.add("w", "simp1", "", "W e. V")
    base.add("sa", "simp2", "", ST("A"))
    base.add("sc", "simp3", "", ST("C"))
    for X in "AC":
        base.add(X + "0", "syl", base.get("s" + X.lower()) + " " + S.add(
            "stermelnn0", "", f"( {ST(X)} -> {X} e. NN0 )"), f"{X} e. NN0")
    tv = {}
    for X in "AC":
        se = S.add("jca", Pe.g("s" + X.lower(), "e"))
        tv[X] = S.via("syl3anc", f"{Pe.g('w', 'uvt')} {se}", "tvalnreseq",
                      f"( ( W e. V /\\ {UVT} /\\ ( {ST(X)} /\\ "
                      f"{E('u', 'v', 'N')} ) ) -> {TV('u', X, 't')} = "
                      f"{TV('v', X, 't')} )")
    res = []
    for k, op in ATOMS:
        d = {}
        for x in "uv":
            e = S.via("syl3anc", Pe.g("w", "A0", "C0"), f"satn{k}b",
                      satbstmt(k, op, x, "t"))
            d[x] = drop(Pe, e, x + "t", XATOM(k, x, "t"))
        ref = {"eq": "eqeq12d", "ne": "neeq12d", "lt": "breq12d",
               "nlt": "breq12d"}[k]
        if k == "nlt":
            x = S.add("breq12d", f"{tv['A']} {tv['C']}", f"( {Pe.s} -> ( "
                      f"{XATOM('lt', 'u', 't')} <-> {XATOM('lt', 'v', 't')} "
                      ") )")
            x = S.add("notbid", x)
        else:
            x = S.add(ref, f"{tv['A']} {tv['C']}", f"( {Pe.s} -> ( "
                      f"{XATOM(k, 'u', 't')} <-> {XATOM(k, 'v', 't')} ) )")
        res.append(gen(S, chain(S, d["u"], x, d["v"])))
    conj4(S, res)
    Xs = [Q("N", f"( A {op} C )") for _, op in ATOMS]
    return thm("satniratom", "Satisfaction of atoms depends only on the "
               "bound values below the level, by ~ tvalnreseq .  Lemma for "
               "~ satniind .", f"( {P} -> ( ( {Xs[0]} /\\ {Xs[1]} ) /\\ "
               f"( {Xs[2]} /\\ {Xs[3]} ) ) )", S.steps)



def rconst():
    S = Steps()
    P = "W e. V"
    base, Pu, Pe = uvt(S, P, "N")
    base.add("w", "id", "", "W e. V")
    tb, fb = {}, {}
    for x in "uv":
        e = S.via("syl", Pe.get("w"), "satntopb", f"( W e. V -> ( {x} "
                  f"{SAT('T.n')} t <-> ( {x} e. {M} /\\ t e. {M} ) ) )")
        tb[x] = S.add("mpbird", f"{Pe.get(x + 't')} {e}")
        fb[x] = S.via("syl", Pe.get("w"), "satnbotb",
                      f"( W e. V -> -. {x} {SAT('F.n')} t )")
    r1 = gen(S, S.add("2thd", f"{tb['u']} {tb['v']}"))
    r2 = gen(S, S.add("2falsed", f"{fb['u']} {fb['v']}"))
    S.add("jca", f"{r1} {r2}")
    return thm("satnirconst", "Satisfaction of true and false does not "
               "depend on the assignments at all.  Lemma for ~ satniind .",
               f"( {P} -> ( {Q('N', 'T.n')} /\\ {Q('N', 'F.n')} ) )",
               S.steps)


BINS = [("an", "/\\n", "anbi12d"), ("or", "\\/n", "orbi12d")]


def rbin():
    S = Steps()
    AC = "( A e. NN0 /\\ C e. NN0 )"
    P0 = f"( W e. V /\\ {AC} /\\ ( {Q('N', 'A')} /\\ {Q('N', 'C')} ) )"
    P = f"( W e. V /\\ {AC} /\\ ( {QR('N', 'A')} /\\ {QR('N', 'C')} ) )"
    base, Pu, Pe = uvt(S, P, "N")
    base.add("w", "simp1", "", "W e. V")
    base.add("ac", "simp2", "", AC)
    base.add("A0", "simpld", base.get("ac"), "A e. NN0")
    base.add("C0", "simprd", base.get("ac"), "C e. NN0")
    base.add("q", "simp3", "", f"( {QR('N', 'A')} /\\ {QR('N', 'C')} )")
    base.add("qA", "simpld", base.get("q"), QR("N", "A"))
    base.add("qC", "simprd", base.get("q"), QR("N", "C"))
    ih = {}
    for X in "AC":
        r = ihinst(Pe, "N", X, "q" + X, ("u", "v", "t"), ("um", "vm", "tm"))
        ih[X] = S.add("mpd", f"{Pe.get('e')} {r}")
    res = []
    for k, op, ref in BINS:
        d = {}
        for x in "uv":
            d[x] = S.via("syl3anc", Pe.g("w", "A0", "C0"), f"satn{k}b",
                         satbstmt(k, op, x, "t"))
        x = S.add(ref, f"{ih['A']} {ih['C']}")
        res.append(gen(S, chain(S, d["u"], x, d["v"])))
    fin = S.add("jca", " ".join(res))
    ra, rc = renq(S, "N", "A"), renq(S, "N", "C")
    rr = S.add("anbi12i", f"{ra} {rc}")
    eq = S.add("3anbi3i", rr, f"( {P0} <-> {P} )")
    S.add("sylbi", f"{eq} {fin}")
    Xs = [Q("N", f"( A {op} C )") for _, op, _ in BINS]
    return thm("satnirbin", "Satisfaction of a conjunction or a disjunction "
               "depends only on the bound values below the level if this "
               "holds for the parts.  Lemma for ~ satniind .",
               f"( {P0} -> ( {Xs[0]} /\\ {Xs[1]} ) )", S.steps)


QS = [("al", "A.n", "ralbidva", "A."), ("ex", "E.n", "rexbidva", "E.")]


def rquant():
    S = Steps()
    N1 = "( N + 1 )"
    NA = "( N e. NN0 /\\ A e. NN0 )"
    P0 = f"( W e. V /\\ {NA} /\\ {Q(N1, 'A')} )"
    P = f"( W e. V /\\ {NA} /\\ {QR(N1, 'A')} )"
    BW = "( Base ` W )"
    base, Pu, Pe = uvt(S, P, "N")
    base.add("w", "simp1", "", "W e. V")
    base.add("na", "simp2", "", NA)
    base.add("n", "simpld", base.get("na"), "N e. NN0")
    base.add("A0", "simprd", base.get("na"), "A e. NN0")
    base.add("qA", "simp3", "", QR(N1, "A"))
    Pa = Pe.ext(f"a e. {BW}", "a")
    for x in "uv":
        Pa.add("c" + x, "syl2anc", Pa.g("a", x + "m") + " " + S.add(
            "consncl", "", f"( ( a e. {BW} /\\ {x} e. {M} ) -> "
            f"( a Consn {x} ) e. {M} )"), f"( a Consn {x} ) e. {M}")
    uv = S.add("jca", Pa.g("um", "vm"))
    cr = S.via("syl3anc", f"{Pa.get('a')} {uv} {Pa.get('n')}",
               "satniconsnres",
               f"( ( a e. {BW} /\\ ( u e. {M} /\\ v e. {M} ) /\\ N e. NN0 ) "
               f"-> ( {E('u', 'v', 'N')} -> "
               f"{E('( a Consn u )', '( a Consn v )', N1)} ) )")
    e1 = S.add("mpd", f"{Pa.get('e')} {cr}")
    r = ihinst(Pa, N1, "A", "qA", ("( a Consn u )", "( a Consn v )", "t"),
               ("cu", "cv", "tm"))
    ih = S.add("mpd", f"{e1} {r}")
    res = []
    for k, q, ref, qq in QS:
        d = {}
        for x in "uv":
            body = f"{qq} a e. {BW} ( a Consn {x} ) {SAT('A')} t"
            e = S.via("syl2anc", Pe.g("w", "A0"), f"satn{k}b",
                      f"( ( W e. V /\\ A e. NN0 ) -> ( {x} {SAT(f'( {q} ` A )')}"
                      f" t <-> ( ( {x} e. {M} /\\ t e. {M} ) /\\ {body} ) ) )")
            d[x] = drop(Pe, e, x + "t", body)
        x = S.add(ref, ih)
        res.append(gen(S, chain(S, d["u"], x, d["v"])))
    fin = S.add("jca", " ".join(res))
    ra = renq(S, N1, "A")
    eq = S.add("3anbi3i", ra, f"( {P0} <-> {P} )")
    S.add("sylbi", f"{eq} {fin}")
    Xs = [Q("N", f"( {q} ` A )") for _, q, _, _ in QS]
    return thm("satnirquant", "Satisfaction of a quantification depends "
               "only on the bound values below the level ` N ` if this holds "
               "for the body at the level ` ( N + 1 ) ` , by "
               "~ satniconsnres .  Lemma for ~ satniind .",
               f"( {P0} -> ( {Xs[0]} /\\ {Xs[1]} ) )", S.steps)



# Induction on semiformulas.

RR = f"{{ <. x , y >. | {Q('x', 'y')} }}"


def Mm(L, X):
    return f"<. {L} , {X} >. e. {RR}"


def rlem():
    S = Steps()
    c = "( x = N /\\ y = A )"
    sx = S.add("simpl", "", f"( {c} -> x = N )")
    sy = S.add("simpr", "", f"( {c} -> y = A )")
    new, b = S.cong(c, QT("x", "y"), {"x": ("N", sx), "y": ("A", sy)})
    assert R(new) == Q("N", "A")
    S.add("opelopabga", b, f"( ( N e. _V /\\ A e. _V ) -> ( {Mm('N', 'A')} "
          f"<-> {Q('N', 'A')} ) )")
    return thm("satnirlem", "Membership of a pair ` <. N , A >. ` in the "
               "class of pairs of a level and a code with the property "
               "proved by induction in ~ satniind .",
               f"( ( N e. _V /\\ A e. _V ) -> ( {Mm('N', 'A')} <-> "
               f"{Q('N', 'A')} ) )", S.steps)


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


def memb(S, L, C, cache):
    """Proves ` ( <. L , C >. e. RR <-> Q(L,C) ) ` ."""
    key = ("memb", L, C)
    if key in cache:
        return cache[key]
    a = setex(S, L, cache)
    b = setex(S, C, cache)
    l = S.add("satnirlem", "", f"( ( {L} e. _V /\\ {C} e. _V ) -> ( "
              f"{Mm(L, C)} <-> {Q(L, C)} ) )")
    r = S.add("mp2an", f"{a} {b} {l}")
    cache[key] = r
    return r


def nn0of(S, step, X, n):
    ss = S.add("sformss", "", f"( SForm ` {n} ) C_ NN0")
    i = S.add("sseli", ss, f"( {X} e. ( SForm ` {n} ) -> {X} e. NN0 )")
    return S.add("syl", f"{step} {i}")


G1 = ("n e. NN0", "a e. ( STerm ` n )", "b e. ( STerm ` n )")
G3 = ("n e. NN0", "a e. ( SForm ` n )", "b e. ( SForm ` n )")
G4 = ("n e. NN0", "a e. ( SForm ` ( n + 1 ) )")
WV = "W e. V"


def rind():
    S = Steps()
    cache = {}

    def mb(L, C):
        return memb(S, L, C, cache)
    N1 = "( n + 1 )"
    # Atoms.
    ctx = (WV, G1)
    w = proj(S, ctx, [0], cache)
    sa = proj(S, ctx, [1, 1], cache)
    sb = proj(S, ctx, [1, 2], cache)
    ats = [f"( a {o} b )" for _, o in ATOMS]
    QA = (f"( ( {Q('n', ats[0])} /\\ {Q('n', ats[1])} ) /\\ ( "
          f"{Q('n', ats[2])} /\\ {Q('n', ats[3])} ) )")
    g = S.via("syl3anc", f"{w} {sa} {sb}", "satniratom",
              f"( ( W e. V /\\ a e. ( STerm ` n ) /\\ b e. ( STerm ` n ) ) "
              f"-> {QA} )")
    m = [mb("n", C) for C in ats]
    m1 = S.add("anbi12i", f"{m[0]} {m[1]}")
    m2 = S.add("anbi12i", f"{m[2]} {m[3]}")
    mm = S.add("anbi12i", f"{m1} {m2}")
    r = S.add("sylibr", f"{g} {mm}")
    h1 = S.add("ralrimivvva", r)
    # Constants.
    QC = f"( {Q('n', 'T.n')} /\\ {Q('n', 'F.n')} )"
    c = S.add("satnirconst", "", f"( W e. V -> {QC} )")
    c2 = S.add("adantr", c, f"( ( W e. V /\\ n e. NN0 ) -> {QC} )")
    mm = S.add("anbi12i", f"{mb('n', 'T.n')} {mb('n', 'F.n')}")
    r = S.add("sylibr", f"{c2} {mm}")
    h2 = S.add("ralrimiva", r)
    # Binary connectives.
    ctx = ((WV, G3), (Q("n", "a"), Q("n", "b")))
    w = proj(S, ctx, [0, 0], cache)
    a = nn0of(S, proj(S, ctx, [0, 1, 1], cache), "a", "n")
    b = nn0of(S, proj(S, ctx, [0, 1, 2], cache), "b", "n")
    ab = S.add("jca", f"{a} {b}")
    ih = proj(S, ctx, [1], cache)
    bs = [f"( a {o} b )" for _, o, _ in BINS]
    g = S.via("syl3anc", f"{w} {ab} {ih}", "satnirbin",
              f"( ( W e. V /\\ ( a e. NN0 /\\ b e. NN0 ) /\\ ( "
              f"{Q('n', 'a')} /\\ {Q('n', 'b')} ) ) -> ( {Q('n', bs[0])} "
              f"/\\ {Q('n', bs[1])} ) )")
    e = S.add("ex", g)
    b1 = S.add("anbi12i", f"{mb('n', 'a')} {mb('n', 'b')}")
    b2 = S.add("anbi12i", f"{mb('n', bs[0])} {mb('n', bs[1])}")
    bb = S.add("imbi12i", f"{b1} {b2}")
    r = S.add("sylibr", f"{e} {bb}")
    h3 = S.add("ralrimivvva", r)
    # Quantifiers.
    ctx = ((WV, G4), Q(N1, "a"))
    w = proj(S, ctx, [0, 0], cache)
    n = proj(S, ctx, [0, 1, 0], cache)
    a = nn0of(S, proj(S, ctx, [0, 1, 1], cache), "a", N1)
    na = S.add("jca", f"{n} {a}")
    ih = proj(S, ctx, [1], cache)
    us = [f"( {q} ` a )" for _, q, _, _ in QS]
    g = S.via("syl3anc", f"{w} {na} {ih}", "satnirquant",
              f"( ( W e. V /\\ ( n e. NN0 /\\ a e. NN0 ) /\\ {Q(N1, 'a')} ) "
              f"-> ( {Q('n', us[0])} /\\ {Q('n', us[1])} ) )")
    e = S.add("ex", g)
    b2 = S.add("anbi12i", f"{mb('n', us[0])} {mb('n', us[1])}")
    bb = S.add("imbi12i", f"{mb(N1, 'a')} {b2}")
    r = S.add("sylibr", f"{e} {bb}")
    h4 = S.add("ralrimivva", r)
    # The induction principle.
    k1 = S.add("jca", f"{h1} {h2}")
    k2 = S.add("jca", f"{h3} {h4}")
    k = S.add("jca", f"{k1} {k2}")
    G = f"A. n e. NN0 A. p e. ( SForm ` n ) {Mm('n', 'p')}"
    ind = S.add("sformind", "", (
        f"( ( ( A. n e. NN0 A. a e. ( STerm ` n ) A. b e. ( STerm ` n ) "
        f"( ( {Mm('n', ats[0])} /\\ {Mm('n', ats[1])} ) /\\ ( "
        f"{Mm('n', ats[2])} /\\ {Mm('n', ats[3])} ) ) /\\ A. n e. NN0 ( "
        f"{Mm('n', 'T.n')} /\\ {Mm('n', 'F.n')} ) ) /\\ ( A. n e. NN0 "
        f"A. a e. ( SForm ` n ) A. b e. ( SForm ` n ) ( ( {Mm('n', 'a')} "
        f"/\\ {Mm('n', 'b')} ) -> ( {Mm('n', bs[0])} /\\ {Mm('n', bs[1])} "
        f") ) /\\ A. n e. NN0 A. a e. ( SForm ` ( n + 1 ) ) ( "
        f"{Mm(N1, 'a')} -> ( {Mm('n', us[0])} /\\ {Mm('n', us[1])} ) ) ) "
        f") -> {G} )"))
    gall = S.add("syl", f"{k} {ind}")
    # Specialize to N and A.
    P2 = "( W e. V /\\ A e. ( SForm ` N ) )"
    g1 = S.add("adantr", gall, f"( {P2} -> {G} )")
    ap = S.add("simpr", "", f"( {P2} -> A e. ( SForm ` N ) )")
    n1 = S.via("syl", ap, "sfnegdm", "( A e. ( SForm ` N ) -> N e. NN0 )")
    e0 = S.add("id", "", "( n = N -> n = N )")
    e1 = S.add("fveq2d", e0, "( n = N -> ( SForm ` n ) = ( SForm ` N ) )")
    e2 = S.add("opeq1d", e0, "( n = N -> <. n , p >. = <. N , p >. )")
    e3 = S.add("eleq1d", e2, f"( n = N -> ( {Mm('n', 'p')} <-> "
               f"{Mm('N', 'p')} ) )")
    GN = f"A. p e. ( SForm ` N ) {Mm('N', 'p')}"
    e4 = S.add("raleqbidv", f"{e1} {e3}", f"( n = N -> ( A. p e. ( SForm "
               f"` n ) {Mm('n', 'p')} <-> {GN} ) )")
    r1 = S.add("rspcv", e4, f"( N e. NN0 -> ( {G} -> {GN} ) )")
    r2 = S.add("sylc", f"{n1} {g1} {r1}")
    o = S.add("opeq2", "", "( p = A -> <. N , p >. = <. N , A >. )")
    q = S.add("eleq1d", o, f"( p = A -> ( {Mm('N', 'p')} <-> "
              f"{Mm('N', 'A')} ) )")
    r4 = S.add("rspcv", q, f"( A e. ( SForm ` N ) -> ( {GN} -> "
               f"{Mm('N', 'A')} ) )")
    r5 = S.add("sylc", f"{ap} {r2} {r4}")
    nv = S.add("elexd", n1)
    av = S.add("elexd", ap)
    l = S.via("syl2anc", f"{nv} {av}", "satnirlem",
              f"( ( N e. _V /\\ A e. _V ) -> ( {Mm('N', 'A')} <-> "
              f"{Q('N', 'A')} ) )")
    S.add("mpbid", f"{r5} {l}")
    return thm("satniind", "Satisfaction of a semiformula with ` N ` bound "
               "variables depends only on the values of the bound "
               "assignments below ` N ` .  The proof is by induction with "
               "~ sformind .", f"( {P2} -> {Q('N', 'A')} )", S.steps)



# Consequences.

def MB(X):
    return f"{X} e. {M}"


def reseq():
    S = Steps()
    BCF = f"( {MB('B')} /\\ {MB('C')} /\\ {MB('F')} )"
    H = f"( {BCF} /\\ {E('B', 'C', 'N')} )"
    P = f"( W e. V /\\ A e. ( SForm ` N ) /\\ {H} )"
    c = Ctx(S, P)
    c.add("w", "simp1", "", "W e. V")
    c.add("a", "simp2", "", "A e. ( SForm ` N )")
    c.add("h", "simp3", "", H)
    c.add("B", "simpld", c.get("h"), BCF)
    c.add("e", "simprd", c.get("h"), E("B", "C", "N"))
    q = S.via("syl2anc", c.g("w", "a"), "satniind",
              f"( ( W e. V /\\ A e. ( SForm ` N ) ) -> {Q('N', 'A')} )")
    c.put("q", Q("N", "A"), q)
    b = BODY("N", "A")
    b1, h1 = S.eqv("u", "B", b)
    b2, h2 = S.eqv("v", "C", b1)
    b3, h3 = S.eqv("t", "F", b2)
    r = S.add("rspc3v", f"{h1} {h2} {h3}", f"( {BCF} -> ( {Q('N', 'A')} -> "
              f"{R(b3)} ) )")
    i = S.add("sylc", f"{c.get('B')} {q} {r}")
    S.add("mpd", f"{c.get('e')} {i}")
    return thm("satnireseq", "Two bound assignments that agree below the "
               "level ` N ` of a semiformula ` A ` satisfy it with the same "
               "free assignment equally.", f"( {P} -> ( B {SAT('A')} F <-> "
               f"C {SAT('A')} F ) )", S.steps)


def sform0():
    S = Steps()
    BCF = f"( {MB('B')} /\\ {MB('C')} /\\ {MB('F')} )"
    P = f"( W e. V /\\ A e. ( SForm ` 0 ) /\\ {BCF} )"
    z = S.add("fzo0", "", "( 0 ..^ 0 ) = (/)")
    sides = []
    for X in "BC":
        r1 = S.add("reseq2i", z, f"{RES(X, '0')} = ( {X} |` (/) )")
        r2 = S.add("res0", "", f"( {X} |` (/) ) = (/)")
        sides.append(S.add("eqtri", f"{r1} {r2}"))
    e = S.add("eqtr4i", " ".join(sides))
    ea = S.add("a1i", e, f"( {P} -> {E('B', 'C', '0')} )")
    h = S.add("jca", S.add("simp3", "", f"( {P} -> {BCF} )") + " " + ea)
    w = S.add("simp1", "", f"( {P} -> W e. V )")
    a = S.add("simp2", "", f"( {P} -> A e. ( SForm ` 0 ) )")
    S.via("syl3anc", f"{w} {a} {h}", "satnireseq",
          f"( ( W e. V /\\ A e. ( SForm ` 0 ) /\\ ( {BCF} /\\ "
          f"{E('B', 'C', '0')} ) ) -> ( B {SAT('A')} F <-> C {SAT('A')} F ) )")
    return thm("satnisform0", "Satisfaction of a formula without unbound "
               "indices does not depend on the bound assignment, by "
               "~ satnireseq .", f"( {P} -> ( B {SAT('A')} F <-> "
               f"C {SAT('A')} F ) )", S.steps)


def modn0():
    S = Steps()
    P = f"( W e. V /\\ A e. ( SForm ` 0 ) /\\ {MB('B')} )"
    c = Ctx(S, P)
    c.add("w", "simp1", "", "W e. V")
    c.add("a", "simp2", "", "A e. ( SForm ` 0 )")
    c.add("B", "simp3", "", MB("B"))
    ALL2 = f"A. b e. {M} A. f e. {M} b {SAT('A')} f"
    G = f"A. f e. {M} B {SAT('A')} f"
    ms = S.via("syl2anc", c.g("w", "a"), "modnsform",
               f"( ( W e. V /\\ A e. ( SForm ` 0 ) ) -> ( W |=n A <-> "
               f"{ALL2} ) )")
    cb = c.ext(MB("b"), "b")
    cf = cb.ext(MB("f"), "f")
    m3 = S.add("3jca", cf.g("b", "B", "f"))
    i = S.via("syl3anc", f"{cf.g('w', 'a')} {m3}", "satnisform0",
              f"( ( W e. V /\\ A e. ( SForm ` 0 ) /\\ ( {MB('b')} /\\ "
              f"{MB('B')} /\\ {MB('f')} ) ) -> ( b {SAT('A')} f <-> "
              f"B {SAT('A')} f ) )")
    r1 = S.add("ralbidva", i)
    r2 = S.add("ralbidva", r1, f"( {P} -> ( {ALL2} <-> A. b e. {M} {G} ) )")
    ne = S.via("syl", c.get("B"), "ne0i", f"( {MB('B')} -> {M} =/= (/) )")
    rz = S.via("syl", ne, "r19.3rzv", f"( {M} =/= (/) -> ( {G} <-> "
               f"A. b e. {M} {G} ) )")
    S.add("bitr4d", S.add("bitrd", f"{ms} {r2}") + " " + rz)
    return thm("satnimodn0", "A formula without unbound indices is true in "
               "` W ` exactly when every free assignment satisfies it "
               "together with one fixed bound assignment ` B ` .",
               f"( {P} -> ( W |=n A <-> {G} ) )", S.steps)


PF = f"( W e. V /\\ A e. ( SForm ` N ) /\\ ( {MB('B')} /\\ {MB('F')} ) )"
SA = f"B {SAT('A')} F"
SN = f"B {SAT('( FNeg ` A )')} F"


def fneg(S):
    return S.add("satnfneg", "", f"( {PF} -> ( {SN} <-> -. {SA} ) )")


def exmid():
    S = Steps()
    o = S.add("orbi2d", fneg(S), f"( {PF} -> ( ( {SA} \\/ {SN} ) <-> ( "
              f"{SA} \\/ -. {SA} ) ) )")
    S.add("mpbiri", S.add("exmid", "", f"( {SA} \\/ -. {SA} )") + " " + o)
    return thm("satniexmid", "Excluded middle for satisfaction: a pair of "
               "assignments satisfies a semiformula or its negation "
               "~ df-fneg , by ~ satnfneg .",
               f"( {PF} -> ( {SA} \\/ {SN} ) )", S.steps)


def con():
    S = Steps()
    o = S.add("anbi2d", fneg(S), f"( {PF} -> ( ( {SA} /\\ {SN} ) <-> ( "
              f"{SA} /\\ -. {SA} ) ) )")
    S.add("mtbiri", S.add("pm3.24", "", f"-. ( {SA} /\\ -. {SA} )") + " " + o)
    return thm("satnicon", "Consistency of satisfaction: no pair of "
               "assignments satisfies both a semiformula and its negation "
               "~ df-fneg , by ~ satnfneg .",
               f"( {PF} -> -. ( {SA} /\\ {SN} ) )", S.steps)


def modncon():
    S = Steps()
    BW = "( Base ` W )"
    FA = "( FNeg ` A )"
    P = f"( W e. V /\\ {BW} =/= (/) /\\ A e. ( SForm ` N ) )"
    T = f"( W |=n A /\\ W |=n {FA} )"
    c = Ctx(S, P)
    c.add("w", "simp1", "", "W e. V")
    c.add("ne", "simp2", "", f"{BW} =/= (/)")
    c.add("a", "simp3", "", "A e. ( SForm ` N )")
    c.add("fa", "syl", c.get("a") + " " + S.add(
        "sfnegcl", "", f"( A e. ( SForm ` N ) -> {FA} e. ( SForm ` N ) )"),
        f"{FA} e. ( SForm ` N )")
    # The set of assignments is not empty.
    m0 = S.add("mp2an", S.add("fvex", "", f"{BW} e. _V") + " " +
               S.add("nn0ex", "") + " " +
               S.add("map0g", "", f"( ( {BW} e. _V /\\ NN0 e. _V ) -> ( "
                     f"{M} = (/) <-> ( {BW} = (/) /\\ NN0 =/= (/) ) ) )"))
    n1 = S.add("neneqd", c.get("ne"))
    n2 = S.add("intnanrd", n1, f"( {P} -> -. ( {BW} = (/) /\\ "
               "NN0 =/= (/) ) )")
    n3 = S.add("neqned", S.add("sylnibr", f"{n2} {m0}"))
    ex = S.add("sylib", n3 + " " + S.add("n0", "", f"( {M} =/= (/) <-> "
               f"E. z z e. {M} )"))
    # A contradiction for one assignment ` z ` .
    cz = c.ext(MB("z"), "z")
    ct = cz.ext(T, "T")
    sats = []
    for X, Xk in (("A", "a"), (FA, "fa")):
        ms = S.via("syl2anc", ct.g("w", Xk), "modnsform",
                   f"( ( W e. V /\\ {X} e. ( SForm ` N ) ) -> ( W |=n {X} "
                   f"<-> A. b e. {M} A. f e. {M} b {SAT(X)} f ) )")
        t = S.add("simpld" if X == "A" else "simprd", ct.get("T"))
        al = S.add("mpbid", f"{t} {ms}")
        i1 = S.add("id", "", "( b = z -> b = z )")
        i2 = S.add("id", "", "( f = z -> f = z )")
        h1 = S.add("breq1d", i1, f"( b = z -> ( b {SAT(X)} f <-> "
                   f"z {SAT(X)} f ) )")
        h2 = S.add("breq2d", i2, f"( f = z -> ( z {SAT(X)} f <-> "
                   f"z {SAT(X)} z ) )")
        rs = S.add("rspc2v", f"{h1} {h2}", f"( ( {MB('z')} /\\ {MB('z')} ) "
                   f"-> ( A. b e. {M} A. f e. {M} b {SAT(X)} f -> "
                   f"z {SAT(X)} z ) )")
        zz = S.add("jca", ct.g("z", "z"))
        sats.append(S.add("sylc", f"{zz} {al} {rs}"))
    both = S.add("jca", " ".join(sats))
    zz = S.add("jca", ct.g("z", "z"))
    nb = S.via("syl3anc", f"{ct.g('w', 'a')} {zz}", "satnicon",
               f"( ( W e. V /\\ A e. ( SForm ` N ) /\\ ( {MB('z')} /\\ "
               f"{MB('z')} ) ) -> -. ( z {SAT('A')} z /\\ "
               f"z {SAT(FA)} z ) )")
    nt = S.add("pm2.65da", f"{both} {nb}")
    e = S.add("exlimdv", S.add("ex", nt), f"( {P} -> ( E. z z e. {M} -> "
              f"-. {T} ) )")
    S.add("mpd", f"{ex} {e}")
    return thm("satnimodncon", "Consistency of truth: in a structure with "
               "a nonempty base set, a semiformula and its negation "
               "~ df-fneg are not both true.",
               f"( {P} -> -. {T} )", S.steps)


ALL = [consnres(), ratom(), rconst(), rbin(), rquant(), rlem(), rind(),
       reseq(), sform0(), modn0(), exmid(), con(), modncon()]
