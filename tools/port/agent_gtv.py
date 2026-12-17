"""Semantics of terms of arithmetic: the extension ` Consn ` of an
assignment of bound variables, the value ` TValn ` of a term code in a
structure, its equations at each term constructor, closure in a semiring
and independence of the bound values at or above the level of a
semiterm."""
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
    if k == "mpo":
        return (f"( {t[1]} e. {R(t[2])} , {t[3]} e. {R(t[4])} |-> "
                f"{R(t[5])} )")
    raise ValueError(k)


def sub(t, m):
    """Replaces subterms whose rendering is a key of ` m ` ."""
    if R(t) in m:
        return m[R(t)]
    if isinstance(t, str):
        return t
    if t[0] == "mpo":
        return ("mpo", t[1], sub(t[2], m), t[3], sub(t[4], m),
                sub(t[5], m))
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
        if k == "mpo":
            res = [self.cong(ctx, p, m) for p in (t[2], t[4], t[5])]
            if all(s is None for _, s in res):
                return t, None
            new = ("mpo", t[1], res[0][0], t[3], res[1][0], res[2][0])
            if res[0][1] is None and res[1][1] is None:
                return new, self.add("mpoeq3dv", res[2][1],
                                     self.eqf(ctx, t, new))
            names = [s or self.same(ctx, p)
                     for p, (_, s) in zip((t[2], t[4], t[5]), res)]
            return new, self.add("mpoeq123dv", " ".join(names),
                                 self.eqf(ctx, t, new))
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

    def exists(self, ctx, t):
        """Proves ` ( ctx -> t e. _V ) ` for an if tree of values."""
        if isinstance(t, tuple) and t[0] == "if":
            a = self.exists(ctx, t[2])
            b = self.exists(ctx, t[3])
            return self.add("ifexd", f"{a} {b}", f"( {ctx} -> {R(t)} e. _V )")
        if t == "(/)":
            return self.a1(ctx, "0ex", "(/) e. _V")
        kind = {"fv": "fvexd", "ov": "ovexd"}[t[0]]
        return self.add(kind, "", f"( {ctx} -> {R(t)} e. _V )")


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem with no Lean counterpart."""
    if not concl.startswith("|- "):
        concl = "|- " + concl
    out = dict(label=label, lean=None, module=MOD, text=f"{text}  {INFRA}",
               hyps=[], concl=concl, steps=steps)
    if dv:
        out["dvlines"] = dv
    return out


def numne(S, a, b):
    """Adds steps proving ` a =/= b ` for distinct numerals up to 5."""
    lo, hi = min(a, b), max(a, b)
    lt = "0lt1" if (lo, hi) == (0, 1) else (
        f"{hi}pos" if lo == 0 else f"{lo}lt{hi}")
    s1 = S.add(lt, "")
    s2 = S.add(f"{lo}re", "")
    s = S.add("ltneii", f"{s2} {s1}")
    if a > b:
        s = S.add("necomi", s)
    return s


# Consn.

CONSB = "if ( k = 0 , A , ( B ` ( k - 1 ) ) )"
CONSM = f"( k e. NN0 |-> {CONSB} )"
DFCONS = ("|- Consn = ( a e. _V , b e. _V |-> ( k e. NN0 |-> if ( k = 0 , "
          "a , ( b ` ( k - 1 ) ) ) ) )")
CONSDV = ["$d a b k $.", "$d a b k A $.", "$d a b k B $."]


def consnval(V="V", W="W"):
    P = f"( A e. {V} /\\ B e. {W} )"
    S = Steps()
    Q = "( a = A /\\ b = B )"
    sa = S.add("simpl", "", f"( {Q} -> a = A )")
    sb = S.add("simpr", "", f"( {Q} -> b = B )")
    e1 = S.add("fveq1d", sb, f"( {Q} -> ( b ` ( k - 1 ) ) = "
               "( B ` ( k - 1 ) ) )")
    e2 = S.add("ifeq12d", f"{sa} {e1}", f"( {Q} -> if ( k = 0 , a , ( b ` "
               f"( k - 1 ) ) ) = {CONSB} )")
    e3 = S.add("mpteq2dv", e2, f"( {Q} -> ( k e. NN0 |-> if ( k = 0 , a , "
               f"( b ` ( k - 1 ) ) ) ) = {CONSM} )")
    d = S.add("df-consn", "", DFCONS)
    ov = S.add("ovmpoga", f"{e3} {d}",
               f"( ( A e. _V /\\ B e. _V /\\ {CONSM} e. _V ) -> "
               f"( A Consn B ) = {CONSM} )")
    a = S.add("simpl", "", f"( {P} -> A e. {V} )")
    a = S.add("elexd", a)
    b = S.add("simpr", "", f"( {P} -> B e. {W} )")
    b = S.add("elexd", b)
    n = S.add("nn0ex", "")
    m = S.add("mptex", n, f"{CONSM} e. _V")
    m = S.add("a1i", m, f"( {P} -> {CONSM} e. _V )")
    S.add("syl3anc", f"{a} {b} {m} {ov}")
    return S.steps, f"( {P} -> ( A Consn B ) = {CONSM} )"


def consnthms():
    out = []
    steps, concl = consnval()
    out.append(thm("consnval", "The extension ~ df-consn of the assignment "
                   "` B ` by the value ` A ` , as a function on ` NN0 ` .",
                   concl, steps, CONSDV + ["$d k V $.", "$d k W $."]))
    # Value at zero.
    P = "( A e. V /\\ B e. W )"
    S = Steps()
    h1 = S.add("consnval", "", f"( {P} -> ( A Consn B ) = {CONSM} )")
    Q = f"( {P} /\\ k = 0 )"
    sk = S.add("simpr", "", f"( {Q} -> k = 0 )")
    h2 = S.add("iftrued", sk, f"( {Q} -> {CONSB} = A )")
    h3 = S.a1(P, "0nn0", "0 e. NN0")
    h4 = S.add("simpl", "", f"( {P} -> A e. V )")
    S.add("fvmptd", f"{h1} {h2} {h3} {h4}",
          f"( {P} -> ( ( A Consn B ) ` 0 ) = A )")
    out.append(thm("consn0", "The extension ~ df-consn of an assignment by "
                   "the value ` A ` takes the value ` A ` at index zero.",
                   f"( {P} -> ( ( A Consn B ) ` 0 ) = A )", S.steps,
                   ["$d k A $.", "$d k B $.", "$d k V $.", "$d k W $."]))
    # Value at a successor.
    P = "( A e. V /\\ B e. W /\\ K e. NN0 )"
    S = Steps()
    a = S.add("simp1", "", f"( {P} -> A e. V )")
    b = S.add("simp2", "", f"( {P} -> B e. W )")
    kk = S.add("simp3", "", f"( {P} -> K e. NN0 )")
    h1 = S.via("syl2anc", f"{a} {b}", "consnval",
               f"( ( A e. V /\\ B e. W ) -> ( A Consn B ) = {CONSM} )")
    Q = f"( {P} /\\ k = ( K + 1 ) )"
    sk = S.add("simpr", "", f"( {Q} -> k = ( K + 1 ) )")
    nn = S.via("syl", kk, "nn0p1nn", "( K e. NN0 -> ( K + 1 ) e. NN )")
    ne = S.via("syl", nn, "nnne0", "( ( K + 1 ) e. NN -> ( K + 1 ) =/= 0 )")
    ne = S.add("adantr", ne, f"( {Q} -> ( K + 1 ) =/= 0 )")
    ne = S.add("eqnetrd", f"{sk} {ne}")
    ne = S.add("neneqd", ne)
    i = S.add("iffalsed", ne, f"( {Q} -> {CONSB} = ( B ` ( k - 1 ) ) )")
    km = S.add("oveq1d", sk, f"( {Q} -> ( k - 1 ) = ( ( K + 1 ) - 1 ) )")
    kc = S.add("nn0cnd", S.add("adantr", kk, f"( {Q} -> K e. NN0 )"))
    pc = S.via("syl", kc, "pncan1", "( K e. CC -> ( ( K + 1 ) - 1 ) = K )")
    km = S.add("eqtrd", f"{km} {pc}")
    f = S.add("fveq2d", km, f"( {Q} -> ( B ` ( k - 1 ) ) = ( B ` K ) )")
    h2 = S.add("eqtrd", f"{i} {f}")
    h3 = S.via("syl", kk, "peano2nn0", "( K e. NN0 -> ( K + 1 ) e. NN0 )")
    h4 = S.add("fvexd", "", f"( {P} -> ( B ` K ) e. _V )")
    S.add("fvmptd", f"{h1} {h2} {h3} {h4}",
          f"( {P} -> ( ( A Consn B ) ` ( K + 1 ) ) = ( B ` K ) )")
    out.append(thm("consnp1", "The extension ~ df-consn of an assignment "
                   "` B ` takes at index ` K + 1 ` the value of ` B ` at "
                   "` K ` .",
                   f"( {P} -> ( ( A Consn B ) ` ( K + 1 ) ) = ( B ` K ) )",
                   S.steps, ["$d k A $.", "$d k B $.", "$d k K $.",
                             "$d k V $.", "$d k W $."]))
    # Closure.
    M = "( X ^m NN0 )"
    P = f"( A e. X /\\ B e. {M} )"
    S = Steps()
    h = S.add("consnval", "", f"( {P} -> ( A Consn B ) = {CONSM} )")
    Q = f"( {P} /\\ k e. NN0 )"
    t = S.add("simplll", "", f"( ( {Q} /\\ k = 0 ) -> A e. X )")
    R0 = f"( {Q} /\\ -. k = 0 )"
    bm = S.add("simpllr", "", f"( {R0} -> B e. {M} )")
    bf = S.via("syl", bm, "elmapi", f"( B e. {M} -> B : NN0 --> X )")
    k0 = S.add("simplr", "", f"( {R0} -> k e. NN0 )")
    kn = S.add("neqned", S.add("simpr", "", f"( {R0} -> -. k = 0 )"))
    kj = S.add("jca", f"{k0} {kn}")
    kp = S.add("sylibr", f"{kj} " + S.add("elnnne0", "",
               "( k e. NN <-> ( k e. NN0 /\\ k =/= 0 ) )"))
    km = S.via("syl", kp, "nnm1nn0", "( k e. NN -> ( k - 1 ) e. NN0 )")
    e = S.add("ffvelcdmd", f"{bf} {km}")
    ic = S.add("ifclda", f"{t} {e}", f"( {Q} -> {CONSB} e. X )")
    fm = S.add("fmptd", f"{ic} " + S.add("eqid", "", f"{CONSM} = {CONSM}"),
               f"( {P} -> {CONSM} : NN0 --> X )")
    xm = S.add("simpr", "", f"( {P} -> B e. {M} )")
    xv = S.via("syl", xm, "elmapex",
               f"( B e. {M} -> ( X e. _V /\\ NN0 e. _V ) )")
    xv = S.add("simpld", xv)
    nv = S.a1(P, "nn0ex", "NN0 e. _V")
    el = S.add("elmapdd", f"{xv} {nv} {fm}", f"( {P} -> {CONSM} e. {M} )")
    S.add("eqeltrd", f"{h} {el}")
    out.append(thm("consncl", "The extension ~ df-consn of an assignment "
                   "of values in ` X ` by a value in ` X ` is an assignment "
                   "of values in ` X ` .",
                   f"( {P} -> ( A Consn B ) e. {M} )", S.steps,
                   ["$d k A $.", "$d k B $.", "$d k X $."]))
    return out


# TValn.

MW = ("ov", ("fv", "Base", "w"), "^m", "NN0")
CT = ("fv", "CTag", "x")
GA = ("ov", "b", ("fv", "g", ("fv", "CFst", "x")), "f")
GB = ("ov", "b", ("fv", "g", ("fv", "CSnd", "x")), "f")
IF = ("if", ("eq", CT, "0"), ("fv", "b", ("fv", "CArg", "x")),
      ("if", ("eq", CT, "1"), ("fv", "f", ("fv", "CArg", "x")),
       ("if", ("eq", "x", "0n"), ("fv", "0g", "w"),
        ("if", ("eq", "x", "1n"), ("fv", "1r", "w"),
         ("if", ("eq", CT, "4"), ("ov", GA, ("fv", "+g", "w"), GB),
          ("if", ("eq", CT, "5"), ("ov", GA, ("fv", ".r", "w"), GB),
           "(/)"))))))
BODY = ("mpo", "b", MW, "f", MW, IF)


def mpo(body):
    return f"( x e. _V , g e. _V |-> {R(body)} )"


def frecs(body):
    return f"frecs ( < , NN0 , {mpo(body)} )"


DFTV = f"|- TValn = ( w e. _V |-> {frecs(BODY)} )"
BW = sub(BODY, {"w": "W"})
FRW = frecs(BW)
GW = mpo(BW)
TV = "( TValn ` W )"
M = "( ( Base ` W ) ^m NN0 )"
TVDV = ["$d b f g x $.", "$d b f g x N $.", "$d b f g x V $.",
        "$d b f g x W $."]


def res(F, N):
    return f"( {F} |` ( 0 ..^ {N} ) )"


def tvalnfrecs():
    P = "W e. V"
    S = Steps()
    df = S.a1(P, "df-tvaln", DFTV[3:])
    Q = f"( {P} /\\ w = W )"
    sw = S.add("simpr", "", f"( {Q} -> w = W )")
    C1, sc = S.cong(Q, BODY, {"w": ("W", sw)})
    assert R(C1) == R(BW)
    me = S.add("mpoeq3dv", sc, f"( {Q} -> {mpo(BODY)} = {GW} )")
    r = S.add("eqidd", "", f"( {Q} -> < = < )")
    a = S.add("eqidd", "", f"( {Q} -> NN0 = NN0 )")
    fe = S.via("syl3anc", f"{r} {a} {me}", "frecseq123",
               f"( ( < = < /\\ NN0 = NN0 /\\ {mpo(BODY)} = {GW} ) -> "
               f"{frecs(BODY)} = {FRW} )")
    wv = S.add("elexd", S.add("id", "", f"( {P} -> {P} )"))
    e = S.add("eqid", "", f"{FRW} = {FRW}")
    fn = S.add("nn0frecs1", e)
    nx = S.add("nn0ex", "")
    fx = S.add("fnex", "", f"( ( {FRW} Fn NN0 /\\ NN0 e. _V ) -> "
               f"{FRW} e. _V )")
    x = S.add("mp2an", f"{fn} {nx} {fx}")
    xe = S.add("a1i", x, f"( {P} -> {FRW} e. _V )")
    S.add("fvmptd", f"{df} {fe} {wv} {xe}", f"( {P} -> {TV} = {FRW} )")
    return thm("tvalnfrecs", "The value ~ df-tvaln of terms in the "
               "structure ` W ` is a function defined by recursion over all "
               "smaller codes.", f"( {P} -> {TV} = {FRW} )", S.steps,
               ["$d b f g w x $.", "$d b f g w x V $.", "$d b f g w x W $."])


def tvalnfn():
    P = "W e. V"
    S = Steps()
    fr = S.add("tvalnfrecs", "", f"( {P} -> {TV} = {FRW} )")
    e = S.add("eqid", "", f"{FRW} = {FRW}")
    fn = S.add("nn0frecs1", e)
    b = S.add("fneq1d", fr, f"( {P} -> ( {TV} Fn NN0 <-> {FRW} Fn NN0 ) )")
    S.add("mpbiri", f"{fn} {b}")
    return thm("tvalnfn", "The value ~ df-tvaln of terms in the structure "
               "` W ` is a function on ` NN0 ` .", f"( {P} -> {TV} Fn NN0 )",
               S.steps, ["$d b f g x $.", "$d b f g x V $.",
                         "$d b f g x W $."])


def unfolded(N):
    """The value of ` ( TValn `` W ) ` at ` N ` , a function of two
    arguments."""
    return sub(BW, {"x": N, "g": res(TV, N)})


def tvalnval():
    P = "( W e. V /\\ N e. NN0 )"
    S = Steps()
    w = S.add("simpl", "", f"( {P} -> W e. V )")
    n = S.add("simpr", "", f"( {P} -> N e. NN0 )")
    fr = S.via("syl", w, "tvalnfrecs", f"( W e. V -> {TV} = {FRW} )")
    a = S.add("fveq1d", fr, f"( {P} -> ( {TV} ` N ) = ( {FRW} ` N ) )")
    e = S.add("eqid", "", f"{FRW} = {FRW}")
    HF = res(FRW, "N")
    H = res(TV, "N")
    b0 = S.add("nn0frecs2", e, f"( N e. NN0 -> ( {FRW} ` N ) = "
               f"( N {GW} {HF} ) )")
    b = S.add("syl", f"{n} {b0}")
    frc = S.add("eqcomd", fr)
    r = S.add("reseq1d", frc, f"( {P} -> {HF} = {H} )")
    o = S.add("oveq2d", r, f"( {P} -> ( N {GW} {HF} ) = ( N {GW} {H} ) )")
    ctx = f"( x = N /\\ g = {H} )"
    sx = S.add("simpl", "", f"( {ctx} -> x = N )")
    sg = S.add("simpr", "", f"( {ctx} -> g = {H} )")
    D, cs = S.cong(ctx, BW, {"x": ("N", sx), "g": (H, sg)})
    assert R(D) == R(unfolded("N"))
    gi = S.add("eqid", "", f"{GW} = {GW}")
    ov = S.add("ovmpoga", f"{cs} {gi}",
               f"( ( N e. _V /\\ {H} e. _V /\\ {R(D)} e. _V ) -> "
               f"( N {GW} {H} ) = {R(D)} )")
    nv = S.add("elexd", n)
    fx = S.add("fvex", "", f"{TV} e. _V")
    hx = S.add("resex", fx, f"{H} e. _V")
    hv = S.add("a1i", hx, f"( {P} -> {H} e. _V )")
    mx = S.add("ovex", "", f"{M} e. _V")
    dx = S.add("mpoex", f"{mx} {mx}", f"{R(D)} e. _V")
    dv = S.add("a1i", dx, f"( {P} -> {R(D)} e. _V )")
    c = S.add("syl3anc", f"{nv} {hv} {dv} {ov}")
    e1 = S.add("eqtrd", f"{a} {b}")
    e2 = S.add("eqtrd", f"{e1} {o}")
    S.add("eqtrd", f"{e2} {c}")
    return thm("tvalnval", "The value ~ df-tvaln of the term code ` N ` in "
               "the structure ` W ` , as a function of the assignments of "
               "bound and free variables, unfolded from its definition with "
               "~ nn0frecs2 .", f"( {P} -> ( {TV} ` N ) = {R(D)} )",
               S.steps, TVDV)


def lemE(N):
    """The unfolded value at ` N ` applied to ` B ` and ` F ` ."""
    return sub(unfolded(N)[5], {"b": "B", "f": "F"})


BF = f"( B e. {M} /\\ F e. {M} )"


def tvalnlemval():
    P = f"( W e. V /\\ {BF} /\\ N e. NN0 )"
    S = Steps()
    w = S.add("simp1", "", f"( {P} -> W e. V )")
    n = S.add("simp3", "", f"( {P} -> N e. NN0 )")
    bm = S.add("simp2l", "", f"( {P} -> B e. {M} )")
    fm = S.add("simp2r", "", f"( {P} -> F e. {M} )")
    D = unfolded("N")
    v = S.via("syl2anc", f"{w} {n}", "tvalnval",
              f"( ( W e. V /\\ N e. NN0 ) -> ( {TV} ` N ) = {R(D)} )")
    C1 = f"( {P} /\\ ( b = B /\\ f = F ) )"
    sb = S.add("simprl", "", f"( {C1} -> b = B )")
    sf = S.add("simprr", "", f"( {C1} -> f = F )")
    E, se = S.cong(C1, D[5], {"b": ("B", sb), "f": ("F", sf)})
    assert R(E) == R(lemE("N"))
    ex = S.exists(P, E)
    S.add("ovmpod", f"{v} {se} {bm} {fm} {ex}",
          f"( {P} -> ( B ( {TV} ` N ) F ) = {R(E)} )")
    return thm("tvalnlemval", "The value ~ df-tvaln of the term code ` N ` "
               "in the structure ` W ` under the assignment ` B ` of bound "
               "variables and ` F ` of free variables.  Lemma for the "
               "equations at each term constructor.",
               f"( {P} -> ( B ( {TV} ` N ) F ) = {R(E)} )", S.steps,
               ["$d b f $.", "$d b f B $.", "$d b f F $.", "$d b f N $.",
                "$d b f V $.", "$d b f W $."])


CTORS = {
    # name: (code, variables, tag)
    "bvar": ("( BVar ` A )", ["A"], 0),
    "fvar": ("( FVar ` A )", ["A"], 1),
    "zero": ("0n", [], 2),
    "one": ("1n", [], 3),
    "pln": ("( A +n C )", ["A", "C"], 4),
    "mun": ("( A .n C )", ["A", "C"], 5),
}


def nnante(vs):
    if len(vs) == 1:
        return f"{vs[0]} e. NN0"
    return "( " + " /\\ ".join(f"{v} e. NN0" for v in vs) + " )"


def tsub(s, vs):
    """Renames ` B ` to ` C ` in a constructor lemma for two arguments."""
    if len(vs) < 2:
        return s
    return " ".join("C" if x == "B" else x for x in s.split())


def ctorfact(S, P, fs, vs, ref, stmt):
    """An instance of a constructor lemma ` ( vs e. NN0 -> stmt ) ` ."""
    if not vs:
        return S.a1(P, ref, stmt)
    if len(vs) == 1:
        return S.via("syl", fs["A"], ref, f"( A e. NN0 -> {stmt} )")
    return S.via("syl2anc", f"{fs['A']} {fs['C']}", ref,
                 f"( {nnante(vs)} -> {stmt} )")


def val(N):
    return f"( B ( {TV} ` {N} ) F )"


def ctorthm(c):
    N, vs, tag = CTORS[c]
    S = Steps()
    if vs:
        P = f"( W e. V /\\ {BF} /\\ {nnante(vs)} )"
        w = S.add("simp1", "", f"( {P} -> W e. V )")
        bf = S.add("simp2", "", f"( {P} -> {BF} )")
        if len(vs) == 1:
            fs = {"A": S.add("simp3", "", f"( {P} -> A e. NN0 )")}
        else:
            fs = {"A": S.add("simp3l", "", f"( {P} -> A e. NN0 )"),
                  "C": S.add("simp3r", "", f"( {P} -> C e. NN0 )")}
    else:
        P = f"( W e. V /\\ {BF} )"
        w = S.add("simpl", "", f"( {P} -> W e. V )")
        bf = S.add("simpr", "", f"( {P} -> {BF} )")
        fs = {}
    n = ctorfact(S, P, fs, vs, f"tc{c}" + ("nn0" if not vs else "cl"),
                 f"{N} e. NN0")
    E = lemE(N)
    v = S.via("syl3anc", f"{w} {bf} {n}", "tvalnlemval",
              f"( ( W e. V /\\ {BF} /\\ {N} e. NN0 ) -> {val(N)} = {R(E)} )")
    ts = ctorfact(S, P, fs, vs, f"tc{c}tag", f"( CTag ` {N} ) = {tag}")
    cur, acc = E, v
    while True:
        cond = cur[1]
        if cond[1] == N:
            # The condition ` N = 0n ` or ` N = 1n ` .
            other = cond[2]
            if (c, other) in (("zero", "0n"), ("one", "1n")):
                s = S.add("eqidd", "", f"( {P} -> {N} = {N} )")
                truth = True
            else:
                if c == "one":
                    z = S.add("tczerone1", "")
                    z = S.add("necomi", z, "1n =/= 0n")
                    s = S.add("a1i", z, f"( {P} -> 1n =/= 0n )")
                elif c == "zero":
                    raise ValueError("unreachable")
                else:
                    s = ctorfact(S, P, fs, vs,
                                 f"tc{c}ne{other[0]}",
                                 f"{N} =/= {other}")
                s = S.add("neneqd", s)
                truth = False
        else:
            cv = int(cond[2])
            if cv == tag:
                s, truth = ts, True
            else:
                ne = S.add("eqnetrd", f"{ts} " + S.add(
                    "a1i", numne(S, tag, cv), f"( {P} -> {tag} =/= {cv} )"))
                s, truth = S.add("neneqd", ne), False
        new = cur[2] if truth else cur[3]
        st = S.add("iftrued" if truth else "iffalsed", s,
                   f"( {P} -> {R(cur)} = {R(new)} )")
        acc = S.add("eqtrd", f"{acc} {st}")
        cur = new
        if truth:
            break
    if c in ("bvar", "fvar"):
        key = f"( CArg ` {N} )"
        a = ctorfact(S, P, fs, vs, f"tc{c}arg", f"{key} = A")
        cur, s = S.cong(P, cur, {key: ("A", a)})
        acc = S.add("eqtrd", f"{acc} {s}")
    elif c in ("pln", "mun"):
        H = res(TV, N)
        mp = {}
        for pr, Z, word, gt in (("CFst", "A", "fst", "gt1"),
                                ("CSnd", "C", "snd", "gt2")):
            key = f"( {H} ` ( {pr} ` {N} ) )"
            a = ctorfact(S, P, fs, vs, f"tc{c}{word}",
                         f"( {pr} ` {N} ) = {Z}")
            h1 = S.add("fveq2d", a, f"( {P} -> {key} = ( {H} ` {Z} ) )")
            lt = ctorfact(S, P, fs, vs, f"tc{c}{gt}", f"{Z} < {N}")
            h2 = S.via("syl3anc", f"{n} {fs[Z]} {lt}", "nn0frecsres",
                       f"( ( {N} e. NN0 /\\ {Z} e. NN0 /\\ {Z} < {N} ) -> "
                       f"( {H} ` {Z} ) = ( {TV} ` {Z} ) )")
            mp[key] = (f"( {TV} ` {Z} )", S.add("eqtrd", f"{h1} {h2}"))
        cur, s = S.cong(P, cur, mp)
        acc = S.add("eqtrd", f"{acc} {s}")
    return thm(f"tvaln{c}", TEXT[c], f"( {P} -> {val(N)} = {R(cur)} )",
               S.steps)


TEXT = {
    "bvar": "The value ~ df-tvaln of a bound variable is given by the "
            "assignment ` B ` of bound variables.",
    "fvar": "The value ~ df-tvaln of a free variable is given by the "
            "assignment ` F ` of free variables.",
    "zero": "The value ~ df-tvaln of the constant zero is the zero of the "
            "structure.",
    "one": "The value ~ df-tvaln of the constant one is the unity of the "
           "structure.",
    "pln": "The value ~ df-tvaln of a sum is the sum of the values in the "
           "structure.",
    "mun": "The value ~ df-tvaln of a product is the product of the values "
           "in the structure.",
}


# Induction on semiterms, following ` agent_gtcl ` .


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
    S2 = f"( {SET} i^i ( STerm ` {N} ) )"
    ind = S.via("syl", j, "stermind",
                f"( ( {N} e. NN0 /\\ ( ( A. a e. NN0 ( a < {N} -> "
                f"( BVar ` a ) e. {SET} ) /\\ A. a e. NN0 ( FVar ` a ) e. "
                f"{SET} ) /\\ ( 0n e. {SET} /\\ 1n e. {SET} ) /\\ "
                f"A. a e. {S2} A. b e. {S2} ( ( a +n b ) e. {SET} /\\ "
                f"( a .n b ) e. {SET} ) ) ) -> ( STerm ` {N} ) C_ {SET} )")
    el = S.add("sseldd", f"{ind} {astep}", f"( {base.s} -> {A} e. {SET} )")
    r = S.add("sylib", f"{el} {tin(A)}")
    return S.add("simprd", r)


BOUND = ["a", "b", "t"]


def dvs(vs):
    return ["$d a b t $."] + [f"$d a b t {v} $." for v in vs]


FT = ("fv", ("fv", "TValn", "W"), "t")


def vt(Bv, x):
    """The value of the term ` x ` under the assignment ` Bv ` ."""
    return f"( {Bv} ( {TV} ` {x} ) F )"


def ctorinst(c, V, Bv, args):
    """The statement of ~ tvaln<c> with ` V ` , ` Bv ` for ` B ` and the
    term arguments ` args ` ."""
    N, vs, _ = CTORS[c]
    stmt = next(t["concl"] for t in ALL0 if t["label"] == f"tvaln{c}")[3:]
    m = {"V": V, "B": Bv}
    m.update(dict(zip(vs, args)))
    return " ".join(m.get(x, x) for x in stmt.split())


def tvalncl():
    S = Steps()
    ph = f"( W e. SRing /\\ {BF} /\\ A e. ( STerm ` N ) )"
    base = Ctx(S, ph)
    base.add("w", "simp1", "", "W e. SRing")
    base.add("bf", "simp2", "", BF)
    base.add("as", "simp3", "", "A e. ( STerm ` N )")
    ap(base, ["as"], "stermdm", "( A e. ( STerm ` N ) -> N e. NN0 )", "n")
    base.add("bm", "simpld", base.get("bf"), f"B e. {M}")
    base.add("fm", "simprd", base.get("bf"), f"F e. {M}")
    BW_ = "( Base ` W )"
    for v in ("B", "F"):
        ap(base, [v.lower() + "m"], "elmapi",
           f"( {v} e. {M} -> {v} : NN0 --> {BW_} )", v.lower() + "map")
    P = ("el", ("ov", "B", FT, "F"), ("fv", "Base", "W"))

    def var(c0, v):
        def f(c):
            e = ap(c, ["w", "bf", "a0"], f"tvaln{c0}",
                   ctorinst(c0, "SRing", "B", ["a"]))
            m = S.add("ffvelcdmd", f"{c.get(v + 'map')} {c.get('a0')}")
            return S.add("eqeltrd", f"{e} {m}")
        return f

    def const(c0, lem, z):
        def f(c):
            e = ap(c, ["w", "bf"], f"tvaln{c0}",
                   ctorinst(c0, "SRing", "B", []))
            h1 = S.add("eqid", "", f"{BW_} = {BW_}")
            h2 = S.add("eqid", "", f"( {z} ` W ) = ( {z} ` W )")
            w = c.get("w")
            m = S.add(lem, f"{h1} {h2}",
                      f"( W e. SRing -> ( {z} ` W ) e. {BW_} )")
            m = S.add("syl", f"{w} {m}")
            return S.add("eqeltrd", f"{e} {m}")
        return f

    def op(c0, lem, z):
        def f(c):
            ab = S.add("jca", f"{c.get('a0')} {c.get('b0')}")
            e = ap(c, ["w", "bf", ab], f"tvaln{c0}",
                   ctorinst(c0, "SRing", "B", ["a", "b"]))
            h1 = S.add("eqid", "", f"{BW_} = {BW_}")
            h2 = S.add("eqid", "", f"( {z} ` W ) = ( {z} ` W )")
            m = S.add(lem, f"{h1} {h2}",
                      f"( ( W e. SRing /\\ {vt('B', 'a')} e. {BW_} /\\ "
                      f"{vt('B', 'b')} e. {BW_} ) -> ( {vt('B', 'a')} "
                      f"( {z} ` W ) {vt('B', 'b')} ) e. {BW_} )")
            m = S.add("syl3anc", f"{c.get('w')} {c.get('pa')} "
                      f"{c.get('pb')} {m}")
            return S.add("eqeltrd", f"{e} {m}")
        return f

    cases = dict(bv=var("bvar", "b"), fv=var("fvar", "f"),
                 zero=const("zero", "srg0cl", "0g"),
                 one=const("one", "srgidcl", "1r"),
                 pln=op("pln", "srgacl", "+g"), mun=op("mun", "srgcl", ".r"))
    induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm("tvalncl", "The value ~ df-tvaln of a semiterm in a semiring "
               "is an element of the semiring.  Proved by structural "
               "induction with ~ stermind .",
               f"( {ph} -> {vt('B', 'A')} e. {BW_} )", S.steps,
               dvs(["W", "B", "F", "A", "N"]))


def tvalnreseq():
    S = Steps()
    I = "( 0 ..^ N )"
    RQ = f"( B |` {I} ) = ( C |` {I} )"
    ph = (f"( W e. V /\\ ( B e. {M} /\\ C e. {M} /\\ F e. {M} ) /\\ "
          f"( A e. ( STerm ` N ) /\\ {RQ} ) )")
    base = Ctx(S, ph)
    base.add("w", "simp1", "", "W e. V")
    base.add("bm", "simp21", "", f"B e. {M}")
    base.add("cm", "simp22", "", f"C e. {M}")
    base.add("fm", "simp23", "", f"F e. {M}")
    base.add("as", "simp3l", "", "A e. ( STerm ` N )")
    base.add("rq", "simp3r", "", RQ)
    ap(base, ["as"], "stermdm", "( A e. ( STerm ` N ) -> N e. NN0 )", "n")
    base.add("bf", "jca", f"{base.get('bm')} {base.get('fm')}", BF)
    CF = f"( C e. {M} /\\ F e. {M} )"
    base.add("cf", "jca", f"{base.get('cm')} {base.get('fm')}", CF)
    P = ("eq", ("ov", "B", FT, "F"), ("ov", "C", FT, "F"))

    def both(c0, args, extra):
        def f(c):
            ks = extra(c)
            e1 = ap(c, ["w", "bf"] + ks, f"tvaln{c0}",
                    ctorinst(c0, "V", "B", args))
            e2 = ap(c, ["w", "cf"] + ks, f"tvaln{c0}",
                    ctorinst(c0, "V", "C", args))
            return e1, e2
        return f

    def bv(c):
        e1, e2 = both("bvar", ["a"], lambda c: ["a0"])(c)
        nz = S.add("nn0zd", c.get("n"), f"( {c.s} -> N e. ZZ )")
        j = S.add("3jca", f"{c.get('a0')} {nz} {c.get('lt')}")
        ai = S.add("sylibr", f"{j} " + S.add(
            "elfzo0z", "", f"( a e. {I} <-> ( a e. NN0 /\\ N e. ZZ /\\ "
            "a < N ) )"))
        r1 = S.via("syl", ai, "fvres",
                   f"( a e. {I} -> ( ( B |` {I} ) ` a ) = ( B ` a ) )")
        r2 = S.via("syl", ai, "fvres",
                   f"( a e. {I} -> ( ( C |` {I} ) ` a ) = ( C ` a ) )")
        r = S.add("fveq1d", c.get("rq"), f"( {c.s} -> ( ( B |` {I} ) ` a ) "
                  f"= ( ( C |` {I} ) ` a ) )")
        x = S.add("eqtr3d", f"{r1} {r}")
        x = S.add("eqtrd", f"{x} {r2}")
        x = S.add("eqtrd", f"{e1} {x}")
        return S.add("eqtr4d", f"{x} {e2}")

    def simple(c0, args, extra):
        def f(c):
            e1, e2 = both(c0, args, extra)(c)
            return S.add("eqtr4d", f"{e1} {e2}")
        return f

    def op(c0, z):
        def f(c):
            ab = S.add("jca", f"{c.get('a0')} {c.get('b0')}")
            e1, e2 = both(c0, ["a", "b"], lambda c: [ab])(c)
            o = f"( {z} ` W )"
            m = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                      f"( {c.s} -> ( {vt('B', 'a')} {o} {vt('B', 'b')} ) = "
                      f"( {vt('C', 'a')} {o} {vt('C', 'b')} ) )")
            x = S.add("eqtrd", f"{e1} {m}")
            return S.add("eqtr4d", f"{x} {e2}")
        return f

    cases = dict(bv=bv, fv=simple("fvar", ["a"], lambda c: ["a0"]),
                 zero=simple("zero", [], lambda c: []),
                 one=simple("one", [], lambda c: []),
                 pln=op("pln", "+g"), mun=op("mun", ".r"))
    induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm("tvalnreseq", "The value ~ df-tvaln of a semiterm with ` N ` "
               "bound variables depends only on the values of the "
               "assignment of bound variables below ` N ` .  Proved by "
               "structural induction with ~ stermind .",
               f"( {ph} -> {vt('B', 'A')} = {vt('C', 'A')} )", S.steps,
               dvs(["W", "V", "B", "C", "F", "A", "N"]))


ALL0 = (consnthms()
        + [tvalnfrecs(), tvalnfn(), tvalnval(), tvalnlemval()]
        + [ctorthm(c) for c in CTORS])
ALL = ALL0 + [tvalncl(), tvalnreseq()]
