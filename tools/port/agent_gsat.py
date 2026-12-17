"""Satisfaction ` Satn ` and truth ` |=n ` of codes of formulas of
arithmetic in a structure: the unfolding of ~ df-satn , its value at each
formula constructor as a set and as an equivalence, satisfaction pairs of
assignments, truth, and negation ` FNeg ` by induction on semiformulas."""
AUTHOR = "opus"
INFRA = (
    "This is set.mm infrastructure for the semantics of arithmetic, with no "
    "Lean counterpart."
)
WFF = ("eq", "an", "el", "br", "ral", "rex", "ss", "not", "bi")
SETEQ = {"X.": "xpeq12d", "\\": "difeq12d", "i^i": "ineq12d",
         "u.": "uneq12d"}


def R(t):
    """Renders a term or wff tree as set.mm tokens."""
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
    if k == "set":
        return f"( {R(t[2])} {t[1]} {R(t[3])} )"
    if k == "opab":
        return f"{{ <. b , f >. | {R(t[1])} }}"
    if k == "an":
        return f"( {R(t[1])} /\\ {R(t[2])} )"
    if k == "el":
        return f"{R(t[1])} e. {R(t[2])}"
    if k == "ss":
        return f"{R(t[1])} C_ {R(t[2])}"
    if k == "br":
        return f"{R(t[1])} {R(t[2])} {R(t[3])}"
    if k == "not":
        return f"-. {R(t[1])}"
    if k == "bi":
        return f"( {R(t[1])} <-> {R(t[2])} )"
    if k in ("ral", "rex"):
        q = "A." if k == "ral" else "E."
        return f"{q} {t[1]} e. {R(t[2])} {R(t[3])}"
    if k == "mpo":
        return f"( x e. _V , g e. _V |-> {R(t[1])} )"
    raise ValueError(k)


def sub(t, m):
    """Replaces subterms whose rendering is a key of ` m ` ."""
    if R(t) in m:
        return m[R(t)]
    if isinstance(t, str):
        return t
    if t[0] in ("ral", "rex", "set"):
        return (t[0], t[1]) + tuple(sub(x, m) for x in t[2:])
    return (t[0],) + tuple(sub(x, m) for x in t[1:])


def inst(stmt, m):
    """Substitutes whole tokens of a statement simultaneously."""
    toks = stmt.split()
    if toks[0] == "|-":
        toks = toks[1:]
    return " ".join(m.get(x, x) for x in toks)


class Steps:
    """Collects worksheet steps with fresh names."""

    def __init__(self):
        self.steps = []
        self.n = 0
        self.cache = {}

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

    def a1(self, ctx, ref, stmt, hyps=""):
        """Adds a closed fact ` stmt ` under the context ` ctx ` ."""
        s = self.add(ref, hyps, stmt)
        return self.add("a1i", s, f"( {ctx} -> {stmt} )")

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
            parts = [t[2], t[1], t[3]]
        elif k in ("set", "ral", "rex"):
            parts = [t[2], t[3]]
        elif k in ("opab", "mpo", "not"):
            parts = [t[1]]
        else:
            parts = list(t[1:])
        res = [self.cong(ctx, p, m) for p in parts]
        if all(s is None for _, s in res):
            return t, None
        olds = list(parts)
        nv = [r[0] for r in res]
        if k == "ov":
            new = ("ov", nv[1], nv[0], nv[2])
            ref = "oveq123d"
            if res[0][1] is None:
                res, olds, ref = res[1:], olds[1:], "oveq12d"
        elif k == "fv":
            new = ("fv", nv[0], nv[1])
            ref = "fveq12d"
            if res[0][1] is None:
                res, olds, ref = res[1:], olds[1:], "fveq2d"
        elif k in ("ral", "rex"):
            new = (k, t[1], nv[0], nv[1])
            ref = k + "eqbidv"
            if res[0][1] is None:
                res, olds, ref = res[1:], olds[1:], k + "bidv"
        elif k == "set":
            new = ("set", t[1], nv[0], nv[1])
            ref = SETEQ[t[1]]
        else:
            new = (k,) + tuple(nv)
            ref = {"if": "ifbieq12d", "eq": "eqeq12d", "an": "anbi12d",
                   "el": "eleq12d", "ss": "sseq12d", "br": "breq123d",
                   "opab": "opabbidv", "mpo": "mpoeq3dv", "not": "notbid",
                   "bi": "bibi12d"}[k]
        names = []
        for old, (_, s) in zip(olds, res):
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


STMT = {}


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem with no Lean counterpart."""
    if not concl.startswith("|- "):
        concl = "|- " + concl
    STMT[label] = concl
    out = dict(label=label, lean=None, text=f"{text}  {INFRA}", hyps=[],
               concl=concl, steps=steps)
    out["dvlines"] = dv if dv is not None else DV
    return out


SV = "a b f g n p s t u v w x y"
DV = [f"$d {SV} {X} $." for X in "A C N W B F X V".split()]


def fv(f, a):
    return ("fv", f, a)


def numne(S, a, b):
    """Adds steps proving ` a =/= b ` for distinct numerals up to 9."""
    lo, hi = min(a, b), max(a, b)
    lt = "0lt1" if (lo, hi) == (0, 1) else (
        f"{hi}pos" if lo == 0 else f"{lo}lt{hi}")
    s1 = S.add(lt, "")
    s2 = S.add(f"{lo}re", "")
    s = S.add("ltneii", f"{s2} {s1}")
    if a > b:
        s = S.add("necomi", s)
    return s


# The recursion step of df-satn, as a tree in the structure ` w ` .

def MS(w):
    return ("ov", fv("Base", w), "^m", "NN0")


def STM(w, b="b", f="f"):
    return ("an", ("el", b, MS(w)), ("el", f, MS(w)))


def VAL(w, X, b="b", f="f"):
    return ("ov", b, fv(fv("TValn", w), X), f)


def MM(w):
    return ("set", "X.", MS(w), MS(w))


def OPAB(w, phi):
    return ("opab", ("an", STM(w), phi))


def body(w):
    CT = fv("CTag", "x")
    CF, CS, CA = fv("CFst", "x"), fv("CSnd", "x"), fv("CArg", "x")
    EQ = ("eq", VAL(w, CF), VAL(w, CS))
    LT = ("br", VAL(w, CF), fv("lt", w), VAL(w, CS))
    GF, GS, GA = fv("g", CF), fv("g", CS), fv("g", CA)
    Q = ("br", ("ov", "a", "Consn", "b"), GA, "f")
    br = [
        (("eq", CT, "0"), OPAB(w, EQ)),
        (("eq", CT, "1"), ("set", "\\", MM(w), OPAB(w, EQ))),
        (("eq", CT, "2"), OPAB(w, LT)),
        (("eq", CT, "3"), ("set", "\\", MM(w), OPAB(w, LT))),
        (("eq", "x", "T.n"), MM(w)),
        (("eq", CT, "6"), ("set", "i^i", GF, GS)),
        (("eq", CT, "7"), ("set", "u.", GF, GS)),
        (("eq", CT, "8"), OPAB(w, ("ral", "a", fv("Base", w), Q))),
        (("eq", CT, "9"), OPAB(w, ("rex", "a", fv("Base", w), Q))),
    ]
    t = "(/)"
    for c, b in reversed(br):
        t = ("if", c, b, t)
    return t


MPO = lambda w: ("mpo", body(w))
FRW = lambda w: f"frecs ( < , NN0 , {R(MPO(w))} )"
DFSATN = f"|- Satn = ( w e. _V |-> {FRW('w')} )"
M = R(MS("W"))
MMW = R(MM("W"))
SW = "( Satn ` W )"


def SAT(X):
    return f"( {SW} ` {X} )"


def H(N):
    return f"( {SW} |` ( 0 ..^ {N} ) )"


def satnfrecs():
    S = Steps()
    sw = S.add("id", "", "( w = W -> w = W )")
    new, c = S.cong("w = W", MPO("w"), {"w": ("W", sw)})
    r = S.add("eqidd", "", "( w = W -> < = < )")
    a = S.add("eqidd", "", "( w = W -> NN0 = NN0 )")
    fe = S.via("syl3anc", f"{r} {a} {c}", "frecseq123",
               f"( ( < = < /\\ NN0 = NN0 /\\ {R(MPO('w'))} = {R(new)} ) -> "
               f"{FRW('w')} = {FRW('W')} )")
    df = S.add("df-satn", "", DFSATN)
    v = S.add("fvmptg", f"{fe} {df}", f"( ( W e. _V /\\ {FRW('W')} e. _V ) "
              f"-> {SW} = {FRW('W')} )")
    wv = S.add("elex", "", "( W e. V -> W e. _V )")
    e = S.add("eqid", "", f"{FRW('W')} = {FRW('W')}")
    fn = S.add("nn0frecs1", e)
    nx = S.add("nn0ex", "")
    fx = S.add("fnex", "", f"( ( {FRW('W')} Fn NN0 /\\ NN0 e. _V ) -> "
               f"{FRW('W')} e. _V )")
    x = S.add("mp2an", f"{fn} {nx} {fx}")
    xa = S.add("a1i", x, f"( W e. V -> {FRW('W')} e. _V )")
    S.add("syl2anc", f"{wv} {xa} {v}")
    return thm("satnfrecs", "The satisfaction relation ~ df-satn of a "
               "structure ` W ` is a function defined by recursion over all "
               "smaller codes.", f"( W e. V -> {SW} = {FRW('W')} )", S.steps)


def satnfn():
    S = Steps()
    fr = S.add("satnfrecs", "", f"( W e. V -> {SW} = {FRW('W')} )")
    e = S.add("eqid", "", f"{FRW('W')} = {FRW('W')}")
    fn = S.add("nn0frecs1", e)
    b = S.add("fneq1d", fr, f"( W e. V -> ( {SW} Fn NN0 <-> "
              f"{FRW('W')} Fn NN0 ) )")
    S.add("mpbiri", f"{fn} {b}")
    return thm("satnfn", "The satisfaction relation ~ df-satn of a "
               "structure is a function on the codes ` NN0 ` .",
               f"( W e. V -> {SW} Fn NN0 )", S.steps)


def exists(S, t):
    """Proves ` t e. _V ` for a closed value tree of ~ df-satn ."""
    f = f"{R(t)} e. _V"
    if isinstance(t, str):
        assert t == "(/)"
        return S.add("0ex", "")
    k = t[0]
    if k == "if":
        a = exists(S, t[2])
        b = exists(S, t[3])
        return S.add("ifex", f"{a} {b}", f)
    if k == "fv":
        return S.add("fvex", "", f)
    if k == "ov":
        return S.add("ovex", "", f)
    if k == "opab":
        m = exists(S, MM("W"))
        s = S.add("opabssxp", "", f"{R(t)} C_ {MMW}")
        return S.add("ssexi", f"{m} {s}", f)
    if k == "set":
        a = exists(S, t[2])
        if t[1] == "\\":
            return S.add("difexi", a, f)
        if t[1] == "i^i":
            return S.add("inex1", a, f)
        b = exists(S, t[3])
        return S.add("unex" if t[1] == "u." else "xpex", f"{a} {b}", f)
    raise ValueError(k)


def unfolded(N):
    return sub(body("W"), {"x": N, "g": H(N)})


def satnval():
    S = Steps()
    P = "( W e. V /\\ N e. NN0 )"
    w = S.add("simpl", "", f"( {P} -> W e. V )")
    n = S.add("simpr", "", f"( {P} -> N e. NN0 )")
    fr = S.via("syl", w, "satnfrecs", f"( W e. V -> {SW} = {FRW('W')} )")
    a = S.add("fveq1d", fr, f"( {P} -> ( {SW} ` N ) = ( {FRW('W')} ` N ) )")
    e = S.add("eqid", "", f"{FRW('W')} = {FRW('W')}")
    G = R(MPO("W"))
    HF = f"( {FRW('W')} |` ( 0 ..^ N ) )"
    b0 = S.add("nn0frecs2", e, f"( N e. NN0 -> ( {FRW('W')} ` N ) = "
               f"( N {G} {HF} ) )")
    b = S.add("syl", f"{n} {b0}")
    frc = S.add("eqcomd", fr)
    r = S.add("reseq1d", frc, f"( {P} -> {HF} = {H('N')} )")
    o = S.add("oveq2d", r, f"( {P} -> ( N {G} {HF} ) = ( N {G} {H('N')} ) )")
    ctx = f"( x = N /\\ g = {H('N')} )"
    sx = S.add("simpl", "", f"( {ctx} -> x = N )")
    sg = S.add("simpr", "", f"( {ctx} -> g = {H('N')} )")
    D, cs = S.cong(ctx, body("W"), {"x": ("N", sx), "g": (H("N"), sg)})
    assert R(D) == R(unfolded("N"))
    gi = S.add("eqid", "", f"{G} = {G}")
    ov = S.add("ovmpoga", f"{cs} {gi}",
               f"( ( N e. _V /\\ {H('N')} e. _V /\\ {R(D)} e. _V ) -> "
               f"( N {G} {H('N')} ) = {R(D)} )")
    nv = S.add("elexd", n)
    fx = S.add("fvex", "", f"{SW} e. _V")
    hx = S.add("resex", fx, f"{H('N')} e. _V")
    hv = S.add("a1i", hx, f"( {P} -> {H('N')} e. _V )")
    dx = exists(S, D)
    dv = S.add("a1i", dx, f"( {P} -> {R(D)} e. _V )")
    c = S.add("syl3anc", f"{nv} {hv} {dv} {ov}")
    e1 = S.add("eqtrd", f"{a} {b}")
    e2 = S.add("eqtrd", f"{e1} {o}")
    S.add("eqtrd", f"{e2} {c}")
    return thm("satnval", "The value of the satisfaction relation "
               "~ df-satn at a code ` N ` , unfolded from its definition with "
               "~ nn0frecs2 .", f"( {P} -> ( {SW} ` N ) = {R(D)} )", S.steps)


# Constructor equations.

CT = {
    "eq": ("( A =n C )", 2, 0), "ne": ("( A =/=n C )", 2, 1),
    "lt": ("( A <n C )", 2, 2), "nlt": ("( A -.<n C )", 2, 3),
    "top": ("T.n", 0, 4), "bot": ("F.n", 0, 5),
    "an": ("( A /\\n C )", 2, 6), "or": ("( A \\/n C )", 2, 7),
    "al": ("( A.n ` A )", 1, 8), "ex": ("( E.n ` A )", 1, 9),
}
ANTE = {0: "W e. V", 1: "( W e. V /\\ A e. NN0 )",
        2: "( W e. V /\\ A e. NN0 /\\ C e. NN0 )"}
VS = {1: "A e. NN0", 2: "( A e. NN0 /\\ C e. NN0 )"}
WORD = {"eq": "an equation", "ne": "a negated equation",
        "lt": "an order comparison", "nlt": "a negated order comparison",
        "an": "a conjunction", "or": "a disjunction",
        "al": "a universal quantification",
        "ex": "an existential quantification", "top": "true",
        "bot": "false"}
RHS = {}


def ctx_facts(S, k):
    """Steps for ` W e. V ` , ` A e. NN0 ` , ... under ` ANTE[k] ` ."""
    P = ANTE[k]
    f = {}
    if k == 0:
        f["W"] = S.add("id", "", f"( {P} -> {P} )")
    elif k == 1:
        f["W"] = S.add("simpl", "", f"( {P} -> W e. V )")
        f["A"] = S.add("simpr", "", f"( {P} -> A e. NN0 )")
        f["V"] = f["A"]
    else:
        f["W"] = S.add("simp1", "", f"( {P} -> W e. V )")
        f["A"] = S.add("simp2", "", f"( {P} -> A e. NN0 )")
        f["C"] = S.add("simp3", "", f"( {P} -> C e. NN0 )")
        f["V"] = S.add("jca", f"{f['A']} {f['C']}")
    return f


def app(S, k, f, ref, concl):
    """Applies a lemma about the arguments of a constructor."""
    if k == 0:
        return S.a1(ANTE[0], ref, concl)
    return S.via("syl", f["V"], ref, f"( {VS[k]} -> {concl} )")


def ctoreq(c):
    N, k, tag = CT[c]
    P = ANTE[k]
    S = Steps()
    f = ctx_facts(S, k)
    n = app(S, k, f, f"fc{c}nn0", f"{N} e. NN0")
    ts = app(S, k, f, f"fc{c}tag", f"( CTag ` {N} ) = {tag}")
    E = unfolded(N)
    uv = S.via("syl2anc", f"{f['W']} {n}", "satnval",
               f"( ( W e. V /\\ {N} e. NN0 ) -> {SAT(N)} = {R(E)} )")
    decide = []
    for cond in (0, 1, 2, 3, "top", 6, 7, 8, 9):
        if cond == "top":
            if c == "top":
                decide.append((True, S.add("eqidd", "",
                                           f"( {P} -> T.n = T.n )")))
                break
            if c == "bot":
                s0 = S.add("fctopnebot", "")
                ne = S.a1(P, "necomi", "F.n =/= T.n", s0)
            else:
                ne = app(S, k, f, f"fc{c}netop", f"{N} =/= T.n")
            decide.append((False, S.add("neneqd", ne)))
        elif cond == tag:
            decide.append((True, ts))
            break
        else:
            d = S.add("a1i", numne(S, tag, cond),
                      f"( {P} -> {tag} =/= {cond} )")
            ne = S.add("eqnetrd", f"{ts} {d}")
            decide.append((False, S.add("neneqd", ne)))
    cur, acc = E, None
    for truth, s in decide:
        new = cur[2] if truth else cur[3]
        st = S.add("iftrued" if truth else "iffalsed", s,
                   f"( {P} -> {R(cur)} = {R(new)} )")
        acc = st if acc is None else S.add("eqtrd", f"{acc} {st}")
        cur = new
    step = S.add("eqtrd", f"{uv} {acc}")
    mp = {}
    if c in ("eq", "ne", "lt", "nlt"):
        for pr, v in (("fst", "A"), ("snd", "C")):
            PR = "CFst" if pr == "fst" else "CSnd"
            mp[f"( {PR} ` {N} )"] = (v, app(S, k, f, f"fc{c}{pr}",
                                            f"( {PR} ` {N} ) = {v}"))
    elif c in ("an", "or", "al", "ex"):
        parts = ([("CFst", "A", "lt1", "fst"), ("CSnd", "C", "lt2", "snd")]
                 if k == 2 else [("CArg", "A", "lt", "arg")])
        for PR, v, lt, nm in parts:
            key = f"( {H(N)} ` ( {PR} ` {N} ) )"
            a = app(S, k, f, f"fc{c}{nm}", f"( {PR} ` {N} ) = {v}")
            h1 = S.add("fveq2d", a, f"( {P} -> {key} = ( {H(N)} ` {v} ) )")
            l = app(S, k, f, f"fc{c}{lt}", f"{v} < {N}")
            h2 = S.via("syl3anc", f"{n} {f[v]} {l}", "nn0frecsres",
                       f"( ( {N} e. NN0 /\\ {v} e. NN0 /\\ {v} < {N} ) -> "
                       f"( {H(N)} ` {v} ) = {SAT(v)} )")
            mp[key] = (SAT(v), S.add("eqtrd", f"{h1} {h2}"))
    if mp:
        cur, s = S.cong(P, cur, mp)
        step = S.add("eqtrd", f"{step} {s}")
    RHS[c] = cur
    return thm(f"satn{c}", f"The satisfaction relation ~ df-satn at "
               f"{WORD[c]}, see ~ satnval .",
               f"( {P} -> {SAT(N)} = {R(cur)} )", S.steps)


# Equivalences for pairs of assignments.

def brop(S, O):
    """Proves ` ( B O F <-> ( ( B e. M /\\ F e. M ) /\\ E ) ) ` ."""
    E = O[1][2]
    ctx = "( b = B /\\ f = F )"
    sb = S.add("simpl", "", f"( {ctx} -> b = B )")
    sf = S.add("simpr", "", f"( {ctx} -> f = F )")
    E2, c = S.cong(ctx, E, {"b": ("B", sb), "f": ("F", sf)})
    e = S.add("eqid", "", f"{R(O)} = {R(O)}")
    r = S.add("brab2a", f"{c} {e}", f"( B {R(O)} F <-> ( ( B e. {M} /\\ "
              f"F e. {M} ) /\\ {R(E2)} ) )")
    return r, E2


STMB = f"( B e. {M} /\\ F e. {M} )"
XPART = {}


def eqvb(c):
    N, k, tag = CT[c]
    P = ANTE[k]
    S = Steps()
    O = RHS[c]
    e = S.add(f"satn{c}", "", f"( {P} -> {SAT(N)} = {R(O)} )")
    lhs = f"B {SAT(N)} F"
    bd = S.add("breqd", e, f"( {P} -> ( {lhs} <-> B {R(O)} F ) )")
    if c in ("eq", "lt", "al", "ex"):
        r, E2 = brop(S, O)
        tgt = f"( {STMB} /\\ {R(E2)} )"
        XPART[c] = R(E2)
    elif c in ("ne", "nlt"):
        O2 = O[3]
        d1 = S.add("brdif", "", f"( B {R(O)} F <-> ( B {MMW} F /\\ "
                   f"-. B {R(O2)} F ) )")
        d2 = S.add("brxp", "", f"( B {MMW} F <-> {STMB} )")
        d3, E2 = brop(S, O2)
        d4 = S.add("notbii", d3)
        d5 = S.add("anbi12i", f"{d2} {d4}")
        i1 = S.add("ibar", "", f"( {STMB} -> ( {R(E2)} <-> ( {STMB} /\\ "
                   f"{R(E2)} ) ) )")
        i2 = S.add("notbid", i1)
        if c == "ne":
            neg = f"{R(E2[1])} =/= {R(E2[2])}"
            i3 = S.add("df-ne", "", f"( {neg} <-> -. {R(E2)} )")
            i2 = S.add("bitrid", f"{i3} {i2}")
        else:
            neg = f"-. {R(E2)}"
        i5 = S.add("pm5.32i", i2)
        e1 = S.add("bitri", f"{d1} {d5}")
        r = S.add("bitr4i", f"{e1} {i5}")
        tgt = f"( {STMB} /\\ {neg} )"
        XPART[c] = neg
    elif c == "top":
        r = S.add("brxp", "", f"( B {MMW} F <-> {STMB} )")
        tgt = STMB
    elif c == "bot":
        z = S.add("br0", "", "-. B (/) F")
        S.add("mtbiri", f"{z} {bd}")
        return thm("satnbotb", "No pair of assignments satisfies false.",
                   f"( {P} -> -. {lhs} )", S.steps)
    else:
        con = "/\\" if c == "an" else "\\/"
        tgt = f"( B {SAT('A')} F {con} B {SAT('C')} F )"
        r = S.add("brin" if c == "an" else "brun", "",
                  f"( B {R(O)} F <-> {tgt} )")
    S.add("bitrdi", f"{bd} {r}")
    return thm(f"satn{c}b", f"Satisfaction of {WORD[c]} by a pair of "
               f"assignments ` B ` and ` F ` , see ~ satn{c} .",
               f"( {P} -> ( {lhs} <-> {tgt} ) )", S.steps)




ORDER = ("eq", "ne", "lt", "nlt", "top", "bot", "an", "or", "al", "ex")
PART1 = [satnfrecs(), satnfn(), satnval()] + [ctoreq(c) for c in ORDER]
PART2 = [eqvb(c) for c in ORDER]


# Extending an assignment.

def satnconsn():
    S = Steps()
    P = "( A e. X /\\ B e. ( X ^m NN0 ) )"
    MP = lambda a, b: (f"( k e. NN0 |-> if ( k = 0 , {a} , "
                       f"( {b} ` ( k - 1 ) ) ) )")
    df = S.add("df-consn", "", f"Consn = ( a e. _V , b e. _V |-> "
               f"{MP('a', 'b')} )")
    i1 = S.add("id", "", "( a = A -> a = A )")
    i2 = S.add("ifeq1d", i1, "( a = A -> if ( k = 0 , a , ( b ` ( k - 1 ) "
               ") ) = if ( k = 0 , A , ( b ` ( k - 1 ) ) ) )")
    h1 = S.add("mpteq2dv", i2, f"( a = A -> {MP('a', 'b')} = "
               f"{MP('A', 'b')} )")
    j1 = S.add("id", "", "( b = B -> b = B )")
    j2 = S.add("fveq1d", j1, "( b = B -> ( b ` ( k - 1 ) ) = "
               "( B ` ( k - 1 ) ) )")
    j3 = S.add("ifeq2d", j2, "( b = B -> if ( k = 0 , A , ( b ` ( k - 1 ) "
               ") ) = if ( k = 0 , A , ( B ` ( k - 1 ) ) ) )")
    h2 = S.add("mpteq2dv", j3, f"( b = B -> {MP('A', 'b')} = "
               f"{MP('A', 'B')} )")
    ov = S.add("ovmpog", f"{h1} {h2} {df}", f"( ( A e. _V /\\ B e. _V /\\ "
               f"{MP('A', 'B')} e. _V ) -> ( A Consn B ) = {MP('A', 'B')} )")
    pa = S.add("simpl", "", f"( {P} -> A e. X )")
    pb = S.add("simpr", "", f"( {P} -> B e. ( X ^m NN0 ) )")
    av = S.add("elexd", pa)
    bv = S.add("elexd", pb)
    nx = S.add("nn0ex", "")
    mx = S.add("mptex", nx, f"{MP('A', 'B')} e. _V")
    mv = S.add("a1i", mx, f"( {P} -> {MP('A', 'B')} e. _V )")
    e = S.add("syl3anc", f"{av} {bv} {mv} {ov}")
    # The function maps into X.
    c1 = f"( {P} /\\ k e. NN0 )"
    t1 = S.add("simplll", "", f"( ( {c1} /\\ k = 0 ) -> A e. X )")
    c2 = f"( {c1} /\\ -. k = 0 )"
    fb = S.add("simpllr", "", f"( {c2} -> B e. ( X ^m NN0 ) )")
    ff = S.via("syl", fb, "elmapi",
               "( B e. ( X ^m NN0 ) -> B : NN0 --> X )")
    kn = S.add("simplr", "", f"( {c2} -> k e. NN0 )")
    kz = S.add("simpr", "", f"( {c2} -> -. k = 0 )")
    kne = S.add("neqned", kz)
    kk = S.add("jca", f"{kn} {kne}")
    el = S.add("elnnne0", "", "( k e. NN <-> ( k e. NN0 /\\ k =/= 0 ) )")
    knn = S.add("sylibr", f"{kk} {el}")
    km = S.via("syl", knn, "nnm1nn0", "( k e. NN -> ( k - 1 ) e. NN0 )")
    t2 = S.add("ffvelcdmd", f"{ff} {km}")
    ic = S.add("ifclda", f"{t1} {t2}", f"( {c1} -> if ( k = 0 , A , "
               "( B ` ( k - 1 ) ) ) e. X )")
    fm = S.add("fmpttd", ic, f"( {P} -> {MP('A', 'B')} : NN0 --> X )")
    xv0 = S.via("syl", pb, "elmapex",
                "( B e. ( X ^m NN0 ) -> ( X e. _V /\\ NN0 e. _V ) )")
    xv = S.add("simpld", xv0)
    nv = S.add("a1i", nx, f"( {P} -> NN0 e. _V )")
    mg = S.via("syl2anc", f"{xv} {nv}", "elmapg",
               f"( ( X e. _V /\\ NN0 e. _V ) -> ( {MP('A', 'B')} e. "
               f"( X ^m NN0 ) <-> {MP('A', 'B')} : NN0 --> X ) )")
    m = S.add("mpbird", f"{fm} {mg}")
    S.add("eqeltrd", f"{e} {m}")
    return thm("satnconsn", "Extending an assignment ` B ` of values in "
               "` X ` by a new value ` A ` with ~ df-consn gives an "
               "assignment of values in ` X ` .  Used for the quantifier "
               "cases of ~ df-satn .",
               f"( {P} -> ( A Consn B ) e. ( X ^m NN0 ) )", S.steps,
               DV + ["$d a b k A $.", "$d a b k B $.", "$d a b k X $."])


# Induction on semiformulas.

G1 = ("n e. NN0", "a e. ( STerm ` n )", "b e. ( STerm ` n )")
G3 = ("n e. NN0", "a e. ( SForm ` n )", "b e. ( SForm ` n )")
G4 = ("n e. NN0", "a e. ( SForm ` ( n + 1 ) )")
N1 = "( n + 1 )"
WV = "W e. V"


def rd(t):
    """Renders a context tree of conjunctions."""
    if isinstance(t, str):
        return t
    return "( " + " /\\ ".join(rd(x) for x in t) + " )"


def proj(S, ctx, path):
    """Proves ` ( ctx -> leaf ) ` for the leaf of ` ctx ` at ` path ` ."""
    key = (rd(ctx), tuple(path))
    if key in S.cache:
        return S.cache[key]
    c = rd(ctx)
    s = S.add("id", "", f"( {c} -> {c} )")
    t = ctx
    for i in path:
        if len(t) == 2:
            s = S.add(["simpld", "simprd"][i], s)
        else:
            s = S.add(["simp1d", "simp2d", "simp3d"][i], s)
        t = t[i]
    S.cache[key] = s
    return s


def nn0of(S, step, X, n):
    """From ` ( ctx -> X e. ( SForm ` n ) ) ` proves ` X e. NN0 ` ."""
    ss = S.add("sformss", "", f"( SForm ` {n} ) C_ NN0")
    i = S.add("sseli", ss, f"( {X} e. ( SForm ` {n} ) -> {X} e. NN0 )")
    return S.add("syl", f"{step} {i}")


def FN(x):
    return f"( FNeg ` {x} )"


def Q4(p):
    return f"{SAT(p)} C_ {MMW}"


def PHI(u, v, p):
    return f"( {u} {SAT(FN(p))} {v} <-> -. {u} {SAT(p)} {v} )"


def PHIT(u, v, p):
    fa = fv(SW, fv("FNeg", p))
    return ("bi", ("br", u, fa, v), ("not", ("br", u, fv(SW, p), v)))


def Q6(p):
    return (f"( {FN(p)} e. NN0 /\\ A. s e. {M} A. t e. {M} "
            f"{PHI('s', 't', p)} )")


def Q4T(p):
    return ("ss", fv(SW, p), MM("W"))


def Q6T(p):
    return ("an", ("el", fv("FNeg", p), "NN0"),
            ("ral", "s", MS("W"), ("ral", "t", MS("W"), PHIT("s", "t", p))))


def RR(Q):
    return f"{{ <. x , y >. | {Q('y')} }}"


def memblem(label, Q, QT, user):
    S = Steps()
    c = "( x = N /\\ y = A )"
    sy = S.add("simpr", "", f"( {c} -> y = A )")
    _, b = S.cong(c, QT("y"), {"y": ("A", sy)})
    S.add("opelopabga", b, f"( ( N e. _V /\\ A e. _V ) -> ( <. N , A >. "
          f"e. {RR(Q)} <-> {Q('A')} ) )")
    return thm(label, "Membership of a pair ` <. N , A >. ` in the class "
               "of pairs ` <. x , y >. ` whose second member has the "
               f"property proved by induction in ~ {user} .",
               f"( ( N e. _V /\\ A e. _V ) -> ( <. N , A >. e. {RR(Q)} <-> "
               f"{Q('A')} ) )", S.steps)


def setex(S, C):
    """Proves ` C e. _V ` for a constructor term."""
    key = ("ex", C)
    if key in S.cache:
        return S.cache[key]
    if C in ("T.n", "F.n"):
        n = S.add("fctopnn0" if C == "T.n" else "fcbotnn0", "")
        r = S.add("elexi", n, f"{C} e. _V")
    elif C.startswith("( A.n") or C.startswith("( E.n"):
        r = S.add("fvex", "", f"{C} e. _V")
    elif len(C.split()) == 1:
        r = S.add("vex", "", f"{C} e. _V")
    else:
        r = S.add("ovex", "", f"{C} e. _V")
    S.cache[key] = r
    return r


def memb(S, Q, lem, n, C):
    """Proves ` ( <. n , C >. e. R <-> Q(C) ) ` ."""
    key = ("memb", n, C)
    if key in S.cache:
        return S.cache[key]
    a = setex(S, n)
    b = setex(S, C)
    l = S.add(lem, "", f"( ( {n} e. _V /\\ {C} e. _V ) -> ( <. {n} , {C} "
              f">. e. {RR(Q)} <-> {Q(C)} ) )")
    r = S.add("mp2an", f"{a} {b} {l}")
    S.cache[key] = r
    return r


def C2(op):
    return f"( a {op} b )"


def C1(op):
    return f"( {op} ` a )"


def sformdm(S):
    """Proves ` ( A e. ( SForm ` N ) -> N e. NN0 ) ` ."""
    e = S.add("elfvdm", "", "( A e. ( SForm ` N ) -> N e. dom SForm )")
    d = S.add("df-sform", "", "SForm = ( n e. NN0 |-> { p e. NN0 | "
              "n e. ( FLv ` p ) } )")
    ss = S.add("dmmptss", d, "dom SForm C_ NN0")
    i = S.add("sseli", ss, "( N e. dom SForm -> N e. NN0 )")
    return S.add("syl", f"{e} {i}")


def induct(S, Q, lem, grp):
    """Proves ` ( ( W e. V /\\ A e. ( SForm ` N ) ) -> Q(A) ) ` with
    ~ sformind , given four lemmas for the four kinds of constructors."""
    Rc = RR(Q)

    def Mm(n, C):
        return f"<. {n} , {C} >. e. {Rc}"

    def mb(n, C):
        return memb(S, Q, lem, n, C)
    # Atoms.
    ctx = (WV, G1)
    w = proj(S, ctx, [0])
    sa = proj(S, ctx, [1, 1])
    sb = proj(S, ctx, [1, 2])
    a = S.via("syl", sa, "stermelnn0", "( a e. ( STerm ` n ) -> a e. NN0 )")
    b = S.via("syl", sb, "stermelnn0", "( b e. ( STerm ` n ) -> b e. NN0 )")
    ats = [C2(o) for o in ("=n", "=/=n", "<n", "-.<n")]
    QA = (f"( ( {Q(ats[0])} /\\ {Q(ats[1])} ) /\\ ( {Q(ats[2])} /\\ "
          f"{Q(ats[3])} ) )")
    g = S.via("syl3anc", f"{w} {a} {b}", grp[0],
              f"( ( W e. V /\\ a e. NN0 /\\ b e. NN0 ) -> {QA} )")
    m = [mb("n", C) for C in ats]
    m1 = S.add("anbi12i", f"{m[0]} {m[1]}")
    m2 = S.add("anbi12i", f"{m[2]} {m[3]}")
    mm = S.add("anbi12i", f"{m1} {m2}")
    r = S.add("sylibr", f"{g} {mm}")
    h1 = S.add("ralrimivvva", r)
    # Constants.
    QC = f"( {Q('T.n')} /\\ {Q('F.n')} )"
    c = S.add(grp[1], "", f"( W e. V -> {QC} )")
    c2 = S.add("adantr", c, f"( ( W e. V /\\ n e. NN0 ) -> {QC} )")
    mm = S.add("anbi12i", f"{mb('n', 'T.n')} {mb('n', 'F.n')}")
    r = S.add("sylibr", f"{c2} {mm}")
    h2 = S.add("ralrimiva", r)
    # Binary connectives.
    ctx = ((WV, G3), (Q("a"), Q("b")))
    w = proj(S, ctx, [0, 0])
    a = nn0of(S, proj(S, ctx, [0, 1, 1]), "a", "n")
    b = nn0of(S, proj(S, ctx, [0, 1, 2]), "b", "n")
    ab = S.add("jca", f"{a} {b}")
    ih = proj(S, ctx, [1])
    bs = [C2("/\\n"), C2("\\/n")]
    g = S.via("syl3anc", f"{w} {ab} {ih}", grp[2],
              f"( ( W e. V /\\ ( a e. NN0 /\\ b e. NN0 ) /\\ ( {Q('a')} /\\ "
              f"{Q('b')} ) ) -> ( {Q(bs[0])} /\\ {Q(bs[1])} ) )")
    e = S.add("ex", g)
    b1 = S.add("anbi12i", f"{mb('n', 'a')} {mb('n', 'b')}")
    b2 = S.add("anbi12i", f"{mb('n', bs[0])} {mb('n', bs[1])}")
    bb = S.add("imbi12i", f"{b1} {b2}")
    r = S.add("sylibr", f"{e} {bb}")
    h3 = S.add("ralrimivvva", r)
    # Quantifiers.
    ctx = ((WV, G4), Q("a"))
    w = proj(S, ctx, [0, 0])
    a = nn0of(S, proj(S, ctx, [0, 1, 1]), "a", N1)
    ih = proj(S, ctx, [1])
    us = [C1("A.n"), C1("E.n")]
    g = S.via("syl3anc", f"{w} {a} {ih}", grp[3],
              f"( ( W e. V /\\ a e. NN0 /\\ {Q('a')} ) -> ( {Q(us[0])} /\\ "
              f"{Q(us[1])} ) )")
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
    dm = sformdm(S)
    n1 = S.add("adantl", dm, f"( {P2} -> N e. NN0 )")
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
    ap = S.add("simpr", "", f"( {P2} -> A e. ( SForm ` N ) )")
    r5 = S.add("sylc", f"{ap} {r2} {r4}")
    nv = S.add("elexd", n1)
    av = S.add("elexd", ap)
    l = S.via("syl2anc", f"{nv} {av}", lem,
              f"( ( N e. _V /\\ A e. _V ) -> ( {Mm('N', 'A')} <-> "
              f"{Q('A')} ) )")
    S.add("mpbid", f"{r5} {l}")
    return P2


# Satisfaction pairs are pairs of assignments.

ATOMS = ("eq", "ne", "lt", "nlt")
ANTEB = (f"( W e. V /\\ ( A e. NN0 /\\ C e. NN0 ) /\\ ( {{QA}} /\\ "
         f"{{QC}} ) )")
ANTEU = "( W e. V /\\ A e. NN0 /\\ {QA} )"


def conj4(S, r):
    j1 = S.add("jca", f"{r[0]} {r[1]}")
    j2 = S.add("jca", f"{r[2]} {r[3]}")
    return S.add("jca", f"{j1} {j2}")


def satnssatom():
    S = Steps()
    P = ANTE[2]
    res = []
    for c in ATOMS:
        N = CT[c][0]
        O = R(RHS[c])
        e = S.add(f"satn{c}", "", f"( {P} -> {SAT(N)} = {O} )")
        if c in ("eq", "lt"):
            x = S.a1(P, "opabssxp", f"{O} C_ {MMW}")
        else:
            x = S.a1(P, "difss", f"{O} C_ {MMW}")
        res.append(S.add("eqsstrd", f"{e} {x}"))
    conj4(S, res)
    Ns = [CT[c][0] for c in ATOMS]
    return thm("satnssatom", "The satisfaction relations of atoms relate "
               "only assignments.  Lemma for ~ satnss .",
               f"( {P} -> ( ( {Q4(Ns[0])} /\\ {Q4(Ns[1])} ) /\\ ( "
               f"{Q4(Ns[2])} /\\ {Q4(Ns[3])} ) ) )", S.steps)


def satnssconst():
    S = Steps()
    P = WV
    e = S.add("satntop", "", f"( {P} -> {SAT('T.n')} = {MMW} )")
    t = S.add("eqimssd", e)
    e = S.add("satnbot", "", f"( {P} -> {SAT('F.n')} = (/) )")
    z = S.a1(P, "0ss", f"(/) C_ {MMW}")
    b = S.add("eqsstrd", f"{e} {z}")
    S.add("jca", f"{t} {b}")
    return thm("satnssconst", "The satisfaction relations of true and false "
               "relate only assignments.  Lemma for ~ satnss .",
               f"( {P} -> ( {Q4('T.n')} /\\ {Q4('F.n')} ) )", S.steps)


def satnssbin():
    S = Steps()
    P = ANTEB.format(QA=Q4("A"), QC=Q4("C"))
    wv = S.add("simp1", "", f"( {P} -> W e. V )")
    ac = S.add("simp2", "", f"( {P} -> ( A e. NN0 /\\ C e. NN0 ) )")
    a = S.add("simpld", ac)
    c = S.add("simprd", ac)
    q = S.add("simp3", "", f"( {P} -> ( {Q4('A')} /\\ {Q4('C')} ) )")
    qa = S.add("simpld", q)
    qc = S.add("simprd", q)
    N = CT["an"][0]
    e = S.via("syl3anc", f"{wv} {a} {c}", "satnan",
              f"( {ANTE[2]} -> {SAT(N)} = {R(RHS['an'])} )")
    i = S.a1(P, "inss1", f"{R(RHS['an'])} C_ {SAT('A')}")
    x = S.add("sstrd", f"{i} {qa}")
    r1 = S.add("eqsstrd", f"{e} {x}")
    N2 = CT["or"][0]
    e = S.via("syl3anc", f"{wv} {a} {c}", "satnor",
              f"( {ANTE[2]} -> {SAT(N2)} = {R(RHS['or'])} )")
    x = S.add("unssd", f"{qa} {qc}")
    r2 = S.add("eqsstrd", f"{e} {x}")
    S.add("jca", f"{r1} {r2}")
    return thm("satnssbin", "The satisfaction relations of a conjunction "
               "and a disjunction relate only assignments if those of the "
               "parts do.  Lemma for ~ satnss .",
               f"( {P} -> ( {Q4(N)} /\\ {Q4(N2)} ) )", S.steps)


def satnssun():
    S = Steps()
    P = ANTEU.format(QA=Q4("A"))
    wv = S.add("simp1", "", f"( {P} -> W e. V )")
    a = S.add("simp2", "", f"( {P} -> A e. NN0 )")
    res = []
    for c in ("al", "ex"):
        N = CT[c][0]
        O = R(RHS[c])
        e = S.via("syl2anc", f"{wv} {a}", f"satn{c}",
                  f"( {ANTE[1]} -> {SAT(N)} = {O} )")
        x = S.a1(P, "opabssxp", f"{O} C_ {MMW}")
        res.append(S.add("eqsstrd", f"{e} {x}"))
    S.add("jca", " ".join(res))
    return thm("satnssun", "The satisfaction relations of the "
               "quantifications relate only assignments.  Lemma for "
               "~ satnss .",
               f"( {P} -> ( {Q4(CT['al'][0])} /\\ {Q4(CT['ex'][0])} ) )",
               S.steps)


def satnss():
    S = Steps()
    P2 = induct(S, Q4, "satnsslem",
                ["satnssatom", "satnssconst", "satnssbin", "satnssun"])
    return thm("satnss", "The satisfaction relation of a semiformula "
               "relates only assignments, that is, pairs of functions from "
               "` NN0 ` to the base set.  The proof is by induction with "
               "~ sformind .", f"( {P2} -> {Q4('A')} )", S.steps)


# Truth.

def modnval():
    S = Steps()
    ctx = "( w = W /\\ p = A )"
    sw = S.add("simpl", "", f"( {ctx} -> w = W )")
    sp = S.add("simpr", "", f"( {ctx} -> p = A )")
    T = ("eq", fv(fv("Satn", "w"), "p"), MM("w"))
    new, c = S.cong(ctx, T, {"w": ("W", sw), "p": ("A", sp)})
    df = S.add("df-modn", "", f"|=n = {{ <. w , p >. | {R(T)} }}")
    S.add("brabga", f"{c} {df}", f"( ( W e. V /\\ A e. X ) -> ( W |=n A "
          f"<-> {R(new)} ) )")
    return thm("modnval", "A formula ` A ` is true in ` W ` , see "
               "~ df-modn , when every pair of assignments satisfies it.",
               f"( ( W e. V /\\ A e. X ) -> ( W |=n A <-> {SAT('A')} = "
               f"{MMW} ) )", S.steps)


def modntop():
    S = Steps()
    m = S.add("modnval", "", f"( ( W e. V /\\ T.n e. NN0 ) -> ( W |=n T.n "
              f"<-> {SAT('T.n')} = {MMW} ) )")
    t = S.add("fctopnn0", "")
    m2 = S.add("mpan2", f"{t} {m}")
    e = S.add("satntop", "", f"( W e. V -> {SAT('T.n')} = {MMW} )")
    S.add("mpbird", f"{e} {m2}")
    return thm("modntop", "The formula ` T.n ` is true in every structure.",
               "( W e. V -> W |=n T.n )", S.steps)


def modnsform():
    S = Steps()
    P = "( W e. V /\\ A e. ( SForm ` N ) )"
    SA = SAT("A")
    m = S.add("modnval", "", f"( {P} -> ( W |=n A <-> {SA} = {MMW} ) )")
    eqs = S.add("eqss", "", f"( {SA} = {MMW} <-> ( {SA} C_ {MMW} /\\ "
                f"{MMW} C_ {SA} ) )")
    m1 = S.add("bitrdi", f"{m} {eqs}")
    ss = S.add("satnss", "", f"( {P} -> {SA} C_ {MMW} )")
    bt = S.add("biantrurd", ss, f"( {P} -> ( {MMW} C_ {SA} <-> ( {SA} C_ "
               f"{MMW} /\\ {MMW} C_ {SA} ) ) )")
    m2 = S.add("bitr4d", f"{m1} {bt}")
    d3 = S.add("dfss3", "", f"( {MMW} C_ {SA} <-> A. x e. {MMW} x e. {SA} )")
    e = S.add("eleq1", "", f"( x = <. b , f >. -> ( x e. {SA} <-> "
              f"<. b , f >. e. {SA} ) )")
    rx = S.add("ralxp", e, f"( A. x e. {MMW} x e. {SA} <-> A. b e. {M} "
               f"A. f e. {M} <. b , f >. e. {SA} )")
    db = S.add("df-br", "", f"( b {SA} f <-> <. b , f >. e. {SA} )")
    r1 = S.add("ralbii", db, f"( A. f e. {M} b {SA} f <-> A. f e. {M} "
               f"<. b , f >. e. {SA} )")
    BF = f"A. b e. {M} A. f e. {M} b {SA} f"
    r2 = S.add("ralbii", r1, f"( {BF} <-> A. b e. {M} A. f e. {M} "
               f"<. b , f >. e. {SA} )")
    c1 = S.add("bitri", f"{d3} {rx}")
    c2 = S.add("bitr4i", f"{c1} {r2}")
    S.add("bitrdi", f"{m2} {c2}")
    return thm("modnsform", "A semiformula ` A ` is true in ` W ` exactly "
               "when every pair of assignments satisfies it.",
               f"( {P} -> ( W |=n A <-> {BF} ) )", S.steps)


PART3 = [memblem("satnsslem", Q4, Q4T, "satnss"),
         satnssatom(), satnssconst(), satnssbin(), satnssun(), satnss(),
         modnval(), modntop(), modnsform()]


# Negation.

STST = f"( s e. {M} /\\ t e. {M} )"
ST = {"B": "s", "F": "t"}


def drop(S, ctx, eqv, stm, X):
    """From ` ( ctx -> ( L <-> ( STST /\\ X ) ) ) ` gives ` ( L <-> X ) ` ."""
    i = S.via("syl", stm, "ibar",
              f"( {STST} -> ( {X} <-> ( {STST} /\\ {X} ) ) )")
    return S.add("bitr4d", f"{eqv} {i}")


def bstmt(c, m):
    """An instance of the equivalence ~ satn<c>b ."""
    return inst(STMT[f"satn{c}b"], m)


def allst(S, P, f, N):
    """Generalizes ` ( ( P /\\ STST ) -> PHI ) ` over ` s ` and ` t ` ."""
    return S.add("ralrimivva", f, f"( {P} -> A. s e. {M} A. t e. {M} "
                 f"{PHI('s', 't', N)} )")


NEGOF = {"eq": "ne", "ne": "eq", "lt": "nlt", "nlt": "lt", "top": "bot",
         "bot": "top", "an": "or", "or": "an", "al": "ex", "ex": "al"}
NTXT = "  Lemma for ~ satnfnegind ."


def QR(p):
    """The property ` Q6 ` with the bound variables renamed to u and v."""
    return (f"( {FN(p)} e. NN0 /\\ A. u e. {M} A. v e. {M} "
            f"{PHI('u', 'v', p)} )")


def renq(S, p):
    """Proves ` ( Q6(p) <-> QR(p) ) ` by renaming bound variables."""
    i1 = S.add("id", "", "( s = u -> s = u )")
    _, h1 = S.cong("s = u", PHIT("s", "t", p), {"s": ("u", i1)})
    i2 = S.add("id", "", "( t = v -> t = v )")
    _, h2 = S.cong("t = v", PHIT("u", "t", p), {"t": ("v", i2)})
    ren = S.add("cbvral2vw", f"{h1} {h2}", f"( A. s e. {M} A. t e. {M} "
                f"{PHI('s', 't', p)} <-> A. u e. {M} A. v e. {M} "
                f"{PHI('u', 'v', p)} )")
    return S.add("anbi2i", ren, f"( {Q6(p)} <-> {QR(p)} )")


def ihst(S, Pp, ih, stm, p):
    """From ` ( Pp -> A. u A. v PHI ) ` proves ` ( Pp -> PHI(s,t) ) ` ."""
    i1 = S.add("id", "", "( u = s -> u = s )")
    _, h1 = S.cong("u = s", PHIT("u", "v", p), {"u": ("s", i1)})
    i2 = S.add("id", "", "( v = t -> v = t )")
    _, h2 = S.cong("v = t", PHIT("s", "v", p), {"v": ("t", i2)})
    rs = S.add("rspc2v", f"{h1} {h2}", f"( {STST} -> ( A. u e. {M} "
               f"A. v e. {M} {PHI('u', 'v', p)} -> {PHI('s', 't', p)} ) )")
    return S.add("sylc", f"{stm} {ih} {rs}")


def satnfnegatom():
    S = Steps()
    P = ANTE[2]
    Pp = f"( {P} /\\ {STST} )"
    pp = S.add("simpl", "", f"( {Pp} -> {P} )")
    stm = S.add("simpr", "", f"( {Pp} -> {STST} )")
    f = ctx_facts(S, 2)
    res = []
    for c in ATOMS:
        c2 = NEGOF[c]
        N, N2 = CT[c][0], CT[c2][0]
        fn = S.via("syl", f["V"], f"fneg{c}", f"( ( A e. NN0 /\\ C e. NN0 ) "
                   f"-> {FN(N)} = {N2} )")
        n2 = S.via("syl", f["V"], f"fc{c2}nn0", f"( ( A e. NN0 /\\ "
                   f"C e. NN0 ) -> {N2} e. NN0 )")
        nn = S.add("eqeltrd", f"{fn} {n2}")
        fnp = S.add("adantr", fn, f"( {Pp} -> {FN(N)} = {N2} )")
        l1 = S.add("fveq2d", fnp, f"( {Pp} -> {SAT(FN(N))} = {SAT(N2)} )")
        L = f"s {SAT(FN(N))} t"
        l2 = S.add("breqd", l1, f"( {Pp} -> ( {L} <-> s {SAT(N2)} t ) )")
        e2 = S.via("syl", pp, f"satn{c2}b", bstmt(c2, ST))
        X = inst(XPART[c2], ST)
        d2 = drop(S, Pp, e2, stm, X)
        e4 = S.via("syl", pp, f"satn{c}b", bstmt(c, ST))
        Y = inst(XPART[c], ST)
        d4 = drop(S, Pp, e4, stm, Y)
        n4 = S.add("notbid", d4)
        f1 = S.add("bitrd", f"{l2} {d2}")
        if c == "eq":
            xy = S.add("df-ne", "", f"( {X} <-> -. {Y} )")
        elif c == "ne":
            z = S.add("nne", "", f"( -. {Y} <-> {X} )")
            xy = S.add("bicomi", z)
        elif c == "nlt":
            xy = S.add("notnotb", "", f"( {X} <-> -. -. {X} )")
        else:
            assert X == f"-. {Y}"
            xy = None
        if xy:
            f1 = S.add("bitrdi", f"{f1} {xy}")
        f3 = S.add("bitr4d", f"{f1} {n4}")
        al = allst(S, P, f3, N)
        res.append(S.add("jca", f"{nn} {al}"))
    conj4(S, res)
    Ns = [CT[c][0] for c in ATOMS]
    return thm("satnfnegatom", "Negation of atoms: the negation of an atom "
               "is satisfied by exactly the pairs of assignments that do not "
               "satisfy the atom." + NTXT,
               f"( {P} -> ( ( {Q6(Ns[0])} /\\ {Q6(Ns[1])} ) /\\ ( "
               f"{Q6(Ns[2])} /\\ {Q6(Ns[3])} ) ) )", S.steps)


def satnfnegconst():
    S = Steps()
    P = WV
    Pp = f"( {P} /\\ {STST} )"
    pp = S.add("simpl", "", f"( {Pp} -> {P} )")
    stm = S.add("simpr", "", f"( {Pp} -> {STST} )")
    TT, FF = SAT("T.n"), SAT("F.n")
    tb = S.via("syl", pp, "satntopb", bstmt("top", ST))
    t1 = S.add("mpbird", f"{stm} {tb}")
    fb = S.via("syl", pp, "satnbotb", bstmt("bot", ST))
    # True.
    f0 = S.add("fnegtop", "")
    l1 = S.add("fveq2i", f0, f"{SAT(FN('T.n'))} = {FF}")
    L = f"s {SAT(FN('T.n'))} t"
    lt = S.add("breqi", l1, f"( {L} <-> s {FF} t )")
    nl = S.add("sylnibr", f"{fb} {lt}")
    nn = S.add("notnotd", t1)
    f3 = S.add("2falsed", f"{nl} {nn}")
    a1 = allst(S, P, f3, "T.n")
    b0 = S.add("fcbotnn0", "")
    z = S.a1(P, "eqeltri", f"{FN('T.n')} e. NN0", f"{f0} {b0}")
    r1 = S.add("jca", f"{z} {a1}")
    # False.
    f0 = S.add("fnegbot", "")
    l1 = S.add("fveq2i", f0, f"{SAT(FN('F.n'))} = {TT}")
    L = f"s {SAT(FN('F.n'))} t"
    lt = S.add("breqi", l1, f"( {L} <-> s {TT} t )")
    lp = S.add("sylibr", f"{t1} {lt}")
    f3 = S.add("2thd", f"{lp} {fb}")
    a2 = allst(S, P, f3, "F.n")
    t0 = S.add("fctopnn0", "")
    z = S.a1(P, "eqeltri", f"{FN('F.n')} e. NN0", f"{f0} {t0}")
    r2 = S.add("jca", f"{z} {a2}")
    S.add("jca", f"{r1} {r2}")
    return thm("satnfnegconst", "Negation of true and false: ` F.n ` is "
               "satisfied by no pair of assignments and ` T.n ` by all." +
               NTXT, f"( {P} -> ( {Q6('T.n')} /\\ {Q6('F.n')} ) )", S.steps)


def satnfnegbin():
    S = Steps()
    P0 = ANTEB.format(QA=Q6("A"), QC=Q6("C"))
    P = ANTEB.format(QA=QR("A"), QC=QR("C"))
    Pp = f"( {P} /\\ {STST} )"
    stm = S.add("simpr", "", f"( {Pp} -> {STST} )")
    wv = S.add("simp1", "", f"( {P} -> W e. V )")
    ac = S.add("simp2", "", f"( {P} -> ( A e. NN0 /\\ C e. NN0 ) )")
    q = S.add("simp3", "", f"( {P} -> ( {QR('A')} /\\ {QR('C')} ) )")
    fact = {"W": wv}
    for v, side in (("A", "simpld"), ("C", "simprd")):
        fact[v] = S.add(side, ac)
        qv = S.add(side, q)
        fact["F" + v] = S.add("simpld", qv)
        iv = S.add("simprd", qv)
        ivp = S.add("adantr", iv, f"( {Pp} -> A. u e. {M} A. v e. {M} "
                    f"{PHI('u', 'v', v)} )")
        fact["I" + v] = ihst(S, Pp, ivp, stm, v)
    lift = {}
    for k, stmt in (("W", "W e. V"), ("A", "A e. NN0"), ("C", "C e. NN0"),
                    ("FA", f"{FN('A')} e. NN0"), ("FC", f"{FN('C')} e. NN0")):
        lift[k] = S.add("adantr", fact[k], f"( {Pp} -> {stmt} )")
    fac = S.add("jca", f"{fact['FA']} {fact['FC']}")
    res = []
    FA, FC = FN("A"), FN("C")
    for c in ("an", "or"):
        c2 = NEGOF[c]
        N, N2 = CT[c][0], inst(CT[c2][0], {"A": FA, "C": FC})
        fn = S.via("syl", ac, f"fneg{c}", f"( ( A e. NN0 /\\ C e. NN0 ) -> "
                   f"{FN(N)} = {N2} )")
        n2 = S.via("syl", fac, f"fc{c2}nn0", f"( ( {FA} e. NN0 /\\ "
                   f"{FC} e. NN0 ) -> {N2} e. NN0 )")
        nn = S.add("eqeltrd", f"{fn} {n2}")
        fnp = S.add("adantr", fn, f"( {Pp} -> {FN(N)} = {N2} )")
        l1 = S.add("fveq2d", fnp, f"( {Pp} -> {SAT(FN(N))} = {SAT(N2)} )")
        L = f"s {SAT(FN(N))} t"
        l2 = S.add("breqd", l1, f"( {Pp} -> ( {L} <-> s {SAT(N2)} t ) )")
        e2 = S.via("syl3anc", f"{lift['W']} {lift['FA']} {lift['FC']}",
                   f"satn{c2}b", bstmt(c2, {"A": FA, "C": FC, **ST}))
        con = "/\\" if c == "an" else "\\/"
        con2 = "\\/" if c == "an" else "/\\"
        o = S.add("orbi12d" if c == "an" else "anbi12d",
                  f"{fact['IA']} {fact['IC']}",
                  f"( {Pp} -> ( ( s {SAT(FA)} t {con2} s {SAT(FC)} t ) <-> "
                  f"( -. s {SAT('A')} t {con2} -. s {SAT('C')} t ) ) )")
        e4 = S.via("syl3anc", f"{lift['W']} {lift['A']} {lift['C']}",
                   f"satn{c}b", bstmt(c, ST))
        n4 = S.add("notbid", e4)
        XY = f"( s {SAT('A')} t {con} s {SAT('C')} t )"
        dm = S.add("ianor" if c == "an" else "ioran", "",
                   f"( -. {XY} <-> ( -. s {SAT('A')} t {con2} "
                   f"-. s {SAT('C')} t ) )")
        n5 = S.add("bitrdi", f"{n4} {dm}")
        f1 = S.add("bitrd", f"{l2} {e2}")
        f2 = S.add("bitrd", f"{f1} {o}")
        f3 = S.add("bitr4d", f"{f2} {n5}")
        al = allst(S, P, f3, N)
        res.append(S.add("jca", f"{nn} {al}"))
    fin = S.add("jca", " ".join(res))
    ra = renq(S, "A")
    rc = renq(S, "C")
    rr = S.add("anbi12i", f"{ra} {rc}")
    eq = S.add("3anbi3i", rr, f"( {P0} <-> {P} )")
    S.add("sylbi", f"{eq} {fin}")
    P = P0
    return thm("satnfnegbin", "Negation of a conjunction and of a "
               "disjunction, given the property for the parts: the "
               "negations of the parts are codes and are satisfied by "
               "exactly the pairs of assignments that do not satisfy the "
               "parts." + NTXT,
               f"( {P} -> ( {Q6(CT['an'][0])} /\\ {Q6(CT['or'][0])} ) )",
               S.steps)


def satnfnegun():
    S = Steps()
    P0 = ANTEU.format(QA=Q6("A"))
    P = ANTEU.format(QA=QR("A"))
    Pp = f"( {P} /\\ {STST} )"
    BW = "( Base ` W )"
    Ppa = f"( {Pp} /\\ a e. {BW} )"
    FA = FN("A")
    pp = S.add("simpl", "", f"( {Pp} -> {P} )")
    stm = S.add("simpr", "", f"( {Pp} -> {STST} )")
    wv = S.add("simp1", "", f"( {P} -> W e. V )")
    a = S.add("simp2", "", f"( {P} -> A e. NN0 )")
    q = S.add("simp3", "", f"( {P} -> {QR('A')} )")
    fa = S.add("simpld", q)
    ia2 = S.add("simprd", q)
    IH = f"A. u e. {M} A. v e. {M} {PHI('u', 'v', 'A')}"
    ia3 = S.add("ad2antrr", ia2, f"( {Ppa} -> {IH} )")
    bs = S.add("simpr", "", f"( {Ppa} -> a e. {BW} )")
    sm = S.add("simplrl", "", f"( {Ppa} -> s e. {M} )")
    tm = S.add("simplrr", "", f"( {Ppa} -> t e. {M} )")
    AC = "( a Consn s )"
    cm = S.via("syl2anc", f"{bs} {sm}", "consncl",
               f"( ( a e. {BW} /\\ s e. {M} ) -> {AC} e. {M} )")
    i3 = S.add("id", "", f"( u = {AC} -> u = {AC} )")
    _, h3 = S.cong(f"u = {AC}", PHIT("u", "v", "A"), {"u": (AC, i3)})
    i4 = S.add("id", "", "( v = t -> v = t )")
    _, h4 = S.cong("v = t", PHIT(AC, "v", "A"), {"v": ("t", i4)})
    rs = S.add("rspc2v", f"{h3} {h4}", f"( ( {AC} e. {M} /\\ t e. {M} ) -> "
               f"( {IH} -> {PHI(AC, 't', 'A')} ) )")
    j = S.add("syl2anc", f"{cm} {tm} {rs}")
    ins = S.add("mpd", f"{ia3} {j}")
    wvp = S.add("adantr", wv, f"( {Pp} -> W e. V )")
    ap = S.add("adantr", a, f"( {Pp} -> A e. NN0 )")
    fap = S.add("adantr", fa, f"( {Pp} -> {FA} e. NN0 )")
    res = []
    for c in ("al", "ex"):
        c2 = NEGOF[c]
        N, N2 = CT[c][0], inst(CT[c2][0], {"A": FA})
        fn = S.via("syl", a, f"fneg{c}", f"( A e. NN0 -> {FN(N)} = {N2} )")
        n2 = S.via("syl", fa, f"fc{c2}nn0",
                   f"( {FA} e. NN0 -> {N2} e. NN0 )")
        nn = S.add("eqeltrd", f"{fn} {n2}")
        fnp = S.add("adantr", fn, f"( {Pp} -> {FN(N)} = {N2} )")
        l1 = S.add("fveq2d", fnp, f"( {Pp} -> {SAT(FN(N))} = {SAT(N2)} )")
        L = f"s {SAT(FN(N))} t"
        l2 = S.add("breqd", l1, f"( {Pp} -> ( {L} <-> s {SAT(N2)} t ) )")
        e2 = S.via("syl2anc", f"{wvp} {fap}", f"satn{c2}b",
                   bstmt(c2, {"A": FA, **ST}))
        X = inst(XPART[c2], {"A": FA, **ST})
        d2 = drop(S, Pp, e2, stm, X)
        q2 = "E." if c2 == "ex" else "A."
        body = f"{AC} {SAT('A')} t"
        rb = S.add("rexbidva" if c2 == "ex" else "ralbidva", ins,
                   f"( {Pp} -> ( {X} <-> {q2} a e. {BW} -. {body} ) )")
        Y = inst(XPART[c], ST)
        dm = S.add("rexnal" if c2 == "ex" else "ralnex", "",
                   f"( {q2} a e. {BW} -. {body} <-> -. {Y} )")
        rn = S.add("bitrdi", f"{rb} {dm}")
        e4 = S.via("syl2anc", f"{wvp} {ap}", f"satn{c}b", bstmt(c, ST))
        d4 = drop(S, Pp, e4, stm, Y)
        n4 = S.add("notbid", d4)
        f1 = S.add("bitrd", f"{l2} {d2}")
        f2 = S.add("bitrd", f"{f1} {rn}")
        f3 = S.add("bitr4d", f"{f2} {n4}")
        al = allst(S, P, f3, N)
        res.append(S.add("jca", f"{nn} {al}"))
    fin = S.add("jca", " ".join(res))
    ra = renq(S, "A")
    eq = S.add("3anbi3i", ra, f"( {P0} <-> {P} )")
    S.add("sylbi", f"{eq} {fin}")
    P = P0
    return thm("satnfnegun", "Negation of the quantifications, given the "
               "property for the body: the negation of the body is a code "
               "and is satisfied by exactly the pairs of assignments that do "
               "not satisfy the body.  The extended assignments are "
               "assignments by ~ consncl ." + NTXT,
               f"( {P} -> ( {Q6(CT['al'][0])} /\\ {Q6(CT['ex'][0])} ) )",
               S.steps)


def satnfnegind():
    S = Steps()
    P2 = induct(S, Q6, "satnfneglem",
                ["satnfnegatom", "satnfnegconst", "satnfnegbin",
                 "satnfnegun"])
    return thm("satnfnegind", "The negation of a semiformula is a code, "
               "and a pair of assignments satisfies it exactly when it does "
               "not satisfy the semiformula.  The proof is by induction with "
               "~ sformind .", f"( {P2} -> {Q6('A')} )", S.steps)


def satnfneg():
    S = Steps()
    P3 = f"( W e. V /\\ A e. ( SForm ` N ) /\\ {STMB} )"
    w = S.add("simp1", "", f"( {P3} -> W e. V )")
    a = S.add("simp2", "", f"( {P3} -> A e. ( SForm ` N ) )")
    bf = S.add("simp3", "", f"( {P3} -> {STMB} )")
    wa = S.add("jca", f"{w} {a}")
    q = S.via("syl", wa, "satnfnegind", f"( ( W e. V /\\ A e. ( SForm ` N ) "
              f") -> {Q6('A')} )")
    al = S.add("simprd", q)
    i1 = S.add("id", "", "( s = B -> s = B )")
    _, h1 = S.cong("s = B", PHIT("s", "t", "A"), {"s": ("B", i1)})
    i2 = S.add("id", "", "( t = F -> t = F )")
    _, h2 = S.cong("t = F", PHIT("B", "t", "A"), {"t": ("F", i2)})
    rs = S.add("rspc2v", f"{h1} {h2}", f"( {STMB} -> ( A. s e. {M} "
               f"A. t e. {M} {PHI('s', 't', 'A')} -> {PHI('B', 'F', 'A')} ) )")
    S.add("sylc", f"{bf} {al} {rs}")
    return thm("satnfneg", "Satisfaction of the negation ~ df-fneg of a "
               "semiformula: a pair of assignments satisfies ` ( FNeg `` A ) "
               "` exactly when it does not satisfy ` A ` .",
               f"( {P3} -> {PHI('B', 'F', 'A')} )", S.steps)


PART4 = [memblem("satnfneglem", Q6, Q6T, "satnfnegind"), satnfnegatom(),
         satnfnegconst(), satnfnegbin(), satnfnegun(), satnfnegind(),
         satnfneg()]
ALL = PART1 + PART2 + PART3 + PART4
