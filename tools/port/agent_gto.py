"""Recursion equations for the term operations ` TBSh ` , ` TSh ` and
` TSubst ` : functions on ` NN0 ` , unfolding lemmas and their values at
each term constructor."""
AUTHOR = "opus"
MOD = None
INFRA = (
    "This is set.mm infrastructure for codes of terms, with no Lean "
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


WFF = ("eq",)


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
            new = ("eq", res[0][0], res[1][0])
            ref = "eqeq12d"
        names = []
        for old, (_, s) in zip(olds, res):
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

    def exists(self, ctx, t, leaves):
        """Proves ` ( ctx -> t e. _V ) ` ; ` leaves ` gives NN0 facts."""
        if isinstance(t, str):
            return self.add("elexd", leaves[t])
        if t[0] == "if":
            a = self.exists(ctx, t[2], leaves)
            b = self.exists(ctx, t[3], leaves)
            return self.add("ifexd", f"{a} {b}",
                            f"|- ( {ctx} -> {R(t)} e. _V )")
        kind = "fvexd" if t[0] == "fv" else "ovexd"
        return self.add(kind, "", f"|- ( {ctx} -> {R(t)} e. _V )")


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem with no Lean counterpart."""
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


# The recursion steps of the three definitions.

CT = ("fv", "CTag", "x")
G1 = ("fv", "g", ("fv", "CFst", "x"))
G2 = ("fv", "g", ("fv", "CSnd", "x"))
TAIL = ("if", ("eq", CT, "4"), ("ov", G1, "+n", G2),
        ("if", ("eq", CT, "5"), ("ov", G1, ".n", G2), "x"))
BODY = {
    "TBSh": ("if", ("eq", CT, "0"),
             ("fv", "BVar", ("ov", ("fv", "CArg", "x"), "+", "1")), TAIL),
    "TSh": ("if", ("eq", CT, "1"),
            ("fv", "FVar", ("ov", ("fv", "CArg", "x"), "+", "1")), TAIL),
    "TSubst": ("if", ("eq", "x", ("fv", "BVar", "k")), "u", TAIL),
}
KU = {"k": "K", "u": "U"}
FKU = "( K TSubst U )"


def mpo(body):
    return f"( x e. _V , g e. _V |-> {R(body)} )"


def frecs(body):
    return f"frecs ( < , NN0 , {mpo(body)} )"


DFS = {
    "df-tbsh": f"|- TBSh = {frecs(BODY['TBSh'])}",
    "df-tsh": f"|- TSh = {frecs(BODY['TSh'])}",
    "df-tsubst": "|- TSubst = ( k e. NN0 , u e. NN0 |-> "
                 f"{frecs(BODY['TSubst'])} )",
}
FR = frecs(sub(BODY["TSubst"], KU))
G = mpo(sub(BODY["TSubst"], KU))


def res(F, N):
    return f"( {F} |` ( 0 ..^ {N} ) )"


def body(F):
    """The recursion step of ` F ` , with ` K ` and ` U ` for TSubst."""
    if F == FKU:
        return sub(BODY["TSubst"], KU)
    return BODY[F]


def unfolded(F, N):
    """The value of ` F ` at ` N ` as given by the unfolding lemma."""
    return sub(body(F), {"x": N, "g": res(F, N)})


def stepcong(S, F, N, Ffull=None):
    """Proves ` ( ( x = N /\\ g = H ) -> C = D ) ` ."""
    H = res(Ffull or F, N)
    ctx = f"( x = {N} /\\ g = {H} )"
    sx = S.add("simpl", "", f"|- ( {ctx} -> x = {N} )")
    sg = S.add("simpr", "", f"|- ( {ctx} -> g = {H} )")
    D, s = S.cong(ctx, body(F), {"x": (N, sx), "g": (H, sg)})
    return D, s


NAMES = {"TBSh": "tbsh", "TSh": "tsh"}
WHAT = {
    "TBSh": "the shift ~ df-tbsh of bound variables",
    "TSh": "the shift ~ df-tsh of free variables",
    FKU: "the substitution ~ df-tsubst",
}


def fnthm(F):
    df = f"df-{NAMES[F]}"
    S = Steps()
    d = S.add(df, "", DFS[df])
    S.add("nn0frecs1", d)
    return thm(f"{NAMES[F]}fn", f"The function {WHAT[F]} in a term is a "
               "function on ` NN0 ` .", f"|- {F} Fn NN0", S.steps,
               ["$d g x $."])


def valthm(F):
    df = f"df-{NAMES[F]}"
    S = Steps()
    D, cs = stepcong(S, F, "N")
    d = S.add(df, "", DFS[df])
    v = S.add("nn0frecsval", f"{d} {cs}",
              f"|- ( ( N e. NN0 /\\ {R(D)} e. _V ) -> ( {F} ` N ) = {R(D)} )")
    n = S.add("id", "", "|- ( N e. NN0 -> N e. NN0 )")
    ex = S.exists("N e. NN0", D, {"N": n})
    S.add("mpdan", f"{ex} {v}")
    return thm(f"{NAMES[F]}val", f"The value of {WHAT[F]} at a code "
               f"` N ` , unfolded from its definition ~ {df} with "
               "~ nn0frecsval .",
               f"|- ( N e. NN0 -> ( {F} ` N ) = {R(D)} )", S.steps,
               ["$d g x $.", "$d g N $.", "$d x N $."])


def tsubstfrecs():
    P = "( K e. NN0 /\\ U e. NN0 )"
    Q = f"( {P} /\\ ( k = K /\\ u = U ) )"
    S = Steps()
    df = S.a1(P, "df-tsubst", DFS["df-tsubst"][3:])
    sk = S.add("simprl", "", f"|- ( {Q} -> k = K )")
    su = S.add("simprr", "", f"|- ( {Q} -> u = U )")
    C0 = BODY["TSubst"]
    C1, sc = S.cong(Q, C0, {"k": ("K", sk), "u": ("U", su)})
    me = S.add("mpoeq3dv", sc, f"|- ( {Q} -> {mpo(C0)} = {mpo(C1)} )")
    r = S.add("eqidd", "", f"|- ( {Q} -> < = < )")
    a = S.add("eqidd", "", f"|- ( {Q} -> NN0 = NN0 )")
    fe = S.via("syl3anc", f"{r} {a} {me}", "frecseq123",
               f"( ( < = < /\\ NN0 = NN0 /\\ {mpo(C0)} = {mpo(C1)} ) -> "
               f"{frecs(C0)} = {FR} )")
    k = S.add("simpl", "", f"|- ( {P} -> K e. NN0 )")
    u = S.add("simpr", "", f"|- ( {P} -> U e. NN0 )")
    e = S.add("eqid", "", f"|- {FR} = {FR}")
    fn = S.add("nn0frecs1", e)
    nx = S.add("nn0ex", "")
    fx = S.add("fnex", "", f"|- ( ( {FR} Fn NN0 /\\ NN0 e. _V ) -> "
               f"{FR} e. _V )")
    x = S.add("mp2an", f"{fn} {nx} {fx}")
    xe = S.add("a1i", x, f"|- ( {P} -> {FR} e. _V )")
    S.add("ovmpod", f"{df} {fe} {k} {u} {xe}",
          f"|- ( {P} -> {FKU} = {FR} )")
    return thm("tsubstfrecs", "The substitution ~ df-tsubst of a term "
               "` U ` for the bound variable ` K ` is a function defined "
               "by recursion over all smaller codes.",
               f"|- ( {P} -> {FKU} = {FR} )", S.steps,
               ["$d g k u x $.", "$d g k u x K $.", "$d g k u x U $."])


def tsubstfn():
    P = "( K e. NN0 /\\ U e. NN0 )"
    S = Steps()
    fr = S.add("tsubstfrecs", "", f"|- ( {P} -> {FKU} = {FR} )")
    e = S.add("eqid", "", f"|- {FR} = {FR}")
    fn = S.add("nn0frecs1", e)
    b = S.add("fneq1d", fr, f"|- ( {P} -> ( {FKU} Fn NN0 <-> "
              f"{FR} Fn NN0 ) )")
    S.add("mpbiri", f"{fn} {b}")
    return thm("tsubstfn", "The substitution ~ df-tsubst in a term is a "
               "function on ` NN0 ` .", f"|- ( {P} -> {FKU} Fn NN0 )",
               S.steps, ["$d g x $.", "$d g x K $.", "$d g x U $."])


def tsubstval():
    P = "( K e. NN0 /\\ U e. NN0 /\\ N e. NN0 )"
    S = Steps()
    k = S.add("simp1", "", f"|- ( {P} -> K e. NN0 )")
    u = S.add("simp2", "", f"|- ( {P} -> U e. NN0 )")
    n = S.add("simp3", "", f"|- ( {P} -> N e. NN0 )")
    j = S.add("jca", f"{k} {u}")
    fr = S.via("syl", j, "tsubstfrecs",
               f"( ( K e. NN0 /\\ U e. NN0 ) -> {FKU} = {FR} )")
    a = S.add("fveq1d", fr, f"|- ( {P} -> ( {FKU} ` N ) = ( {FR} ` N ) )")
    e = S.add("eqid", "", f"|- {FR} = {FR}")
    HF = res(FR, "N")
    H = res(FKU, "N")
    b0 = S.add("nn0frecs2", e, f"|- ( N e. NN0 -> ( {FR} ` N ) = "
               f"( N {G} {HF} ) )")
    b = S.add("syl", f"{n} {b0}")
    frc = S.add("eqcomd", fr)
    r = S.add("reseq1d", frc, f"|- ( {P} -> {HF} = {H} )")
    o = S.add("oveq2d", r, f"|- ( {P} -> ( N {G} {HF} ) = ( N {G} {H} ) )")
    D, cs = stepcong(S, FKU, "N")
    gi = S.add("eqid", "", f"|- {G} = {G}")
    ov = S.add("ovmpoga", f"{cs} {gi}",
               f"|- ( ( N e. _V /\\ {H} e. _V /\\ {R(D)} e. _V ) -> "
               f"( N {G} {H} ) = {R(D)} )")
    nv = S.add("elexd", n)
    fx = S.add("ovex", "", f"|- {FKU} e. _V")
    hx = S.add("resex", fx, f"|- {H} e. _V")
    hv = S.add("a1i", hx, f"|- ( {P} -> {H} e. _V )")
    dv = S.exists(P, D, {"N": n, "U": u})
    c = S.add("syl3anc", f"{nv} {hv} {dv} {ov}")
    e1 = S.add("eqtrd", f"{a} {b}")
    e2 = S.add("eqtrd", f"{e1} {o}")
    S.add("eqtrd", f"{e2} {c}")
    return thm("tsubstval", "The value of the substitution ~ df-tsubst at "
               "a code ` N ` , unfolded from its definition with "
               "~ nn0frecs2 .",
               f"|- ( {P} -> ( {FKU} ` N ) = {R(D)} )", S.steps,
               ["$d g x $.", "$d g x K $.", "$d g x U $.", "$d g x N $."])


# Constructor equations.

CTORS = {
    # name: (code, variables, tag, tag lemma, closure lemma)
    "bvar": ("( BVar ` A )", ["A"], 0, "tcbvartag", "tcbvarcl"),
    "fvar": ("( FVar ` A )", ["A"], 1, "tcfvartag", "tcfvarcl"),
    "zero": ("0n", [], 2, "tczerotag", "tczeronn0"),
    "one": ("1n", [], 3, "tconetag", "tconenn0"),
    "pln": ("( A +n B )", ["A", "B"], 4, "tcplntag", "tcplncl"),
    "mun": ("( A .n B )", ["A", "B"], 5, "tcmuntag", "tcmuncl"),
}


def nnante(vs):
    if len(vs) == 1:
        return f"{vs[0]} e. NN0"
    return "( " + " /\\ ".join(f"{v} e. NN0" for v in vs) + " )"


def apply(S, facts, vs, ref, stmt):
    """Applies a lemma with antecedent ` vs e. NN0 ` to the facts."""
    if not vs:
        return S.add(ref, "", "|- " + stmt)
    if len(vs) == 1:
        return S.via("syl", facts[vs[0]], ref, stmt)
    syl = "syl2anc" if len(vs) == 2 else "syl3anc"
    return S.via(syl, " ".join(facts[v] for v in vs), ref, stmt)


def ifchain(S, P, E, decide):
    """Walks the nested ` if ` in ` E ` ; ` decide ` gives, per level, a
    pair of a truth value and a step proving the condition or its
    negation.  Returns the branch and the step proving ` E = branch ` ."""
    cur, acc = E, None
    for truth, s in decide:
        if truth:
            new = cur[2]
            st = S.add("iftrued", s, f"|- ( {P} -> {R(cur)} = {R(new)} )")
        else:
            new = cur[3]
            st = S.add("iffalsed", s, f"|- ( {P} -> {R(cur)} = {R(new)} )")
        acc = st if acc is None else S.add("eqtrd", f"{acc} {st}")
        cur = new
        if truth:
            break
    return cur, acc


def ctoreq(F, c, P, facts, extra=None):
    """Steps proving the value of ` F ` at constructor ` c ` under ` P ` .

    ` facts ` maps variable names (and "K", "U") to steps proving that
    they are in ` NN0 ` .  ` extra ` gives the first condition for
    TSubst.  Returns the steps, the left and the right side.
    """
    S = Steps()
    fs = {v: S.add(r, "", f"|- ( {P} -> {v} e. NN0 )")
          for v, r in facts.items()}
    N, vs, tag, taglem, cl = CTORS[c]
    if c in ("zero", "one"):
        n = S.a1(P, cl, f"{N} e. NN0")
    else:
        n = apply(S, fs, vs, cl, f"( {nnante(vs)} -> {N} e. NN0 )")
    if vs:
        ts = apply(S, fs, vs, taglem,
                   f"( {nnante(vs)} -> ( CTag ` {N} ) = {tag} )")
    else:
        ts = S.a1(P, taglem, f"( CTag ` {N} ) = {tag}")
    E = unfolded(F, N)
    if F == FKU:
        ks = [fs["K"], fs["U"], n]
        uv = S.via("syl3anc", " ".join(ks), "tsubstval",
                   f"( ( K e. NN0 /\\ U e. NN0 /\\ {N} e. NN0 ) -> "
                   f"( {FKU} ` {N} ) = {R(E)} )")
    else:
        uv = S.via("syl", n, f"{NAMES[F]}val",
                   f"( {N} e. NN0 -> ( {F} ` {N} ) = {R(E)} )")
    first = {"TBSh": 0, "TSh": 1}.get(F)
    decide = []
    conds = ([] if first is None else [first]) + [4, 5]
    if first is None:
        decide.append(extra(S, fs, N))
    for cv in conds:
        if cv == tag:
            decide.append((True, ts))
            break
        ne = S.add("eqnetrd", f"{ts} " + S.add(
            "a1i", numne(S, tag, cv), f"|- ( {P} -> {tag} =/= {cv} )"))
        decide.append((False, S.add("neneqd", ne)))
    br, ev = ifchain(S, P, E, decide)
    step = S.add("eqtrd", f"{uv} {ev}")
    Fs = F
    H = res(Fs, N)
    if c in ("pln", "mun"):
        mp = {}
        for acc, v, gt in (("CFst", "A", "gt1"), ("CSnd", "B", "gt2")):
            key = f"( {H} ` ( {acc} ` {N} ) )"
            word = {"CFst": "fst", "CSnd": "snd"}[acc]
            a = apply(S, fs, vs, f"tc{c}{word}",
                      f"( {nnante(vs)} -> ( {acc} ` {N} ) = {v} )")
            h1 = S.add("fveq2d", a, f"|- ( {P} -> {key} = ( {H} ` {v} ) )")
            lt = apply(S, fs, vs, f"tc{c}{gt}",
                       f"( {nnante(vs)} -> {v} < {N} )")
            h2 = S.via("syl3anc", f"{n} {fs[v]} {lt}", "nn0frecsres",
                       f"( ( {N} e. NN0 /\\ {v} e. NN0 /\\ {v} < {N} ) -> "
                       f"( {H} ` {v} ) = ( {Fs} ` {v} ) )")
            mp[key] = (f"( {Fs} ` {v} )", S.add("eqtrd", f"{h1} {h2}"))
        new, s = S.cong(P, br, mp)
        step = S.add("eqtrd", f"{step} {s}")
        br = new
    elif c in ("bvar", "fvar") and isinstance(br, tuple):
        key = f"( CArg ` {N} )"
        a = apply(S, fs, vs, f"tc{c}arg",
                  f"( {nnante(vs)} -> {key} = A )")
        new, s = S.cong(P, br, {key: ("A", a)})
        if s is not None:
            step = S.add("eqtrd", f"{step} {s}")
            br = new
    return S, f"( {F} ` {N} )", R(br)


def tbstheorems(F):
    out = [fnthm(F), valthm(F)]
    nm = NAMES[F]
    for c in ("bvar", "fvar", "zero", "one", "pln", "mun"):
        N, vs, *_ = CTORS[c]
        if c in ("zero", "one"):
            P = f"{N} e. NN0"
            S, lhs, rhs = ctoreq(F, c, P, {})
            # The context is the closure fact itself.
            S.add("tczeronn0" if c == "zero" else "tconenn0", "")
            last = S.steps[-2][0]
            S.add("ax-mp", f"{S.steps[-1][0]} {last}")
            concl = f"|- {lhs} = {rhs}"
        else:
            P = nnante(vs)
            facts = ({"A": "id"} if len(vs) == 1
                     else {"A": "simpl", "B": "simpr"})
            S, lhs, rhs = ctoreq(F, c, P, facts)
            concl = f"|- ( {P} -> {lhs} = {rhs} )"
        out.append(thm(f"{nm}{c}", text(F, c), concl, S.steps))
    return out


DESC = {
    "bvar": "a bound variable",
    "fvar": "a free variable",
    "zero": "the constant zero",
    "one": "the constant one",
    "pln": "a sum",
    "mun": "a product",
}


def text(F, c):
    """Describes the value of ` F ` at constructor ` c ` ."""
    return (f"The value of {WHAT[F]} at {DESC[c]}, see ~ "
            f"{'tsubstval' if F == FKU else NAMES[F] + 'val'} .")


def tsubsttheorems():
    out = [tsubstfrecs(), tsubstfn(), tsubstval()]
    KUA = "( K e. NN0 /\\ U e. NN0 )"

    def notbvar(lem, vs):
        def go(S, fs, N):
            ne = apply(S, fs, vs + ["K"], lem,
                       f"( {nnante(vs + ['K'])} -> {N} =/= ( BVar ` K ) )")
            return False, S.add("neneqd", ne)
        return go

    # The bound variable K itself.
    def same(S, fs, N):
        return True, S.add("eqidd", "", f"|- ( {KUA} -> {N} = {N} )")
    S = Steps()
    k = S.add("simpl", "", f"|- ( {KUA} -> K e. NN0 )")
    u = S.add("simpr", "", f"|- ( {KUA} -> U e. NN0 )")
    n = S.via("syl", k, "tcbvarcl", "( K e. NN0 -> ( BVar ` K ) e. NN0 )")
    N = "( BVar ` K )"
    E = unfolded(FKU, N)
    v = S.via("syl3anc", f"{k} {u} {n}", "tsubstval",
              f"( ( K e. NN0 /\\ U e. NN0 /\\ {N} e. NN0 ) -> "
              f"( {FKU} ` {N} ) = {R(E)} )")
    t = S.add("eqidd", "", f"|- ( {KUA} -> {N} = {N} )")
    i = S.add("iftrued", t, f"|- ( {KUA} -> {R(E)} = U )")
    S.add("eqtrd", f"{v} {i}")
    out.append(thm("tsubstbvar", "Substituting ` U ` for the bound "
                   "variable ` K ` in the term ` ( BVar `` K ) ` gives "
                   "` U ` , see ~ tsubstval .",
                   f"|- ( {KUA} -> ( {FKU} ` {N} ) = U )", S.steps))
    # Another bound variable.
    P3 = "( K e. NN0 /\\ U e. NN0 /\\ A e. NN0 )"
    P = f"( {P3} /\\ A =/= K )"

    def other(S, fs, N):
        eq = S.via("syl2anc", f"{fs['A']} {fs['K']}", "tcbvareq",
                   f"( ( A e. NN0 /\\ K e. NN0 ) -> ( {N} = "
                   "( BVar ` K ) <-> A = K ) )")
        ne = S.add("simpr", "", f"|- ( {P} -> A =/= K )")
        nn = S.add("neneqd", ne)
        return False, S.add("mtbird", f"{nn} {eq}")
    S, lhs, rhs = ctoreq(FKU, "bvar", P,
                         {"K": "simpl1", "U": "simpl2", "A": "simpl3"},
                         other)
    S.add("ex", S.steps[-1][0])
    out.append(thm("tsubstbvarne", "Substituting for the bound variable "
                   "` K ` leaves another bound variable unchanged, see "
                   "~ tsubstval .",
                   f"|- ( {P3} -> ( A =/= K -> {lhs} = {rhs} ) )", S.steps))
    for c, lem, facts, P in (
        ("fvar", "tcfvarnebvar", {"K": "simp1", "U": "simp2",
                                  "A": "simp3"}, P3),
        ("zero", "tczeronebvar", {"K": "simpl", "U": "simpr"}, KUA),
        ("one", "tconenebvar", {"K": "simpl", "U": "simpr"}, KUA),
        ("pln", "tcplnnebvar", {"K": "simpll", "U": "simplr",
                                "A": "simprl", "B": "simprr"},
         f"( {KUA} /\\ ( A e. NN0 /\\ B e. NN0 ) )"),
        ("mun", "tcmunnebvar", {"K": "simpll", "U": "simplr",
                                "A": "simprl", "B": "simprr"},
         f"( {KUA} /\\ ( A e. NN0 /\\ B e. NN0 ) )"),
    ):
        vs = CTORS[c][1]
        S, lhs, rhs = ctoreq(FKU, c, P, facts, notbvar(lem, vs))
        out.append(thm(f"tsubst{c}", text(FKU, c),
                       f"|- ( {P} -> {lhs} = {rhs} )", S.steps))
    return out


ALL = tbstheorems("TBSh") + tbstheorems("TSh") + tsubsttheorems()
