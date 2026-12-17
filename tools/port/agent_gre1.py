"""Simultaneous substitution ` TRewn ` in term codes and ` FRewn ` in formula
codes: recursion equations, the lifted substitution under a quantifier,
closure of semiterms and semiformulas, dependence only on the values below
the level, and the identity substitution ` BVar ` ."""
import agent_gfsc as gf
import agent_gtcl as gt
from agent_gtcl import Ctx

AUTHOR = "opus"
MOD = None
INFRA = ("Simultaneous substitution corresponds to rewriting, Rew, in the "
         "Foundation library for Lean.")


def R(t):
    """Renders a tree as set.mm tokens."""
    if isinstance(t, str):
        return t
    k = t[0]
    if k == "ov":
        return f"( {R(t[1])} {R(t[2])} {R(t[3])} )"
    if k == "co":
        return f"( {R(t[1])} o. {R(t[2])} )"
    if k == "fv":
        return f"( {R(t[1])} ` {R(t[2])} )"
    if k == "if":
        return f"if ( {R(t[1])} , {R(t[2])} , {R(t[3])} )"
    if k == "eq":
        return f"{R(t[1])} = {R(t[2])}"
    if k == "br":
        return f"{R(t[1])} {R(t[2])} {R(t[3])}"
    if k == "mpo":
        return f"( {t[1]} e. {R(t[2])} , {t[3]} e. {R(t[4])} |-> {R(t[5])} )"
    if k == "mpt":
        return f"( {t[1]} e. {R(t[2])} |-> {R(t[3])} )"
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
    if t[0] == "mpt":
        return ("mpt", t[1], sub(t[2], m), sub(t[3], m))
    return (t[0],) + tuple(sub(x, m) for x in t[1:])


WFF = ("eq", "br")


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

    def refl(self, ctx, t):
        if isinstance(t, tuple) and t[0] in WFF:
            return self.add("biidd", "", f"( {ctx} -> ( {R(t)} <-> {R(t)} ) )")
        return self.add("eqidd", "", f"( {ctx} -> {R(t)} = {R(t)} )")

    def eqf(self, ctx, a, b):
        if isinstance(a, tuple) and a[0] in WFF:
            return f"( {ctx} -> ( {R(a)} <-> {R(b)} ) )"
        return f"( {ctx} -> {R(a)} = {R(b)} )"

    def cong(self, ctx, t, m):
        """Proves ` ( ctx -> t = t' ) ` , or a biconditional for a wff.
        ` m ` maps renderings of subterms to pairs of the new term and a
        step.  Returns the new tree and the step, or None for no change."""
        key = R(t)
        if key in m:
            return m[key]
        if isinstance(t, str):
            return t, None
        k = t[0]
        if k in ("mpo", "mpt"):
            b = t[5] if k == "mpo" else t[3]
            body, s = self.cong(ctx, b, m)
            if s is None:
                return t, None
            new = t[:-1] + (body,)
            ref = "mpoeq3dv" if k == "mpo" else "mpteq2dv"
            return new, self.add(ref, s, self.eqf(ctx, t, new))
        if k == "ov":
            parts = [t[2], t[1], t[3]]
        elif k == "br":
            parts = [t[1], t[3]]
        else:
            parts = list(t[1:])
        res = [self.cong(ctx, p, m) for p in parts]
        if all(s is None for _, s in res):
            return t, None
        olds = list(parts)
        if k == "ov":
            new = ("ov", res[1][0], res[0][0], res[2][0])
            if res[0][1] is None:
                res, olds, ref = res[1:], olds[1:], "oveq12d"
            else:
                ref = "oveq123d"
        elif k == "fv":
            new = ("fv", res[0][0], res[1][0])
            if res[0][1] is None:
                res, olds, ref = res[1:], olds[1:], "fveq2d"
            else:
                ref = "fveq12d"
        elif k == "co":
            new = ("co", res[0][0], res[1][0])
            if res[0][1] is None:
                res, olds, ref = res[1:], olds[1:], "coeq2d"
            else:
                ref = "coeq12d"
        elif k == "if":
            new = ("if", res[0][0], res[1][0], res[2][0])
            ref = "ifbieq12d"
        elif k == "eq":
            new = ("eq", res[0][0], res[1][0])
            ref = "eqeq12d"
        else:
            new = ("br", res[0][0], t[2], res[1][0])
            ref = "breq12d"
        names = []
        for old, (_, s) in zip(olds, res):
            names.append(s if s is not None else self.refl(ctx, old))
        return new, self.add(ref, " ".join(names), self.eqf(ctx, t, new))

    def exists(self, ctx, t, leaves):
        """Proves ` ( ctx -> t e. _V ) ` ; ` leaves ` gives steps for atoms."""
        if isinstance(t, str):
            return leaves[t]
        if t[0] == "if":
            a = self.exists(ctx, t[2], leaves)
            b = self.exists(ctx, t[3], leaves)
            return self.add("ifexd", f"{a} {b}", f"( {ctx} -> {R(t)} e. _V )")
        kind = "fvexd" if t[0] == "fv" else "ovexd"
        return self.add(kind, "", f"( {ctx} -> {R(t)} e. _V )")


def thm(label, text, concl, steps, dv=None):
    """Packs one theorem with no Lean counterpart of the same statement."""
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


def res(F, N):
    return f"( {F} |` ( 0 ..^ {N} ) )"


# Terms: ` TRewn ` .

CT = ("fv", "CTag", "x")
G1 = ("fv", "g", ("fv", "CFst", "x"))
G2 = ("fv", "g", ("fv", "CSnd", "x"))
TAIL = ("if", ("eq", CT, "4"), ("ov", G1, "+n", G2),
        ("if", ("eq", CT, "5"), ("ov", G1, ".n", G2), "x"))


def tbody(s):
    return ("if", ("eq", CT, "0"), ("fv", s, ("fv", "CArg", "x")), TAIL)


def mpo(body):
    return f"( x e. _V , g e. _V |-> {R(body)} )"


def frecs(body):
    return f"frecs ( < , NN0 , {mpo(body)} )"


DFT = f"|- TRewn = ( s e. _V |-> {frecs(tbody('s'))} )"
TRS = "( TRewn ` S )"
FRS = frecs(tbody("S"))
TDV = ["$d g s x $.", "$d g s x S $."]


def trewnfrecs():
    P = "S e. V"
    S = Steps()
    d = S.add("df-trewn", "", DFT)
    cs = "s = S"
    i = S.add("id", "", f"( {cs} -> {cs} )")
    C1, sc = S.cong(cs, tbody("s"), {"s": ("S", i)})
    me = S.add("mpoeq3dv", sc, f"( {cs} -> {mpo(tbody('s'))} = {mpo(C1)} )")
    r = S.add("eqidd", "", f"( {cs} -> < = < )")
    a = S.add("eqidd", "", f"( {cs} -> NN0 = NN0 )")
    fe = S.via("syl3anc", f"{r} {a} {me}", "frecseq123",
               f"( ( < = < /\\ NN0 = NN0 /\\ {mpo(tbody('s'))} = {mpo(C1)} ) "
               f"-> {frecs(tbody('s'))} = {FRS} )")
    sv = S.add("elex", "", f"( {P} -> S e. _V )")
    e = S.add("eqid", "", f"{FRS} = {FRS}")
    fn = S.add("nn0frecs1", e)
    nx = S.add("nn0ex", "")
    fx = S.add("fnex", "", f"( ( {FRS} Fn NN0 /\\ NN0 e. _V ) -> "
               f"{FRS} e. _V )")
    x = S.add("mp2an", f"{fn} {nx} {fx}")
    xe = S.add("a1i", x, f"( {P} -> {FRS} e. _V )")
    S.add("fvmptd3", f"{d} {fe} {sv} {xe}", f"( {P} -> {TRS} = {FRS} )")
    return thm("trewnfrecs", "The simultaneous substitution ~ df-trewn of "
               "the terms ` ( S `` i ) ` for the bound variables in a term is "
               "a function defined by recursion over all smaller codes.",
               f"|- ( {P} -> {TRS} = {FRS} )", S.steps, TDV)


def trewnfn():
    P = "S e. V"
    S = Steps()
    fr = S.add("trewnfrecs", "", f"( {P} -> {TRS} = {FRS} )")
    e = S.add("eqid", "", f"{FRS} = {FRS}")
    fn = S.add("nn0frecs1", e)
    b = S.add("fneq1d", fr, f"( {P} -> ( {TRS} Fn NN0 <-> {FRS} Fn NN0 ) )")
    S.add("mpbiri", f"{fn} {b}")
    return thm("trewnfn", "The simultaneous substitution ~ df-trewn in a "
               "term is a function on ` NN0 ` .",
               f"|- ( {P} -> {TRS} Fn NN0 )", S.steps, TDV)


def tunfold(N, F=TRS, s="S"):
    """The value of ` TRewn ` at ` N ` given by ~ trewnval ."""
    return sub(tbody(s), {"x": N, "g": res(F, N)})


def trewnval():
    P = "( S e. V /\\ N e. NN0 )"
    S = Steps()
    sv = S.add("simpl", "", f"( {P} -> S e. V )")
    n = S.add("simpr", "", f"( {P} -> N e. NN0 )")
    fr = S.via("syl", sv, "trewnfrecs", f"( S e. V -> {TRS} = {FRS} )")
    a = S.add("fveq1d", fr, f"( {P} -> ( {TRS} ` N ) = ( {FRS} ` N ) )")
    e = S.add("eqid", "", f"{FRS} = {FRS}")
    G = mpo(tbody("S"))
    HF = res(FRS, "N")
    H = res(TRS, "N")
    b0 = S.add("nn0frecs2", e, f"( N e. NN0 -> ( {FRS} ` N ) = "
               f"( N {G} {HF} ) )")
    b = S.add("syl", f"{n} {b0}")
    frc = S.add("eqcomd", fr)
    r = S.add("reseq1d", frc, f"( {P} -> {HF} = {H} )")
    o = S.add("oveq2d", r, f"( {P} -> ( N {G} {HF} ) = ( N {G} {H} ) )")
    ctx = f"( x = N /\\ g = {H} )"
    sx = S.add("simpl", "", f"( {ctx} -> x = N )")
    sg = S.add("simpr", "", f"( {ctx} -> g = {H} )")
    D, cs = S.cong(ctx, tbody("S"), {"x": ("N", sx), "g": (H, sg)})
    assert R(D) == R(tunfold("N"))
    gi = S.add("eqid", "", f"{G} = {G}")
    ov = S.add("ovmpoga", f"{cs} {gi}",
               f"( ( N e. _V /\\ {H} e. _V /\\ {R(D)} e. _V ) -> "
               f"( N {G} {H} ) = {R(D)} )")
    nv = S.add("elexd", n)
    fx = S.add("fvex", "", f"{TRS} e. _V")
    hx = S.add("resex", fx, f"{H} e. _V")
    hv = S.add("a1i", hx, f"( {P} -> {H} e. _V )")
    dv = S.exists(P, D, {"N": nv})
    c = S.add("syl3anc", f"{nv} {hv} {dv} {ov}")
    e1 = S.add("eqtrd", f"{a} {b}")
    e2 = S.add("eqtrd", f"{e1} {o}")
    S.add("eqtrd", f"{e2} {c}")
    return thm("trewnval", "The value of the simultaneous substitution "
               "~ df-trewn at a code ` N ` , unfolded from its definition "
               "with ~ nn0frecs2 .",
               f"|- ( {P} -> ( {TRS} ` N ) = {R(D)} )", S.steps,
               TDV + ["$d g x N $."])


TCTORS = {
    # name: (code, variables, tag)
    "bvar": ("( BVar ` A )", ["A"], 0),
    "fvar": ("( FVar ` A )", ["A"], 1),
    "zero": ("0n", [], 2),
    "one": ("1n", [], 3),
    "pln": ("( A +n B )", ["A", "B"], 4),
    "mun": ("( A .n B )", ["A", "B"], 5),
}
TCL = {"bvar": "tcbvarcl", "fvar": "tcfvarcl", "zero": "tczeronn0",
       "one": "tconenn0", "pln": "tcplncl", "mun": "tcmuncl"}
TTAG = {"bvar": "tcbvartag", "fvar": "tcfvartag", "zero": "tczerotag",
        "one": "tconetag", "pln": "tcplntag", "mun": "tcmuntag"}


def nnante(vs):
    if len(vs) == 1:
        return f"{vs[0]} e. NN0"
    return "( " + " /\\ ".join(f"{v} e. NN0" for v in vs) + " )"


def tapply(S, P, facts, vs, ref, stmt):
    """An instance of a lemma with antecedent ` vs e. NN0 ` under ` P ` ."""
    if not vs:
        return S.a1(P, ref, stmt)
    if len(vs) == 1:
        return S.via("syl", facts[vs[0]], ref, f"( {nnante(vs)} -> {stmt} )")
    return S.via("syl2anc", " ".join(facts[v] for v in vs), ref,
                 f"( {nnante(vs)} -> {stmt} )")


def trewnctor(c):
    N, vs, tag = TCTORS[c]
    P = "( " + " /\\ ".join(["S e. V"] + [f"{v} e. NN0" for v in vs]) + " )"
    if not vs:
        P = "S e. V"
    S = Steps()
    if vs:
        sels = ["simpl", "simpr"] if len(vs) == 1 else ["simp1", "simp2",
                                                        "simp3"]
        sv = S.add(sels[0], "", f"( {P} -> S e. V )")
        fs = {v: S.add(sels[i + 1], "", f"( {P} -> {v} e. NN0 )")
              for i, v in enumerate(vs)}
    else:
        sv = S.add("id", "", f"( {P} -> S e. V )")
        fs = {}
    n = tapply(S, P, fs, vs, TCL[c], f"{N} e. NN0")
    ts = tapply(S, P, fs, vs, TTAG[c], f"( CTag ` {N} ) = {tag}")
    E = tunfold(N)
    cur = S.via("syl2anc", f"{sv} {n}", "trewnval",
                f"( ( S e. V /\\ {N} e. NN0 ) -> ( {TRS} ` {N} ) = {R(E)} )")
    for cv in (0, 4, 5):
        if cv == tag:
            new = E[2]
            st = S.add("iftrued", ts, f"( {P} -> {R(E)} = {R(new)} )")
            cur = S.add("eqtrd", f"{cur} {st}")
            E = new
            break
        ne = S.add("eqnetrd", f"{ts} " + S.add(
            "a1i", numne(S, tag, cv), f"( {P} -> {tag} =/= {cv} )"))
        nn = S.add("neneqd", ne)
        new = E[3]
        st = S.add("iffalsed", nn, f"( {P} -> {R(E)} = {R(new)} )")
        cur = S.add("eqtrd", f"{cur} {st}")
        E = new
    H = res(TRS, N)
    if c in ("pln", "mun"):
        mp = {}
        for acc, v, gt_ in (("CFst", "A", "gt1"), ("CSnd", "B", "gt2")):
            key = f"( {H} ` ( {acc} ` {N} ) )"
            word = {"CFst": "fst", "CSnd": "snd"}[acc]
            a = tapply(S, P, fs, vs, f"tc{c}{word}", f"( {acc} ` {N} ) = {v}")
            h1 = S.add("fveq2d", a, f"( {P} -> {key} = ( {H} ` {v} ) )")
            lt = tapply(S, P, fs, vs, f"tc{c}{gt_}", f"{v} < {N}")
            h2 = S.via("syl3anc", f"{n} {fs[v]} {lt}", "nn0frecsres",
                       f"( ( {N} e. NN0 /\\ {v} e. NN0 /\\ {v} < {N} ) -> "
                       f"( {H} ` {v} ) = ( {TRS} ` {v} ) )")
            mp[key] = (f"( {TRS} ` {v} )", S.add("eqtrd", f"{h1} {h2}"))
        E2, s = S.cong(P, E, mp)
        cur = S.add("eqtrd", f"{cur} {s}")
        E = E2
    elif c == "bvar":
        key = f"( CArg ` {N} )"
        a = tapply(S, P, fs, vs, "tcbvararg", f"{key} = A")
        E2, s = S.cong(P, E, {key: ("A", a)})
        cur = S.add("eqtrd", f"{cur} {s}")
        E = E2
    concl = f"|- ( {P} -> ( {TRS} ` {N} ) = {R(E)} )"
    return thm(f"trewn{c}", TTEXT[c], concl, S.steps)


TTEXT = {
    "bvar": "Simultaneous substitution ~ df-trewn replaces the bound "
            "variable of index ` A ` by the term ` ( S `` A ) ` .",
    "fvar": "Simultaneous substitution ~ df-trewn leaves a free variable "
            "unchanged.",
    "zero": "Simultaneous substitution ~ df-trewn leaves the constant zero "
            "unchanged.",
    "one": "Simultaneous substitution ~ df-trewn leaves the constant one "
           "unchanged.",
    "pln": "Simultaneous substitution ~ df-trewn in a sum substitutes in "
           "both summands.",
    "mun": "Simultaneous substitution ~ df-trewn in a product substitutes in "
           "both factors.",
}


# Formulas: ` FRewn ` .

TAG = ("fv", "CTag", "x")
FST = ("fv", "CFst", "x")
SND = ("fv", "CSnd", "x")
ARG = ("fv", "CArg", "x")


def code(tag, inner):
    return ("ov", ("ov", tag, "NPair", inner), "+", "1")


def lift(s):
    return ("ov", ("fv", "BVar", "0"), "Consn", ("co", "TBSh", s))


def L(s):
    return R(lift(s))


def fchain(s):
    TR = ("fv", "TRewn", s)
    atom = ("ov", ("fv", TR, FST), "NPair", ("fv", TR, SND))
    conn = ("ov", ("fv", ("fv", "g", FST), s), "NPair",
            ("fv", ("fv", "g", SND), s))
    quant = ("fv", ("fv", "g", ARG), lift(s))
    return ("if", ("br", TAG, "<", "4"), code(TAG, atom),
            ("if", ("br", TAG, "<", "6"), "x",
             ("if", ("br", TAG, "<", "8"), code(TAG, conn),
              ("if", ("br", TAG, "<", "; 1 0"), code(TAG, quant), "x"))))


MAP = "( NN0 ^m NN0 )"
FBODY = ("mpt", "s", MAP, fchain("s"))
DFF = f"|- FRewn = frecs ( < , NN0 , ( x e. _V , g e. _V |-> {R(FBODY)} ) )"


def frewnfn():
    S = Steps()
    d = S.add("df-frewn", "", DFF)
    S.add("nn0frecs1", d)
    return thm("frewnfn", "The simultaneous substitution ~ df-frewn is "
               "defined on all codes.", "|- FRewn Fn NN0", S.steps,
               ["$d g s x $."])


def frewnval():
    H = res("FRewn", "N")
    P0 = f"( x = N /\\ g = {H} )"
    S = Steps()
    sx = S.add("simpl", "", f"( {P0} -> x = N )")
    sg = S.add("simpr", "", f"( {P0} -> g = {H} )")
    D, sb = S.cong(P0, FBODY, {"x": ("N", sx), "g": (H, sg)})
    dd = S.add("df-frewn", "", DFF)
    v = S.add("nn0frecsval", f"{dd} {sb}",
              f"( ( N e. NN0 /\\ {R(D)} e. _V ) -> ( FRewn ` N ) = {R(D)} )")
    mx = S.add("ovex", "", f"{MAP} e. _V")
    de = S.add("mptex", mx, f"{R(D)} e. _V")
    S.add("mpan2", f"{de} {v}")
    return thm("frewnval", "The value of the simultaneous substitution "
               "~ df-frewn at a code ` N ` , a function of the substitution "
               "` s ` , unfolded from its definition with ~ nn0frecsval .",
               f"|- ( N e. NN0 -> ( FRewn ` N ) = {R(D)} )", S.steps,
               ["$d g s x $.", "$d g s x N $."])


def fsubE(N, s):
    """The value ` ( ( FRewn ` N ) ` s ) ` given by ~ frewnlemval ."""
    return sub(fchain("s"), {"x": N, "g": res("FRewn", N), "s": s})


def frewnlemval():
    P = f"( N e. NN0 /\\ S e. {MAP} )"
    S = Steps()
    n = S.add("simpl", "", f"( {P} -> N e. NN0 )")
    sm = S.add("simpr", "", f"( {P} -> S e. {MAP} )")
    D = sub(FBODY, {"x": "N", "g": res("FRewn", "N")})
    v = S.via("syl", n, "frewnval", f"( N e. NN0 -> ( FRewn ` N ) = {R(D)} )")
    C1 = f"( {P} /\\ s = S )"
    ss = S.add("simpr", "", f"( {C1} -> s = S )")
    E, se = S.cong(C1, D[3], {"s": ("S", ss)})
    assert R(E) == R(fsubE("N", "S"))
    nv = S.add("elexd", n)
    ex = S.exists(P, E, {"N": nv})
    S.add("fvmptd", f"{v} {se} {sm} {ex}")
    return thm("frewnlemval", "The value of ~ df-frewn at a code ` N ` and "
               "a substitution ` S ` .  Lemma for the equations of "
               "simultaneous substitution at each formula constructor.",
               f"|- ( {P} -> ( ( FRewn ` N ) ` S ) = {R(E)} )", S.steps,
               ["$d s N $.", "$d s S $."])


FCTORS = {
    "eq": ("=n", "0", "atom"), "ne": ("=/=n", "1", "atom"),
    "lt": ("<n", "2", "atom"), "nlt": ("-.<n", "3", "atom"),
    "top": ("T.n", "4", "const"), "bot": ("F.n", "5", "const"),
    "an": ("/\\n", "6", "conn"), "or": ("\\/n", "7", "conn"),
    "al": ("A.n", "8", "quant"), "ex": ("E.n", "9", "quant"),
}


def ctor(stem, a, b=None):
    tok, _, kind = FCTORS[stem]
    if kind == "const":
        return tok
    if kind == "quant":
        return f"( {tok} ` {a} )"
    return f"( {a} {tok} {b} )"


def fapp(x, s="S"):
    return f"( ( FRewn ` {x} ) ` {s} )"


def tapp(x, s="S"):
    return f"( ( TRewn ` {s} ) ` {x} )"


SM = f"S e. {MAP}"


def frewnctor(stem):
    tok, t, kind = FCTORS[stem]
    S = Steps()
    N0 = ctor(stem, "A", "B")
    AB = "( A e. NN0 /\\ B e. NN0 )"
    if kind == "atom":
        X, Y = tapp("A"), tapp("B")
    elif kind == "conn":
        X, Y = fapp("A"), fapp("B")
    elif kind == "quant":
        X = fapp("A", L("S"))
    XY = f"( {X} e. NN0 /\\ {Y} e. NN0 )" if kind in ("atom", "conn") \
        else None
    if kind == "const":
        P = SM
        sm = S.add("id", "", f"( {P} -> {SM} )")
        nn = S.a1(P, f"fc{stem}nn0", f"{N0} e. NN0")
    else:
        if kind == "quant":
            P = f"( {SM} /\\ A e. NN0 /\\ {X} e. NN0 )"
        else:
            P = f"( {SM} /\\ {AB} /\\ {XY} )"
        sm = S.add("simp1", "", f"( {P} -> {SM} )")
        ab = S.add("simp2", "", f"( {P} -> "
                   f"{'A e. NN0' if kind == 'quant' else AB} )")
        ex = S.add("simp3", "", f"( {P} -> "
                   f"{XY if XY else X + ' e. NN0'} )")
    ante = "A e. NN0" if kind == "quant" else AB

    def fact(name, stmt):
        if kind == "const":
            return S.a1(P, name, stmt)
        return S.via("syl", ab, name, f"( {ante} -> {stmt} )")

    if kind != "const":
        nn = fact(f"fc{stem}nn0", f"{N0} e. NN0")
    E = fsubE(N0, "S")
    lhs = fapp(N0)
    cur = S.via("syl2anc", f"{nn} {sm}", "frewnlemval",
                f"( ( {N0} e. NN0 /\\ {SM} ) -> {lhs} = {R(E)} )")
    TG = f"( CTag ` {N0} )"
    tageq = fact(f"fc{stem}tag", f"{TG} = {t}")
    lim = {"atom": "4", "const": "6", "conn": "8", "quant": "; 1 0"}[kind]
    nlim = {"const": "4", "conn": "6", "quant": "8"}.get(kind)
    while True:
        c = E[1][3]
        if c == lim:
            cnd = fact(f"fc{stem}taglt", f"{TG} < {c}")
            i = S.add("iftrued", cnd, f"( {P} -> {R(E)} = {R(E[2])} )")
            cur = S.add("eqtrd", f"{cur} {i}")
            E = E[2]
            break
        if c == nlim:
            cnd = fact(f"fc{stem}tagnlt", f"-. {TG} < {c}")
        else:
            br = S.add("breq1d", tageq,
                       f"( {P} -> ( {TG} < {c} <-> {t} < {c} ) )")
            r1 = S.add(f"{c}re", "")
            r2 = S.add(f"{t}re", "")
            ns = S.add("ltnsymi", f"{r1} {r2}",
                       f"( {c} < {t} -> -. {t} < {c} )")
            lt = S.add(f"{c}lt{t}", "")
            n = S.add("ax-mp", f"{lt} {ns}")
            n = S.add("a1i", n, f"( {P} -> -. {t} < {c} )")
            cnd = S.add("mtbird", f"{n} {br}")
        i = S.add("iffalsed", cnd, f"( {P} -> {R(E)} = {R(E[3])} )")
        cur = S.add("eqtrd", f"{cur} {i}")
        E = E[3]
    if kind == "const":
        rhs = N0
    else:
        m = {TG: (t, tageq)}
        H = res("FRewn", N0)
        if kind == "atom":
            m[f"( CFst ` {N0} )"] = ("A", fact(f"fc{stem}fst",
                                               f"( CFst ` {N0} ) = A"))
            m[f"( CSnd ` {N0} )"] = ("B", fact(f"fc{stem}snd",
                                               f"( CSnd ` {N0} ) = B"))
        else:
            if kind == "conn":
                parts = (("CFst", "A", "fst", "lt1", "simpld"),
                         ("CSnd", "B", "snd", "lt2", "simprd"))
            else:
                parts = (("CArg", "A", "arg", "lt", None),)
            for pr, Z, sf, sl, sp in parts:
                pe = fact(f"fc{stem}{sf}", f"( {pr} ` {N0} ) = {Z}")
                h1 = S.add("fveq2d", pe, f"( {P} -> ( {H} ` ( {pr} ` "
                           f"{N0} ) ) = ( {H} ` {Z} ) )")
                zn = S.add(sp, ab) if sp else ab
                lt = fact(f"fc{stem}{sl}", f"{Z} < {N0}")
                h2 = S.via("syl3anc", f"{nn} {zn} {lt}", "nn0frecsres",
                           f"( ( {N0} e. NN0 /\\ {Z} e. NN0 /\\ {Z} < {N0} "
                           f") -> ( {H} ` {Z} ) = ( FRewn ` {Z} ) )")
                m[f"( {H} ` ( {pr} ` {N0} ) )"] = (
                    f"( FRewn ` {Z} )", S.add("eqtrd", f"{h1} {h2}"))
        new, l4 = S.cong(P, E, m)
        cur = S.add("eqtrd", f"{cur} {l4}")
        if kind == "quant":
            rhs = ctor(stem, X)
            cv = S.via("syl", ex, f"fc{stem}val",
                       f"( {X} e. NN0 -> {rhs} = {R(new)} )")
        else:
            rhs = ctor(stem, X, Y)
            cv = S.via("syl", ex, f"fc{stem}val",
                       f"( {XY} -> {rhs} = {R(new)} )")
        cur = S.add("eqtr4d", f"{cur} {cv}")
    return thm(f"frewn{stem}", FTEXT[stem],
               f"|- ( {P} -> {lhs} = {rhs} )", S.steps)


FTEXT = {
    "eq": "Simultaneous substitution ~ df-frewn in an equation substitutes "
          "in both terms with ~ df-trewn .",
    "ne": "Simultaneous substitution in a negated equation substitutes in "
          "both terms.",
    "lt": "Simultaneous substitution in an order comparison substitutes in "
          "both terms.",
    "nlt": "Simultaneous substitution in a negated order comparison "
           "substitutes in both terms.",
    "top": "Simultaneous substitution ~ df-frewn leaves the true formula "
           "unchanged.",
    "bot": "Simultaneous substitution ~ df-frewn leaves the false formula "
           "unchanged.",
    "an": "Simultaneous substitution ~ df-frewn in a conjunction "
          "substitutes in both parts.",
    "or": "Simultaneous substitution ~ df-frewn in a disjunction "
          "substitutes in both parts.",
    "al": "Simultaneous substitution ~ df-frewn in a universal "
          "quantification substitutes in the body with the lifted "
          "substitution, which keeps the index zero and shifts the other "
          "terms with ~ df-tbsh .",
    "ex": "Simultaneous substitution ~ df-frewn in an existential "
          "quantification substitutes in the body with the lifted "
          "substitution, which keeps the index zero and shifts the other "
          "terms with ~ df-tbsh .",
}
FSTEMS = ["eq", "ne", "lt", "nlt", "top", "bot", "an", "or", "al", "ex"]

PART12 = ([trewnfrecs(), trewnfn(), trewnval()]
          + [trewnctor(c) for c in TCTORS]
          + [frewnfn(), frewnval(), frewnlemval()]
          + [frewnctor(s) for s in FSTEMS])


# Helpers shared by the remaining proofs.

def reg(t):
    """Registers the statement of a finished theorem for ` gf.ap ` ."""
    gf.LEM[t["label"]] = t["concl"][3:]
    return t


for _t in PART12:
    reg(_t)
gf.LEM.update({
    "ffvelcdm": "( ( F : A --> B /\\ C e. A ) -> ( F ` C ) e. B )",
    "fex": "( ( F : A --> B /\\ A e. C ) -> F e. _V )",
    "elmapi": "( A e. ( B ^m C ) -> A : C --> B )",
    "elmapg": "( ( A e. V /\\ B e. W ) -> ( C e. ( A ^m B ) <-> C : B --> "
              "A ) )",
    "ffn": "( F : A --> B -> F Fn A )",
    "fvres": "( A e. B -> ( ( F |` B ) ` A ) = ( F ` A ) )",
    "elfzonn0": "( K e. ( 0 ..^ N ) -> K e. NN0 )",
    "fvco2": "( ( G Fn A /\\ X e. A ) -> ( ( F o. G ) ` X ) = ( F ` ( G ` "
             "X ) ) )",
})


class FSteps(gf.Steps):
    """Steps whose congruence also handles restriction and composition."""

    def cong(self, ctx, t, m):
        if isinstance(t, tuple) and t[0] == "ov" and t[2] in ("|`", "o."):
            ra = self.cong(ctx, t[1], m)
            rb = self.cong(ctx, t[3], m)
            if ra[1] is None and rb[1] is None:
                return t, None
            new = ("ov", ra[0], t[2], rb[0])
            names = [s if s is not None else self.refl(ctx, o)
                     for o, (_, s) in ((t[1], ra), (t[3], rb))]
            ref = "reseq12d" if t[2] == "|`" else "coeq12d"
            return new, self.add(ref, " ".join(names), self.eqf(ctx, t, new))
        return super().cong(ctx, t, m)


def thm2(label, text, concl, steps, dvars, bound):
    """Packs a theorem whose bound variables ` bound ` are distinct from
    each other and from the statement variables ` dvars ` ."""
    lines = []
    if bound:
        dv = " ".join(bound)
        lines = [f"$d {dv} {v} $." for v in dvars]
        if len(bound) > 1:
            lines.insert(0, f"$d {dv} $.")
    return reg(dict(label=label, lean=None, module=MOD,
                    text=f"{text}  {INFRA}", hyps=[], concl=concl,
                    steps=steps, dvlines=lines))


def tbshex(S, ctx):
    """Step ` ( ctx -> TBSh e. _V ) ` ."""
    f = S.add("tbshfn", "")
    nx = S.add("nn0ex", "")
    x = S.add("fnex", f"", "( ( TBSh Fn NN0 /\\ NN0 e. _V ) -> TBSh e. _V )")
    x = S.add("mp2an", f"{f} {nx} {x}")
    return S.add("a1i", x, f"( {ctx} -> TBSh e. _V )")


def consnv(S, ctx, X, xv):
    """Steps for ` ( ctx -> ( BVar ` 0 ) e. _V ) ` and
    ` ( ctx -> ( TBSh o. X ) e. _V ) ` from ` xv : ( ctx -> X e. V ) ` ."""
    b = S.a1(ctx, "fvex", "( BVar ` 0 ) e. _V")
    co = S.via("syl2anc", f"{tbshex(S, ctx)} {xv}", "coexg",
               f"( ( TBSh e. _V /\\ {X} e. _V ) -> ( TBSh o. {X} ) e. _V )")
    return b, co


def IFX(X):
    return f"if ( k = 0 , ( BVar ` 0 ) , ( ( TBSh o. {X} ) ` ( k - 1 ) ) )"


def MPTX(X, D="NN0"):
    return f"( k e. {D} |-> {IFX(X)} )"


def consnmpt(S, ctx, X, xv):
    """Step ` ( ctx -> L(X) = ( k e. NN0 |-> ... ) ) ` ."""
    b, co = consnv(S, ctx, X, xv)
    return S.via("syl2anc", f"{b} {co}", "consnval",
                 f"( ( ( BVar ` 0 ) e. _V /\\ ( TBSh o. {X} ) e. _V ) -> "
                 f"{L(X)} = {MPTX(X)} )")


# The lifted substitution.

def frewnlift0():
    P = "S e. V"
    S = Steps()
    sv = S.add("id", "", f"( {P} -> S e. V )")
    b = S.a1(P, "fvex", "( BVar ` 0 ) e. _V")
    co = S.via("syl2anc", f"{tbshex(S, P)} {sv}", "coexg",
               "( ( TBSh e. _V /\\ S e. V ) -> ( TBSh o. S ) e. _V )")
    S.via("syl2anc", f"{b} {co}", "consn0",
          f"( ( ( BVar ` 0 ) e. _V /\\ ( TBSh o. S ) e. _V ) -> "
          f"( {L('S')} ` 0 ) = ( BVar ` 0 ) )")
    return reg(thm("frewnlift0", "The lifted substitution used by "
                   "~ df-frewn under a quantifier keeps the bound variable "
                   "of index zero.",
                   f"|- ( {P} -> ( {L('S')} ` 0 ) = ( BVar ` 0 ) )",
                   S.steps))


def frewnliftp1():
    P = "( S Fn NN0 /\\ K e. NN0 )"
    S = Steps()
    fn = S.add("simpl", "", f"( {P} -> S Fn NN0 )")
    k = S.add("simpr", "", f"( {P} -> K e. NN0 )")
    nx = S.a1(P, "nn0ex", "NN0 e. _V")
    sx = S.via("syl2anc", f"{fn} {nx}", "fnex",
               "( ( S Fn NN0 /\\ NN0 e. _V ) -> S e. _V )")
    b, co = consnv(S, P, "S", sx)
    c1 = S.via("syl3anc", f"{b} {co} {k}", "consnp1",
               f"( ( ( BVar ` 0 ) e. _V /\\ ( TBSh o. S ) e. _V /\\ K e. NN0 "
               f") -> ( {L('S')} ` ( K + 1 ) ) = ( ( TBSh o. S ) ` K ) )")
    c2 = S.via("syl2anc", f"{fn} {k}", "fvco2",
               "( ( S Fn NN0 /\\ K e. NN0 ) -> ( ( TBSh o. S ) ` K ) = "
               "( TBSh ` ( S ` K ) ) )")
    S.add("eqtrd", f"{c1} {c2}")
    return reg(thm("frewnliftp1", "The lifted substitution used by "
                   "~ df-frewn under a quantifier sends the index ` K + 1 ` "
                   "to the term ` ( S `` K ) ` with its bound variables "
                   "shifted by ~ df-tbsh .",
                   f"|- ( {P} -> ( {L('S')} ` ( K + 1 ) ) = "
                   "( TBSh ` ( S ` K ) ) )", S.steps))


def frewnlemfzo():
    P = "( N e. NN0 /\\ K e. ( 0 ..^ ( N + 1 ) ) /\\ K =/= 0 )"
    S = Steps()
    n = S.add("simp1", "", f"( {P} -> N e. NN0 )")
    kf = S.add("simp2", "", f"( {P} -> K e. ( 0 ..^ ( N + 1 ) ) )")
    kn = S.add("simp3", "", f"( {P} -> K =/= 0 )")
    k0 = S.via("syl", kf, "elfzonn0",
               "( K e. ( 0 ..^ ( N + 1 ) ) -> K e. NN0 )")
    knn = S.add("sylanbrc", f"{k0} {kn} " + S.add(
        "elnnne0", "", "( K e. NN <-> ( K e. NN0 /\\ K =/= 0 ) )"))
    m0 = S.via("syl", knn, "nnm1nn0", "( K e. NN -> ( K - 1 ) e. NN0 )")
    nz = S.add("nn0zd", n)
    lt = S.via("syl", kf, "elfzolt2",
               "( K e. ( 0 ..^ ( N + 1 ) ) -> K < ( N + 1 ) )")
    kr = S.add("nn0red", k0)
    one = S.a1(P, "1re", "1 e. RR")
    nr = S.add("nn0red", n)
    bi = S.via("syl3anc", f"{kr} {one} {nr}", "ltsubadd",
               "( ( K e. RR /\\ 1 e. RR /\\ N e. RR ) -> ( ( K - 1 ) < N <-> "
               "K < ( N + 1 ) ) )")
    l2 = S.add("mpbird", f"{lt} {bi}")
    S.add("syl3anbrc", f"{m0} {nz} {l2} " + S.add(
        "elfzo0z", "", "( ( K - 1 ) e. ( 0 ..^ N ) <-> ( ( K - 1 ) e. NN0 "
        "/\\ N e. ZZ /\\ ( K - 1 ) < N ) )"))
    return reg(thm("frewnlemfzo", "A nonzero index below ` N + 1 ` minus "
                   "one is below ` N ` .  Lemma for the lifted substitution.",
                   f"|- ( {P} -> ( K - 1 ) e. ( 0 ..^ N ) )", S.steps))


SF = "S : NN0 --> ( STerm ` M )"
M1 = "( STerm ` ( M + 1 ) )"


def frewnliftf():
    P = SF
    S = Steps()
    sf = S.add("id", "", f"( {P} -> {SF} )")
    nx = S.a1(P, "nn0ex", "NN0 e. _V")
    sx = S.via("syl2anc", f"{sf} {nx}", "fex",
               f"( ( {SF} /\\ NN0 e. _V ) -> S e. _V )")
    cv = consnmpt(S, P, "S", sx)
    z = S.a1(P, "0nn0", "0 e. NN0")
    s0 = S.add("ffvelcdmd", f"{sf} {z}", f"( {P} -> ( S ` 0 ) e. "
               "( STerm ` M ) )")
    m = S.via("syl", s0, "stermdm", "( ( S ` 0 ) e. ( STerm ` M ) -> "
              "M e. NN0 )")
    m1 = S.via("syl", m, "peano2nn0", "( M e. NN0 -> ( M + 1 ) e. NN0 )")
    g = S.via("syl", m, "nn0p1gt0", "( M e. NN0 -> 0 < ( M + 1 ) )")
    bv = S.via("syl2anc", f"{m1} {z}", "stermbvar",
               "( ( ( M + 1 ) e. NN0 /\\ 0 e. NN0 ) -> ( ( BVar ` 0 ) e. "
               f"{M1} <-> 0 < ( M + 1 ) ) )")
    bin_ = S.add("mpbird", f"{g} {bv}")
    PK = f"( {P} /\\ k e. NN0 )"
    c1 = S.add("adantr", bin_, f"( {PK} -> ( BVar ` 0 ) e. {M1} )")
    c1 = S.add("adantr", c1, f"( ( {PK} /\\ k = 0 ) -> ( BVar ` 0 ) e. "
               f"{M1} )")
    Q = f"( {PK} /\\ -. k = 0 )"
    q1 = S.add("simplr", "", f"( {Q} -> k e. NN0 )")
    q2 = S.add("simpr", "", f"( {Q} -> -. k = 0 )")
    q3 = S.add("neqned", q2, f"( {Q} -> k =/= 0 )")
    knn = S.add("sylanbrc", f"{q1} {q3} " + S.add(
        "elnnne0", "", "( k e. NN <-> ( k e. NN0 /\\ k =/= 0 ) )"))
    km = S.via("syl", knn, "nnm1nn0", "( k e. NN -> ( k - 1 ) e. NN0 )")
    sq = S.add("simpll", "", f"( {Q} -> {SF} )")
    f3 = S.via("syl2anc", f"{sq} {km}", "fvco3",
               f"( ( {SF} /\\ ( k - 1 ) e. NN0 ) -> ( ( TBSh o. S ) ` ( k - "
               "1 ) ) = ( TBSh ` ( S ` ( k - 1 ) ) ) )")
    sv = S.add("ffvelcdmd", f"{sq} {km}", f"( {Q} -> ( S ` ( k - 1 ) ) e. "
               "( STerm ` M ) )")
    tb = S.via("syl", sv, "stermoptbshcl",
               "( ( S ` ( k - 1 ) ) e. ( STerm ` M ) -> ( TBSh ` ( S ` ( k "
               f"- 1 ) ) ) e. {M1} )")
    c2 = S.add("eqeltrd", f"{f3} {tb}")
    ic = S.add("ifclda", f"{c1} {c2}", f"( {PK} -> {IFX('S')} e. {M1} )")
    S.add("fmpt3d", f"{cv} {ic}", f"( {P} -> {L('S')} : NN0 --> {M1} )")
    return thm2("frewnliftf", "The lifted substitution used by ~ df-frewn "
                "under a quantifier maps the substitution of semiterms with "
                "` M ` bound variables to a substitution of semiterms with "
                "` M + 1 ` bound variables.",
                f"|- ( {P} -> {L('S')} : NN0 --> {M1} )", S.steps,
                ["S", "M"], ["k"])


def frewnliftel():
    P = "S e. ( ( STerm ` M ) ^m NN0 )"
    S = Steps()
    sf = S.via("syl", S.add("id", "", f"( {P} -> {P} )"), "elmapi",
               f"( {P} -> {SF} )")
    lf = S.via("syl", sf, "frewnliftf", f"( {SF} -> {L('S')} : NN0 --> "
               f"{M1} )")
    a = S.add("fvex", "", f"{M1} e. _V")
    b = S.add("nn0ex", "")
    e = S.add("elmapg", "", f"( ( {M1} e. _V /\\ NN0 e. _V ) -> ( {L('S')} "
              f"e. ( {M1} ^m NN0 ) <-> {L('S')} : NN0 --> {M1} ) )")
    e = S.add("mp2an", f"{a} {b} {e}")
    S.add("sylibr", f"{lf} {e}")
    return reg(thm("frewnliftel", "The lifted substitution of ~ frewnliftf "
                   "as a member of a set of functions.",
                   f"|- ( {P} -> {L('S')} e. ( {M1} ^m NN0 ) )", S.steps))


def frewnliftcl():
    P = SF
    S = Steps()
    lf = S.via("syl", S.add("id", "", f"( {P} -> {P} )"), "frewnliftf",
               f"( {SF} -> {L('S')} : NN0 --> {M1} )")
    ss = S.a1(P, "stermss", f"{M1} C_ NN0")
    ff = S.via("syl2anc", f"{lf} {ss}", "fss",
               f"( ( {L('S')} : NN0 --> {M1} /\\ {M1} C_ NN0 ) -> {L('S')} "
               ": NN0 --> NN0 )")
    a = S.add("nn0ex", "")
    e = S.add("elmap", f"{a} {a}", f"( {L('S')} e. {MAP} <-> {L('S')} : NN0 "
              "--> NN0 )")
    S.add("sylibr", f"{ff} {e}")
    return reg(thm("frewnliftcl", "The lifted substitution of a "
                   "substitution of semiterms is a function from indices to "
                   "codes, as required by ~ df-frewn .",
                   f"|- ( {P} -> {L('S')} e. {MAP} )", S.steps))


def frewnlemmap():
    P = "S e. ( ( STerm ` M ) ^m NN0 )"
    S = Steps()
    a = S.add("nn0ex", "")
    b = S.add("stermss", "", "( STerm ` M ) C_ NN0")
    c = S.add("mapss", "", "( ( NN0 e. _V /\\ ( STerm ` M ) C_ NN0 ) -> ( ( "
              f"STerm ` M ) ^m NN0 ) C_ {MAP} )")
    c = S.add("mp2an", f"{a} {b} {c}")
    S.add("sseli", c, f"( {P} -> S e. {MAP} )")
    return reg(thm("frewnlemmap", "A substitution of semiterms is a "
                   "function from indices to codes.  Lemma for the closure "
                   "of semiformulas under ~ df-frewn .",
                   f"|- ( {P} -> S e. {MAP} )", S.steps))


PART3 = [frewnlift0(), frewnliftp1(), frewnlemfzo(), frewnliftf(),
         frewnliftel(), frewnliftcl(), frewnlemmap()]


# Closure, by structural induction.

def TR(x, s="S"):
    return f"( ( TRewn ` {s} ) ` {x} )"


def FR(x, s):
    return f"( ( FRewn ` {x} ) ` {s} )"


ap = gf.ap


def mlevel(S, c, sf, M="M", F="S"):
    """Adds facts ` sx ` ( ` F e. _V ` ) and ` m ` ( ` M e. NN0 ` ) from the
    fact ` sf ` stating ` F : NN0 --> ( STerm ` M ) ` ."""
    nx = S.a1(c.s, "nn0ex", "NN0 e. _V")
    ap(c, "fex", [sf, nx], key="sx" + F, F=F, A="NN0",
       B=f"( STerm ` {M} )", C="_V")
    z = S.a1(c.s, "0nn0", "0 e. NN0")
    s0 = ap(c, "ffvelcdm", [sf, z], F=F, A="NN0", B=f"( STerm ` {M} )",
            C="0")
    if not c.has("m"):
        ap(c, "stermdm", [s0], key="m", A=f"( {F} ` 0 )", N=M)


def inmap(S, c, sf, F, M="M", key=None):
    """From ` sf ` stating ` F : NN0 --> ( STerm ` M ) ` , the fact
    ` F e. ( ( STerm ` M ) ^m NN0 ) ` ."""
    a = S.a1(c.s, "fvex", f"( STerm ` {M} ) e. _V")
    b = S.a1(c.s, "nn0ex", "NN0 e. _V")
    e = ap(c, "elmapg", [a, b], A=f"( STerm ` {M} )", V="_V", B="NN0",
           W="_V", C=F)
    st = S.add("mpbird", f"{c.get(sf)} {e}")
    if key:
        c.put(key, f"{F} e. ( ( STerm ` {M} ) ^m NN0 )", st)
    return st


GTB = ["a", "b", "c", "d", "t", "y", "z"]


def trewncl():
    S = FSteps()
    ph = f"( A e. ( STerm ` N ) /\\ {SF} )"
    base = Ctx(S, ph)
    base.add("as", "simpl", "", "A e. ( STerm ` N )")
    base.add("sf", "simpr", "", SF)
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    mlevel(S, base, "sf")
    P = ("el", ("fv", "( TRewn ` S )", "t"), "( STerm ` M )")

    def bv(c):
        e = ap(c, "trewnbvar", ["sxS", "a0"], V="_V", A="a")
        m = ap(c, "ffvelcdm", ["sf", "a0"], F="S", A="NN0",
               B="( STerm ` M )", C="a")
        return S.add("eqeltrd", f"{e} {m}")

    def fv(c):
        e = ap(c, "trewnfvar", ["sxS", "a0"], V="_V", A="a")
        m = ap(c, "stermfvar", ["m", "a0"], N="M", A="a")
        return S.add("eqeltrd", f"{e} {m}")

    def const(k):
        def f(c):
            e = ap(c, f"trewn{k}", ["sxS"], V="_V")
            m = ap(c, f"sterm{k}", ["m"], N="M")
            return S.add("eqeltrd", f"{e} {m}")
        return f

    def op(k):
        def f(c):
            e = ap(c, f"trewn{k}", ["sxS", "a0", "b0"], V="_V", A="a",
                   B="b")
            m = ap(c, f"sterm{k}cl", ["pa", "pb"], A=TR("a"), B=TR("b"),
                   N="M")
            return S.add("eqeltrd", f"{e} {m}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln"), mun=op("mun"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm2("trewncl", "Simultaneous substitution ~ df-trewn of "
                "semiterms with ` M ` bound variables in a semiterm gives a "
                "semiterm with ` M ` bound variables.  Proved by structural "
                "induction with ~ stermind .",
                f"|- ( {ph} -> {TR('A')} e. ( STerm ` M ) )", S.steps,
                ["A", "N", "S", "M"], GTB)


def SMAP(z):
    return ("ov", ("fv", "STerm", z), "^m", "NN0")


def fpre(d, ws=("w",)):
    """Facts for the substitutions bound in an induction step."""
    for w in ws:
        if not d.has("f" + w):
            ap(d, "elmapi", ["m_" + w], key="f" + w, A=w,
               B="( STerm ` z )", C="NN0")
            ap(d, "frewnlemmap", ["m_" + w], key="n" + w, S=w, M="z")


def frewncl():
    S = FSteps()
    ph = f"( A e. ( SForm ` N ) /\\ {SF} )"
    base = gf.start(S, ph, [("fA", "A e. ( SForm ` N )"), ("sf", SF)])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    mlevel(S, base, "sf")
    inmap(S, base, "sf", "S", key="sM")
    P = ("ral", "z", "NN0", ("ral", "w", SMAP("z"),
         ("el", ("fv", ("fv", "FRewn", "y"), "w"), ("fv", "SForm", "z"))))
    I = gf.Ind(S, P)

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            fpre(d)
            ts, t0 = [], []
            for v in ("a", "b"):
                ts.append(ap(d, "trewncl", ["s" + v, "fw"], A=v, N="n",
                             S="w", M="z", key="ts" + v))
                t0.append(gf.tnn0(d, TR(v, "w"), "z", "ts" + v, "t0" + v))
            e = ap(d, f"frewn{k}", ["nw", ["a0", "b0"], t0], S="w", A="a",
                   B="b")
            m = ap(d, f"sform{k}", ["m_z"] + t0, N="z", A=TR("a", "w"),
                   B=TR("b", "w"))
            j = S.add("jca", " ".join(ts))
            return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{j} {m}')}")
        return gf.intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            fpre(d)
            e = ap(d, f"frewn{k}", ["nw"], S="w")
            m = ap(d, f"sform{k}", ["m_z"], N="z")
            return S.add("eqeltrd", f"{e} {m}")
        return gf.intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            fpre(d)
            t0, ih = [], []
            for v in ("a", "b"):
                u = gf.use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "w", "m_w")
                d.put("i" + v, gf.R(u.t), u.st)
                ih.append(u.st)
                t0.append(gf.fnn0(d, FR(v, "w"), "z", "i" + v, "x0" + v))
            e = ap(d, f"frewn{k}", ["nw", ["a0", "b0"], t0], S="w", A="a",
                   B="b")
            m = ap(d, f"sform{k}", ["m_z"] + t0, N="z", A=FR("a", "w"),
                   B=FR("b", "w"))
            j = S.add("jca", " ".join(ih))
            return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{j} {m}')}")
        return gf.intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"

        def body(d):
            fpre(d)
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            ap(d, "frewnliftel", ["m_w"], key="lw", S="w", M="z")
            u = gf.use(d, I.px("( n + 1 )", "a"), "pa").ral(
                "( z + 1 )", "z1").ral(L("w"), "lw")
            d.put("ia", gf.R(u.t), u.st)
            Y = FR("a", L("w"))
            y0 = gf.fnn0(d, Y, "( z + 1 )", "ia", "y0")
            e = ap(d, f"frewn{k}", ["nw", "a0", y0], S="w", A="a")
            m = ap(d, f"sform{sk}", ["m_z", y0], N="z", A=Y)
            return S.add("eqeltrd", f"{e} {S.add('mpbird', f'{u.st} {m}')}")
        return gf.intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    gf.Inst(base, I.px("N", "A"), st).ral("M", "m").ral("S", "sM")
    return thm2("frewncl", "Simultaneous substitution ~ df-frewn of "
                "semiterms with ` M ` bound variables in a semiformula gives "
                "a semiformula with ` M ` bound variables.  Proved by "
                "structural induction with ~ sformind .",
                f"|- ( {ph} -> {FR('A', 'S')} e. ( SForm ` M ) )", S.steps,
                ["A", "N", "S", "M"], gf.BV)


PART4 = [trewncl(), frewncl()]


# Only the values below the level matter.

def RS(F, N="N"):
    return f"( {F} |` ( 0 ..^ {N} ) )"


HSR = f"{RS('S')} = {RS('R')}"


def trewnres():
    S = FSteps()
    ph = f"( A e. ( STerm ` N ) /\\ ( S e. V /\\ R e. W ) /\\ {HSR} )"
    base = gf.start(S, ph, [("as", "A e. ( STerm ` N )"),
                            ("sr", "( S e. V /\\ R e. W )"), ("h", HSR)])
    base.put("sv", "S e. V", S.add("simpld", base.get("sr")))
    base.put("rw", "R e. W", S.add("simprd", base.get("sr")))
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    P = ("eq", ("fv", "( TRewn ` S )", "t"), ("fv", "( TRewn ` R )", "t"))
    TRR = "( TRewn ` R )"

    def bv(c):
        nz = S.add("nn0zd", c.get("n"))
        fz = S.add("syl3anbrc", f"{c.get('a0')} {nz} {c.get('lt')} " + S.add(
            "elfzo0z", "", "( a e. ( 0 ..^ N ) <-> ( a e. NN0 /\\ N e. ZZ "
            "/\\ a < N ) )"))
        r1 = ap(c, "fvres", [fz], A="a", B="( 0 ..^ N )", F="S")
        r2 = ap(c, "fvres", [fz], A="a", B="( 0 ..^ N )", F="R")
        h1 = S.add("fveq1d", c.get("h"), f"( {c.s} -> ( {RS('S')} ` a ) = "
                   f"( {RS('R')} ` a ) )")
        sr = S.add("eqtrd", f"{S.add('eqtr3d', f'{r1} {h1}')} {r2}")
        es = ap(c, "trewnbvar", ["sv", "a0"], A="a")
        er = ap(c, "trewnbvar", ["rw", "a0"], S="R", V="W", A="a")
        return S.add("eqtr4d", f"{S.add('eqtrd', f'{es} {sr}')} {er}")

    def fv(c):
        es = ap(c, "trewnfvar", ["sv", "a0"], A="a")
        er = ap(c, "trewnfvar", ["rw", "a0"], S="R", V="W", A="a")
        return S.add("eqtr4d", f"{es} {er}")

    def const(k):
        def f(c):
            es = ap(c, f"trewn{k}", ["sv"])
            er = ap(c, f"trewn{k}", ["rw"], S="R", V="W")
            return S.add("eqtr4d", f"{es} {er}")
        return f

    def op(k, o):
        def f(c):
            es = ap(c, f"trewn{k}", ["sv", "a0", "b0"], A="a", B="b")
            er = ap(c, f"trewn{k}", ["rw", "a0", "b0"], S="R", V="W",
                    A="a", B="b")
            m = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                      f"( {c.s} -> ( {TR('a')} {o} {TR('b')} ) = "
                      f"( {TR('a', 'R')} {o} {TR('b', 'R')} ) )")
            return S.add("eqtr4d", f"{S.add('eqtrd', f'{es} {m}')} {er}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln", "+n"), mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm2("trewnres", "Simultaneous substitution ~ df-trewn in a "
                "semiterm with ` N ` bound variables only depends on the "
                "terms substituted for the indices below ` N ` .  Proved by "
                "structural induction with ~ stermind .",
                f"|- ( {ph} -> {TR('A')} = {TR('A', 'R')} )", S.steps,
                ["A", "N", "S", "R", "V", "W"], GTB)


def frewnliftres():
    S = FSteps()
    FN = "( S Fn NN0 /\\ R Fn NN0 )"
    ph = f"( N e. NN0 /\\ {FN} /\\ {HSR} )"
    base = gf.start(S, ph, [("n", "N e. NN0"), ("fn", FN), ("h", HSR)])
    base.put("fS", "S Fn NN0", S.add("simpld", base.get("fn")))
    base.put("fR", "R Fn NN0", S.add("simprd", base.get("fn")))
    D = "( 0 ..^ ( N + 1 ) )"
    z = S.add("0nn0", "")
    ss = S.via("ax-mp", z, "fzossnn0", f"( 0 e. NN0 -> {D} C_ NN0 )")
    chains = {}
    for X in ("S", "R"):
        nx = S.a1(ph, "nn0ex", "NN0 e. _V")
        xv = S.via("syl2anc", f"{base.get('f' + X)} {nx}", "fnex",
                   f"( ( {X} Fn NN0 /\\ NN0 e. _V ) -> {X} e. _V )")
        cv = consnmpt(S, ph, X, xv)
        r = S.add("reseq1d", cv, f"( {ph} -> ( {L(X)} |` {D} ) = "
                  f"( {MPTX(X)} |` {D} ) )")
        rm = S.via("ax-mp", ss, "resmpt", f"( {D} C_ NN0 -> ( {MPTX(X)} "
                   f"|` {D} ) = {MPTX(X, D)} )")
        rm = S.add("a1i", rm, f"( {ph} -> ( {MPTX(X)} |` {D} ) = "
                   f"{MPTX(X, D)} )")
        chains[X] = S.add("eqtrd", f"{r} {rm}")
    c1 = base.ext(f"k e. {D}")
    c1.put("kD", f"k e. {D}", c1.get("cond"))
    c2 = c1.ext("-. k = 0")
    kne = S.add("neqned", c2.get("cond"))
    j = ap(c2, "frewnlemfzo", ["n", "kD", kne], K="k")
    j0 = ap(c2, "elfzonn0", [j], K="( k - 1 )", N="N")
    f = {}
    for X in ("S", "R"):
        f[X] = ap(c2, "fvco2", ["f" + X, j0], G=X, A="NN0", X="( k - 1 )",
                  F="TBSh")
    r1 = ap(c2, "fvres", [j], A="( k - 1 )", B="( 0 ..^ N )", F="S")
    r2 = ap(c2, "fvres", [j], A="( k - 1 )", B="( 0 ..^ N )", F="R")
    h1 = S.add("fveq1d", c2.get("h"), f"( {c2.s} -> ( {RS('S')} ` ( k - 1 "
               f") ) = ( {RS('R')} ` ( k - 1 ) ) )")
    sr = S.add("eqtrd", f"{S.add('eqtr3d', f'{r1} {h1}')} {r2}")
    tb = S.add("fveq2d", sr, f"( {c2.s} -> ( TBSh ` ( S ` ( k - 1 ) ) ) = "
               "( TBSh ` ( R ` ( k - 1 ) ) ) )")
    eq = S.add("eqtr4d", f"{S.add('eqtrd', f'{f[chr(83)]} {tb}')} {f['R']}")
    ie = S.add("ifeq2da", eq, f"( {c1.s} -> {IFX('S')} = {IFX('R')} )")
    mm = S.add("mpteq2dva", ie, f"( {ph} -> {MPTX('S', D)} = "
               f"{MPTX('R', D)} )")
    S.add("eqtr4d", f"{S.add('eqtrd', f'{chains[chr(83)]} {mm}')} "
          f"{chains['R']}")
    return thm2("frewnliftres", "If two substitutions agree below ` N ` , "
                "their lifts used by ~ df-frewn under a quantifier agree "
                "below ` N + 1 ` .",
                f"|- ( {ph} -> ( {L('S')} |` {D} ) = ( {L('R')} |` {D} ) )",
                S.steps, ["N", "S", "R"], ["k"])


def frewnres():
    S = FSteps()
    SRF = f"( {SF} /\\ R : NN0 --> ( STerm ` M ) )"
    ph = f"( A e. ( SForm ` N ) /\\ {SRF} /\\ {HSR} )"
    base = gf.start(S, ph, [("fA", "A e. ( SForm ` N )"), ("srf", SRF),
                            ("h", HSR)])
    base.put("sf", SF, S.add("simpld", base.get("srf")))
    base.put("rf", "R : NN0 --> ( STerm ` M )",
             S.add("simprd", base.get("srf")))
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    mlevel(S, base, "sf")
    inmap(S, base, "sf", "S", key="sM")
    inmap(S, base, "rf", "R", key="rM")
    RES = ("ov", "0", "..^", "x")
    P = ("ral", "z", "NN0", ("ral", "w", SMAP("z"), ("ral", "v", SMAP("z"),
         ("imp", ("eq", ("ov", "w", "|`", RES), ("ov", "v", "|`", RES)),
          ("eq", ("fv", ("fv", "FRewn", "y"), "w"),
           ("fv", ("fv", "FRewn", "y"), "v"))))))
    I = gf.Ind(S, P)
    MZ = "( ( STerm ` z ) ^m NN0 )"

    def atom(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            fpre(d, ("w", "v"))
            es = {}
            for w in ("w", "v"):
                t0 = []
                for v in ("a", "b"):
                    ap(d, "trewncl", ["s" + v, "f" + w], A=v, N="n", S=w,
                       M="z", key=f"ts{v}{w}")
                    t0.append(gf.tnn0(d, TR(v, w), "z", f"ts{v}{w}",
                                      f"t0{v}{w}"))
                es[w] = ap(d, f"frewn{k}", ["n" + w, ["a0", "b0"], t0],
                           S=w, A="a", B="b")
            ids = [ap(d, "trewnres", ["s" + v, ["m_w", "m_v"], "h"], A=v,
                      N="n", S="w", R="v", V=MZ, W=MZ) for v in ("a", "b")]
            m = S.add("oveq12d", " ".join(ids),
                      f"( {d.s} -> ( {TR('a', 'w')} {o} {TR('b', 'w')} ) = "
                      f"( {TR('a', 'v')} {o} {TR('b', 'v')} ) )")
            return S.add("eqtr4d", f"{S.add('eqtrd', f'{es[chr(119)]} {m}')} "
                         f"{es['v']}")
        return gf.intro(c, I.px("n", X), body)

    def const(c, k, X):
        def body(d):
            fpre(d, ("w", "v"))
            ew = ap(d, f"frewn{k}", ["nw"], S="w")
            ev = ap(d, f"frewn{k}", ["nv"], S="v")
            return S.add("eqtr4d", f"{ew} {ev}")
        return gf.intro(c, I.px("n", X), body)

    def bin_(c, k, o):
        X = f"( a {o} b )"

        def body(d):
            fpre(d, ("w", "v"))
            es = {}
            for w in ("w", "v"):
                x0 = []
                for v in ("a", "b"):
                    ap(d, "frewncl", ["f" + v, "f" + w], A=v, N="n", S=w,
                       M="z", key=f"fc{v}{w}")
                    x0.append(gf.fnn0(d, FR(v, w), "z", f"fc{v}{w}",
                                      f"x0{v}{w}"))
                es[w] = ap(d, f"frewn{k}", ["n" + w, ["a0", "b0"], x0],
                           S=w, A="a", B="b")
            ih = []
            for v in ("a", "b"):
                u = gf.use(d, I.px("n", v), "p" + v).ral("z", "m_z").ral(
                    "w", "m_w").ral("v", "m_v").imp("h")
                ih.append(u.st)
            m = S.add("oveq12d", " ".join(ih),
                      f"( {d.s} -> ( {FR('a', 'w')} {o} {FR('b', 'w')} ) = "
                      f"( {FR('a', 'v')} {o} {FR('b', 'v')} ) )")
            return S.add("eqtr4d", f"{S.add('eqtrd', f'{es[chr(119)]} {m}')} "
                         f"{es['v']}")
        return gf.intro(c, I.px("n", X), body)

    def quant(c, k, q, sk):
        X = f"( {q} ` a )"

        def body(d):
            fpre(d, ("w", "v"))
            ap(d, "peano2nn0", ["m_z"], key="z1", N="z")
            es, Ys = {}, {}
            for w in ("w", "v"):
                ap(d, "frewnliftel", ["m_" + w], key="l" + w, S=w, M="z")
                lf = ap(d, "frewnliftf", ["f" + w], S=w, M="z")
                Y = FR("a", L(w))
                Ys[w] = Y
                ap(d, "frewncl", ["fa", lf], A="a", N="( n + 1 )", S=L(w),
                   M="( z + 1 )", key="fy" + w)
                y0 = gf.fnn0(d, Y, "( z + 1 )", "fy" + w, "y0" + w)
                es[w] = ap(d, f"frewn{k}", ["n" + w, "a0", y0], S=w, A="a")
            ffw = ap(d, "ffn", ["fw"], F="w", A="NN0", B="( STerm ` z )")
            ffv = ap(d, "ffn", ["fv"], F="v", A="NN0", B="( STerm ` z )")
            hl = ap(d, "frewnliftres", ["n0", [ffw, ffv], "h"], N="n", S="w",
                    R="v")
            u = gf.use(d, I.px("( n + 1 )", "a"), "pa").ral(
                "( z + 1 )", "z1").ral(L("w"), "lw").ral(L("v"), "lv").imp(hl)
            m = S.add("fveq2d", u.st, f"( {d.s} -> ( {q} ` {Ys['w']} ) = "
                      f"( {q} ` {Ys['v']} ) )")
            return S.add("eqtr4d", f"{S.add('eqtrd', f'{es[chr(119)]} {m}')} "
                         f"{es['v']}")
        return gf.intro(c, I.px("n", X), body)

    st = I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
               "N", "A", "nN", "fA", "A0")
    gf.Inst(base, I.px("N", "A"), st).ral("M", "m").ral("S", "sM").ral(
        "R", "rM").imp("h")
    return thm2("frewnres", "Simultaneous substitution ~ df-frewn of "
                "semiterms in a semiformula with ` N ` bound variables only "
                "depends on the terms substituted for the indices below "
                "` N ` .  Proved by structural induction with ~ sformind , "
                "using ~ frewnliftres under quantifiers.",
                f"|- ( {ph} -> {FR('A', 'S')} = {FR('A', 'R')} )", S.steps,
                ["A", "N", "S", "R", "M"], gf.BV + ["q", "r"])


PART5 = [trewnres(), frewnliftres(), frewnres()]


# The identity substitution ` BVar ` .

def bvarex(S, ctx):
    """Step ` ( ctx -> BVar e. _V ) ` ."""
    f = S.add("tcbvarf", "")
    fn = S.via("ax-mp", f, "ffn", "( BVar : NN0 --> NN0 -> BVar Fn NN0 )")
    nx = S.add("nn0ex", "")
    x = S.add("fnex", "", "( ( BVar Fn NN0 /\\ NN0 e. _V ) -> BVar e. _V )")
    x = S.add("mp2an", f"{fn} {nx} {x}")
    return S.add("a1i", x, f"( {ctx} -> BVar e. _V )")


def trewnid():
    S = FSteps()
    ph = "A e. ( STerm ` N )"
    base = gf.start(S, ph, [("as", ph)])
    ap(base, "stermdm", ["as"], key="n", A="A", N="N")
    base.put("bx", "BVar e. _V", bvarex(S, ph))
    T = "( TRewn ` BVar )"
    P = ("eq", ("fv", T, "t"), "t")

    def bv(c):
        return ap(c, "trewnbvar", ["bx", "a0"], S="BVar", V="_V", A="a")

    def fv(c):
        return ap(c, "trewnfvar", ["bx", "a0"], S="BVar", V="_V", A="a")

    def const(k):
        return lambda c: ap(c, f"trewn{k}", ["bx"], S="BVar", V="_V")

    def op(k, o):
        def f(c):
            e = ap(c, f"trewn{k}", ["bx", "a0", "b0"], S="BVar", V="_V",
                   A="a", B="b")
            m = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                      f"( {c.s} -> ( {TR('a', 'BVar')} {o} "
                      f"{TR('b', 'BVar')} ) = ( a {o} b ) )")
            return S.add("eqtrd", f"{e} {m}")
        return f

    cases = dict(bv=bv, fv=fv, zero=const("zero"), one=const("one"),
                 pln=op("pln", "+n"), mun=op("mun", ".n"))
    gt.induct(S, base, "N", P, cases, "A", base.get("as"))
    return thm2("trewnid", "Simultaneous substitution ~ df-trewn of each "
                "bound variable by itself does not change a semiterm.  "
                "Proved by structural induction with ~ stermind .",
                f"|- ( {ph} -> {TR('A', 'BVar')} = A )", S.steps,
                ["A", "N"], GTB)


def frewnliftbvar():
    S = Steps()
    b = S.add("fvex", "", "( BVar ` 0 ) e. _V")
    f = S.add("tbshfn", "")
    nx = S.add("nn0ex", "")
    tx = S.add("fnex", "", "( ( TBSh Fn NN0 /\\ NN0 e. _V ) -> TBSh e. _V )")
    tx = S.add("mp2an", f"{f} {nx} {tx}")
    bf = S.add("tcbvarf", "")
    bfn = S.via("ax-mp", bf, "ffn", "( BVar : NN0 --> NN0 -> BVar Fn NN0 )")
    bx = S.add("fnex", "", "( ( BVar Fn NN0 /\\ NN0 e. _V ) -> BVar e. _V )")
    bx = S.add("mp2an", f"{bfn} {nx} {bx}")
    co = S.add("coexg", "", "( ( TBSh e. _V /\\ BVar e. _V ) -> ( TBSh o. "
               "BVar ) e. _V )")
    co = S.add("mp2an", f"{tx} {bx} {co}")
    cv = S.add("consnval", "", f"( ( ( BVar ` 0 ) e. _V /\\ ( TBSh o. BVar ) "
               f"e. _V ) -> {L('BVar')} = {MPTX('BVar')} )")
    cv = S.add("mp2an", f"{b} {co} {cv}")
    MB = "( k e. NN0 |-> ( BVar ` k ) )"
    d5 = S.add("dffn5", "", f"( BVar Fn NN0 <-> BVar = {MB} )")
    d5 = S.add("mpbi", f"{bfn} {d5}")
    P0 = "( k e. NN0 /\\ k = 0 )"
    z = S.add("simpr", "", f"( {P0} -> k = 0 )")
    z = S.add("eqcomd", z, f"( {P0} -> 0 = k )")
    c1 = S.add("fveq2d", z, f"( {P0} -> ( BVar ` 0 ) = ( BVar ` k ) )")
    Q = "( k e. NN0 /\\ -. k = 0 )"
    k0 = S.add("simpl", "", f"( {Q} -> k e. NN0 )")
    kn = S.add("neqned", S.add("simpr", "", f"( {Q} -> -. k = 0 )"))
    knn = S.add("sylanbrc", f"{k0} {kn} " + S.add(
        "elnnne0", "", "( k e. NN <-> ( k e. NN0 /\\ k =/= 0 ) )"))
    km = S.via("syl", knn, "nnm1nn0", "( k e. NN -> ( k - 1 ) e. NN0 )")
    bq = S.add("a1i", bfn, f"( {Q} -> BVar Fn NN0 )")
    e1 = S.via("syl2anc", f"{bq} {km}", "fvco2",
               "( ( BVar Fn NN0 /\\ ( k - 1 ) e. NN0 ) -> ( ( TBSh o. BVar ) "
               "` ( k - 1 ) ) = ( TBSh ` ( BVar ` ( k - 1 ) ) ) )")
    e2 = S.via("syl", km, "tbshbvar", "( ( k - 1 ) e. NN0 -> ( TBSh ` ( "
               "BVar ` ( k - 1 ) ) ) = ( BVar ` ( ( k - 1 ) + 1 ) ) )")
    kc = S.add("nn0cnd", k0)
    nc = S.via("syl", kc, "npcan1", "( k e. CC -> ( ( k - 1 ) + 1 ) = k )")
    e3 = S.add("fveq2d", nc, f"( {Q} -> ( BVar ` ( ( k - 1 ) + 1 ) ) = "
               "( BVar ` k ) )")
    c2 = S.add("eqtrd", f"{S.add('eqtrd', f'{e1} {e2}')} {e3}")
    ie = S.add("ifeqda", f"{c1} {c2}", f"( k e. NN0 -> {IFX('BVar')} = "
               "( BVar ` k ) )")
    mm = S.add("mpteq2ia", ie, f"{MPTX('BVar')} = {MB}")
    S.add("eqtr4i", f"{S.add('eqtri', f'{cv} {mm}')} {d5}")
    return reg(thm("frewnliftbvar", "The lift of the identity substitution "
                   "` BVar ` used by ~ df-frewn under a quantifier is "
                   "` BVar ` again, by ~ tbshbvar .",
                   f"|- {L('BVar')} = BVar", S.steps))


def frewnid():
    S = FSteps()
    ph = "A e. ( SForm ` N )"
    base = gf.start(S, ph, [("fA", ph)])
    ap(base, "sfnegdm", ["fA"], key="nN", A="A", N="N")
    gf.fnn0(base, "A", "N", "fA", "A0")
    nx = S.add("nn0ex", "")
    e = S.add("elmap", f"{nx} {nx}", f"( BVar e. {MAP} <-> BVar : NN0 --> "
              "NN0 )")
    bm = S.add("mpbir", f"{S.add('tcbvarf', '')} {e}")
    base.put("bm", f"BVar e. {MAP}", S.add("a1i", bm,
                                           f"( {ph} -> BVar e. {MAP} )"))
    P = ("eq", ("fv", ("fv", "FRewn", "y"), "BVar"), "y")
    I = gf.Ind(S, P)

    def atom(c, k, o):
        ids, t0 = [], []
        for v in ("a", "b"):
            i = ap(c, "trewnid", ["s" + v], A=v, N="n")
            ids.append(i)
            t0.append(S.add("eqeltrd", f"{i} {c.get(v + '0')}"))
        e = ap(c, f"frewn{k}", ["bm", ["a0", "b0"], t0], S="BVar", A="a",
               B="b")
        m = S.add("oveq12d", " ".join(ids),
                  f"( {c.s} -> ( {TR('a', 'BVar')} {o} {TR('b', 'BVar')} ) "
                  f"= ( a {o} b ) )")
        return S.add("eqtrd", f"{e} {m}")

    def const(c, k, X):
        return ap(c, f"frewn{k}", ["bm"], S="BVar")

    def bin_(c, k, o):
        x0 = [S.add("eqeltrd", f"{c.get('p' + v)} {c.get(v + '0')}")
              for v in ("a", "b")]
        e = ap(c, f"frewn{k}", ["bm", ["a0", "b0"], x0], S="BVar", A="a",
               B="b")
        m = S.add("oveq12d", f"{c.get('pa')} {c.get('pb')}",
                  f"( {c.s} -> ( {FR('a', 'BVar')} {o} {FR('b', 'BVar')} ) "
                  f"= ( a {o} b ) )")
        return S.add("eqtrd", f"{e} {m}")

    def quant(c, k, q, sk):
        lb = S.a1(c.s, "frewnliftbvar", f"{L('BVar')} = BVar")
        f1 = S.add("fveq2d", lb, f"( {c.s} -> {FR('a', L('BVar'))} = "
                   f"{FR('a', 'BVar')} )")
        y = S.add("eqtrd", f"{f1} {c.get('pa')}")
        y0 = S.add("eqeltrd", f"{y} {c.get('a0')}")
        e = ap(c, f"frewn{k}", ["bm", "a0", y0], S="BVar", A="a")
        m = S.add("fveq2d", y, f"( {c.s} -> ( {q} ` {FR('a', L('BVar'))} ) "
                  f"= ( {q} ` a ) )")
        return S.add("eqtrd", f"{e} {m}")

    I.run(base, dict(atom=atom, const=const, bin=bin_, quant=quant),
          "N", "A", "nN", "fA", "A0")
    return thm2("frewnid", "Simultaneous substitution ~ df-frewn of each "
                "bound variable by itself does not change a semiformula.  "
                "Proved by structural induction with ~ sformind .",
                f"|- ( {ph} -> {FR('A', 'BVar')} = A )", S.steps,
                ["A", "N"], gf.BV)


PART6 = [trewnid(), frewnliftbvar(), frewnid()]

ALL = PART12 + PART3 + PART4 + PART5 + PART6
