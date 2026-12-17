"""Rule induction for beta reduction, inversion, reduction in several
steps and preservation of beta under lifting and substitution.

The proof engine is copied from agent_cterm.py.  It unifies each step
as it is added on top of port.Db, so that formulas are computed instead
of written out.
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "lbetamin"
INFRA = (
    "This is set.mm infrastructure for codes of lambda terms, with no Lean "
    "counterpart."
)

_SRC = os.environ.get(
    "SRC", os.path.join(os.path.dirname(os.path.dirname(HERE)), "mm",
                        "set.mm"))
_LINES = open(_SRC, encoding="utf-8").read().split("\n")
DB = Db("\n".join(_LINES[:anchorEnd(_LINES, ANCHOR) + 1]))
_PAT = {}


def pats(ref):
    """Parsed essential hypotheses and statement of an assertion."""
    if ref not in _PAT:
        hyps, stmt = DB.asserts[ref]
        amap = {h[2][1]: (h[1], h[2][0]) for h in hyps if h[0] == "f"}
        eh = [DB.parse("wff", h[2][1:], amap) for h in hyps if h[0] == "e"]
        _PAT[ref] = (amap, eh, DB.parse("wff", stmt[1:], amap))
    return _PAT[ref]


def rd(tree):
    return " ".join(DB.render(tree))


def wff(s):
    toks = s.split()
    if toks and toks[0] == "|-":
        toks = toks[1:]
    return DB.parse("wff", toks, DB.globals)


def cls(s):
    return DB.parse("class", s.split(), DB.globals)


def isvar(t):
    return t[0] not in DB.asserts


class Fail(Exception):
    pass


CONG = {
    "cfv": ["fveq2d", "fveq1d", "fveq12d"],
    "co": ["oveq1d", "oveq2d", "oveqd", "oveq12d", "oveq123d"],
    "cif": ["ifbid", "ifeq1d", "ifeq2d", "ifeq12d", "ifbieq2d",
            "ifbieq1d", "ifbieq12d"],
    "wceq": ["eqeq1d", "eqeq2d", "eqeq12d"],
    "wbr": ["breq1d", "breq2d", "breqd", "breq12d", "breq123d"],
    "wcel": ["eleq1d", "eleq2d", "eleq12d"],
    "wne": ["neeq1d", "neeq2d", "neeq12d"],
    "wa": ["anbi1d", "anbi2d", "anbi12d"],
    "wi": ["imbi1d", "imbi2d", "imbi12d"],
    "wo": ["orbi1d", "orbi2d", "orbi12d"],
    "wb": ["bibi1d", "bibi2d", "bibi12d"],
    "w3a": ["3anbi123d"],
    "w3o": ["3orbi123d"],
    "wn": ["notbid"],
    "wral": ["ralbidv"],
    "wrex": ["rexbidv"],
    "ccom": ["coeq1d", "coeq2d", "coeq12d"],
    "wss": ["sseq1d", "sseq2d", "sseq12d"],
}


class Pf:
    """Collects checked worksheet steps."""

    def __init__(self, hyps=()):
        self.steps = []
        self.done = {}
        self.n = 0
        for name, stmt in hyps:
            self.done[name] = wff(stmt)

    def f(self, name):
        return rd(self.done[name])

    def __call__(self, ref, *hs, f=None):
        amap, eh, sp = pats(ref)
        if len(eh) != len(hs):
            raise Fail(f"{ref} needs {len(eh)} hyps, got {len(hs)}")
        bind = {}
        for p, h in zip(eh, hs):
            if not DB.match(p, self.done[h], bind):
                raise Fail(f"{ref}: hyp `{rd(p)}` does not match "
                           f"{h} `{self.f(h)}`")
        want = None
        if f:
            want = wff(f)
            if not DB.match(sp, want, bind):
                raise Fail(f"{ref}: `{rd(sp)}` does not match `{f}`")
        missing = [v for v in amap if v not in bind]
        if missing:
            raise Fail(f"{ref}: unbound {missing}")
        tree = DB.instantiate(sp, bind)
        if want is not None and tree != want:
            raise Fail(f"{ref}: got `{rd(tree)}`")
        self.n += 1
        name = f"s{self.n}"
        self.done[name] = tree
        self.steps.append((name, ref, " ".join(hs), "|- " + rd(tree)))
        return name

    # Structure of formulas.

    def imp(self, name):
        """Antecedent and consequent trees of an implication step."""
        t = self.done[name]
        assert t[0] == "wi", self.f(name)
        return t[1]["ph"], t[1]["ps"]

    def ctx(self, name):
        return rd(self.imp(name)[0])

    def cons(self, name):
        return rd(self.imp(name)[1])

    # Helpers.

    def a1(self, ctx, ref, f=None):
        """A closed theorem under a context."""
        s = self(ref, f=f)
        return self("a1i", s, f=f"( {ctx} -> {self.f(s)} )")

    def hyp(self, ctx, conj):
        """Proves ` ( ctx -> conj ) ` for a conjunct of ` ctx ` ."""
        C = wff(ctx)
        W = wff(conj)
        path = find(C, W)
        if path is None:
            raise Fail(f"{conj} not in {ctx}")
        cur = None
        t = C
        for lab, idx in path:
            kids = t[1]
            if lab == "wa":
                ref = ["simpl", "simpr"][idx]
                nt = kids[["ph", "ps"][idx]]
            else:
                ref = ["simp1", "simp2", "simp3"][idx]
                nt = kids[["ph", "ps", "ch"][idx]]
            s = self(ref, f=f"( {rd(t)} -> {rd(nt)} )")
            cur = s if cur is None else self("syl", cur, s)
            t = nt
        if cur is None:
            cur = self("id", f=f"( {ctx} -> {ctx} )")
        return cur

    def app(self, lem, *hs, f=None):
        """Applies a closed lemma ` ( ante -> cons ) ` to context steps.

        Each step proves ` ( C -> X ) ` and the ` X ` are matched with the
        conjuncts of the antecedent.  ` f ` optionally gives the consequent.
        """
        amap, eh, sp = pats(lem)
        assert not eh and sp[0] == "wi", lem
        ante, cons = sp[1]["ph"], sp[1]["ps"]
        C = rd(self.imp(hs[0])[0])
        xs = [self.imp(h)[1] for h in hs]
        if len(hs) == 1:
            shape = ante
            leaves = [ante]
        else:
            leaves, shape = split(ante, len(hs))
        bind = {}
        for p, x, h in zip(leaves, xs, hs):
            if not DB.match(p, x, bind):
                raise Fail(f"app {lem}: `{rd(p)}` vs {h} `{rd(x)}`")
        if f:
            if not DB.match(cons, wff(f), bind):
                raise Fail(f"app {lem}: consequent `{rd(cons)}` vs `{f}`")
        missing = [v for v in amap if v not in bind]
        if missing:
            raise Fail(f"app {lem}: unbound {missing}")
        inst = rd(DB.instantiate(sp, bind))
        li = self(lem, f=inst)
        if len(hs) == 1:
            return self("syl", hs[0], li)
        if shape == "flat2":
            return self("syl2anc", *hs, li)
        if shape == "flat3":
            return self("syl3anc", *hs, li)
        it = iter(hs)

        def build(sh):
            if sh is None:
                return next(it)
            parts = [build(x) for x in sh[1]]
            ref = "jca" if sh[0] == "wa" else "3jca"
            return self(ref, *parts)
        c = build(shape)
        return self("syl", c, li)

    def cong(self, ctx, expr, eqs):
        """Proves ` ( ctx -> expr = expr' ) ` (or ` <-> ` ) from eq steps."""
        m = {}
        for e in eqs:
            t = self.imp(e)[1]
            if t[0] == "wceq":
                m[rd(t[1]["A"])] = (t[1]["B"], e)
            else:
                assert t[0] == "wb", self.f(e)
                m[rd(t[1]["ph"])] = (t[1]["ps"], e)
        try:
            T = wff(expr)
            isw = True
        except ValueError:
            T = cls(expr)
            isw = False
        new, s = self._cong(ctx, T, m, isw)
        if s is None:
            raise Fail(f"cong: nothing changed in {expr}")
        return s

    def _cong(self, ctx, t, m, isw):
        key = rd(t)
        if key in m:
            return m[key]
        if isvar(t):
            return t, None
        lab, kids = t
        hyps = DB.asserts[lab][0]
        types = {h[2][1]: h[2][0] for h in hyps if h[0] == "f"}
        res = {}
        for v, k in kids.items():
            if types[v] == "setvar":
                res[v] = (k, None)
            else:
                res[v] = self._cong(ctx, k, m, types[v] == "wff")
        changed = [v for v in kids if res[v][1] is not None]
        if not changed:
            return t, None
        new = (lab, {v: res[v][0] for v in kids})
        if isw:
            goal = f"( {ctx} -> ( {rd(t)} <-> {rd(new)} ) )"
        else:
            goal = f"( {ctx} -> {rd(t)} = {rd(new)} )"
        if lab not in CONG:
            raise Fail(f"cong: no rule for {lab}")
        cands = CONG[lab]
        chs = [res[v][1] for v in changed]
        for ref in cands:
            k = len(pats(ref)[1])
            if k == len(chs):
                for perm in itertools.permutations(chs):
                    try:
                        return new, self(ref, *perm, f=goal)
                    except Fail:
                        pass
        # Fill unchanged arguments with identities.
        allh = []
        for v in kids:
            if types[v] == "setvar":
                continue
            if res[v][1] is not None:
                allh.append(res[v][1])
            elif types[v] == "wff":
                allh.append(self("biidd", f=f"( {ctx} -> ( {rd(kids[v])} "
                                 f"<-> {rd(kids[v])} ) )"))
            else:
                allh.append(self("eqidd", f=f"( {ctx} -> {rd(kids[v])} = "
                                 f"{rd(kids[v])} )"))
        for ref in cands:
            k = len(pats(ref)[1])
            if k == len(allh):
                for perm in itertools.permutations(allh):
                    try:
                        return new, self(ref, *perm, f=goal)
                    except Fail:
                        pass
        raise Fail(f"cong: no rule fits {goal}")

    def rw(self, s, eqs):
        """From ` ( C -> X ) ` and equalities get ` ( C -> X' ) ` ."""
        C = self.ctx(s)
        b = self.cong(C, self.cons(s), eqs)
        return self("mpbid", s, b)

    def rwr(self, s, target, eqs):
        """From ` ( C -> X ) ` get ` ( C -> target ) ` where ` target `
        rewrites to ` X ` by the equalities."""
        b = self.cong(self.ctx(s), target, eqs)
        return self("mpbird", s, b)

    def eqs(self, *ss):
        """Chains equality steps with ` eqtrd ` ."""
        cur = ss[0]
        for s in ss[1:]:
            cur = self("eqtrd", cur, s)
        return cur


def find(C, W):
    """Path of conjunction positions from ` C ` to the conjunct ` W ` ."""
    if C == W:
        return []
    if C[0] in ("wa", "w3a"):
        names = ["ph", "ps"] if C[0] == "wa" else ["ph", "ps", "ch"]
        for i, v in enumerate(names):
            p = find(C[1][v], W)
            if p is not None:
                return [(C[0], i)] + p
    return None


def split(ante, n):
    """Leaves of a conjunction pattern with ` n ` leaves, and its shape."""
    if ante[0] == "wa" and n == 2:
        return [ante[1]["ph"], ante[1]["ps"]], "flat2"
    if ante[0] == "w3a" and n == 3:
        return [ante[1]["ph"], ante[1]["ps"], ante[1]["ch"]], "flat3"

    def flat(t):
        if t[0] in ("wa", "w3a"):
            names = ["ph", "ps"] if t[0] == "wa" else ["ph", "ps", "ch"]
            ls, shs = [], []
            for v in names:
                l2, s2 = flat(t[1][v])
                ls += l2
                shs.append(s2)
            return ls, (t[0], shs)
        return [t], None
    leaves, shape = flat(ante)
    if len(leaves) != n:
        # Try splitting only the top level.
        names = ["ph", "ps"] if ante[0] == "wa" else ["ph", "ps", "ch"]
        if len(names) == n:
            return [ante[1][v] for v in names], (ante[0], [None] * n)
        raise Fail(f"split: {rd(ante)} into {n}")
    return leaves, shape


def register(label, hyps, concl):
    """Makes a new theorem available to later ones."""
    toks = concl.split()
    used = set(t for t in toks if t in DB.vars)
    for _, s in hyps:
        used.update(t for t in s.split() if t in DB.vars)
    fh = [("f", fl, [ty, v]) for v, (fl, ty) in DB.globals.items()
          if v in used]
    eh = [("e", f"{label}.{n}", s.split()) for n, s in hyps]
    DB.asserts[label] = (fh + eh, toks)


ALL = []


def thm(label, text, concl, P, dv=None, hyps=(), lean=None, infra=True):
    """Packs and registers one theorem built with the engine ` P ` ."""
    last = P.steps[-1][3]
    if " ".join(last.split()) != " ".join(concl.split()):
        raise Fail(f"{label}: last step `{last}` is not `{concl}`")
    out = dict(label=label, lean=lean,
               text=f"{text}  {INFRA}" if infra else text,
               hyps=list(hyps), concl=concl, steps=P.steps)
    if dv:
        out["dvlines"] = dv
    register(label, hyps, concl)
    ALL.append(out)
    return out



def rel(P, s):
    """The sides and relation of a step ` ( C -> A R B ) ` ."""
    t = P.imp(s)[1]
    assert t[0] == "wbr", P.f(s)
    return rd(t[1]["A"]), rd(t[1]["R"]), rd(t[1]["B"])


class Ctx:
    """Arithmetic and rewriting under a fixed context ` K ` ."""

    def __init__(self, P, K):
        self.P = P
        self.K = K
        self.nns = {}
        self.res = {}

    def h(self, conj):
        return self.P.hyp(self.K, conj)

    def nn(self, e):
        """Proves ` ( K -> e e. NN0 ) ` ."""
        if e in self.nns:
            return self.nns[e]
        P = self.P
        t = cls(e)
        s = None
        if e in ("0", "1", "2", "3"):
            s = P.a1(self.K, f"{e}nn0")
        elif t[0] == "cfv":
            F, A = t[1]["F"], rd(t[1]["A"])
            if rd(F) == "LVar":
                s = P.app("lvarcl", self.nn(A))
            elif rd(F) == "LAbs":
                s = P.app("labscl", self.nn(A))
            elif F[0] == "cfv" and rd(F[1]["F"]) == "LLift":
                s = P.app("lliftcl", self.nn(rd(F[1]["A"])), self.nn(A))
        elif t[0] == "co":
            A, F, B = rd(t[1]["A"]), t[1]["F"], rd(t[1]["B"])
            if rd(F) == "+":
                s = P("nn0addcld", self.nn(A), self.nn(B))
            elif rd(F) == "x.":
                s = P("nn0mulcld", self.nn(A), self.nn(B))
            elif rd(F) == "LApp":
                s = P.app("lappcl2", self.nn(A), self.nn(B))
            elif F[0] == "cfv" and rd(F[1]["F"]) == "LSub":
                s = P.app("lsubcl", self.nn(rd(F[1]["A"])), self.nn(A),
                          self.nn(B))
        if s is None:
            s = self.h(f"{e} e. NN0")
        self.nns[e] = s
        return s

    def re(self, e):
        if e not in self.res:
            self.res[e] = self.P("nn0red", self.nn(e))
        return self.res[e]

    def cc(self, e):
        return self.P("nn0cnd", self.nn(e))

    def ltp1(self, a):
        return self.P("ltp1d", self.re(a))

    def lep1(self, a):
        return self.P("lep1d", self.re(a))

    def add1(self, s):
        """From ` A < B ` (or ` <_ ` ) get ` ( A + 1 ) < ( B + 1 ) ` ."""
        a, r, b = rel(self.P, s)
        ref = "ltadd1d" if r == "<" else "leadd1d"
        return self.P("mpbid", s, self.P(ref, self.re(a), self.re(b),
                                         self.re("1")))

    def nlt(self, s):
        """From ` -. A < B ` get ` B <_ A ` ."""
        t = self.P.imp(s)[1]
        a = rd(t[1]["ph"][1]["A"])
        b = rd(t[1]["ph"][1]["B"])
        return self.P("nltled", self.re(b), self.re(a), s)

    def ltle(self, s):
        a, _, b = rel(self.P, s)
        return self.P("ltled", self.re(a), self.re(b), s)

    def tr(self, s1, s2):
        """Transitivity of ` < ` and ` <_ ` ."""
        a, r1, b = rel(self.P, s1)
        b2, r2, c = rel(self.P, s2)
        assert b == b2, (b, b2)
        ref = {("<", "<"): "lttrd", ("<_", "<_"): "letrd",
               ("<_", "<"): "lelttrd", ("<", "<_"): "ltletrd"}[(r1, r2)]
        return self.P(ref, self.re(a), self.re(b), self.re(c), s1, s2)

    def ltne(self, s):
        """From ` A < B ` get ` -. A = B ` ."""
        a, _, b = rel(self.P, s)
        return self.P("neneqd", self.P("ltned", self.re(a), s))

    def ltnot(self, s):
        """From ` A < B ` get ` -. B < A ` ."""
        a, _, b = rel(self.P, s)
        return self.P("ltnsymd", self.re(a), self.re(b), s)

    def lenot(self, s):
        """From ` A <_ B ` get ` -. B < A ` ."""
        a, _, b = rel(self.P, s)
        return self.P("mpbid", s, self.P("lenltd", self.re(a), self.re(b)))

    def calc(self, start, groups):
        """Proves ` ( K -> start = end ) ` rewriting with groups of
        equality steps."""
        cur = None
        e = start
        for g in groups:
            if isinstance(g, str):
                g = [g]
            s = self.P.cong(self.K, e, g)
            e = rd(self.P.imp(s)[1][1]["B"])
            cur = s if cur is None else self.P("eqtrd", cur, s)
        return cur

    def same(self, lhs, lg, rhs, rg):
        """Proves ` ( K -> lhs = rhs ) ` when both sides rewrite to the same
        term."""
        a = self.calc(lhs, lg)
        if not rg:
            return a
        b = self.calc(rhs, rg)
        return self.P("eqtr4d", a, b)

    def reg(self, e, s):
        self.nns[e] = s
        return s

    def pred(self, e, s):
        """From ` ( K -> X < e ) ` register ` ( e - 1 ) e. NN0 ` ."""
        x, _, _ = rel(self.P, s)
        z = self.P("nn0ge0d", self.nn(x))
        lt = self.tr(z, s)
        nn = self.P("sylibr", self.P("jca", self.nn(e), lt), self.P(
            "elnnnn0b", f=f"( {e} e. NN <-> ( {e} e. NN0 /\\ 0 < {e} ) )"))
        return self.reg(f"( {e} - 1 )", self.P.app("nnm1nn0", nn))

    def split(self, cond, fa, fb):
        """Case split on ` cond ` with ~ pm2.61dan ."""
        a = fa(Ctx(self.P, f"( {self.K} /\\ {cond} )"))
        b = fb(Ctx(self.P, f"( {self.K} /\\ -. {cond} )"))
        return self.P("pm2.61dan", a, b)



def exi(P, C, var, dom, val, body, vs, bs):
    """From ` ( C -> val e. dom ) ` and ` ( C -> body(val) ) ` get
    ` ( C -> E. var e. dom body ) ` ."""
    C2 = f"( {C} /\\ {var} = {val} )"
    e = P("simpr", f=f"( {C2} -> {var} = {val} )")
    b = P.cong(C2, body, [e])
    return P("rspcedvd", vs, b, bs,
             f=f"( {C} -> E. {var} e. {dom} {body} )")


def subst(tmpl, var, val):
    """Replaces the token ` var ` by ` val ` ."""
    return " ".join(val if t == var else t for t in tmpl.split())


def eqhyp(P, var, val, tmpl):
    """Proves ` ( var = val -> ( tmpl <-> tmpl(val) ) ) ` ."""
    ctx = f"{var} = {val}"
    e = P("id", f=f"( {ctx} -> {ctx} )")
    return P.cong(ctx, tmpl, [e])


def spec(P, ral, vals):
    """Instantiates ` ( C -> A. v e. D body ) ` (one or two quantifiers)
    at values given as ` (val, step proving ( C -> val e. D ) ) ` ."""
    t = P.imp(ral)[1]
    assert t[0] == "wral"
    v1 = rd(t[1]["x"])
    body = t[1]["ph"]
    if len(vals) == 1:
        b = rd(body)
        h = eqhyp(P, v1, vals[0][0], b)
        return P("rspcdva", h, ral, vals[0][1])
    assert body[0] == "wral"
    v2 = rd(body[1]["x"])
    b2 = rd(body[1]["ph"])
    h1 = eqhyp(P, v1, vals[0][0], b2)
    h2 = eqhyp(P, v2, vals[1][0], subst(b2, v1, vals[0][0]))
    return P("rspc2dv", h1, h2, ral, vals[0][1], vals[1][1])


def renam(P, s, olds, news):
    """From ` ( C -> A. d e. D ... body(d) ) ` get the same with the bound
    variables renamed to ` news ` ."""
    t = P.imp(s)[1]
    if len(olds) == 1:
        b = rd(t[1]["ph"])
        h = eqhyp(P, olds[0], news[0], b)
        D = rd(t[1]["A"])
        c = P("cbvralvw", h, f=f"( A. {olds[0]} e. {D} {b} <-> "
              f"A. {news[0]} e. {D} {subst(b, olds[0], news[0])} )")
    else:
        b = rd(t[1]["ph"][1]["ph"])
        h1 = eqhyp(P, olds[0], news[0], b)
        h2 = eqhyp(P, olds[1], news[1], subst(b, olds[0], news[0]))
        D1 = rd(t[1]["A"])
        D2 = rd(t[1]["ph"][1]["A"])
        nb = subst(subst(b, olds[0], news[0]), olds[1], news[1])
        c = P("cbvral2vw", h1, h2, f=f"( A. {olds[0]} e. {D1} A. "
              f"{olds[1]} e. {D2} {b} <-> A. {news[0]} e. {D1} A. "
              f"{news[1]} e. {D2} {nb} )")
    return P("sylib", s, c)


TERMS = ["( LVar ` n )", "a", "b", "( a LApp b )", "( LAbs ` a )"]


def tind(P, phi, T, var, app, abs_):
    """Applies ~ ltermind to ` phi ` (a formula in ` x ` )."""
    hs = [eqhyp(P, "x", v, phi) for v in TERMS + [T]]
    return P("ltermind", *hs, var, app, abs_)


def nest(K, fresh):
    for f in fresh:
        K = f"( {K} /\\ {f} e. NN0 )"
    return K


def rnbi(P, olds, news, body, D="NN0"):
    """Proves ` ( A. o1 e. D ... body <-> A. n1 e. D ... body' ) ` ."""
    def quant(vs, b):
        for v in reversed(vs):
            b = f"A. {v} e. {D} {b}"
        return b
    o, n = olds[0], news[0]
    if len(olds) == 1:
        h = eqhyp(P, o, n, body)
        return P("cbvralvw", h, f=f"( {quant([o], body)} <-> "
                 f"{quant([n], subst(body, o, n))} )")
    inner = rnbi(P, olds[1:], news[1:], body, D)
    t = P.done[inner]
    L, X = rd(t[1]["ph"]), rd(t[1]["ps"])
    s1 = P("ralbii", inner, f=f"( A. {o} e. {D} {L} <-> A. {o} e. {D} {X} )")
    h = eqhyp(P, o, n, X)
    s2 = P("cbvralvw", h, f=f"( A. {o} e. {D} {X} <-> "
           f"A. {n} e. {D} {subst(X, o, n)} )")
    return P("bitri", s1, s2)


class Ind:
    """Induction on terms of ` A. p1 e. NN0 ... ( H -> E ) ` ."""

    def __init__(self, E, H, params, fresh):
        self.E, self.H, self.params, self.fresh = E, H, params, fresh

    def body(self, x, names=None):
        b = subst(self.E, "x", x)
        if self.H:
            b = f"( {self.H} -> {b} )"
        if names:
            for p, f in zip(self.params, names):
                b = subst(b, p, f)
        return b

    def phi(self, x):
        b = self.body(x)
        for p in reversed(self.params):
            b = f"A. {p} e. NN0 {b}"
        return b

    def Ef(self, x, vals):
        e = subst(self.E, "x", x)
        for p, v in zip(self.params, vals):
            e = subst(e, p, v)
        return e

    def Hf(self, vals):
        h = self.H
        for p, v in zip(self.params, vals):
            h = subst(h, p, v)
        return h

    def close(self, P, names, s):
        """From ` ( K' -> E ) ` with ` K' ` the nested context get
        ` ( K -> phi ) ` ."""
        if self.H:
            s = P("ex", s)
        for _ in names:
            s = P("ralrimiva", s)
        return s

    def run(self, P, T, var_fn, app_fn, abs_fn):
        F = self.fresh
        # Variables.
        K = nest("n e. NN0", self.params)
        K3 = f"( {K} /\\ {self.Hf(self.params)} )" if self.H else K
        c = Ctx(P, K3)
        s = var_fn(c)
        var = self.close(P, self.params, s)
        # Applications and abstractions.
        ch, th = self.phi("a"), self.phi("b")
        steps = []
        for kind, K in (("app", f"( ( a e. NN0 /\\ b e. NN0 ) /\\ "
                                f"( {ch} /\\ {th} ) )"),
                        ("abs", f"( a e. NN0 /\\ {ch} )")):
            K2 = nest(K, F)
            K3 = f"( {K2} /\\ {self.Hf(F)} )" if self.H else K2
            c = Ctx(P, K3)

            def ih(which, vals, hs=None, c=c):
                cur = c.h(self.phi(which))
                for v in vals:
                    cur = spec(P, cur, [(v, c.nn(v))])
                if self.H:
                    cur = P("mpd", hs, cur)
                return cur
            fn = app_fn if kind == "app" else abs_fn
            s = fn(c, ih)
            if self.H:
                s = P("ex", s)
            for _ in F:
                s = P("ralrimiva", s)
            inner = self.body("( a LApp b )" if kind == "app"
                              else "( LAbs ` a )", F)
            r = rnbi(P, F, self.params, inner)
            s = P("sylib", s, r)
            steps.append(P("ex", s))
        self.run_res = tind(P, self.phi("x"), T, var, steps[0], steps[1])
        return self.run_res

    def final(self, P, K, T, vals, hstep=None):
        """Instantiates the induction result under the theorem context."""
        c = Ctx(P, K)
        ind = self.run_res
        cur = P("syl", c.nn(T), ind)
        for v in vals:
            cur = spec(P, cur, [(v, c.nn(v))])
        if self.H:
            cur = P("mpd", hstep(c), cur)
        return cur



RS = "( t* ` LBeta )"
OP = "{ <. x , y >. | ph }"
RR = f"( LBeta i^i {OP} )"

IND = [
    ("1", "|- ( ( x = ( ( LAbs ` a ) LApp b ) /\\ y = ( 0 ( LSub ` a ) b ) ) "
          "-> ( ph <-> ps ) )"),
    ("2", "|- ( ( x = a /\\ y = b ) -> ( ph <-> ch ) )"),
    ("3", "|- ( ( x = ( LAbs ` a ) /\\ y = ( LAbs ` b ) ) -> ( ph <-> th ) )"),
    ("4", "|- ( ( x = ( a LApp c ) /\\ y = ( b LApp c ) ) -> ( ph <-> ta ) )"),
    ("5", "|- ( ( x = ( c LApp a ) /\\ y = ( c LApp b ) ) -> ( ph <-> et ) )"),
    ("6", "|- ( ( x = A /\\ y = B ) -> ( ph <-> ze ) )"),
    ("7", "|- ( ( a e. NN0 /\\ b e. NN0 ) -> ps )"),
    ("8", "|- ( ( a LBeta b /\\ ch ) -> th )"),
    ("9", "|- ( ( ( a LBeta b /\\ ch ) /\\ c e. NN0 ) -> ta )"),
    ("10", "|- ( ( ( a LBeta b /\\ ch ) /\\ c e. NN0 ) -> et )"),
]


def bropab(P, hyp, X, Y, w, ex=None):
    """Proves ` ( X OP Y <-> w ) ` (with ` ex ` giving the sethood steps
    of ` X ` and ` Y ` ) or the closed form with ` _V ` ."""
    eq = P("eqid", f=f"{OP} = {OP}")
    if ex is None:
        b = P("brabga", hyp, eq, f=f"( ( {X} e. _V /\\ {Y} e. _V ) -> "
              f"( {X} {OP} {Y} <-> {w} ) )")
        return b
    return P("brabga", hyp, eq, f=f"( ( {X} e. {ex} /\\ {Y} e. {ex} ) -> "
             f"( {X} {OP} {Y} <-> {w} ) )")


def vx(P, X):
    """Proves ` X e. _V ` ."""
    t = cls(X)
    if isvar(t) or t[0] == "cv":
        return P("vex", f=f"{X} e. _V")
    if t[0] == "cfv":
        return P("fvex", f=f"{X} e. _V")
    return P("ovex", f=f"{X} e. _V")


def brR(P, X, Y, hyp, w):
    """Proves ` ( X RR Y <-> ( X LBeta Y /\\ w ) ) ` closed."""
    b = P("mp2an", vx(P, X), vx(P, Y), bropab(P, hyp, X, Y, w))
    a = P("anbi2i", b, f=f"( ( {X} LBeta {Y} /\\ {X} {OP} {Y} ) <-> "
          f"( {X} LBeta {Y} /\\ {w} ) )")
    i = P("brin", f=f"( {X} {RR} {Y} <-> ( {X} LBeta {Y} /\\ "
          f"{X} {OP} {Y} ) )")
    return P("bitri", i, a)


def lbetaind():
    P = Pf(IND)
    K = "( a e. NN0 /\\ b e. NN0 )"
    # The beta rule.
    X, Y = "( ( LAbs ` a ) LApp b )", "( 0 ( LSub ` a ) b )"
    lb = P("lbetabeta", f=f"( {K} -> {X} LBeta {Y} )")
    c1 = P("sylibr", P("jca", lb, "7"), brR(P, X, Y, "1", "ps"))
    # Abstraction.
    g = brR(P, "a", "b", "2", "ch")
    D = "( a LBeta b /\\ ch )"
    hab = P.hyp(D, "a LBeta b")
    ha = P("syl", hab, P("lbetacl1", f="( a LBeta b -> a e. NN0 )"))
    hb = P("syl", hab, P("lbetacl2", f="( a LBeta b -> b e. NN0 )"))
    ab = P.app("lbetaabs", ha, hb, hab)
    X, Y = "( LAbs ` a )", "( LAbs ` b )"
    r = P("sylibr", P("jca", ab, "8"), brR(P, X, Y, "3", "th"))
    c2 = P("a1i", P("sylbi", g, r), f=f"( {K} -> ( a {RR} b -> "
           f"{X} {RR} {Y} ) )")
    # Applications.
    E = f"( {D} /\\ c e. NN0 )"
    hab = P.hyp(E, "a LBeta b")
    hc = P.hyp(E, "c e. NN0")
    ha = P("syl", hab, P("lbetacl1", f="( a LBeta b -> a e. NN0 )"))
    hb = P("syl", hab, P("lbetacl2", f="( a LBeta b -> b e. NN0 )"))
    a1 = P.app("lbetaapp1", ha, hb, hab, hc)
    a2 = P.app("lbetaapp2", ha, hb, hab, hc)
    X1, Y1 = "( a LApp c )", "( b LApp c )"
    X2, Y2 = "( c LApp a )", "( c LApp b )"
    r1 = P("sylibr", P("jca", a1, "9"), brR(P, X1, Y1, "4", "ta"))
    r2 = P("sylibr", P("jca", a2, "10"), brR(P, X2, Y2, "5", "et"))
    al = P("ralrimiva", P("jca", r1, r2))
    c3 = P("a1i", P("sylbi", g, al), f=f"( {K} -> ( a {RR} b -> "
           f"{P.cons(al)} ) )")
    cond = P("rgen2", P("3jca", c1, c2, c3))
    rex = P("inex1", P("lbetaex"), f=f"{RR} e. _V")
    m = P("lbetamin", f=f"( ( {RR} e. _V /\\ {P.f(cond)} ) -> "
          f"LBeta C_ {RR} )")
    ss = P("mp2an", rex, cond, m)
    C = "A LBeta B"
    b1 = P("ssbri", ss, f=f"( {C} -> A {RR} B )")
    b2 = P("simprd", P("sylib", b1, P("brin", f=f"( A {RR} B <-> ( A LBeta "
                                      f"B /\\ A {OP} B ) )")))
    hA = P("lbetacl1", f=f"( {C} -> A e. NN0 )")
    hB = P("lbetacl2", f=f"( {C} -> B e. NN0 )")
    e = P("syl2anc", hA, hB, bropab(P, "6", "A", "B", "ze", "NN0"))
    P("mpbid", b2, e)
    thm("lbetaind", "Rule induction for one step beta reduction:  a "
        "property of pairs of terms that holds for every beta redex and its "
        "contraction and that is preserved by the abstraction and the two "
        "application rules holds for every one step reduction.  In the step "
        "cases the reduction ` a LBeta b ` is available besides the "
        "induction hypothesis.  This is the rule induction beta.induct of "
        "Nipkow's Isabelle theory Lambda, proved from ~ lbetamin .",
        "|- ( A LBeta B -> ze )", P, hyps=IND, infra=False,
        dv=["$d a b c x y $.", "$d a b c ph $.",
            "$d x y ps $.", "$d x y ch $.", "$d x y th $.", "$d x y ta $.",
            "$d x y et $.", "$d x y ze $.", "$d x y A $.", "$d x y B $.",
            "$d c ch $."])


lbetaind()


# Using the rule induction.

def sub2(phi, X, Y):
    return subst(subst(phi, "x", X), "y", Y)


def pairhyp(P, phi, X, Y):
    """Proves ` ( ( x = X /\\ y = Y ) -> ( phi <-> phi(X,Y) ) ) ` ."""
    ctx = f"( x = {X} /\\ y = {Y} )"
    e1 = P("simpl", f=f"( {ctx} -> x = {X} )")
    e2 = P("simpr", f=f"( {ctx} -> y = {Y} )")
    return P.cong(ctx, phi, [e1, e2])


def pairs(A, B, v=("p", "q", "w")):
    a, b, c = v
    return [(f"( ( LAbs ` {a} ) LApp {b} )", f"( 0 ( LSub ` {a} ) {b} )"),
            (a, b), (f"( LAbs ` {a} )", f"( LAbs ` {b} )"),
            (f"( {a} LApp {c} )", f"( {b} LApp {c} )"),
            (f"( {c} LApp {a} )", f"( {c} LApp {b} )"), (A, B)]


class Rule:
    """Rule induction with ~ lbetaind for the formula ` phi ` in ` x ` and
    ` y ` , with ` p ` , ` q ` , ` w ` for the variables of the rules."""

    def __init__(self, P, phi):
        self.P, self.phi = P, phi
        ps = pairs("A", "B")
        self.f = [sub2(phi, X, Y) for X, Y in ps]
        self.K7 = "( p e. NN0 /\\ q e. NN0 )"
        self.K8 = f"( p LBeta q /\\ {self.f[1]} )"
        self.K9 = f"( {self.K8} /\\ w e. NN0 )"

    def ctx(self, kind, extra=None, ih=False):
        """A context for the case ` kind ` with nn registrations.  Without
        ` ih ` the induction hypothesis is left out, see ` fin ` ."""
        P = self.P
        K8 = self.K8 if ih else "p LBeta q"
        K = {"beta": self.K7, "abs": K8, "app1": f"( {K8} /\\ w e. NN0 )",
             "app2": f"( {K8} /\\ w e. NN0 )"}[kind]
        base = K
        if extra:
            K = f"( {K} /\\ {extra} )"
        c = Ctx(P, K)
        if kind != "beta":
            hb = c.h("p LBeta q")
            c.reg("p", P("syl", hb, P("lbetacl1",
                                       f="( p LBeta q -> p e. NN0 )")))
            c.reg("q", P("syl", hb, P("lbetacl2",
                                       f="( p LBeta q -> q e. NN0 )")))
        return c, base

    def fin(self, kind, s):
        """Adds the induction hypothesis to the context of a case step."""
        P = self.P
        cons = self.P.cons(s)
        if kind == "abs" and self.P.ctx(s) == "p LBeta q":
            return P("adantr", s, f=f"( {self.K8} -> {cons} )")
        if kind in ("app1", "app2") and self.P.ctx(s) == \
                "( p LBeta q /\\ w e. NN0 )":
            return P("adantlr", s, f=f"( {self.K9} -> {cons} )")
        return s

    def target(self, kind):
        return self.f[{"beta": 0, "abs": 2, "app1": 3, "app2": 4}[kind]]

    def run(self, A, B, s7, s8, s9, s10):
        P = self.P
        s8 = self.fin("abs", s8)
        s9 = self.fin("app1", s9)
        s10 = self.fin("app2", s10)
        hs = [pairhyp(P, self.phi, X, Y) for X, Y in pairs(A, B)]
        return P("lbetaind", *hs, s7, s8, s9, s10)


def neq(P, s, flip=False):
    """From ` ( K -> A =/= B ) ` get ` ( K -> -. B = A ) ` (flip) or
    ` -. A = B ` ."""
    if flip:
        s = P("necomd", s)
    return P("neneqd", s)


DVL = "a b k n p q r s t w x y"


def dvl(*cl, more=""):
    v = f"{DVL} {more}".strip()
    return [f"$d {v} $."] + [f"$d {v} {c} $." for c in cl]


def lbetavar():
    P = Pf()
    phi = "A. n e. NN0 -. x = ( LVar ` n )"
    R = Rule(P, phi)
    out = []
    for kind, args in (("beta", ("( LAbs ` p )", "q")), ("abs", None),
                       ("app1", ("p", "w")), ("app2", ("w", "p"))):
        c, base = R.ctx(kind, "n e. NN0")
        if args:
            ne = P.app("lvarneapp", c.nn("n"), c.nn(args[0]), c.nn(args[1]))
        else:
            ne = P.app("lvarneabs", c.nn("n"), c.nn("p"))
        out.append(P("ralrimiva", neq(P, ne, True)))
    ind = R.run("( LVar ` N )", "B", *out)
    h = eqhyp(P, "n", "N", "-. ( LVar ` N ) = ( LVar ` n )")
    rc = P("rspcv", h, f="( N e. NN0 -> ( A. n e. NN0 -. ( LVar ` N ) = "
           "( LVar ` n ) -> -. ( LVar ` N ) = ( LVar ` N ) ) )")
    s = P("syl5", ind, rc)
    P("mt2i", P("eqid", f="( LVar ` N ) = ( LVar ` N )"), s)
    thm("lbetavar", "A variable does not reduce:  it is a normal form of "
        "beta reduction.  Proved by rule induction with ~ lbetaind .",
        "|- ( N e. NN0 -> -. ( LVar ` N ) LBeta B )", P, infra=False,
        dv=dvl("N", "B"))


lbetavar()


def lbetaabsinv():
    P = Pf()
    Q = "E. b e. NN0 ( a LBeta b /\\ y = ( LAbs ` b ) )"
    phi = f"A. a e. NN0 ( x = ( LAbs ` a ) -> {Q} )"
    R = Rule(P, phi)
    out = []
    for kind, args in (("beta", ("( LAbs ` p )", "q")), ("abs", None),
                       ("app1", ("p", "w")), ("app2", ("w", "p"))):
        tgt = R.target(kind)
        c, base = R.ctx(kind, "a e. NN0")
        inner = rd(wff(tgt)[1]["ph"])  # ( X = ( LAbs ` a ) -> Q' )
        if args:
            ne = P.app("lappneabs", c.nn(args[0]), c.nn(args[1]), c.nn("a"))
            s = P("pm2.21d", neq(P, ne), f=f"( {c.K} -> {inner} )")
        else:
            K2 = f"( {c.K} /\\ ( LAbs ` p ) = ( LAbs ` a ) )"
            d = Ctx(P, K2)
            d.reg("p", P("adantr", c.nn("p"), f=f"( {K2} -> p e. NN0 )"))
            d.reg("q", P("adantr", c.nn("q"), f=f"( {K2} -> q e. NN0 )"))
            e = P("mpbid", d.h("( LAbs ` p ) = ( LAbs ` a )"),
                  P.app("labs11", d.nn("p"), d.nn("a")))
            aq = P("eqbrtrrd", e, d.h("p LBeta q"))
            body = "( a LBeta b /\\ ( LAbs ` q ) = ( LAbs ` b ) )"
            bs = P("jca", aq, P("eqidd", f=f"( {K2} -> ( LAbs ` q ) = "
                                "( LAbs ` q ) )"))
            x = exi(P, K2, "b", "NN0", "q", body, d.nn("q"), bs)
            s = P("ex", x)
        out.append(P("ralrimiva", s))
    ind = R.run("( LAbs ` A )", "B", *out)
    K = "( A e. NN0 /\\ ( LAbs ` A ) LBeta B )"
    c = Ctx(P, K)
    r = P("syl", c.h("( LAbs ` A ) LBeta B"), ind)
    sp = spec(P, r, [("A", c.nn("A"))])
    P("mpd", P("eqidd", f=f"( {K} -> ( LAbs ` A ) = ( LAbs ` A ) )"), sp)
    thm("lbetaabsinv", "Inversion of one step beta reduction of an "
        "abstraction:  it reduces the body.  Proved by rule induction with "
        "~ lbetaind .",
        f"|- ( {K} -> E. b e. NN0 ( A LBeta b /\\ B = ( LAbs ` b ) ) )", P,
        infra=False, dv=dvl("A", "B"))


lbetaabsinv()


def lbetaappinv():
    P = Pf()
    D1 = "E. a e. NN0 ( s = ( LAbs ` a ) /\\ y = ( 0 ( LSub ` a ) t ) )"
    D2 = "E. a e. NN0 ( s LBeta a /\\ y = ( a LApp t ) )"
    D3 = "E. b e. NN0 ( t LBeta b /\\ y = ( s LApp b ) )"
    Q = f"( {D1} \\/ {D2} \\/ {D3} )"
    phi = f"A. s e. NN0 A. t e. NN0 ( x = ( s LApp t ) -> {Q} )"
    R = Rule(P, phi)
    out = []
    ST = "( s e. NN0 /\\ t e. NN0 )"
    for kind in ("beta", "abs", "app1", "app2"):
        X, Y = pairs("A", "B")[{"beta": 0, "abs": 2, "app1": 3,
                                "app2": 4}[kind]]
        tgt = R.target(kind)
        inner = rd(wff(tgt)[1]["ph"][1]["ph"])
        Qy = subst(Q, "y", Y)
        c, base = R.ctx(kind, ST)
        if kind == "abs":
            ne = P.app("lappneabs", c.nn("s"), c.nn("t"), c.nn("p"))
            s = P("pm2.21d", neq(P, ne, True), f=f"( {c.K} -> {inner} )")
            out.append(P("ralrimivva", s))
            continue
        E = f"{X} = ( s LApp t )"
        K2 = f"( {c.K} /\\ {E} )"
        d = Ctx(P, K2)
        for v in ("p", "q", "w"):
            if kind == "beta" and v == "w":
                continue
            d.reg(v, P("adantr", c.nn(v), f=f"( {K2} -> {v} e. NN0 )"))
        if kind == "beta":
            l, r = "( LAbs ` p )", "q"
        elif kind == "app1":
            l, r = "p", "w"
        else:
            l, r = "w", "p"
        cj = P("mpbid", d.h(E), P.app("lapp11", d.nn(l), d.nn(r),
                                      d.nn("s"), d.nn("t")))
        e1, e2 = P("simpld", cj), P("simprd", cj)
        if kind == "beta":
            body = f"( s = ( LAbs ` a ) /\\ {Y} = ( 0 ( LSub ` a ) t ) )"
            bs = P("jca", P("eqcomd", e1), P.cong(K2, Y, [e2]))
            x = exi(P, K2, "a", "NN0", "p", body, d.nn("p"), bs)
            m = "3mix1d"
        elif kind == "app1":
            body = f"( s LBeta a /\\ {Y} = ( a LApp t ) )"
            bs = P("jca", P("eqbrtrrd", e1, d.h("p LBeta q")),
                   P.cong(K2, Y, [e2]))
            x = exi(P, K2, "a", "NN0", "q", body, d.nn("q"), bs)
            m = "3mix2d"
        else:
            body = f"( t LBeta b /\\ {Y} = ( s LApp b ) )"
            bs = P("jca", P("eqbrtrrd", e2, d.h("p LBeta q")),
                   P.cong(K2, Y, [e1]))
            x = exi(P, K2, "b", "NN0", "q", body, d.nn("q"), bs)
            m = "3mix3d"
        o = P(m, x, f=f"( {K2} -> {Qy} )")
        out.append(P("ralrimivva", P("ex", o)))
    ind = R.run("( A LApp B )", "C", *out)
    K = "( ( A e. NN0 /\\ B e. NN0 ) /\\ ( A LApp B ) LBeta C )"
    c = Ctx(P, K)
    r = P("syl", c.h("( A LApp B ) LBeta C"), ind)
    sp = spec(P, r, [("A", c.nn("A")), ("B", c.nn("B"))])
    P("mpd", P("eqidd", f=f"( {K} -> ( A LApp B ) = ( A LApp B ) )"), sp)
    G = subst(subst(subst(Q, "s", "A"), "t", "B"), "y", "C")
    thm("lbetaappinv", "Inversion of one step beta reduction of an "
        "application:  either the application is a beta redex and "
        "reduces to its contraction, or one of its two parts reduces.  "
        "Proved by rule induction with ~ lbetaind .",
        f"|- ( {K} -> {G} )", P, infra=False, dv=dvl("A", "B", "C"))


lbetaappinv()


# Reduction in several steps.

RX = "( LBeta e. _V /\\ Rel LBeta )"
FLD = "( dom LBeta u. ran LBeta )"
XP = "( NN0 X. NN0 )"


def rx(P, C):
    """Proves ` ( C -> ( LBeta e. _V /\\ Rel LBeta ) ) ` ."""
    s = P("pm3.2i", P("lbetaex"), P("lbetarel"))
    return P("a1i", s, f=f"( {C} -> {RX} )")


def lbetafld():
    P = Pf()
    K = "A e. NN0"
    c = Ctx(P, K)
    v = "( LVar ` 0 )"
    X = f"( ( LAbs ` {v} ) LApp A )"
    lb = P.app("lbetabeta", c.nn(v), c.nn("A"))
    eq = P.app("lsubvareq", c.nn("0"), c.nn("A"))
    b = P("breqtrd", lb, eq)
    r = P.app("brelrng", c.nn(X), c.nn("A"), b,
              f="A e. ran LBeta")
    P("syl", r, P("elun2", f=f"( A e. ran LBeta -> A e. {FLD} )"))
    thm("lbetafld", "Every term is in the field of one step beta "
        "reduction:  it is the reduct of the redex ` ( ( LAbs `` ( LVar `` "
        "0 ) ) LApp A ) ` , see ~ lbetabeta and ~ lsubvareq .",
        f"|- ( {K} -> A e. {FLD} )", P, infra=False)


def lbetasrefl():
    P = Pf()
    K = "A e. NN0"
    h = P("id", f=f"( {K} -> {K} )")
    P.app("rtrclrefl", rx(P, K), P.app("lbetafld", h))
    thm("lbetasrefl", "Beta reduction in several steps is reflexive on "
        "terms.", f"|- ( {K} -> A {RS} A )", P, infra=False)


def lbetasstep():
    P = Pf()
    K = "A LBeta B"
    h = P("id", f=f"( {K} -> {K} )")
    P.app("rtrclbr1", rx(P, K), h)
    thm("lbetasstep", "One step of beta reduction is a reduction in "
        "several steps.", f"|- ( {K} -> A {RS} B )", P, infra=False)


def lbetastr():
    P = Pf()
    K = f"( A {RS} B /\\ B {RS} C )"
    P.app("rtrcltr", rx(P, K), P.hyp(K, f"A {RS} B"), P.hyp(K, f"B {RS} C"))
    thm("lbetastr", "Beta reduction in several steps is transitive.",
        f"|- ( {K} -> A {RS} C )", P, infra=False)


def lbetasss():
    P = Pf()
    ls = P("lbetass")
    d = P("sstri", P("ax-mp", ls, P("dmss", f=f"( LBeta C_ {XP} -> dom "
                                    f"LBeta C_ dom {XP} )")),
          P("dmxpss", f=f"dom {XP} C_ NN0"))
    r = P("sstri", P("ax-mp", ls, P("rnss", f=f"( LBeta C_ {XP} -> ran "
                                    f"LBeta C_ ran {XP} )")),
          P("rnxpss", f=f"ran {XP} C_ NN0"))
    u = P("unssi", d, r)
    i1 = P("sstri", P("idssxp", f=f"( _I |` {FLD} ) C_ ( {FLD} X. {FLD} )"),
           P("mp2an", u, u, P("xpss12", f=f"( ( {FLD} C_ NN0 /\\ {FLD} C_ "
                                       f"NN0 ) -> ( {FLD} X. {FLD} ) C_ "
                                       f"{XP} )")))
    t = P("xptrrel", f=f"( {XP} o. {XP} ) C_ {XP}")
    cj = P("3pm3.2i", i1, ls, t)
    body = f"( ( _I |` {FLD} ) C_ z /\\ LBeta C_ z /\\ ( z o. z ) C_ z )"
    ab = f"{{ z | {body} }}"
    ex = P("xpex", P("nn0ex"), P("nn0ex"))
    el = P("elab", ex, eqhyp(P, "z", XP, body))
    m = P("mpbir", cj, el)
    i = P("ax-mp", m, P("intss1", f=f"( {XP} e. {ab} -> |^| {ab} C_ {XP} )"))
    rv = P("pm3.2i", P("lbetaex"), P("lbetarel"))
    e = P("ax-mp", rv, P("rtrclfv", f=f"( {RX} -> {RS} = |^| {ab} )"))
    P("eqsstri", e, i)
    thm("lbetasss", "Beta reduction in several steps relates terms only.",
        f"|- {RS} C_ {XP}", P, infra=False)


def lbetascl():
    for i, (lab, which) in enumerate((("lbetascl1", "A"),
                                      ("lbetascl2", "B"))):
        P = Pf()
        s = P("ssbri", P("lbetasss"), f=f"( A {RS} B -> A {XP} B )")
        b = P("sylib", s, P("brxp", f=f"( A {XP} B <-> ( A e. NN0 /\\ "
                            "B e. NN0 ) )"))
        P("simprd" if i else "simpld", b)
        side = "left" if i == 0 else "right"
        thm(lab, f"The {side} side of a beta reduction in several steps is "
            "a term.", f"|- ( A {RS} B -> {which} e. NN0 )", P, infra=False)


lbetafld()
lbetasrefl()
lbetasstep()
lbetastr()
lbetasss()
lbetascl()


def regab(P, c):
    """Registers ` A e. NN0 ` and ` B e. NN0 ` from ` A RS B ` in ` c ` ."""
    h = c.h(f"A {RS} B")
    c.reg("A", P("syl", h, P("lbetascl1", f=f"( A {RS} B -> A e. NN0 )")))
    c.reg("B", P("syl", h, P("lbetascl2", f=f"( A {RS} B -> B e. NN0 )")))


def liftrs(P, K, f, stepfn, many=False):
    """From ` A RS B ` in ` K ` proves ` ( K -> f(A) RS f(B) ) ` by
    ~ rtrclind , where ` stepfn ` proves ` f(j) LBeta f(x) ` (or ` RS `
    when ` many ` ) from ` j LBeta x ` ."""
    c = Ctx(P, K)
    regab(P, c)
    fA = f("A")
    ph = f"{fA} {RS} {f('i')}"
    ps, th = subst(ph, "i", "x"), subst(ph, "i", "j")
    h1 = P.a1(K, "lbetarel")
    h4 = eqhyp(P, "i", "A", ph)
    h5 = eqhyp(P, "i", "x", ph)
    h6 = eqhyp(P, "i", "j", ph)
    h7 = eqhyp(P, "x", "B", ps)
    h8 = P.app("lbetasrefl", c.nn(fA))
    K2 = f"( ( {K} /\\ j LBeta x ) /\\ {th} )"
    d = Ctx(P, K2)
    regab(P, d)
    hjx = d.h("j LBeta x")
    d.reg("j", P("syl", hjx, P("lbetacl1", f="( j LBeta x -> j e. NN0 )")))
    d.reg("x", P("syl", hjx, P("lbetacl2", f="( j LBeta x -> x e. NN0 )")))
    st = stepfn(d, hjx)
    if many:
        s = P.app("lbetastr", d.h(th), st)
    else:
        s = P.app("rtrclstepr", rx(P, K2), d.h(th), st)
    h9 = P("ex", P("ex", s))
    r = P("rtrclind", h1, c.nn("A"), c.nn("B"), h4, h5, h6, h7, h8, h9)
    return P("mpd", c.h(f"A {RS} B"), r)


def dvi(*cl):
    return ["$d i j x $."] + [f"$d i j x {v} $." for v in cl]


def lbetasabs():
    P = Pf()
    K = f"A {RS} B"
    liftrs(P, K, lambda t: f"( LAbs ` {t} )",
           lambda d, h: P.app("lbetaabs", d.nn("j"), d.nn("x"), h))
    thm("lbetasabs", "Beta reduction in several steps is closed under "
        "abstraction.  Proved by induction with ~ rtrclind from "
        "~ lbetaabs .", f"|- ( {K} -> ( LAbs ` A ) {RS} ( LAbs ` B ) )",
        P, infra=False, dv=dvi("A", "B"))


def lbetasappn(label, left):
    P = Pf()
    K = f"( A {RS} B /\\ C e. NN0 )"
    if left:
        def f(t):
            return f"( {t} LApp C )"
        ref = "lbetaapp1"
        side = "left"
    else:
        def f(t):
            return f"( C LApp {t} )"
        ref = "lbetaapp2"
        side = "right"
    liftrs(P, K, f, lambda d, h: P.app(ref, d.nn("j"), d.nn("x"), h,
                                       d.nn("C")))
    thm(label, "Beta reduction in several steps is closed under "
        f"application on the {side}.  Proved by induction with ~ rtrclind "
        f"from ~ {ref} .", f"|- ( {K} -> {f('A')} {RS} {f('B')} )", P,
        infra=False, dv=dvi("A", "B", "C"))


def lbetasapp():
    P = Pf()
    K = f"( A {RS} B /\\ C {RS} D )"
    c = Ctx(P, K)
    h1, h2 = c.h(f"A {RS} B"), c.h(f"C {RS} D")
    cn = P("syl", h2, P("lbetascl1", f=f"( C {RS} D -> C e. NN0 )"))
    bn = P("syl", h1, P("lbetascl2", f=f"( A {RS} B -> B e. NN0 )"))
    s1 = P.app("lbetasapp1", h1, cn)
    s2 = P.app("lbetasapp2", h2, bn)
    P.app("lbetastr", s1, s2)
    thm("lbetasapp", "Beta reduction in several steps is closed under "
        "application.", f"|- ( {K} -> ( A LApp C ) {RS} ( B LApp D ) )", P,
        infra=False)


def lbetasbeta():
    P = Pf()
    K = "( A e. NN0 /\\ B e. NN0 )"
    s = P("lbetabeta", f=f"( {K} -> ( ( LAbs ` A ) LApp B ) LBeta "
          "( 0 ( LSub ` A ) B ) )")
    P.app("lbetasstep", s)
    thm("lbetasbeta", "Beta rule for reduction in several steps.",
        f"|- ( {K} -> ( ( LAbs ` A ) LApp B ) {RS} ( 0 ( LSub ` A ) B ) )",
        P, infra=False)


lbetasabs()
lbetasappn("lbetasapp1", True)
lbetasappn("lbetasapp2", False)
lbetasapp()
lbetasbeta()


# Beta is preserved by lifting and substitution.

def LL(t, c):
    return f"( ( LLift ` {t} ) ` {c} )"


def LS(k, t, u):
    return f"( {k} ( LSub ` {t} ) {u} )"


def KINDS():
    return ("beta", "abs", "app1", "app2")


def lbetalift():
    P = Pf()
    E = "( ( LLift ` x ) ` k ) LBeta ( ( LLift ` y ) ` k )"
    phi = f"A. k e. NN0 {E}"
    R = Rule(P, phi)
    out = []
    for kind in KINDS():
        c, base = R.ctx(kind, "r e. NN0", ih=True)
        r1 = "( r + 1 )"
        if kind == "beta":
            X, Y = "( ( LAbs ` p ) LApp q )", "( 0 ( LSub ` p ) q )"
            Pp, Qq = LL("p", r1), LL("q", "r")
            b = P.app("lbetabeta", c.nn(Pp), c.nn(Qq))
            ex = c.calc(LL(X, "r"), [
                P.app("lliftapp", c.nn("( LAbs ` p )"), c.nn("q"), c.nn("r")),
                P.app("lliftabs", c.nn("p"), c.nn("r"))])
            ey = P.app("lliftsub", c.nn("p"), c.nn("q"), c.nn("r"),
                       c.nn("0"), P("nn0ge0d", c.nn("r")))
            s = P.rwr(b, f"{LL(X, 'r')} LBeta {LL(Y, 'r')}", [ex, ey])
        else:
            ih = c.h(R.f[1])
            if kind == "abs":
                i1 = spec(P, ih, [(r1, c.nn(r1))])
                b = P.app("lbetaabs", c.nn(LL("p", r1)), c.nn(LL("q", r1)),
                          i1)
                X, Y = "( LAbs ` p )", "( LAbs ` q )"
                eqs = [P.app("lliftabs", c.nn(v), c.nn("r")) for v in "pq"]
            else:
                i1 = spec(P, ih, [("r", c.nn("r"))])
                ref = "lbetaapp1" if kind == "app1" else "lbetaapp2"
                b = P.app(ref, c.nn(LL("p", "r")), c.nn(LL("q", "r")), i1,
                          c.nn(LL("w", "r")))
                if kind == "app1":
                    X, Y = "( p LApp w )", "( q LApp w )"
                    args = [("p", "w"), ("q", "w")]
                else:
                    X, Y = "( w LApp p )", "( w LApp q )"
                    args = [("w", "p"), ("w", "q")]
                eqs = [P.app("lliftapp", c.nn(u), c.nn(v), c.nn("r"))
                       for u, v in args]
            s = P.rwr(b, f"{LL(X, 'r')} LBeta {LL(Y, 'r')}", eqs)
        out.append(renam(P, P("ralrimiva", s), ["r"], ["k"]))
    ind = R.run("A", "B", *out)
    K = "( A LBeta B /\\ I e. NN0 )"
    c = Ctx(P, K)
    r = P("syl", c.h("A LBeta B"), ind)
    spec(P, r, [("I", c.nn("I"))])
    thm("lbetalift", "One step beta reduction is preserved by lifting.  "
        "This is the theorem lift__preserves__beta of Nipkow's Isabelle "
        "theory Lambda.  Proved by rule induction with ~ lbetaind .",
        f"|- ( {K} -> {LL('A', 'I')} LBeta {LL('B', 'I')} )", P,
        infra=False, dv=dvl("A", "B", "I"))


def lbetasub():
    P = Pf()
    E = "( k ( LSub ` x ) u ) LBeta ( k ( LSub ` y ) u )"
    phi = f"A. k e. NN0 A. u e. NN0 {E}"
    R = Rule(P, phi)
    out = []
    for kind in KINDS():
        c, base = R.ctx(kind, "( i e. NN0 /\\ j e. NN0 )", ih=True)
        i1 = "( i + 1 )"
        L0 = LL("j", "0")
        if kind == "beta":
            X, Y = "( ( LAbs ` p ) LApp q )", "( 0 ( LSub ` p ) q )"
            Pp, Qq = LS(i1, "p", L0), LS("i", "q", "j")
            b = P.app("lbetabeta", c.nn(Pp), c.nn(Qq))
            ex = c.calc(LS("i", X, "j"), [
                P.app("lsubapp", c.nn("( LAbs ` p )"), c.nn("q"), c.nn("i"),
                      c.nn("j")),
                P.app("lsubabs", c.nn("p"), c.nn("i"), c.nn("j"))])
            ey = P("eqcomd", P.app("lsubsub", c.nn("p"), c.nn("q"),
                                   c.nn("j"), c.nn("0"), c.nn("i"),
                                   P("nn0ge0d", c.nn("i"))))
            s = P.rwr(b, f"{LS('i', X, 'j')} LBeta {LS('i', Y, 'j')}",
                      [ex, ey])
        else:
            ih = c.h(R.f[1])
            if kind == "abs":
                h = spec(P, ih, [(i1, c.nn(i1)), (L0, c.nn(L0))])
                b = P.app("lbetaabs", c.nn(LS(i1, "p", L0)),
                          c.nn(LS(i1, "q", L0)), h)
                X, Y = "( LAbs ` p )", "( LAbs ` q )"
                eqs = [P.app("lsubabs", c.nn(v), c.nn("i"), c.nn("j"))
                       for v in "pq"]
            else:
                h = spec(P, ih, [("i", c.nn("i")), ("j", c.nn("j"))])
                ref = "lbetaapp1" if kind == "app1" else "lbetaapp2"
                b = P.app(ref, c.nn(LS("i", "p", "j")),
                          c.nn(LS("i", "q", "j")), h,
                          c.nn(LS("i", "w", "j")))
                if kind == "app1":
                    X, Y = "( p LApp w )", "( q LApp w )"
                    args = [("p", "w"), ("q", "w")]
                else:
                    X, Y = "( w LApp p )", "( w LApp q )"
                    args = [("w", "p"), ("w", "q")]
                eqs = [P.app("lsubapp", c.nn(u), c.nn(v), c.nn("i"),
                             c.nn("j")) for u, v in args]
            s = P.rwr(b, f"{LS('i', X, 'j')} LBeta {LS('i', Y, 'j')}", eqs)
        out.append(renam(P, P("ralrimivva", s), ["i", "j"], ["k", "u"]))
    ind = R.run("A", "B", *out)
    K = "( A LBeta B /\\ ( I e. NN0 /\\ T e. NN0 ) )"
    c = Ctx(P, K)
    r = P("syl", c.h("A LBeta B"), ind)
    spec(P, r, [("I", c.nn("I")), ("T", c.nn("T"))])
    thm("lbetasub", "One step beta reduction is preserved by substitution "
        "into both sides.  This is the theorem subst__preserves__beta of "
        "Nipkow's Isabelle theory Lambda.  Proved by rule induction with "
        "~ lbetaind , using the substitution lemma ~ lsubsub .",
        f"|- ( {K} -> {LS('I', 'A', 'T')} LBeta {LS('I', 'B', 'T')} )", P,
        infra=False, dv=dvl("A", "B", "I", "T", more="i j u"))


lbetalift()
lbetasub()


def lbetasub2():
    P = Pf()
    E = f"( k ( LSub ` x ) r ) {RS} ( k ( LSub ` x ) s )"
    I = Ind(E, "r LBeta s", ["r", "s", "k"], ["c", "d", "i"])

    def var(c):
        lhs = LS("k", "( LVar ` n )", "r")
        rhs = LS("k", "( LVar ` n )", "s")

        def same(d):
            eq = d.h("n = k")
            st = P.app("lbetasstep", d.h("r LBeta s"))
            el = d.calc(lhs, [eq, P.app("lsubvareq", d.nn("k"), d.nn("r"))])
            er = d.calc(rhs, [eq, P.app("lsubvareq", d.nn("k"), d.nn("s"))])
            return P.rwr(st, f"{lhs} {RS} {rhs}", [el, er])

        def other(d):
            rf = P.app("lbetasrefl", d.nn(lhs))
            ne = d.h("-. n = k")
            L = "( LVar ` ( n - 1 ) )"
            fr = P("iffalsed", ne, f=f"( {d.K} -> if ( n = k , r , {L} ) = "
                   f"{L} )")
            fs = P("iffalsed", ne, f=f"( {d.K} -> if ( n = k , s , {L} ) = "
                   f"{L} )")
            e = d.same(lhs, [P.app("lsubvar", d.nn("n"), d.nn("k"),
                                   d.nn("r")), fr],
                       rhs, [P.app("lsubvar", d.nn("n"), d.nn("k"),
                                   d.nn("s")), fs])
            return P("breqtrd", rf, e)
        return c.split("n = k", same, other)

    def app(c, ih):
        h = c.h("c LBeta d")
        a1 = ih("a", ["c", "d", "i"], h)
        b1 = ih("b", ["c", "d", "i"], h)
        st = P.app("lbetasapp", a1, b1)
        eqs = [P.app("lsubapp", c.nn("a"), c.nn("b"), c.nn("i"), c.nn(v))
               for v in "cd"]
        X = "( a LApp b )"
        return P.rwr(st, f"{LS('i', X, 'c')} {RS} {LS('i', X, 'd')}", eqs)

    def abs_(c, ih):
        h = P.app("lbetalift", c.h("c LBeta d"), c.nn("0"))
        a1 = ih("a", [LL("c", "0"), LL("d", "0"), "( i + 1 )"], h)
        st = P.app("lbetasabs", a1)
        eqs = [P.app("lsubabs", c.nn("a"), c.nn("i"), c.nn(v))
               for v in "cd"]
        X = "( LAbs ` a )"
        return P.rwr(st, f"{LS('i', X, 'c')} {RS} {LS('i', X, 'd')}", eqs)
    ind = I.run(P, "T", var, app, abs_)
    K = "( A LBeta B /\\ ( I e. NN0 /\\ T e. NN0 ) )"
    c = Ctx(P, K)
    hb = c.h("A LBeta B")
    c.reg("A", P("syl", hb, P("lbetacl1", f="( A LBeta B -> A e. NN0 )")))
    c.reg("B", P("syl", hb, P("lbetacl2", f="( A LBeta B -> B e. NN0 )")))
    cur = P("syl", c.nn("T"), ind)
    for v in ("A", "B", "I"):
        cur = spec(P, cur, [(v, c.nn(v))])
    P("mpd", hb, cur)
    thm("lbetasub2", "Substituting terms related by one step beta "
        "reduction into the same term gives terms related by beta reduction "
        "in several steps.  This is the theorem subst__preserves__beta2 of "
        "Nipkow's Isabelle theory Lambda.  Proved by induction on the term "
        "with ~ ltermind .",
        f"|- ( {K} -> {LS('I', 'T', 'A')} {RS} {LS('I', 'T', 'B')} )", P,
        infra=False, dv=["$d a b c d i k n r s x $."] +
        [f"$d a b c d i k n r s x {v} $." for v in "ABIT"])


def lbetasmany():
    P = Pf()
    K = f"( A {RS} B /\\ I e. NN0 )"
    liftrs(P, K, lambda t: LL(t, "I"),
           lambda d, h: P.app("lbetalift", h, d.nn("I")))
    thm("lbetaslift", "Beta reduction in several steps is preserved by "
        "lifting.  Proved by induction with ~ rtrclind from ~ lbetalift .",
        f"|- ( {K} -> {LL('A', 'I')} {RS} {LL('B', 'I')} )", P,
        infra=False, dv=dvi("A", "B", "I"))
    K = f"( A {RS} B /\\ ( I e. NN0 /\\ T e. NN0 ) )"
    P = Pf()
    liftrs(P, K, lambda t: LS("I", t, "T"),
           lambda d, h: P.app("lbetasub", h, d.nn("I"), d.nn("T")))
    thm("lbetassub", "Beta reduction in several steps is preserved by "
        "substitution into both sides.  Proved by induction with "
        "~ rtrclind from ~ lbetasub .",
        f"|- ( {K} -> {LS('I', 'A', 'T')} {RS} {LS('I', 'B', 'T')} )", P,
        infra=False, dv=dvi("A", "B", "I", "T"))
    P = Pf()
    liftrs(P, K, lambda t: LS("I", "T", t),
           lambda d, h: P.app("lbetasub2", h, d.nn("I"), d.nn("T")),
           many=True)
    thm("lbetassub2", "Substituting terms related by beta reduction in "
        "several steps into the same term gives terms related by beta "
        "reduction in several steps.  Proved by induction with ~ rtrclind "
        "from ~ lbetasub2 .",
        f"|- ( {K} -> {LS('I', 'T', 'A')} {RS} {LS('I', 'T', 'B')} )", P,
        infra=False, dv=dvi("A", "B", "I", "T"))


lbetasub2()
lbetasmany()


# Normal forms and inversion for several steps.

def lbetasvar():
    P = Pf()
    K = f"( N e. NN0 /\\ ( LVar ` N ) {RS} B )"
    V = "( LVar ` N )"
    nb = P("lbetavar", f=f"( N e. NN0 -> -. {V} LBeta y )")
    ne = P("nexdv", nb, f=f"( N e. NN0 -> -. E. y {V} LBeta y )")
    ed = P("eldm", P("fvex", f=f"{V} e. _V"),
           f=f"( {V} e. dom LBeta <-> E. y {V} LBeta y )")
    nd = P("syl", P.hyp(K, "N e. NN0"), P("sylnibr", ne, ed))
    e = P.app("rtrclndm", rx(P, K), P.hyp(K, f"{V} {RS} B"), nd)
    P("eqcomd", e)
    thm("lbetasvar", "A variable reduces in several steps only to itself.  "
        "It is not in the domain of ~ df-lbeta by ~ lbetavar , so "
        "~ rtrclndm applies.", f"|- ( {K} -> B = {V} )", P, infra=False,
        dv=["$d y N $.", "$d y B $."])


def sinv(label, text, K, g, stepfn):
    """Inversion along ` ( g(A) RS B ) ` by ~ rtrclind :  every reduct is
    ` g(b) ` with ` A RS b ` .  ` stepfn(d, hgx) ` proves, under ` d ` that
    contains ` A RS f ` and ` g(f) LBeta x ` as the step ` hgx ` , the
    formula ` E. b e. NN0 ( A RS b /\\ x = g(b) ) ` ."""
    P = Pf()
    c = Ctx(P, K)
    G = g("A")

    def ph(i, v="b"):
        return f"E. {v} e. NN0 ( A {RS} {v} /\\ {i} = {g(v)} )"
    h1 = P.a1(K, "lbetarel")
    hs = c.h(f"{G} {RS} B")
    hB = P("syl", hs, P("lbetascl2", f=f"( {G} {RS} B -> B e. NN0 )"))
    h4 = eqhyp(P, "i", G, ph("i"))
    h5 = eqhyp(P, "i", "x", ph("i"))
    h6 = eqhyp(P, "i", "j", ph("i"))
    h7 = eqhyp(P, "x", "B", ph("x"))
    body = f"( A {RS} b /\\ {G} = {g('b')} )"
    bs = P("jca", P.app("lbetasrefl", c.nn("A")),
           P("eqidd", f=f"( {K} -> {G} = {G} )"))
    h8 = exi(P, K, "b", "NN0", "A", body, c.nn("A"), bs)
    # The step.
    K2 = f"( ( {K} /\\ j LBeta x ) /\\ f e. NN0 )"
    K3 = f"( {K2} /\\ ( A {RS} f /\\ j = {g('f')} ) )"
    d = Ctx(P, K3)
    d.reg("f", d.h("f e. NN0"))
    hgx = P("eqbrtrrd", d.h(f"j = {g('f')}"), d.h("j LBeta x"))
    s = stepfn(P, d, hgx, ph)
    s = P("rexlimdva", P("ex", s))
    cb = P("cbvrexvw", eqhyp(P, "b", "f", f"( A {RS} b /\\ j = {g('b')} )"),
           f=f"( {ph('j')} <-> {ph('j', 'f')} )")
    h9 = P("ex", P("biimtrid", cb, s))
    r = P("rtrclind", h1, c.nn(G), hB, h4, h5, h6, h7, h8, h9)
    P("mpd", hs, r)
    thm(label, text, f"|- ( {K} -> {ph('B')} )", P, infra=False,
        dv=["$d b c d f i j x $."] +
        [f"$d b c d f i j x {v} $." for v in ("A", "B", "N")
         if v in K])


def witness(P, d, g, ph, v, hAf, hstep, heq):
    """Under a context with ` A RS f ` , ` f LBeta v ` and
    ` x = g(v) ` proves ` ph(x) ` ."""
    Av = P.app("rtrclstepr", rx(P, d.K), hAf, hstep)
    bs = P("jca", Av, heq)
    return exi(P, d.K, "b", "NN0", v, f"( A {RS} b /\\ x = {g('b')} )",
               d.nn(v), bs)


def lbetasabsinv():
    K = f"( A e. NN0 /\\ ( LAbs ` A ) {RS} B )"

    def g(t):
        return f"( LAbs ` {t} )"

    def step(P, d, hgx, ph):
        inv = P.app("lbetaabsinv", d.nn("f"), hgx,
                    f="E. c e. NN0 ( f LBeta c /\\ x = ( LAbs ` c ) )")
        K4 = f"( ( {d.K} /\\ c e. NN0 ) /\\ ( f LBeta c /\\ x = "
        K4 += "( LAbs ` c ) ) )"
        e = Ctx(P, K4)
        w = witness(P, e, g, ph, "c", e.h(f"A {RS} f"), e.h("f LBeta c"),
                    e.h("x = ( LAbs ` c )"))
        return P("mpd", inv, P("rexlimdva", P("ex", w)))
    sinv("lbetasabsinv", "Inversion of beta reduction in several steps of "
         "an abstraction:  every reduct is an abstraction of a reduct of "
         "the body.  Proved by induction with ~ rtrclind from "
         "~ lbetaabsinv .", K, g, step)


def lbetasvarapp():
    K = (f"( ( N e. NN0 /\\ A e. NN0 ) /\\ ( ( LVar ` N ) LApp A ) {RS} "
         "B )")
    V = "( LVar ` N )"

    def g(t):
        return f"( {V} LApp {t} )"

    def step(P, d, hgx, ph):
        D1 = f"E. c e. NN0 ( {V} = ( LAbs ` c ) /\\ x = ( 0 ( LSub ` c ) f ) )"
        D2 = f"E. c e. NN0 ( {V} LBeta c /\\ x = ( c LApp f ) )"
        D3 = f"E. d e. NN0 ( f LBeta d /\\ x = ( {V} LApp d ) )"
        inv = P.app("lbetaappinv", d.nn(V), d.nn("f"), hgx,
                    f=f"( {D1} \\/ {D2} \\/ {D3} )")
        goal = ph("x")
        # A variable is not an abstraction.
        e = Ctx(P, f"( {d.K} /\\ c e. NN0 )")
        ne = neq(P, P.app("lvarneabs", e.nn("N"), e.nn("c")))
        X1 = "x = ( 0 ( LSub ` c ) f )"
        j1 = P("rexlimdva", P("adantrd", P("pm2.21d", ne, f=f"( {e.K} -> "
                                           f"( {V} = ( LAbs ` c ) -> "
                                           f"{goal} ) )"),
                              f=f"( {e.K} -> ( ( {V} = ( LAbs ` c ) /\\ "
                              f"{X1} ) -> {goal} ) )"))
        # A variable does not reduce.
        nb = P.app("lbetavar", e.nn("N"), f=f"-. {V} LBeta c")
        X2 = "x = ( c LApp f )"
        j2 = P("rexlimdva", P("adantrd", P("pm2.21d", nb, f=f"( {e.K} -> "
                                           f"( {V} LBeta c -> {goal} ) )"),
                              f=f"( {e.K} -> ( ( {V} LBeta c /\\ {X2} ) "
                              f"-> {goal} ) )"))
        # The argument reduces.
        K4 = (f"( ( {d.K} /\\ d e. NN0 ) /\\ ( f LBeta d /\\ x = "
              f"( {V} LApp d ) ) )")
        e = Ctx(P, K4)
        w = witness(P, e, g, ph, "d", e.h(f"A {RS} f"), e.h("f LBeta d"),
                    e.h(f"x = ( {V} LApp d )"))
        j3 = P("rexlimdva", P("ex", w))
        return P("mpd", inv, P("3jaod", j1, j2, j3))
    sinv("lbetasvarapp", "Inversion of beta reduction in several steps of "
         "a variable applied to a term:  every reduct is the variable "
         "applied to a reduct of the term.  Proved by induction with "
         "~ rtrclind from ~ lbetaappinv and ~ lbetavar .", K, g, step)


lbetasvar()
lbetasabsinv()
lbetasvarapp()
