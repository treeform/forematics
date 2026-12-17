"""Parallel beta reduction, complete development and the diamond property.

The proof engine is copied from ` agent_cterm.py ` : it unifies each step as
it is added, so that formulas are computed instead of written out.
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "df-lcd"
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


def thm(label, text, concl, P, dv=None, hyps=(), lean=None, infra=False):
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
            elif rd(F) == "LCd":
                s = P.app("lcdcl", self.nn(A))
            elif rd(F) == "|_" and t[1]["A"][0] == "co":
                s = P.app("nn0fl3cl", self.nn(rd(t[1]["A"][1]["A"])))
            elif F[0] == "cfv" and rd(F[1]["F"]) == "LLift":
                s = P.app("lliftcl", self.nn(rd(F[1]["A"])), self.nn(A))
        elif t[0] == "co":
            A, F, B = rd(t[1]["A"]), t[1]["F"], rd(t[1]["B"])
            if rd(F) == "+":
                s = P("nn0addcld", self.nn(A), self.nn(B))
            elif rd(F) == "x.":
                s = P("nn0mulcld", self.nn(A), self.nn(B))
            elif rd(F) == "NCPair":
                s = P.app("ncpaircl", self.nn(A), self.nn(B))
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



# Helpers copied from agent_cterm.py.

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


TERMS = ["( LVar ` n )", "a", "b", "( a LApp b )", "( LAbs ` a )"]


def tind(P, phi, T, var, app, abs_):
    """Applies ~ ltermind to ` phi ` (a formula in ` x ` )."""
    hs = [eqhyp(P, "x", v, phi) for v in TERMS + [T]]
    return P("ltermind", *hs, var, app, abs_)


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


XP = "( NN0 X. NN0 )"


def brx(P, s1, s2):
    """From ` ( C -> A e. NN0 ) ` and ` ( C -> B e. NN0 ) ` get
    ` ( C -> A ( NN0 X. NN0 ) B ) ` ."""
    A = rd(P.imp(s1)[1][1]["A"])
    B = rd(P.imp(s2)[1][1]["A"])
    b = P("brxp", f=f"( {A} {XP} {B} <-> ( {A} e. NN0 /\\ {B} e. NN0 ) )")
    return P("sylibr", P("jca", s1, s2), b)


def var(n):
    return f"( LVar ` {n} )"


def LL(t, c):
    return f"( ( LLift ` {t} ) ` {c} )"


def LS(k, t, u):
    return f"( {k} ( LSub ` {t} ) {u} )"


def lb(a):
    return f"( LAbs ` {a} )"


def ap(a, b):
    return f"( {a} LApp {b} )"


def sb(a, b):
    return LS("0", a, b)


# The closure condition of df-lpar.

def body(r, x="x", y="y", z="z", w="w"):
    return (f"( ( LVar ` {x} ) {r} ( LVar ` {x} ) /\\ "
            f"( {x} {r} {y} -> ( LAbs ` {x} ) {r} ( LAbs ` {y} ) ) /\\ "
            f"A. {z} e. NN0 A. {w} e. NN0 ( ( {x} {r} {y} /\\ {z} {r} {w} ) "
            f"-> ( ( {x} LApp {z} ) {r} ( {y} LApp {w} ) /\\ "
            f"( ( LAbs ` {x} ) LApp {z} ) {r} ( 0 ( LSub ` {y} ) {w} ) ) ) )")


def phi(r, x="x", y="y", z="z", w="w"):
    return f"A. {x} e. NN0 A. {y} e. NN0 {body(r, x, y, z, w)}"


ABST = f"{{ r | {phi('r')} }}"
DF = f"LPar = |^| {ABST}"
PHR = phi("r")


def brlpar():
    P = Pf()
    OP = "<. A , B >."
    b1 = P("df-br", f=f"( A LPar B <-> {OP} e. LPar )")
    d = P("df-lpar", f=DF)
    b2 = P("eleq2i", d, f=f"( {OP} e. LPar <-> {OP} e. |^| {ABST} )")
    b3 = P("bitri", b1, b2)
    ex = P("opex", f=f"{OP} e. _V")
    b4 = P("elintab", ex, f=f"( {OP} e. |^| {ABST} <-> "
           f"A. r ( {PHR} -> {OP} e. r ) )")
    b5 = P("bitri", b3, b4)
    c1 = P("df-br", f=f"( A r B <-> {OP} e. r )")
    c2 = P("imbi2i", c1, f=f"( ( {PHR} -> A r B ) <-> "
           f"( {PHR} -> {OP} e. r ) )")
    c3 = P("albii", c2, f=f"( A. r ( {PHR} -> A r B ) <-> "
           f"A. r ( {PHR} -> {OP} e. r ) )")
    P("bitr4i", b5, c3)
    thm("brlpar", "Two terms are related by parallel beta reduction "
        "exactly when every relation that satisfies the closure condition "
        "of ~ df-lpar relates them.",
        f"|- ( A LPar B <-> A. r ( {PHR} -> A r B ) )", P,
        dv=["$d r x y z w A $.", "$d r x y z w B $."])


def lparmin():
    P = Pf()
    h = P("id", f="( r = R -> r = R )")
    s = P.cong("r = R", PHR, [h])
    e = P("elabg", s, f=f"( R e. V -> ( R e. {ABST} <-> {phi('R')} ) )")
    f = P("biimpar", e)
    g = P("intss1", f=f"( R e. {ABST} -> |^| {ABST} C_ R )")
    hh = P("syl", f, g)
    d = P("df-lpar", f=DF)
    k = P("sseq1i", d, f=f"( LPar C_ R <-> |^| {ABST} C_ R )")
    P("sylibr", hh, k)
    thm("lparmin", "Parallel beta reduction is the smallest relation that "
        "satisfies the closure condition of ~ df-lpar :  it is contained "
        "in every set relation ` R ` with the closure properties.",
        f"|- ( ( R e. V /\\ {phi('R')} ) -> LPar C_ R )", P,
        dv=["$d r x y z w R $.", "$d r x y z w V $."])


def lparclose(P, K, X, Y, inner):
    """Proves ` ( K -> X LPar Y ) ` from ` inner(K2) ` proving
    ` ( K2 -> X r Y ) ` with ` K2 = ( K /\\ phi ) ` ."""
    K2 = f"( {K} /\\ {PHR} )"
    s = inner(K2)
    e = P("ex", s)
    a = P("alrimiv", e, f=f"( {K} -> A. r ( {PHR} -> {X} r {Y} ) )")
    b = P("brlpar", f=f"( {X} LPar {Y} <-> A. r ( {PHR} -> {X} r {Y} ) )")
    return P("sylibr", a, b)


def relr(P, K2, s):
    """From ` ( K2 -> A LPar B ) ` get ` ( K2 -> A r B ) ` ."""
    A, _, B = rel(P, s)
    b = P("brlpar", f=f"( {A} LPar {B} <-> A. r ( {PHR} -> {A} r {B} ) )")
    a = P("sylib", s, b)
    sp = P("sp", f=f"( A. r ( {PHR} -> {A} r {B} ) -> "
           f"( {PHR} -> {A} r {B} ) )")
    c = P("syl", a, sp)
    return P("mpd", P.hyp(K2, PHR), c)


RDV = ["$d r x y z w A $.", "$d r x y z w B $.", "$d r x y z w C $.",
       "$d r x y z w D $."]
P3 = "( A e. NN0 /\\ B e. NN0 /\\ A LPar B )"
P3C = "( C e. NN0 /\\ D e. NN0 /\\ C LPar D )"
P6 = f"( {P3} /\\ {P3C} )"


def lparvar():
    P = Pf()
    K = "N e. NN0"

    def inner(K2):
        hn = P.hyp(K2, "N e. NN0")
        b = spec(P, P.hyp(K2, PHR), [("N", hn), ("N", hn)])
        return P("simp1d", b)
    lparclose(P, K, var("N"), var("N"), inner)
    thm("lparvar", "Parallel beta reduction relates every variable to "
        "itself.", f"|- ( N e. NN0 -> {var('N')} LPar {var('N')} )", P,
        dv=["$d r x y z w N $."])


def lparabs():
    P = Pf()

    def inner(K2):
        ha = P.hyp(K2, "A e. NN0")
        hb = P.hyp(K2, "B e. NN0")
        b = spec(P, P.hyp(K2, PHR), [("A", ha), ("B", hb)])
        i = P("simp2d", b)
        r = relr(P, K2, P.hyp(K2, "A LPar B"))
        return P("mpd", r, i)
    lparclose(P, P3, lb("A"), lb("B"), inner)
    thm("lparabs", "Parallel beta reduction is closed under abstraction.",
        f"|- ( {P3} -> {lb('A')} LPar {lb('B')} )", P, dv=RDV[:2])


def lparapps(label, which):
    P = Pf()
    if which == 0:
        X, Y = ap("A", "C"), ap("B", "D")
    else:
        X, Y = ap(lb("A"), "C"), sb("B", "D")

    def inner(K2):
        ha, hb, hc, hd = (P.hyp(K2, f"{v} e. NN0") for v in "ABCD")
        b = spec(P, P.hyp(K2, PHR), [("A", ha), ("B", hb)])
        t = P("simp3d", b)
        t2 = spec(P, t, [("C", hc), ("D", hd)])
        j = P("jca", relr(P, K2, P.hyp(K2, "A LPar B")),
              relr(P, K2, P.hyp(K2, "C LPar D")))
        m = P("mpd", j, t2)
        return P("simprd" if which else "simpld", m)
    lparclose(P, P6, X, Y, inner)
    if which == 0:
        text = ("Parallel beta reduction is closed under application:  "
                "both parts of an application may be reduced at once.")
    else:
        text = ("Beta rule of parallel reduction:  an applied abstraction "
                "reduces to the reduct of the body with the reduct of the "
                "argument substituted for index zero.")
    thm(label, text, f"|- ( {P6} -> {X} LPar {Y} )", P, dv=RDV)


def lparss():
    P = Pf()
    K = "( x e. NN0 /\\ y e. NN0 )"
    hx = P.hyp(K, "x e. NN0")
    hy = P.hyp(K, "y e. NN0")
    vx = P.app("lvarcl", hx)
    c1 = brx(P, vx, vx)
    ax = P.app("labscl", hx)
    ay = P.app("labscl", hy)
    c2 = P("a1d", brx(P, ax, ay), f=f"( {K} -> ( x {XP} y -> "
           f"( LAbs ` x ) {XP} ( LAbs ` y ) ) )")
    K3 = f"( {K} /\\ ( z e. NN0 /\\ w e. NN0 ) )"
    hx3 = P.hyp(K3, "x e. NN0")
    hy3 = P.hyp(K3, "y e. NN0")
    hz3 = P.hyp(K3, "z e. NN0")
    hw3 = P.hyp(K3, "w e. NN0")
    d1 = brx(P, P.app("lappcl2", hx3, hz3), P.app("lappcl2", hy3, hw3))
    d2 = brx(P, P.app("lappcl2", P.app("labscl", hx3), hz3),
             P.app("lsubcl", hy3, P.a1(K3, "0nn0"), hw3))
    jd = P("jca", d1, d2)
    a = P("a1d", jd, f=f"( {K3} -> ( ( x {XP} y /\\ z {XP} w ) -> "
          f"{P.cons(jd)} ) )")
    al = P("ralrimivva", a)
    g = P("rgen2", P("3jca", c1, c2, al))
    ex = P("xpex", P("nn0ex"), P("nn0ex"))
    h = P.cong(f"r = {XP}", PHR, [P("id", f=f"( r = {XP} -> r = {XP} )")])
    el = P("elab", ex, h)
    m = P("mpbir", g, el)
    i = P("ax-mp", m, P("intss1", f=f"( {XP} e. {ABST} -> "
                        f"|^| {ABST} C_ {XP} )"))
    d = P("df-lpar", f=DF)
    P("eqsstri", d, i)
    thm("lparss", "Parallel beta reduction relates terms only:  the "
        "relation ` ( NN0 X. NN0 ) ` satisfies the closure condition of "
        "~ df-lpar , so it contains ` LPar ` .", f"|- LPar C_ {XP}", P,
        dv=["$d r x y z w $."])


def lparrest():
    P = Pf()
    ls = P("lparss")
    r = P("relss", f=f"( LPar C_ {XP} -> ( Rel {XP} -> Rel LPar ) )")
    P("mp2", ls, P("relxp", f=f"Rel {XP}"), r)
    thm("lparrel", "Parallel beta reduction is a relation.",
        "|- Rel LPar", P)
    P = Pf()
    P("ssexi", P("xpex", P("nn0ex"), P("nn0ex")), P("lparss"))
    thm("lparex", "Parallel beta reduction is a set.", "|- LPar e. _V", P)
    for i, (lab, which) in enumerate((("lparcl1", "A"),
                                      ("lparcl2", "B"))):
        P = Pf()
        s = P("ssbri", P("lparss"), f=f"( A LPar B -> A {XP} B )")
        b = P("sylib", s, P("brxp", f=f"( A {XP} B <-> ( A e. NN0 /\\ "
                            "B e. NN0 ) )"))
        P("simprd" if i else "simpld", b)
        side = "left" if i == 0 else "right"
        thm(lab, f"The {side} side of a parallel beta reduction is a term.",
            f"|- ( A LPar B -> {which} e. NN0 )", P)


def lparrules2():
    P = Pf()
    K = "A LPar B"
    s = P("id", f=f"( {K} -> {K} )")
    P.app("lparabs", P.app("lparcl1", s), P.app("lparcl2", s), s)
    thm("lparabs2", "Parallel beta reduction is closed under abstraction.  "
        "Version of ~ lparabs without the redundant antecedents.",
        f"|- ( A LPar B -> {lb('A')} LPar {lb('B')} )", P)
    K = "( A LPar B /\\ C LPar D )"
    for lab, lem, X, Y, what in (
            ("lparapp2", "lparapp", ap("A", "C"), ap("B", "D"),
             "Parallel beta reduction is closed under application."),
            ("lparbeta2", "lparbeta", ap(lb("A"), "C"), sb("B", "D"),
             "Beta rule of parallel reduction.")):
        P = Pf()
        h1 = P.hyp(K, "A LPar B")
        h2 = P.hyp(K, "C LPar D")
        P.app(lem, P.app("lparcl1", h1), P.app("lparcl2", h1), h1,
              P.app("lparcl1", h2), P.app("lparcl2", h2), h2)
        thm(lab, f"{what}  Version of ~ {lem} without the redundant "
            "antecedents.", f"|- ( {K} -> {X} LPar {Y} )", P)


brlpar()
lparmin()
lparvar()
lparabs()
lparapps("lparapp", 0)
lparapps("lparbeta", 1)
lparss()
lparrest()
lparrules2()


# Rule induction.

def lparind():
    O = "{ <. x , y >. | ph }"
    S = f"( LPar i^i {O} )"
    K9 = "( ( a e. NN0 /\\ b e. NN0 ) /\\ ( a LPar b /\\ ch ) )"
    K10 = ("( ( ( a e. NN0 /\\ b e. NN0 ) /\\ ( c e. NN0 /\\ d e. NN0 ) ) "
           "/\\ ( ( a LPar b /\\ ch ) /\\ ( c LPar d /\\ th ) ) )")
    H = [
        ("1", "|- ( ( x = ( LVar ` a ) /\\ y = ( LVar ` a ) ) -> "
         "( ph <-> ps ) )"),
        ("2", "|- ( ( x = a /\\ y = b ) -> ( ph <-> ch ) )"),
        ("3", "|- ( ( x = c /\\ y = d ) -> ( ph <-> th ) )"),
        ("4", "|- ( ( x = ( LAbs ` a ) /\\ y = ( LAbs ` b ) ) -> "
         "( ph <-> ta ) )"),
        ("5", "|- ( ( x = ( a LApp c ) /\\ y = ( b LApp d ) ) -> "
         "( ph <-> et ) )"),
        ("6", "|- ( ( x = ( ( LAbs ` a ) LApp c ) /\\ "
         "y = ( 0 ( LSub ` b ) d ) ) -> ( ph <-> ze ) )"),
        ("7", "|- ( ( x = A /\\ y = B ) -> ( ph <-> si ) )"),
        ("8", "|- ( a e. NN0 -> ps )"),
        ("9", f"|- ( {K9} -> ta )"),
        ("10", f"|- ( {K10} -> et )"),
        ("11", f"|- ( {K10} -> ze )"),
    ]
    P = Pf(H)
    eqo = P("eqid", f=f"{O} = {O}")
    WF = {"1": "ps", "2": "ch", "3": "th", "4": "ta", "5": "et", "6": "ze",
          "7": "si"}

    def bro(hx, hy, h):
        """( K -> ( X O Y <-> wff ) ) ."""
        X = rd(P.imp(hx)[1][1]["A"])
        Y = rd(P.imp(hy)[1][1]["A"])
        bo = P("brabga", h, eqo, f=f"( ( {X} e. NN0 /\\ {Y} e. NN0 ) -> "
               f"( {X} {O} {Y} <-> {WF[h]} ) )")
        return P("syl2anc", hx, hy, bo), X, Y

    def make(hx, hy, h, l, w):
        """From ` X LPar Y ` and the wff get ` X S Y ` ."""
        o, X, Y = bro(hx, hy, h)
        o2 = P("mpbird", w, o)
        bi = P("brin", f=f"( {X} {S} {Y} <-> ( {X} LPar {Y} /\\ "
               f"{X} {O} {Y} ) )")
        return P("sylibr", P("jca", l, o2), bi)

    def take(s, hx, hy, h):
        """From ` X S Y ` get ` X LPar Y ` and the wff."""
        o, X, Y = bro(hx, hy, h)
        bi = P("brin", f=f"( {X} {S} {Y} <-> ( {X} LPar {Y} /\\ "
               f"{X} {O} {Y} ) )")
        b = P("sylib", s, bi)
        return P("simpld", b), P("mpbid", P("simprd", b), o)

    # Variables.
    c = Ctx(P, "a e. NN0")
    hv = c.nn(var("a"))
    v = make(hv, hv, "1", P.app("lparvar", c.h("a e. NN0")), "8")
    K0 = "( a e. NN0 /\\ b e. NN0 )"
    v = P("adantr", v, f=f"( {K0} -> {var('a')} {S} {var('a')} )")
    # Abstractions.
    K = f"( {K0} /\\ a {S} b )"
    c = Ctx(P, K)
    ha, hb = c.nn("a"), c.nn("b")
    l, w = take(c.h(f"a {S} b"), ha, hb, "2")
    t = P("syl", P("jca", c.h(K0), P("jca", l, w)), "9")
    la = P.app("lparabs", ha, hb, l)
    ab = P("ex", make(c.nn(lb("a")), c.nn(lb("b")), "4", la, t))
    # Applications.
    K1 = "( ( a e. NN0 /\\ b e. NN0 ) /\\ ( c e. NN0 /\\ d e. NN0 ) )"
    K = f"( {K1} /\\ ( a {S} b /\\ c {S} d ) )"
    c = Ctx(P, K)
    ha, hb, hc, hd = (c.nn(x) for x in "abcd")
    l1, w1 = take(c.h(f"a {S} b"), ha, hb, "2")
    l2, w2 = take(c.h(f"c {S} d"), hc, hd, "3")
    j = P("jca", c.h(K1), P("jca", P("jca", l1, w1), P("jca", l2, w2)))
    et = P("syl", j, "10")
    ze = P("syl", j, "11")
    m1 = make(c.nn(ap("a", "c")), c.nn(ap("b", "d")), "5",
              P.app("lparapp", ha, hb, l1, hc, hd, l2), et)
    m2 = make(c.nn(ap(lb("a"), "c")), c.nn(sb("b", "d")), "6",
              P.app("lparbeta", ha, hb, l1, hc, hd, l2), ze)
    app = P("ralrimivva", P("ex", P("jca", m1, m2)))
    g = P("rgen2", P("3jca", v, ab, app))
    ex = P("inex1", P("lparex"), f=f"{S} e. _V")
    PS = phi(S, "a", "b", "c", "d")
    m = P("lparmin", f=f"( ( {S} e. _V /\\ {PS} ) -> LPar C_ {S} )")
    ss = P("mp2an", ex, g, m)
    K = "A LPar B"
    c = Ctx(P, K)
    s = P("ssbri", ss, f=f"( A LPar B -> A {S} B )")
    h = c.h(K)
    _, w = take(s, P.app("lparcl1", h), P.app("lparcl2", h), "7")
    thm("lparind", "Rule induction for parallel beta reduction:  a "
        "property ` ph ` of pairs that holds for each variable and itself, "
        "and that is preserved by the abstraction, application and beta "
        "rules of ~ df-lpar , holds for all pairs related by ` LPar ` .  "
        "The premises of each rule are available both as reductions and "
        "with the property.  Proved with ~ lparmin applied to the "
        "intersection of ` LPar ` with the class of pairs that have the "
        "property.", "|- ( A LPar B -> si )", P, hyps=H,
        dv=["$d x y a b c d $.", "$d a b c d ph $.",
            "$d x y A $.", "$d x y B $.", "$d x y ps $.", "$d x y ch $.",
            "$d x y th $.", "$d x y ta $.", "$d x y et $.", "$d x y ze $.",
            "$d x y si $."])


def inst2(tmpl, X, Y):
    return " ".join(X if t == "x" else Y if t == "y" else t
                    for t in tmpl.split())


def eqhyp2(P, X, Y, tmpl):
    """Proves ` ( ( x = X /\\ y = Y ) -> ( tmpl <-> tmpl(X, Y) ) ) ` ."""
    ctx = f"( x = {X} /\\ y = {Y} )"
    e1 = P("simpl", f=f"( {ctx} -> x = {X} )")
    e2 = P("simpr", f=f"( {ctx} -> y = {Y} )")
    return P.cong(ctx, tmpl, [e1, e2])


def rind(P, tmpl, A, B, fvar, fabs, fapp, fbeta, vs="abcd"):
    """Applies ~ lparind to ` tmpl ` (a formula in ` x ` and ` y ` ).

    Each case function gets a ` Ctx ` for the context of its hypothesis
    and returns a step proving the property for the conclusion."""
    a, b, c, d = vs
    pairs = [(var(a), var(a)), (a, b), (c, d), (lb(a), lb(b)),
             (ap(a, c), ap(b, d)), (ap(lb(a), c), sb(b, d)), (A, B)]
    hs = [eqhyp2(P, X, Y, tmpl) for X, Y in pairs]
    ch = inst2(tmpl, a, b)
    th = inst2(tmpl, c, d)
    K9 = (f"( ( {a} e. NN0 /\\ {b} e. NN0 ) /\\ ( {a} LPar {b} /\\ "
          f"{ch} ) )")
    K10 = (f"( ( ( {a} e. NN0 /\\ {b} e. NN0 ) /\\ ( {c} e. NN0 /\\ "
           f"{d} e. NN0 ) ) /\\ ( ( {a} LPar {b} /\\ {ch} ) /\\ "
           f"( {c} LPar {d} /\\ {th} ) ) )")
    s8 = fvar(Ctx(P, f"{a} e. NN0"))
    s9 = fabs(Ctx(P, K9))
    s10 = fapp(Ctx(P, K10))
    s11 = fbeta(Ctx(P, K10))
    return P("lparind", *hs, s8, s9, s10, s11)


def intro(P, c, params, fresh, H, inner, fn):
    """Proves ` ( K -> A. p1 e. NN0 ... inner ) ` where ` inner ` is
    ` ( H -> E ) ` (or ` E ` ) in the fresh names and ` fn ` proves ` E `
    under the nested context with ` H ` ."""
    K = c.K
    for f in fresh:
        K = f"( {K} /\\ {f} e. NN0 )"
    K3 = f"( {K} /\\ {H} )" if H else K
    s = fn(Ctx(P, K3))
    if H:
        s = P("ex", s)
    for _ in fresh:
        s = P("ralrimiva", s)
    r = rnbi(P, fresh, params, inner)
    return P("sylib", s, r)


def absurd(P, c, H, G, fn):
    """Proves ` ( K -> ( H -> G ) ) ` from ` fn(c2) ` giving a step
    ` ( K2 -> -. H' ) ` and the hypothesis step ` ( K2 -> H' ) ` ."""
    K2 = f"( {c.K} /\\ {H} )"
    c2 = Ctx(P, K2)
    pos, neg = fn(c2)
    s = P("pm2.21dd", pos, neg, f=f"( {K2} -> {G} )")
    return P("ex", s)


def weaken(P, K, Kred):
    """Proves ` ( K -> Kred ) ` for a conjunction of conjuncts of ` K ` ."""
    t = wff(Kred)
    try:
        return P.hyp(K, Kred)
    except Fail:
        pass
    assert t[0] == "wa", Kred
    return P("jca", weaken(P, K, rd(t[1]["ph"])),
             weaken(P, K, rd(t[1]["ps"])))


def reduced(P, c, Kred, fn):
    """Runs ` fn ` under the smaller context ` Kred ` , dropping the
    induction hypotheses whose bound variables would clash."""
    s = fn(Ctx(P, Kred))
    return P("syl", weaken(P, c.K, Kred), s)


def lparrefl():
    P = Pf()
    v = P("lparvar", f="( n e. NN0 -> ( LVar ` n ) LPar ( LVar ` n ) )")
    a = P("a1i", P("lparapp2", f="( ( a LPar a /\\ b LPar b ) -> "
                   "( a LApp b ) LPar ( a LApp b ) )"),
          f="( ( a e. NN0 /\\ b e. NN0 ) -> ( ( a LPar a /\\ b LPar b ) -> "
          "( a LApp b ) LPar ( a LApp b ) ) )")
    b = P("a1i", P("lparabs2", f="( a LPar a -> ( LAbs ` a ) LPar "
                   "( LAbs ` a ) )"),
          f="( a e. NN0 -> ( a LPar a -> ( LAbs ` a ) LPar ( LAbs ` a ) ) )")
    tind(P, "x LPar x", "A", v, a, b)
    thm("lparrefl", "Parallel beta reduction is reflexive on terms.  This "
        "is the theorem par__beta__refl of Nipkow's Isabelle theory "
        "ParRed.  Proved by induction with ~ ltermind .",
        "|- ( A e. NN0 -> A LPar A )", P, dv=["$d a b n x A $."])


def lparvarinv():
    P = Pf()
    tmpl = "( ( N e. NN0 /\\ x = ( LVar ` N ) ) -> y = x )"
    VN = var("N")

    def fvar(c):
        e = P("eqidd", f=f"( {c.K} -> {var('a')} = {var('a')} )")
        return P("a1d", e, f=f"( {c.K} -> ( ( N e. NN0 /\\ {var('a')} = "
                 f"{VN} ) -> {var('a')} = {var('a')} ) )")

    def vac(c, X, Y, ne):
        H = f"( N e. NN0 /\\ {X} = {VN} )"

        def fn(c2):
            pos = P("eqcomd", c2.h(f"{X} = {VN}"))
            return pos, P("neneqd", ne(c2))
        return absurd(P, c, H, f"{Y} = {X}", fn)

    def fabs(c):
        return vac(c, lb("a"), lb("b"), lambda c2: P.app(
            "lvarneabs", c2.nn("N"), c2.nn("a")))

    def fapp(c):
        return vac(c, ap("a", "c"), ap("b", "d"), lambda c2: P.app(
            "lvarneapp", c2.nn("N"), c2.nn("a"), c2.nn("c")))

    def fbeta(c):
        return vac(c, ap(lb("a"), "c"), sb("b", "d"), lambda c2: P.app(
            "lvarneapp", c2.nn("N"), c2.nn(lb("a")), c2.nn("c")))
    r = rind(P, tmpl, VN, "B", fvar, fabs, fapp, fbeta)
    K = f"( N e. NN0 /\\ {VN} LPar B )"
    c = Ctx(P, K)
    s = P("syl", c.h(f"{VN} LPar B"), r)
    j = P("jca", c.h("N e. NN0"), P("eqidd", f=f"( {K} -> {VN} = {VN} )"))
    P("mpd", j, s)
    thm("lparvarinv", "A variable reduces in parallel only to itself.",
        f"|- ( {K} -> B = {VN} )", P,
        dv=["$d x y a b c d $.", "$d a b c d N $.", "$d x y B N $."])


def lparabsinv():
    P = Pf()
    G = "E. b e. NN0 ( A LPar b /\\ y = ( LAbs ` b ) )"
    tmpl = f"( ( A e. NN0 /\\ x = ( LAbs ` A ) ) -> {G} )"
    LA = lb("A")

    def vac(c, X, Y, ne):
        H = f"( A e. NN0 /\\ {X} = {LA} )"

        def fn(c2):
            return c2.h(f"{X} = {LA}"), P("neneqd", ne(c2))
        return absurd(P, c, H, subst(G, "y", Y), fn)

    def fvar(c):
        return vac(c, var("i"), var("i"), lambda c2: P.app(
            "lvarneabs", c2.nn("i"), c2.nn("A")))

    def fabs(c):
        return reduced(P, c, "( ( i e. NN0 /\\ j e. NN0 ) /\\ i LPar j )",
                       fabs0)

    def fabs0(c):
        K2 = f"( {c.K} /\\ ( A e. NN0 /\\ {lb('i')} = {LA} ) )"
        c2 = Ctx(P, K2)
        e = P("mpbid", c2.h(f"{lb('i')} = {LA}"),
              P.app("labs11", c2.nn("i"), c2.nn("A")))
        r = P.rw(c2.h("i LPar j"), [e])
        q = P("eqidd", f=f"( {K2} -> {lb('j')} = {lb('j')} )")
        x = exi(P, K2, "b", "NN0", "j",
                f"( A LPar b /\\ {lb('j')} = ( LAbs ` b ) )", c2.nn("j"),
                P("jca", r, q))
        return P("ex", x)

    def fapp(c):
        return vac(c, ap("i", "k"), ap("j", "l"), lambda c2: P.app(
            "lappneabs", c2.nn("i"), c2.nn("k"), c2.nn("A")))

    def fbeta(c):
        return vac(c, ap(lb("i"), "k"), sb("j", "l"), lambda c2: P.app(
            "lappneabs", c2.nn(lb("i")), c2.nn("k"), c2.nn("A")))
    r = rind(P, tmpl, LA, "B", fvar, fabs, fapp, fbeta, "ijkl")
    K = f"( A e. NN0 /\\ {LA} LPar B )"
    c = Ctx(P, K)
    s = P("syl", c.h(f"{LA} LPar B"), r)
    j = P("jca", c.h("A e. NN0"), P("eqidd", f=f"( {K} -> {LA} = {LA} )"))
    P("mpd", j, s)
    thm("lparabsinv", "An abstraction reduces in parallel only to an "
        "abstraction of a reduct of its body.",
        f"|- ( {K} -> E. b e. NN0 ( A LPar b /\\ B = ( LAbs ` b ) ) )", P,
        dv=["$d b i j k l x y $.", "$d b i j k l A $.", "$d b x y B $.",
            "$d x y A $."])


def lparabsr():
    P = Pf()
    K = f"( A e. NN0 /\\ B e. NN0 /\\ {lb('A')} LPar {lb('B')} )"
    c = Ctx(P, K)
    i = P.app("lparabsinv", c.h("A e. NN0"), c.h(f"{lb('A')} LPar "
              f"{lb('B')}"), f=f"E. v e. NN0 ( A LPar v /\\ {lb('B')} = "
              f"( LAbs ` v ) )")
    K2 = (f"( ( {K} /\\ v e. NN0 ) /\\ ( A LPar v /\\ {lb('B')} = "
          f"( LAbs ` v ) ) )")
    c2 = Ctx(P, K2)
    e = P("mpbid", c2.h(f"{lb('B')} = ( LAbs ` v )"),
          P.app("labs11", c2.nn("B"), c2.nn("v")))
    r = P.rwr(c2.h("A LPar v"), "A LPar B", [e])
    m = P("rexlimdva", P("ex", r))
    P("mpd", i, m)
    thm("lparabsr", "If two abstractions reduce in parallel, so do their "
        "bodies.", f"|- ( {K} -> A LPar B )", P,
        dv=["$d v A $.", "$d v B $."])


def lparappinv():
    P = Pf()
    G1 = ("E. b e. NN0 E. d e. NN0 ( ( A LPar b /\\ C LPar d ) /\\ "
          "y = ( b LApp d ) )")
    G2 = ("E. a e. NN0 E. b e. NN0 E. d e. NN0 ( A = ( LAbs ` a ) /\\ "
          "( a LPar b /\\ C LPar d ) /\\ y = ( 0 ( LSub ` b ) d ) )")
    G = f"( {G1} \\/ {G2} )"
    AC = "( A e. NN0 /\\ C e. NN0 )"
    X0 = ap("A", "C")
    tmpl = f"( ( {AC} /\\ x = {X0} ) -> {G} )"
    KR = "( ( ( i e. NN0 /\\ j e. NN0 ) /\\ ( k e. NN0 /\\ l e. NN0 ) ) /\\ ( i LPar j /\\ k LPar l ) )"

    def vac(c, X, Y, ne, rev):
        H = f"( {AC} /\\ {X} = {X0} )"

        def fn(c2):
            pos = c2.h(f"{X} = {X0}")
            if rev:
                pos = P("eqcomd", pos)
            return pos, P("neneqd", ne(c2))
        return absurd(P, c, H, subst(G, "y", Y), fn)

    def fvar(c):
        return vac(c, var("i"), var("i"), lambda c2: P.app(
            "lvarneapp", c2.nn("i"), c2.nn("A"), c2.nn("C")), False)

    def fabs(c):
        return vac(c, lb("i"), lb("j"), lambda c2: P.app(
            "lappneabs", c2.nn("A"), c2.nn("C"), c2.nn("i")), True)

    def split(c, X):
        K2 = f"( {c.K} /\\ ( {AC} /\\ {X} = {X0} ) )"
        c2 = Ctx(P, K2)
        f = X.split()[1] if X.startswith("( i") else lb("i")
        bi = P.app("lapp11", c2.nn(f), c2.nn("k"), c2.nn("A"), c2.nn("C"))
        e = P("mpbid", c2.h(f"{X} = {X0}"), bi)
        return K2, c2, P("simpld", e), P("simprd", e)

    def fapp(c):
        return reduced(P, c, KR, fapp0)

    def fapp0(c):
        K2, c2, e1, e2 = split(c, ap("i", "k"))
        r1 = P.rw(c2.h("i LPar j"), [e1])
        r2 = P.rw(c2.h("k LPar l"), [e2])
        Y = ap("j", "l")
        q = P("eqidd", f=f"( {K2} -> {Y} = {Y} )")
        body = f"( ( A LPar b /\\ C LPar d ) /\\ {Y} = ( b LApp d ) )"
        x1 = exi(P, K2, "d", "NN0", "l", subst(body, "b", "j"), c2.nn("l"),
                 P("jca", P("jca", r1, r2), q))
        x2 = exi(P, K2, "b", "NN0", "j", f"E. d e. NN0 {body}", c2.nn("j"),
                 x1)
        o = P("orcd", x2, f=f"( {K2} -> {subst(G, 'y', Y)} )")
        return P("ex", o)

    def fbeta(c):
        return reduced(P, c, KR, fbeta0)

    def fbeta0(c):
        K2, c2, e1, e2 = split(c, ap(lb("i"), "k"))
        r2 = P.rw(c2.h("k LPar l"), [e2])
        Y = sb("j", "l")
        q = P("eqidd", f=f"( {K2} -> {Y} = {Y} )")
        body = (f"( A = ( LAbs ` a ) /\\ ( a LPar b /\\ C LPar d ) /\\ "
                f"{Y} = ( 0 ( LSub ` b ) d ) )")
        b1 = subst(body, "a", "i")
        b2 = subst(b1, "b", "j")
        bs = P("3jca", P("eqcomd", e1), P("jca", c2.h("i LPar j"), r2), q)
        x1 = exi(P, K2, "d", "NN0", "l", b2, c2.nn("l"), bs)
        x2 = exi(P, K2, "b", "NN0", "j", f"E. d e. NN0 {b1}", c2.nn("j"),
                 x1)
        x3 = exi(P, K2, "a", "NN0", "i", f"E. b e. NN0 E. d e. NN0 {body}",
                 c2.nn("i"), x2)
        o = P("olcd", x3, f=f"( {K2} -> {subst(G, 'y', Y)} )")
        return P("ex", o)
    r = rind(P, tmpl, X0, "E", fvar, fabs, fapp, fbeta, "ijkl")
    K = f"( {AC} /\\ {X0} LPar E )"
    c = Ctx(P, K)
    s = P("syl", c.h(f"{X0} LPar E"), r)
    j = P("jca", c.h(AC), P("eqidd", f=f"( {K} -> {X0} = {X0} )"))
    P("mpd", j, s)
    thm("lparappinv", "An application reduces in parallel either to an "
        "application of reducts of its parts or, when its function part is "
        "an abstraction, to the substitution of the reducts.",
        f"|- ( {K} -> {subst(G, 'y', 'E')} )", P,
        dv=["$d a b d i j k l x y $.", "$d a b d i j k l A $.",
            "$d a b d i j k l C $.", "$d a b d x y E $.", "$d x y A C $."])


lparind()
lparrefl()
lparvarinv()
lparabsinv()
lparabsr()
lparappinv()


# Lifting and substitution preserve parallel reduction.

def lparlift():
    P = Pf()
    tmpl = "A. n e. NN0 ( ( LLift ` x ) ` n ) LPar ( ( LLift ` y ) ` n )"
    inner = "( ( LLift ` x ) ` m ) LPar ( ( LLift ` y ) ` m )"

    def go(c, X, Y, fn):
        return intro(P, c, ["n"], ["m"], None, inst2(inner, X, Y), fn)

    def fvar(c):
        return go(c, var("a"), var("a"), lambda d: P.app(
            "lparrefl", d.nn(LL(var("a"), "m"))))

    def fabs(c):
        def fn(d):
            m1 = "( m + 1 )"
            ih = spec(P, d.h(inst2(tmpl, "a", "b")), [(m1, d.nn(m1))])
            r = P.app("lparabs2", ih)
            return P.rwr(r, inst2(inner, lb("a"), lb("b")), [
                P.app("lliftabs", d.nn("a"), d.nn("m")),
                P.app("lliftabs", d.nn("b"), d.nn("m"))])
        return go(c, lb("a"), lb("b"), fn)

    def fapp(c):
        def fn(d):
            i1 = spec(P, d.h(inst2(tmpl, "a", "b")), [("m", d.nn("m"))])
            i2 = spec(P, d.h(inst2(tmpl, "c", "d")), [("m", d.nn("m"))])
            r = P.app("lparapp2", i1, i2)
            return P.rwr(r, inst2(inner, ap("a", "c"), ap("b", "d")), [
                P.app("lliftapp", d.nn("a"), d.nn("c"), d.nn("m")),
                P.app("lliftapp", d.nn("b"), d.nn("d"), d.nn("m"))])
        return go(c, ap("a", "c"), ap("b", "d"), fn)

    def fbeta(c):
        def fn(d):
            m1 = "( m + 1 )"
            i1 = spec(P, d.h(inst2(tmpl, "a", "b")), [(m1, d.nn(m1))])
            i2 = spec(P, d.h(inst2(tmpl, "c", "d")), [("m", d.nn("m"))])
            r = P.app("lparbeta2", i1, i2)
            el = d.calc(LL(ap(lb("a"), "c"), "m"), [
                P.app("lliftapp", d.nn(lb("a")), d.nn("c"), d.nn("m")),
                P.app("lliftabs", d.nn("a"), d.nn("m"))])
            er = P.app("lliftsub", d.nn("b"), d.nn("d"), d.nn("m"),
                       d.nn("0"), P("nn0ge0d", d.nn("m")))
            return P.rwr(r, inst2(inner, ap(lb("a"), "c"), sb("b", "d")),
                         [el, er])
        return go(c, ap(lb("a"), "c"), sb("b", "d"), fn)
    r = rind(P, tmpl, "A", "B", fvar, fabs, fapp, fbeta)
    K = "( A LPar B /\\ N e. NN0 )"
    c = Ctx(P, K)
    s = P("syl", c.h("A LPar B"), r)
    spec(P, s, [("N", c.h("N e. NN0"))])
    thm("lparlift", "Lifting preserves parallel beta reduction.  This is "
        "the theorem par__beta__lift of Nipkow's Isabelle theory ParRed.  "
        "Proved by rule induction with ~ lparind .",
        f"|- ( {K} -> {LL('A', 'N')} LPar {LL('B', 'N')} )", P,
        dv=["$d a b c d m n x y $.", "$d n x y A $.", "$d n x y B $.",
            "$d n N $."])


def lparsub():
    P = Pf()
    tmpl = ("A. s e. NN0 A. t e. NN0 A. n e. NN0 ( s LPar t -> "
            "( n ( LSub ` x ) s ) LPar ( n ( LSub ` y ) t ) )")
    inner = ("( p LPar q -> ( m ( LSub ` x ) p ) LPar "
             "( m ( LSub ` y ) q ) )")
    E = "( m ( LSub ` x ) p ) LPar ( m ( LSub ` y ) q )"

    def go(c, X, Y, fn):
        return intro(P, c, ["s", "t", "n"], ["p", "q", "m"], "p LPar q",
                     inst2(inner, X, Y), fn)

    def ih(d, X, Y, vals):
        cur = d.h(inst2(tmpl, X, Y))
        for v in vals:
            cur = spec(P, cur, [(v, d.nn(v))])
        return cur

    def fvar(c):
        target = inst2(E, var("a"), var("a"))

        def fn(d):
            def lt(e):
                h = e.h("a < m")
                r = P.app("lparvar", e.nn("a"))
                return P.rwr(r, target, [svlt(e, "a", "m", "p", h),
                                         svlt(e, "a", "m", "q", h)])

            def eq(e):
                h = e.h("a = m")
                r = e.h("p LPar q")
                return P.rwr(r, target, [
                    e.calc(LS("m", var("a"), "p"), [h, sveq(e, "m", "p")]),
                    e.calc(LS("m", var("a"), "q"), [h, sveq(e, "m", "q")])])

            def gt(e):
                g = gtfrom(e, "a", "m")
                e.pred("a", g)
                r = P.app("lparvar", e.nn("( a - 1 )"))
                return P.rwr(r, target, [svgt(e, "a", "m", "p", g),
                                         svgt(e, "a", "m", "q", g)])
            return d.split("a < m", lt, lambda e: e.split("a = m", eq, gt))
        return go(c, var("a"), var("a"), fn)

    def lift0(d):
        return P.app("lparlift", d.h("p LPar q"), d.nn("0"))

    def fabs(c):
        def fn(d):
            p0, q0, m1 = LL("p", "0"), LL("q", "0"), "( m + 1 )"
            d.reg(p0, P.app("lliftcl", d.nn("p"), d.nn("0")))
            i = P("mpd", lift0(d), ih(d, "a", "b", [p0, q0, m1]))
            r = P.app("lparabs2", i)
            return P.rwr(r, inst2(E, lb("a"), lb("b")), [
                P.app("lsubabs", d.nn("a"), d.nn("m"), d.nn("p")),
                P.app("lsubabs", d.nn("b"), d.nn("m"), d.nn("q"))])
        return go(c, lb("a"), lb("b"), fn)

    def fapp(c):
        def fn(d):
            pq = d.h("p LPar q")
            i1 = P("mpd", pq, ih(d, "a", "b", ["p", "q", "m"]))
            i2 = P("mpd", pq, ih(d, "c", "d", ["p", "q", "m"]))
            r = P.app("lparapp2", i1, i2)
            return P.rwr(r, inst2(E, ap("a", "c"), ap("b", "d")), [
                P.app("lsubapp", d.nn("a"), d.nn("c"), d.nn("m"),
                      d.nn("p")),
                P.app("lsubapp", d.nn("b"), d.nn("d"), d.nn("m"),
                      d.nn("q"))])
        return go(c, ap("a", "c"), ap("b", "d"), fn)

    def fbeta(c):
        def fn(d):
            p0, q0, m1 = LL("p", "0"), LL("q", "0"), "( m + 1 )"
            pq = d.h("p LPar q")
            i1 = P("mpd", lift0(d), ih(d, "a", "b", [p0, q0, m1]))
            i2 = P("mpd", pq, ih(d, "c", "d", ["p", "q", "m"]))
            r = P.app("lparbeta2", i1, i2)
            el = d.calc(LS("m", ap(lb("a"), "c"), "p"), [
                P.app("lsubapp", d.nn(lb("a")), d.nn("c"), d.nn("m"),
                      d.nn("p")),
                P.app("lsubabs", d.nn("a"), d.nn("m"), d.nn("p"))])
            er = P("eqcomd", P.app(
                "lsubsub", d.nn("b"), d.nn("d"), d.nn("q"), d.nn("0"),
                d.nn("m"), P("nn0ge0d", d.nn("m"))))
            return P.rwr(r, inst2(E, ap(lb("a"), "c"), sb("b", "d")),
                         [el, er])
        return go(c, ap(lb("a"), "c"), sb("b", "d"), fn)
    r = rind(P, tmpl, "A", "B", fvar, fabs, fapp, fbeta)
    K = "( ( S LPar T /\\ A LPar B ) /\\ N e. NN0 )"
    c = Ctx(P, K)
    st = c.h("S LPar T")
    c.reg("S", P.app("lparcl1", st))
    c.reg("T", P.app("lparcl2", st))
    s = P("syl", c.h("A LPar B"), r)
    for v in "STN":
        s = spec(P, s, [(v, c.nn(v))])
    P("mpd", st, s)
    thm("lparsub", "Substitution preserves parallel beta reduction in both "
        "the term and the substituted term.  This is the theorem "
        "par__beta__subst of Nipkow's Isabelle theory ParRed.  Proved by "
        "rule induction with ~ lparind , using ~ lparlift and the "
        "substitution lemma ~ lsubsub .",
        f"|- ( {K} -> {LS('N', 'A', 'S')} LPar {LS('N', 'B', 'T')} )", P,
        dv=["$d a b c d m n p q s t x y $.", "$d n s t x y A $.",
            "$d n s t x y B $.", "$d n s t N $.", "$d n s t S $.",
            "$d n s t T $."])


def svlt(c, n, k, u, s):
    return c.P.app("lsubvarlt", c.nn(n), c.nn(k), c.nn(u), s)


def svgt(c, n, k, u, s):
    return c.P.app("lsubvargt", c.nn(n), c.nn(k), c.nn(u), s)


def sveq(c, k, u):
    return c.P.app("lsubvareq", c.nn(k), c.nn(u))


def gtfrom(c, n, k):
    """From ` -. N < K ` and ` -. N = K ` in the context get ` K < N ` ."""
    le = c.nlt(c.h(f"-. {n} < {k}"))
    ne = c.P("neqned", c.h(f"-. {n} = {k}"))
    return c.P("mpbird", c.P("jca", le, ne),
               c.P("ltlend", c.re(k), c.re(n)))


lparlift()
lparsub()


# The complete development.

def FL(t):
    return f"( |_ ` ( {t} / 3 ) )"


def BODY(t, h, q):
    def H(a):
        return f"( {h} ` {a} )"
    c1 = f"( NC1st ` {q} )"
    c2 = f"( NC2nd ` {q} )"
    return (f"if ( ( {t} mod 3 ) = 0 , {t} , if ( ( {t} mod 3 ) = 2 , "
            f"( LAbs ` {H(q)} ) , if ( ( {c1} mod 3 ) = 2 , "
            f"( 0 ( LSub ` {H(FL(c1))} ) {H(c2)} ) , "
            f"( {H(c1)} LApp {H(c2)} ) ) ) )")


DFLCD = (f"LCd = frecs ( < , NN0 , ( t e. _V , h e. _V |-> "
         f"[_ {FL('t')} / q ]_ {BODY('t', 'h', 'q')} ) )")


def RES(T):
    return f"( LCd |` ( 0 ..^ {T} ) )"


def D(T):
    return BODY(T, RES(T), FL(T))


def lcdfn():
    P = Pf()
    P("nn0frecs1", P("df-lcd", f=DFLCD))
    thm("lcdfn", "The complete development ` LCd ` of ~ df-lcd is defined "
        "on all codes of terms.", "|- LCd Fn NN0", P, dv=["$d h q t $."])


def lcdeval():
    P = Pf()
    H = RES("T")
    P0 = f"( t = T /\\ h = {H} )"
    P1 = f"( {P0} /\\ q = {FL('t')} )"
    st = P("simpll", f=f"( {P1} -> t = T )")
    sh = P("simplr", f=f"( {P1} -> h = {H} )")
    sq0 = P("simpr", f=f"( {P1} -> q = {FL('t')} )")
    sd = P("oveq1d", st, f=f"( {P1} -> ( t / 3 ) = ( T / 3 ) )")
    sf = P("fveq2d", sd, f=f"( {P1} -> {FL('t')} = {FL('T')} )")
    sq = P("eqtrd", sq0, sf)
    cs = P.cong(P1, BODY("t", "h", "q"), [st, sh, sq])
    ex = P("fvexd", f=f"( {P0} -> {FL('t')} e. _V )")
    cb = P("csbied", ex, cs)
    d = P("df-lcd", f=DFLCD)
    DT = D("T")
    v = P("nn0frecsval", d, cb, f=f"( ( T e. NN0 /\\ {DT} e. _V ) -> "
          f"( LCd ` T ) = {DT} )")
    K = "T e. NN0"
    hT = P("id", f=f"( {K} -> {K} )")
    t = wff(f"{DT} e. _V")[1]["A"]

    def exs(t):
        if t[0] == "cif":
            a = exs(t[1]["A"])
            b = exs(t[1]["B"])
            return P("ifexd", a, b, f=f"( {K} -> {rd(t)} e. _V )")
        if t[0] == "cfv":
            return P("fvexd", f=f"( {K} -> {rd(t)} e. _V )")
        if t[0] == "co":
            return P("ovexd", f=f"( {K} -> {rd(t)} e. _V )")
        assert rd(t) == "T"
        return P("elexd", hT)
    P("syl2anc", hT, exs(t), v)
    thm("lcdeval", "The value of the complete development at a term "
        "` T ` , unfolded from its definition ~ df-lcd with "
        "~ nn0frecsval .", f"|- ( T e. NN0 -> ( LCd ` T ) = {DT} )", P,
        dv=["$d h q t T $."])


def mod3(c, T, eqs):
    return c.calc(f"( {T} mod 3 )", eqs)


def notmod(c, m, r, ne):
    """From ` ( T mod 3 ) = s ` and ` s =/= r ` get ` -. ( T mod 3 ) = r ` ."""
    P = c.P
    return P("neneqd", P("eqnetrd", m, P.a1(c.K, ne)))


def lcdvar():
    P = Pf()
    K = "N e. NN0"
    c = Ctx(P, K)
    T = var("N")
    v = P.app("lcdeval", c.nn(T))
    m = mod3(c, T, [P.app("lvarval", c.nn("N")), P.app("nn0mod3a",
                                                       c.nn("N"))])
    it = P("iftrued", m, f=f"( {K} -> {D(T)} = {T} )")
    P("eqtrd", v, it)
    thm("lcdvar", "The complete development of a variable is the "
        "variable.", f"|- ( {K} -> ( LCd ` {T} ) = {T} )", P)


def lcdabs():
    P = Pf()
    K = "A e. NN0"
    c = Ctx(P, K)
    T = lb("A")
    v = P.app("lcdeval", c.nn(T))
    lv = P.app("labsval", c.nn("A"))
    m = mod3(c, T, [lv, P.app("nn0mod3c", c.nn("A"))])
    D1 = wff(f"{D(T)} e. _V")[1]["A"][1]["B"]
    i1 = P("iffalsed", notmod(c, m, "0", "2ne0"),
           f=f"( {K} -> {D(T)} = {rd(D1)} )")
    X = f"( LAbs ` ( {RES(T)} ` {FL(T)} ) )"
    i2 = P("iftrued", m, f=f"( {K} -> {rd(D1)} = {X} )")
    fl = c.calc(FL(T), [lv, P.app("nn0fl3c", c.nn("A"))])
    r = P.app("nn0frecsres", c.nn(T), c.nn("A"),
              P.app("labsgt", c.nn("A")),
              f=f"( {RES(T)} ` A ) = ( LCd ` A )")
    e = c.calc(X, [fl, r])
    c_ = P("eqtrd", P("eqtrd", v, i1), i2)
    P("eqtrd", c_, e)
    thm("lcdabs", "The complete development of an abstraction is the "
        "abstraction of the complete development of the body.",
        f"|- ( {K} -> ( LCd ` {T} ) = ( LAbs ` ( LCd ` A ) ) )", P)


AB = "( A e. NN0 /\\ B e. NN0 )"


def lcdapplem():
    P = Pf()
    K = AB
    c = Ctx(P, K)
    T = ap("A", "B")
    Q = "( A NCPair B )"
    v = P.app("lcdeval", c.nn(T))
    lv = P.app("lappval", c.nn("A"), c.nn("B"))
    m = mod3(c, T, [lv, P.app("nn0mod3b", c.nn(Q))])
    D1 = wff(f"{D(T)} e. _V")[1]["A"][1]["B"]
    D2 = D1[1]["B"]
    i1 = P("iffalsed", notmod(c, m, "0", "ax-1ne0"),
           f=f"( {K} -> {D(T)} = {rd(D1)} )")
    i2 = P("iffalsed", notmod(c, m, "2", "1ne2"),
           f=f"( {K} -> {rd(D1)} = {rd(D2)} )")
    fl = c.calc(FL(T), [lv, P.app("nn0fl3b", c.nn(Q))])
    n1 = P.app("nc1stpair", c.nn("A"), c.nn("B"))
    n2 = P.app("nc2ndpair", c.nn("A"), c.nn("B"))
    r1 = P.app("nn0frecsres", c.nn(T), c.nn("A"),
               P.app("lapplt1", c.nn("A"), c.nn("B")),
               f=f"( {RES(T)} ` A ) = ( LCd ` A )")
    r2 = P.app("nn0frecsres", c.nn(T), c.nn("B"),
               P.app("lapplt2", c.nn("A"), c.nn("B")),
               f=f"( {RES(T)} ` B ) = ( LCd ` B )")
    e = c.calc(rd(D2), [fl, [n1, n2], [r1, r2]])
    P("eqtrd", P("eqtrd", P("eqtrd", v, i1), i2), e)
    R = (f"if ( ( A mod 3 ) = 2 , ( 0 ( LSub ` ( {RES(T)} ` {FL('A')} ) ) "
         f"( LCd ` B ) ) , ( ( LCd ` A ) LApp ( LCd ` B ) ) )")
    thm("lcdapplem", "The complete development of an application, before "
        "the case distinction on the function part.  Lemma for ~ lcdbeta "
        "and ~ lcdapp .", f"|- ( {K} -> ( LCd ` {T} ) = {R} )", P)


def lcdbeta():
    P = Pf()
    K = AB
    c = Ctx(P, K)
    LA = lb("A")
    T = ap(LA, "B")
    L = P.app("lcdapplem", c.nn(LA), c.nn("B"))
    lv = P.app("labsval", c.nn("A"))
    m = mod3(c, LA, [lv, P.app("nn0mod3c", c.nn("A"))])
    X = f"( 0 ( LSub ` ( {RES(T)} ` {FL(LA)} ) ) ( LCd ` B ) )"
    R = rd(P.imp(L)[1][1]["B"])
    it = P("iftrued", m, f=f"( {K} -> {R} = {X} )")
    fl = c.calc(FL(LA), [lv, P.app("nn0fl3c", c.nn("A"))])
    lt = c.tr(P.app("labsgt", c.nn("A")),
              P.app("lapplt1", c.nn(LA), c.nn("B")))
    r = P.app("nn0frecsres", c.nn(T), c.nn("A"), lt,
              f=f"( {RES(T)} ` A ) = ( LCd ` A )")
    e = c.calc(X, [fl, r])
    P("eqtrd", P("eqtrd", L, it), e)
    thm("lcdbeta", "The complete development of an applied abstraction "
        "substitutes the developed argument into the developed body.",
        f"|- ( {K} -> ( LCd ` {T} ) = "
        f"( 0 ( LSub ` ( LCd ` A ) ) ( LCd ` B ) ) )", P)


def labsmod3():
    P = Pf()
    K = "( A e. NN0 /\\ ( A mod 3 ) = 2 )"
    c = Ctx(P, K)
    F = FL("A")
    fp = P.app("flpmodeq", c.re("A"), P.a1(K, "3rp"))
    m = c.h("( A mod 3 ) = 2")
    mc = P("mulcomd", c.cc(F), P.a1(K, "3cn"))
    lv = P("eqcomd", P.app("labsval", c.nn(F)))
    start = f"( ( {F} x. 3 ) + ( A mod 3 ) )"
    e = c.calc(start, [m, mc, lv])
    P("eqtr3d", fp, e)
    thm("labsmod3", "A term whose remainder modulo 3 is 2 is an "
        "abstraction, of the integer third of the term.",
        f"|- ( {K} -> A = ( LAbs ` {F} ) )", P)


def lcdapp():
    P = Pf()
    NE = "-. E. a e. NN0 A = ( LAbs ` a )"
    K = f"( {AB} /\\ {NE} )"
    c = Ctx(P, K)
    L = P.app("lcdapplem", c.nn("A"), c.nn("B"))
    K2 = f"( {AB} /\\ ( A mod 3 ) = 2 )"
    c2 = Ctx(P, K2)
    w = P.app("labsmod3", c2.nn("A"), c2.h("( A mod 3 ) = 2"))
    x = exi(P, K2, "a", "NN0", FL("A"), "A = ( LAbs ` a )", c2.nn(FL("A")),
            w)
    x = P("syl", c.h(AB), P("ex", x))
    nt = P("mtod", c.h(NE), x)
    R = P.imp(L)[1][1]["B"]
    i = P("iffalsed", nt, f=f"( {K} -> {rd(R)} = {rd(R[1]['B'])} )")
    P("eqtrd", L, i)
    thm("lcdapp", "The complete development of an application whose "
        "function part is not an abstraction develops both parts.",
        f"|- ( {K} -> ( LCd ` ( A LApp B ) ) = "
        f"( ( LCd ` A ) LApp ( LCd ` B ) ) )", P, dv=["$d a A $.", "$d a B $."])


def lcdcl():
    P = Pf()
    sec = "A. v e. NN0 ( x = ( LAbs ` v ) -> ( LCd ` v ) e. NN0 )"
    ph = f"( ( LCd ` x ) e. NN0 /\\ {sec} )"
    # Variables.
    K = "n e. NN0"
    c = Ctx(P, K)
    cl = P.rwr(P.app("lvarcl", c.nn("n")), f"( LCd ` {var('n')} ) e. NN0",
               [P.app("lcdvar", c.nn("n"))])
    K2 = f"( {K} /\\ v e. NN0 )"
    c2 = Ctx(P, K2)
    nq = P("neneqd", P.app("lvarneabs", c2.nn("n"), c2.nn("v")))
    pm = P("pm2.21d", nq, f=f"( {K2} -> ( {var('n')} = ( LAbs ` v ) -> "
           "( LCd ` v ) e. NN0 ) )")
    sv = P("jca", cl, P("ralrimiva", pm))
    # Abstractions.
    ch = subst(ph, "x", "a")
    K = f"( a e. NN0 /\\ {ch} )"
    c = Ctx(P, K)
    c1 = c.h("( LCd ` a ) e. NN0")
    cl = P.rwr(P.app("labscl", c1), f"( LCd ` {lb('a')} ) e. NN0",
               [P.app("lcdabs", c.nn("a"))])
    K3 = f"( ( {K} /\\ w e. NN0 ) /\\ {lb('a')} = ( LAbs ` w ) )"
    c3 = Ctx(P, K3)
    e = P("mpbid", c3.h(f"{lb('a')} = ( LAbs ` w )"),
          P.app("labs11", c3.nn("a"), c3.nn("w")))
    s = P.rw(c3.h("( LCd ` a ) e. NN0"), [e])
    al = P("sylib", P("ralrimiva", P("ex", s)), rnbi(
        P, ["w"], ["v"], f"( {lb('a')} = ( LAbs ` w ) -> "
        "( LCd ` w ) e. NN0 )"))
    sab = P("ex", P("jca", cl, al))
    # Applications.
    th = subst(ph, "x", "b")
    K = f"( ( a e. NN0 /\\ b e. NN0 ) /\\ ( {ch} /\\ {th} ) )"
    c = Ctx(P, K)
    K2 = f"( {K} /\\ w e. NN0 )"
    c2 = Ctx(P, K2)
    nq = P("neneqd", P.app("lappneabs", c2.nn("a"), c2.nn("b"),
                           c2.nn("w")))
    BW = f"( {ap('a', 'b')} = ( LAbs ` w ) -> ( LCd ` w ) e. NN0 )"
    pm = P("pm2.21d", nq, f=f"( {K2} -> {BW} )")
    goal = f"( LCd ` {ap('a', 'b')} ) e. NN0"

    def yes(c4):
        hu = c4.nn("u")
        eq = c4.h(f"a = {lb('u')}")
        i = spec(P, c4.h(subst(sec, "x", "a")), [("u", hu)])
        cu = c4.reg("( LCd ` u )", P("mpd", eq, i))
        cb = c4.h("( LCd ` b ) e. NN0")
        cl = P.app("lsubcl", cu, c4.nn("0"), cb)
        eqs = c4.calc(f"( LCd ` {ap('a', 'b')} )", [
            eq, P.app("lcdbeta", hu, c4.nn("b"))])
        return P.rwr(cl, goal, [eqs])
    EX = f"E. u e. NN0 a = {lb('u')}"
    y = yes(Ctx(P, f"( ( {K} /\\ u e. NN0 ) /\\ a = {lb('u')} )"))
    y = P("imp", P("rexlimdva", P("ex", y)))
    K5 = f"( {K} /\\ -. {EX} )"
    c5 = Ctx(P, K5)
    e = P.app("lcdapp", c5.nn("a"), c5.nn("b"), c5.h(f"-. {EX}"))
    n = P.rwr(P.app("lappcl2", c5.h("( LCd ` a ) e. NN0"),
                    c5.h("( LCd ` b ) e. NN0")), goal, [e])
    f1 = P("pm2.61dan", y, n)
    al = P("sylib", P("ralrimiva", pm), rnbi(P, ["w"], ["v"], BW))
    sap = P("ex", P("jca", f1, al))
    r = tind(P, ph, "A", sv, sap, sab)
    P("simpld", r)
    thm("lcdcl", "The complete development of a term is a term.  Proved "
        "by induction with ~ ltermind , carrying the statement for the "
        "body of an abstraction along.",
        "|- ( A e. NN0 -> ( LCd ` A ) e. NN0 )", P,
        dv=["$d a b n u v w x $.", "$d a b n u v w x A $."])


lcdfn()
lcdeval()
lcdvar()
lcdabs()
lcdapplem()
lcdbeta()
labsmod3()
lcdapp()
lcdcl()


# The diamond property.

def lparcd():
    P = Pf()
    tmpl = "y LPar ( LCd ` x )"

    def fvar(c):
        return P.rwr(P.app("lparvar", c.nn("a")),
                     inst2(tmpl, var("a"), var("a")),
                     [P.app("lcdvar", c.nn("a"))])

    def fabs(c):
        return P.rwr(P.app("lparabs2", c.h("b LPar ( LCd ` a )")),
                     inst2(tmpl, lb("a"), lb("b")),
                     [P.app("lcdabs", c.nn("a"))])

    def fapp(c):
        goal = inst2(tmpl, ap("a", "c"), ap("b", "d"))
        EX = f"E. u e. NN0 a = {lb('u')}"
        K1 = f"( ( {c.K} /\\ u e. NN0 ) /\\ a = {lb('u')} )"
        c1 = Ctx(P, K1)
        eqa = c1.h(f"a = {lb('u')}")
        hu = c1.nn("u")
        h1 = P.rw(c1.h("a LPar b"), [eqa])
        inv = P.app("lparabsinv", hu, h1,
                    f=f"E. v e. NN0 ( u LPar v /\\ b = {lb('v')} )")
        K2 = (f"( ( {K1} /\\ v e. NN0 ) /\\ ( u LPar v /\\ "
              f"b = {lb('v')} ) )")
        c2 = Ctx(P, K2)
        eqa2 = c2.h(f"a = {lb('u')}")
        eqb = c2.h(f"b = {lb('v')}")
        lcd = c2.calc("( LCd ` a )", [eqa2, P.app("lcdabs", c2.nn("u"))])
        ih = P.rw(c2.h("b LPar ( LCd ` a )"), [eqb, lcd])
        q = P.app("lparabsr", c2.nn("v"), c2.nn("( LCd ` u )"), ih)
        r = P.app("lparbeta2", q, c2.h("d LPar ( LCd ` c )"))
        eR = c2.calc(f"( LCd ` {ap('a', 'c')} )", [
            eqa2, P.app("lcdbeta", c2.nn("u"), c2.nn("c"))])
        s = P.rwr(r, goal, [eqb, eR])
        m = P("rexlimdva", P("ex", s))
        y = P("imp", P("rexlimdva", P("ex", P("mpd", inv, m))))
        K5 = f"( {c.K} /\\ -. {EX} )"
        c5 = Ctx(P, K5)
        e = P.app("lcdapp", c5.nn("a"), c5.nn("c"), c5.h(f"-. {EX}"))
        r = P.app("lparapp2", c5.h("b LPar ( LCd ` a )"),
                  c5.h("d LPar ( LCd ` c )"))
        n = P.rwr(r, goal, [e])
        return P("pm2.61dan", y, n)

    def fbeta(c):
        r = P.app("lparsub", c.h("d LPar ( LCd ` c )"),
                  c.h("b LPar ( LCd ` a )"), c.nn("0"))
        return P.rwr(r, inst2(tmpl, ap(lb("a"), "c"), sb("b", "d")),
                     [P.app("lcdbeta", c.nn("a"), c.nn("c"))])
    rind(P, tmpl, "A", "B", fvar, fabs, fapp, fbeta)
    thm("lparcd", "Every parallel reduct of a term reduces in parallel to "
        "the complete development of the term.  This is the theorem "
        "par__beta__cd of Nipkow's Isabelle theory ParRed, due to "
        "Takahashi.  Proved by rule induction with ~ lparind .",
        "|- ( A LPar B -> B LPar ( LCd ` A ) )", P,
        dv=["$d a b c d u v x y $.", "$d x y A $.", "$d x y B $."])


def lpardiamond():
    P = Pf()
    K = "( A LPar B /\\ A LPar C )"
    c = Ctx(P, K)
    h1 = c.h("A LPar B")
    r1 = P.app("lparcd", h1)
    r2 = P.app("lparcd", c.h("A LPar C"))
    cl = P.app("lcdcl", P.app("lparcl1", h1))
    exi(P, K, "d", "NN0", "( LCd ` A )", "( B LPar d /\\ C LPar d )", cl,
        P("jca", r1, r2))
    thm("lpardiamond", "Parallel beta reduction has the diamond property:  "
        "two parallel reducts of a term have a common parallel reduct, "
        "namely the complete development of the term.  This is the theorem "
        "diamond__par__beta of Nipkow's Isabelle theory ParRed.",
        f"|- ( {K} -> E. d e. NN0 ( B LPar d /\\ C LPar d ) )", P,
        dv=["$d d A $.", "$d d B $.", "$d d C $."])


lparcd()
lpardiamond()
