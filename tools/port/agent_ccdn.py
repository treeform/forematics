"""Repeated complete development of lambda terms finds normal forms.

The proof engine is copied from ` agent_ccr.py ` .
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "lbetanfvarapp"
INFRA = (
    "This is set.mm infrastructure for lambda calculus, with no Lean "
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
    "wex": ["exbidv"],
    "wal": ["albidv"],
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

    def app(self, lem, *hs, f=None, h=()):
        """Applies a lemma ` ( ante -> cons ) ` to context steps.

        Each step proves ` ( C -> X ) ` and the ` X ` are matched with the
        conjuncts of the antecedent.  ` f ` optionally gives the consequent,
        ` h ` names steps for the essential hypotheses of the lemma.
        """
        amap, eh, sp = pats(lem)
        assert len(eh) == len(h) and sp[0] == "wi", lem
        ante, cons = sp[1]["ph"], sp[1]["ps"]
        C = rd(self.imp(hs[0])[0])
        xs = [self.imp(h)[1] for h in hs]
        if len(hs) == 1:
            shape = ante
            leaves = [ante]
        else:
            leaves, shape = split(ante, len(hs))
        bind = {}
        for p, hn in zip(eh, h):
            if not DB.match(p, self.done[hn], bind):
                raise Fail(f"app {lem}: hyp `{rd(p)}` vs {hn}")
        for p, x, hn in zip(leaves, xs, hs):
            if not DB.match(p, x, bind):
                raise Fail(f"app {lem}: `{rd(p)}` vs {hn} `{rd(x)}`")
        if f:
            if not DB.match(cons, wff(f), bind):
                raise Fail(f"app {lem}: consequent `{rd(cons)}` vs `{f}`")
        missing = [v for v in amap if v not in bind]
        if missing:
            raise Fail(f"app {lem}: unbound {missing}")
        inst = rd(DB.instantiate(sp, bind))
        li = self(lem, *h, f=inst)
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
    if any("u e. _V , v e. _V" in st[3] for st in P.steps):
        dv = list(dv or []) + ["$d u v $."]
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


EXTRA = {}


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
            if rd(F) in EXTRA:
                s = EXTRA[rd(F)](self, A)
            elif rd(F) == "LVar":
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
        if s is None and t[0] == "cfv" and rd(t[1]["F"]).startswith(ITPRE):
            f = rd(t[1]["F"])
            a = f[f.index("( NN0 X. { ") + 11:-6]
            s = P.app("lcditercl", self.nn(a), self.nn(rd(t[1]["A"])),
                      f=f"{e} e. NN0")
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


# Notation.

SEQ = ("seq 0 ( ( x e. _V , y e. _V |-> ( ( LVar ` 1 ) LApp x ) ) , "
       "( NN0 X. { ( LVar ` 0 ) } ) )")
SH = f"|- S = {SEQ}"


def iterseq(F, X):
    return (f"seq 0 ( ( x e. _V , y e. _V |-> ( {F} LApp x ) ) , "
            f"( NN0 X. {{ {X} }} ) )")


TSEQ = iterseq("F", "X")
TH = f"|- T = {TSEQ}"


def var(n):
    return f"( LVar ` {n} )"


def LL(t, c):
    return f"( ( LLift ` {t} ) ` {c} )"


def LS(k, t, u):
    return f"( {k} ( LSub ` {t} ) {u} )"


def B(n, S="S"):
    return f"( {S} ` {n} )"


def dvs(vs, bound="i j"):
    return ["$d x y $."] + [f"$d {bound} {v} $." for v in vs]


def nind(P, ph, tmpl, A, base, step):
    """Induction on ` i ` with ~ nn0indd .  ` base(c) ` proves
    ` ( ph -> tmpl(0) ) ` , ` step(c, ih) ` proves ` tmpl(j + 1) ` under
    ` ( ( ph /\\ j e. NN0 ) /\\ tmpl(j) ) ` .  Returns the step
    ` ( ( ph /\\ A e. NN0 ) -> tmpl(A) ) ` ."""
    hs = [eqhyp(P, "i", v, tmpl) for v in ("0", "j", "( j + 1 )", A)]
    b = base(Ctx(P, ph))
    th = subst(tmpl, "i", "j")
    K2 = f"( ( {ph} /\\ j e. NN0 ) /\\ {th} )"
    c = Ctx(P, K2)
    s = step(c, c.h(th))
    return P("nn0indd", *hs, b, s)


def nfinal(P, K, res, A):
    """From ` ( ( K /\\ A e. NN0 ) -> X ) ` get ` ( K -> X ) ` ."""
    i = P("id", f=f"( {K} -> {K} )")
    return P("syl2anc", i, P.hyp(K, f"{A} e. NN0"), res)


def body0(c, S="S", hy="h"):
    """` ( K -> ( S ` 0 ) = ( LVar ` 0 ) ) ` ."""
    P = c.P
    return P("a1i", P("lnumbody0", hy),
             f=f"( {c.K} -> ( {S} ` 0 ) = ( LVar ` 0 ) )")


def bodysuc(c, n, hy="h"):
    return c.P.app("lnumbodysuc", c.nn(n), h=[hy])


def bodycl(c, A, S="S", hy="h"):
    return c.P.app("lnumbodycl", c.nn(A), h=[hy])



def seqnn(c, A):
    """Closure of the body written with ` seq ` ."""
    return c.P.app("lnumbodycl", c.nn(A), h=[eqseq(c.P)])


def lnumv(c, n):
    """` ( K -> ( LNum ` n ) = ( LAbs ` ( LAbs ` ( SEQ ` n ) ) ) ) ` ."""
    return c.P.app("lnumval", c.nn(n), f=f"( LNum ` {n} ) = ( LAbs ` "
                   f"( LAbs ` ( {SEQ} ` {n} ) ) )")


def svlt(c, n, k, u, s):
    return c.P.app("lsubvarlt", c.nn(n), c.nn(k), c.nn(u), s)


def sveq(c, k, u):
    return c.P.app("lsubvareq", c.nn(k), c.nn(u))


def eqseq(P):
    return P("eqid", f=f"{SEQ} = {SEQ}")


def eqid(P, X):
    return P("eqid", f=f"{X} = {X}")


def lnumnn(c, A):
    return c.P.app("lnumcl", c.nn(A))




EXTRA["LNum"] = lambda c, A: c.P.app("lnumcl", c.nn(A))
RS = "( t* ` LBeta )"
RP = "( t* ` LPar )"


def lb(a):
    return f"( LAbs ` {a} )"


def ap(a, b):
    return f"( {a} LApp {b} )"


def sb(a, b):
    return LS("0", a, b)


def closed(P, ref, *hs, f=None):
    """A closed instance of ` ref ` , discharging a conjunctive antecedent
    with the closed steps ` hs ` ."""
    s = P(ref, f=f)
    if not hs:
        return s
    return P("ax-mp", conj(P, *hs), s) if len(hs) == 1 else s


def conj(P, *hs):
    cur = hs[0]
    for h in hs[1:]:
        cur = P("pm3.2i", cur, h)
    return cur


def relv(P, R):
    """` ( R e. _V /\\ Rel R ) ` for ` LBeta ` or ` LPar ` ."""
    ex = {"LBeta": "lbetaex", "LPar": "lparex"}[R]
    rl = {"LBeta": "lbetarel", "LPar": "lparrel"}[R]
    return P("pm3.2i", P(ex), P(rl))


def dmb(P, X, v="y"):
    """` ( X e. dom LBeta <-> E. v X LBeta v ) ` ."""
    s = P("releldmb", f=f"( Rel LBeta -> ( {X} e. dom LBeta <-> "
          f"E. {v} {X} LBeta {v} ) )")
    return P("ax-mp", P("lbetarel"), s)


def gen3(P, s, x="x", y="y", z="z"):
    """From a closed step get ` A. x A. y A. z ` of it."""
    g = P("ax-gen", s, f=f"A. {z} {P.f(s)}")
    return P("gen2", g, f=f"A. {x} A. {y} A. {z} {P.f(s)}")




# Iterated complete development.

ITPRE = "seq 0 ( ( u e. _V , v e. _V |-> ( LCd ` u ) ) ,"


def CD(a, k):
    """` CD(a,k) ` , the ` k ` -fold iterate of ` LCd ` at ` a ` ."""
    return (f"( seq 0 ( ( u e. _V , v e. _V |-> ( LCd ` u ) ) , "
            f"( NN0 X. {{ {a} }} ) ) ` {k} )")


EXTRA["LCd"] = lambda c, A: c.P.app("lcdcl", c.nn(A))


def rxp(P, C, R="LBeta"):
    """Proves ` ( C -> ( R e. _V /\\ Rel R ) ) ` ."""
    s = relv(P, R)
    return P("a1i", s, f=f"( {C} -> {P.f(s)} )")


def rpcl(P, c, s, side):
    """From ` ( K -> X RP Y ) ` get ` ( K -> X e. NN0 ) ` (side 1) or
    ` ( K -> Y e. NN0 ) ` (side 2)."""
    eq = P.a1(c.K, "lparsrtrcl")
    a, _, b = rel(P, s)
    r = P.rw(s, [eq])
    return P.app("lbetascl1" if side == 1 else "lbetascl2", r)


def lcdf():
    P = Pf()
    s1 = P("lcdcl", f="( x e. NN0 -> ( LCd ` x ) e. NN0 )")
    g = P("rgen", s1)
    b = P("ffnfv", f="( LCd : NN0 --> NN0 <-> ( LCd Fn NN0 /\\ "
          "A. x e. NN0 ( LCd ` x ) e. NN0 ) )")
    P("mpbir2an", P("lcdfn"), g, b)
    thm("lcdf", "The complete development is a function from terms to "
        "terms.", "|- LCd : NN0 --> NN0", P, infra=True)


def lcditercl():
    P = Pf()
    s = P("pritercl", f=f"( ( LCd : NN0 --> NN0 /\\ A e. NN0 /\\ K e. NN0 ) "
          f"-> {CD('A', 'K')} e. NN0 )")
    P("mp3an1", P("lcdf"), s)
    thm("lcditercl", "The iterated complete development of a term is a "
        "term.  An instance of ~ pritercl .",
        f"|- ( ( A e. NN0 /\\ K e. NN0 ) -> {CD('A', 'K')} e. NN0 )", P,
        infra=True)


def lcditer0():
    P = Pf()
    P("priterval0", f=f"( A e. NN0 -> {CD('A', '0')} = A )")
    thm("lcditer0", "The zeroth iterate of the complete development is the "
        "term itself.  An instance of ~ priterval0 .",
        f"|- ( A e. NN0 -> {CD('A', '0')} = A )", P, infra=True)


def lcditersuc():
    P = Pf()
    f = (f"( K e. NN0 -> {CD('A', '( K + 1 )')} = "
         f"( LCd ` {CD('A', 'K')} ) )")
    P("pritervalsuc", f=f)
    thm("lcditersuc", "The successor iterate of the complete development.  "
        "An instance of ~ pritervalsuc .", "|- " + f, P, infra=True)


def lparcdself():
    P = Pf()
    P("syl", P("lparrefl", f="( A e. NN0 -> A LPar A )"),
      P("lparcd", f="( A LPar A -> A LPar ( LCd ` A ) )"))
    thm("lparcdself", "A term reduces in parallel to its complete "
        "development, by ~ lparcd and ~ lparrefl .",
        "|- ( A e. NN0 -> A LPar ( LCd ` A ) )", P, infra=True)


def lbetascd():
    P = Pf()
    s = P("ssbri", P("lparsslbetas"),
          f=f"( A LPar ( LCd ` A ) -> A {RS} ( LCd ` A ) )")
    P("syl", P("lparcdself", f="( A e. NN0 -> A LPar ( LCd ` A ) )"), s)
    thm("lbetascd", "A term reduces in several beta steps to its complete "
        "development.",
        f"|- ( A e. NN0 -> A {RS} ( LCd ` A ) )", P, infra=True)


def lbetascditer():
    P = Pf()
    tmpl = f"A {RS} {CD('A', 'i')}"

    def base(c):
        e0 = P.app("lcditer0", c.nn("A"), f=f"{CD('A', '0')} = A")
        r = P.app("lbetasrefl", c.nn("A"))
        return P.rwr(r, subst(tmpl, "i", "0"), [e0])

    def step(c, ih):
        X = CD("A", "j")
        st = P.app("lbetascd", c.nn(X))
        t = P.app("lbetastr", ih, st)
        e = P.app("lcditersuc", c.nn("j"),
                  f=f"{CD('A', '( j + 1 )')} = ( LCd ` {X} )")
        return P.rwr(t, subst(tmpl, "i", "( j + 1 )"), [e])
    nind(P, "A e. NN0", tmpl, "K", base, step)
    thm("lbetascditer", "A term reduces in several beta steps to every "
        "iterate of its complete development.  Proved by induction from ~ "
        "lbetascd .",
        f"|- ( ( A e. NN0 /\\ K e. NN0 ) -> A {RS} {CD('A', 'K')} )", P,
        dv=["$d i j A $.", "$d i j K $.", "$d i j u v $."], infra=True)


def lcdmono():
    P = Pf()
    P("syl", P("lparcd", f="( A LPar B -> B LPar ( LCd ` A ) )"),
      P("lparcd", f="( B LPar ( LCd ` A ) -> ( LCd ` A ) LPar "
        "( LCd ` B ) )"))
    thm("lcdmono", "The complete development is monotone for parallel "
        "reduction.  Applies ~ lparcd twice.",
        "|- ( A LPar B -> ( LCd ` A ) LPar ( LCd ` B ) )", P, infra=True)


def lparscdmono():
    P = Pf()
    s = P("lcdmono", f="( x LPar y -> ( LCd ` x ) LPar ( LCd ` y ) )")
    g = P("gen2", s, f=f"A. x A. y {P.f(s)}")
    c0 = P("3pm3.2i", relv(P, "LPar"), relv(P, "LPar"), g)
    K = f"A {RP} B"
    D = "( dom LPar u. ran LPar )"
    m = P("rtrclimg", f=f"( ( {P.f(c0)} /\\ ( {K} /\\ ( LCd ` A ) e. {D} "
          f") ) -> ( LCd ` A ) {RP} ( LCd ` B ) )")
    m2 = P("mpan", c0, m)
    c = Ctx(P, K)
    hk = c.h(K)
    c.reg("A", rpcl(P, c, hk, 1))
    r = P.app("lparrefl", c.nn("( LCd ` A )"))
    d = P.app("releldm", P.a1(K, "lparrel"), r)
    u = P.app("elun1", d, f=f"( LCd ` A ) e. {D}")
    P("syl", P("jca", hk, u), m2)
    thm("lparscdmono", "The complete development is monotone for parallel "
        "reduction in several steps.  Lifts ~ lcdmono with ~ rtrclimg .",
        f"|- ( {K} -> ( LCd ` A ) {RP} ( LCd ` B ) )", P,
        dv=["$d x y A $.", "$d x y B $."], infra=True)


def lparscd():
    P = Pf()
    K = f"A {RP} B"
    c = Ctx(P, K)
    hk = c.h(K)
    c.reg("A", rpcl(P, c, hk, 1))
    c.reg("B", rpcl(P, c, hk, 2))
    ph = f"E. k e. NN0 i {RP} {CD('A', 'k')}"
    ps, th = subst(ph, "i", "x"), subst(ph, "i", "j")
    h1 = P.a1(K, "lparrel")
    h4 = eqhyp(P, "i", "A", ph)
    h5 = eqhyp(P, "i", "x", ph)
    h6 = eqhyp(P, "i", "j", ph)
    h7 = eqhyp(P, "x", "B", ps)
    # Base: k = 0.
    body0 = f"A {RP} {CD('A', 'k')}"
    rA = P.app("rtrclbr1", rxp(P, K, "LPar"), P.app("lparrefl", c.nn("A")))
    e0 = P.app("lcditer0", c.nn("A"), f=f"{CD('A', '0')} = A")
    r0 = P.rwr(rA, subst(body0, "k", "0"), [e0])
    h8 = P.app("rspcev", c.nn("0"), r0, h=[eqhyp(P, "k", "0", body0)])
    # Step.
    K2 = f"( {K} /\\ j LPar x )"
    K3 = f"( ( {K2} /\\ m e. NN0 ) /\\ j {RP} {CD('A', 'm')} )"
    d = Ctx(P, K3)
    X = CD("A", "m")
    a = P.app("lparscdmono", d.h(f"j {RP} {X}"))
    e = P.app("lcditersuc", d.h("m e. NN0"),
              f=f"{CD('A', '( m + 1 )')} = ( LCd ` {X} )")
    a2 = P.rwr(a, f"( LCd ` j ) {RP} {CD('A', '( m + 1 )')}", [e])
    b = P.app("lparcd", d.h("j LPar x"))
    r = P.app("rtrclstepl", rxp(P, K3, "LPar"), b, a2)
    bodyx = f"x {RP} {CD('A', 'k')}"
    w = P.app("rspcev", d.nn("( m + 1 )"), r,
              h=[eqhyp(P, "k", "( m + 1 )", bodyx)], f=ps)
    r1 = P("rexlimdva", P("ex", w))
    bodyj = f"j {RP} {CD('A', 'k')}"
    cb = P("cbvrexvw", eqhyp(P, "k", "m", bodyj),
           f=f"( {th} <-> E. m e. NN0 {subst(bodyj, 'k', 'm')} )")
    r2 = P("biimtrid", cb, r1)
    h9 = P("ex", r2)
    ind = P("rtrclind", h1, c.nn("A"), c.nn("B"), h4, h5, h6, h7, h8, h9)
    P("mpd", hk, ind)
    thm("lparscd", "If a term reduces to ` B ` by parallel reduction in "
        "several steps, then ` B ` reduces in several parallel steps to "
        "some iterate of the complete development of the term.  Proved by "
        "induction with ~ rtrclind from ~ lparcd and ~ lparscdmono .",
        f"|- ( {K} -> E. k e. NN0 B {RP} {CD('A', 'k')} )", P,
        dv=["$d i j k m x A $.", "$d i j k m x B $.", "$d i j k m x u v $."],
        infra=True)


def lbetascdex():
    P = Pf()
    K = f"A {RS} B"
    c = Ctx(P, K)
    eq = P.a1(K, "lparsrtrcl")
    hb = P.rwr(c.h(K), f"A {RP} B", [eq])
    s = P.app("lparscd", hb,
              f=f"E. k e. NN0 B {RP} {CD('A', 'k')}")
    P.rw(s, [eq])
    thm("lbetascdex", "If a term reduces to ` B ` in several beta steps, "
        "then ` B ` reduces to some iterate of the complete development of "
        "the term.  From ~ lparscd and ~ lparsrtrcl .",
        f"|- ( {K} -> E. k e. NN0 B {RS} {CD('A', 'k')} )", P,
        dv=["$d k A $.", "$d k B $.", "$d k u v $."], infra=True)


def lbetanfcd():
    P = Pf()
    K = f"( A {RS} B /\\ -. B e. dom LBeta )"
    c = Ctx(P, K)
    ex = P.app("lbetascdex", c.h(f"A {RS} B"),
               f=f"E. k e. NN0 B {RS} {CD('A', 'k')}")
    X = CD("A", "k")
    K3 = f"( ( {K} /\\ k e. NN0 ) /\\ B {RS} {X} )"
    d = Ctx(P, K3)
    n = P.app("rtrclndm", rxp(P, K3), d.h(f"B {RS} {X}"),
              d.h("-. B e. dom LBeta"))
    s = P("eqcomd", n)
    r = P("reximdva", P("ex", s))
    P("mpd", ex, r)
    thm("lbetanfcd", "Normalization by complete developments:  if a term "
        "reduces in several beta steps to a normal form, then some iterate "
        "of the complete development of the term is that normal form.",
        f"|- ( {K} -> E. k e. NN0 {X} = B )", P,
        dv=["$d k A $.", "$d k B $.", "$d k u v $."], infra=True)


def lbetanfcdb():
    P = Pf()
    K = "( A e. NN0 /\\ -. B e. dom LBeta )"
    X = CD("A", "k")
    K1 = f"( {K} /\\ A {RS} B )"
    c1 = Ctx(P, K1)
    f1 = P("ex", P.app("lbetanfcd", c1.h(f"A {RS} B"),
                       c1.h("-. B e. dom LBeta"),
                       f=f"E. k e. NN0 {X} = B"))
    K3 = f"( ( {K} /\\ k e. NN0 ) /\\ {X} = B )"
    d = Ctx(P, K3)
    s = P.app("lbetascditer", d.h("A e. NN0"), d.h("k e. NN0"),
              f=f"A {RS} {X}")
    t = P.rw(s, [d.h(f"{X} = B")])
    f2 = P("rexlimdva", P("ex", t))
    P("impbid", f1, f2)
    thm("lbetanfcdb", "A term reduces in several beta steps to a normal "
        "form exactly when some iterate of its complete development is that "
        "normal form.",
        f"|- ( {K} -> ( A {RS} B <-> E. k e. NN0 {X} = B ) )", P,
        dv=["$d k A $.", "$d k B $.", "$d k u v $."], infra=True)


def lcdnf():
    P = Pf()
    K = "( B e. NN0 /\\ -. B e. dom LBeta )"
    c = Ctx(P, K)
    s = P.app("lbetascd", c.h("B e. NN0"))
    n = P.app("rtrclndm", rxp(P, K), s, c.h("-. B e. dom LBeta"))
    P("eqcomd", n)
    thm("lcdnf", "A normal form is fixed by the complete development.",
        f"|- ( {K} -> ( LCd ` B ) = B )", P, infra=True)


def lcditernf():
    P = Pf()
    XK = CD("A", "K")
    H = f"( {XK} = B /\\ -. B e. dom LBeta )"
    ph = f"( ( A e. NN0 /\\ K e. NN0 ) /\\ {H} )"
    tmpl = f"{CD('A', '( K + i )')} = B"

    def regb(c):
        b = P.rw(c.nn(XK), [c.h(f"{XK} = B")])
        c.reg("B", b)

    def base(c):
        e = c.calc(CD("A", "( K + 0 )"), [P("addridd", c.cc("K"))])
        return P("eqtrd", e, c.h(f"{XK} = B"))

    def step(c, ih):
        regb(c)
        Y = CD("A", "( K + j )")
        a = P("eqcomd", P("addassd", c.cc("K"), c.cc("j"), c.cc("1")))
        e1 = c.calc(CD("A", "( K + ( j + 1 ) )"), [a])
        e2 = P.app("lcditersuc", c.nn("( K + j )"),
                   f=f"{CD('A', '( ( K + j ) + 1 )')} = ( LCd ` {Y} )")
        e3 = P.cong(c.K, f"( LCd ` {Y} )", [ih])
        e4 = P.app("lcdnf", c.nn("B"), c.h("-. B e. dom LBeta"))
        return c.P.eqs(e1, e2, e3, e4)
    res = nind(P, ph, tmpl, "( J - K )", base, step)
    Kf = (f"( ( A e. NN0 /\\ K e. NN0 /\\ J e. ( ZZ>= ` K ) ) /\\ {H} )")
    c = Ctx(P, Kf)
    p1 = P("jca", P("jca", c.h("A e. NN0"), c.h("K e. NN0")), c.h(H))
    hj = c.h("J e. ( ZZ>= ` K )")
    jk = P.app("uznn0sub", hj)
    r = P("syl2anc", p1, jk, res)
    jc = P.app("eluzelcn", hj)
    pe = P("pncan3d", c.cc("K"), jc)
    P.rw(r, [pe])
    thm("lcditernf", "Once an iterate of the complete development is a "
        "normal form, all later iterates are equal to it.  Proved by "
        "induction from ~ lcdnf .",
        f"|- ( {Kf} -> {CD('A', 'J')} = B )", P,
        dv=["$d i j A $.", "$d i j B $.", "$d i j J $.", "$d i j K $.",
            "$d i j u v $."], infra=True)


lcdf()
lcditercl()
lcditer0()
lcditersuc()
lparcdself()
lbetascd()
lbetascditer()
lcdmono()
lparscdmono()
lparscd()
lbetascdex()
lbetanfcd()
lbetanfcdb()
lcdnf()
lcditernf()
