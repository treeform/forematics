"""Church-Rosser theorem for beta reduction and normal forms.

The proof engine is copied from ` agent_carith.py ` (itself from
` agent_cterm.py ` ).
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "lpardiamond"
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


# Beta reduction and parallel reduction.

def lbetasslpar():
    P = Pf()
    K = "( x e. NN0 /\\ y e. NN0 )"
    c = Ctx(P, K)
    rx = P.app("lparrefl", c.nn("x"))
    ry = P.app("lparrefl", c.nn("y"))
    b1 = P.app("lparbeta2", rx, ry)
    b2 = P.a1(K, "lparabs2",
              f="( x LPar y -> ( LAbs ` x ) LPar ( LAbs ` y ) )")
    K3 = f"( ( {K} /\\ x LPar y ) /\\ z e. NN0 )"
    c3 = Ctx(P, K3)
    hxy = c3.h("x LPar y")
    rz = P.app("lparrefl", c3.nn("z"))
    a1 = P.app("lparapp2", hxy, rz)
    a2 = P.app("lparapp2", rz, hxy)
    j = P("jca", a1, a2)
    r = P("ralrimiva", j)
    b3 = P("ex", r)
    t = P("3jca", b1, b2, b3)
    g = P("rgen2", t)
    m = P("lbetamin", f=f"( ( LPar e. _V /\\ {P.f(g)} ) -> LBeta C_ LPar )")
    P("mp2an", P("lparex"), g, m)
    thm("lbetasslpar", "One step beta reduction is contained in parallel "
        "beta reduction.  This is the theorem beta__subset__par__beta of "
        "Nipkow's Isabelle theory ParRed.  Proved with ~ lbetamin .",
        "|- LBeta C_ LPar", P, dv=["$d x y z $."])


def lbetasbeta2():
    P = Pf()
    K = f"( A {RS} B /\\ C {RS} D )"
    c = Ctx(P, K)
    h1 = c.h(f"A {RS} B")
    h2 = c.h(f"C {RS} D")
    s1 = P.app("lbetasabs", h1)
    s2 = P.app("lbetasapp", s1, h2)
    s3 = P.app("lbetasbeta", P.app("lbetascl2", h1),
               P.app("lbetascl2", h2))
    P.app("lbetastr", s2, s3)
    thm("lbetasbeta2", "If the body of an applied abstraction and the "
        "argument reduce in several steps, then the application reduces in "
        "several steps to the substitution of the reduced argument in the "
        "reduced body.",
        f"|- ( {K} -> ( ( LAbs ` A ) LApp C ) {RS} ( 0 ( LSub ` B ) D ) )",
        P)


def lparsslbetas():
    P = Pf()
    K = "( x e. NN0 /\\ y e. NN0 )"
    c = Ctx(P, K)
    b1 = P.app("lbetasrefl", c.nn("( LVar ` x )"))
    b2 = P.a1(K, "lbetasabs",
              f=f"( x {RS} y -> ( LAbs ` x ) {RS} ( LAbs ` y ) )")
    K4 = f"( x {RS} y /\\ z {RS} w )"
    c4 = Ctx(P, K4)
    hxy = c4.h(f"x {RS} y")
    hzw = c4.h(f"z {RS} w")
    j = P("jca", P.app("lbetasapp", hxy, hzw),
          P.app("lbetasbeta2", hxy, hzw))
    j2 = P("a1i", j, f=f"( ( z e. NN0 /\\ w e. NN0 ) -> {P.f(j)} )")
    g = P("rgen2", j2)
    b3 = P("a1i", g, f=f"( {K} -> {P.f(g)} )")
    t = P("3jca", b1, b2, b3)
    gg = P("rgen2", t)
    m = P("lparmin", f=f"( ( {RS} e. _V /\\ {P.f(gg)} ) -> LPar C_ {RS} )")
    P("mp2an", P("fvex", f=f"{RS} e. _V"), gg, m)
    thm("lparsslbetas", "Parallel beta reduction is contained in beta "
        "reduction in several steps.  This is the theorem "
        "par__beta__subset__beta of Nipkow's Isabelle theory ParRed.  "
        "Proved with ~ lparmin .",
        f"|- LPar C_ {RS}", P, dv=["$d w x y z $."])


def lparsrtrcl():
    P = Pf()
    a = relv(P, "LBeta")
    b = relv(P, "LPar")
    s = P("pm3.2i", P("lbetasslpar"), P("lparsslbetas"))
    h = P("3pm3.2i", a, b, s)
    m = P("rtrclsub", f=f"( {P.f(h)} -> {RP} = {RS} )")
    P("ax-mp", h, m)
    thm("lparsrtrcl", "Parallel beta reduction and one step beta reduction "
        "have the same reflexive-transitive closure, by ~ lbetasslpar , ~ "
        "lparsslbetas and ~ rtrclsub .  This is the theorem "
        "beta__star__eq__par__star of Nipkow's Isabelle theory ParRed.",
        f"|- {RP} = {RS}", P)


def lbetacr():
    P = Pf()
    d1 = P("lpardiamond", f="( ( x LPar y /\\ x LPar z ) -> "
           "E. w e. NN0 ( y LPar w /\\ z LPar w ) )")
    d2 = P("rexex", f="( E. w e. NN0 ( y LPar w /\\ z LPar w ) -> "
           "E. w ( y LPar w /\\ z LPar w ) )")
    d3 = P("syl", d1, d2)
    g = gen3(P, d3)
    h = P("pm3.2i", relv(P, "LPar"), g)
    m = P("rtrcldiamond", f=f"( {P.f(h)} -> ( ( A {RP} B /\\ A {RP} C ) "
          f"-> E. d ( B {RP} d /\\ C {RP} d ) ) )")
    dia = P("ax-mp", h, m)
    K = f"( A {RS} B /\\ A {RS} C )"
    c = Ctx(P, K)
    eq = P.a1(K, "lparsrtrcl")
    hb = P.rwr(c.h(f"A {RS} B"), f"A {RP} B", [eq])
    hc = P.rwr(c.h(f"A {RS} C"), f"A {RP} C", [eq])
    e1 = P("syl2anc", hb, hc, dia)
    e2 = P.rw(e1, [eq])
    X = f"( B {RS} d /\\ C {RS} d )"
    g1 = P("simpr", f=f"( {X} -> C {RS} d )")
    g2 = P("syl", g1, P("lbetascl2", f=f"( C {RS} d -> d e. NN0 )"))
    g3 = P("ancri", g2)
    g4 = P("eximi", g3, f=f"( E. d {X} -> E. d ( d e. NN0 /\\ {X} ) )")
    g5 = P("df-rex", f=f"( E. d e. NN0 {X} <-> E. d ( d e. NN0 /\\ {X} ) )")
    g6 = P("sylibr", g4, g5)
    P("syl", e2, g6)
    thm("lbetacr", "The Church-Rosser theorem, the confluence of beta "
        "reduction:  two terms obtained from the same term by beta "
        "reduction in several steps reduce to a common term.  This is the "
        "theorem confluent__beta of Nipkow's Isabelle theory ParRed, "
        "proved from the diamond property ~ lpardiamond of parallel "
        "reduction with ~ rtrcldiamond and ~ lparsrtrcl .",
        f"|- ( {K} -> E. d e. NN0 {X} )", P,
        dv=["$d d w x y z $.", "$d d w x y z A $.", "$d d w x y z B $.",
            "$d d w x y z C $."])


def lbetanfuniq():
    P = Pf()
    d1 = P("lbetacr", f=f"( ( x {RS} y /\\ x {RS} z ) -> "
           f"E. w e. NN0 ( y {RS} w /\\ z {RS} w ) )")
    d2 = P("rexex", f=f"( E. w e. NN0 ( y {RS} w /\\ z {RS} w ) -> "
           f"E. w ( y {RS} w /\\ z {RS} w ) )")
    g = gen3(P, P("syl", d1, d2))
    h = P("pm3.2i", relv(P, "LBeta"), g)
    K = (f"( ( A {RS} B /\\ -. B e. dom LBeta ) /\\ "
         f"( A {RS} C /\\ -. C e. dom LBeta ) )")
    m = P("rtrclnf", f=f"( ( {P.f(h)} /\\ {K} ) -> B = C )")
    P("mpan", h, m)
    thm("lbetanfuniq", "Uniqueness of normal forms:  a term reduces in "
        "several steps to at most one term that cannot be reduced further.  "
        "This follows from the Church-Rosser theorem ~ lbetacr with ~ "
        "rtrclnf .",
        f"|- ( {K} -> B = C )", P,
        dv=["$d w x y z $.", "$d w x y z A $.", "$d w x y z B $.",
            "$d w x y z C $."])


# Normal forms.

def lbetanfvar():
    P = Pf()
    K = "N e. NN0"
    c = Ctx(P, K)
    s = P.app("lbetavar", c.nn("N"), f="-. ( LVar ` N ) LBeta y")
    a = P("alrimiv", s, f="( N e. NN0 -> A. y -. ( LVar ` N ) LBeta y )")
    b = P("sylib", a, P("alnex", f="( A. y -. ( LVar ` N ) LBeta y <-> "
                        "-. E. y ( LVar ` N ) LBeta y )"))
    P("sylnibr", b, dmb(P, "( LVar ` N )"))
    thm("lbetanfvar", "A variable is a normal form:  it does not reduce "
        "in one step.",
        "|- ( N e. NN0 -> -. ( LVar ` N ) e. dom LBeta )", P,
        dv=["$d y N $."])


def fromdm(P, c, X, inner):
    """From ` ( K -> X e. dom LBeta ) ` and ` inner(c2) ` proving ` G `
    under ` ( K /\\ X LBeta y ) ` get ` ( K -> G ) ` ."""
    ex = P("sylib", c.h(f"{X} e. dom LBeta"), dmb(P, X))
    K2 = f"( {c.K} /\\ {X} LBeta y )"
    s = inner(Ctx(P, K2))
    G = P.cons(s)
    e = P("exlimdv", P("ex", s),
          f=f"( {c.K} -> ( E. y {X} LBeta y -> {G} ) )")
    return P("mpd", ex, e)


def indm(P, c, s):
    """From ` ( K -> X LBeta Y ) ` get ` ( K -> X e. dom LBeta ) ` ."""
    return P.app("releldm", P.a1(c.K, "lbetarel"), s)


def lbetanfabs():
    P = Pf()
    A = "( LAbs ` A )"

    def fwd(c2):
        inv = P.app("lbetaabsinv", c2.nn("A"), c2.h(f"{A} LBeta y"),
                    f="E. b e. NN0 ( A LBeta b /\\ y = ( LAbs ` b ) )")
        K3 = (f"( ( {c2.K} /\\ b e. NN0 ) /\\ "
              f"( A LBeta b /\\ y = ( LAbs ` b ) ) )")
        c3 = Ctx(P, K3)
        r = indm(P, c3, c3.h("A LBeta b"))
        return P("mpd", inv, P("rexlimdva", P("ex", r)))

    def bwd(c2):
        h = c2.h("A LBeta y")
        s = P.app("lbetaabs", c2.nn("A"), P.app("lbetacl2", h), h)
        return indm(P, c2, s)
    c1 = Ctx(P, f"( A e. NN0 /\\ {A} e. dom LBeta )")
    f1 = P("ex", fromdm(P, c1, A, fwd))
    c1 = Ctx(P, "( A e. NN0 /\\ A e. dom LBeta )")
    f2 = P("ex", fromdm(P, c1, "A", bwd))
    P("impbid", f1, f2)
    thm("lbetanfabs", "An abstraction reduces in one step exactly when "
        "its body does.  Hence the abstraction of a normal form is a normal "
        "form.",
        f"|- ( A e. NN0 -> ( {A} e. dom LBeta <-> A e. dom LBeta ) )", P,
        dv=["$d b y A $."])


def lbetanfvarapp():
    P = Pf()
    V = "( LVar ` N )"
    X = f"( {V} LApp A )"
    K0 = "( N e. NN0 /\\ A e. NN0 )"

    def fwd(c2):
        G = "A e. dom LBeta"
        h = c2.h(f"{X} LBeta y")
        inv = P.app(
            "lbetaappinv", c2.nn(V), c2.nn("A"), h,
            f=(f"( E. a e. NN0 ( {V} = ( LAbs ` a ) /\\ y = ( 0 ( LSub ` a "
               f") A ) ) \\/ E. a e. NN0 ( {V} LBeta a /\\ y = ( a LApp A ) "
               f") \\/ E. b e. NN0 ( A LBeta b /\\ y = ( {V} LApp b ) ) )"))

        def case(body, fn):
            K3 = f"( ( {c2.K} /\\ {body[0]} e. NN0 ) /\\ {body[1]} )"
            c3 = Ctx(P, K3)
            return P("rexlimdva", P("ex", fn(c3)))

        def c1(c3):
            ne = P.app("lvarneabs", c3.nn("N"), c3.nn("a"))
            return P("pm2.21dd", c3.h(f"{V} = ( LAbs ` a )"),
                     P("neneqd", ne), f=f"( {c3.K} -> {G} )")

        def c2f(c3):
            n = P.app("lbetavar", c3.nn("N"), f=f"-. {V} LBeta a")
            return P("pm2.21dd", c3.h(f"{V} LBeta a"), n,
                     f=f"( {c3.K} -> {G} )")

        def c3f(c3):
            return indm(P, c3, c3.h("A LBeta b"))
        j1 = case(("a", f"( {V} = ( LAbs ` a ) /\\ y = ( 0 ( LSub ` a ) "
                   "A ) )"), c1)
        j2 = case(("a", f"( {V} LBeta a /\\ y = ( a LApp A ) )"), c2f)
        j3 = case(("b", f"( A LBeta b /\\ y = ( {V} LApp b ) )"), c3f)
        return P("mpd", inv, P("3jaod", j1, j2, j3))

    def bwd(c2):
        h = c2.h("A LBeta y")
        s = P.app("lbetaapp2", c2.nn("A"), P.app("lbetacl2", h), h,
                  c2.nn(V))
        return indm(P, c2, s)
    c1 = Ctx(P, f"( {K0} /\\ {X} e. dom LBeta )")
    f1 = P("ex", fromdm(P, c1, X, fwd))
    c1 = Ctx(P, f"( {K0} /\\ A e. dom LBeta )")
    f2 = P("ex", fromdm(P, c1, "A", bwd))
    P("impbid", f1, f2)
    thm("lbetanfvarapp", "A variable applied to a term reduces in one step "
        "exactly when the term does.  Hence a variable applied to a normal "
        "form is a normal form.",
        f"|- ( {K0} -> ( {X} e. dom LBeta <-> A e. dom LBeta ) )", P,
        dv=["$d a b y N $.", "$d a b y A $."])


lbetasslpar()
lbetasbeta2()
lparsslbetas()
lparsrtrcl()
lbetacr()
lbetanfuniq()
lbetanfvar()
lbetanfabs()
lbetanfvarapp()
