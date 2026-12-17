"""Lambda definable functions:  numerals are normal forms, LamFn is a
partial function, first lambda definable functions and composition.

The proof engine is copied from ` agent_ccr.py ` (itself from
` agent_carith.py ` ).
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "lcompred"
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


def mptru(P, e):
    """A closed proof of ` e e. NN0 ` for a constant term ` e ` ."""
    return P("mptru", Ctx(P, "T.").nn(e))


def spec1(P, ral, x, val, vnn):
    """From ` ( K -> A. x e. NN0 body ) ` and ` ( K -> val e. NN0 ) ` get
    ` ( K -> body(val) ) ` with ~ rspcv ."""
    t = P.imp(ral)[1]
    body = rd(t[1]["ph"])
    h = eqhyp(P, x, val, body)
    r = P("rspcv", h, f=f"( {val} e. NN0 -> ( {rd(t)} -> "
          f"{subst(body, x, val)} ) )")
    return P("sylc", vnn, ral, r)


# Numerals are normal forms.

def lnumbodynf():
    P = Pf([("h", SH)])
    tmpl = "-. ( S ` i ) e. dom LBeta"
    hs = [eqhyp(P, "i", v, tmpl) for v in ("0", "j", "( j + 1 )", "N")]
    n0 = P("ax-mp", P("0nn0"), P("lbetanfvar", f="( 0 e. NN0 -> -. "
                                 "( LVar ` 0 ) e. dom LBeta )"))
    bi = P("eleq1i", P("lnumbody0", "h"),
           f="( ( S ` 0 ) e. dom LBeta <-> ( LVar ` 0 ) e. dom LBeta )")
    base = P("mtbir", n0, bi)
    K = "( j e. NN0 /\\ -. ( S ` j ) e. dom LBeta )"
    c = Ctx(P, K)
    c.reg("( S ` j )", bodycl(c, "j"))
    eq = bodysuc(c, "j")
    b = P.app("lbetanfvarapp", c.nn("1"), c.nn("( S ` j )"))
    m = P("mtbird", c.h("-. ( S ` j ) e. dom LBeta"), b)
    s = P.rwr(m, "-. ( S ` ( j + 1 ) ) e. dom LBeta", [eq])
    P("nn0ind", *hs, base, P("ex", s))
    thm("lnumbodynf", "The body of a Church numeral is a normal form.  "
        "Proved by induction with ~ lbetanfvar and ~ lbetanfvarapp .",
        "|- ( N e. NN0 -> -. ( S ` N ) e. dom LBeta )", P, hyps=[("h", SH)],
        dv=dvs(["S", "N"]))


def lnumnf():
    P = Pf()
    K = "N e. NN0"
    c = Ctx(P, K)
    X = f"( {SEQ} ` N )"
    nf = P.app("lnumbodynf", c.nn("N"), h=[eqseq(P)])
    nX = seqnn(c, "N")
    c.reg(X, nX)
    m1 = P("mtbird", nf, P.app("lbetanfabs", nX))
    m2 = P("mtbird", m1, P.app("lbetanfabs", c.nn(lb(X))))
    P.rwr(m2, "-. ( LNum ` N ) e. dom LBeta", [lnumv(c, "N")])
    thm("lnumnf", "A Church numeral is a normal form:  it does not reduce "
        "in one step.", "|- ( N e. NN0 -> -. ( LNum ` N ) e. dom LBeta )",
        P, dv=["$d x y $."])


def lnumred11():
    P = Pf()
    K = (f"( ( M e. NN0 /\\ N e. NN0 ) /\\ ( A {RS} ( LNum ` M ) /\\ "
         f"A {RS} ( LNum ` N ) ) )")
    c = Ctx(P, K)
    u = P.app("lbetanfuniq", c.h(f"A {RS} ( LNum ` M )"),
              P.app("lnumnf", c.nn("M")), c.h(f"A {RS} ( LNum ` N )"),
              P.app("lnumnf", c.nn("N")))
    P("mpbid", u, P.app("lnum11", c.nn("M"), c.nn("N")))
    thm("lnumred11", "A term reduces to at most one Church numeral.  This "
        "follows from the uniqueness of normal forms ~ lbetanfuniq , since "
        "numerals are normal forms by ~ lnumnf .",
        f"|- ( {K} -> M = N )", P)


# The function computed by a term.

FT = "( LamFn ` T )"


def lamfnbr(P, c, t, n, m):
    return P.app("lamfnbr", c.nn(t), f=(
        f"( {n} ( LamFn ` {t} ) {m} <-> ( ( {n} e. NN0 /\\ {m} e. NN0 ) "
        f"/\\ ( {t} LApp ( LNum ` {n} ) ) {RS} ( LNum ` {m} ) ) )"))


def lamfnfun():
    P = Pf()
    K = "T e. NN0"
    c = Ctx(P, K)
    ss = P.app("lamfnss", c.nn("T"))
    r = P("syl", ss, P("relss", f=f"( {FT} C_ ( NN0 X. NN0 ) -> "
                       f"( Rel ( NN0 X. NN0 ) -> Rel {FT} ) )"))
    rl = P("mpi", P("relxp", f="Rel ( NN0 X. NN0 )"), r)
    K2 = f"( {K} /\\ ( x {FT} y /\\ x {FT} z ) )"
    c2 = Ctx(P, K2)
    a = P("mpbid", c2.h(f"x {FT} y"), lamfnbr(P, c2, "T", "x", "y"))
    b = P("mpbid", c2.h(f"x {FT} z"), lamfnbr(P, c2, "T", "x", "z"))
    ny = P("simprd", P("simpld", a))
    nz = P("simprd", P("simpld", b))
    e = P.app("lnumred11", ny, nz, P("simprd", a), P("simprd", b))
    e = P("ex", e)
    G = P.cons(e)
    e = P("alrimiv", e, f=f"( {K} -> A. z {G} )")
    e = P("alrimiv", e, f=f"( {K} -> A. y A. z {G} )")
    e = P("alrimiv", e, f=f"( {K} -> A. x A. y A. z {G} )")
    j = P("jca", rl, e)
    d = P("dffun2", f=f"( Fun {FT} <-> {P.cons(j)} )")
    P("sylibr", j, d)
    thm("lamfnfun", "The relation computed by a lambda term is a function, "
        "because a term reduces to at most one numeral, see ~ lnumred11 .",
        f"|- ( T e. NN0 -> Fun {FT} )", P, dv=["$d x y z T $."])


def lamfnpm():
    P = Pf()
    K = "T e. NN0"
    c = Ctx(P, K)
    fn = P.app("lamfnfun", c.nn("T"))
    ss = P.app("lamfnss", c.nn("T"))
    XP = "( NN0 X. NN0 )"
    d = P("sstrd", P("syl", ss, P("dmss", f=f"( {FT} C_ {XP} -> "
                                  f"dom {FT} C_ dom {XP} )")),
          P.a1(K, "dmxpss", f=f"dom {XP} C_ NN0"))
    r = P("sstrd", P("syl", ss, P("rnss", f=f"( {FT} C_ {XP} -> "
                                  f"ran {FT} C_ ran {XP} )")),
          P.a1(K, "rnxpss", f=f"ran {XP} C_ NN0"))
    P.app("prlempm", fn, d, r)
    thm("lamfnpm", "The function computed by a lambda term is a partial "
        "function on the nonnegative integers.",
        f"|- ( T e. NN0 -> {FT} e. ( NN0 ^pm NN0 ) )", P)


def lamdefss():
    P = Pf()
    K = "( t e. NN0 /\\ x = ( LamFn ` t ) )"
    c = Ctx(P, K)
    pm = P.app("lamfnpm", c.nn("t"))
    s = P.rwr(pm, "x e. ( NN0 ^pm NN0 )", [c.h("x = ( LamFn ` t )")])
    s = P("ex", s)
    r = P("rexlimiv", s, f="( E. t e. NN0 x = ( LamFn ` t ) -> "
          "x e. ( NN0 ^pm NN0 ) )")
    e = P("ellamdef", f="( x e. LamDef <-> E. t e. NN0 x = ( LamFn ` t ) )")
    s = P("sylbi", e, r)
    P("ssriv", s, f="LamDef C_ ( NN0 ^pm NN0 )")
    thm("lamdefss", "Every lambda definable function is a partial function "
        "on the nonnegative integers.", "|- LamDef C_ ( NN0 ^pm NN0 )", P,
        dv=["$d t x $."])


RAL = f"A. n e. NN0 ( T LApp ( LNum ` n ) ) {RS} ( LNum ` ( F ` n ) )"
EQK = f"( T e. NN0 /\\ F : NN0 --> NN0 /\\ {RAL} )"


def lamfneq():
    P = Pf()
    K = EQK
    c = Ctx(P, K)
    hF = c.h("F : NN0 --> NN0")
    relL = P("syl", P.app("lamfnfun", c.nn("T")),
             P("funrel", f=f"( Fun {FT} -> Rel {FT} )"))
    relF = P("syl", P("syl", hF, P("ffun", f="( F : NN0 --> NN0 -> "
                                   "Fun F )")),
             P("funrel", f="( Fun F -> Rel F )"))
    # Forward.
    K2 = f"( {K} /\\ x {FT} y )"
    c2 = Ctx(P, K2)
    a = P("mpbid", c2.h(f"x {FT} y"), lamfnbr(P, c2, "T", "x", "y"))
    nx = c2.reg("x", P("simpld", P("simpld", a)))
    ny = c2.reg("y", P("simprd", P("simpld", a)))
    r1 = spec1(P, c2.h(RAL), "n", "x", nx)
    hF2 = c2.h("F : NN0 --> NN0")
    nfx = P.app("ffvelcdm", hF2, nx)
    e = P.app("lnumred11", nfx, ny, r1, P("simprd", a))
    fb = P.app("fnbrfvb", P.app("ffn", hF2), nx,
               f="( ( F ` x ) = y <-> x F y )")
    fwd = P("ex", P("mpbid", e, fb))
    # Backward.
    K3 = f"( {K} /\\ x F y )"
    c3 = Ctx(P, K3)
    hF3 = c3.h("F : NN0 --> NN0")
    ss = P.app("fssxp", hF3)
    br = P("mpd", c3.h("x F y"), P("ssbrd", ss, f=(
        f"( {K3} -> ( x F y -> x ( NN0 X. NN0 ) y ) )")))
    xy = P("sylib", br, P("brxp", f="( x ( NN0 X. NN0 ) y <-> "
                          "( x e. NN0 /\\ y e. NN0 ) )"))
    nx = P("simpld", xy)
    eq = P("mpd", c3.h("x F y"), P.app("funbrfv", P.app("ffun", hF3),
                                        f="( x F y -> ( F ` x ) = y )"))
    r1 = spec1(P, c3.h(RAL), "n", "x", nx)
    r2 = P.rw(r1, [eq])
    j = P("jca", xy, r2)
    bwd = P("ex", P("mpbird", j, lamfnbr(P, c3, "T", "x", "y")))
    bi = P("impbid", fwd, bwd)
    P("eqbrrdv", relL, relF, bi)
    thm("lamfneq", "A criterion for the function computed by a term:  if "
        "the term applied to every numeral reduces to the numeral of the "
        "value of a total function ` F ` , then it computes ` F ` .",
        f"|- ( {K} -> {FT} = F )", P,
        dv=["$d n x y T $.", "$d n x y F $."])


def lamdeftot():
    P = Pf()
    K = EQK
    c = Ctx(P, K)
    e = P("eqcomd", P.app("lamfneq", c.h("T e. NN0"),
                          c.h("F : NN0 --> NN0"), c.h(RAL)))
    x = exi(P, K, "t", "NN0", "T", "F = ( LamFn ` t )", c.nn("T"), e)
    P("sylibr", x, P("ellamdef", f="( F e. LamDef <-> E. t e. NN0 "
                     "F = ( LamFn ` t ) )"))
    thm("lamdeftot", "A total function is lambda definable when a term "
        "applied to every numeral reduces to the numeral of its value, see "
        "~ lamfneq .", f"|- ( {K} -> F e. LamDef )", P,
        dv=["$d n t $.", "$d n t T $.", "$d n t F $."])


def exi(P, C, var, dom, val, body, vs, bs):
    """From ` ( C -> val e. dom ) ` and ` ( C -> body(val) ) ` get
    ` ( C -> E. var e. dom body ) ` ."""
    C2 = f"( {C} /\\ {var} = {val} )"
    e = P("simpr", f=f"( {C2} -> {var} = {val} )")
    b = P.cong(C2, body, [e])
    return P("rspcedvd", vs, b, bs,
             f=f"( {C} -> E. {var} e. {dom} {body} )")


# First lambda definable functions.

def tot(P, T, F, n, fstep, red, lab, text, dv=None):
    """Proves ` F e. LamDef ` from the closed step ` fstep ` proving
    ` F : NN0 --> NN0 ` and ` red(c) ` proving, under ` n e. NN0 ` , the
    reduction of ` ( T LApp ( LNum ` n ) ) ` to ` ( LNum ` ( F ` n ) ) ` ."""
    c = Ctx(P, f"{n} e. NN0")
    r = P("rgen", red(c))
    h = P("3pm3.2i", mptru(P, T), fstep, r)
    m = P("lamdeftot", f=f"( {P.f(h)} -> {F} e. LamDef )")
    P("ax-mp", h, m)
    thm(lab, text, f"|- {F} e. LamDef", P, dv=dv)


def lamdefid():
    P = Pf()
    T = lb(var("0"))
    F = "( _I |` NN0 )"
    f = P("ax-mp", P("f1oi", f=f"{F} : NN0 -1-1-onto-> NN0"),
          P("f1of", f=f"( {F} : NN0 -1-1-onto-> NN0 -> {F} : NN0 --> NN0 )"))

    def red(c):
        s = P.app("labsvar0red", c.nn("( LNum ` n )"))
        return P.rwr(s, f"( {T} LApp ( LNum ` n ) ) {RS} ( LNum ` "
                     f"( {F} ` n ) )", [P.app("fvresi", c.h("n e. NN0"))])
    tot(P, T, F, "n", f, red, "lamdefid", "The identity function on the "
        "nonnegative integers is lambda definable, computed by the term "
        "` ( LAbs `` ( LVar `` 0 ) ) ` , see ~ labsvar0red .")


def lamdef0():
    P = Pf()
    T = lb("( LNum ` 0 )")
    F = "( NN0 X. { 0 } )"
    f = P("ax-mp", P("0nn0"), P("fconst6g", f=f"( 0 e. NN0 -> {F} : NN0 "
                                "--> NN0 )"))

    def red(c):
        s = P.app("labsnum0red", c.nn("( LNum ` n )"))
        return P.rwr(s, f"( {T} LApp ( LNum ` n ) ) {RS} ( LNum ` "
                     f"( {F} ` n ) )", [P.app("fvconst2g", c.nn("0"),
                                              c.h("n e. NN0"))])
    tot(P, T, F, "n", f, red, "lamdef0", "The constant function zero on the "
        "nonnegative integers is lambda definable, computed by the term "
        "` ( LAbs `` ( LNum `` 0 ) ) ` , see ~ labsnum0red .")


SUCT = ("( LAbs ` ( LAbs ` ( LAbs ` ( ( LVar ` 1 ) LApp ( ( ( LVar ` 2 ) "
        "LApp ( LVar ` 1 ) ) LApp ( LVar ` 0 ) ) ) ) ) )")


def lamdefsuc():
    P = Pf()
    T = SUCT
    F = "( n e. NN0 |-> ( n + 1 ) )"
    mp = P("eqid", f=f"{F} = {F}")
    c0 = Ctx(P, "n e. NN0")
    f = P("fmpti", mp, c0.nn("( n + 1 )"), f=f"{F} : NN0 --> NN0")

    def red(c):
        s = P.app("lnumsucred", c.h("k e. NN0"))
        e1 = P("id", f="( n = k -> n = k )")
        e2 = P("oveq1d", e1, f="( n = k -> ( n + 1 ) = ( k + 1 ) )")
        v = P("fvmpt", e2, mp, P("ovex", f="( k + 1 ) e. _V"),
              f=f"( k e. NN0 -> ( {F} ` k ) = ( k + 1 ) )")
        return P.rwr(s, f"( {T} LApp ( LNum ` k ) ) {RS} ( LNum ` "
                     f"( {F} ` k ) )", [P("syl", c.h("k e. NN0"), v)])
    tot(P, T, F, "k", f, red, "lamdefsuc", "The successor function on the "
        "nonnegative integers is lambda definable, see ~ lnumsucred .",
        dv=["$d k n $."])


def labsnumred():
    P = Pf()
    K = "( K e. NN0 /\\ A e. NN0 )"
    c = Ctx(P, K)
    L = "( LNum ` K )"
    s = P.app("lbetabeta", c.nn(L), c.nn("A"))
    e = P.app("lnumsub", c.nn("K"), c.nn("0"), c.nn("A"))
    s = P.rw(s, [e])
    P.app("lbetasstep", s)
    thm("labsnumred", "A constant function given by a numeral:  the "
        "abstraction of a numeral applied to any term reduces to the "
        "numeral.  This generalizes ~ labsnum0red .",
        f"|- ( {K} -> ( {lb(L)} LApp A ) {RS} {L} )", P)


def lamdefconst():
    P = Pf()
    K = "K e. NN0"
    c = Ctx(P, K)
    T = lb("( LNum ` K )")
    F = "( NN0 X. { K } )"
    f = P.app("fconst6g", c.h(K), f=f"{F} : NN0 --> NN0")
    K2 = f"( {K} /\\ n e. NN0 )"
    c2 = Ctx(P, K2)
    s = P.app("labsnumred", c2.nn("K"), c2.nn("( LNum ` n )"))
    s = P.rwr(s, f"( {T} LApp ( LNum ` n ) ) {RS} ( LNum ` ( {F} ` n ) )",
              [P.app("fvconst2g", c2.nn("K"), c2.h("n e. NN0"))])
    r = P("ralrimiva", s)
    P.app("lamdeftot", c.nn(T), f, r)
    thm("lamdefconst", "Every constant function on the nonnegative "
        "integers is lambda definable, computed by the abstraction of a "
        "numeral, see ~ labsnumred .",
        f"|- ( K e. NN0 -> {F} e. LamDef )", P, dv=["$d n K $."])


# Composition.

def lamdefred():
    P = Pf()
    K = "( F : NN0 --> NN0 /\\ F e. LamDef )"
    c = Ctx(P, K)
    ex = P("sylib", c.h("F e. LamDef"), P("ellamdef", f=(
        "( F e. LamDef <-> E. t e. NN0 F = ( LamFn ` t ) )")))
    K1 = f"( {K} /\\ t e. NN0 )"
    K3 = f"( ( {K1} /\\ F = ( LamFn ` t ) ) /\\ n e. NN0 )"
    c3 = Ctx(P, K3)
    hF = c3.h("F : NN0 --> NN0")
    nn = c3.h("n e. NN0")
    fb = P.app("fnbrfvb", P.app("ffn", hF), nn,
               f="( ( F ` n ) = ( F ` n ) <-> n F ( F ` n ) )")
    br = P("mpbid", P("eqidd", f=f"( {K3} -> ( F ` n ) = ( F ` n ) )"), fb)
    eF = c3.h("F = ( LamFn ` t )")
    br = P.rw(br, [eF])
    L = "( ( LamFn ` t ) ` n )"
    lb_ = P.app("lamfnbr", c3.nn("t"), f=(
        f"( n ( LamFn ` t ) {L} <-> ( ( n e. NN0 /\\ {L} e. NN0 ) /\\ "
        f"( t LApp ( LNum ` n ) ) {RS} ( LNum ` {L} ) ) )"))
    r = P("simprd", P("mpbid", br, lb_))
    r = P.rw(r, [P("eqcomd", eF)])
    r = P("ralrimiva", r)
    r = P("reximdva", P("ex", r))
    P("mpd", ex, r)
    thm("lamdefred", "A total lambda definable function is computed by a "
        "term that applied to every numeral reduces to the numeral of the "
        "value, see ~ lamfnbr .",
        f"|- ( {K} -> E. t e. NN0 A. n e. NN0 ( t LApp ( LNum ` n ) ) {RS} "
        f"( LNum ` ( F ` n ) ) )", P, dv=["$d n t F $."])


def comp(f, g):
    return (f"( LAbs ` ( ( ( LLift ` {g} ) ` 0 ) LApp ( ( ( LLift ` {f} ) "
            f"` 0 ) LApp ( LVar ` 0 ) ) ) )")


def lamdefco():
    P = Pf()
    KF = "( F : NN0 --> NN0 /\\ F e. LamDef )"
    KG = "( G : NN0 --> NN0 /\\ G e. LamDef )"
    K = f"( {KF} /\\ {KG} )"
    RF = f"A. k e. NN0 ( f LApp ( LNum ` k ) ) {RS} ( LNum ` ( F ` k ) )"
    RG = f"A. m e. NN0 ( g LApp ( LNum ` m ) ) {RS} ( LNum ` ( G ` m ) )"
    c = Ctx(P, K)
    eF = P.app("lamdefred", c.h("F : NN0 --> NN0"), c.h("F e. LamDef"),
               f=f"E. f e. NN0 {RF}")
    K2 = f"( ( {K} /\\ f e. NN0 ) /\\ {RF} )"
    c2 = Ctx(P, K2)
    eG = P.app("lamdefred", c2.h("G : NN0 --> NN0"), c2.h("G e. LamDef"),
               f=f"E. g e. NN0 {RG}")
    K4 = f"( ( {K2} /\\ g e. NN0 ) /\\ {RG} )"
    c4 = Ctx(P, K4)
    hF = c4.h("F : NN0 --> NN0")
    hG = c4.h("G : NN0 --> NN0")
    T = comp("f", "g")
    K5 = f"( {K4} /\\ n e. NN0 )"
    c5 = Ctx(P, K5)
    nn = c5.h("n e. NN0")
    hF5 = c5.h("F : NN0 --> NN0")
    nfn = P.app("ffvelcdm", hF5, nn)
    r1 = spec1(P, c5.h(RF), "k", "n", nn)
    r2 = spec1(P, c5.h(RG), "m", "( F ` n )", nfn)
    s = P.app("lcompred", c5.nn("f"), c5.nn("g"), c5.nn("( LNum ` n )"),
              r1, r2)
    e = P.app("fvco3", hF5, nn, f="( ( G o. F ) ` n ) = ( G ` ( F ` n ) )")
    s = P.rwr(s, f"( {T} LApp ( LNum ` n ) ) {RS} ( LNum ` ( ( G o. F ) ` "
              f"n ) )", [e])
    r = P("ralrimiva", s)
    fc = P.app("fco", hG, hF)
    x = P.app("lamdeftot", c4.nn(T), fc, r)
    G0 = "( G o. F ) e. LamDef"
    x = P("rexlimdva", P("ex", x),
          f=f"( {K2} -> ( E. g e. NN0 {RG} -> {G0} ) )")
    x = P("mpd", eG, x)
    x = P("rexlimdva", P("ex", x),
          f=f"( {K} -> ( E. f e. NN0 {RF} -> {G0} ) )")
    P("mpd", eF, x)
    thm("lamdefco", "The composition of two total lambda definable "
        "functions is lambda definable, computed by the term of ~ "
        "lcompred .",
        f"|- ( {K} -> {G0} )", P,
        dv=["$d f g k m n $.", "$d f g k m n F $.", "$d f g k m n G $."])


# A term without normal form and the nowhere defined function.

V0 = var("0")
VV = ap(V0, V0)
W = lb(VV)
OM = ap(W, W)
OMT = lb(LL(OM, "0"))
def mm(s):
    """A term for math mode in a comment, with backticks doubled."""
    return s.replace("`", "``")


OMTEXT = (f"Here ` {mm(W)} ` applies its argument to itself and "
          f"` {mm(OM)} ` is "
          "the term usually called Omega.")


def lomegawnf():
    P = Pf()
    c = Ctx(P, "T.")
    n1 = P.app("lbetanfvar", c.nn("0"))
    m1 = P("mtbird", n1, P.app("lbetanfvarapp", c.nn("0"), c.nn(V0)))
    m2 = P("mtbird", m1, P.app("lbetanfabs", c.nn(VV)))
    P("mptru", m2)
    thm("lomegawnf", "The self application term ` " + mm(W) +
        " ` is a normal form.", f"|- -. {W} e. dom LBeta", P)


def lomegasub():
    P = Pf()
    c = Ctx(P, "T.")
    e1 = P.app("lsubapp", c.nn(V0), c.nn(V0), c.nn("0"), c.nn(W))
    e2 = P.app("lsubvareq", c.nn("0"), c.nn(W))
    P("mptru", P.rw(e1, [e2]))
    thm("lomegasub", "Substituting the self application term ` " + mm(W) +
        " ` in its own body gives the term Omega.",
        f"|- {sb(VV, W)} = {OM}", P)


def lomegabeta():
    P = Pf()
    c = Ctx(P, "T.")
    s = P.app("lbetabeta", c.nn(VV), c.nn(W))
    s = P.rw(s, [P.a1("T.", "lomegasub")])
    P("mptru", s)
    thm("lomegabeta", "The term Omega reduces in one step to itself.  "
        + OMTEXT, f"|- {OM} LBeta {OM}", P)


def lomegainv():
    P = Pf()
    K = f"{OM} LBeta B"
    c = Ctx(P, K)
    G = f"B = {OM}"
    inv = P.app("lbetaappinv", c.nn(W), c.nn(W), c.h(K), f=(
        f"( E. a e. NN0 ( {W} = ( LAbs ` a ) /\\ B = ( 0 ( LSub ` a ) {W} "
        f") ) \\/ E. a e. NN0 ( {W} LBeta a /\\ B = ( a LApp {W} ) ) \\/ "
        f"E. b e. NN0 ( {W} LBeta b /\\ B = ( {W} LApp b ) ) )"))

    def case(v, body, fn):
        K3 = f"( ( {K} /\\ {v} e. NN0 ) /\\ {body} )"
        c3 = Ctx(P, K3)
        return P("rexlimdva", P("ex", fn(c3)))

    def c1(c3):
        eqa = P("mpbid", c3.h(f"{W} = ( LAbs ` a )"),
                P.app("labs11", c3.nn(VV), c3.nn("a")))
        hb = c3.h(f"B = ( 0 ( LSub ` a ) {W} )")
        s = P.rw(hb, [P("eqcomd", eqa)])
        return P.rw(s, [P.a1(c3.K, "lomegasub")])

    def bad(v):
        def fn(c3):
            dm = P.app("releldm", P.a1(c3.K, "lbetarel"),
                       c3.h(f"{W} LBeta {v}"))
            return P("pm2.21dd", dm, P.a1(c3.K, "lomegawnf"),
                     f=f"( {c3.K} -> {G} )")
        return fn
    j1 = case("a", f"( {W} = ( LAbs ` a ) /\\ B = ( 0 ( LSub ` a ) {W} ) )",
              c1)
    j2 = case("a", f"( {W} LBeta a /\\ B = ( a LApp {W} ) )", bad("a"))
    j3 = case("b", f"( {W} LBeta b /\\ B = ( {W} LApp b ) )", bad("b"))
    P("mpd", inv, P("3jaod", j1, j2, j3))
    thm("lomegainv", "The only one step reduct of the term Omega is "
        "Omega itself.  " + OMTEXT, f"|- ( {K} -> {G} )", P,
        dv=["$d a b B $."])


def lomegared():
    P = Pf()
    S = f"{{ {OM} }}"
    K = f"( x e. {S} /\\ x LBeta y )"
    c = Ctx(P, K)
    ex = P.app("elsni", c.h(f"x e. {S}"))
    s = P.rw(c.h("x LBeta y"), [ex])
    u = P.app("lomegainv", s)
    u = P("sylibr", u, P("velsn", f=f"( y e. {S} <-> y = {OM} )"))
    u = P("ex", u)
    B = P.cons(u)
    u = P("alrimiv", u, f=f"( x e. {S} -> A. y {B} )")
    ral = P("rgen", u)
    sn = P("snid", P("ovex", f=f"{OM} e. _V"))
    K0 = f"{OM} {RS} B"
    c0 = Ctx(P, K0)
    r = P.app("rtrclinv", P.a1(K0, "lbetaex"), P.a1(K0, "lbetarel"),
              P("a1i", ral, f=f"( {K0} -> {P.f(ral)} )"),
              P("a1i", sn, f=f"( {K0} -> {P.f(sn)} )"), c0.h(K0))
    P.app("elsni", r)
    thm("lomegared", "The term Omega reduces in several steps only to "
        "itself, so it has no normal form.  " + OMTEXT,
        f"|- ( {K0} -> B = {OM} )", P, dv=["$d x y $.", "$d x y B $."])


def lamfnomega():
    P = Pf()
    T = OMT
    FTo = f"( LamFn ` {T} )"
    K = f"x {FTo} y"
    c = Ctx(P, K)
    a = P("mpbid", c.h(K), lamfnbr(P, c, T, "x", "y"))
    c.reg("x", P("simpld", P("simpld", a)))
    ny = c.reg("y", P("simprd", P("simpld", a)))
    red = P("simprd", a)
    b = P.app("lbetasbeta", c.nn(LL(OM, "0")), c.nn("( LNum ` x )"))
    b = P.rw(b, [P.app("lsublift", c.nn(OM), c.nn("0"),
                       c.nn("( LNum ` x )"))])
    Ly = "( LNum ` y )"
    cr = P.app("lbetacr", b, red,
               f=f"E. d e. NN0 ( {OM} {RS} d /\\ {Ly} {RS} d )")
    nf = P.app("lnumnf", ny)
    K2 = f"( ( {K} /\\ d e. NN0 ) /\\ ( {OM} {RS} d /\\ {Ly} {RS} d ) )"
    c2 = Ctx(P, K2)
    nf2 = P("adantr", P("adantr", nf, f=f"( ( {K} /\\ d e. NN0 ) -> "
                        f"-. {Ly} e. dom LBeta )"),
            f=f"( {K2} -> -. {Ly} e. dom LBeta )")
    d1 = P.app("lomegared", c2.h(f"{OM} {RS} d"))
    d2 = P.app("rtrclndm", P.a1(K2, "lbetaex"), P.a1(K2, "lbetarel"),
               c2.h(f"{Ly} {RS} d"), nf2)
    e = P("eqtrd", d2, d1)
    om = P.app("releldm", P.a1(K2, "lbetarel"), P.a1(K2, "lomegabeta"))
    dm = P.rwr(om, f"{Ly} e. dom LBeta", [e])
    s = P("pm2.21dd", dm, nf2, f=f"( {K2} -> -. {K} )")
    s = P("rexlimdva", P("ex", s))
    s = P("mpd", cr, s)
    n = P("pm2.01i", s)
    bi = P("2false", n, P("br0", f="-. x (/) y"))
    c0 = Ctx(P, "T.")
    rl = P("mptru", P("syl", P.app("lamfnfun", c0.nn(T)),
                      P("funrel", f=f"( Fun {FTo} -> Rel {FTo} )")))
    P("eqbrriv", rl, P("rel0"), bi)
    thm("lamfnomega", "The term ` " + mm(T) + " ` , which ignores its "
        "argument and returns Omega, computes the empty function:  no "
        "application of it reduces to a numeral, by the Church-Rosser theorem ~ lbetacr "
        "and ~ lomegared .", f"|- {FTo} = (/)", P,
        dv=["$d d x y $."])


def lamdefempty():
    P = Pf()
    T = OMT
    e = P("eqcomi", P("lamfnomega"))
    h = eqhyp(P, "t", T, "(/) = ( LamFn ` t )")
    r = P("rspcev", h, f=f"( ( {T} e. NN0 /\\ (/) = ( LamFn ` {T} ) ) -> "
          f"E. t e. NN0 (/) = ( LamFn ` t ) )")
    x = P("mp2an", mptru(P, T), e, r)
    P("mpbir", x, P("ellamdef", f="( (/) e. LamDef <-> E. t e. NN0 "
                    "(/) = ( LamFn ` t ) )"))
    thm("lamdefempty", "The nowhere defined function is lambda definable, "
        "see ~ lamfnomega .", "|- (/) e. LamDef", P)


lnumbodynf()
lnumnf()
lnumred11()
lamfnfun()
lamfnpm()
lamdefss()
lamfneq()
lamdeftot()
lamdefid()
lamdef0()
lamdefsuc()
labsnumred()
lamdefconst()
lamdefred()
lamdefco()
lomegawnf()
lomegasub()
lomegabeta()
lomegainv()
lomegared()
lamfnomega()
lamdefempty()
