"""Church numerals: closure, closedness, injectivity and beta reduction.

The proof engine is copied from ` agent_cterm.py ` , with ` app ` extended
to lemmas that carry essential hypotheses.
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "ellamdef"
INFRA = (
    "This is set.mm infrastructure for Church numerals, with no Lean "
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


def lnumbodycl():
    P = Pf([("h", SH)])
    K = "N e. NN0"
    EXTRA.clear()

    def base(c):
        return P.rwr(c.nn(var("0")), "( S ` 0 ) e. NN0", [body0(c)])

    def step(c, ih):
        cl = P.app("lappcl2", c.nn(var("1")), ih)
        return P.rwr(cl, "( S ` ( j + 1 ) ) e. NN0", [bodysuc(c, "j")])
    r = nind(P, K, "( S ` i ) e. NN0", "N", base, step)
    nfinal(P, K, r, "N")
    thm("lnumbodycl", "The body of a Church numeral is a term.",
        f"|- ( {K} -> ( S ` N ) e. NN0 )", P, hyps=[("h", SH)],
        dv=dvs(["S", "N"]))


def seqnn(c, A):
    """Closure of the body written with ` seq ` ."""
    P = c.P
    e = P("eqid", f=f"{SEQ} = {SEQ}")
    return P.app("lnumbodycl", c.nn(A), h=[e])


def lnumv(c, n):
    """` ( K -> ( LNum ` n ) = ( LAbs ` ( LAbs ` ( SEQ ` n ) ) ) ) ` ."""
    return c.P.app("lnumval", c.nn(n), f=f"( LNum ` {n} ) = ( LAbs ` "
                   f"( LAbs ` ( {SEQ} ` {n} ) ) )")


def lnumcl():
    P = Pf()
    K = "N e. NN0"
    EXTRA.clear()
    EXTRA[SEQ] = seqnn
    c = Ctx(P, K)
    cl = c.nn(f"( LAbs ` ( LAbs ` ( {SEQ} ` N ) ) )")
    P.rwr(cl, "( LNum ` N ) e. NN0", [lnumv(c, "N")])
    thm("lnumcl", "A Church numeral is a term.",
        f"|- ( {K} -> ( LNum ` N ) e. NN0 )", P, dv=["$d x y $."])


def lnumf():
    P = Pf()
    v = P("fvex", f=f"( LAbs ` ( LAbs ` ( {SEQ} ` n ) ) ) e. _V")
    fn = P("fnmpti", v, P("df-lnum", f=f"LNum = ( n e. NN0 |-> ( LAbs ` "
                          f"( LAbs ` ( {SEQ} ` n ) ) ) )"))
    r = P("rgen", P("lnumcl", f="( n e. NN0 -> ( LNum ` n ) e. NN0 )"))
    P("mpbir2an", fn, r, P("ffnfv", f="( LNum : NN0 --> NN0 <-> ( LNum Fn "
                           "NN0 /\\ A. n e. NN0 ( LNum ` n ) e. NN0 ) )"))
    thm("lnumf", "The Church numerals map nonnegative integers to terms.",
        "|- LNum : NN0 --> NN0", P, dv=["$d n x y $."])


lnumbodycl()
lnumcl()
lnumf()


def lt2(c, a, two):
    """From ` 2 <_ C ` get ` 0 < C ` and ` 1 < C ` ."""
    P = c.P
    z = c.tr(P.a1(c.K, "2pos"), two)
    o = c.tr(P.a1(c.K, "1lt2"), two)
    return z, o


def lnumbodylift():
    P = Pf([("h", SH)])
    K = "( N e. NN0 /\\ C e. NN0 /\\ 2 <_ C )"
    EXTRA.clear()
    EXTRA["S"] = bodycl
    tmpl = f"{LL(B('i'), 'C')} = {B('i')}"

    def base(c):
        z, _ = lt2(c, "C", c.h("2 <_ C"))
        e0 = body0(c)
        return c.same(LL(B("0"), "C"), [e0, vlt(c, "0", "C", z)],
                      B("0"), [e0])

    def step(c, ih):
        _, o = lt2(c, "C", c.h("2 <_ C"))
        su = bodysuc(c, "j")
        return c.same(LL(B("( j + 1 )"), "C"),
                      [su, P.app("lliftapp", c.nn(var("1")), c.nn(B("j")),
                                 c.nn("C")),
                       [vlt(c, "1", "C", o), ih]],
                      B("( j + 1 )"), [su])
    r = nind(P, K, tmpl, "N", base, step)
    nfinal(P, K, r, "N")
    thm("lnumbodylift", "The body of a Church numeral has no variable of "
        "index two or more, so lifting it at a cutoff of at least two leaves "
        "it unchanged.", f"|- ( {K} -> {LL(B('N'), 'C')} = {B('N')} )", P,
        hyps=[("h", SH)], dv=dvs(["S", "N", "C"]))


def lnumbodysubge():
    P = Pf([("h", SH)])
    K = "( ( N e. NN0 /\\ K e. NN0 /\\ U e. NN0 ) /\\ 2 <_ K )"
    EXTRA.clear()
    EXTRA["S"] = bodycl
    tmpl = f"{LS('K', B('i'), 'U')} = {B('i')}"

    def base(c):
        z, _ = lt2(c, "K", c.h("2 <_ K"))
        e0 = body0(c)
        return c.same(LS("K", B("0"), "U"), [e0, svlt(c, "0", "K", "U", z)],
                      B("0"), [e0])

    def step(c, ih):
        _, o = lt2(c, "K", c.h("2 <_ K"))
        su = bodysuc(c, "j")
        return c.same(LS("K", B("( j + 1 )"), "U"),
                      [su, P.app("lsubapp", c.nn(var("1")), c.nn(B("j")),
                                 c.nn("K"), c.nn("U")),
                       [svlt(c, "1", "K", "U", o), ih]],
                      B("( j + 1 )"), [su])
    r = nind(P, K, tmpl, "N", base, step)
    nfinal(P, K, r, "N")
    thm("lnumbodysubge", "Substituting for an index of at least two in the "
        "body of a Church numeral leaves it unchanged.",
        f"|- ( {K} -> {LS('K', B('N'), 'U')} = {B('N')} )", P,
        hyps=[("h", SH)], dv=dvs(["S", "N", "K", "U"]))


def vlt(c, n, k, s):
    return c.P.app("lliftvarlt", c.nn(n), c.nn(k), s)


def svlt(c, n, k, u, s):
    return c.P.app("lsubvarlt", c.nn(n), c.nn(k), c.nn(u), s)


def sveq(c, k, u):
    return c.P.app("lsubvareq", c.nn(k), c.nn(u))


lnumbodylift()
lnumbodysubge()


def ge2(c, C):
    """` ( K -> 2 <_ ( ( C + 1 ) + 1 ) ) ` ."""
    P = c.P
    g = P.app("nnge1", P.app("nn0p1nn", c.nn(C)))
    a = c.add1(g)
    return P.rw(a, [P.a1(c.K, "1p1e2")])


def eqseq(P):
    return P("eqid", f=f"{SEQ} = {SEQ}")


def lnumlift():
    P = Pf()
    K = "( N e. NN0 /\\ C e. NN0 )"
    EXTRA.clear()
    EXTRA[SEQ] = seqnn
    c = Ctx(P, K)
    Bs = f"( {SEQ} ` N )"
    C2 = "( ( C + 1 ) + 1 )"
    bl = P.app("lnumbodylift", c.nn("N"), c.nn(C2), ge2(c, "C"),
               h=[eqseq(P)])
    lv = lnumv(c, "N")
    c.same(LL("( LNum ` N )", "C"),
           [lv, P.app("lliftabs", c.nn(f"( LAbs ` {Bs} )"), c.nn("C")),
            P.app("lliftabs", c.nn(Bs), c.nn("( C + 1 )")), bl],
           "( LNum ` N )", [lv])
    thm("lnumlift", "A Church numeral is a closed term:  lifting it at any "
        "cutoff leaves it unchanged.",
        f"|- ( {K} -> {LL('( LNum ` N )', 'C')} = ( LNum ` N ) )", P,
        dv=["$d x y $."])


def lnumsub():
    P = Pf()
    K = "( N e. NN0 /\\ K e. NN0 /\\ U e. NN0 )"
    EXTRA.clear()
    EXTRA[SEQ] = seqnn
    c = Ctx(P, K)
    Bs = f"( {SEQ} ` N )"
    U1 = LL("U", "0")
    U2 = LL(U1, "0")
    K2 = "( ( K + 1 ) + 1 )"
    bs = P.app("lnumbodysubge", c.nn("N"), c.nn(K2), c.nn(U2), ge2(c, "K"),
               h=[eqseq(P)])
    lv = lnumv(c, "N")
    c.same(LS("K", "( LNum ` N )", "U"),
           [lv, P.app("lsubabs", c.nn(f"( LAbs ` {Bs} )"), c.nn("K"),
                      c.nn("U")),
            P.app("lsubabs", c.nn(Bs), c.nn("( K + 1 )"), c.nn(U1)), bs],
           "( LNum ` N )", [lv])
    thm("lnumsub", "A Church numeral is a closed term:  substituting for "
        "any index leaves it unchanged.",
        f"|- ( {K} -> {LS('K', '( LNum ` N )', 'U')} = ( LNum ` N ) )", P,
        dv=["$d x y $."])


lnumlift()
lnumsub()


def nnfrom(c, k):
    """From ` -. k = 0 ` in the context register ` ( k - 1 ) e. NN0 ` ."""
    P = c.P
    ne = P("neqned", c.h(f"-. {k} = 0"))
    nn = P("sylibr", P("jca", c.nn(k), ne),
           P("elnnne0", f=f"( {k} e. NN <-> ( {k} e. NN0 /\\ {k} =/= 0 ) )"))
    return c.reg(f"( {k} - 1 )", P.app("nnm1nn0", nn))


def bodypred(c, k):
    """` ( S ` k ) = ( ( LVar ` 1 ) LApp ( S ` ( k - 1 ) ) ) ` ."""
    P = c.P
    nnfrom(c, k)
    su = bodysuc(c, f"( {k} - 1 )")
    return P.rw(su, [P.app("npcan1", c.cc(k))])


def lnumbody11():
    P = Pf([("h", SH)])
    K = "( M e. NN0 /\\ N e. NN0 )"
    EXTRA.clear()
    EXTRA["S"] = bodycl
    tmpl = "A. k e. NN0 ( ( S ` i ) = ( S ` k ) -> i = k )"

    def base(c0):
        def a(c):
            e = P("eqcomd", c.h("k = 0"))
            return P("a1d", e, f=f"( {c.K} -> ( ( S ` 0 ) = ( S ` k ) -> "
                     "0 = k ) )")

        def b(c):
            sk = bodypred(c, "k")
            ne = P.app("lvarneapp", c.nn("0"), c.nn(var("1")),
                       c.nn(B("( k - 1 )")))
            ne = P.rwr(ne, "( S ` 0 ) =/= ( S ` k )", [body0(c), sk])
            return P("pm2.21d", P("neneqd", ne), f=f"( {c.K} -> ( ( S ` 0 ) "
                     "= ( S ` k ) -> 0 = k ) )")
        c1 = Ctx(P, f"( {c0.K} /\\ k e. NN0 )")
        return P("ralrimiva", c1.split("k = 0", a, b))

    def step(c0, ih):
        IH = c0.P.cons(ih)
        G = "( ( S ` ( j + 1 ) ) = ( S ` l ) -> ( j + 1 ) = l )"

        def a(c):
            su = bodysuc(c, "j")
            ek = c.calc("( S ` l )", [c.h("l = 0"), body0(c)])
            ne = P.app("lvarneapp", c.nn("0"), c.nn(var("1")), c.nn(B("j")))
            ne = P.rwr(P("necomd", ne), "( S ` ( j + 1 ) ) =/= ( S ` l )",
                       [su, ek])
            return P("pm2.21d", P("neneqd", ne), f=f"( {c.K} -> {G} )")

        def b(c):
            sk = bodypred(c, "l")
            c2 = Ctx(P, f"( {c.K} /\\ ( S ` ( j + 1 ) ) = ( S ` l ) )")
            c2.reg("( l - 1 )", P("adantr", c.nn("( l - 1 )"),
                                  f=f"( {c2.K} -> ( l - 1 ) e. NN0 )"))
            e = c2.h("( S ` ( j + 1 ) ) = ( S ` l )")
            su = bodysuc(c2, "j")
            sk2 = P("adantr", sk, f=f"( {c2.K} -> {P.cons(sk)} )")
            e = P.rw(e, [su, sk2])
            l11 = P.app("lapp11", c2.nn(var("1")), c2.nn(B("j")),
                        c2.nn(var("1")), c2.nn(B("( l - 1 )")))
            eb = P("simprd", P("mpbid", e, l11))
            r = spec(P, c2.h(IH), [("( l - 1 )", c2.nn("( l - 1 )"))])
            jj = P("mpd", eb, r)
            j1 = P("oveq1d", jj, f=f"( {c2.K} -> ( j + 1 ) = "
                   "( ( l - 1 ) + 1 ) )")
            j2 = P("eqtrd", j1, P.app("npcan1", c2.cc("l")))
            return P("ex", j2)
        c1 = Ctx(P, f"( {c0.K} /\\ l e. NN0 )")
        return renam(P, P("ralrimiva", c1.split("l = 0", a, b)), ["l"],
                     ["k"])
    r = nind(P, K, tmpl, "M", base, step)
    r = nfinal(P, K, r, "M")
    fw = spec(P, r, [("N", P.hyp(K, "N e. NN0"))])
    bw = P.a1(K, "fveq2", f="( M = N -> ( S ` M ) = ( S ` N ) )")
    P("impbid", fw, bw)
    thm("lnumbody11", "The body of a Church numeral determines the "
        "number.  Proved by induction with ~ lapp11 and ~ lvarneapp .",
        f"|- ( {K} -> ( ( S ` M ) = ( S ` N ) <-> M = N ) )", P,
        hyps=[("h", SH)], dv=dvs(["S", "M", "N"], "i j k l"))


def lnum11():
    P = Pf()
    K = "( M e. NN0 /\\ N e. NN0 )"
    EXTRA.clear()
    EXTRA[SEQ] = seqnn
    c = Ctx(P, K)
    BM, BN = f"( {SEQ} ` M )", f"( {SEQ} ` N )"
    e1 = P.cong(K, "( LNum ` M ) = ( LNum ` N )",
                [lnumv(c, "M"), lnumv(c, "N")])
    e2 = P.app("labs11", c.nn(f"( LAbs ` {BM} )"), c.nn(f"( LAbs ` {BN} )"))
    e3 = P.app("labs11", c.nn(BM), c.nn(BN))
    e4 = P.app("lnumbody11", c.nn("M"), c.nn("N"), h=[eqseq(P)])
    P("bitrd", P("bitrd", P("bitrd", e1, e2), e3), e4)
    thm("lnum11", "The Church numerals are one-to-one:  different numbers "
        "have different numerals.",
        f"|- ( {K} -> ( ( LNum ` M ) = ( LNum ` N ) <-> M = N ) )", P,
        dv=["$d x y $."])


lnumbody11()
lnum11()


# Iterates of an application.

UH = f"|- U = {iterseq('F', '( T ` N )')}"
G1 = "( x e. _V , y e. _V |-> ( F LApp x ) )"
G2 = "( a e. _V , b e. _V |-> ( F LApp a ) )"
TDV = ["$d x y F $."]


def tfv(P, K, n):
    """` ( K -> ( T ` n ) = ( TSEQ ` n ) ) ` ."""
    e = P("fveq1i", "t", f=f"( T ` {n} ) = ( {TSEQ} ` {n} )")
    return P("a1i", e, f=f"( {K} -> {P.f(e)} )")


def lappiter0():
    P = Pf([("t", TH)])
    K = "X e. V"
    c = Ctx(P, K)
    s1 = P.app("seq1", P.a1(K, "0z"), f=f"( {TSEQ} ` 0 ) = "
               "( ( NN0 X. { X } ) ` 0 )")
    s2 = P.app("fvconst2g", c.h("X e. V"), P.a1(K, "0nn0"))
    P.eqs(tfv(P, K, "0"), s1, s2)
    thm("lappiter0", "The iterate of an application at zero is the "
        "starting term.", f"|- ( {K} -> ( T ` 0 ) = X )", P,
        hyps=[("t", TH)])


def lappitersuc():
    P = Pf([("t", TH)])
    K = "N e. NN0"
    c = Ctx(P, K)
    H = "( NN0 X. { X } )"
    u = P("eleqtrdi", c.h("N e. NN0"), P("nn0uz"))
    A = f"( {TSEQ} ` N )"
    Bv = f"( {H} ` ( N + 1 ) )"
    s1 = P.app("seqp1", u, f=f"( {TSEQ} ` ( N + 1 ) ) = ( {A} {G1} {Bv} )")
    cb = P("cbvmpov",
           P("oveq2", f="( x = a -> ( F LApp x ) = ( F LApp a ) )"),
           P("eqidd", f="( y = b -> ( F LApp a ) = ( F LApp a ) )"),
           f=f"{G1} = {G2}")
    o1 = P("oveq2", f=f"( a = {A} -> ( F LApp a ) = ( F LApp {A} ) )")
    o2 = P("eqidd", f=f"( b = {Bv} -> ( F LApp {A} ) = ( F LApp {A} ) )")
    ox = P("ovex", f=f"( F LApp {A} ) e. _V")
    ov = P("ovmpo", o1, o2, cb, ox, f=f"( ( {A} e. _V /\\ {Bv} e. _V ) -> "
           f"( {A} {G1} {Bv} ) = ( F LApp {A} ) )")
    fa = P.a1(K, "fvex", f=f"{A} e. _V")
    fb = P.a1(K, "fvex", f=f"{Bv} e. _V")
    s3 = P("eqtrd", s1, P("syl2anc", fa, fb, ov))
    P.rwr(s3, "( T ` ( N + 1 ) ) = ( F LApp ( T ` N ) )",
          [tfv(P, K, "( N + 1 )"), tfv(P, K, "N")])
    thm("lappitersuc", "The iterate of an application at a successor "
        "applies the term once more.",
        f"|- ( {K} -> ( T ` ( N + 1 ) ) = ( F LApp ( T ` N ) ) )", P,
        hyps=[("t", TH)],
        dv=["$d a b x y $.", "$d x y F $.", "$d a b F $.", "$d a b N $.",
            "$d a b X $."])


def itercl(c, A):
    return c.P.app("lappitercl", c.nn(A), c.nn("F"), c.nn("X"), h=["t"])


def lappitercl():
    P = Pf([("t", TH)])
    K = "( N e. NN0 /\\ F e. NN0 /\\ X e. NN0 )"
    EXTRA.clear()

    def base(c):
        e0 = P.app("lappiter0", c.h("X e. NN0"), h=["t"])
        return P.rwr(c.nn("X"), "( T ` 0 ) e. NN0", [e0])

    def step(c, ih):
        cl = P.app("lappcl2", c.nn("F"), ih)
        su = P.app("lappitersuc", c.nn("j"), h=["t"])
        return P.rwr(cl, "( T ` ( j + 1 ) ) e. NN0", [su])
    r = nind(P, K, "( T ` i ) e. NN0", "N", base, step)
    nfinal(P, K, r, "N")
    thm("lappitercl", "The iterates of an application of a term to a term "
        "are terms.", f"|- ( {K} -> ( T ` N ) e. NN0 )", P,
        hyps=[("t", TH)], dv=TDV + dvs(["T", "N", "F", "X"]))


lappiter0()
lappitersuc()
lappitercl()

FL = LL("F", "0")


def lnumbodysub():
    P = Pf([("h", SH), ("t", TH)])
    K = "( N e. NN0 /\\ F e. NN0 /\\ X e. NN0 )"
    EXTRA.clear()
    EXTRA["S"] = bodycl
    EXTRA["T"] = itercl

    def R(i):
        return LS("0", LS("1", B(i), FL), "X")

    def base(c):
        z = P.a1(c.K, "0lt1")
        t0 = P.app("lappiter0", c.h("X e. NN0"), h=["t"])
        return c.same(R("0"), [body0(c), svlt(c, "0", "1", FL, z),
                               sveq(c, "0", "X")], "( T ` 0 )", [t0])

    def step(c, ih):
        D = LS("1", B("j"), FL)
        return c.same(
            R("( j + 1 )"),
            [bodysuc(c, "j"),
             P.app("lsubapp", c.nn(var("1")), c.nn(B("j")), c.nn("1"),
                   c.nn(FL)),
             sveq(c, "1", FL),
             P.app("lsubapp", c.nn(FL), c.nn(D), c.nn("0"), c.nn("X")),
             [P.app("lsublift", c.nn("F"), c.nn("0"), c.nn("X")), ih]],
            "( T ` ( j + 1 ) )",
            [P.app("lappitersuc", c.nn("j"), h=["t"])])
    r = nind(P, K, f"{R('i')} = ( T ` i )", "N", base, step)
    nfinal(P, K, r, "N")
    thm("lnumbodysub", "Substituting ` ( ( LLift `` F ) `` 0 ) ` for the "
        "index one and then ` X ` for the index zero in the body of the "
        "Church numeral of ` N ` gives ` F ` applied ` N ` times to ` X ` .  "
        "These are the two substitutions done by beta reduction of "
        "` ( ( ( LNum `` N ) LApp F ) LApp X ) ` , see ~ lnumbeta2 .",
        f"|- ( {K} -> {R('N')} = ( T ` N ) )", P,
        hyps=[("h", SH), ("t", TH)],
        dv=TDV + dvs(["S", "T", "N", "F", "X"]))


def lnumbeta1():
    P = Pf([("h", SH)])
    K = "( N e. NN0 /\\ F e. NN0 )"
    EXTRA.clear()
    EXTRA["S"] = bodycl
    c = Ctx(P, K)
    e = P("fveq1i", "h", f=f"( S ` N ) = ( {SEQ} ` N )")
    eS = P("a1i", e, f=f"( {K} -> {P.f(e)} )")
    lvS = P("eqtr4d", lnumv(c, "N"),
            P.cong(K, "( LAbs ` ( LAbs ` ( S ` N ) ) )", [eS]))
    bb = P.app("lbetabeta", c.nn("( LAbs ` ( S ` N ) )"), c.nn("F"))
    sa = P.app("lsubabs", c.nn(B("N")), c.nn("0"), c.nn("F"))
    sa = P.rw(sa, [P.a1(K, "0p1e1")])
    D = LS("1", B("N"), FL)
    P.rwr(bb, f"( ( LNum ` N ) LApp F ) LBeta ( LAbs ` {D} )",
          [lvS, P("eqcomd", sa)])
    thm("lnumbeta1", "Applying a Church numeral to a term reduces in one "
        "beta step to an abstraction whose body substitutes the lifted term "
        "for the index one in the body of the numeral.",
        f"|- ( {K} -> ( ( LNum ` N ) LApp F ) LBeta ( LAbs ` {D} ) )", P,
        hyps=[("h", SH)], dv=["$d x y $."])


def lnumnn(c, A):
    return c.P.app("lnumcl", c.nn(A))


def lnumbeta2():
    P = Pf([("t", TH)])
    K = "( N e. NN0 /\\ F e. NN0 /\\ X e. NN0 )"
    EXTRA.clear()
    EXTRA[SEQ] = seqnn
    EXTRA["LNum"] = lnumnn
    EXTRA["T"] = itercl
    c = Ctx(P, K)
    D = LS("1", f"( {SEQ} ` N )", FL)
    b1 = P.app("lnumbeta1", c.nn("N"), c.nn("F"), h=[eqseq(P)])
    b2 = P.app("lbetaapp1", c.nn("( ( LNum ` N ) LApp F )"),
               c.nn(f"( LAbs ` {D} )"), b1, c.nn("X"))
    b3 = P.app("lbetabeta", c.nn(D), c.nn("X"))
    sub = P.app("lnumbodysub", c.nn("N"), c.nn("F"), c.nn("X"),
                h=[eqseq(P), "t"])
    b3 = P.rw(b3, [sub])
    rl = P("jca", P.a1(K, "lbetaex"), P.a1(K, "lbetarel"))
    r2 = P.app("rtrclbr1", rl, b2)
    r3 = P.app("rtrclbr1", rl, b3)
    P.app("rtrcltr", rl, r2, r3)
    thm("lnumbeta2", "The Church numeral of ` N ` applied to ` F ` and "
        "` X ` reduces in two beta steps to ` F ` applied ` N ` times to "
        "` X ` .",
        f"|- ( {K} -> ( ( ( LNum ` N ) LApp F ) LApp X ) ( t* ` LBeta ) "
        "( T ` N ) )", P, hyps=[("t", TH)], dv=["$d x y $."] + TDV)


lnumbodysub()
lnumbeta1()
lnumbeta2()


def lappiteradd():
    P = Pf([("t", TH), ("u", UH)])
    K = "( M e. NN0 /\\ N e. NN0 )"
    EXTRA.clear()

    def base(c):
        e0 = P.app("lappiter0", P.a1(c.K, "fvex", f="( T ` N ) e. _V"),
                   h=["u"])
        return c.same("( T ` ( 0 + N ) )", [P.app("addlid", c.cc("N"))],
                      "( U ` 0 )", [e0])

    def step(c, ih):
        return c.same(
            "( T ` ( ( j + 1 ) + N ) )",
            [P.app("add32", c.cc("j"), c.cc("1"), c.cc("N")),
             P.app("lappitersuc", c.nn("( j + N )"), h=["t"]), ih],
            "( U ` ( j + 1 ) )",
            [P.app("lappitersuc", c.nn("j"), h=["u"])])
    r = nind(P, K, "( T ` ( i + N ) ) = ( U ` i )", "M", base, step)
    nfinal(P, K, r, "M")
    thm("lappiteradd", "Iterating an application ` ( M + N ) ` times from "
        "` X ` is iterating it ` M ` times from the ` N ` -th iterate.",
        f"|- ( {K} -> ( T ` ( M + N ) ) = ( U ` M ) )", P,
        hyps=[("t", TH), ("u", UH)],
        dv=TDV + dvs(["T", "U", "M", "N", "F", "X"]))


lappiteradd()
