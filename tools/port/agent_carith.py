"""Arithmetic on Church numerals as beta reductions.

The proof engine is copied from ` agent_cnum.py ` (itself from
` agent_cterm.py ` ).
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "lappiteradd"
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


def itercl(c, A):
    return c.P.app("lappitercl", c.nn(A), c.nn("F"), c.nn("X"), h=["t"])


TDV = ["$d x y F $."]


# Term builders.

RS = "( t* ` LBeta )"


def V(n):
    return f"( LVar ` {n} )"


def AP(a, b):
    return f"( {a} LApp {b} )"


def AB(a):
    return f"( LAbs ` {a} )"


def NUM(n):
    return f"( LNum ` {n} )"


def red(a, b):
    return f"{a} {RS} {b}"


def lam(n, body):
    for _ in range(n):
        body = AB(body)
    return body


SUC = lam(3, AP(V(1), AP(AP(V(2), V(1)), V(0))))
ADD = lam(4, AP(AP(V(3), V(1)), AP(AP(V(2), V(1)), V(0))))
MUL = lam(3, AP(V(2), AP(V(1), V(0))))


def std(c):
    """Closure rules for written out numerals and bodies."""
    EXTRA.clear()
    EXTRA[SEQ] = seqnn
    EXTRA["LNum"] = lnumnn


def chain(P, *ss):
    """Chains reduction steps with ~ lbetastr ."""
    cur = ss[0]
    for s in ss[1:]:
        cur = P.app("lbetastr", cur, s)
    return cur


def subabs(c, body, k, u, ku):
    """` ( k ( LSub ` ( LAbs ` body ) ) u ) = ( LAbs ` ( ku ( LSub ` body )
    u ) ) ` for a closed numeral ` u = ( LNum ` n ) ` , where ` ku ` is the
    numeral for ` ( k + 1 ) ` ."""
    P = c.P
    n = cls(u)[1]["A"]
    s = P.app("lsubabs", c.nn(body), c.nn(k), c.nn(u))
    ks = {"0": "0p1e1", "1": "1p1e2", "2": "2p1e3"}[k]
    return P.rw(s, [P.a1(c.K, ks),
                    P.app("lnumlift", c.nn(rd(n)), c.nn("0"))])


def subapp(c, a, b, k, u):
    return c.P.app("lsubapp", c.nn(a), c.nn(b), c.nn(k), c.nn(u))


# Target 1: a numeral applied to two variables.

def lnumvarred():
    P = Pf([("h", SH)])
    K = "N e. NN0"
    std(None)
    c = Ctx(P, K)
    b = P.app("lnumbeta2", c.nn("N"), c.nn(V(1)), c.nn(V(0)),
              h=[eqseq(P)])
    e = P("fveq1i", "h", f=f"( S ` N ) = ( {SEQ} ` N )")
    eS = P("a1i", e, f=f"( {K} -> {P.f(e)} )")
    L = AP(AP(NUM("N"), V(1)), V(0))
    P.rwr(b, red(L, "( S ` N )"), [eS])
    thm("lnumvarred", "The Church numeral of ` N ` applied to the variables "
        "of index one and zero reduces to its own body.",
        f"|- ( {K} -> {red(L, '( S ` N )')} )", P, hyps=[("h", SH)],
        dv=["$d x y $."])


UGY = "|- U = seq 0 ( ( x e. _V , y e. _V |-> ( G LApp x ) ) , " \
    "( NN0 X. { Y } ) )"


def lappitersub():
    P = Pf([("t", TH), ("u", UGY)])
    K = ("( ( N e. NN0 /\\ F e. NN0 /\\ X e. NN0 ) /\\ ( K e. NN0 /\\ "
         "V e. NN0 ) /\\ ( ( K ( LSub ` F ) V ) = G /\\ "
         "( K ( LSub ` X ) V ) = Y ) )")
    EXTRA.clear()
    EXTRA["T"] = itercl
    eG = "( K ( LSub ` F ) V ) = G"
    eY = "( K ( LSub ` X ) V ) = Y"

    def base(c):
        t0 = P.app("lappiter0", c.h("X e. NN0"), h=["t"])
        ey = c.h(eY)
        yn = P.rw(c.nn(LS("K", "X", "V")), [ey])
        u0 = P.app("lappiter0", yn, h=["u"])
        return c.same(LS("K", "( T ` 0 )", "V"), [t0, ey], "( U ` 0 )",
                      [u0])

    def step(c, ih):
        su = P.app("lappitersuc", c.nn("j"), h=["t"])
        la = subapp(c, "F", "( T ` j )", "K", "V")
        uu = P.app("lappitersuc", c.nn("j"), h=["u"])
        return c.same(LS("K", "( T ` ( j + 1 ) )", "V"),
                      [su, la, [c.h(eG), ih]], "( U ` ( j + 1 ) )", [uu])
    r = nind(P, K, f"{LS('K', '( T ` i )', 'V')} = ( U ` i )", "N", base,
             step)
    nfinal(P, K, r, "N")
    thm("lappitersub", "Substitution acts on the iterates of an "
        "application through the applied term and the starting term:  if "
        "substitution turns ` F ` into ` G ` and ` X ` into ` Y ` , it turns "
        "the ` N ` -th iterate of ` F ` on ` X ` into the ` N ` -th iterate "
        "of ` G ` on ` Y ` .",
        f"|- ( {K} -> {LS('K', '( T ` N )', 'V')} = ( U ` N ) )", P,
        hyps=[("t", TH), ("u", UGY)],
        dv=TDV + ["$d x y G $."] + dvs(["T", "U", "N", "F", "X", "G", "Y",
                                         "K", "V"]))


def lappiterlift():
    P = Pf([("t", TH), ("u", UGY)])
    K = ("( ( N e. NN0 /\\ F e. NN0 /\\ X e. NN0 ) /\\ C e. NN0 /\\ "
         "( ( ( LLift ` F ) ` C ) = G /\\ ( ( LLift ` X ) ` C ) = Y ) )")
    EXTRA.clear()
    EXTRA["T"] = itercl
    eG = "( ( LLift ` F ) ` C ) = G"
    eY = "( ( LLift ` X ) ` C ) = Y"

    def base(c):
        t0 = P.app("lappiter0", c.h("X e. NN0"), h=["t"])
        ey = c.h(eY)
        yn = P.rw(c.nn(LL("X", "C")), [ey])
        u0 = P.app("lappiter0", yn, h=["u"])
        return c.same(LL("( T ` 0 )", "C"), [t0, ey], "( U ` 0 )", [u0])

    def step(c, ih):
        su = P.app("lappitersuc", c.nn("j"), h=["t"])
        la = P.app("lliftapp", c.nn("F"), c.nn("( T ` j )"), c.nn("C"))
        uu = P.app("lappitersuc", c.nn("j"), h=["u"])
        return c.same(LL("( T ` ( j + 1 ) )", "C"),
                      [su, la, [c.h(eG), ih]], "( U ` ( j + 1 ) )", [uu])
    r = nind(P, K, f"{LL('( T ` i )', 'C')} = ( U ` i )", "N", base, step)
    nfinal(P, K, r, "N")
    thm("lappiterlift", "Lifting acts on the iterates of an application "
        "through the applied term and the starting term:  if lifting turns "
        "` F ` into ` G ` and ` X ` into ` Y ` , it turns the ` N ` -th "
        "iterate of ` F ` on ` X ` into the ` N ` -th iterate of ` G ` on "
        "` Y ` .",
        f"|- ( {K} -> {LL('( T ` N )', 'C')} = ( U ` N ) )", P,
        hyps=[("t", TH), ("u", UGY)],
        dv=TDV + ["$d x y G $."] + dvs(["T", "U", "N", "F", "X", "G", "Y",
                                         "C"]))


# Target 2: successor.

def lnumsucred():
    P = Pf()
    K = "N e. NN0"
    std(None)
    c = Ctx(P, K)
    L = NUM("N")
    BODY = AP(V(1), AP(AP(V(2), V(1)), V(0)))
    A2 = lam(2, BODY)
    b1 = P.app("lbetasbeta", c.nn(A2), c.nn(L))
    R = AP(AP(V(2), V(1)), V(0))
    e = c.calc(LS("0", A2, L), [
        subabs(c, AB(BODY), "0", L, "1"),
        subabs(c, BODY, "1", L, "2"),
        subapp(c, V(1), R, "2", L),
        subapp(c, AP(V(2), V(1)), V(0), "2", L),
        subapp(c, V(2), V(1), "2", L),
        [sveq(c, "2", L), svlt(c, "1", "2", L, P.a1(K, "1lt2")),
         svlt(c, "0", "2", L, P.a1(K, "2pos"))]])
    b1 = P.rw(b1, [e])
    t1 = P.app("lnumvarred", c.nn("N"), h=[eqseq(P)])
    t2 = P.app("lbetasapp2", t1, c.nn(V(1)))
    t4 = P.app("lbetasabs", P.app("lbetasabs", t2))
    su = P("eqcomd", P.app("lnumbodysuc", c.nn("N"), h=[eqseq(P)]))
    t4 = P.rw(t4, [su])
    t4 = P.rwr(t4, red(lam(2, AP(V(1), AP(AP(L, V(1)), V(0)))),
                       NUM("( N + 1 )")), [lnumv(c, "( N + 1 )")])
    chain(P, b1, t4)
    thm("lnumsucred", "The successor term, written "
        "lambda n f x . f ( n f x ) in usual notation, applied to the Church "
        "numeral of ` N ` reduces to the Church numeral of ` ( N + 1 ) ` .",
        f"|- ( {K} -> {red(AP(SUC, L), NUM('( N + 1 )'))} )", P,
        dv=["$d x y $."])


# Target 3: addition.

def lnumaddred():
    P = Pf()
    K = "( M e. NN0 /\\ N e. NN0 )"
    std(None)
    c = Ctx(P, K)
    LM, LN = NUM("M"), NUM("N")
    B4 = AP(AP(V(3), V(1)), AP(AP(V(2), V(1)), V(0)))
    A3 = lam(3, B4)
    b1 = P.app("lbetasbeta", c.nn(A3), c.nn(LM))
    e1 = c.calc(LS("0", A3, LM), [
        subabs(c, lam(2, B4), "0", LM, "1"),
        subabs(c, lam(1, B4), "1", LM, "2"),
        subabs(c, B4, "2", LM, "3"),
        subapp(c, AP(V(3), V(1)), AP(AP(V(2), V(1)), V(0)), "3", LM),
        [subapp(c, V(3), V(1), "3", LM),
         subapp(c, AP(V(2), V(1)), V(0), "3", LM)],
        subapp(c, V(2), V(1), "3", LM),
        [sveq(c, "3", LM), svlt(c, "1", "3", LM, P.a1(K, "1lt3")),
         svlt(c, "2", "3", LM, P.a1(K, "2lt3")),
         svlt(c, "0", "3", LM, P.a1(K, "3pos"))]])
    b1 = P.rw(b1, [e1])
    B4a = AP(AP(LM, V(1)), AP(AP(V(2), V(1)), V(0)))
    A1i = lam(2, B4a)
    b2 = P.app("lbetasapp1", b1, c.nn(LN))
    b3 = P.app("lbetasbeta", c.nn(A1i), c.nn(LN))
    e2 = c.calc(LS("0", A1i, LN), [
        subabs(c, AB(B4a), "0", LN, "1"),
        subabs(c, B4a, "1", LN, "2"),
        subapp(c, AP(LM, V(1)), AP(AP(V(2), V(1)), V(0)), "2", LN),
        [subapp(c, LM, V(1), "2", LN),
         subapp(c, AP(V(2), V(1)), V(0), "2", LN)],
        subapp(c, V(2), V(1), "2", LN),
        [P.app("lnumsub", c.nn("M"), c.nn("2"), c.nn(LN)),
         sveq(c, "2", LN), svlt(c, "1", "2", LN, P.a1(K, "1lt2")),
         svlt(c, "0", "2", LN, P.a1(K, "2pos"))]])
    b3 = P.rw(b3, [e2])
    t1 = P.app("lnumvarred", c.nn("N"), h=[eqseq(P)])
    t2 = P.app("lbetasapp2", t1, c.nn(AP(LM, V(1))))
    SN = f"( {SEQ} ` N )"
    US = iterseq(V(1), SN)
    t3 = P.app("lnumbeta2", c.nn("M"), c.nn(V(1)), c.nn(SN),
               h=[eqid(P, US)])
    ad = P.app("lappiteradd", c.nn("M"), c.nn("N"),
               h=[eqseq(P), eqid(P, US)])
    t3 = P.rw(t3, [P("eqcomd", ad)])
    t4 = P.app("lbetasabs", P.app("lbetasabs", chain(P, t2, t3)))
    t4 = P.rwr(t4, red(lam(2, AP(AP(LM, V(1)), AP(AP(LN, V(1)), V(0)))),
                       NUM("( M + N )")), [lnumv(c, "( M + N )")])
    chain(P, b2, b3, t4)
    thm("lnumaddred", "The addition term, written "
        "lambda m n f x . m f ( n f x ) in usual notation, applied to the "
        "Church "
        "numerals of ` M ` and ` N ` reduces to the Church numeral of "
        "` ( M + N ) ` .",
        f"|- ( {K} -> {red(AP(AP(ADD, LM), LN), NUM('( M + N )'))} )", P,
        dv=["$d x y $."])


lnumvarred()
lappitersub()
lappiterlift()
lnumsucred()
lnumaddred()


# Target 4: multiplication.

GN = AP(NUM("N"), V(1))
WSEQ = iterseq(GN, V(0))
WH = f"|- W = {WSEQ}"


def wcl(c, A):
    return c.P.app("lappitercl", c.nn(A), c.nn(GN), c.nn(V(0)), h=["w"])


def lnummuliter():
    P = Pf([("h", SH), ("w", WH)])
    K = "( M e. NN0 /\\ N e. NN0 )"
    EXTRA.clear()
    EXTRA["S"] = bodycl
    EXTRA["W"] = wcl
    EXTRA["LNum"] = lnumnn

    def base(c):
        w0 = P.app("lappiter0", c.nn(V(0)), h=["w"])
        eS = c.calc("( S ` ( 0 x. N ) )",
                    [P("mul02d", c.cc("N")), body0(c)])
        rf = P.app("lbetasrefl", c.nn(V(0)))
        return P.rwr(rf, red("( W ` 0 )", "( S ` ( 0 x. N ) )"), [w0, eS])

    def step(c, ih):
        jN = "( j x. N )"
        SJ = f"( S ` {jN} )"
        VS = iterseq(V(1), SJ)
        su = P.app("lappitersuc", c.nn("j"), h=["w"])
        a = P.app("lbetasapp2", ih, c.nn(GN))
        b = P.app("lnumbeta2", c.nn("N"), c.nn(V(1)), c.nn(SJ),
                  h=[eqid(P, VS)])
        ad = P.app("lappiteradd", c.nn("N"), c.nn(jN), h=["h", eqid(P, VS)])
        ar = c.calc("( ( j + 1 ) x. N )", [
            P("adddird", c.cc("j"), c.cc("1"), c.cc("N")),
            P("mullidd", c.cc("N")),
            P("addcomd", c.cc(jN), c.cc("N"))])
        eS = P("eqtrd", P.cong(c.K, "( S ` ( ( j + 1 ) x. N ) )", [ar]), ad)
        return P.rwr(chain(P, a, b),
                     red("( W ` ( j + 1 ) )", "( S ` ( ( j + 1 ) x. N ) )"),
                     [su, eS])
    r = nind(P, K, red("( W ` i )", "( S ` ( i x. N ) )"), "M", base, step)
    nfinal(P, K, r, "M")
    thm("lnummuliter", "Iterating ` M ` times the application of the "
        "Church numeral of ` N ` and the variable of index one, starting "
        "from the variable of index zero, reduces to the body of the Church "
        "numeral of ` ( M x. N ) ` .",
        f"|- ( {K} -> {red('( W ` M )', '( S ` ( M x. N ) )')} )", P,
        hyps=[("h", SH), ("w", WH)],
        dv=["$d x y N $."] + dvs(["S", "W", "M", "N"]))


def lnummulabs():
    P = Pf()
    K = "( M e. NN0 /\\ N e. NN0 )"
    std(None)
    c = Ctx(P, K)
    LM, LN = NUM("M"), NUM("N")
    G = AP(LN, V(0))
    b1 = P.app("lnumbeta1", c.nn("M"), c.nn(G), h=[eqseq(P)])
    eL = c.calc(LL(G, "0"), [
        P.app("lliftapp", c.nn(LN), c.nn(V(0)), c.nn("0")),
        [P.app("lnumlift", c.nn("N"), c.nn("0")),
         P.app("lliftvarge", c.nn("0"), c.nn("0"), P.a1(K, "0le0"))],
        P.a1(K, "0p1e1")])
    b1 = P.rw(b1, [eL])
    eW = P.app("lappitersub", c.nn("M"), c.nn(V(1)), c.nn(V(0)), c.nn("1"),
               c.nn(GN), sveq(c, "1", GN),
               svlt(c, "0", "1", GN, P.a1(K, "0lt1")),
               h=[eqseq(P), eqid(P, WSEQ)])
    b1 = P.rw(b1, [eW])
    r = P.app("lnummuliter", c.nn("M"), c.nn("N"),
              h=[eqseq(P), eqid(P, WSEQ)])
    t = chain(P, P.app("lbetasstep", b1), P.app("lbetasabs", r))
    t = P.app("lbetasabs", t)
    concl = red(AB(AP(LM, G)), NUM("( M x. N )"))
    P.rwr(t, concl, [lnumv(c, "( M x. N )")])
    thm("lnummulabs", "The term lambda f . m ( n f ) , with the Church "
        "numerals of ` M ` and ` N ` for m and n , reduces to the Church "
        "numeral of ` ( M x. N ) ` .  Proved with ~ lnumbeta1 , "
        "~ lappitersub and ~ lnummuliter .",
        f"|- ( {K} -> {concl} )", P, dv=["$d x y $.", "$d x y M $.",
                                         "$d x y N $."])


def lnummulred():
    P = Pf()
    K = "( M e. NN0 /\\ N e. NN0 )"
    std(None)
    c = Ctx(P, K)
    LM, LN = NUM("M"), NUM("N")
    B3 = AP(V(2), AP(V(1), V(0)))
    A2 = lam(2, B3)
    b1 = P.app("lbetasbeta", c.nn(A2), c.nn(LM))
    e1 = c.calc(LS("0", A2, LM), [
        subabs(c, AB(B3), "0", LM, "1"),
        subabs(c, B3, "1", LM, "2"),
        subapp(c, V(2), AP(V(1), V(0)), "2", LM),
        subapp(c, V(1), V(0), "2", LM),
        [sveq(c, "2", LM), svlt(c, "1", "2", LM, P.a1(K, "1lt2")),
         svlt(c, "0", "2", LM, P.a1(K, "2pos"))]])
    b1 = P.rw(b1, [e1])
    B1 = AP(LM, AP(V(1), V(0)))
    b2 = P.app("lbetasapp1", b1, c.nn(LN))
    b3 = P.app("lbetasbeta", c.nn(AB(B1)), c.nn(LN))
    e2 = c.calc(LS("0", AB(B1), LN), [
        subabs(c, B1, "0", LN, "1"),
        subapp(c, LM, AP(V(1), V(0)), "1", LN),
        subapp(c, V(1), V(0), "1", LN),
        [P.app("lnumsub", c.nn("M"), c.nn("1"), c.nn(LN)),
         sveq(c, "1", LN), svlt(c, "0", "1", LN, P.a1(K, "0lt1"))]])
    b3 = P.rw(b3, [e2])
    t = P.app("lnummulabs", c.nn("M"), c.nn("N"))
    chain(P, b2, b3, t)
    thm("lnummulred", "The multiplication term, written lambda m n f . "
        "m ( n f ) in usual notation, applied to the Church numerals of "
        "` M ` and ` N ` reduces to the Church numeral of ` ( M x. N ) ` .",
        f"|- ( {K} -> {red(AP(AP(MUL, LM), LN), NUM('( M x. N )'))} )", P,
        dv=["$d x y $."])


# Target 5: constant zero and identity.

def labsvar0red():
    P = Pf()
    K = "A e. NN0"
    EXTRA.clear()
    c = Ctx(P, K)
    b = P.app("lbetasbeta", c.nn(V(0)), c.nn("A"))
    P.rw(b, [sveq(c, "0", "A")])
    thm("labsvar0red", "The identity term ` ( LAbs `` ( LVar `` 0 ) ) ` "
        "applied to a term reduces to that term.  With ~ lnumcl it maps "
        "every Church numeral to itself.",
        f"|- ( {K} -> {red(AP(AB(V(0)), 'A'), 'A')} )", P)


def labsnum0red():
    P = Pf()
    K = "A e. NN0"
    std(None)
    c = Ctx(P, K)
    b = P.app("lbetasbeta", c.nn(NUM("0")), c.nn("A"))
    P.rw(b, [P.app("lnumsub", c.nn("0"), c.nn("0"), c.nn("A"))])
    thm("labsnum0red", "The constant term ` ( LAbs `` ( LNum `` 0 ) ) ` "
        "applied to a term, for example a Church numeral, reduces to the "
        "Church numeral of zero.",
        f"|- ( {K} -> {red(AP(AB(NUM('0')), 'A'), NUM('0'))} )", P)


# Target 6: composition.

def lcompred():
    P = Pf()
    hA = red(AP("F", "A"), "B")
    hB = red(AP("G", "B"), "D")
    K = f"( ( F e. NN0 /\\ G e. NN0 /\\ A e. NN0 ) /\\ ( {hA} /\\ {hB} ) )"
    EXTRA.clear()
    c = Ctx(P, K)
    GL, FL0 = LL("G", "0"), LL("F", "0")
    BD = AP(GL, AP(FL0, V(0)))
    b = P.app("lbetasbeta", c.nn(BD), c.nn("A"))
    e = c.calc(LS("0", BD, "A"), [
        subapp(c, GL, AP(FL0, V(0)), "0", "A"),
        subapp(c, FL0, V(0), "0", "A"),
        [P.app("lsublift", c.nn("G"), c.nn("0"), c.nn("A")),
         P.app("lsublift", c.nn("F"), c.nn("0"), c.nn("A")),
         sveq(c, "0", "A")]])
    b = P.rw(b, [e])
    t = P.app("lbetasapp2", c.h(hA), c.nn("G"))
    chain(P, b, t, c.h(hB))
    thm("lcompred", "Composition of terms:  if ` F ` applied to ` A ` "
        "reduces to ` B ` and ` G ` applied to ` B ` reduces to ` D ` , "
        "then the term lambda x . G ( F x ) , with ` F ` and ` G ` lifted "
        "under the abstraction, applied to ` A ` reduces to ` D ` .",
        f"|- ( {K} -> {red(AP(AB(BD), 'A'), 'D')} )", P)


lnummuliter()
lnummulabs()
lnummulred()
labsvar0red()
labsnum0red()
lcompred()
