"""Every primitive recursive function is lambda definable:  closed terms,
Church pairs, iteration, the Cantor pairing and its inverses, pairing and
primitive recursion of lambda definable functions.

The proof engine is copied from ` agent_ccr2.py ` (itself from
` agent_carith.py ` ).
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "lamdefempty"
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


FULLDV = {"lrecstep", "lamdefreclem", "lamdefrec", "lamdefpairlem",
          "lamdefpair"}


def thm(label, text, concl, P, dv=None, hyps=(), lean=None, infra=False):
    """Packs and registers one theorem built with the engine ` P ` ."""
    last = P.steps[-1][3]
    if " ".join(last.split()) != " ".join(concl.split()):
        raise Fail(f"{label}: last step `{last}` is not `{concl}`")
    cv = sorted(set(t for t in concl.split() if t in DB.vars and t.isupper()))
    dv = list(dv or []) + ["$d k u m w $."] + [f"$d k u m w {x} $."
                                               for x in cv]
    dv += [f"$d k u m w {x} $." for x in "x y z i j n a b f g".split()]
    if label in FULLDV:
        bs = "a b f g n x y i z j k u m w"
        dv += [f"$d {bs} $."] + [f"$d {bs} {x} $." for x in cv]
    lets = [x for x in cv if x in LETTER]
    if lets:
        dv += ["$d x y i z $."] + [f"$d x y i z {x} $." for x in lets]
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



# ---------------------------------------------------------------------------
# Terms as trees.
#
# ('v', n) variable, ('app', a, b), ('abs', a), ('num', e) Church numeral of
# the class expression e, ('c', name) a named closed combinator,
# ('lift', t, j) the lifting of t at j, ('raw', s) any other term.

COMB = {}      # name -> dict(tree, letter, hyp, deps, cl)
LETTER = {}    # letter -> name
LIT = {}       # rendered literal -> name (for combinators without a letter)


def R(t):
    k = t[0]
    if k == "v":
        return f"( LVar ` {t[1]} )"
    if k == "app":
        return f"( {R(t[1])} LApp {R(t[2])} )"
    if k == "abs":
        return f"( LAbs ` {R(t[1])} )"
    if k == "num":
        return f"( LNum ` {t[1]} )"
    if k == "c":
        d = COMB[t[1]]
        return d["letter"] if d["letter"] else R(d["tree"])
    if k == "lift":
        return f"( ( LLift ` {R(t[1])} ) ` {t[2]} )"
    return t[1]


def full(t):
    """Rendering with every combinator written out."""
    k = t[0]
    if k == "app":
        return f"( {full(t[1])} LApp {full(t[2])} )"
    if k == "abs":
        return f"( LAbs ` {full(t[1])} )"
    if k == "c":
        return full(COMB[t[1]]["tree"])
    if k == "lift":
        return f"( ( LLift ` {full(t[1])} ) ` {t[2]} )"
    return R(t)


def v(n):
    return ("v", n)


def ab(a, n=1):
    for _ in range(n):
        a = ("abs", a)
    return a


def apl(*xs):
    """Left nested application."""
    cur = xs[0]
    for x in xs[1:]:
        cur = ("app", cur, x)
    return cur


def num(e):
    return ("num", e)


def cmb(name):
    return ("c", name)


def raw(s):
    return ("raw", s)


def PRt(a, b):
    """The Church pair value lambda s . s a b ."""
    return ab(apl(v(0), a, b))


N0 = num("0")
PR00 = PRt(N0, N0)


def totree(s):
    toks = s.split()
    t, i = _tt(toks, 0)
    assert i == len(toks), s
    return t


def _bal(toks, i):
    """Index after the balanced expression starting at i."""
    if toks[i] != "(":
        return i + 1
    d = 0
    j = i
    while True:
        if toks[j] == "(":
            d += 1
        elif toks[j] == ")":
            d -= 1
            if d == 0:
                return j + 1
        j += 1


def _fix(t):
    if t[0] != "c":
        r = R(t)
        if r in LIT:
            return ("c", LIT[r])
    return t


def _tt(toks, i):
    if toks[i] != "(":
        if toks[i] in LETTER:
            return ("c", LETTER[toks[i]]), i + 1
        return ("raw", toks[i]), i + 1
    e = _bal(toks, i)
    w = toks[i + 1]
    if w == "LVar" and e == i + 5 and toks[i + 3].isdigit():
        return ("v", int(toks[i + 3])), e
    if w == "LAbs":
        a, j = _tt(toks, i + 3)
        assert j == e - 1
        return _fix(("abs", a)), e
    if w == "LNum":
        return ("num", " ".join(toks[i + 3:e - 1])), e
    if w == "(" and toks[i + 2] == "LLift":
        a, j = _tt(toks, i + 4)
        if j == e - 4 and toks[j:j + 4] == [")", "`", toks[e - 2], ")"] \
                and toks[e - 2].isdigit():
            return ("lift", a, int(toks[e - 2])), e
    j = _bal(toks, i + 1)
    if j < e and toks[j] == "LApp":
        a, j2 = _tt(toks, i + 1)
        b, j3 = _tt(toks, j + 1)
        if j3 == e - 1:
            return _fix(("app", a, b)), e
    return ("raw", " ".join(toks[i:e])), e


def CLF(T, D):
    """The closedness formula:  substitution at any index from D on does
    not change T."""
    return (f"A. k e. NN0 A. u e. NN0 ( {D} <_ k -> ( k ( LSub ` {T} ) u ) "
            f"= {T} )")


LTN = {(0, 1): "0lt1", (0, 2): "2pos", (0, 3): "3pos", (0, 4): "4pos",
       (0, 5): "5pos"}
P1 = {0: "0p1e1", 1: "1p1e2", 2: "2p1e3", 3: "3p1e4", 4: "4p1e5",
      5: "5p1e6"}


class C2(Ctx):
    """A context that knows the closed combinators."""

    def nn(self, e):
        if e in self.nns:
            return self.nns[e]
        if e.isdigit():
            return self.reg(e, self.P.a1(self.K, f"{e}nn0"))
        t = None
        try:
            t = totree(e)
        except Exception:
            pass
        try:
            t2 = cls(e)
        except Exception:
            t2 = None
        if t2 is not None and t2[0] == "co":
            op = rd(t2[1]["F"])
            A, B = rd(t2[1]["A"]), rd(t2[1]["B"])
            if op == "_C" and B == "2":
                return self.reg(e, self.P.app("bccl", self.nn(A),
                                              self.P.a1(self.K, "2z")))
            if op == "NCPair":
                return self.reg(e, self.P.app("ncpaircl", self.nn(A),
                                              self.nn(B)))
        if t is not None and t[0] == "c" and (
                not COMB[t[1]]["letter"] or
                f" {COMB[t[1]]['letter']} = " in f" {self.K} " or
                f"( {COMB[t[1]]['letter']} e. NN0 /\\ A. k" in self.K):
            s = self.P("simpld", clk(self, t[1]))
            return self.reg(e, s)
        return Ctx.nn(self, e)

    def lt(self, a, b):
        lab = LTN.get((a, b), f"{a}lt{b}")
        return self.P.a1(self.K, lab)


def eqlist(*names):
    """Defining equations of the lettered combinators used."""
    ds = []
    for n in names:
        for d in COMB[n]["deps"]:
            if d not in ds:
                ds.append(d)
    ds.sort(key=ORDER.index)
    return [f"{COMB[d]['letter']} = {R(COMB[d]['tree'])}" for d in ds]


def conjs(xs):
    cur = xs[0]
    for x in xs[1:]:
        cur = f"( {cur} /\\ {x} )"
    return cur


def EQ(*names):
    return conjs(eqlist(*names))


def withq(names, rest):
    """The antecedent ` ( EQ /\\ rest ) ` , or ` rest ` without letters."""
    es = eqlist(*names)
    if not es:
        return rest
    return f"( {conjs(es)} /\\ {rest} )"


def eqsteps(c, *names):
    return [c.h(e) for e in eqlist(*names)]


def clk(c, name):
    """` ( K -> ( X e. NN0 /\\ CLF(X, 0) ) ) ` ."""
    cache = c.__dict__.setdefault("clc", {})
    if name not in cache:
        P = c.P
        d = COMB[name]
        X = R(("c", name))
        f = f"( {X} e. NN0 /\\ {CLF(X, '0')} )"
        if d["letter"] and f in c.K:
            cache[name] = c.h(f)
        elif d["letter"]:
            cache[name] = P.app(d["cl"], *eqsteps(c, name), f=f)
        else:
            cache[name] = P.a1(c.K, d["cl"], f=f)
    return cache[name]


def kdv(*vs):
    return ["$d k u m w $."] + [f"$d k u m w {x} $." for x in vs]


KU = "( k e. NN0 /\\ u e. NN0 )"
CLTXT = ("Here a term is closed from ` D ` on when substitution at any "
         "index at least ` D ` leaves it unchanged.")


def rn(s):
    """Renames the bound variables ` k ` and ` u ` to ` m ` and ` w ` ."""
    return " ".join({"k": "m", "u": "w"}.get(t, t) for t in s.split())


def inst(c, ral, kv="k", uv="u"):
    """From ` ( K -> A. m e. NN0 A. w e. NN0 ( D <_ m -> e ) ) ` get
    ` ( K -> ( D <_ kv -> e ) ) ` ."""
    return spec(c.P, ral, [(kv, c.nn(kv)), (uv, c.nn(uv))])


def cbvbi(P, t):
    """` ( T. -> ( A. k e. NN0 A. u e. NN0 b <-> A. m ... ) ) ` ."""
    b = rd(t[1]["ph"][1]["ph"])
    h1 = eqhyp(P, "k", "m", b)
    h2 = eqhyp(P, "u", "w", subst(b, "k", "m"))
    c = P("cbvral2vw", h1, h2, f=f"( {rd(t)} <-> {rn(rd(t))} )")
    return P("a1i", c, f=f"( T. -> {P.f(c)} )")


def walk(t, out):
    if t[0] == "wral" and rd(t[1]["x"]) == "k":
        out.append(t)
        return
    if t[0] in ("wa", "w3a", "wi"):
        for x in t[1].values():
            walk(x, out)


def clgoal(P, K, T, D, fn):
    """Proves ` ( K -> CLF(T, D) ) ` from ` fn(c3) ` proving the
    substitution equation under ` ( ( Kr /\\ ( k e. NN0 /\\ u e. NN0 ) )
    /\\ D <_ k ) ` , where ` Kr ` is ` K ` with renamed bound
    variables."""
    Kr = rn(K)
    K3 = f"( ( {Kr} /\\ {KU} ) /\\ {D} <_ k )"
    c3 = C2(P, K3)
    s = fn(c3)
    s = P("ex", s)
    s = P("ralrimivva", s, f=f"( {Kr} -> {CLF(T, D)} )")
    rals = []
    walk(wff(K), rals)
    if not rals:
        return s
    bi = P("mptru", P.cong("T.", K, [cbvbi(P, t) for t in rals]))
    return P("sylbi", bi, s)


def lclvar():
    P = Pf()
    K = "( N e. NN0 /\\ D e. NN0 /\\ N < D )"
    T = "( LVar ` N )"

    def fn(c):
        lt = c.tr(c.h("N < D"), c.h("D <_ k"))
        return P.app("lsubvarlt", c.nn("N"), c.nn("k"), c.nn("u"), lt)
    clgoal(P, K, T, "D", fn)
    thm("lclvar", "A variable with index below ` D ` is closed from ` D ` "
        "on.  " + CLTXT, f"|- ( {K} -> {CLF(T, 'D')} )", P,
        dv=kdv("N", "D"), infra=True)


def lclapp():
    P = Pf()
    K = (f"( ( A e. NN0 /\\ B e. NN0 ) /\\ ( {CLF('A', 'D')} /\\ "
         f"{CLF('B', 'D')} ) )")
    T = "( A LApp B )"

    def fn(c):
        dk = c.h("D <_ k")
        ea = P("mpd", dk, inst(c, c.h(rn(CLF("A", "D")))))
        eb = P("mpd", dk, inst(c, c.h(rn(CLF("B", "D")))))
        s = P.app("lsubapp", c.nn("A"), c.nn("B"), c.nn("k"), c.nn("u"))
        return P.rw(s, [ea, eb])
    clgoal(P, K, T, "D", fn)
    thm("lclapp", "An application of terms closed from ` D ` on is closed "
        "from ` D ` on.  " + CLTXT, f"|- ( {K} -> {CLF(T, 'D')} )", P,
        dv=kdv("A", "B", "D"), infra=True)


def lclabs():
    P = Pf()
    D1 = "( D + 1 )"
    K = f"( ( A e. NN0 /\\ D e. NN0 ) /\\ {CLF('A', D1)} )"
    T = "( LAbs ` A )"

    def fn(c):
        k1 = "( k + 1 )"
        lu = LL("u", "0")
        sp = inst(c, c.h(rn(CLF("A", D1))), k1, lu)
        le = c.add1(c.h("D <_ k"))
        e = P("mpd", le, sp)
        s = P.app("lsubabs", c.nn("A"), c.nn("k"), c.nn("u"))
        return P.rw(s, [e])
    clgoal(P, K, T, "D", fn)
    thm("lclabs", "An abstraction is closed from ` D ` on if its body is "
        "closed from ` ( D + 1 ) ` on.  " + CLTXT,
        f"|- ( {K} -> {CLF(T, 'D')} )", P, dv=kdv("A", "D"), infra=True)


def lclnum():
    P = Pf()
    K = "N e. NN0"
    T = "( LNum ` N )"

    def fn(c):
        return P.app("lnumsub", c.nn("N"), c.nn("k"), c.nn("u"))
    clgoal(P, K, T, "D", fn)
    thm("lclnum", "A Church numeral is closed from any ` D ` on, see "
        "~ lnumsub .  " + CLTXT, f"|- ( {K} -> {CLF(T, 'D')} )", P,
        dv=kdv("N", "D"), infra=True)


def lclmono():
    P = Pf()
    K = (f"( ( D e. NN0 /\\ E e. NN0 ) /\\ ( D <_ E /\\ {CLF('T', 'D')} ) )")

    def fn(c):
        le = c.tr(c.h("D <_ E"), c.h("E <_ k"))
        return P("mpd", le, inst(c, c.h(rn(CLF("T", "D")))))
    clgoal(P, K, "T", "E", fn)
    thm("lclmono", "A term closed from ` D ` on is closed from any larger "
        "` E ` on.  " + CLTXT, f"|- ( {K} -> {CLF('T', 'E')} )", P,
        dv=kdv("D", "E", "T"), infra=True)


def lclsubid():
    P = Pf()
    K = f"( ( K e. NN0 /\\ U e. NN0 ) /\\ {CLF('T', '0')} )"
    c = C2(P, K)
    sp = spec(P, c.h(CLF("T", "0")), [("K", c.nn("K")), ("U", c.nn("U"))])
    P("mpd", P.app("nn0ge0", c.nn("K")), sp)
    thm("lclsubid", "Substitution in a closed term does nothing.  " + CLTXT,
        f"|- ( {K} -> ( K ( LSub ` T ) U ) = T )", P,
        dv=kdv("K", "U", "T"), infra=True)



# Substitution and reduction machinery.

M1 = {2: "2m1e1", 3: "3m1e2", 4: "4m1e3", 5: "5m1e4", 1: "1m1e0"}


def sbm(c, t, k, U):
    """Proves ` ( K -> ( k ( LSub ` t ) U ) = t' ) ` structurally.
    Returns ` (t', step) ` ."""
    P = c.P
    kind = t[0]
    nk, nU = c.nn(str(k)), c.nn(R(U))
    if kind == "c":
        return t, P.app("lclsubid", nk, nU, P("simprd", clk(c, t[1])))
    if kind == "num":
        return t, P.app("lnumsub", c.nn(t[1]), nk, nU)
    if kind == "lift":
        assert t[2] == k, (t, k)
        return t[1], P.app("lsublift", c.nn(R(t[1])), nk, nU)
    if kind == "v":
        n = t[1]
        if n < k:
            return t, P.app("lsubvarlt", c.nn(str(n)), nk, nU, c.lt(n, k))
        if n == k:
            return U, P.app("lsubvareq", nk, nU)
        s = P.app("lsubvargt", c.nn(str(n)), nk, nU, c.lt(k, n))
        return v(n - 1), P.rw(s, [P.a1(c.K, M1[n])])
    if kind == "app":
        s = P.app("lsubapp", c.nn(R(t[1])), c.nn(R(t[2])), nk, nU)
        a2, ea = sbm(c, t[1], k, U)
        b2, eb = sbm(c, t[2], k, U)
        return ("app", a2, b2), P.rw(s, [ea, eb])
    if kind == "abs":
        s = P.app("lsubabs", c.nn(R(t[1])), nk, nU)
        eqs = [P.a1(c.K, P1[k])]
        if U[0] == "num":
            eqs.append(P.app("lnumlift", c.nn(U[1]), c.nn("0")))
            U2 = U
        else:
            U2 = ("lift", U, 0)
        s = P.rw(s, eqs)
        a2, ea = sbm(c, t[1], k + 1, U2)
        return ("abs", a2), P.rw(s, [ea])
    raise Fail(f"sbm: cannot substitute into {R(t)}")


def expand(t):
    """Opens a literal combinator at the head."""
    if t[0] == "c" and not COMB[t[1]]["letter"]:
        return COMB[t[1]]["tree"]
    return t


def beta(c, t):
    """One beta step at the root, as a reduction ` ( K -> t RS t' ) ` ."""
    P = c.P
    assert t[0] == "app", t
    f = expand(t[1])
    assert f[0] == "abs", R(f)
    s = P.app("lbetasbeta", c.nn(R(f[1])), c.nn(R(t[2])))
    r, e = sbm(c, f[1], 0, t[2])
    return r, P.rw(s, [e])


def getp(t, path):
    for d in path:
        t = expand(t)
        t = {"L": t[1] if t[0] == "app" else None,
             "R": t[2] if t[0] == "app" else None,
             "B": t[1] if t[0] == "abs" else None}[d]
    return t


def setp(t, path, new):
    if not path:
        return new
    t = expand(t)
    d = path[0]
    if d == "L":
        return ("app", setp(t[1], path[1:], new), t[2])
    if d == "R":
        return ("app", t[1], setp(t[2], path[1:], new))
    return ("abs", setp(t[1], path[1:], new))


def rhs(P, s):
    t = P.imp(s)[1]
    return totree(rd(t[1]["B"]))


class Red:
    """A chain of reductions of a term under a context."""

    def __init__(self, c, t):
        self.c = c
        self.P = c.P
        self.cur = t
        self.steps = []

    def at(self, path, fn):
        sub = getp(self.cur, path)
        new, s = fn(sub)
        for i in range(len(path) - 1, -1, -1):
            par = expand(getp(self.cur, path[:i]))
            d = path[i]
            if d == "L":
                s = self.P.app("lbetasapp1", s, self.c.nn(R(par[2])))
            elif d == "R":
                s = self.P.app("lbetasapp2", s, self.c.nn(R(par[1])))
            else:
                s = self.P.app("lbetasabs", s)
        self.cur = setp(self.cur, path, new)
        self.steps.append(s)
        return s

    def beta(self, path=""):
        return self.at(path, lambda t: beta(self.c, t))

    def step(self, path, s):
        """Uses a given reduction step for the subterm at ` path ` ."""
        return self.at(path, lambda t: (rhs(self.P, s), s))

    def lem(self, path, label, *es, h=()):
        s = self.P.app(label, *[self.c.nn(e) for e in es], h=list(h))
        return self.step(path, s)

    def rw(self, eqs):
        """Rewrites the result of the last step with equalities."""
        s = self.P.rw(self.steps[-1], eqs)
        self.steps[-1] = s
        self.cur = rhs(self.P, s)
        return s

    def done(self):
        cur = self.steps[0]
        for s in self.steps[1:]:
            cur = self.P.app("lbetastr", cur, s)
        return cur


def rel3(P, s):
    t = P.imp(s)[1]
    return rd(t[1]["A"]), rd(t[1]["B"])


# Closed combinators.

ORDER = []


def defcomb(name, tree, cl, letter=None, hyp=None, text=""):
    deps = []
    for x in ORDER:
        if COMB[x]["letter"] and uses(tree, x, set()):
            for y in COMB[x]["deps"]:
                if y not in deps:
                    deps.append(y)
    if letter:
        deps.append(name)
    deps.sort(key=lambda x: ORDER.index(x) if x in ORDER else 99)
    COMB[name] = dict(tree=tree, letter=letter, hyp=hyp, cl=cl, deps=deps,
                      text=text)
    ORDER.append(name)
    if letter:
        LETTER[letter] = name
    else:
        LIT[R(tree)] = name


def uses(t, name, seen):
    if t[0] == "c":
        if t[1] == name:
            return True
        return uses(COMB[t[1]]["tree"], name, seen)
    if t[0] in ("app",):
        return uses(t[1], name, seen) or uses(t[2], name, seen)
    if t[0] in ("abs", "lift"):
        return uses(t[1], name, seen)
    return False


def clp(c, t, d):
    """` ( K -> CLF(t, d) ) ` by the structure of ` t ` ."""
    P = c.P
    k = t[0]
    if k == "v":
        return P.app("lclvar", c.nn(str(t[1])), c.nn(str(d)), c.lt(t[1], d),
                     f=CLF(R(t), d))
    if k == "app":
        return P.app("lclapp", c.nn(R(t[1])), c.nn(R(t[2])),
                     clp(c, t[1], d), clp(c, t[2], d))
    if k == "abs":
        s = clp(c, t[1], d + 1)
        s = P.rwr(s, CLF(R(t[1]), f"( {d} + 1 )"), [P.a1(c.K, P1[d])])
        return P.app("lclabs", c.nn(R(t[1])), c.nn(str(d)), s)
    if k == "num":
        return P.app("lclnum", c.nn(t[1]), f=CLF(R(t), d))
    if k == "c":
        s0 = P("simprd", clk(c, t[1]))
        if d == 0:
            return s0
        return P.app("lclmono", c.nn("0"), c.nn(str(d)),
                     P.app("nn0ge0", c.nn(str(d))), s0)
    raise Fail(f"clp: {R(t)}")


def clthm(name, text):
    d = COMB[name]
    K = EQ(name) if d["letter"] else "T."
    P = Pf()
    c = C2(P, K)
    T = d["tree"]
    n = Ctx.nn(c, R(T))
    cl = clp(c, T, 0)
    j = P("jca", n, cl)
    X = R(("c", name))
    G = f"( {X} e. NN0 /\\ {CLF(X, '0')} )"
    if d["letter"]:
        eq = P("eqcomd", hypeq(c, name))
        j = P.rw(j, [eq])
        G = f"( {K} -> {G} )"
    else:
        P("mptru", j)
    thm(d["cl"], text + "  " + CLTXT, f"|- {G}", P,
        dv=kdv(*[COMB[x]["letter"] for x in d["deps"]]), infra=True)


# Iteration.

def literred():
    P = Pf()
    X = "( Y ` 0 )"
    RAL = f"A. i e. NN0 ( F LApp ( Y ` i ) ) {RS} ( Y ` ( i + 1 ) )"
    K = f"( ( N e. NN0 /\\ F e. NN0 /\\ {X} e. NN0 ) /\\ {RAL} )"
    TS = iterseq("F", X)

    def TT(n):
        return f"( {TS} ` {n} )"
    eqT = eqid(P, TS)
    c = C2(P, K)
    b = P.app("lnumbeta2", c.nn("N"), c.nn("F"), c.nn(X), h=[eqT])
    tmpl = f"{TT('m')} {RS} ( Y ` m )"
    hs = [eqhyp(P, "m", x, tmpl) for x in ("0", "j", "( j + 1 )", "N")]
    t0 = P.app("lappiter0", c.nn(X), h=[eqT])
    rf = P.app("lbetasrefl", c.nn(X))
    base = P.rwr(rf, subst(tmpl, "m", "0"), [t0])
    ih = subst(tmpl, "m", "j")
    K2 = f"( ( {K} /\\ j e. NN0 ) /\\ {ih} )"
    c2 = C2(P, K2)
    su = P.app("lappitersuc", c2.nn("j"), h=[eqT])
    a = P.app("lbetasapp2", c2.h(ih), c2.nn("F"))
    r = spec1(P, c2.h(RAL), "i", "j", c2.nn("j"))
    st = P.rwr(P.app("lbetastr", a, r), subst(tmpl, "m", "( j + 1 )"), [su])
    ind = P("nn0indd", *hs, base, st)
    fin = nfinal(P, K, ind, "N")
    P.app("lbetastr", b, fin)
    thm("literred", "Iteration with a Church numeral:  if ` F ` applied to "
        "every term of the sequence ` Y ` reduces to the next term, then the "
        "numeral of ` N ` applied to ` F ` and to the first term reduces to "
        "the term with index ` N ` .  Proved with ~ lnumbeta2 .",
        f"|- ( {K} -> ( ( ( LNum ` N ) LApp F ) LApp {X} ) {RS} "
        f"( Y ` N ) )", P,
        dv=["$d x y F $.", "$d x y Y $.", "$d x y i j m $.", "$d i j m F $.",
            "$d i j m Y $.", "$d i j m N $."], infra=True)


def NA(e):
    return num(e)


def lprsel():
    P = Pf()
    K = "( A e. NN0 /\\ B e. NN0 /\\ C e. NN0 )"
    c = C2(P, K)
    t = ("app", PRt(num("A"), num("B")), raw("C"))
    r = Red(c, t)
    r.beta()
    s = r.done()
    thm("lprsel", "The Church pair of two numerals, the term "
        "lambda s . s a b , applied to a term ` C ` reduces to ` C ` "
        "applied to the two numerals.", f"|- ( {K} -> {P.f(s)[len(K)+6:-2]} )",
        P, infra=True)


def ltruered():
    P = Pf()
    K = "( A e. NN0 /\\ B e. NN0 )"
    c = C2(P, K)
    r = Red(c, apl(cmb("TRUE"), raw("A"), raw("B")))
    r.beta("L")
    r.beta()
    s = r.done()
    thm("ltruered", "The term lambda a b . a applied to two terms reduces "
        "to the first one.", f"|- ( {K} -> {P.cons(s)} )", P, infra=True)


def lfalsered():
    P = Pf()
    K = "( A e. NN0 /\\ B e. NN0 )"
    c = C2(P, K)
    TS = iterseq("A", "B")
    b = P.app("lnumbeta2", c.nn("0"), c.nn("A"), c.nn("B"), h=[eqid(P, TS)])
    P.rw(b, [P.app("lappiter0", c.nn("B"), h=[eqid(P, TS)])])
    thm("lfalsered", "The Church numeral of zero, which is the term "
        "lambda a b . b , applied to two terms reduces to the second one.",
        f"|- ( {K} -> ( ( ( LNum ` 0 ) LApp A ) LApp B ) {RS} B )", P,
        dv=["$d x y A $.", "$d x y B $."], infra=True)


def lpairred():
    P = Pf()
    K = "( A e. NN0 /\\ B e. NN0 )"
    c = C2(P, K)
    r = Red(c, apl(cmb("PAIR"), num("A"), num("B")))
    r.beta("L")
    r.beta()
    s = r.done()
    thm("lpairred", "The pairing term lambda a b s . s a b applied to two "
        "Church numerals reduces to their Church pair.",
        f"|- ( {K} -> {P.cons(s)} )", P, infra=True)



def ycl(c, Ym, Yb, arg):
    """` ( K -> ( Ym ` arg ) = Yb(arg) ) ` ."""
    P = c.P
    e = eqid(P, Ym)
    val = subst(Yb, "z", arg)
    ex = P.a1(c.K, "fvex", f=f"{val} e. _V")
    h = P.cong(f"z = {arg}", Yb, [P("id", f=f"( z = {arg} -> z = {arg} )")])
    return P("fvmptd3", e, h, c.nn(arg), ex)


def iterate(r, path, Yb, fix0, fixN, stepfn):
    """Replaces ` ( ( ( LNum ` N ) LApp F ) LApp X ) ` at ` path ` by
    ` Yb(N) ` with ~ literred .  ` fix0(c, e) ` turns
    ` ( K -> ( Ym ` 0 ) = Yb(0) ) ` into ` ( K -> ( Ym ` 0 ) = X ) ` ,
    ` fixN(c, e) ` rewrites the value at ` N ` , ` stepfn(c2, Ym) ` proves
    the step under ` ( K /\\ i e. NN0 ) ` ."""
    c, P = r.c, r.P
    Ym = f"( z e. NN0 |-> {Yb} )"
    sub = getp(r.cur, path)
    Nx = sub[1][1][1]
    F = sub[1][2]
    X0 = sub[2]
    e0 = fix0(c, ycl(c, Ym, Yb, "0"))
    ny0 = P.rwr(c.nn(R(X0)), f"( {Ym} ` 0 ) e. NN0", [e0])
    c2 = C2(P, f"( {c.K} /\\ i e. NN0 )")
    st = stepfn(c2, Ym)
    ral = P("ralrimiva", st)
    L = P.app("literred", c.nn(Nx), c.nn(R(F)), ny0, ral)
    L = P.rw(L, [e0])
    eN = fixN(c, ycl(c, Ym, Yb, Nx))
    L = P.rw(L, [eN])
    return r.step(path, L)


def hypeq(c, name):
    """` ( K -> X = def ) ` for a lettered combinator."""
    d = COMB[name]
    return c.h(f"{d['letter']} = {R(d['tree'])}")


def fold(r, name, start):
    """Finishes a reduction of the opened combinator ` name ` :  returns
    ` ( K -> start RS cur ) ` with the letter in ` start ` ."""
    s = r.done()
    return r.P.rwr(s, f"{R(start)} {RS} {R(r.cur)}", [hypeq(r.c, name)])


def p1simp(c, d):
    """` ( K -> if ( ( d + 1 ) = 0 , 0 , ( ( d + 1 ) - 1 ) ) = d ) ` ."""
    P = c.P
    e = f"( {d} + 1 )"
    ne = P.app("nnne0", P.app("nn0p1nn", c.nn(d)))
    a = P.app("ifnefalse", ne, f=f"if ( {e} = 0 , 0 , ( {e} - 1 ) ) = "
              f"( {e} - 1 )")
    return P("eqtrd", a, P("pncand", c.cc(d), c.cc("1")))


def if0simp(c):
    """` ( K -> if ( 0 = 0 , 0 , ( 0 - 1 ) ) = 0 ) ` ."""
    P = c.P
    s = P("iftrue", f="( 0 = 0 -> if ( 0 = 0 , 0 , ( 0 - 1 ) ) = 0 )")
    s = P("ax-mp", P("eqid", f="0 = 0"), s)
    return P("a1i", s, f=f"( {c.K} -> {P.f(s)} )")


def opened(name):
    return COMB[name]["tree"]


def lpsred():
    P = Pf()
    K = withq(["PS"], "( A e. NN0 /\\ B e. NN0 )")
    c = C2(P, K)
    X = PRt(num("A"), num("B"))
    r = Red(c, ("app", opened("PS"), X))
    r.beta()
    r.lem("", "lprsel", "A", "B", R(getp(r.cur, "R")))
    r.beta("L")
    r.beta()
    r.lem("R", "lnumsucred", "B")
    r.lem("", "lpairred", "B", "( B + 1 )")
    s = fold(r, "PS", ("app", cmb("PS"), X))
    thm("lpsred", "The step of the predecessor term, written "
        "lambda p . p ( lambda x y . PAIR y ( SUC y ) ) with the pairing "
        "term of ~ lpairred and the successor term of ~ lnumsucred , maps "
        "the Church pair of ` A ` and ` B ` to the Church pair of ` B ` and "
        "` ( B + 1 ) ` .", f"|- ( {K} -> {P.cons(s)} )", P,
        infra=True)


def lpredred():
    P = Pf()
    K = withq(["PRED"], "N e. NN0")
    c = C2(P, K)
    X = num("( N + 1 )")
    r = Red(c, ("app", opened("PRED"), X))
    r.beta()
    Yb = R(PRt(num("if ( z = 0 , 0 , ( z - 1 ) )"), num("z")))

    def fix0(c, e):
        return c.P.rw(e, [if0simp(c)])

    def fixN(c, e):
        return c.P.rw(e, [p1simp(c, "N")])

    def stepfn(c2, Ym):
        P = c2.P
        x = "if ( i = 0 , 0 , ( i - 1 ) )"
        K2 = c2.K
        ca = C2(P, f"( {K2} /\\ i = 0 )")
        cb = C2(P, f"( {K2} /\\ -. i = 0 )")
        ne = P("neqned", cb.h("-. i = 0"))
        nn = P("sylibr", P("jca", cb.nn("i"), ne), P(
            "elnnne0", f="( i e. NN <-> ( i e. NN0 /\\ i =/= 0 ) )"))
        xn = P("ifclda", ca.nn("0"), P.app("nnm1nn0", nn),
               f=f"( {K2} -> {x} e. NN0 )")
        c2.reg(x, xn)
        red = P.app("lpsred", *eqsteps(c2, "PS"), c2.nn(x), c2.nn("i"))
        ei = ycl(c2, Ym, Yb, "i")
        ei1 = P.rw(ycl(c2, Ym, Yb, "( i + 1 )"), [p1simp(c2, "i")])
        return P.rwr(red, f"( {R(cmb('PS'))} LApp ( {Ym} ` i ) ) {RS} "
                     f"( {Ym} ` ( i + 1 ) )", [ei, ei1])
    iterate(r, "L", Yb, fix0, fixN, stepfn)
    r.lem("", "lprsel", "N", "( N + 1 )", R(cmb("TRUE")))
    r.lem("", "ltruered", R(num("N")), R(num("( N + 1 )")))
    s = fold(r, "PRED", ("app", cmb("PRED"), X))
    thm("lpredred", "The predecessor term lambda n . n P ( PAIR 0 0 ) TRUE "
        "applied to the Church numeral of ` ( N + 1 ) ` reduces to the "
        "Church numeral of ` N ` , where ` P ` is the step of ~ lpsred and "
        "TRUE is the term of ~ ltruered .  The iteration of ~ literred "
        "goes through the pairs ` <. ( i - 1 ) , i >. ` .",
        f"|- ( {K} -> {P.cons(s)} )", P,
        dv=["$d i z P $.", "$d i z R $.", "$d i z N $."], infra=True)


EXTRA["NC1st"] = lambda c, A: c.P.app("nc1stcl", c.nn(A))
EXTRA["NC2nd"] = lambda c, A: c.P.app("nc2ndcl", c.nn(A))


def lemq(r, path, label, names, *es):
    """A reduction lemma with defining equations in its antecedent."""
    s = r.P.app(label, *eqsteps(r.c, *names), *[r.c.nn(e) for e in es])
    return r.step(path, s)


def csred(a, K, label, text):
    P = Pf()
    c = C2(P, K)
    X = PRt(num(a), num("B"))
    r = Red(c, ("app", opened("CS"), X))
    r.beta()
    r.lem("", "lprsel", a, "B", R(getp(r.cur, "R")))
    r.beta("L")
    r.beta()
    F, X2 = getp(r.cur, "LR"), getp(r.cur, "R")
    TS = iterseq(R(F), R(X2))
    eT = eqid(P, TS)
    r.step("", P.app("lnumbeta2", c.nn(a), c.nn(R(F)), c.nn(R(X2)), h=[eT]))
    if a == "0":
        r.rw([P.app("lappiter0", c.nn(R(X2)), h=[eT])])
        r.lem("LR", "lnumsucred", "B")
        r.lem("", "lpairred", "( B + 1 )", "0")
    else:
        TA = f"( {TS} ` A )"
        c.reg(TA, P.app("lappitercl", c.nn("A"), c.nn(R(F)), c.nn(R(X2)),
                        h=[eT]))
        r.rw([P.app("lappitersuc", c.nn("A"), h=[eT])])
        r.beta()
        lemq(r, "LR", "lpredred", ["PRED"], "A")
        r.lem("R", "lnumsucred", "B")
        r.lem("", "lpairred", "A", "( B + 1 )")
    s = fold(r, "CS", ("app", cmb("CS"), X))
    thm(label, text, f"|- ( {K} -> {P.cons(s)} )", P,
        dv=["$d x y $.", "$d x y A $.", "$d x y B $."], infra=True)


CSTEXT = ("the Cantor step term lambda p . p ( lambda a b . a ( lambda z . "
          "PAIR ( PRED a ) ( SUC b ) ) ( PAIR ( SUC b ) 0 ) ) , with the "
          "predecessor term of ~ lpredred ")


def lcsred0():
    csred("0", withq(["CS"], "B e. NN0"), "lcsred0",
          "The step of the Cantor enumeration of pairs at a pair with first "
          "component zero:  " + CSTEXT + "maps the Church pair of ` 0 ` and "
          "` B ` to the Church pair of ` ( B + 1 ) ` and ` 0 ` , compare ~ "
          "ncpair0suc .")


def lcsredsuc():
    csred("( A + 1 )", withq(["CS"], "( A e. NN0 /\\ B e. NN0 )"),
          "lcsredsuc",
          "The step of the Cantor enumeration of pairs at a pair with "
          "positive first component:  " + CSTEXT + "maps the Church pair of "
          "` ( A + 1 ) ` and ` B ` to the Church pair of ` A ` and "
          "` ( B + 1 ) ` , compare ~ ncpairsuc .")


def split2(c, cond, fa, fb):
    a = fa(C2(c.P, f"( {c.K} /\\ {cond} )"))
    b = fb(C2(c.P, f"( {c.K} /\\ -. {cond} )"))
    return c.P("pm2.61dan", a, b)


def lcsstep():
    P = Pf()
    K = withq(["CS"], "N e. NN0")
    c = C2(P, K)
    a, b = "( NC1st ` N )", "( NC2nd ` N )"
    N1 = "( N + 1 )"
    goal = (f"( S LApp {R(PRt(num(a), num(b)))} ) {RS} "
            f"{R(PRt(num(f'( NC1st ` {N1} )'), num(f'( NC2nd ` {N1} )')))}")

    def proj(cc, e1, x, y):
        f1 = P("eqtrd", P.cong(cc.K, f"( NC1st ` {N1} )", [e1]),
               P.app("nc1stpair", cc.nn(x), cc.nn(y)))
        f2 = P("eqtrd", P.cong(cc.K, f"( NC2nd ` {N1} )", [e1]),
               P.app("nc2ndpair", cc.nn(x), cc.nn(y)))
        return f1, f2

    def fa(ca):
        ha = ca.h(f"{a} = 0")
        e12 = P.app("ncpair1st2nd", ca.nn("N"))
        e = P.rw(e12, [ha])
        e = P("oveq1d", e, f=f"( {ca.K} -> ( ( 0 NCPair {b} ) + 1 ) = {N1} )")
        e1 = P("eqtr3d", e, P.app("ncpair0suc", ca.nn(b)))
        f1, f2 = proj(ca, e1, f"( {b} + 1 )", "0")
        red = P.app("lcsred0", *eqsteps(ca, "CS"), ca.nn(b))
        return P.rwr(red, goal, [ha, f1, f2])

    def fb(cb):
        ne = P("neqned", cb.h(f"-. {a} = 0"))
        nn = P("sylibr", P("jca", cb.nn(a), ne), P(
            "elnnne0", f=f"( {a} e. NN <-> ( {a} e. NN0 /\\ {a} =/= 0 ) )"))
        a1 = f"( {a} - 1 )"
        cb.reg(a1, P.app("nnm1nn0", nn))
        ea = P("npcand", cb.cc(a), cb.cc("1"))
        e12 = P.app("ncpair1st2nd", cb.nn("N"))
        e = P.rwr(e12, f"( ( {a1} + 1 ) NCPair {b} ) = N", [ea])
        e = P("oveq1d", e,
              f=f"( {cb.K} -> ( ( ( {a1} + 1 ) NCPair {b} ) + 1 ) = {N1} )")
        e1 = P("eqtr3d", e, P.app("ncpairsuc", cb.nn(a1), cb.nn(b)))
        f1, f2 = proj(cb, e1, a1, f"( {b} + 1 )")
        red = P.app("lcsredsuc", *eqsteps(cb, "CS"), cb.nn(a1), cb.nn(b))
        return P.rwr(red, goal, [P("eqcomd", ea), f1, f2])
    split2(c, f"{a} = 0", fa, fb)
    thm("lcsstep", "The Cantor step term of ~ lcsred0 maps the Church pair "
        "of the two components of ` N ` to the Church pair of the two "
        "components of ` ( N + 1 ) ` .", f"|- ( {K} -> {goal} )", P,
        infra=True)


def ncred(name, sel, label, proj, text):
    P = Pf()
    K = withq([name], "N e. NN0")
    c = C2(P, K)
    X = num("N")
    r = Red(c, ("app", opened(name), X))
    r.beta()
    Yb = R(PRt(num("( NC1st ` z )"), num("( NC2nd ` z )")))

    def fix0(c, e):
        return c.P.rw(e, [c.P.a1(c.K, "nc1st0"), c.P.a1(c.K, "nc2nd0")])

    def fixN(c, e):
        return e

    def stepfn(c2, Ym):
        P = c2.P
        red = P.app("lcsstep", *eqsteps(c2, "CS"), c2.nn("i"))
        ei = ycl(c2, Ym, Yb, "i")
        ei1 = ycl(c2, Ym, Yb, "( i + 1 )")
        return P.rwr(red, f"( S LApp ( {Ym} ` i ) ) {RS} "
                     f"( {Ym} ` ( i + 1 ) )", [ei, ei1])
    iterate(r, "L", Yb, fix0, fixN, stepfn)
    a, b = "( NC1st ` N )", "( NC2nd ` N )"
    r.lem("", "lprsel", a, b, R(sel))
    r.lem("", proj, R(num(a)), R(num(b)))
    s = fold(r, name, ("app", cmb(name), X))
    thm(label, text, f"|- ( {K} -> {P.cons(s)} )", P,
        dv=["$d i z $.", "$d i z S $.", "$d i z N $."], infra=True)


def fulleqs(c, name):
    """Defining equations with everything written out, under ` K ` ."""
    out = []
    for d in COMB[name]["deps"]:
        X = full(cmb(d))
        out.append(c.P.a1(c.K, "eqid", f=f"{X} = {X}"))
    return out


def fullnn(c, name):
    X = full(cmb(name))
    return c.P("simpld", c.P.app(COMB[name]["cl"], *fulleqs(c, name),
                                 f=f"( {X} e. NN0 /\\ {CLF(X, '0')} )"))


def lamdefnc(name, red, F, Ff, label, text):
    P = Pf()
    c = C2(P, "T.")
    c2 = C2(P, "( T. /\\ n e. NN0 )")
    s = P.app(red, *fulleqs(c2, name), c2.nn("n"))
    ral = P("ralrimiva", s)
    t = P.app("lamdeftot", fullnn(c, name), P.a1("T.", Ff), ral)
    P("mptru", t)
    thm(label, text, f"|- {F} e. LamDef", P)


def ltsred():
    P = Pf()
    K = withq(["TS"], "( A e. NN0 /\\ B e. NN0 )")
    c = C2(P, K)
    X = PRt(num("A"), num("B"))
    r = Red(c, ("app", opened("TS"), X))
    r.beta()
    r.lem("", "lprsel", "A", "B", R(getp(r.cur, "R")))
    r.beta("L")
    r.beta()
    r.lem("LR", "lnumsucred", "A")
    r.lem("RR", "lnumsucred", "A")
    r.lem("R", "lnumaddred", "B", "( A + 1 )")
    r.lem("", "lpairred", "( A + 1 )", "( B + ( A + 1 ) )")
    s = fold(r, "TS", ("app", cmb("TS"), X))
    thm("ltsred", "The step of the triangular numbers, the term "
        "lambda p . p ( lambda i t . PAIR ( SUC i ) ( ADD t ( SUC i ) ) ) "
        "with the terms of ~ lpairred , ~ lnumsucred and ~ lnumaddred , maps "
        "the Church pair of ` A ` and ` B ` to the Church pair of "
        "` ( A + 1 ) ` and ` ( B + ( A + 1 ) ) ` .",
        f"|- ( {K} -> {P.cons(s)} )", P, infra=True)


def ltrired():
    P = Pf()
    K = withq(["TRI"], "N e. NN0")
    c = C2(P, K)
    X = num("N")
    r = Red(c, ("app", opened("TRI"), X))
    r.beta()
    Yb = R(PRt(num("z"), num("( ( z + 1 ) _C 2 )")))

    def fix0(c, e):
        P = c.P
        t0 = P.app("ncpairtri", c.nn("0"))
        b0 = P.app("bc0k", P.a1(c.K, "2nn"))
        z = P.eqs(t0, P.cong(c.K, "( ( 0 _C 2 ) + 0 )", [b0]),
                  P.a1(c.K, "00id"))
        return P.rw(e, [z])

    def fixN(c, e):
        return e

    def stepfn(c2, Ym):
        P = c2.P
        b = "( ( i + 1 ) _C 2 )"
        red = P.app("lts" + "red", *eqsteps(c2, "TS"), c2.nn("i"), c2.nn(b))
        ei = ycl(c2, Ym, Yb, "i")
        tri = P.app("ncpairtri", c2.nn("( i + 1 )"))
        ei1 = P.rw(ycl(c2, Ym, Yb, "( i + 1 )"), [tri])
        return P.rwr(red, f"( H LApp ( {Ym} ` i ) ) {RS} "
                     f"( {Ym} ` ( i + 1 ) )", [ei, ei1])
    iterate(r, "L", Yb, fix0, fixN, stepfn)
    b = "( ( N + 1 ) _C 2 )"
    r.lem("", "lprsel", "N", b, R(N0))
    r.lem("", "lfalsered", R(num("N")), R(num(b)))
    s = fold(r, "TRI", ("app", cmb("TRI"), X))
    thm("ltrired", "The term lambda n . n H ( PAIR 0 0 ) 0 , with the step "
        "term ` H ` of ~ ltsred , applied to the Church numeral of ` N ` "
        "reduces to the Church numeral of the triangular number "
        "` ( ( N + 1 ) _C 2 ) ` .", f"|- ( {K} -> {P.cons(s)} )", P,
        dv=["$d i z $.", "$d i z H $.", "$d i z N $."], infra=True)


def lncpairred():
    P = Pf()
    K = withq(["CP"], "( A e. NN0 /\\ B e. NN0 )")
    c = C2(P, K)
    r = Red(c, apl(opened("CP"), num("A"), num("B")))
    r.beta("L")
    r.beta()
    r.lem("LRR", "lnumaddred", "A", "B")
    lemq(r, "LR", "ltrired", ["TRI"], "( A + B )")
    r.lem("", "lnumaddred", "( ( ( A + B ) + 1 ) _C 2 )", "B")
    r.rw([P("eqcomd", P.app("ncpairval", c.nn("A"), c.nn("B")))])
    s = fold(r, "CP", apl(cmb("CP"), num("A"), num("B")))
    thm("lncpairred", "The Cantor pairing term "
        "lambda a b . ADD ( W ( ADD a b ) ) b , with the addition term of ~ "
        "lnumaddred and the triangular number term ` W ` of ~ ltrired , "
        "applied to the Church numerals of ` A ` and ` B ` reduces to the "
        "Church numeral of ` ( A NCPair B ) ` , see ~ ncpairval .",
        f"|- ( {K} -> {P.cons(s)} )", P, infra=True)


KF = "( F : NN0 --> NN0 /\\ F e. LamDef )"
KG = "( G : NN0 --> NN0 /\\ G e. LamDef )"
KFG = f"( {KF} /\\ {KG} )"
RFx = f"A. x e. NN0 ( f LApp ( LNum ` x ) ) {RS} ( LNum ` ( F ` x ) )"
RGy = f"A. y e. NN0 ( g LApp ( LNum ` y ) ) {RS} ( LNum ` ( G ` y ) )"


def fgcase(P, K, inner, G0):
    """Unpacks the terms ` f ` and ` g ` of ~ lamdefred and proves
    ` ( K -> G0 ) ` from ` inner(c4) ` proving it under the context with
    ` f ` , ` g ` and their reductions."""
    c = C2(P, K)
    eF = P.app("lamdefred", c.h("F : NN0 --> NN0"), c.h("F e. LamDef"),
               f=f"E. f e. NN0 {RFx}")
    K2 = f"( ( {K} /\\ f e. NN0 ) /\\ {RFx} )"
    c2 = C2(P, K2)
    eG = P.app("lamdefred", c2.h("G : NN0 --> NN0"), c2.h("G e. LamDef"),
               f=f"E. g e. NN0 {RGy}")
    K4 = f"( ( {K2} /\\ g e. NN0 ) /\\ {RGy} )"
    c4 = C2(P, K4)
    x = inner(c4)
    x = P("rexlimdva", P("ex", x),
          f=f"( {K2} -> ( E. g e. NN0 {RGy} -> {G0} ) )")
    x = P("mpd", eG, x)
    x = P("rexlimdva", P("ex", x),
          f=f"( {K} -> ( E. f e. NN0 {RFx} -> {G0} ) )")
    return P("mpd", eF, x)


def fgdv(*names):
    bs = "f g n x y i z a b"
    ls = [COMB[d]["letter"] for d in eqlist_names(*names)]
    return [f"$d {bs} $."] + [f"$d {bs} {v} $." for v in ["F", "G"] + ls]


def eqlist_names(*names):
    ds = []
    for n in names:
        for d in COMB[n]["deps"]:
            if d not in ds:
                ds.append(d)
    ds.sort(key=ORDER.index)
    return ds


def lamdefpairlem():
    P = Pf()
    K = f"( {ABS('CP')} /\\ {KFG} )"
    G0 = "( F prPair G ) e. LamDef"
    T = ab(apl(cmb("CP"), ("app", ("lift", raw("f"), 0), v(0)),
               ("app", ("lift", raw("g"), 0), v(0))))

    def inner(c4):
        hF, hG = c4.h("F : NN0 --> NN0"), c4.h("G : NN0 --> NN0")
        c5 = C2(P, f"( {c4.K} /\\ n e. NN0 )")
        nn = c5.h("n e. NN0")
        hF5, hG5 = c5.h("F : NN0 --> NN0"), c5.h("G : NN0 --> NN0")
        c5.reg("( F ` n )", P.app("ffvelcdm", hF5, nn))
        c5.reg("( G ` n )", P.app("ffvelcdm", hG5, nn))
        r = Red(c5, ("app", T, num("n")))
        r.beta()
        r.step("LR", spec1(P, c5.h(RFx), "x", "n", nn))
        r.step("R", spec1(P, c5.h(RGy), "y", "n", nn))
        absred(r, "", "CP", "( F ` n )", "( G ` n )")
        s = r.done()
        e = P.app("prpairfv2", hF5, hG5, nn)
        s = P.rwr(s, f"( {R(T)} LApp ( LNum ` n ) ) {RS} ( LNum ` ( "
                  f"( F prPair G ) ` n ) )", [e])
        ral = P("ralrimiva", s)
        return P.app("lamdeftot", c4.nn(R(T)), P.app("prpairf", hF, hG), ral)
    fgcase(P, K, inner, G0)
    thm("lamdefpairlem", "Lemma for ~ lamdefpair , with the Cantor pairing "
        "term ` C ` of ~ lncpairred given by its properties.",
        f"|- ( {K} -> {G0} )", P, dv=fgdv("CP"), infra=True)


def closedfrom(lem, names, G0, label, text):
    P = Pf()
    K = KFG
    c = C2(P, K)
    hs = [c.h(x) for x in ("F : NN0 --> NN0", "F e. LamDef",
                           "G : NN0 --> NN0", "G e. LamDef")]
    eqs = []
    for d in names:
        eqs += absfacts(c, d)
    P.app(lem, *eqs, *hs, f=G0)
    thm(label, text, f"|- ( {K} -> {G0} )", P)


RECN = ["NC1", "NC2", "CP"]


def HX(name):
    X = COMB[name]["letter"]
    return f"( {X} e. NN0 /\\ {CLF(X, '0')} )"


RXS = {
    "NC1": f"A. a e. NN0 ( Q LApp ( LNum ` a ) ) {RS} ( LNum ` ( NC1st ` a "
           f") )",
    "NC2": f"A. a e. NN0 ( V LApp ( LNum ` a ) ) {RS} ( LNum ` ( NC2nd ` a "
           f") )",
    "CP": f"A. a e. NN0 A. b e. NN0 ( ( C LApp ( LNum ` a ) ) LApp ( LNum ` "
          f"b ) ) {RS} ( LNum ` ( a NCPair b ) )",
}


def ABS(*names):
    """Closedness and computation hypotheses for opaque combinators."""
    return conjs([f"( {HX(n)} /\\ {RXS[n]} )" for n in names])


def absred(r, path, name, *args):
    """Uses the computation hypothesis of an opaque combinator."""
    c = r.c
    ral = c.h(RXS[name])
    if len(args) == 1:
        s = spec1(c.P, ral, "a", args[0], c.nn(args[0]))
    else:
        s = spec(c.P, ral, [(args[0], c.nn(args[0])),
                            (args[1], c.nn(args[1]))])
    return r.step(path, s)


def absfacts(c, name):
    """Under ` K ` , the leaves of the hypotheses ` ABS(name) ` for the
    written out combinator:  membership, closedness, computation."""
    P = c.P
    X = full(cmb(name))
    cl = P.app(COMB[name]["cl"], *fulleqs(c, name),
               f=f"( {X} e. NN0 /\\ {CLF(X, '0')} )")
    out = [P("simpld", cl), P("simprd", cl)]
    red = {"NC1": "lnc1stred", "NC2": "lnc2ndred", "CP": "lncpairred"}[name]
    if name == "CP":
        c2 = C2(P, f"( {c.K} /\\ ( a e. NN0 /\\ b e. NN0 ) )")
        s = P.app(red, *fulleqs(c2, name), c2.nn("a"), c2.nn("b"))
        out.append(P("ralrimivva", s))
    else:
        c2 = C2(P, f"( {c.K} /\\ a e. NN0 )")
        s = P.app(red, *fulleqs(c2, name), c2.nn("a"))
        out.append(P("ralrimiva", s))
    return out


def recstep(E, N):
    G3 = ("lift", ("lift", ("lift", E, 0), 1), 2)
    return ab(("app", v(0), ab(apl(
        cmb("PAIR"), ("app", cmb("SUC"), v(1)),
        ("app", G3, apl(cmb("CP"), ("app", cmb("NC1"), N),
                        apl(cmb("CP"), v(1), v(0))))), 2)))


def lrecstep():
    P = Pf()
    RE = f"A. x e. NN0 ( E LApp ( LNum ` x ) ) {RS} ( LNum ` ( G ` x ) )"
    K = (f"( {ABS('NC1', 'CP')} /\\ ( ( ( E e. NN0 /\\ N e. NN0 ) /\\ "
              f"( G : NN0 --> NN0 /\\ {RE} ) ) /\\ ( I e. NN0 /\\ "
              f"X e. NN0 ) ) )")
    c = C2(P, K)
    a = "( NC1st ` N )"
    T = recstep(raw("E"), num("N"))
    r = Red(c, ("app", T, PRt(num("I"), num("X"))))
    r.beta()
    r.lem("", "lprsel", "I", "X", R(getp(r.cur, "R")))
    r.beta("L")
    r.beta()
    r.lem("LR", "lnumsucred", "I")
    absred(r, "RRLR", "NC1", "N")
    absred(r, "RRR", "CP", "I", "X")
    w = f"( {a} NCPair ( I NCPair X ) )"
    absred(r, "RR", "CP", a, "( I NCPair X )")
    hG = c.h("G : NN0 --> NN0")
    c.reg(f"( G ` {w} )", P.app("ffvelcdm", hG, c.nn(w)))
    r.step("R", spec1(P, c.h(RE), "x", w, c.nn(w)))
    r.lem("", "lpairred", "( I + 1 )", f"( G ` {w} )")
    s = r.done()
    thm("lrecstep", "The step term of primitive recursion used in ~ "
        "lamdefreclem :  with the term ` E ` computing ` G ` , it maps the "
        "Church pair of ` I ` and ` X ` to the Church pair of ` ( I + 1 ) ` "
        "and ` ( G `` ( ( NC1st `` N ) NCPair ( I NCPair X ) ) ) ` .",
        f"|- ( {K} -> {P.cons(s)} )", P, infra=True)


def lamdefreclem():
    P = Pf()
    K = f"( {ABS(*RECN)} /\\ {KFG} )"
    G0 = "( F prRec G ) e. LamDef"
    G4 = ("lift", ("lift", ("lift", ("lift", raw("g"), 0), 1), 2), 3)
    STEP = ab(("app", v(0), ab(apl(
        cmb("PAIR"), ("app", cmb("SUC"), v(1)),
        ("app", G4, apl(cmb("CP"), ("app", cmb("NC1"), v(3)),
                        apl(cmb("CP"), v(1), v(0))))), 2)))
    INIT = apl(cmb("PAIR"), N0, ("app", ("lift", raw("f"), 0),
                                 ("app", cmb("NC1"), v(0))))
    T = ab(apl(("app", cmb("NC2"), v(0)), STEP, INIT, N0))
    FR = "( F prRec G )"

    def inner(c4):
        hF, hG = c4.h("F : NN0 --> NN0"), c4.h("G : NN0 --> NN0")
        c5 = C2(P, f"( {c4.K} /\\ n e. NN0 )")
        nn = c5.h("n e. NN0")
        hF5, hG5 = c5.h("F : NN0 --> NN0"), c5.h("G : NN0 --> NN0")
        hR5 = P.app("prrecf", hF5, hG5)
        a, kk = "( NC1st ` n )", "( NC2nd ` n )"
        Fa = f"( F ` {a} )"
        c5.reg(Fa, P.app("ffvelcdm", hF5, c5.nn(a)))
        r = Red(c5, ("app", T, num("n")))
        r.beta()
        absred(r, "LLL", "NC2", "n")
        absred(r, "LRRR", "NC1", "n")
        r.step("LRR", spec1(P, c5.h(RFx), "x", a, c5.nn(a)))
        r.lem("LR", "lpairred", "0", Fa)
        Yb = R(PRt(num("z"), num(f"( {FR} ` ( {a} NCPair z ) )")))
        pmF = P.app("prlemfpm", hF5)
        pmG = P.app("prlemfpm", hG5)

        def fix0(c, e):
            f0 = P.app("prrecfv0", pmF, pmG, c.nn(a))
            return P.rw(e, [f0])

        def fixN(c, e):
            return e

        def stepfn(c2, Ym):
            vi = f"( {FR} ` ( {a} NCPair i ) )"
            hG2 = c2.h("G : NN0 --> NN0")
            hR2 = P.app("prrecf", c2.h("F : NN0 --> NN0"), hG2)
            c2.reg(vi, P.app("ffvelcdm", hR2, c2.nn(f"( {a} NCPair i )")))
            F = getp(r.cur, "LLR")
            hs = [c2.h(x) for x in ("Q e. NN0", CLF("Q", "0"), RXS["NC1"],
                                    "C e. NN0", CLF("C", "0"), RXS["CP"])]
            s = P.app("lrecstep", *hs, c2.nn("g"),
                      c2.nn("n"), hG2, renam(P, c2.h(RGy), ["y"], ["x"]),
                      c2.nn("i"), c2.nn(vi))
            ei = ycl(c2, Ym, Yb, "i")
            sc = P.app("prrecfvsuc", P.app("prlemfpm", c2.h(
                "F : NN0 --> NN0")), P.app("prlemfpm", hG2), c2.nn(a),
                c2.nn("i"))
            ei1 = P.rw(ycl(c2, Ym, Yb, "( i + 1 )"), [sc])
            return P.rwr(s, f"( {R(F)} LApp ( {Ym} ` i ) ) {RS} "
                         f"( {Ym} ` ( i + 1 ) )", [ei, ei1])
        iterate(r, "L", Yb, fix0, fixN, stepfn)
        vk = f"( {FR} ` ( {a} NCPair {kk} ) )"
        c5.reg(vk, P.app("ffvelcdm", hR5, c5.nn(f"( {a} NCPair {kk} )")))
        r.lem("", "lprsel", kk, vk, R(N0))
        r.lem("", "lfalsered", R(num(kk)), R(num(vk)))
        s = P.rw(r.done(), [P.app("ncpair1st2nd", nn)])
        ral = P("ralrimiva", s)
        hR = P.app("prrecf", hF, hG)
        return P.app("lamdeftot", c4.nn(R(T)), hR, ral)
    fgcase(P, K, inner, G0)
    thm("lamdefreclem", "Lemma for ~ lamdefrec , with the terms of ~ "
        "lnc1stred , ~ lnc2ndred and ~ lncpairred given by their properties.  For "
        "the input ` n ` with components ` a ` and ` k ` , the term iterates "
        "` k ` times, starting from the Church pair of ` 0 ` and "
        "` ( F `` a ) ` , the step that maps the pair of ` j ` and ` v ` to "
        "the pair of ` ( j + 1 ) ` and ` ( G `` ( a NCPair ( j NCPair v ) ) "
        ") ` , and returns the second component, see ~ prrecfv0 and ~ "
        "prrecfvsuc .", f"|- ( {K} -> {G0} )", P, dv=fgdv(*RECN),
        infra=True)


def primreclamdef():
    P = Pf()
    ph = "x e. LamDef"
    vals = ["( NN0 X. { 0 } )", "( n e. NN0 |-> ( n + 1 ) )", "NC1st",
            "NC2nd", "f", "g", "( f o. g )", "( f prPair g )",
            "( f prRec g )", "F"]
    hs = [eqhyp(P, "x", x, ph) for x in vals]
    base = [P("lamdef0"), P("lamdefsuc", f="( n e. NN0 |-> ( n + 1 ) ) e. LamDef"), P("lamdef1st"), P("lamdef2nd")]
    K = ("( ( f e. PrimRec /\\ g e. PrimRec ) /\\ ( f e. LamDef /\\ "
         "g e. LamDef ) )")
    c = C2(P, K)
    pf = P.app("primrecf", c.h("f e. PrimRec"))
    pg = P.app("primrecf", c.h("g e. PrimRec"))
    lf, lg = c.h("f e. LamDef"), c.h("g e. LamDef")
    s1 = P.app("lamdefco", pg, lg, pf, lf, f="( f o. g ) e. LamDef")
    s2 = P.app("lamdefpair", pf, lf, pg, lg)
    s3 = P.app("lamdefrec", pf, lf, pg, lg)
    P("primrecind", *hs, *base, s1, s2, s3)
    thm("primreclamdef", "Every primitive recursive function is lambda "
        "definable.  Proved by induction ~ primrecind with ~ lamdef0 , ~ "
        "lamdefsuc , ~ lamdef1st , ~ lamdef2nd , ~ lamdefco , ~ lamdefpair "
        "and ~ lamdefrec .",
        "|- ( F e. PrimRec -> F e. LamDef )", P,
        dv=["$d f g n x $.", "$d f g n x F $."])


def primrecsslamdef():
    P = Pf()
    s = P("primreclamdef", f="( x e. PrimRec -> x e. LamDef )")
    P("ssriv", s, f="PrimRec C_ LamDef")
    thm("primrecsslamdef", "Every primitive recursive function is lambda "
        "definable, see ~ primreclamdef .", "|- PrimRec C_ LamDef", P)

TRUE = ab(v(1), 2)
PAIR = ab(apl(v(0), v(2), v(1)), 3)
SUCt = ab(("app", v(1), apl(v(2), v(1), v(0))), 3)
ADDt = ab(("app", apl(v(3), v(1)), apl(v(2), v(1), v(0))), 4)
defcomb("TRUE", TRUE, "lcltrue")
defcomb("PAIR", PAIR, "lclpair")
defcomb("SUC", SUCt, "lclsuc")
defcomb("ADD", ADDt, "lcladd")
PSt = ab(("app", v(0), ab(apl(cmb("PAIR"), v(0)) if False else
                          ("app", ("app", cmb("PAIR"), v(0)),
                           ("app", cmb("SUC"), v(0))), 2)))
defcomb("PS", PSt, "lclps", "P", "p")
PREDt = ab(apl(v(0), cmb("PS"), PR00, cmb("TRUE")))
defcomb("PRED", PREDt, "lclpred", "R", "r")
CSt = ab(("app", v(0), ab(apl(
    v(1), ab(apl(cmb("PAIR"), ("app", cmb("PRED"), v(2)),
                 ("app", cmb("SUC"), v(1)))),
    apl(cmb("PAIR"), ("app", cmb("SUC"), v(0)), N0)), 2)))
defcomb("CS", CSt, "lclcs", "S", "s")
defcomb("NC1", ab(apl(v(0), cmb("CS"), PR00, cmb("TRUE"))), "lclnc1st", "Q",
        "q")
defcomb("NC2", ab(apl(v(0), cmb("CS"), PR00, N0)), "lclnc2nd", "V", "v")
TSt = ab(("app", v(0), ab(apl(
    cmb("PAIR"), ("app", cmb("SUC"), v(1)),
    apl(cmb("ADD"), v(0), ("app", cmb("SUC"), v(1)))), 2)))
defcomb("TS", TSt, "lclts", "H", "h")
defcomb("TRI", ab(apl(v(0), cmb("TS"), PR00, N0)), "lcltri", "W", "w")
defcomb("CP", ab(apl(cmb("ADD"), ("app", cmb("TRI"),
                                  apl(cmb("ADD"), v(1), v(0))), v(0)), 2),
        "lclncpair", "C", "c")

lclvar()
lclapp()
lclabs()
lclnum()
lclmono()
lclsubid()
clthm("TRUE", "The term lambda a b . a , which selects the first of two "
      "arguments, is closed.")
clthm("PAIR", "The pairing term lambda a b s . s a b is closed.")
clthm("SUC", "The successor term of ~ lnumsucred is closed.")
clthm("ADD", "The addition term of ~ lnumaddred is closed.")
literred()
lprsel()
ltruered()
lfalsered()
lpairred()
clthm("PS", "The step term of the predecessor, see ~ lpsred , is closed.")
lpsred()
clthm("PRED", "The predecessor term of ~ lpredred is closed.")
lpredred()
clthm("CS", "The Cantor step term of ~ lcsred0 is closed.")
lcsred0()
lcsredsuc()
lcsstep()
clthm("NC1", "The term of ~ lnc1stred is closed.")
ncred("NC1", cmb("TRUE"), "lnc1stred", "ltruered",
      "The term lambda n . n S ( PAIR 0 0 ) TRUE , with the Cantor step "
      "term ` S ` of ~ lcsstep , applied to the Church numeral of ` N ` "
      "reduces to the Church numeral of ` ( NC1st `` N ) ` :  iterating the "
      "Cantor step ` N ` times from the pair of zeros gives the components of "
      "` N ` , see ~ literred .")
clthm("NC2", "The term of ~ lnc2ndred is closed.")
ncred("NC2", N0, "lnc2ndred", "lfalsered",
      "The term lambda n . n S ( PAIR 0 0 ) 0 , with the Cantor step "
      "term ` S ` of ~ lcsstep , applied to the Church numeral of ` N ` "
      "reduces to the Church numeral of ` ( NC2nd `` N ) ` , see "
      "~ lnc1stred .")
lamdefnc("NC1", "lnc1stred", "NC1st", "nc1stf", "lamdef1st",
         "The first component function of the Cantor pairing is lambda "
         "definable, computed by the term of ~ lnc1stred .")
lamdefnc("NC2", "lnc2ndred", "NC2nd", "nc2ndf", "lamdef2nd",
         "The second component function of the Cantor pairing is lambda "
         "definable, computed by the term of ~ lnc2ndred .")
clthm("TS", "The step term of ~ ltsred is closed.")
ltsred()
clthm("TRI", "The triangular number term of ~ ltrired is closed.")
ltrired()
clthm("CP", "The Cantor pairing term of ~ lncpairred is closed.")
lncpairred()
lamdefpairlem()
closedfrom("lamdefpairlem", ["CP"], "( F prPair G ) e. LamDef", "lamdefpair",
           "The pairing of two total lambda definable functions is lambda "
           "definable, computed by the term lambda n . C ( f n ) ( g n ) "
           "with the Cantor pairing term ` C ` of ~ lncpairred , see ~ "
           "lamdefpairlem .")
lrecstep()
lamdefreclem()
closedfrom("lamdefreclem", RECN, "( F prRec G ) e. LamDef", "lamdefrec",
           "The primitive recursion of two total lambda definable functions "
           "is lambda definable, see ~ lamdefreclem .")
primreclamdef()
primrecsslamdef()
