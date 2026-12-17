"""The Ackermann function:  its equations, its growth, every primitive
recursive function is below one of its rows, so it is not primitive
recursive, and it is partial recursive.

The proof engine is copied from ` agent_cprl.py ` (itself from
` agent_carith.py ` ).
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "df-prack"
MOD = "Mathlib.Computability.Ackermann"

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
    "cmpt": ["mpteq2dv"],
    "cmpo": ["mpoeq3dv"],
    "cseq": ["seqeq1d", "seqeq2d", "seqeq3d"],
    "csn": ["sneqd"],
    "wf": ["feq1d", "feq2d", "feq3d", "feq123d"],
    "cxp": ["xpeq1d", "xpeq2d", "xpeq12d"],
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
        for v in amap:
            if v not in bind and amap[v][1] == "setvar":
                bind[v] = (DB.globals[v][0], {})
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
        for v in amap:
            if v not in bind and amap[v][1] == "setvar":
                bind[v] = (DB.globals[v][0], {})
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


def thm(label, text, concl, P, hyps=(), lean=None, dv=(), skip=None):
    """Packs and registers one theorem built with the engine ` P ` ."""
    last = P.steps[-1][3]
    if " ".join(last.split()) != " ".join(concl.split()):
        raise Fail(f"{label}: last step `{last}` is not `{concl}`")
    toks = set()
    for st in P.steps:
        toks.update(st[3].split())
    for _, h in hyps:
        toks.update(h.split())
    sv = sorted(t for t in toks if t in DB.globals and
                DB.globals[t][1] == "setvar")
    stoks = set(concl.split())
    for _, h in hyps:
        stoks.update(h.split())
    cv = sorted(t for t in stoks if t in DB.globals and
                DB.globals[t][1] != "setvar")
    lines = list(dv)
    if len(sv) > 1:
        lines.append("$d " + " ".join(sv) + " $.")
    skip = skip or {}
    for x in cv:
        ws = [w for w in sv if w not in skip.get(x, ())]
        if ws:
            lines.append(f"$d {' '.join(ws)} {x} $.")
    out = dict(label=label, lean=lean, module=MOD, text=text,
               hyps=list(hyps), concl=concl, steps=P.steps,
               dvlines=lines)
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
        if e in ("0", "1", "2", "3", "4", "5", "6", "7", "8", "9"):
            s = P.a1(self.K, f"{e}nn0")
        elif t[0] == "cfv":
            F, A = t[1]["F"], rd(t[1]["A"])
            if rd(F) in EXTRA:
                s = EXTRA[rd(F)](self, A)
            elif rd(F) == "LVar":
                s = P.app("lvarcl", self.nn(A))
            elif rd(F) == "LAbs":
                s = P.app("labscl", self.nn(A))
            elif F[0] == "cfv" and rd(F[1]["F"]) == "PRAck":
                s = P.app("prackcl", self.nn(rd(F[1]["A"])), self.nn(A))
            elif F[0] == "cfv" and rd(F[1]["F"]) == "LLift":
                s = P.app("lliftcl", self.nn(rd(F[1]["A"])), self.nn(A))
        elif t[0] == "co":
            A, F, B = rd(t[1]["A"]), t[1]["F"], rd(t[1]["B"])
            if rd(F) == "+":
                s = P("nn0addcld", self.nn(A), self.nn(B))
            elif rd(F) == "x.":
                s = P("nn0mulcld", self.nn(A), self.nn(B))
            elif rd(F) == "_C":
                s = P.app("bccl", self.nn(A), P("nn0zd", self.nn(B)))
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


def conj(P, *hs):
    cur = hs[0]
    for h in hs[1:]:
        cur = P("pm3.2i", cur, h)
    return cur


def spec1(P, ral, x, val, vnn):
    """From ` ( K -> A. x e. NN0 body ) ` and ` ( K -> val e. NN0 ) ` get
    ` ( K -> body(val) ) ` with ~ rspcv ."""
    t = P.imp(ral)[1]
    body = rd(t[1]["ph"])
    h = eqhyp(P, x, val, body)
    r = P("rspcv", h, f=f"( {val} e. NN0 -> ( {rd(t)} -> "
          f"{subst(body, x, val)} ) )")
    return P("sylc", vnn, ral, r)


# Notation.

EXTRA["NC1st"] = lambda c, A: c.P.app("nc1stcl", c.nn(A))
EXTRA["NC2nd"] = lambda c, A: c.P.app("nc2ndcl", c.nn(A))
SUCC = "( n e. NN0 |-> ( n + 1 ) )"
GS = f"( NN0 X. {{ {SUCC} }} )"
MPOF = ("( f e. _V , j e. _V |-> ( n e. NN0 |-> ( seq 0 ( ( u e. _V , "
        "v e. _V |-> ( f ` u ) ) , ( NN0 X. { 1 } ) ) ` ( n + 1 ) ) ) )")
DF = f"seq 0 ( {MPOF} , {GS} )"


def PK(m):
    return f"( PRAck ` {m} )"


def A(m, n):
    return f"( ( PRAck ` {m} ) ` {n} )"


def SQ1(S):
    return (f"seq 0 ( ( u e. _V , v e. _V |-> ( {S} ` u ) ) , "
            f"( NN0 X. {{ 1 }} ) )")


def IT1(S, k):
    return f"( {SQ1(S)} ` {k} )"


def BODY(S):
    return f"( n e. NN0 |-> {IT1(S, '( n + 1 )')} )"


def tru(P, s):
    """From ` ( ( T. /\\ X ) -> Y ) ` get ` ( X -> Y ) ` ."""
    return P("mpan", P("tru"), s)


def ctxid(P, ctx):
    return P("id", f=f"( {ctx} -> {ctx} )")


# prackfn

P = Pf()
a = P("df-prack", f=f"PRAck = {DF}")
b = P("fneq1i", a, f=f"( PRAck Fn ( ZZ>= ` 0 ) <-> {DF} Fn ( ZZ>= ` 0 ) )")
c = P("seqfn", f=f"( 0 e. ZZ -> {DF} Fn ( ZZ>= ` 0 ) )")
d = P("ax-mp", P("0z"), c)
e = P("mpbir", d, b)
f = P("fneq2i", P("nn0uz"), f="( PRAck Fn NN0 <-> PRAck Fn ( ZZ>= ` 0 ) )")
P("mpbir", e, f)
thm("prackfn", "The Ackermann function ~ df-prack is a sequence of "
    "functions indexed by the nonnegative integers.", "|- PRAck Fn NN0", P)

# prack0

P = Pf()
a = P("df-prack", f=f"PRAck = {DF}")
b = P("fveq1i", a, f=f"( PRAck ` 0 ) = ( {DF} ` 0 )")
c = P("seq1", f=f"( 0 e. ZZ -> ( {DF} ` 0 ) = ( {GS} ` 0 ) )")
d = P("ax-mp", P("0z"), c)
e = P("mptex", P("nn0ex"), f=f"{SUCC} e. _V")
g = P("fvconst2g", f=f"( ( {SUCC} e. _V /\\ 0 e. NN0 ) -> ( {GS} ` 0 ) = "
      f"{SUCC} )")
h = P("mp2an", e, P("0nn0"), g)
P("eqtri", P("eqtri", b, d), h)
thm("prack0", "The first row of the Ackermann function is the successor "
    "function.", f"|- ( PRAck ` 0 ) = {SUCC}", P)

# pracksuc

K = "M e. NN0"
P = Pf()
X = "( PRAck ` M )"
e1 = P("a1i", P("df-prack", f=f"PRAck = {DF}"), f=f"( {K} -> PRAck = {DF} )")
x1 = P.cong(K, "( PRAck ` ( M + 1 ) )", [e1])
su = P("biimpi", P("elnn0uz", f="( M e. NN0 <-> M e. ( ZZ>= ` 0 ) )"))
sp = P("seqp1", f=f"( M e. ( ZZ>= ` 0 ) -> ( {DF} ` ( M + 1 ) ) = "
       f"( ( {DF} ` M ) {MPOF} ( {GS} ` ( M + 1 ) ) ) )")
s1 = P("syl", su, sp)
DM = f"( {DF} ` M )"
GM = f"( {GS} ` ( M + 1 ) )"
e2 = P("eqcomd", e1)
s1b = P.rw(s1, [P.cong(K, DM, [e2])])
fid = P("id", f=f"( f = {X} -> f = {X} )")
h1 = P.cong(f"f = {X}", BODY("f"), [fid])
h2 = P("eqidd", f=f"( j = {GM} -> {BODY(X)} = {BODY(X)} )")
h3 = P("eqid", f=f"{MPOF} = {MPOF}")
h4 = P("mptex", P("nn0ex"), f=f"{BODY(X)} e. _V")
o = P("ovmpo", h1, h2, h3, h4, f=f"( ( {X} e. _V /\\ {GM} e. _V ) -> "
      f"( {X} {MPOF} {GM} ) = {BODY(X)} )")
o2 = P("mp2an", P("fvex", f=f"{X} e. _V"), P("fvex", f=f"{GM} e. _V"), o)
o3 = P("a1i", o2, f=f"( {K} -> ( {X} {MPOF} {GM} ) = {BODY(X)} )")
P.eqs(x1, s1b, o3)
thm("pracksuc", "The row ` ( M + 1 ) ` of the Ackermann function maps "
    "` n ` to the ` ( n + 1 ) ` -fold iterate of row ` M ` at ` 1 ` .",
    f"|- ( {K} -> ( PRAck ` ( M + 1 ) ) = {BODY(X)} )", P)

# prack0v

P = Pf()
a = P("fveq1i", P("prack0", f=f"( PRAck ` 0 ) = {SUCC}"), f=f"( ( PRAck ` 0 ) ` N ) = ( {SUCC} ` N )")
b = P("fvmptd3", P("eqid", f=f"{SUCC} = {SUCC}"),
      P("oveq1", f="( n = N -> ( n + 1 ) = ( N + 1 ) )"),
      P("id", f="( N e. NN0 -> N e. NN0 )"),
      P("peano2nn0", f="( N e. NN0 -> ( N + 1 ) e. NN0 )"))
P("eqtrid", a, b)
thm("prack0v", "The Ackermann function at ` 0 ` and ` N ` is "
    "` ( N + 1 ) ` .", f"|- ( N e. NN0 -> {A('0', 'N')} = ( N + 1 ) )", P,
    lean="ack__zero")

# pracksucv

K = "( M e. NN0 /\\ N e. NN0 )"
P = Pf()
c = Ctx(P, K)
s = P.app("pracksuc", c.h("M e. NN0"))
s2 = P("fveq1d", s, f=f"( {K} -> {A('( M + 1 )', 'N')} = ( {BODY(X)} ` N ) )")
v = P("fvmptd3", P("eqid", f=f"{BODY(X)} = {BODY(X)}"),
      P.cong("n = N", IT1(X, "( n + 1 )"), [P("id", f="( n = N -> n = N )")]),
      c.h("N e. NN0"), P.a1(K, "fvex", f=f"{IT1(X, '( N + 1 )')} e. _V"),
      f=f"( {K} -> ( {BODY(X)} ` N ) = {IT1(X, '( N + 1 )')} )")
P("eqtrd", s2, v)
thm("pracksucv", "The value of the row ` ( M + 1 ) ` of the Ackermann "
    "function at ` N ` is the ` ( N + 1 ) ` -fold iterate of row ` M ` at "
    "` 1 ` .", f"|- ( {K} -> {A('( M + 1 )', 'N')} = "
    f"{IT1(X, '( N + 1 )')} )", P)

# prackf

TM = "( PRAck ` i ) : NN0 --> NN0"


def _fbase(c):
    P = c.P
    f1 = P("fmpti", P("eqid", f=f"{SUCC} = {SUCC}"),
           P("peano2nn0", f="( n e. NN0 -> ( n + 1 ) e. NN0 )"),
           f=f"{SUCC} : NN0 --> NN0")
    f2 = P("feq1i", P("prack0", f=f"( PRAck ` 0 ) = {SUCC}"),
           f=f"( ( PRAck ` 0 ) : NN0 --> NN0 <-> {SUCC} : NN0 --> NN0 )")
    f3 = P("mpbir", f1, f2)
    return P("a1i", f3, f=f"( {c.K} -> ( PRAck ` 0 ) : NN0 --> NN0 )")


def _fstep(c, ih):
    P = c.P
    Xj = PK("j")
    e = P.app("pracksuc", c.h("j e. NN0"))
    c2 = Ctx(P, f"( {c.K} /\\ n e. NN0 )")
    hs = c2.h(f"{Xj} : NN0 --> NN0")
    cl = P.app("pritercl", hs, c2.nn("1"), c2.nn("( n + 1 )"))
    fm = P("fmptd", cl, P("eqid", f=f"{BODY(Xj)} = {BODY(Xj)}"))
    return P.rwr(fm, f"{PK('( j + 1 )')} : NN0 --> NN0", [e])


P = Pf()
tru(P, nind(P, "T.", TM, "M", _fbase, _fstep))
thm("prackf", "Each row of the Ackermann function is a function from the "
    "nonnegative integers to themselves.",
    "|- ( M e. NN0 -> ( PRAck ` M ) : NN0 --> NN0 )", P)

# prackcl

K = "( M e. NN0 /\\ N e. NN0 )"
P = Pf()
c = Ctx(P, K)
P.app("ffvelcdm", P.app("prackf", c.h("M e. NN0")), c.h("N e. NN0"))
thm("prackcl", "The Ackermann function has nonnegative integer values.",
    f"|- ( {K} -> {A('M', 'N')} e. NN0 )", P)

# pracks0

K = "M e. NN0"
P = Pf()
c = Ctx(P, K)
z = c.nn("0")
a = P.app("pracksucv", c.h("M e. NN0"), z)
b = P.app("pritervalsuc", z,
          f=f"{IT1(X, '( 0 + 1 )')} = ( {X} ` {IT1(X, '0')} )")
d = P.app("priterval0", c.nn("1"), f=f"{IT1(X, '0')} = 1")
e = P.cong(K, f"( {X} ` {IT1(X, '0')} )", [d])
P.eqs(a, b, e)
thm("pracks0", "The Ackermann function at ` ( M + 1 ) ` and ` 0 ` is its "
    "value at ` M ` and ` 1 ` .",
    f"|- ( {K} -> {A('( M + 1 )', '0')} = {A('M', '1')} )", P,
    lean="ack__succ__zero")

# prackss

K = "( M e. NN0 /\\ N e. NN0 )"
P = Pf()
c = Ctx(P, K)
hM, hN = c.h("M e. NN0"), c.h("N e. NN0")
n1 = c.nn("( N + 1 )")
a = P.app("pracksucv", hM, n1)
b = P.app("pritervalsuc", n1, f=f"{IT1(X, '( ( N + 1 ) + 1 )')} = "
          f"( {X} ` {IT1(X, '( N + 1 )')} )")
d = P("eqcomd", P.app("pracksucv", hM, hN))
e = P.cong(K, f"( {X} ` {IT1(X, '( N + 1 )')} )", [d])
P.eqs(a, b, e)
thm("prackss", "The recursion equation of the Ackermann function:  its "
    "value at ` ( M + 1 ) ` and ` ( N + 1 ) ` is the value at ` M ` and "
    "the value at ` ( M + 1 ) ` and ` N ` .",
    f"|- ( {K} -> {A('( M + 1 )', '( N + 1 )')} = "
    f"{A('M', A('( M + 1 )', 'N'))} )", P, lean="ack__succ__succ")

# prack1


def _r01(c):
    return c.P.a1(c.K, "0p1e1")


def _1base(c):
    P = c.P
    s0 = P.rw(P.app("pracks0", c.nn("0")), [_r01(c)])
    s2 = P.app("prack0v", c.nn("1"))
    s3 = P.a1(c.K, "1p1e2")
    s4 = P("addlidd", P.a1(c.K, "2cn"))
    return P("eqtr4d", P.eqs(s0, s2, s3), s4)


def _1step(c, ih):
    P = c.P
    s0 = P.rw(P.app("prackss", c.nn("0"), c.h("j e. NN0")), [_r01(c)])
    s2 = P.app("prack0v", c.nn(A("1", "j")))
    s3 = P.cong(c.K, f"( {A('1', 'j')} + 1 )", [ih])
    s4 = P("add32d", c.cc("j"), c.cc("2"), c.cc("1"))
    return P.eqs(s0, s2, s3, s4)


P = Pf()
tru(P, nind(P, "T.", "( ( PRAck ` 1 ) ` i ) = ( i + 2 )", "N", _1base,
            _1step))
thm("prack1", "The second row of the Ackermann function adds ` 2 ` .",
    f"|- ( N e. NN0 -> {A('1', 'N')} = ( N + 2 ) )", P, lean="ack__one")

# prack2


def _r12(c):
    return c.P.a1(c.K, "1p1e2")


def _2base(c):
    P = c.P
    s0 = P.rw(P.app("pracks0", c.nn("1")), [_r12(c)])
    s2 = P.app("prack1", c.nn("1"))
    s3 = P.a1(c.K, "1p2e3")
    m0 = P("a1i", P("mul01i", P("2cn"), f="( 2 x. 0 ) = 0"),
           f=f"( {c.K} -> ( 2 x. 0 ) = 0 )")
    r = P.eqs(P.cong(c.K, "( ( 2 x. 0 ) + 3 )", [m0]),
              P("addlidd", P.a1(c.K, "3cn")))
    return P("eqtr4d", P.eqs(s0, s2, s3), r)


def _2step(c, ih):
    P = c.P
    s0 = P.rw(P.app("prackss", c.nn("1"), c.h("j e. NN0")), [_r12(c)])
    s2 = P.app("prack1", c.nn(A("2", "j")))
    s3 = P.cong(c.K, f"( {A('2', 'j')} + 2 )", [ih])
    s4 = P("add32d", c.cc("( 2 x. j )"), c.cc("3"), c.cc("2"))
    d1 = P("adddid", c.cc("2"), c.cc("j"), c.cc("1"))
    d2 = P.a1(c.K, "2t1e2")
    d = P.eqs(d1, P.cong(c.K, "( ( 2 x. j ) + ( 2 x. 1 ) )", [d2]))
    r = P.cong(c.K, "( ( 2 x. ( j + 1 ) ) + 3 )", [d])
    return P("eqtr4d", P.eqs(s0, s2, s3, s4), r)


P = Pf()
tru(P, nind(P, "T.", "( ( PRAck ` 2 ) ` i ) = ( ( 2 x. i ) + 3 )", "N",
            _2base, _2step))
thm("prack2", "The third row of the Ackermann function.",
    f"|- ( N e. NN0 -> {A('2', 'N')} = ( ( 2 x. N ) + 3 ) )", P,
    lean="ack__two")


def nindv(P, ph, tmpl, A, base, step, x="i", y="j"):
    """Induction on ` x ` with ~ nn0indd , like ` nind ` with other
    variables."""
    hs = [eqhyp(P, x, v, tmpl) for v in ("0", y, f"( {y} + 1 )", A)]
    b = base(Ctx(P, ph))
    th = subst(tmpl, x, y)
    K2 = f"( ( {ph} /\\ {y} e. NN0 ) /\\ {th} )"
    c = Ctx(P, K2)
    s = step(c, c.h(th))
    return P("nn0indd", *hs, b, s)


def spec(P, ral, x, val, vnn):
    """Instantiates ` ( K -> A. x e. NN0 body ) ` at ` val ` ."""
    if val == x:
        return P.app("rspa", ral, vnn)
    return spec1(P, ral, x, val, vnn)


def ralw(P, K, x, f, w="w"):
    """Proves ` ( K -> A. x e. NN0 body ) ` from ` f(c2, w) ` proving
    ` ( ( K /\\ w e. NN0 ) -> body(w) ) ` , so that ` x ` may be bound in
    ` K ` ."""
    c2 = Ctx(P, f"( {K} /\\ {w} e. NN0 )")
    r = P("ralrimiva", f(c2, w))
    return renam(P, r, [w], [x])


def ltr(c, m, n):
    return c.P.app("prackltr", c.nn(m), c.nn(n))


# prackltr


def _ltrbase(c):
    P = c.P
    c2 = Ctx(P, f"( {c.K} /\\ n e. NN0 )")
    s = c2.ltp1("n")
    e = P.app("prack0v", c2.h("n e. NN0"))
    return P("ralrimiva", P.rwr(s, f"n < {A('0', 'n')}", [e]))


def _ltrstep(c, ih):
    P = c.P

    def ib(c3):
        s1 = spec(P, ih, "n", "1", c3.nn("1"))
        s0 = P.a1(c3.K, "0lt1")
        s2 = c3.tr(s0, s1)
        e = P.app("pracks0", c3.h("j e. NN0"))
        return P.rwr(s2, f"0 < {A('( j + 1 )', '0')}", [e])

    def ist(c4, ih2):
        H = A("( j + 1 )", "l")
        a = P("mpbid", ih2, P.app("nn0ltp1le", c4.nn("l"), c4.nn(H)))
        hk = c4.h(f"A. n e. NN0 n < {A('j', 'n')}")
        b = spec(P, hk, "n", H, c4.nn(H))
        d = c4.tr(a, b)
        e = P.app("prackss", c4.h("j e. NN0"), c4.h("l e. NN0"))
        return P.rwr(d, f"( l + 1 ) < {A('( j + 1 )', '( l + 1 )')}", [e])

    r = nindv(P, c.K, f"k < {A('( j + 1 )', 'k')}", "w", ib, ist, "k", "l")
    return renam(P, P("ralrimiva", r), ["w"], ["n"])


K = "( M e. NN0 /\\ N e. NN0 )"
P = Pf()
c = Ctx(P, K)
o = tru(P, nindv(P, "T.", f"A. n e. NN0 n < {A('i', 'n')}", "M", _ltrbase,
                 _ltrstep))
s = P("syl", c.h("M e. NN0"), o)
spec(P, s, "n", "N", c.h("N e. NN0"))
thm("prackltr", "The Ackermann function is greater than its second "
    "argument.", f"|- ( {K} -> N < {A('M', 'N')} )", P,
    lean="lt__ack__right")

# prackltsuc


def _lsbase(c):
    P = c.P
    c2 = Ctx(P, f"( {c.K} /\\ n e. NN0 )")
    s = c2.ltp1("( n + 1 )")
    e1 = P.app("prack0v", c2.h("n e. NN0"))
    e2 = P.app("prack0v", c2.nn("( n + 1 )"))
    return P("ralrimiva", P.rwr(
        s, f"{A('0', 'n')} < {A('0', '( n + 1 )')}", [e1, e2]))


def _lsstep(c, ih):
    P = c.P

    def f(c2, w):
        H = A("( j + 1 )", w)
        s = ltr(c2, "j", H)
        e = P.app("prackss", c2.h("j e. NN0"), c2.h(f"{w} e. NN0"))
        return P.rwr(s, f"{H} < {A('( j + 1 )', f'( {w} + 1 )')}", [e])
    return ralw(P, c.K, "n", f)


P = Pf()
c = Ctx(P, K)
o = tru(P, nindv(P, "T.", f"A. n e. NN0 {A('i', 'n')} < "
                 f"{A('i', '( n + 1 )')}", "M", _lsbase, _lsstep))
s = P("syl", c.h("M e. NN0"), o)
spec(P, s, "n", "N", c.h("N e. NN0"))
thm("prackltsuc", "The Ackermann function is strictly increasing in its "
    "second argument, one step.",
    f"|- ( {K} -> {A('M', 'N')} < {A('M', '( N + 1 )')} )", P)

# prackle


def _kn(c2, lo, hk):
    """` k e. NN0 ` from ` k e. ( lo ... hi ) ` ."""
    P = c2.P
    kz = P.app("elfzuz", hk)
    return c2.reg("k", P.app("eluznn0", c2.nn(lo), kz))


K3 = "( M e. NN0 /\\ N e. NN0 /\\ K e. NN0 )"
K = f"( {K3} /\\ N <_ K )"
P = Pf()
c = Ctx(P, K)
h1 = P("mpbird", c.h("N <_ K"), P.app("eluz", P("nn0zd", c.nn("N")),
                                      P("nn0zd", c.nn("K"))))
c2 = Ctx(P, f"( {K} /\\ k e. ( N ... K ) )")
_kn(c2, "N", c2.h("k e. ( N ... K )"))
h2 = c2.re(A("M", "k"))
c3 = Ctx(P, f"( {K} /\\ k e. ( N ... ( K - 1 ) ) )")
_kn(c3, "N", c3.h("k e. ( N ... ( K - 1 ) )"))
h3 = c3.ltle(P.app("prackltsuc", c3.nn("M"), c3.nn("k")))
P("monoord", h1, h2, h3)
thm("prackle", "The Ackermann function is nondecreasing in its second "
    "argument.", f"|- ( {K} -> {A('M', 'N')} <_ {A('M', 'K')} )", P)

# prackltmono

K = f"( {K3} /\\ N < K )"
P = Pf()
c = Ctx(P, K)
a = P("mpbid", c.h("N < K"), P.app("nn0ltp1le", c.nn("N"), c.nn("K")))
b = P.app("prackle", c.nn("M"), c.nn("( N + 1 )"), c.nn("K"), a)
d = P.app("prackltsuc", c.nn("M"), c.nn("N"))
c.tr(d, b)
thm("prackltmono", "The Ackermann function is strictly increasing in its "
    "second argument.", f"|- ( {K} -> {A('M', 'N')} < {A('M', 'K')} )", P)

# prackle1


def _l1base(c):
    P = c.P
    e = P.app("pracks0", c.h("M e. NN0"))
    s = P("leidd", c.re(A("M", "1")))
    return P.rwr(s, f"{A('M', '( 0 + 1 )')} <_ {A('( M + 1 )', '0')}",
                 [e, _r01(c)])


def _l1step(c, ih):
    P = c.P
    H = A("( M + 1 )", "j")
    a = ltr(c, "M", "( j + 1 )")
    b = c.tr(a, ih)
    d = P("mpbid", b, P.app("nn0ltp1le", c.nn("( j + 1 )"), c.nn(H)))
    e = P.app("prackle", c.nn("M"), c.nn("( ( j + 1 ) + 1 )"), c.nn(H), d)
    f = P.app("prackss", c.h("M e. NN0"), c.h("j e. NN0"))
    return P.rwr(e, f"{A('M', '( ( j + 1 ) + 1 )')} <_ "
                 f"{A('( M + 1 )', '( j + 1 )')}", [f])


P = Pf()
nindv(P, "M e. NN0", f"{A('M', '( i + 1 )')} <_ {A('( M + 1 )', 'i')}", "N",
      _l1base, _l1step)
thm("prackle1", "The Ackermann function at ` M ` and ` ( N + 1 ) ` is at "
    "most its value at ` ( M + 1 ) ` and ` N ` .",
    f"|- ( ( M e. NN0 /\\ N e. NN0 ) -> {A('M', '( N + 1 )')} <_ "
    f"{A('( M + 1 )', 'N')} )", P,
    lean="ack__succ__right__le__ack__succ__left")

# prackltsucl

K = "( M e. NN0 /\\ N e. NN0 )"
P = Pf()
c = Ctx(P, K)
c.tr(P.app("prackltsuc", c.nn("M"), c.nn("N")),
     P.app("prackle1", c.nn("M"), c.nn("N")))
thm("prackltsucl", "The Ackermann function is strictly increasing in its "
    "first argument, one step.",
    f"|- ( {K} -> {A('M', 'N')} < {A('( M + 1 )', 'N')} )", P)

# prackmono1

GM = f"( m e. NN0 |-> {A('m', 'N')} )"


def _fvG(c, x):
    P = c.P
    return P("fvmptd3", P("eqid", f=f"{GM} = {GM}"),
             P.cong(f"m = {x}", A("m", "N"),
                    [P("id", f=f"( m = {x} -> m = {x} )")]),
             c.nn(x), c.nn(A(x, "N")))


K3 = "( M e. NN0 /\\ K e. NN0 /\\ N e. NN0 )"
K = f"( {K3} /\\ M <_ K )"
P = Pf()
c = Ctx(P, K)
h1 = P("mpbird", c.h("M <_ K"), P.app("eluz", P("nn0zd", c.nn("M")),
                                      P("nn0zd", c.nn("K"))))
c2 = Ctx(P, f"( {K} /\\ k e. ( M ... K ) )")
_kn(c2, "M", c2.h("k e. ( M ... K )"))
h2 = P.rwr(c2.re(A("k", "N")), f"( {GM} ` k ) e. RR", [_fvG(c2, "k")])
c3 = Ctx(P, f"( {K} /\\ k e. ( M ... ( K - 1 ) ) )")
_kn(c3, "M", c3.h("k e. ( M ... ( K - 1 ) )"))
h3 = c3.ltle(P.app("prackltsucl", c3.nn("k"), c3.nn("N")))
h3 = P.rwr(h3, f"( {GM} ` k ) <_ ( {GM} ` ( k + 1 ) )",
           [_fvG(c3, "k"), _fvG(c3, "( k + 1 )")])
s = P("monoord", h1, h2, h3)
P.rw(s, [_fvG(c, "M"), _fvG(c, "K")])
thm("prackmono1", "The Ackermann function is nondecreasing in its first "
    "argument.", f"|- ( {K} -> {A('M', 'N')} <_ {A('K', 'N')} )", P)

# prackltmono1

K = f"( {K3} /\\ M < K )"
P = Pf()
c = Ctx(P, K)
a = P("mpbid", c.h("M < K"), P.app("nn0ltp1le", c.nn("M"), c.nn("K")))
b = P.app("prackmono1", c.nn("( M + 1 )"), c.nn("K"), c.nn("N"), a)
d = P.app("prackltsucl", c.nn("M"), c.nn("N"))
c.tr(d, b)
thm("prackltmono1", "The Ackermann function is strictly increasing in its "
    "first argument.", f"|- ( {K} -> {A('M', 'N')} < {A('K', 'N')} )", P)

# prackaddlt


def _albase(c):
    P = c.P
    c2 = Ctx(P, f"( {c.K} /\\ n e. NN0 )")
    s = ltr(c2, "0", "n")
    e = P("addlidd", c2.cc("n"))
    return P("ralrimiva", P.rwr(s, f"( 0 + n ) < {A('0', 'n')}", [e]))


def _alstep(c, ih):
    P = c.P

    def f(c2, w):
        w1 = f"( {w} + 1 )"
        s = spec(P, c2.h(P.cons(ih)), "n", w1, c2.nn(w1))
        t = P.app("prackle1", c2.nn("j"), c2.nn(w))
        u = c2.tr(s, t)
        e = P.eqs(P("add32d", c2.cc("j"), c2.cc("1"), c2.cc(w)),
                  P("addassd", c2.cc("j"), c2.cc(w), c2.cc("1")))
        return P.rwr(u, f"( ( j + 1 ) + {w} ) < {A('( j + 1 )', w)}", [e])
    return ralw(P, c.K, "n", f)


K = "( M e. NN0 /\\ N e. NN0 )"
P = Pf()
c = Ctx(P, K)
o = tru(P, nindv(P, "T.", f"A. n e. NN0 ( i + n ) < {A('i', 'n')}", "M",
                 _albase, _alstep))
s = P("syl", c.h("M e. NN0"), o)
spec(P, s, "n", "N", c.h("N e. NN0"))
thm("prackaddlt", "The Ackermann function is greater than the sum of its "
    "arguments.", f"|- ( {K} -> ( M + N ) < {A('M', 'N')} )", P,
    lean="add__lt__ack")

# prackneslt

K3 = "( M e. NN0 /\\ K e. NN0 /\\ N e. NN0 )"
KJ = "( J e. NN0 /\\ M <_ J /\\ K <_ J )"
K = f"( {K3} /\\ {KJ} )"
P = Pf()
c = Ctx(P, K)
H = A("K", "N")
J1 = A("( J + 1 )", "N")
s1 = P.app("prackmono1", c.nn("M"), c.nn("J"), c.nn(H), c.h("M <_ J"))
s2 = P.app("prackmono1", c.nn("K"), c.nn("J"), c.nn("N"), c.h("K <_ J"))
s3 = P.app("prackltsucl", c.nn("J"), c.nn("N"))
s4 = c.tr(s2, s3)
s5 = P.app("prackltmono", c.nn("J"), c.nn(H), c.nn(J1), s4)
s6 = P.app("prackss", c.nn("J"), c.nn("N"))
s7 = P.app("prackle1", c.nn("( J + 1 )"), c.nn("N"))
s8 = P.rw(s7, [s6])
eq = P.eqs(P("addassd", c.cc("J"), c.cc("1"), c.cc("1")),
           P.cong(K, "( J + ( 1 + 1 ) )", [P.a1(K, "1p1e2")]))
s9 = P.rw(s8, [eq])
c.tr(c.tr(s1, s5), s9)
thm("prackneslt", "Nesting the Ackermann function:  a row ` M ` applied to "
    "a row ` K ` is below row ` ( J + 2 ) ` when ` J ` bounds ` M ` and "
    "` K ` .  See ~ prackack for the form with the maximum.",
    f"|- ( {K} -> {A('M', H)} < {A('( J + 2 )', 'N')} )", P)

# prackack

MX = "if ( M <_ K , K , M )"
P = Pf()
c = Ctx(P, K3)
jn = c.reg(MX, P("ifcld", c.nn("K"), c.nn("M"), f=f"( {K3} -> {MX} e. NN0 )"))
m1 = P.app("max1", c.re("M"), c.re("K"))
m2 = P.app("max2", c.re("M"), c.re("K"))
P.app("prackneslt", c.nn("M"), c.nn("K"), c.nn("N"), jn, m1, m2)
thm("prackack", "Nesting the Ackermann function:  a row applied to a row "
    "is below the row two above the larger of the two.",
    f"|- ( {K3} -> {A('M', H)} < {A(f'( {MX} + 2 )', 'N')} )", P,
    lean="ack__ack__lt__ack__max__add__two")

# prackbc


def _bcbase(c):
    P = c.P
    z = P("a1i", P("ax-mp", P("2nn"), P("bc0k", f="( 2 e. NN -> "
                                            "( 0 _C 2 ) = 0 )")),
          f=f"( {c.K} -> ( 0 _C 2 ) = 0 )")
    s = ltr(c, "3", "0")
    return P.rwr(s, f"( 0 _C 2 ) < {A('3', '0')}", [z])


def _bcstep(c, ih):
    P = c.P
    X = A("3", "j")
    e1 = P.app("ncpairtri", c.h("j e. NN0"))
    a = ltr(c, "3", "j")
    b = P("lt2addd", c.re("( j _C 2 )"), c.re("j"), c.re(X), c.re(X), ih, a)
    d = P("2timesd", c.cc(X))
    b2 = P.rwr(b, f"( ( j _C 2 ) + j ) < ( 2 x. {X} )", [d])
    g = P.app("nn0addge1", c.re(f"( 2 x. {X} )"), c.nn("3"))
    h = c.tr(b2, g)
    e2 = P.app("prack2", c.nn(X))
    e3 = P.rw(P.app("prackss", c.nn("2"), c.h("j e. NN0")),
              [P.a1(c.K, "2p1e3")])
    return P.rwr(h, f"( ( j + 1 ) _C 2 ) < {A('3', '( j + 1 )')}",
                 [e1, P.eqs(e3, e2)])


P = Pf()
tru(P, nindv(P, "T.", f"( i _C 2 ) < {A('3', 'i')}", "N", _bcbase, _bcstep))
thm("prackbc", "The binomial coefficient ` ( N _C 2 ) ` is below the fourth "
    "row of the Ackermann function.  Lemma for ~ prackpair3 .",
    f"|- ( N e. NN0 -> ( N _C 2 ) < {A('3', 'N')} )", P)

# prackpair3

K = "( X e. NN0 /\\ Y e. NN0 )"
S = "( X + Y )"
C = f"( ( {S} + 1 ) _C 2 )"
P = Pf()
c = Ctx(P, K)
e = P.app("ncpairval", c.nn("X"), c.nn("Y"))
a = P.app("nn0addge2", c.re("Y"), c.nn("X"))
b = P("mpbid", a, P("leadd2d", c.re("Y"), c.re(S), c.re(C)))
d = P("mpbid", c.ltp1(S), P("ltadd2d", c.re(S), c.re(f"( {S} + 1 )"),
                            c.re(C)))
t = P.app("ncpairtri", c.nn(f"( {S} + 1 )"))
u = P.app("prackbc", c.nn(f"( ( {S} + 1 ) + 1 )"))
u2 = P.rw(u, [t])
r = c.tr(c.tr(b, d), u2)
eq = P.eqs(P("addassd", c.cc(S), c.cc("1"), c.cc("1")),
           P.cong(K, f"( {S} + ( 1 + 1 ) )", [P.a1(K, "1p1e2")]))
P.rwr(r, f"( X NCPair Y ) < {A('3', f'( {S} + 2 )')}", [e, P("eqcomd", eq)])
thm("prackpair3", "The Cantor pair of ` X ` and ` Y ` is below the fourth "
    "row of the Ackermann function at ` ( ( X + Y ) + 2 ) ` .",
    f"|- ( {K} -> ( X NCPair Y ) < {A('3', f'( {S} + 2 )')} )", P)

# prackpair5

K3 = "( X e. NN0 /\\ Y e. NN0 /\\ Z e. NN0 )"
K = f"( {K3} /\\ ( X <_ Z /\\ Y <_ Z ) )"
P = Pf()
c = Ctx(P, K)
a = P.app("prackpair3", c.nn("X"), c.nn("Y"))
b = P("le2addd", c.re("X"), c.re("Y"), c.re("Z"), c.re("Z"), c.h("X <_ Z"),
      c.h("Y <_ Z"))
b2 = P.rwr(b, f"{S} <_ ( 2 x. Z )", [P("2timesd", c.cc("Z"))])
b3 = P("mpbid", b2, P("leadd1d", c.re(S), c.re("( 2 x. Z )"), c.re("2")))
g = P("mpbii", P("2lt3"), P("ltadd2d", c.re("2"), c.re("3"),
                            c.re("( 2 x. Z )")))
h = c.tr(b3, g)
h2 = P.rwr(h, f"( {S} + 2 ) < {A('2', 'Z')}", [P.app("prack2", c.nn("Z"))])
m = P.app("prackltmono", c.nn("3"), c.nn(f"( {S} + 2 )"),
          c.nn(A("2", "Z")), h2)
le33 = P("leidd", c.re("3"))
le23 = c.ltle(P.a1(K, "2lt3"))
n = P.app("prackneslt", c.nn("3"), c.nn("2"), c.nn("Z"), c.nn("3"), le33,
          le23)
n2 = P.rw(n, [P.a1(K, "3p2e5")])
c.tr(c.tr(a, m), n2)
thm("prackpair5", "The Cantor pair of two numbers at most ` Z ` is below "
    "the sixth row of the Ackermann function at ` Z ` .",
    f"|- ( {K} -> ( X NCPair Y ) < {A('5', 'Z')} )", P)

# prackpairlt

K3 = "( M e. NN0 /\\ K e. NN0 /\\ N e. NN0 )"
KXY = f"( X <_ {A('M', 'N')} /\\ Y <_ {A('K', 'N')} )"
K = f"( {K3} /\\ ( X e. NN0 /\\ Y e. NN0 ) /\\ {KXY} )"
J = "( M + K )"
Z = A(J, "N")
P = Pf()
c = Ctx(P, K)
m1 = P.app("nn0addge1", c.re("M"), c.nn("K"))
m2 = P.app("nn0addge2", c.re("K"), c.nn("M"))
x1 = c.tr(c.h(f"X <_ {A('M', 'N')}"),
          P.app("prackmono1", c.nn("M"), c.nn(J), c.nn("N"), m1))
y1 = c.tr(c.h(f"Y <_ {A('K', 'N')}"),
          P.app("prackmono1", c.nn("K"), c.nn(J), c.nn("N"), m2))
b = P.app("prackpair5", c.nn("X"), c.nn("Y"), c.nn(Z), x1, y1)
J5 = f"( {J} + 5 )"
d = P.app("prackneslt", c.nn("5"), c.nn(J), c.nn("N"), c.nn(J5),
          P.app("nn0addge2", c.re("5"), c.nn(J)),
          P.app("nn0addge1", c.re(J), c.nn("5")))
eq = P.eqs(P("addassd", c.cc(J), c.cc("5"), c.cc("2")),
           P.cong(K, f"( {J} + ( 5 + 2 ) )", [P.a1(K, "5p2e7")]))
d2 = P.rw(d, [eq])
c.tr(b, d2)
thm("prackpairlt", "The Cantor pair of two numbers below rows ` M ` and "
    "` K ` of the Ackermann function at ` N ` is below row "
    "` ( ( M + K ) + 7 ) ` at ` N ` .",
    f"|- ( {K} -> ( X NCPair Y ) < {A(f'( {J} + 7 )', 'N')} )", P)

# prackpair

P = Pf()
c = Ctx(P, K3)
P.app("prackpairlt", c.nn("M"), c.nn("K"), c.nn("N"), c.nn(A("M", "N")),
      c.nn(A("K", "N")), P("leidd", c.re(A("M", "N"))),
      P("leidd", c.re(A("K", "N"))))
thm("prackpair", "The Cantor pair of two rows of the Ackermann function is "
    "below a higher row.  This is the analogue of ack__pair__lt in Lean's "
    "Mathlib for the Cantor pairing ~ df-ncpair .",
    f"|- ( {K3} -> ( {A('M', 'N')} NCPair {A('K', 'N')} ) < "
    f"{A(f'( {J} + 7 )', 'N')} )", P)

# Majorization of primitive recursive functions.


def FM(F, M, n="z"):
    """Row ` M ` of the Ackermann function bounds ` F ` strictly."""
    return f"A. {n} e. NN0 ( {F} ` {n} ) < {A(M, n)}"


def PH(F, n="z"):
    return f"E. m e. NN0 {FM(F, 'm', n)}"


def pmstep(c, F):
    """` ( K -> F e. ( NN0 ^pm NN0 ) ) ` from ` F e. PrimRec ` ."""
    P = c.P
    a = P("ax-mp", P("primrecssmap"), P("ssel", f="( PrimRec C_ ( NN0 ^m "
          f"NN0 ) -> ( {F} e. PrimRec -> {F} e. ( NN0 ^m NN0 ) ) )"))
    b = P("ax-mp", P("mapsspm", f="( NN0 ^m NN0 ) C_ ( NN0 ^pm NN0 )"),
          P("ssel", f=f"( ( NN0 ^m NN0 ) C_ ( NN0 ^pm NN0 ) -> ( {F} e. "
            f"( NN0 ^m NN0 ) -> {F} e. ( NN0 ^pm NN0 ) ) )"))
    return P("syl", c.h(f"{F} e. PrimRec"), P("syl", a, b))


K0 = (f"( ( F e. PrimRec /\\ G e. PrimRec ) /\\ ( M e. NN0 /\\ K e. NN0 ) "
      f"/\\ ( {FM('F', 'M')} /\\ {FM('G', 'K')} ) )")

# prackmajco


def _co(c2, w):
    P = c2.P
    gf = P.app("primrecf", c2.h("G e. PrimRec"))
    hw = c2.h(f"{w} e. NN0")
    Gw = f"( G ` {w} )"
    c2.reg(Gw, P.app("ffvelcdm", gf, hw))
    ff = P.app("primrecf", c2.h("F e. PrimRec"))
    c2.reg(f"( F ` {Gw} )", P.app("ffvelcdm", ff, c2.nn(Gw)))
    e = P.app("fvco3", gf, hw, f=f"( ( F o. G ) ` {w} ) = ( F ` {Gw} )")
    a = spec(P, c2.h(FM("F", "M")), "z", Gw, c2.nn(Gw))
    b = spec(P, c2.h(FM("G", "K")), "z", w, hw)
    d = P.app("prackltmono", c2.nn("M"), c2.nn(Gw), c2.nn(A("K", w)), b)
    g = P.app("prackneslt", c2.nn("M"), c2.nn("K"), hw, c2.nn("( M + K )"),
              P.app("nn0addge1", c2.re("M"), c2.nn("K")),
              P.app("nn0addge2", c2.re("K"), c2.nn("M")))
    r = c2.tr(c2.tr(a, d), g)
    return P.rwr(r, f"( ( F o. G ) ` {w} ) < "
                 f"{A('( ( M + K ) + 2 )', w)}", [e])


P = Pf()
ralw(P, K0, "z", _co)
thm("prackmajco", "Lemma for ~ prackmaj :  the composition of two functions "
    "below rows ` M ` and ` K ` of the Ackermann function is below row "
    "` ( ( M + K ) + 2 ) ` .",
    f"|- ( {K0} -> {FM('( F o. G )', '( ( M + K ) + 2 )')} )", P)

# prackmajpr


def _pr(c2, w):
    P = c2.P
    ff = P.app("primrecf", c2.h("F e. PrimRec"))
    gf = P.app("primrecf", c2.h("G e. PrimRec"))
    hw = c2.h(f"{w} e. NN0")
    Fw, Gw = f"( F ` {w} )", f"( G ` {w} )"
    c2.reg(Fw, P.app("ffvelcdm", ff, hw))
    c2.reg(Gw, P.app("ffvelcdm", gf, hw))
    e = P.app("prpairfv2", ff, gf, hw)
    a = c2.ltle(spec(P, c2.h(FM("F", "M")), "z", w, hw))
    b = c2.ltle(spec(P, c2.h(FM("G", "K")), "z", w, hw))
    d = P.app("prackpairlt", c2.nn("M"), c2.nn("K"), hw, c2.nn(Fw),
              c2.nn(Gw), a, b)
    return P.rwr(d, f"( ( F prPair G ) ` {w} ) < "
                 f"{A('( ( M + K ) + 7 )', w)}", [e])


P = Pf()
ralw(P, K0, "z", _pr)
thm("prackmajpr", "Lemma for ~ prackmaj :  the pairing of two functions "
    "below rows ` M ` and ` K ` of the Ackermann function is below row "
    "` ( ( M + K ) + 7 ) ` .",
    f"|- ( {K0} -> {FM('( F prPair G )', '( ( M + K ) + 7 )')} )", P)

# prackmajreclem

D9 = "( ( M + K ) + 9 )"
R10 = f"( {D9} + 1 )"
KX = f"( {K0} /\\ X e. NN0 )"
REC = "( F prRec G )"


def _rbase(c):
    P = c.P
    hX = c.h("X e. NN0")
    e = P.app("prrecfv0", pmstep(c, "F"), pmstep(c, "G"), hX)
    ff = P.app("primrecf", c.h("F e. PrimRec"))
    c.reg("( F ` X )", P.app("ffvelcdm", ff, hX))
    a = spec(P, c.h(FM("F", "M")), "z", "X", hX)
    l1 = P.app("nn0addge1", c.re("M"), c.nn("K"))
    l2 = P.app("nn0addge1", c.re("( M + K )"), c.nn("9"))
    l3 = P.app("nn0addge1", c.re(D9), c.nn("1"))
    lmr = c.tr(c.tr(l1, l2), l3)
    b = P.app("prackmono1", c.nn("M"), c.nn(R10), hX, lmr)
    r = c.tr(a, b)
    z = P("addridd", c.cc("X"))
    return P.rwr(r, f"( {REC} ` ( X NCPair 0 ) ) < {A(R10, '( X + 0 )')}",
                 [e, z])


def _rstep(c, ih):
    P = c.P
    hX, hj = c.h("X e. NN0"), c.h("j e. NN0")
    hF, hG = c.h("F e. PrimRec"), c.h("G e. PrimRec")
    hpr = P.app("primrecf", P.app("primrecrec", hF, hG))
    h = f"( {REC} ` ( X NCPair j ) )"
    c.reg(h, P.app("ffvelcdm", hpr, c.nn("( X NCPair j )")))
    S = "( X + j )"
    H = A(R10, S)
    e = P.app("prrecfvsuc", pmstep(c, "F"), pmstep(c, "G"), hX, hj)
    q0 = ltr(c, R10, S)
    q1 = c.ltle(c.tr(P.app("nn0addge2", c.re("j"), hX), q0))
    q2 = c.ltle(ih)
    p1 = P.app("prackpair5", hj, c.nn(h), c.nn(H), q1, q2)
    x0 = c.tr(P.app("nn0addge1", c.re("X"), hj), q0)
    A5 = A("5", H)
    x1 = c.ltle(c.tr(x0, ltr(c, "5", H)))
    Q = f"( X NCPair ( j NCPair {h} ) )"
    p2 = P.app("prackpair5", hX, c.nn(f"( j NCPair {h} )"), c.nn(A5), x1,
               c.ltle(p1))
    gf = P.app("primrecf", hG)
    c.reg(f"( G ` {Q} )", P.app("ffvelcdm", gf, c.nn(Q)))
    g1 = spec(P, c.h(FM("G", "K")), "z", Q, c.nn(Q))
    g2 = P.app("prackltmono", c.nn("K"), c.nn(Q), c.nn(A("5", A5)), p2)
    le55 = P("leidd", c.re("5"))
    g3 = P.rw(P.app("prackneslt", c.nn("5"), c.nn("5"), c.nn(H), c.nn("5"),
                    le55, le55), [P.a1(c.K, "5p2e7")])
    g4 = P.app("prackltmono", c.nn("K"), c.nn(A("5", A5)), c.nn(A("7", H)),
               g3)
    K7 = "( K + 7 )"
    g5 = P.app("prackneslt", c.nn("K"), c.nn("7"), c.nn(H), c.nn(K7),
               P.app("nn0addge1", c.re("K"), c.nn("7")),
               P.app("nn0addge2", c.re("7"), c.nn("K")))
    eq9 = P.eqs(P("addassd", c.cc("K"), c.cc("7"), c.cc("2")),
                P.cong(c.K, "( K + ( 7 + 2 ) )", [P.a1(c.K, "7p2e9")]))
    lk = P.app("nn0addge2", c.re("K"), c.nn("M"))
    lk9 = P("mpbid", lk, P("leadd1d", c.re("K"), c.re("( M + K )"),
                           c.re("9")))
    lD = P.rwr(lk9, f"( {K7} + 2 ) <_ {D9}", [eq9])
    g6 = P.app("prackmono1", c.nn(f"( {K7} + 2 )"), c.nn(D9), c.nn(H), lD)
    g7 = P.app("prackss", c.nn(D9), c.nn(S))
    eqS = P("addassd", c.cc("X"), c.cc("j"), c.cc("1"))
    eqA = P.rw(g7, [eqS])
    r = c.tr(c.tr(c.tr(c.tr(g1, g2), g4), g5), g6)
    return P.rwr(r, f"( {REC} ` ( X NCPair ( j + 1 ) ) ) < "
                 f"{A(R10, '( X + ( j + 1 ) )')}", [e, eqA])


P = Pf()
nindv(P, KX, f"( {REC} ` ( X NCPair i ) ) < {A(R10, '( X + i )')}", "Y",
      _rbase, _rstep)
thm("prackmajreclem", "Lemma for ~ prackmajrec :  the bound by induction "
    "on the recursion argument.",
    f"|- ( ( {KX} /\\ Y e. NN0 ) -> ( {REC} ` ( X NCPair Y ) ) < "
    f"{A(R10, '( X + Y )')} )", P)

# prackmajrec


def _rec(c2, w):
    P = c2.P
    hw = c2.h(f"{w} e. NN0")
    x, y = f"( NC1st ` {w} )", f"( NC2nd ` {w} )"
    cj = P("jca", P("jca", c2.h(K0), c2.nn(x)), c2.nn(y))
    hpr = P.app("primrecf", P.app("primrecrec", c2.h("F e. PrimRec"),
                                  c2.h("G e. PrimRec")))
    pq = f"( {x} NCPair {y} )"
    c2.reg(f"( {REC} ` {pq} )", P.app("ffvelcdm", hpr, c2.nn(pq)))
    a = P.app("prackmajreclem", cj)
    b = P.app("prackle", c2.nn(R10), c2.nn(f"( {x} + {y} )"),
              c2.nn(f"( {x} NCPair {y} )"),
              P.app("ncpairaddle", c2.nn(x), c2.nn(y)))
    r = c2.tr(a, b)
    return P.rw(r, [P.app("ncpair1st2nd", hw)])


P = Pf()
ralw(P, K0, "z", _rec)
thm("prackmajrec", "Lemma for ~ prackmaj :  the primitive recursion of two "
    "functions below rows ` M ` and ` K ` of the Ackermann function is "
    "below a higher row.",
    f"|- ( {K0} -> {FM(REC, R10)} )", P)


# prackmaj


def exists_(P, K, body, val, valnn, pf):
    """` ( K -> E. m e. NN0 body(m) ) ` from ` pf ` proving body(val)."""
    h1 = eqhyp(P, "m", val, body)
    h2 = P("adantl", h1, f=f"( ( {K} /\\ m = {val} ) -> {P.cons(h1)} )")
    return P("rspcedvd", valnn, h2, pf)


def _base(F, row, f):
    P = Pf()
    c = Ctx(P, "T.")
    s = ralw(P, "T.", "z", f)
    P("mptru", exists_(P, "T.", FM(F, "m"), row, c.nn(row), s))
    return P


Z0 = "( NN0 X. { 0 } )"


def _bz(c2, w):
    P = c2.P
    hw = c2.h(f"{w} e. NN0")
    e = P.app("fvconst2g", P.a1(c2.K, "c0ex"), hw)
    r = c2.tr(P("nn0ge0d", hw), ltr(c2, "0", w))
    return P.rwr(r, f"( {Z0} ` {w} ) < {A('0', w)}", [e])


def _bs(c2, w):
    P = c2.P
    hw = c2.h(f"{w} e. NN0")
    e = P("fvmptd3", P("eqid", f=f"{SUCC} = {SUCC}"),
          P("oveq1", f=f"( n = {w} -> ( n + 1 ) = ( {w} + 1 ) )"), hw,
          c2.nn(f"( {w} + 1 )"))
    a = P("mpbii", P("1lt2"), P("ltadd2d", c2.re("1"), c2.re("2"),
                                c2.re(w)))
    e2 = P.app("prack1", hw)
    return P.rwr(a, f"( {SUCC} ` {w} ) < {A('1', w)}", [e, e2])


def _b1(lem):
    def f(c2, w):
        P = c2.P
        hw = c2.h(f"{w} e. NN0")
        return c2.tr(P.app(lem, hw), ltr(c2, "0", w))
    return f


def _ind(lem, op, row):
    """The inductive cases of ~ primrecind ."""
    P = Pf()
    FG = "( f e. PrimRec /\\ g e. PrimRec )"
    K = f"( {FG} /\\ ( {PH('f')} /\\ {PH('g')} ) )"
    Kin = (f"( ( {FG} /\\ ( a e. NN0 /\\ b e. NN0 ) ) /\\ "
           f"( {FM('f', 'a')} /\\ {FM('g', 'b')} ) )")
    c = Ctx(P, Kin)
    s = P.app(lem, c.h("f e. PrimRec"), c.h("g e. PrimRec"),
              c.h("a e. NN0"), c.h("b e. NN0"), c.h(FM("f", "a")),
              c.h(FM("g", "b")))
    ex = exists_(P, Kin, FM(op, "m"), row, c.nn(row), s)
    r = P("rexlimdvva", P("ex", ex))
    bi = P("reeanv", f=f"( E. a e. NN0 E. b e. NN0 ( {FM('f', 'a')} /\\ "
           f"{FM('g', 'b')} ) <-> ( E. a e. NN0 {FM('f', 'a')} /\\ "
           f"E. b e. NN0 {FM('g', 'b')} ) )")
    cb1 = P("cbvrexvw", eqhyp(P, "m", "a", FM("f", "m")),
            f=f"( {PH('f')} <-> E. a e. NN0 {FM('f', 'a')} )")
    cb2 = P("cbvrexvw", eqhyp(P, "m", "b", FM("g", "m")),
            f=f"( {PH('g')} <-> E. b e. NN0 {FM('g', 'b')} )")
    k = Ctx(P, K)
    h = P("sylibr", P("sylib", k.h(f"( {PH('f')} /\\ {PH('g')} )"),
                      P("anbi12i", cb1, cb2)), bi)
    P("mpd", h, P("syl", k.h(FG), r))
    return P


P = Pf()
hs = [eqhyp(P, "x", v, PH("x")) for v in
      (Z0, SUCC, "NC1st", "NC2nd", "f", "g", "( f o. g )",
       "( f prPair g )", "( f prRec g )", "F")]
cases = [_base(Z0, "0", _bz), _base(SUCC, "1", _bs),
         _base("NC1st", "0", _b1("nc1stle")),
         _base("NC2nd", "0", _b1("nc2ndle")),
         _ind("prackmajco", "( f o. g )", "( ( a + b ) + 2 )"),
         _ind("prackmajpr", "( f prPair g )", "( ( a + b ) + 7 )"),
         _ind("prackmajrec", "( f prRec g )",
              "( ( ( a + b ) + 9 ) + 1 )")]
names = []
for Q in cases:
    off = P.n
    ren = {}
    for name, ref, hyps, form in Q.steps:
        off += 1
        new = f"s{off}"
        ren[name] = new
        hy = " ".join(ren[h] for h in hyps.split())
        P.steps.append((new, ref, hy, form))
        P.done[new] = wff(form)
    P.n = off
    names.append(new)
ind = P("primrecind", *hs, *names)
cb = P("cbvralvw", eqhyp(P, "z", "n", "( F ` z ) < ( ( PRAck ` m ) ` z )"),
       f=f"( {FM('F', 'm')} <-> {FM('F', 'm', 'n')} )")
P("sylib", ind, P("rexbii", cb, f=f"( {PH('F')} <-> {PH('F', 'n')} )"))
thm("prackmaj", "Every primitive recursive function is below a row of the "
    "Ackermann function.",
    f"|- ( F e. PrimRec -> {PH('F', 'n')} )", P,
    lean="exists__lt__ack__of__nat__primrec")

# pracknprimrec

DG = f"( n e. NN0 |-> {A('n', 'n')} )"
DK = f"( k e. NN0 |-> {A('k', 'k')} )"
P = Pf()
maj = P("prackmaj", f=f"( {DK} e. PrimRec -> {PH(DK, 'n')} )")
Kc = f"( m e. NN0 /\\ {FM(DK, 'm', 'n')} )"
c = Ctx(P, Kc)
hm = c.h("m e. NN0")
s = spec(P, c.h(FM(DK, "m", "n")), "n", "m", hm)
e = P("fvmptd3", P("eqid", f=f"{DK} = {DK}"),
      P.cong("k = m", A("k", "k"), [P("id", f="( k = m -> k = m )")]),
      hm, c.nn(A("m", "m")))
r = P.rw(s, [e])
q = P("ltnrd", c.re(A("m", "m")))
t = P("rgen", P("pm2.65da", r, q))
u = P("mpbi", t, P("ralnex", f=f"( A. m e. NN0 -. {FM(DK, 'm', 'n')} <-> "
                   f"-. {PH(DK, 'n')} )"))
v = P("mto", u, maj)
cb = P("cbvmptv", P.cong("k = n", A("k", "k"),
                         [P("id", f="( k = n -> k = n )")]),
       f=f"{DK} = {DG}")
P("mtbi", v, P("eleq1i", cb, f=f"( {DK} e. PrimRec <-> {DG} e. PrimRec )"))
thm("pracknprimrec", "The diagonal of the Ackermann function is not "
    "primitive recursive.", f"|- -. {DG} e. PrimRec", P,
    lean="not__nat__primrec__ack__self")

# prack2nprimrec

H2 = (f"( p e. NN0 |-> ( ( PRAck ` ( NC1st ` p ) ) ` "
      f"( NC2nd ` p ) ) )")
NN = "( n NCPair n )"
CO = f"( n e. NN0 |-> ( {H2} ` {NN} ) )"
P = Pf()
c = Ctx(P, "n e. NN0")
hn = c.h("n e. NN0")
v = P("fvmptd3", P("eqid", f=f"{H2} = {H2}"),
      P.cong(f"p = {NN}", "( ( PRAck ` ( NC1st ` p ) ) ` ( NC2nd ` p ) )",
             [P("id", f=f"( p = {NN} -> p = {NN} )")]),
      c.nn(NN), c.nn(f"( ( PRAck ` ( NC1st ` {NN} ) ) ` "
                     f"( NC2nd ` {NN} ) )"))
w = P.rw(v, [P.app("nc1stpair", hn, hn), P.app("nc2ndpair", hn, hn)])
eqm = P("mpteq2ia", w, f=f"{CO} = {DG}")
pid = P("primrecmptid", f="( n e. NN0 |-> n ) e. PrimRec")
pp = P("mp2an", pid, pid, P("primrecmptpair", f=f"( ( ( n e. NN0 |-> n ) "
       f"e. PrimRec /\\ ( n e. NN0 |-> n ) e. PrimRec ) -> ( n e. NN0 |-> "
       f"{NN} ) e. PrimRec )"))
imp = P("mpan", pp, P("primrecmptco", f=f"( ( ( n e. NN0 |-> {NN} ) e. "
        f"PrimRec /\\ {H2} e. PrimRec ) -> {CO} e. PrimRec )"))
nco = P("mtbir", P("pracknprimrec", f=f"-. {DG} e. PrimRec"),
        P("eleq1i", eqm, f=f"( {CO} e. PrimRec <-> {DG} e. PrimRec )"))
P("mto", nco, imp)
thm("prack2nprimrec", "The Ackermann function as a function of a Cantor "
    "pair is not primitive recursive.  This is the analogue of the "
    "theorem of Lean's Mathlib that ack is not a primitive recursive "
    "function of two arguments.", f"|- -. {H2} e. PrimRec", P)

# The Ackermann function is computable:  lambda terms.

EXTRA["LNum"] = lambda c, A: c.P.app("lnumcl", c.nn(A))
RS = "( t* ` LBeta )"
V0, V1, N1 = "( LVar ` 0 )", "( LVar ` 1 )", "( LNum ` 1 )"
BU = f"( ( {V0} LApp {V1} ) LApp ( {V1} LApp {N1} ) )"
UT = f"( LAbs ` ( LAbs ` {BU} ) )"
SUCT = ("( LAbs ` ( LAbs ` ( LAbs ` ( ( LVar ` 1 ) LApp ( ( ( LVar ` 2 ) "
        "LApp ( LVar ` 1 ) ) LApp ( LVar ` 0 ) ) ) ) ) )")


def TSQ(u):
    return (f"seq 0 ( ( x e. _V , y e. _V |-> ( {u} LApp x ) ) , "
            f"( NN0 X. {{ {SUCT} }} ) )")


HU = ("hu", f"|- U = {UT}")
HT = ("ht", f"|- T = {TSQ('U')}")


def CLF(T, D):
    return (f"A. k e. NN0 A. u e. NN0 ( {D} <_ k -> ( k ( LSub ` {T} ) u ) "
            f"= {T} )")


def app(a, b):
    return f"( {a} LApp {b} )"


def NUM(e):
    return f"( LNum ` {e} )"


def rwq(P, s, target, eq):
    """Like ` P.rwr ` with one equality, through a context free
    biconditional, so that the context may bind variables of ` target ` ."""
    t = P.imp(eq)[1]
    ctx0 = f"{rd(t[1]['A'])} = {rd(t[1]['B'])}"
    bi = P.cong(ctx0, target, [P("id", f=f"( {ctx0} -> {ctx0} )")])
    return P("mpbird", s, P("syl", eq, bi))


# prackllem1

P = Pf(hyps=[HU])
K = "T."
c = Ctx(P, K)
cl0 = P.app("lclvar", c.nn("0"), c.nn("2"), P.a1(K, "2pos"), f=CLF(V0, "2"))
cl1 = P.app("lclvar", c.nn("1"), c.nn("2"), P.a1(K, "1lt2"), f=CLF(V1, "2"))
cln = P.app("lclnum", c.nn("1"), f=CLF(N1, "2"))
a1 = P.app("lclapp", c.nn(V0), c.nn(V1), cl0, cl1)
a2 = P.app("lclapp", c.nn(V1), c.nn(N1), cl1, cln)
a3 = P.app("lclapp", c.nn(app(V0, V1)), c.nn(app(V1, N1)), a1, a2)
a3 = P.rwr(a3, CLF(BU, "( 1 + 1 )"), [P.a1(K, "1p1e2")])
b1 = P.app("lclabs", c.nn(BU), c.nn("1"), a3)
LB = f"( LAbs ` {BU} )"
b1 = P.rwr(b1, CLF(LB, "( 0 + 1 )"), [P.a1(K, "0p1e1")])
b2 = P.app("lclabs", c.nn(LB), c.nn("0"), b1)
j = P("jca", c.nn(UT), b2)
eU = P("eqcomd", P("a1i", "hu", f=f"( {K} -> U = {UT} )"))
P("mptru", P.rw(j, [eU]))
thm("prackllem1", "Lemma for ~ prackpartrec :  the lambda term ` U ` , "
    "which maps ` f ` to the function ` n ` |-> ` n f ( f 1 ) ` , is "
    "closed.", f"|- ( U e. NN0 /\\ {CLF('U', '0')} )", P, hyps=[HU],
    skip={"T": ("x", "y")})

# prackllem2

KX = f"( ( X e. NN0 /\\ {CLF('X', '0')} ) /\\ N e. NN0 )"
NN_ = NUM("N")
B1 = f"( ( {V0} LApp X ) LApp ( X LApp {N1} ) )"
P = Pf(hyps=[HU])
c = Ctx(P, KX)
hX, hcl = c.h("X e. NN0"), c.h(CLF("X", "0"))
a = P.app("lbetasbeta", c.nn(LB), hX)
sa = P.app("lsubabs", c.nn(BU), c.nn("0"), hX)
lift = P.app("lcllift", hX, c.nn("0"), hcl)
sa = P.rw(sa, [P.a1(KX, "0p1e1"), lift])
s1 = P.app("lsubapp", c.nn(app(V0, V1)), c.nn(app(V1, N1)), c.nn("1"), hX)
s2 = P.app("lsubapp", c.nn(V0), c.nn(V1), c.nn("1"), hX)
s3 = P.app("lsubapp", c.nn(V1), c.nn(N1), c.nn("1"), hX)
v0 = P.app("lsubvarlt", c.nn("0"), c.nn("1"), hX, P.a1(KX, "0lt1"))
v1 = P.app("lsubvareq", c.nn("1"), hX)
nm = P.app("lnumsub", c.nn("1"), c.nn("1"), hX)
sB = P.rw(P.rw(s1, [s2, s3]), [v0, v1, nm])
sa = P.rw(sa, [sB])
a = P.rw(a, [sa])
d = P.app("lbetasapp1", a, c.nn(NN_))
e = P.app("lbetasbeta", c.nn(B1), c.nn(NN_))
t1 = P.app("lsubapp", c.nn(app(V0, "X")), c.nn(app("X", N1)), c.nn("0"),
           c.nn(NN_))
t2 = P.app("lsubapp", c.nn(V0), hX, c.nn("0"), c.nn(NN_))
t3 = P.app("lsubapp", hX, c.nn(N1), c.nn("0"), c.nn(NN_))
u0 = P.app("lsubvareq", c.nn("0"), c.nn(NN_))
ux = P.app("lclsubid", c.nn("0"), c.nn(NN_), hcl)
un = P.app("lnumsub", c.nn("1"), c.nn("0"), c.nn(NN_))
sB1 = P.rw(P.rw(t1, [t2, t3]), [u0, ux, un])
e = P.rw(e, [sB1])
r = P.app("lbetastr", d, e)
eU = P("a1i", "hu", f=f"( {KX} -> U = {UT} )")
P.rwr(r, f"( ( U LApp X ) LApp {NN_} ) {RS} ( ( {NN_} LApp X ) LApp "
      f"( X LApp {N1} ) )", [eU])
thm("prackllem2", "Lemma for ~ prackpartrec :  the term ` U ` applied to a "
    "closed term ` X ` and the numeral of ` N ` reduces to "
    "` N X ( X 1 ) ` .",
    f"|- ( {KX} -> ( ( U LApp X ) LApp {NN_} ) {RS} ( ( {NN_} LApp X ) "
    f"LApp ( X LApp {N1} ) ) )", P, hyps=[HU],
    skip={"T": ("x", "y")})

# prackrep


def REP(t, m):
    return f"A. n e. NN0 ( {t} LApp ( LNum ` n ) ) {RS} ( LNum ` {A(m, 'n')} )"


def TREP(i):
    t = f"( T ` {i} )"
    return f"( ( {t} e. NN0 /\\ {CLF(t, '0')} ) /\\ {REP(t, i)} )"


def _repbase(c):
    P = c.P
    lsc = P.a1(c.K, "lclsuc")
    nnS, clS = P("simpld", lsc), P("simprd", lsc)
    t0 = P.app("lappiter0", nnS, h=["ht"])
    nnT = P.rwr(nnS, "( T ` 0 ) e. NN0", [t0])
    clT = P.rwr(clS, CLF("( T ` 0 )", "0"), [t0])

    def f(c2, w):
        P = c2.P
        hw = c2.h(f"{w} e. NN0")
        s = P.app("lnumsucred", hw)
        t0 = P.app("lappiter0", P("simpld", P.a1(c2.K, "lclsuc")), h=["ht"])
        e = P.app("prack0v", hw)
        return P.rwr(s, f"( ( T ` 0 ) LApp ( LNum ` {w} ) ) {RS} "
                     f"( LNum ` {A('0', w)} )", [t0, e])
    return P("jca", P("jca", nnT, clT), ralw(P, c.K, "n", f))


YY = f"( a e. NN0 |-> ( LNum ` {A('( j + 1 )', 'a')} ) )"


def _fvY(c, x):
    P = c.P
    return P("fvmptd3", P("eqid", f=f"{YY} = {YY}"),
             P.cong(f"a = {x}", f"( LNum ` {A('( j + 1 )', 'a')} )",
                    [P("id", f=f"( a = {x} -> a = {x} )")]),
             c.nn(x), c.nn(f"( LNum ` {A('( j + 1 )', x)} )"))


def _repstep(c, ih):
    P = c.P
    t = "( T ` j )"
    hj = c.h("j e. NN0")
    hnt, hct = c.h(f"{t} e. NN0"), c.h(CLF(t, "0"))
    l1 = P("a1i", P("prackllem1", "hu"),
           f=f"( {c.K} -> ( U e. NN0 /\\ {CLF('U', '0')} ) )")
    nnU = c.reg("U", P("simpld", l1))
    clU = P("simprd", l1)
    su = P.app("lappitersuc", hj, h=["ht"])
    nnUt = c.nn(app("U", t))
    clUt = P.app("lclapp", nnU, hnt, clU, hct)
    T1 = "( T ` ( j + 1 ) )"
    nnT = P.rwr(nnUt, f"{T1} e. NN0", [su])
    clT = rwq(P, clUt, CLF(T1, "0"), su)

    def f(c2, w):
        P = c2.P
        NW = NUM(w)
        c2.reg("U", P("simpld", P("a1i", P("prackllem1", "hu"),
               f=f"( {c2.K} -> ( U e. NN0 /\\ {CLF('U', '0')} ) )")))
        hw = c2.h(f"{w} e. NN0")
        r1 = P.app("prackllem2", c2.h(f"{t} e. NN0"), c2.h(CLF(t, "0")), hw,
                   h=["hu"])
        hrep = c2.h(REP(t, "j"))
        r2 = spec(P, hrep, "n", "1", c2.nn("1"))
        y0 = P.eqs(_fvY(c2, "0"), P.cong(c2.K, NUM(A("( j + 1 )", "0")),
                                         [P.app("pracks0", c2.nn("j"))]))
        r3 = P.app("lbetasapp2", r2, c2.nn(app(NW, t)))
        r3 = P.rw(r3, [P("eqcomd", y0)])
        y0nn = P.rwr(c2.nn(NUM(A("j", "1"))), f"( {YY} ` 0 ) e. NN0", [y0])

        def g(c3, i):
            P = c3.P
            q = spec(P, c3.h(REP(t, "j")), "n", A("( j + 1 )", i),
                     c3.nn(A("( j + 1 )", i)))
            ss = P.app("prackss", c3.nn("j"), c3.h(f"{i} e. NN0"))
            e1 = P.eqs(_fvY(c3, f"( {i} + 1 )"),
                       P.cong(c3.K, NUM(A("( j + 1 )", f"( {i} + 1 )")),
                              [ss]))
            return P.rwr(q, f"( {t} LApp ( {YY} ` {i} ) ) {RS} "
                         f"( {YY} ` ( {i} + 1 ) )", [_fvY(c3, i), e1])
        c3 = Ctx(P, f"( {c2.K} /\\ i e. NN0 )")
        hall = P("ralrimiva", g(c3, "i"))
        r4 = P.app("literred", hw, c2.h(f"{t} e. NN0"), y0nn, hall)
        r5 = P.rw(r4, [_fvY(c2, w)])
        r = P.app("lbetastr", P.app("lbetastr", r1, r3), r5)
        su2 = P.app("lappitersuc", c2.h("j e. NN0"), h=["ht"])
        return P.rwr(r, f"( {T1} LApp {NW} ) {RS} "
                     f"( LNum ` {A('( j + 1 )', w)} )", [su2])
    return P("jca", P("jca", nnT, clT), ralw(P, c.K, "n", f))


P = Pf(hyps=[HU, HT])
tru(P, nindv(P, "T.", TREP("i"), "M", _repbase, _repstep))
thm("prackrep", "Lemma for ~ prackpartrec :  the term ` ( T `` M ) ` , "
    "the ` M ` -fold iterate of ` U ` at the successor term, is a closed "
    "term which represents row ` M ` of the Ackermann function.",
    f"|- ( M e. NN0 -> {TREP('M')} )", P, hyps=[HU, HT],
    skip={"T": ("x", "y")})

# prackllem4

AP = "( ( PRAck ` ( NC1st ` p ) ) ` ( NC2nd ` p ) )"


def KREP(q, f):
    return (f"( {q} e. NN0 /\\ {CLF(q, '0')} /\\ A. n e. NN0 ( {q} LApp "
            f"( LNum ` n ) ) {RS} ( LNum ` ( {f} ` n ) ) )")


K = f"( {KREP('Q', 'NC1st')} /\\ {KREP('V', 'NC2nd')} )"
BG = app(app(app(app("Q", V0), "U"), SUCT), app("V", V0))
G = f"( LAbs ` {BG} )"
TREE = ("app", ("app", ("app", ("app", ("cl", "Q"), ("v0",)), ("cl", "U")),
                         ("cl", SUCT)), ("app", ("cl", "V"), ("v0",)))


def _tstr(t, nw):
    if t[0] == "v0":
        return nw
    if t[0] == "cl":
        return t[1]
    return app(_tstr(t[1], nw), _tstr(t[2], nw))


def sub0(c, t, nw, cls):
    """` ( K -> ( 0 ( LSub ` t ) nw ) = t' ) ` for closed parts ` cls ` ."""
    P = c.P
    if t[0] == "v0":
        return P.app("lsubvareq", c.nn("0"), c.nn(nw))
    if t[0] == "cl":
        return P.app("lclsubid", c.nn("0"), c.nn(nw), cls[t[1]])
    s = P.app("lsubapp", c.nn(_tstr(t[1], V0)), c.nn(_tstr(t[2], V0)),
              c.nn("0"), c.nn(nw))
    return P.rw(s, [sub0(c, t[1], nw, cls), sub0(c, t[2], nw, cls)])


def _l4(c2, w):
    P = c2.P
    NW = NUM(w)
    hw = c2.h(f"{w} e. NN0")
    l1 = P("a1i", P("prackllem1", "hu"),
           f=f"( {c2.K} -> ( U e. NN0 /\\ {CLF('U', '0')} ) )")
    c2.reg("U", P("simpld", l1))
    lsc = P.a1(c2.K, "lclsuc")
    c2.reg(SUCT, P("simpld", lsc))
    cls = {"Q": c2.h(CLF("Q", "0")), "V": c2.h(CLF("V", "0")),
           "U": P("simprd", l1), SUCT: P("simprd", lsc)}
    b = P.app("lbetasbeta", c2.nn(BG), c2.nn(NW))
    b = P.rw(b, [sub0(c2, TREE, NW, cls)])
    q = spec(P, c2.h(KREP("Q", "NC1st").split(" /\\ ", 2)[2][:-2]), "n", w,
             hw)
    vq = spec(P, c2.h(KREP("V", "NC2nd").split(" /\\ ", 2)[2][:-2]), "n",
              w, hw)
    r1 = P.app("lbetasapp1", q, c2.nn("U"))
    r2 = P.app("lbetasapp1", r1, c2.nn(SUCT))
    r3 = P.app("lbetasapp", r2, vq)
    x, y = f"( NC1st ` {w} )", f"( NC2nd ` {w} )"
    r4 = P.app("lnumbeta2", c2.nn(x), c2.nn("U"), c2.nn(SUCT), h=["ht"])
    r5 = P.app("lbetasapp1", r4, c2.nn(NUM(y)))
    rep = P.app("prackrep", c2.nn(x), h=["hu", "ht"])
    r6 = spec(P, P("simprd", rep), "n", y, c2.nn(y))
    r = P.app("lbetastr", P.app("lbetastr", P.app("lbetastr", b, r3), r5),
              r6)
    fv = P("fvmptd3", P("eqid", f=f"{H2} = {H2}"),
           P.cong(f"p = {w}", AP, [P("id", f=f"( p = {w} -> p = {w} )")]),
           hw, c2.nn(A(x, y)))
    return P.rwr(r, f"( {G} LApp {NW} ) {RS} ( LNum ` ( {H2} ` {w} ) )",
                 [fv])


P = Pf(hyps=[HU, HT])
c = Ctx(P, K)
c2 = Ctx(P, f"( {K} /\\ p e. NN0 )")
Hf = P("fmptd", c2.nn(AP), P("eqid", f=f"{H2} = {H2}"))
l1 = P("a1i", P("prackllem1", "hu"),
       f=f"( {K} -> ( U e. NN0 /\\ {CLF('U', '0')} ) )")
c.reg("U", P("simpld", l1))
c.reg(SUCT, P("simpld", P.a1(K, "lclsuc")))
ral = ralw(P, K, "n", _l4)
P.app("lamdeftot", c.nn(G), Hf, ral)
thm("prackllem4", "Lemma for ~ prackpartrec :  with closed terms ` Q ` and "
    "` V ` for the two inverses of the Cantor pairing, the term "
    "` p ` |-> ` ( Q p ) U S ( V p ) ` , with ` S ` the successor term, "
    "defines the Ackermann function of a pair.",
    f"|- ( {K} -> {H2} e. LamDef )", P, hyps=[HU, HT],
    skip={"T": ("x", "y")})

# prackpartrec


def KX2(q, f):
    return (f"( {CLF(q, '0')} /\\ A. n e. NN0 ( {q} LApp ( LNum ` n ) ) "
            f"{RS} ( LNum ` ( {f} ` n ) ) )")


P = Pf()
TU = TSQ(UT)
lem = P("prackllem4", P("eqid", f=f"{UT} = {UT}"),
        P("eqid", f=f"{TU} = {TU}"),
        f=f"( ( {KREP('t', 'NC1st')} /\\ {KREP('s', 'NC2nd')} ) -> "
        f"{H2} e. LamDef )")
Kc = (f"( ( ( t e. NN0 /\\ {KX2('t', 'NC1st')} ) /\\ s e. NN0 ) /\\ "
      f"{KX2('s', 'NC2nd')} )")
c = Ctx(P, Kc)


def _parts(q, f):
    rest = KX2(q, f)[2:-2].split(" /\\ A. ")
    return [c.h(f"{q} e. NN0"), c.h(rest[0]), c.h("A. " + rest[1])]


cj = P("jca", P("3jca", *_parts("t", "NC1st")),
       P("3jca", *_parts("s", "NC2nd")))
g = P("syl", cj, lem)
e3 = P("rexlimiva", P("rexlimdva", P("ex", g)))
ex1 = P("mp2an", P("nc1stf"), P("lamdef1st"), P("lamdefcl", f=f"( ( NC1st "
        f": NN0 --> NN0 /\\ NC1st e. LamDef ) -> E. t e. NN0 "
        f"{KX2('t', 'NC1st')} )"))
ex2 = P("mp2an", P("nc2ndf"), P("lamdef2nd"), P("lamdefcl", f=f"( ( NC2nd "
        f": NN0 --> NN0 /\\ NC2nd e. LamDef ) -> E. s e. NN0 "
        f"{KX2('s', 'NC2nd')} )"))
ld = P("mp2", ex1, ex2, e3)
P("eleqtri", ld, P("lamdefeq"))
thm("prackpartrec", "The Ackermann function, as a function of a Cantor "
    "pair, is partial recursive.  It is lambda definable by ~ prackllem4 , "
    "with closed terms for the inverses of the pairing from ~ lamdef1st "
    "and ~ lamdef2nd , and lambda definable functions are partial "
    "recursive by ~ lamdefeq .  Lean's Mathlib proves that ack is "
    "computable with its codes of partial recursive functions.",
    f"|- {H2} e. PartRec", P)

# prackcomp

P = Pf()
c = Ctx(P, "p e. NN0")
Hf = P("fmpti", P("eqid", f=f"{H2} = {H2}"), c.nn(AP),
       f=f"{H2} : NN0 --> NN0")
P("3pm3.2i", Hf, P("prackpartrec", f=f"{H2} e. PartRec"),
  P("prack2nprimrec", f=f"-. {H2} e. PrimRec"))
thm("prackcomp", "The Ackermann function, as a function of a Cantor pair, "
    "is total and partial recursive but not primitive recursive.",
    f"|- ( {H2} : NN0 --> NN0 /\\ {H2} e. PartRec /\\ -. {H2} e. PrimRec )",
    P)

# primrecpsspartrectot

TOT = "( PartRec i^i ( NN0 ^m NN0 ) )"
P = Pf()
cp = P("prackcomp", f=f"( {H2} : NN0 --> NN0 /\\ {H2} e. PartRec /\\ "
       f"-. {H2} e. PrimRec )")
ss = P("ssini", P("primrecsspartrec"), P("primrecssmap"),
       f=f"PrimRec C_ {TOT}")
em = P("mpbir", P("simp1i", cp), P("elmap", P("nn0ex"), P("nn0ex"),
                                    f=f"( {H2} e. ( NN0 ^m NN0 ) <-> "
                                    f"{H2} : NN0 --> NN0 )"))
el = P("mpbir", P("pm3.2i", P("simp2i", cp), em),
       P("elin", f=f"( {H2} e. {TOT} <-> ( {H2} e. PartRec /\\ "
         f"{H2} e. ( NN0 ^m NN0 ) ) )"))
P("mp2", ss, P("pm3.2i", el, P("simp3i", cp)),
  P("ssnelpss", f=f"( PrimRec C_ {TOT} -> ( ( {H2} e. {TOT} /\\ -. {H2} "
    f"e. PrimRec ) -> PrimRec C. {TOT} ) )"))
thm("primrecpsspartrectot", "The primitive recursive functions are a "
    "proper subset of the total partial recursive functions:  the "
    "Ackermann function is a witness, see ~ prackcomp .",
    f"|- PrimRec C. {TOT}", P)
