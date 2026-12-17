"""Goedel's beta function lemma: any finite sequence of nonnegative
integers is given by remainders ` ( c mod ( ( ( i + 1 ) x. d ) + 1 ) ) ` .

The steps are the coprimality of the moduli for ` d ` a factorial, a
Chinese remainder theorem for finitely many pairwise coprime moduli
(by induction from ~ crth ), and simple facts about the beta function.
The proof engine is copied from agent_cbeta.py (itself from
agent_cterm.py).  It unifies each step as it is added on top of port.Db,
so that formulas are computed instead of written out.
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "df-sigma1rel"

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
    "wral": ["ralbidv", "raleqdv", "raleqbidv"],
    "wrex": ["rexbidv", "rexeqdv", "rexeqbidv"],
    "ccom": ["coeq1d", "coeq2d", "coeq12d"],
    "wss": ["sseq1d", "sseq2d", "sseq12d"],
    "cop": ["opeq1d", "opeq2d", "opeq12d"],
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


def thm(label, text, concl, P, dv=None, hyps=(), lean=None):
    """Packs and registers one theorem built with the engine ` P ` ."""
    last = P.steps[-1][3]
    if " ".join(last.split()) != " ".join(concl.split()):
        raise Fail(f"{label}: last step `{last}` is not `{concl}`")
    out = dict(label=label, lean=lean, text=text,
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
        elif t[0] == "cfv" and rd(t[1]["F"]) == "!":
            s = self.P("nnnn0d", self.nnp(e))
        elif t[0] == "co":
            A, F, B = rd(t[1]["A"]), t[1]["F"], rd(t[1]["B"])
            if rd(F) == "+":
                s = P("nn0addcld", self.nn(A), self.nn(B))
            elif rd(F) == "x.":
                s = P("nn0mulcld", self.nn(A), self.nn(B))
            elif rd(F) == "mod":
                s = P.app("zmodcl", self.zz(A), self.nnp(B))
        if s is None:
            try:
                s = self.h(f"{e} e. NN0")
            except Fail:
                s = self.P("nnnn0d", self.nnp(e))
        self.nns[e] = s
        return s

    def nnp(self, e):
        """Proves ` ( K -> e e. NN ) ` ."""
        key = ("NN", e)
        if key in self.nns:
            return self.nns[key]
        P = self.P
        t = cls(e)
        s = None
        if e == "1":
            s = P.a1(self.K, "1nn")
        elif t[0] == "cfv" and rd(t[1]["F"]) == "!":
            s = P("faccld", self.nn(rd(t[1]["A"])))
        elif t[0] == "cfv" and rd(t[1]["F"]) == "M":
            s = P("ffvelcdmd", self.h("M : NN0 --> NN"),
                  self.nn(rd(t[1]["A"])))
        elif t[0] == "co":
            A, F, B = rd(t[1]["A"]), rd(t[1]["F"]), rd(t[1]["B"])
            if F == "+" and B == "1":
                try:
                    s = P.app("nn0p1nn", self.nn(A))
                except Fail:
                    s = None
            elif F == "x.":
                s = P("nnmulcld", self.nnp(A), self.nnp(B))
        if s is None:
            s = self.h(f"{e} e. NN")
        self.nns[key] = s
        return s

    def zz(self, e):
        """Proves ` ( K -> e e. ZZ ) ` ."""
        key = ("ZZ", e)
        if key in self.nns:
            return self.nns[key]
        try:
            s = self.h(f"{e} e. ZZ")
        except Fail:
            s = self.P("nn0zd", self.nn(e))
        self.nns[key] = s
        return s

    def rr(self, e):
        """Proves ` ( K -> e e. RR ) ` ."""
        key = ("RR", e)
        if key in self.nns:
            return self.nns[key]
        try:
            s = self.h(f"{e} e. RR")
        except Fail:
            s = self.P("zred", self.zz(e))
        self.nns[key] = s
        return s

    def re(self, e):
        return self.rr(e)

    def cc(self, e):
        return self.P("recnd", self.rr(e))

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


def exi(P, C, var, dom, val, body, vs, bs):
    """From ` ( C -> val e. dom ) ` and ` ( C -> body(val) ) ` get
    ` ( C -> E. var e. dom body ) ` .  Uses ~ rspcev , so ` var ` may
    occur bound in ` C ` ."""
    h = eqhyp(P, var, val, body)
    bv = rd(P.done[h][1]["ps"][1]["ps"])
    r = P("rspcev", h, f=f"( ( {val} e. {dom} /\\ {bv} ) -> "
          f"E. {var} e. {dom} {body} )")
    return P("syl2anc", vs, bs, r)


def spec(P, ral, vals):
    """Instantiates ` ( C -> A. v e. D body ) ` (one or more quantifiers)
    at values given as ` (val, step proving ( C -> val e. D ) ) ` .  Uses
    ~ rspcv , so ` v ` may occur in ` C ` ."""
    cur = ral
    for val, mem in vals:
        t = P.imp(cur)[1]
        assert t[0] == "wral", P.f(cur)
        v = rd(t[1]["x"])
        D = rd(t[1]["A"])
        b = rd(t[1]["ph"])
        h = eqhyp(P, v, val, b)
        bv = rd(P.done[h][1]["ps"][1]["ps"])
        r = P("rspcv", h, f=f"( {val} e. {D} -> ( A. {v} e. {D} {b} -> "
              f"{bv} ) )")
        cur = P("sylc", mem, cur, r)
    return cur


def allI(P, s, fresh, name):
    """From ` ( ( C /\\ fresh e. D ) -> ps ) ` get
    ` ( C -> A. name e. D ps' ) ` , renaming the bound variable so that
    ` name ` may occur bound in ` C ` ."""
    r = P("ralrimiva", s)
    t = P.imp(r)[1]
    D = rd(t[1]["A"])
    b = rd(t[1]["ph"])
    h = eqhyp(P, fresh, name, b)
    bv = rd(P.done[h][1]["ps"][1]["ps"])
    c = P("cbvralvw", h, f=f"( A. {fresh} e. {D} {b} <-> "
          f"A. {name} e. {D} {bv} )")
    return P("sylib", r, c)


def B(i="I", d="D"):
    """The beta modulus ` ( ( ( i + 1 ) x. d ) + 1 ) ` ."""
    return f"( ( ( {i} + 1 ) x. {d} ) + 1 )"


def bnn(c, i="I", d="D"):
    """Registers ` B(i, d) e. NN ` in the context ` c ` ."""
    e = B(i, d)
    key = ("NN", e)
    if key not in c.nns:
        c.nns[key] = c.P.app("gbetamodnn", c.nn(i), c.nn(d))
    return c.nns[key]


def dvq(*vs):
    return [f"$d q {v} $." for v in vs]


def gbetamodnn():
    P = Pf()
    c = Ctx(P, "( I e. NN0 /\\ D e. NN0 )")
    c.nnp(B())
    thm("gbetamodnn", "The modulus of Goedel's beta function is a positive "
        "integer.", f"|- ( ( I e. NN0 /\\ D e. NN0 ) -> {B()} e. NN )", P)


K3 = "( C e. NN0 /\\ D e. NN0 /\\ I e. NN0 )"


def gbetamodcl():
    P = Pf()
    c = Ctx(P, K3)
    bnn(c)
    c.nn(f"( C mod {B()} )")
    thm("gbetamodcl", "The value of Goedel's beta function is a "
        "nonnegative integer.",
        f"|- ( {K3} -> ( C mod {B()} ) e. NN0 )", P)


def gbetamodle():
    P = Pf()
    c = Ctx(P, K3)
    b = B()
    bnn(c)
    rp = P("nnrpd", c.nnp(b))
    q = f"( |_ ` ( C / {b} ) )"
    c.reg(q, P.app("fldivnn0", c.nn("C"), c.nnp(b)))
    eq = P.app("flpmodeq", c.rr("C"), rp)
    m = f"( C mod {b} )"
    le = P.app("nn0addge2", c.rr(m), c.nn(f"( {q} x. {b} )"))
    P("breqtrd", le, eq)
    thm("gbetamodle", "The value of Goedel's beta function is at most its "
        "first argument.", f"|- ( {K3} -> ( C mod {b} ) <_ C )", P)


KL = "( C e. NN0 /\\ K e. NN /\\ V e. NN0 )"
DIVR = "( V < K /\\ E. q e. ( 0 ... C ) C = ( ( q x. K ) + V ) )"


def gbetadivlem():
    P = Pf()
    # Forward direction.
    K1 = f"( {KL} /\\ V = ( C mod K ) )"
    c = Ctx(P, K1)
    rp = P("nnrpd", c.nnp("K"))
    q = "( |_ ` ( C / K ) )"
    c.reg(q, P.app("fldivnn0", c.nn("C"), c.nnp("K")))
    eq = P.app("flpmodeq", c.rr("C"), rp)
    h = c.h("V = ( C mod K )")
    lt = P("eqbrtrd", h, P.app("modlt", c.rr("C"), rp))
    l1 = P.app("lemulge11", c.rr(q), c.rr("K"), P("nn0ge0d", c.nn(q)),
               P("nnge1d", c.nnp("K")))
    l2 = P("breqtrd", P.app("nn0addge1", c.rr(f"( {q} x. K )"),
                            c.nn("( C mod K )")), eq)
    le = c.tr(l1, l2)
    qin = P("sylibr", P("3jca", c.nn(q), c.nn("C"), le),
            P("elfz2nn0", f=f"( {q} e. ( 0 ... C ) <-> ( {q} e. NN0 /\\ "
              f"C e. NN0 /\\ {q} <_ C ) )"))
    cg = P.cong(K1, f"( ( {q} x. K ) + ( C mod K ) )", [P("eqcomd", h)])
    eq2 = P("eqtr3d", eq, cg)
    ex = exi(P, K1, "q", "( 0 ... C )", q, "C = ( ( q x. K ) + V )",
             qin, eq2)
    fw = P("ex", P("jca", lt, ex))
    # Backward direction.
    K2 = (f"( ( ( {KL} /\\ V < K ) /\\ q e. ( 0 ... C ) ) /\\ "
          "C = ( ( q x. K ) + V ) )")
    d = Ctx(P, K2)
    rp = P("nnrpd", d.nnp("K"))
    qz = P.app("elfzelz", d.h("q e. ( 0 ... C )"))
    ico = P("elicod", P.a1(K2, "0xr"), P("rexrd", d.rr("K")),
            P("rexrd", d.rr("V")), P("nn0ge0d", d.nn("V")), d.h("V < K"))
    mm = P.app("muladdmodid", qz, rp, ico)
    cg = P.cong(K2, "( C mod K )", [d.h("C = ( ( q x. K ) + V )")])
    bw = P("eqcomd", P("eqtrd", cg, mm))
    bw = P("expimpd", P("rexlimdva", P("ex", bw)))
    P("impbid", fw, bw)
    thm("gbetadivlem", "Characterization of a remainder by division with "
        "remainder with a bounded quotient.  Lemma for ~ gbetadiv .",
        f"|- ( {KL} -> ( V = ( C mod K ) <-> {DIVR} ) )", P,
        dv=dvq("C", "K", "V"))


def gbetadiv():
    P = Pf()
    K4 = "( ( C e. NN0 /\\ D e. NN0 ) /\\ ( I e. NN0 /\\ V e. NN0 ) )"
    c = Ctx(P, K4)
    b = B()
    P.app("gbetadivlem", c.nn("C"), bnn(c), c.nn("V"),
          f=f"( V = ( C mod {b} ) <-> ( V < {b} /\\ "
          f"E. q e. ( 0 ... C ) C = ( ( q x. {b} ) + V ) ) )")
    thm("gbetadiv", "Characterization of the value of Goedel's beta "
        "function by division with remainder, with the quotient bounded by "
        "the first argument, as a bounded formula can express it.",
        f"|- ( {K4} -> ( V = ( C mod {b} ) <-> ( V < {b} /\\ "
        f"E. q e. ( 0 ... C ) C = ( ( q x. {b} ) + V ) ) ) )", P,
        dv=dvq("C", "D", "I", "V"))



KC = ("( ( I e. NN0 /\\ J e. NN0 /\\ D e. NN0 ) /\\ "
      "( I < J /\\ ( J - I ) || D ) )")


def jsub(c):
    """Registers ` ( J - I ) ` as a positive integer from ` I < J ` ."""
    P = c.P
    n = P("mpbid", c.h("I < J"), P.app("znnsub", c.zz("I"), c.zz("J"),
                                         f="( I < J <-> ( J - I ) e. NN )"))
    c.nns[("NN", "( J - I )")] = n
    c.nns[("ZZ", "( J - I )")] = P("nnzd", n)
    c.reg("( J - I )", P("nnnn0d", n))
    return n


def gbetacoplem():
    P = Pf()
    c = Ctx(P, KC)
    jsub(c)
    a, b = B("I", "D"), B("J", "D")
    bnn(c, "I", "D")
    bnn(c, "J", "D")
    X = "( D x. ( J - I ) )"
    # The second modulus is ` X ` plus the first.
    e1 = P("addassd", c.cc(X), c.cc("( ( I + 1 ) x. D )"), c.cc("1"))
    e2 = P("adddird", c.cc("( J - I )"), c.cc("( I + 1 )"), c.cc("D"))
    e3 = P("addassd", c.cc("( J - I )"), c.cc("I"), c.cc("1"))
    e4 = P("npcand", c.cc("J"), c.cc("I"))
    s1 = P("eqtr3d", P.cong(KC, "( ( ( J - I ) + I ) + 1 )", [e4]), e3)
    s2 = P("eqtrd", P.cong(KC, "( ( J + 1 ) x. D )", [s1]), e2)
    mc = P("mulcomd", c.cc("( J - I )"), c.cc("D"))
    s2 = P("eqtrd", s2, P.cong(KC, "( ( ( J - I ) x. D ) + "
                                   "( ( I + 1 ) x. D ) )", [mc]))
    s3 = P("eqtrd", P.cong(KC, b, [s2]), e1)
    g1 = P.cong(KC, f"( {a} gcd {b} )", [s3])
    g2 = P.app("gcdadd", c.zz(a), c.zz(X))
    g = P("eqtr4d", g1, g2)
    # The first modulus is coprime to ` D ` .
    d1 = P.app("gcdaddm", c.zz("( I + 1 )"), c.zz("D"), c.zz("1"))
    d1 = P("eqtr3d", d1, P.app("gcd1", c.zz("D")))
    ac = P("addcomd", c.cc("1"), c.cc("( ( I + 1 ) x. D )"))
    d1 = P("eqtr3d", P.cong(KC, f"( D gcd ( 1 + ( ( I + 1 ) x. D ) ) )",
                            [ac]), d1)
    d1 = P("eqtr3d", P("gcdcomd", c.zz("D"), c.zz(a)), d1)
    r = P.app("rpmulgcd", c.nnp(a), c.zz("D"), c.nn("( J - I )"), d1)
    r2 = P.app("rpdvds", c.zz(a), c.zz("( J - I )"), c.zz("D"), d1,
               c.h("( J - I ) || D"))
    P("eqtrd", P("eqtrd", g, r), r2)
    thm("gbetacoplem", "Two moduli of Goedel's beta function are coprime "
        "when the difference of the indices divides ` D ` .  Lemma for "
        "~ gbetacop .", f"|- ( {KC} -> ( {a} gcd {b} ) = 1 )", P)


KF = ("( ( I e. NN0 /\\ J e. NN0 /\\ M e. NN0 ) /\\ "
      "( I < J /\\ J <_ M ) )")


def gbetacop():
    P = Pf()
    c = Ctx(P, KF)
    jsub(c)
    F = "( ! ` M )"
    l1 = P("mpbid", P("nn0ge0d", c.nn("I")),
           P("subge02d", c.rr("J"), c.rr("I")))
    le = c.tr(l1, c.h("J <_ M"))
    uz = P("sylibr", P("3jca", c.zz("( J - I )"), c.zz("M"), le),
           P("eluz2", f="( M e. ( ZZ>= ` ( J - I ) ) <-> ( ( J - I ) e. ZZ "
             "/\\ M e. ZZ /\\ ( J - I ) <_ M ) )"))
    dv = P.app("dvdsfac", c.nnp("( J - I )"), uz)
    P.app("gbetacoplem", c.nn("I"), c.nn("J"), c.nn(F), c.h("I < J"), dv)
    thm("gbetacop", "Two moduli of Goedel's beta function with a factorial "
        "as second argument are coprime when the indices differ and are at "
        "most the argument of the factorial.",
        f"|- ( {KF} -> ( {B('I', F)} gcd {B('J', F)} ) = 1 )", P)



K2M = ("( ( M e. NN /\\ N e. NN /\\ ( M gcd N ) = 1 ) /\\ "
       "( A e. ZZ /\\ B e. ZZ ) )")
CR2 = "( ( x mod M ) = ( A mod M ) /\\ ( x mod N ) = ( B mod N ) )"


def gbetacrt2():
    P = Pf()
    K = K2M
    c = Ctx(P, K)
    S = "( 0 ..^ ( M x. N ) )"
    T = "( ( 0 ..^ M ) X. ( 0 ..^ N ) )"
    F = "( y e. ( 0 ..^ ( M x. N ) ) |-> <. ( y mod M ) , ( y mod N ) >. )"
    e1 = P("eqid", f=f"{S} = {S}")
    e2 = P("eqid", f=f"{T} = {T}")
    e3 = P("eqid", f=f"{F} = {F}")
    cr = P("crth", e1, e2, e3, c.h("( M e. NN /\\ N e. NN /\\ "
                                   "( M gcd N ) = 1 )"),
           f=f"( {K} -> {F} : {S} -1-1-onto-> {T} )")
    fo = P("syl", cr, P("f1ofo", f=f"( {F} : {S} -1-1-onto-> {T} -> "
                        f"{F} : {S} -onto-> {T} )"))
    pr = "<. ( A mod M ) , ( B mod N ) >."
    pt = P("opelxpd", P.app("zmodfzo", c.zz("A"), c.nnp("M")),
           P.app("zmodfzo", c.zz("B"), c.nnp("N")))
    fe = P.app("foelrn", fo, pt, f=f"E. x e. {S} {pr} = ( {F} ` x )")
    K5 = f"( ( {K} /\\ x e. {S} ) /\\ {pr} = ( {F} ` x ) )"
    d = Ctx(P, K5)
    xv = "<. ( x mod M ) , ( x mod N ) >."
    fv = P("fvmptd3", e3, eqhyp(P, "y", "x", "<. ( y mod M ) , "
                                 "( y mod N ) >."),
           d.h(f"x e. {S}"), P.a1(K5, "opex", f=f"{xv} e. _V"),
           f=f"( {K5} -> ( {F} ` x ) = {xv} )")
    eq = P("eqtrd", d.h(f"{pr} = ( {F} ` x )"), fv)
    op = P("opth", P("ovex", f="( A mod M ) e. _V"),
           P("ovex", f="( B mod N ) e. _V"),
           f=f"( {pr} = {xv} <-> ( ( A mod M ) = ( x mod M ) /\\ "
           "( B mod N ) = ( x mod N ) ) )")
    b = P("sylib", eq, op)
    g = P("jca", P("eqcomd", P("simpld", b)), P("eqcomd", P("simprd", b)))
    r = P("mpd", fe, P("reximdva", P("ex", g)))
    sr = P("ssrexv", f=f"( {S} C_ NN0 -> ( E. x e. {S} {CR2} -> "
           f"E. x e. NN0 {CR2} ) )")
    P("syl", r, P("ax-mp", P("fzo0ssnn0", f=f"{S} C_ NN0"), sr))
    thm("gbetacrt2", "Chinese remainder theorem for two coprime moduli in "
        "existence form:  there is a nonnegative integer with given "
        "remainders.  Derived from ~ crth .",
        f"|- ( {K} -> E. x e. NN0 {CR2} )", P,
        dv=["$d x y A $.", "$d x y B $.", "$d x y M $.", "$d x y N $."])



def inst(P, ral, mem):
    """From ` ( C -> A. x e. D ph ) ` and ` ( C -> x e. D ) ` get
    ` ( C -> ph ) ` for the same variable ` x ` ."""
    return P("mpd", mem, P.app("rsp", ral))


def fz(n):
    return f"( 0 ... {n} )"


def HZ(n):
    return f"A. i e. {fz(n)} ( A ` i ) e. ZZ"


def HP(n):
    return (f"A. i e. {fz(n)} A. j e. {fz(n)} ( i < j -> "
            "( ( M ` i ) gcd ( M ` j ) ) = 1 )")


def H(n):
    return f"( {HZ(n)} /\\ {HP(n)} )"


def G1(n, p, c):
    return (f"A. i e. {fz(n)} ( ( M ` i ) || {p} /\\ ( {c} mod "
            "( M ` i ) ) = ( ( A ` i ) mod ( M ` i ) ) )")


def G2(n, p):
    return (f"A. j e. NN0 ( A. i e. {fz(n)} ( ( M ` i ) gcd ( M ` j ) ) "
            f"= 1 -> ( {p} gcd ( M ` j ) ) = 1 )")


def G(n, p, c):
    return f"( {G1(n, p, c)} /\\ {G2(n, p)} )"


def EX(n):
    return f"E. p e. NN E. c e. NN0 {G(n, 'p', 'c')}"


def PHI(n):
    return f"( {H(n)} -> {EX(n)} )"


MF = "M : NN0 --> NN"
Y1 = "( y + 1 )"
MY1 = "( M ` ( y + 1 ) )"


def crtbase(P):
    Kb = f"( {MF} /\\ {H('0')} )"
    c = Ctx(P, Kb)
    z0 = P("ax-mp", P("0nn0"), P("0elfz", f="( 0 e. NN0 -> 0 e. "
                                 "( 0 ... 0 ) )"))
    zin = P("a1i", z0, f=f"( {Kb} -> 0 e. ( 0 ... 0 ) )")
    M0, A0 = "( M ` 0 )", "( A ` 0 )"
    c.nns[("ZZ", A0)] = spec(P, c.h(HZ("0")), [("0", zin)])
    c0 = f"( {A0} mod {M0} )"
    rp = P("nnrpd", c.nnp(M0))
    # The first conjunct, at the index ` 0 ` .
    ps0 = P("jca", P.app("iddvds", c.zz(M0)),
            P.app("modabs2", c.rr(A0), rp))
    C1 = f"( {Kb} /\\ t e. ( 0 ... 0 ) )"
    s = P("adantr", ps0, f=f"( {C1} -> {P.cons(ps0)} )")
    teq = P.app("elfz1eq", P.hyp(C1, "t e. ( 0 ... 0 )"))
    psi = (f"( ( M ` t ) || {M0} /\\ ( {c0} mod ( M ` t ) ) = "
           "( ( A ` t ) mod ( M ` t ) ) )")
    g1 = allI(P, P.rwr(s, psi, [teq]), "t", "i")
    # The second conjunct.
    R = "A. i e. ( 0 ... 0 ) ( ( M ` i ) gcd ( M ` s ) ) = 1"
    C2 = f"( ( {Kb} /\\ s e. NN0 ) /\\ {R} )"
    zin2 = P("a1i", z0, f=f"( {C2} -> 0 e. ( 0 ... 0 ) )")
    g2 = allI(P, P("ex", spec(P, P.hyp(C2, R), [("0", zin2)])), "s", "j")
    g = P("jca", g1, g2)
    e1 = exi(P, Kb, "c", "NN0", c0, G("0", M0, "c"), c.nn(c0), g)
    e2 = exi(P, Kb, "p", "NN", M0, f"E. c e. NN0 {G('0', 'p', 'c')}",
             c.nnp(M0), e1)
    return P("ex", e2)


def crtstep(P):
    Ks = f"( ( {MF} /\\ y e. NN0 ) /\\ {PHI('y')} )"
    Kt = f"( {Ks} /\\ {H(Y1)} )"
    c = Ctx(P, Kt)
    SS = f"( 0 ... y ) C_ ( 0 ... {Y1} )"
    ss = P("fzssp1", f=SS)
    a1 = P("syl", c.h(HZ(Y1)), P("ax-mp", ss, P(
        "ssralv", f=f"( {SS} -> ( {HZ(Y1)} -> {HZ('y')} ) )")))
    a2 = P("syl", c.h(HP(Y1)), P("ax-mp", ss, P(
        "ss2ralv", f=f"( {SS} -> ( {HP(Y1)} -> {HP('y')} ) )")))
    ih = P("mpd", P("jca", a1, a2), c.h(PHI("y")))
    GUV = G("y", "u", "v")
    ren = P("cbvrex2vw", eqhyp(P, "p", "u", G("y", "p", "c")),
            eqhyp(P, "c", "v", G("y", "u", "c")),
            f=f"( {EX('y')} <-> E. u e. NN E. v e. NN0 {GUV} )")
    ih2 = P("sylib", ih, ren)
    W = f"( ( {Kt} /\\ ( u e. NN /\\ v e. NN0 ) ) /\\ {GUV} )"
    wc = Ctx(P, W)
    nfz = f"( {Y1} e. NN0 <-> {Y1} e. ( 0 ... {Y1} ) )"
    y1in = P("sylib", wc.nn(Y1), P("nn0fz0", f=nfz))
    ay1 = spec(P, wc.h(HZ(Y1)), [(Y1, y1in)])
    wc.nns[("ZZ", f"( A ` {Y1} )")] = ay1
    # The moduli up to ` y ` are coprime to the next one.
    Wi = f"( {W} /\\ t e. ( 0 ... y ) )"
    e = Ctx(P, Wi)
    tin = e.h("t e. ( 0 ... y )")
    e.reg("t", P.app("elfznn0", tin))
    tlt = e.tr(P.app("elfzle2", tin), e.ltp1("y"))
    y1e = P("sylib", e.nn(Y1), P("nn0fz0", f=nfz))
    pr = spec(P, e.h(HP(Y1)), [("t", P("sselid", ss, tin)), (Y1, y1e)])
    cops = allI(P, P("mpd", tlt, pr), "t", "i")
    cop = P("mpd", cops, spec(P, wc.h(G2("y", "u")), [(Y1, wc.nn(Y1))]))
    R2 = (f"( ( w mod u ) = ( v mod u ) /\\ ( w mod {MY1} ) = "
          f"( ( A ` {Y1} ) mod {MY1} ) )")
    crt = P.app("gbetacrt2", wc.nnp("u"), wc.nnp(MY1), cop, wc.zz("v"),
                ay1, f=f"E. w e. NN0 {R2}")
    Kx = f"( ( {W} /\\ w e. NN0 ) /\\ {R2} )"
    xc = Ctx(P, Kx)
    Pp = f"( u x. {MY1} )"
    # First conjunct, by cases on the index.
    Ci = f"( {Kx} /\\ t e. ( 0 ... {Y1} ) )"
    ci = Ctx(P, Ci)
    uz0 = P("sylib", ci.nn("y"), P("elnn0uz", f="( y e. NN0 <-> "
                                   "y e. ( ZZ>= ` 0 ) )"))
    disj = P("mpbid", ci.h(f"t e. ( 0 ... {Y1} )"), P.app(
        "elfzp1", uz0, f=f"( t e. ( 0 ... {Y1} ) <-> ( t e. ( 0 ... y ) "
        f"\\/ t = {Y1} ) )"))

    def psi(i):
        return (f"( ( M ` {i} ) || {Pp} /\\ ( w mod ( M ` {i} ) ) = "
                f"( ( A ` {i} ) mod ( M ` {i} ) ) )")
    C1 = f"( {Ci} /\\ t e. ( 0 ... y ) )"
    k = Ctx(P, C1)
    tin = k.h("t e. ( 0 ... y )")
    k.reg("t", P.app("elfznn0", tin))
    conj = spec(P, k.h(G1("y", "u", "v")), [("t", tin)])
    d1, d2 = P("simpld", conj), P("simprd", conj)
    Mt = "( M ` t )"
    dv1 = P("mpd", d1, P.app("dvdsmultr1", k.zz(Mt), k.zz("u"), k.zz(MY1)))
    md = P("mpbid", k.h("( w mod u ) = ( v mod u )"),
           P.app("moddvds", k.nnp("u"), k.zz("w"), k.zz("v")))
    zwv = P("zsubcld", k.zz("w"), k.zz("v"))
    dt = P("dvdstrd", k.zz(Mt), k.zz("u"), zwv, d1, md)
    m2 = P("mpbird", dt, P.app("moddvds", k.nnp(Mt), k.zz("w"), k.zz("v")))
    case1 = P("jca", dv1, P("eqtrd", m2, d2))
    C2 = f"( {Ci} /\\ t = {Y1} )"
    k2 = Ctx(P, C2)
    s = P("jca", P.app("dvdsmul2", k2.zz("u"), k2.zz(MY1)),
          k2.h(f"( w mod {MY1} ) = ( ( A ` {Y1} ) mod {MY1} )"))
    case2 = P.rwr(s, psi("t"), [k2.h(f"t = {Y1}")])
    part1 = allI(P, P("mpjaodan", case1, case2, disj), "t", "i")
    # Second conjunct.
    R1 = f"A. i e. ( 0 ... {Y1} ) ( ( M ` i ) gcd ( M ` s ) ) = 1"
    R0 = "A. i e. ( 0 ... y ) ( ( M ` i ) gcd ( M ` s ) ) = 1"
    Cj = f"( ( {Kx} /\\ s e. NN0 ) /\\ {R1} )"
    q = Ctx(P, Cj)
    r0 = P("syl", q.h(R1), P("ax-mp", ss, P(
        "ssralv", f=f"( {SS} -> ( {R1} -> {R0} ) )")))
    gj = spec(P, q.h(G2("y", "u")), [("s", q.h("s e. NN0"))])
    u1 = P("mpd", r0, gj)
    y1q = P("sylib", q.nn(Y1), P("nn0fz0", f=nfz))
    m1 = spec(P, q.h(R1), [(Y1, y1q)])
    Ms = "( M ` s )"
    u1c = P("eqtr3d", P("gcdcomd", q.zz("u"), q.zz(Ms)), u1)
    m1c = P("eqtr3d", P("gcdcomd", q.zz(MY1), q.zz(Ms)), m1)
    rp = P("mpd", P("jca", u1c, m1c),
           P.app("rpmul", q.zz(Ms), q.zz("u"), q.zz(MY1)))
    fin = P("eqtrd", P("gcdcomd", q.zz(Pp), q.zz(Ms)), rp)
    part2 = allI(P, P("ex", fin), "s", "j")
    gs = P("jca", part1, part2)
    e1 = exi(P, Kx, "c", "NN0", "w", G(Y1, Pp, "c"), xc.nn("w"), gs)
    e2 = exi(P, Kx, "p", "NN", Pp, f"E. c e. NN0 {G(Y1, 'p', 'c')}",
             xc.nnp(Pp), e1)
    s = P("mpd", crt, P("rexlimdva", P("ex", e2)))
    s2 = P("mpd", ih2, P("rexlimdvva", P("ex", s)))
    return P("ex", s2)


DVC = [f"$d c i j p s t u v w x y {v} $." for v in ("A", "M", "N")]


def gbetacrtlem():
    P = Pf()
    hs = [eqhyp(P, "x", v, PHI("x")) for v in ("0", "y", Y1, "N")]
    base = crtbase(P)
    step = crtstep(P)
    P("nn0indd", *hs, base, step)
    thm("gbetacrtlem", "Lemma for ~ gbetacrt :  a Chinese remainder theorem "
        "for the moduli ` ( M `` i ) ` with ` i ` from 0 to ` N ` , by "
        "induction on ` N ` with ~ gbetacrt2 .  The solution is carried "
        "together with a common multiple ` p ` of the moduli that is "
        "coprime to every modulus coprime to all of them.",
        f"|- ( ( {MF} /\\ N e. NN0 ) -> {PHI('N')} )", P, dv=DVC)



QM = "A. i e. ( 0 ... N ) ( c mod ( M ` i ) ) = ( ( A ` i ) mod ( M ` i ) )"


def gbetacrt():
    P = Pf()
    K = f"( ( {MF} /\\ N e. NN0 ) /\\ {H('N')} )"
    c = Ctx(P, K)
    l = P.app("gbetacrtlem", c.h(MF), c.h("N e. NN0"), f=PHI("N"))
    ex = P("mpd", c.h(H("N")), l)
    K2 = f"( ( ( {K} /\\ p e. NN ) /\\ c e. NN0 ) /\\ {G('N', 'p', 'c')} )"
    g1 = P("simpld", P.hyp(K2, G("N", "p", "c")))
    X = "( c mod ( M ` i ) ) = ( ( A ` i ) mod ( M ` i ) )"
    ri = P("ralimi", P("simpr", f=f"( ( ( M ` i ) || p /\\ {X} ) -> {X} )"),
           f=f"( {G1('N', 'p', 'c')} -> {QM} )")
    s = P("syl", g1, ri)
    s = P("rexlimdva", P("reximdva", P("ex", s)))
    P("mpd", ex, s)
    thm("gbetacrt", "Chinese remainder theorem for finitely many pairwise "
        "coprime moduli ` ( M `` i ) ` with ` i ` from 0 to ` N ` and "
        "integer residues ` ( A `` i ) ` :  there is a nonnegative integer "
        "with these remainders.  Compare ~ crth for two moduli.",
        f"|- ( {K} -> E. c e. NN0 {QM} )", P,
        dv=[f"$d c i j p s t u v w x y {v} $." for v in ("A", "M", "N")])


KN = "( N e. NN0 /\\ F : ( 0 ... N ) --> NN0 )"
FN = "F : ( 0 ... N ) --> NN0"
BND = "( N <_ m /\\ A. i e. ( 0 ... N ) ( F ` i ) <_ m )"


def gbetabnd():
    P = Pf()
    fin = P.a1(KN, "fzfi", f="( 0 ... N ) e. Fin")
    Ki = f"( {KN} /\\ i e. ( 0 ... N ) )"
    ki = Ctx(P, Ki)
    ki.reg("( F ` i )", P("ffvelcdmd", ki.h(FN), ki.h("i e. ( 0 ... N )")))
    ral = P("ralrimiva", ki.rr("( ( F ` i ) + N )"))
    RX = "A. i e. ( 0 ... N ) ( ( F ` i ) + N ) <_ x"
    bx = P.app("fimaxre3", fin, ral, f=f"E. x e. RR {RX}")
    Kx = f"( ( {KN} /\\ x e. RR ) /\\ {RX} )"
    xc = Ctx(P, Kx)
    fl = "( |_ ` x )"
    L = f"( {fl} + 1 )"
    z0 = P.app("0elfz", xc.nn("N"))
    b0 = spec(P, xc.h(RX), [("0", z0)])
    xc.reg("( F ` 0 )", P("ffvelcdmd", xc.h(FN), z0))
    ge0 = xc.tr(P("nn0ge0d", xc.nn("( ( F ` 0 ) + N )")), b0)
    fln = xc.reg(fl, P.app("flge0nn0", xc.rr("x"), ge0))

    def tofl(c, s, T):
        return P("mpbid", s, P.app("flge", c.rr("x"), c.zz(T)))
    n1 = P.app("nn0addge2", xc.rr("N"), xc.nn("( F ` 0 )"))
    nle = xc.tr(xc.tr(n1, tofl(xc, b0, "( ( F ` 0 ) + N )")), xc.lep1(fl))
    Ci = f"( {Kx} /\\ t e. ( 0 ... N ) )"
    ci = Ctx(P, Ci)
    tin = ci.h("t e. ( 0 ... N )")
    ci.reg("( F ` t )", P("ffvelcdmd", ci.h(FN), tin))
    ci.reg(fl, P("adantr", fln, f=f"( {Ci} -> {fl} e. NN0 )"))
    bi = spec(P, ci.h(RX), [("t", tin)])
    f1 = P.app("nn0addge1", ci.rr("( F ` t )"), ci.nn("N"))
    fle = ci.tr(ci.tr(f1, tofl(ci, bi, "( ( F ` t ) + N )")), ci.lep1(fl))
    conj = P("jca", nle, allI(P, fle, "t", "i"))
    e = exi(P, Kx, "m", "NN", L, BND, xc.nnp(L), conj)
    P("mpd", bx, P("rexlimdva", P("ex", e)))
    thm("gbetabnd", "A finite sequence of nonnegative integers indexed "
        "from 0 to ` N ` has a positive upper bound that is also at least "
        "` N ` .  Lemma for ~ gbeta .", f"|- ( {KN} -> E. m e. NN {BND} )",
        P, dv=["$d i m t x F $.", "$d i m t x N $."])


MFF = "( k e. NN0 |-> ( ( ( k + 1 ) x. ( ! ` m ) ) + 1 ) )"
BETA = "A. i e. ( 0 ... N ) ( c mod ( ( ( i + 1 ) x. d ) + 1 ) ) = ( F ` i )"


def gbeta():
    P = Pf()
    c0 = Ctx(P, KN)
    bnd = P.app("gbetabnd", c0.nn("N"), c0.h(FN), f=f"E. m e. NN {BND}")
    Km = f"( ( {KN} /\\ m e. NN ) /\\ {BND} )"
    km = Ctx(P, Km)
    D = "( ! ` m )"
    eqm = P("eqid", f=f"{MFF} = {MFF}")
    Kk = f"( {Km} /\\ k e. NN0 )"
    kk = Ctx(P, Kk)
    mf = P("fmptd", P.app("gbetamodnn", kk.nn("k"), kk.nn(D)), eqm)

    def fv(c, i):
        """Proves ` ( K -> ( Mf ` i ) = B(i, D) ) ` ."""
        return P("fvmptd3", eqm, eqhyp(P, "k", i, B("k", D)), c.nn(i),
                 bnn(c, i, D), f=f"( {c.K} -> ( {MFF} ` {i} ) = {B(i, D)} )")
    # Hypotheses of the Chinese remainder theorem.
    Ki = f"( {Km} /\\ t e. ( 0 ... N ) )"
    ki = Ctx(P, Ki)
    fi = P("ffvelcdmd", ki.h(FN), ki.h("t e. ( 0 ... N )"))
    hz = allI(P, P("nn0zd", fi), "t", "i")
    Kij = f"( ( {Ki} /\\ s e. ( 0 ... N ) ) /\\ t < s )"
    kj = Ctx(P, Kij)
    kj.reg("t", P.app("elfznn0", kj.h("t e. ( 0 ... N )")))
    sin = kj.h("s e. ( 0 ... N )")
    kj.reg("s", P.app("elfznn0", sin))
    sle = kj.tr(P.app("elfzle2", sin), kj.h("N <_ m"))
    kj.reg("m", P("nnnn0d", kj.h("m e. NN")))
    cp = P.app("gbetacop", kj.nn("t"), kj.nn("s"), kj.nn("m"),
               kj.h("t < s"), sle)
    tgt = f"( ( {MFF} ` t ) gcd ( {MFF} ` s ) ) = 1"
    cp = P.rwr(cp, tgt, [fv(kj, "t"), fv(kj, "s")])
    hp = allI(P, allI(P, P("ex", cp), "s", "j"), "t", "i")
    QF = (f"A. i e. ( 0 ... N ) ( c mod ( {MFF} ` i ) ) = "
          f"( ( F ` i ) mod ( {MFF} ` i ) )")
    crt = P.app("gbetacrt", mf, km.nn("N"), hz, hp, f=f"E. c e. NN0 {QF}")
    # Each residue is below its modulus.
    Kq = f"( ( {Km} /\\ c e. NN0 ) /\\ {QF} )"
    Kc = f"( {Kq} /\\ t e. ( 0 ... N ) )"
    kc = Ctx(P, Kc)
    tin = kc.h("t e. ( 0 ... N )")
    kc.reg("t", P.app("elfznn0", tin))
    kc.reg("m", P("nnnn0d", kc.h("m e. NN")))
    Ft = "( F ` t )"
    kc.reg(Ft, P("ffvelcdmd", kc.h(FN), tin))
    b = B("t", D)
    bnn(kc, "t", D)
    fvt = fv(kc, "t")
    Xe = spec(P, kc.h(QF), [("t", tin)])
    e1 = P.cong(Kc, f"( c mod ( {MFF} ` t ) )", [fvt])
    e2 = P.cong(Kc, f"( {Ft} mod ( {MFF} ` t ) )", [fvt])
    e = P("eqtr3d", e1, P("eqtrd", Xe, e2))
    l1 = spec(P, kc.h("A. i e. ( 0 ... N ) ( F ` i ) <_ m"), [("t", tin)])
    uz = P.app("uzid", kc.zz("m"))
    dfac = P.app("dvdsfac", kc.nnp("m"), uz)
    l2 = P("mpd", dfac, P.app("dvdsle", kc.zz("m"), kc.nnp(D)))
    l3 = P.app("lemulge12", kc.rr(D), kc.rr("( t + 1 )"),
               P("nn0ge0d", kc.nn(D)), P("nnge1d", kc.nnp("( t + 1 )")))
    l4 = kc.ltp1(f"( ( t + 1 ) x. {D} )")
    lt = kc.tr(kc.tr(kc.tr(l1, l2), l3), l4)
    md = P.app("modid", kc.rr(Ft), P("nnrpd", kc.nnp(b)),
               P("nn0ge0d", kc.nn(Ft)), lt)
    s = allI(P, P("eqtrd", e, md), "t", "i")
    # Choose ` d ` as the factorial.
    kq = Ctx(P, Kq)
    ed = exi(P, Kq, "d", "NN0", D, BETA, kq.nn(D), s)
    s = P("mpd", crt, P("reximdva", P("ex", ed)))
    P("mpd", bnd, P("rexlimdva", P("ex", s)))
    thm("gbeta", "Goedel's beta function lemma:  every finite sequence "
        "` F ` of nonnegative integers indexed from 0 to ` N ` is given by "
        "the remainders of one number ` c ` modulo "
        "` ( ( ( i + 1 ) x. d ) + 1 ) ` for one number ` d ` .  "
        "Here ` d ` is a factorial, which makes the moduli pairwise "
        "coprime by ~ gbetacop , and ` c ` comes from the Chinese "
        "remainder theorem ~ gbetacrt .", f"|- ( {KN} -> E. c e. NN0 "
        f"E. d e. NN0 {BETA} )", P,
        dv=["$d c d i j k m s t F $.", "$d c d i j k m s t N $."])


gbetamodnn()
gbetamodcl()
gbetamodle()
gbetadivlem()
gbetadiv()
gbetacoplem()
gbetacop()
gbetacrt2()
gbetacrtlem()
gbetacrt()
gbetabnd()
gbeta()
