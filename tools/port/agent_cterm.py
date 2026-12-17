"""Structure of lambda terms, induction on terms, closure and beta.

The module carries a small proof engine on top of ` port.Db ` that
unifies each step as it is added, so that formulas are computed instead of
written out.
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "df-lbeta"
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


# Structure of terms.

def lappcl2():
    C = r"( A e. NN0 /\ B e. NN0 )"
    P = Pf()
    a = P.hyp(C, "A e. NN0")
    b = P.hyp(C, "B e. NN0")
    q = P.app("ncpaircl", a, b)
    P.app("lappcl", a, b, q)
    thm("lappcl2", "An application of two terms is a term.",
        rf"|- ( {C} -> ( A LApp B ) e. NN0 )", P)


def lappf():
    C = r"( x e. NN0 /\ y e. NN0 )"
    P = Pf()
    x = P.hyp(C, "x e. NN0")
    y = P.hyp(C, "y e. NN0")
    q = P.app("ncpaircl", x, y)
    t = P.a1(C, "3nn0")
    m = P("nn0mulcld", t, q)
    o = P.app("peano2nn0", m)
    E = "( ( 3 x. ( x NCPair y ) ) + 1 )"
    g = P("rgen2", o)
    d = P("df-lapp", f=f"LApp = ( x e. NN0 , y e. NN0 |-> {E} )")
    fm = P("fmpo", d, f=f"( A. x e. NN0 A. y e. NN0 {E} e. NN0 <-> "
           "LApp : ( NN0 X. NN0 ) --> NN0 )")
    P("mpbi", g, fm)
    thm("lappf", "The application constructor maps pairs of terms to "
        "terms.", "|- LApp : ( NN0 X. NN0 ) --> NN0", P, ["$d x y $."])


def lapp11():
    C = (r"( ( A e. NN0 /\ B e. NN0 ) /\ ( C e. NN0 /\ D e. NN0 ) )")
    P = Pf()
    a, b, c, d = (P.hyp(C, f"{v} e. NN0") for v in "ABCD")
    ab = P.hyp(C, r"( A e. NN0 /\ B e. NN0 )")
    cd = P.hyp(C, r"( C e. NN0 /\ D e. NN0 )")
    va = P.app("lappval", a, b)
    vc = P.app("lappval", c, d)
    e1 = P.cong(C, "( A LApp B ) = ( C LApp D )", [va, vc])
    x = P.app("ncpaircl", a, b)
    y = P.app("ncpaircl", c, d)
    xc = P("nn0cnd", x)
    yc = P("nn0cnd", y)
    t = P.a1(C, "3cn")
    m1 = P("mulcld", t, xc)
    m2 = P("mulcld", t, yc)
    one = P("1cnd", f=f"( {C} -> 1 e. CC )")
    e2 = P("addcan2d", m1, m2, one)
    ne = P.a1(C, "3ne0")
    e3 = P("mulcand", xc, yc, t, ne)
    e4 = P.app("ncpair11", ab, cd)
    P("bitrd", P("bitrd", P("bitrd", e1, e2), e3), e4)
    thm("lapp11", "The application constructor of lambda terms is "
        "one-to-one.",
        rf"|- ( {C} -> ( ( A LApp B ) = ( C LApp D ) <-> "
        r"( A = C /\ B = D ) ) )", P)


def nemod(P, C, s1, s2, ne):
    """From ` ( C -> ( X mod 3 ) = r ) ` , ` ( C -> ( Y mod 3 ) = s ) ` and
    ` r =/= s ` get ` ( C -> X =/= Y ) ` ."""
    n1 = P("eqnetrd", s1, P.a1(C, ne))
    n2 = P("neeqtrrd", n1, s2)
    X = rd(P.imp(s1)[1][1]["A"][1]["A"])
    Y = rd(P.imp(s2)[1][1]["A"][1]["A"])
    o = P.a1(C, "oveq1", f=f"( {X} = {Y} -> ( {X} mod 3 ) = ( {Y} mod 3 ) )")
    nc = P("necon3d", o)
    return P("mpd", n2, nc)


def lvarneapp():
    C = r"( N e. NN0 /\ A e. NN0 /\ B e. NN0 )"
    P = Pf()
    n, a, b = (P.hyp(C, f"{v} e. NN0") for v in "NAB")
    q = P.app("ncpaircl", a, b)
    m0 = P.app("nn0mod3a", n)
    m1 = P.app("nn0mod3b", q)
    ne = nemod(P, C, m0, m1, "0ne1")
    vn = P.app("lvarval", n)
    va = P.app("lappval", a, b)
    P.rwr(ne, "( LVar ` N ) =/= ( A LApp B )", [vn, va])
    thm("lvarneapp", "A variable term is never an application.",
        rf"|- ( {C} -> ( LVar ` N ) =/= ( A LApp B ) )", P)


def lappneabs():
    C = r"( A e. NN0 /\ B e. NN0 /\ C e. NN0 )"
    P = Pf()
    a, b, c = (P.hyp(C, f"{v} e. NN0") for v in "ABC")
    q = P.app("ncpaircl", a, b)
    m1 = P.app("nn0mod3b", q)
    m2 = P.app("nn0mod3c", c)
    ne = nemod(P, C, m1, m2, "1ne2")
    va = P.app("lappval", a, b)
    vc = P.app("labsval", c)
    P.rwr(ne, "( A LApp B ) =/= ( LAbs ` C )", [va, vc])
    thm("lappneabs", "An application is never an abstraction.",
        rf"|- ( {C} -> ( A LApp B ) =/= ( LAbs ` C ) )", P)


def lapplt(label, X, ge):
    C = r"( A e. NN0 /\ B e. NN0 )"
    P = Pf()
    a = P.hyp(C, "A e. NN0")
    b = P.hyp(C, "B e. NN0")
    x = a if X == "A" else b
    q = P.app("ncpaircl", a, b)
    le = P.app(ge, a, b)
    one = P.a1(C, "1nn")
    lt = P.app("lliftlemlt", q, one)
    t = P("nn0addcld", P("nn0mulcld", P.a1(C, "3nn0"), q), P.a1(C, "1nn0"))
    r = P("lelttrd", P("nn0red", x), P("nn0red", q), P("nn0red", t), le, lt)
    va = P.app("lappval", a, b)
    P.rwr(r, f"{X} < ( A LApp B )", [va])
    which = "function" if X == "A" else "argument"
    thm(label, f"The {which} of an application is smaller than the "
        "application.", rf"|- ( {C} -> {X} < ( A LApp B ) )", P)


lappcl2()
lappf()
lapp11()
lvarneapp()
lappneabs()
lapplt("lapplt1", "A", "ncpairge1")
lapplt("lapplt2", "B", "ncpairge2")


def exi(P, C, var, dom, val, body, vs, bs):
    """From ` ( C -> val e. dom ) ` and ` ( C -> body(val) ) ` get
    ` ( C -> E. var e. dom body ) ` ."""
    C2 = f"( {C} /\\ {var} = {val} )"
    e = P("simpr", f=f"( {C2} -> {var} = {val} )")
    b = P.cong(C2, body, [e])
    return P("rspcedvd", vs, b, bs,
             f=f"( {C} -> E. {var} e. {dom} {body} )")


def ltermcases():
    C = "N e. NN0"
    F = "( |_ ` ( N / 3 ) )"
    G = ("( E. n e. NN0 N = ( LVar ` n ) \\/ E. a e. NN0 E. b e. NN0 "
         "N = ( a LApp b ) \\/ E. a e. NN0 N = ( LAbs ` a ) )")
    P = Pf()
    n = P("id", f=f"( {C} -> {C} )")
    cs = P.app("nn0mod3cases", n)
    imps = []
    for i, rhs in enumerate([f"( 3 x. {F} )", f"( ( 3 x. {F} ) + 1 )",
                             f"( ( 3 x. {F} ) + 2 )"]):
        C1 = f"( {C} /\\ N = {rhs} )"
        e = P("simpr", f=f"( {C1} -> N = {rhs} )")
        n1 = P("simpl", f=f"( {C1} -> {C} )")
        f1 = P.app("nn0fl3cl", n1)
        if i == 0:
            v = P.app("lvarval", f1)
            eq = P("eqtr4d", e, v)
            x = exi(P, C1, "n", "NN0", F, "N = ( LVar ` n )", f1, eq)
            d = P("3mix1d", x, f=f"( {C1} -> {G} )")
        elif i == 1:
            a1 = f"( NC1st ` {F} )"
            b1 = f"( NC2nd ` {F} )"
            c1 = P.app("nc1stcl", f1)
            c2 = P.app("nc2ndcl", f1)
            pr = P.app("ncpair1st2nd", f1)
            lv = P.app("lappval", c1, c2)
            lv2 = P.rw(lv, [pr])
            eq = P("eqtr4d", e, lv2)
            x = exi(P, C1, "b", "NN0", b1, f"N = ( {a1} LApp b )", c2, eq)
            y = exi(P, C1, "a", "NN0", a1, "E. b e. NN0 N = ( a LApp b )",
                    c1, x)
            d = P("3mix2d", y, f=f"( {C1} -> {G} )")
        else:
            v = P.app("labsval", f1)
            eq = P("eqtr4d", e, v)
            x = exi(P, C1, "a", "NN0", F, "N = ( LAbs ` a )", f1, eq)
            d = P("3mix3d", x, f=f"( {C1} -> {G} )")
        imps.append(P("ex", d))
    j = P("3jaod", *imps)
    P("mpd", cs, j)
    thm("ltermcases", "Every term is a variable, an application or an "
        "abstraction.", f"|- ( {C} -> {G} )", P, ["$d a b n N $."])


ltermcases()


def infzo(P, ha, hx, lt):
    """From ` A e. NN0 ` , ` X e. NN0 ` and ` A < X ` get
    ` A e. ( 0 ..^ X ) ` under the common context."""
    j = P("3jca", ha, P("nn0zd", hx), lt)
    A = rd(P.imp(ha)[1][1]["A"])
    X = rd(P.imp(hx)[1][1]["A"])
    e = P("elfzo0z", f=f"( {A} e. ( 0 ..^ {X} ) <-> ( {A} e. NN0 /\\ "
          f"{X} e. ZZ /\\ {A} < {X} ) )")
    return P("sylibr", j, e)


ITH = [
    ("1", "|- ( x = ( LVar ` n ) -> ( ph <-> ps ) )"),
    ("2", "|- ( x = a -> ( ph <-> ch ) )"),
    ("3", "|- ( x = b -> ( ph <-> th ) )"),
    ("4", "|- ( x = ( a LApp b ) -> ( ph <-> ta ) )"),
    ("5", "|- ( x = ( LAbs ` a ) -> ( ph <-> et ) )"),
    ("6", "|- ( x = T -> ( ph <-> ze ) )"),
    ("7", "|- ( n e. NN0 -> ps )"),
    ("8", "|- ( ( a e. NN0 /\\ b e. NN0 ) -> ( ( ch /\\ th ) -> ta ) )"),
    ("9", "|- ( a e. NN0 -> ( ch -> et ) )"),
]


def ltermind():
    P = Pf(ITH)
    S = "( 0 ..^ x )"
    H = f"A. m e. {S} [. m / x ]. ph"
    C = f"( x e. NN0 /\\ {H} )"
    hx0 = P.hyp(C, "x e. NN0")
    cs = P.app("ltermcases", hx0, f="( E. n e. NN0 x = ( LVar ` n ) \\/ "
               "E. a e. NN0 E. b e. NN0 x = ( a LApp b ) \\/ "
               "E. a e. NN0 x = ( LAbs ` a ) )")

    def inst(C2, v, hv, hx, lt, sh):
        """Gets the property at the smaller term ` v ` ."""
        hH = P.hyp(C2, H)
        i = infzo(P, hv, hx, lt)
        dq = P("dfsbcq", f=f"( m = {v} -> ( [. m / x ]. ph <-> "
               f"[. {v} / x ]. ph ) )")
        rc = P("rspcv", dq, f=f"( {v} e. {S} -> ( {H} -> "
               f"[. {v} / x ]. ph ) )")
        r = P("mpd", hH, P("syl", i, rc))
        sb = P("sbcie", P("vex", f=f"{v} e. _V"), sh)
        return P("sylib", r, sb)

    # Variables.
    C1 = f"( {C} /\\ n e. NN0 )"
    v1 = P("com12", P("biimprd", "1"))
    v2 = P("syl", "7", v1)
    v3 = P("adantl", v2, f=f"( {C1} -> ( x = ( LVar ` n ) -> ph ) )")
    var = P("rexlimdva", v3)
    # Applications.
    C1 = f"( {C} /\\ a e. NN0 )"
    C1b = f"( {C1} /\\ b e. NN0 )"
    C2 = f"( {C1b} /\\ x = ( a LApp b ) )"
    ha = P.hyp(C2, "a e. NN0")
    hb = P.hyp(C2, "b e. NN0")
    hx = P.hyp(C2, "x e. NN0")
    he = P.hyp(C2, "x = ( a LApp b )")
    l1 = P("breqtrrd", P.app("lapplt1", ha, hb), he)
    l2 = P("breqtrrd", P.app("lapplt2", ha, hb), he)
    c = inst(C2, "a", ha, hx, l1, "2")
    t = inst(C2, "b", hb, hx, l2, "3")
    ta = P("mpd", P("jca", c, t), P("syl", P("jca", ha, hb), "8"))
    p = P("mpbird", ta, P("syl", he, "4"))
    app = P("rexlimdva", P("rexlimdva", P("ex", p)))
    # Abstractions.
    C2 = f"( {C1} /\\ x = ( LAbs ` a ) )"
    ha = P.hyp(C2, "a e. NN0")
    hx = P.hyp(C2, "x e. NN0")
    he = P.hyp(C2, "x = ( LAbs ` a )")
    l1 = P("breqtrrd", P.app("labsgt", ha), he)
    c = inst(C2, "a", ha, hx, l1, "2")
    e = P("mpd", c, P("syl", ha, "9"))
    p = P("mpbird", e, P("syl", he, "5"))
    ab = P("rexlimdva", P("ex", p))
    st = P("mpd", cs, P("3jaod", var, app, ab))
    al = P("nn0frecsinds", P("ex", st))
    r = P("rspcv", "6", f="( T e. NN0 -> ( A. x e. NN0 ph -> ze ) )")
    P("mpi", al, r)
    thm("ltermind", "Structural induction on lambda terms:  a property "
        "that holds for every variable, holds for an application when it "
        "holds for both parts and holds for an abstraction when it holds "
        "for the body, holds for every term.  The bounds ~ lapplt1 , "
        "~ lapplt2 and ~ labsgt make it an instance of strong induction "
        "~ nn0frecsinds .  Compare ~ nn0ind .",
        "|- ( T e. NN0 -> ze )", P, hyps=ITH,
        dv=["$d a b m n x $.", "$d a b m n ph $.", "$d m T $.",
            "$d x T $.", "$d x ps $.", "$d x ch $.", "$d x th $.",
            "$d x ta $.", "$d x et $.", "$d x ze $."])


ltermind()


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


def lliftcl():
    P = Pf()
    Q = "( ( LLift ` x ) ` c ) e. NN0"
    phi = f"A. c e. NN0 {Q}"
    # Variables.
    K = "( n e. NN0 /\\ c e. NN0 )"
    hn = P.hyp(K, "n e. NN0")
    hc = P.hyp(K, "c e. NN0")
    i = P("ifcld", hn, P.app("peano2nn0", hn),
          f=f"( {K} -> if ( n < c , n , ( n + 1 ) ) e. NN0 )")
    cl = P.app("lvarcl", i)
    e = P.app("lliftvar", hn, hc)
    s = P.rwr(cl, subst(Q, "x", "( LVar ` n )"), [e])
    var = P("ralrimiva", s)
    # Applications.
    ch, th = subst(phi, "x", "a"), subst(phi, "x", "b")
    K = f"( ( a e. NN0 /\\ b e. NN0 ) /\\ ( {ch} /\\ {th} ) )"
    K2 = f"( {K} /\\ d e. NN0 )"
    hd = P.hyp(K2, "d e. NN0")
    ha = P.hyp(K2, "a e. NN0")
    hb = P.hyp(K2, "b e. NN0")
    ra = spec(P, P.hyp(K2, ch), [("d", hd)])
    rb = spec(P, P.hyp(K2, th), [("d", hd)])
    cl = P.app("lappcl2", ra, rb)
    e = P.app("lliftapp", ha, hb, hd)
    s = P.rwr(cl, subst(subst(Q, "x", "( a LApp b )"), "c", "d"), [e])
    app = P("ex", renam(P, P("ralrimiva", s), ["d"], ["c"]))
    # Abstractions.
    K = f"( a e. NN0 /\\ {ch} )"
    K2 = f"( {K} /\\ d e. NN0 )"
    hd = P.hyp(K2, "d e. NN0")
    ha = P.hyp(K2, "a e. NN0")
    ra = spec(P, P.hyp(K2, ch), [("( d + 1 )", P.app("peano2nn0", hd))])
    cl = P.app("labscl", ra)
    e = P.app("lliftabs", ha, hd)
    s = P.rwr(cl, subst(subst(Q, "x", "( LAbs ` a )"), "c", "d"), [e])
    ab = P("ex", renam(P, P("ralrimiva", s), ["d"], ["c"]))
    ind = tind(P, phi, "T", var, app, ab)
    K = "( T e. NN0 /\\ C e. NN0 )"
    r = P("syl", P.hyp(K, "T e. NN0"), ind)
    spec(P, r, [("C", P.hyp(K, "C e. NN0"))])
    thm("lliftcl", "Lifting a term gives a term.  Proved by induction on "
        "the term with ~ ltermind .",
        f"|- ( {K} -> ( ( LLift ` T ) ` C ) e. NN0 )", P,
        dv=["$d a b c d n x $.", "$d a b c d n x T $.",
            "$d a b c d n x C $."])


def appeq(label, F, lem, args):
    """The application equation of ` LLift ` or ` LSub ` ."""
    if F == "LLift":
        K = "( A e. NN0 /\\ B e. NN0 /\\ C e. NN0 )"
    else:
        K = "( ( A e. NN0 /\\ B e. NN0 ) /\\ ( K e. NN0 /\\ U e. NN0 ) )"
    P = Pf()
    a = P.hyp(K, "A e. NN0")
    b = P.hyp(K, "B e. NN0")
    ex = [P.hyp(K, f"{v} e. NN0") for v in args]
    q = P.app("ncpaircl", a, b)
    c1 = P.app("nc1stcl", q)
    c2 = P.app("nc2ndcl", q)
    l1 = P.app("nc1stle", q)
    l2 = P.app("nc2ndle", q)
    e = P.app(lem, q, *ex, c1, c2, l1, l2)
    v = P.app("lappval", a, b)
    p1 = P("eqcomd", P.app("nc1stpair", a, b))
    p2 = P("eqcomd", P.app("nc2ndpair", a, b))
    if F == "LLift":
        def f(t):
            return f"( ( LLift ` {t} ) ` C )"
    else:
        def f(t):
            return f"( K ( LSub ` {t} ) U )"
    tgt = f"{f('( A LApp B )')} = ( {f('A')} LApp {f('B')} )"
    P.rwr(e, tgt, [v, p1, p2])
    what = "Lifting" if F == "LLift" else "Substitution in"
    thm(label, f"{what} an application of two terms works on both "
        "parts.", f"|- ( {K} -> {tgt} )", P)


appeq("lliftapp", "LLift", "lliftapplem", "C")
appeq("lsubapp", "LSub", "lsubapplem", "KU")
lliftcl()


def lsubvarcl(P, K0, hn, hk, hu):
    """Proves the value of ~ lsubvar is a term under ` K0 ` ."""
    n, k, u = (rd(P.imp(h)[1][1]["A"]) for h in (hn, hk, hu))
    inner = f"if ( {n} = {k} , {u} , ( LVar ` ( {n} - 1 ) ) )"
    K1 = f"( {K0} /\\ {n} < {k} )"
    c1 = P.app("lvarcl", P.hyp(K1, f"{n} e. NN0"))
    K1 = f"( {K0} /\\ -. {n} < {k} )"
    K2 = f"( {K1} /\\ {n} = {k} )"
    c2 = P.hyp(K2, f"{u} e. NN0")
    K2 = f"( {K1} /\\ -. {n} = {k} )"
    h2n = P.hyp(K2, f"{n} e. NN0")
    h2k = P.hyp(K2, f"{k} e. NN0")
    nr, kr = P("nn0red", h2n), P("nn0red", h2k)
    le = P("nltled", kr, nr, P.hyp(K2, f"-. {n} < {k}"))
    ne = P("neqned", P.hyp(K2, f"-. {n} = {k}"))
    lt = P("mpbird", P("jca", le, ne), P("ltlend", kr, nr))
    z = P("lelttrd", P("0red", f=f"( {K2} -> 0 e. RR )"), kr, nr,
          P("nn0ge0d", h2k), lt)
    nn = P("sylibr", P("jca", h2n, z), P("elnnnn0b", f=f"( {n} e. NN <-> "
                                          f"( {n} e. NN0 /\\ 0 < {n} ) )"))
    c3 = P.app("lvarcl", P.app("nnm1nn0", nn))
    i2 = P("ifclda", c2, c3)
    return P("ifclda", c1, i2)


def lsubcl():
    P = Pf()
    Q = "( k ( LSub ` x ) u ) e. NN0"
    phi = f"A. k e. NN0 A. u e. NN0 {Q}"
    # Variables.
    K = "( n e. NN0 /\\ ( k e. NN0 /\\ u e. NN0 ) )"
    hn = P.hyp(K, "n e. NN0")
    hk = P.hyp(K, "k e. NN0")
    hu = P.hyp(K, "u e. NN0")
    cl = lsubvarcl(P, K, hn, hk, hu)
    e = P.app("lsubvar", hn, hk, hu)
    s = P.rwr(cl, subst(Q, "x", "( LVar ` n )"), [e])
    var = P("ralrimivva", s)
    QI = subst(subst(Q, "k", "i"), "u", "j")
    # Applications.
    ch, th = subst(phi, "x", "a"), subst(phi, "x", "b")
    K = f"( ( a e. NN0 /\\ b e. NN0 ) /\\ ( {ch} /\\ {th} ) )"
    K2 = f"( {K} /\\ ( i e. NN0 /\\ j e. NN0 ) )"
    hi = P.hyp(K2, "i e. NN0")
    hj = P.hyp(K2, "j e. NN0")
    ha = P.hyp(K2, "a e. NN0")
    hb = P.hyp(K2, "b e. NN0")
    ra = spec(P, P.hyp(K2, ch), [("i", hi), ("j", hj)])
    rb = spec(P, P.hyp(K2, th), [("i", hi), ("j", hj)])
    cl = P.app("lappcl2", ra, rb)
    e = P.app("lsubapp", ha, hb, hi, hj)
    s = P.rwr(cl, subst(QI, "x", "( a LApp b )"), [e])
    app = P("ex", renam(P, P("ralrimivva", s), ["i", "j"], ["k", "u"]))
    # Abstractions.
    K = f"( a e. NN0 /\\ {ch} )"
    K2 = f"( {K} /\\ ( i e. NN0 /\\ j e. NN0 ) )"
    hi = P.hyp(K2, "i e. NN0")
    hj = P.hyp(K2, "j e. NN0")
    ha = P.hyp(K2, "a e. NN0")
    L = P.app("lliftcl", hj, P.a1(K2, "0nn0"))
    ra = spec(P, P.hyp(K2, ch), [("( i + 1 )", P.app("peano2nn0", hi)),
                                 ("( ( LLift ` j ) ` 0 )", L)])
    cl = P.app("labscl", ra)
    e = P.app("lsubabs", ha, hi, hj)
    s = P.rwr(cl, subst(QI, "x", "( LAbs ` a )"), [e])
    ab = P("ex", renam(P, P("ralrimivva", s), ["i", "j"], ["k", "u"]))
    ind = tind(P, phi, "T", var, app, ab)
    K = "( T e. NN0 /\\ K e. NN0 /\\ U e. NN0 )"
    r = P("syl", P.hyp(K, "T e. NN0"), ind)
    spec(P, r, [("K", P.hyp(K, "K e. NN0")), ("U", P.hyp(K, "U e. NN0"))])
    thm("lsubcl", "Substituting a term into a term gives a term.  Proved "
        "by induction on the term with ~ ltermind .",
        f"|- ( {K} -> ( K ( LSub ` T ) U ) e. NN0 )", P,
        dv=["$d a b i j k n u x $.", "$d a b i j k n u x T $.",
            "$d a b i j k n u x K $.", "$d a b i j k n u x U $."])


lsubcl()


# Beta reduction is a relation on terms.

XP = "( NN0 X. NN0 )"


def brx(P, s1, s2):
    """From ` ( C -> A e. NN0 ) ` and ` ( C -> B e. NN0 ) ` get
    ` ( C -> A ( NN0 X. NN0 ) B ) ` ."""
    A = rd(P.imp(s1)[1][1]["A"])
    B = rd(P.imp(s2)[1][1]["A"])
    b = P("brxp", f=f"( {A} {XP} {B} <-> ( {A} e. NN0 /\\ {B} e. NN0 ) )")
    return P("sylibr", P("jca", s1, s2), b)


def lbetass():
    def body(r):
        return (f"( ( ( LAbs ` x ) LApp y ) {r} ( 0 ( LSub ` x ) y ) /\\ "
                f"( x {r} y -> ( LAbs ` x ) {r} ( LAbs ` y ) ) /\\ "
                f"( x {r} y -> A. z e. NN0 ( ( x LApp z ) {r} ( y LApp z ) "
                f"/\\ ( z LApp x ) {r} ( z LApp y ) ) ) )")

    def cond(r):
        return f"A. x e. NN0 A. y e. NN0 {body(r)}"
    P = Pf()
    K = "( x e. NN0 /\\ y e. NN0 )"
    hx = P.hyp(K, "x e. NN0")
    hy = P.hyp(K, "y e. NN0")
    ax = P.app("labscl", hx)
    ay = P.app("labscl", hy)
    c1 = brx(P, P.app("lappcl2", ax, hy),
             P.app("lsubcl", hx, P.a1(K, "0nn0"), hy))
    c2 = P("a1d", brx(P, ax, ay), f=f"( {K} -> ( x {XP} y -> "
           f"( LAbs ` x ) {XP} ( LAbs ` y ) ) )")
    K3 = f"( {K} /\\ z e. NN0 )"
    hx3 = P.hyp(K3, "x e. NN0")
    hy3 = P.hyp(K3, "y e. NN0")
    hz3 = P.hyp(K3, "z e. NN0")
    d1 = brx(P, P.app("lappcl2", hx3, hz3), P.app("lappcl2", hy3, hz3))
    d2 = brx(P, P.app("lappcl2", hz3, hx3), P.app("lappcl2", hz3, hy3))
    al = P("ralrimiva", P("jca", d1, d2))
    c3 = P("a1d", al, f=f"( {K} -> ( x {XP} y -> {P.cons(al)} ) )")
    g = P("rgen2", P("3jca", c1, c2, c3))
    ex = P("xpex", P("nn0ex"), P("nn0ex"))
    h = P.cong(f"r = {XP}", cond("r"), [P("id", f=f"( r = {XP} -> "
                                              f"r = {XP} )")])
    el = P("elab", ex, h)
    m = P("mpbir", g, el)
    ab = f"{{ r | {cond('r')} }}"
    i = P("ax-mp", m, P("intss1", f=f"( {XP} e. {ab} -> |^| {ab} C_ {XP} )"))
    d = P("df-lbeta", f=f"LBeta = |^| {ab}")
    P("eqsstri", d, i)
    thm("lbetass", "One step beta reduction relates terms only:  the "
        "relation ` ( NN0 X. NN0 ) ` satisfies the closure condition of "
        "~ df-lbeta , so it contains ` LBeta ` .", f"|- LBeta C_ {XP}", P,
        dv=["$d r x y z $."], infra=False)


def lbetarest():
    P = Pf()
    ls = P("lbetass")
    r = P("relss", f=f"( LBeta C_ {XP} -> ( Rel {XP} -> Rel LBeta ) )")
    P("mp2", ls, P("relxp", f=f"Rel {XP}"), r)
    thm("lbetarel", "One step beta reduction is a relation.",
        "|- Rel LBeta", P, infra=False)
    P = Pf()
    P("ssexi", P("xpex", P("nn0ex"), P("nn0ex")), P("lbetass"))
    thm("lbetaex", "One step beta reduction is a set.",
        "|- LBeta e. _V", P, infra=False)
    for i, (lab, which) in enumerate((("lbetacl1", "A"),
                                      ("lbetacl2", "B"))):
        P = Pf()
        s = P("ssbri", P("lbetass"), f=f"( A LBeta B -> A {XP} B )")
        b = P("sylib", s, P("brxp", f=f"( A {XP} B <-> ( A e. NN0 /\\ "
                            "B e. NN0 ) )"))
        P("simprd" if i else "simpld", b)
        side = "left" if i == 0 else "right"
        thm(lab, f"The {side} side of a beta reduction step is a term.",
            f"|- ( A LBeta B -> {which} e. NN0 )", P, infra=False)


lbetass()
lbetarest()


# Variable cases of the substitution lemmas.

def var(n):
    return f"( LVar ` {n} )"


def LL(t, c):
    return f"( ( LLift ` {t} ) ` {c} )"


def LS(k, t, u):
    return f"( {k} ( LSub ` {t} ) {u} )"


def vlt(c, n, k, s):
    return c.P.app("lliftvarlt", c.nn(n), c.nn(k), s)


def vge(c, n, k, s):
    return c.P.app("lliftvarge", c.nn(n), c.nn(k), s)


def svlt(c, n, k, u, s):
    return c.P.app("lsubvarlt", c.nn(n), c.nn(k), c.nn(u), s)


def svgt(c, n, k, u, s):
    return c.P.app("lsubvargt", c.nn(n), c.nn(k), c.nn(u), s)


def sveq(c, k, u):
    return c.P.app("lsubvareq", c.nn(k), c.nn(u))


def pncan(c, n):
    return c.P.app("pncan1", c.cc(n))


def npcan(c, n):
    return c.P.app("npcan1", c.cc(n))


def gtfrom(c, n, k):
    """From ` -. N < K ` and ` -. N = K ` in the context get ` K < N ` ."""
    le = c.nlt(c.h(f"-. {n} < {k}"))
    ne = c.P("neqned", c.h(f"-. {n} = {k}"))
    return c.P("mpbird", c.P("jca", le, ne),
               c.P("ltlend", c.re(k), c.re(n)))


def lliftvarlg(label, ge):
    K = ("( N e. NN0 /\\ C e. NN0 /\\ "
         f"{'C <_ N' if ge else 'N < C'} )")
    P = Pf()
    c = Ctx(P, K)
    lv = P.app("lliftvar", c.nn("N"), c.nn("C"))
    IF = "if ( N < C , N , ( N + 1 ) )"
    if ge:
        it = P("iffalsed", c.lenot(c.h("C <_ N")),
               f=f"( {K} -> {IF} = ( N + 1 ) )")
        res = var("( N + 1 )")
        txt = ("Lifting a variable whose index is at least the cutoff raises "
               "the index by one.")
    else:
        it = P("iftrued", c.h("N < C"), f=f"( {K} -> {IF} = N )")
        res = var("N")
        txt = ("Lifting a variable whose index is below the cutoff leaves "
               "it unchanged.")
    P.rw(lv, [it])
    thm(label, txt, f"|- ( {K} -> {LL(var('N'), 'C')} = {res} )", P)


def lsubliftvar():
    K = "( N e. NN0 /\\ K e. NN0 /\\ U e. NN0 )"
    lhs = LS("K", LL(var("N"), "K"), "U")
    P = Pf()

    def fa(c):
        lt = c.h("N < K")
        return c.calc(lhs, [vlt(c, "N", "K", lt),
                            svlt(c, "N", "K", "U", lt)])

    def fb(c):
        le = c.nlt(c.h("-. N < K"))
        lt = P("mpbid", le, P.app("nn0leltp1", c.nn("K"), c.nn("N")))
        return c.calc(lhs, [vge(c, "N", "K", le),
                            svgt(c, "( N + 1 )", "K", "U", lt),
                            pncan(c, "N")])
    Ctx(P, K).split("N < K", fa, fb)
    thm("lsubliftvar", "Substituting into a variable lifted at the same "
        "index gives the variable back.  Variable case of ~ lsublift .",
        f"|- ( {K} -> {lhs} = {var('N')} )", P)


def lliftliftvar():
    K = "( ( N e. NN0 /\\ I e. NN0 /\\ K e. NN0 ) /\\ I <_ K )"
    lhs = LL(LL(var("N"), "I"), "( K + 1 )")
    rhs = LL(LL(var("N"), "K"), "I")
    P = Pf()

    def a1(c):
        li, lk = c.h("N < I"), c.h("N < K")
        lk1 = c.tr(lk, c.ltp1("K"))
        return c.same(lhs, [vlt(c, "N", "I", li),
                            vlt(c, "N", "( K + 1 )", lk1)],
                      rhs, [vlt(c, "N", "K", lk), vlt(c, "N", "I", li)])

    def a2(c):
        gi = c.nlt(c.h("-. N < I"))
        lk = c.h("N < K")
        return c.same(lhs, [vge(c, "N", "I", gi),
                            vlt(c, "( N + 1 )", "( K + 1 )", c.add1(lk))],
                      rhs, [vlt(c, "N", "K", lk), vge(c, "N", "I", gi)])

    def b(c):
        gk = c.nlt(c.h("-. N < K"))
        gi = c.tr(c.h("I <_ K"), gk)
        gi1 = c.tr(gi, c.lep1("N"))
        return c.same(lhs, [vge(c, "N", "I", gi),
                            vge(c, "( N + 1 )", "( K + 1 )", c.add1(gk))],
                      rhs, [vge(c, "N", "K", gk),
                            vge(c, "( N + 1 )", "I", gi1)])
    Ctx(P, K).split("N < K", lambda c: c.split("N < I", a1, a2), b)
    thm("lliftliftvar", "Two liftings of a variable commute.  Variable "
        "case of ~ lliftlift .", f"|- ( {K} -> {lhs} = {rhs} )", P)


lliftvarlg("lliftvarlt", False)
lliftvarlg("lliftvarge", True)
lsubliftvar()
lliftliftvar()


def lliftsubvar():
    K = ("( ( ( N e. NN0 /\\ S e. NN0 ) /\\ ( I e. NN0 /\\ J e. NN0 ) ) "
         "/\\ J <_ I )")
    LSI = LL("S", "I")
    lhs = LL(LS("J", var("N"), "S"), "I")
    rhs = LS("J", LL(var("N"), "( I + 1 )"), LSI)
    P = Pf()

    def prep(c):
        c.reg(LSI, P.app("lliftcl", c.nn("S"), c.nn("I")))

    def a(c):
        prep(c)
        lt = c.h("N < J")
        li = c.tr(lt, c.h("J <_ I"))
        li1 = c.tr(li, c.ltp1("I"))
        return c.same(lhs, [svlt(c, "N", "J", "S", lt),
                            vlt(c, "N", "I", li)],
                      rhs, [vlt(c, "N", "( I + 1 )", li1),
                            svlt(c, "N", "J", LSI, lt)])

    def b1(c):
        prep(c)
        eq = c.h("N = J")
        lj = c.tr(c.h("J <_ I"), c.ltp1("I"))
        return c.same(lhs, [eq, sveq(c, "J", "S")],
                      rhs, [eq, vlt(c, "J", "( I + 1 )", lj),
                            sveq(c, "J", LSI)])

    def b2(c):
        def x(d):
            prep(d)
            g = gt2(d)
            d.pred("N", g)
            lt = d.h("N < ( I + 1 )")
            lm = P("mpbird", lt, P("ltsubaddd", d.re("N"), d.re("1"),
                                   d.re("I")))
            return d.same(lhs, [svgt(d, "N", "J", "S", g),
                                vlt(d, "( N - 1 )", "I", lm)],
                          rhs, [vlt(d, "N", "( I + 1 )", lt),
                                svgt(d, "N", "J", LSI, g)])

        def y(d):
            prep(d)
            g = gt2(d)
            d.pred("N", g)
            ge = d.nlt(d.h("-. N < ( I + 1 )"))
            il = P("mpbird", ge, P.app("nn0ltp1le", d.nn("I"), d.nn("N")))
            im = P("mpbid", il, P.app("nn0ltlem1", d.nn("I"), d.nn("N")))
            g1 = d.tr(g, d.ltp1("N"))
            return d.same(lhs, [svgt(d, "N", "J", "S", g),
                                vge(d, "( N - 1 )", "I", im),
                                npcan(d, "N")],
                          rhs, [vge(d, "N", "( I + 1 )", ge),
                                svgt(d, "( N + 1 )", "J", LSI, g1),
                                pncan(d, "N")])

        def gt2(d):
            return gtfrom(d, "N", "J")
        return c.split("N < ( I + 1 )", x, y)
    Ctx(P, K).split("N < J", a,
                    lambda c: c.split("N = J", b1, b2))
    thm("lliftsubvar", "Lifting after substituting into a variable, for "
        "a cutoff at least the substituted index.  Variable case of "
        "~ lliftsub .", f"|- ( {K} -> {lhs} = {rhs} )", P)


def lliftsubltvar():
    K = ("( ( ( N e. NN0 /\\ S e. NN0 ) /\\ ( I e. NN0 /\\ J e. NN0 ) ) "
         "/\\ I <_ J )")
    LSI = LL("S", "I")
    lhs = LL(LS("J", var("N"), "S"), "I")
    rhs = LS("( J + 1 )", LL(var("N"), "I"), LSI)
    P = Pf()

    def prep(c):
        c.reg(LSI, P.app("lliftcl", c.nn("S"), c.nn("I")))

    def a1(c):
        prep(c)
        lt, li = c.h("N < J"), c.h("N < I")
        lj1 = c.tr(lt, c.ltp1("J"))
        return c.same(lhs, [svlt(c, "N", "J", "S", lt),
                            vlt(c, "N", "I", li)],
                      rhs, [vlt(c, "N", "I", li),
                            svlt(c, "N", "( J + 1 )", LSI, lj1)])

    def a2(c):
        prep(c)
        lt = c.h("N < J")
        gi = c.nlt(c.h("-. N < I"))
        return c.same(lhs, [svlt(c, "N", "J", "S", lt),
                            vge(c, "N", "I", gi)],
                      rhs, [vge(c, "N", "I", gi),
                            svlt(c, "( N + 1 )", "( J + 1 )", LSI,
                                 c.add1(lt))])

    def b1(c):
        prep(c)
        eq = c.h("N = J")
        return c.same(lhs, [eq, sveq(c, "J", "S")],
                      rhs, [eq, vge(c, "J", "I", c.h("I <_ J")),
                            sveq(c, "( J + 1 )", LSI)])

    def b2(c):
        prep(c)
        gt = gtfrom(c, "N", "J")
        c.pred("N", gt)
        jm = P("mpbid", gt, P.app("nn0ltlem1", c.nn("J"), c.nn("N")))
        im = c.tr(c.h("I <_ J"), jm)
        gi = c.tr(c.h("I <_ J"), c.ltle(gt))
        return c.same(lhs, [svgt(c, "N", "J", "S", gt),
                            vge(c, "( N - 1 )", "I", im), npcan(c, "N")],
                      rhs, [vge(c, "N", "I", gi),
                            svgt(c, "( N + 1 )", "( J + 1 )", LSI,
                                 c.add1(gt)),
                            pncan(c, "N")])
    Ctx(P, K).split("N < J", lambda c: c.split("N < I", a1, a2),
                    lambda c: c.split("N = J", b1, b2))
    thm("lliftsubltvar", "Lifting after substituting into a variable, for "
        "a cutoff at most the substituted index.  Variable case of "
        "~ lliftsublt .", f"|- ( {K} -> {lhs} = {rhs} )", P)


lliftsubvar()
lliftsubltvar()


# Induction for the substitution lemmas.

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


def lsublift():
    P = Pf()
    I = Ind(f"{LS('k', LL('x', 'k'), 'u')} = x", None, ["k", "u"],
            ["i", "j"])

    def var(c):
        return P.app("lsubliftvar", c.nn("n"), c.nn("k"), c.nn("u"))

    def app(c, ih):
        lhs = LS("i", LL("( a LApp b )", "i"), "j")
        return c.calc(lhs, [
            P.app("lliftapp", c.nn("a"), c.nn("b"), c.nn("i")),
            P.app("lsubapp", c.nn(LL("a", "i")), c.nn(LL("b", "i")),
                  c.nn("i"), c.nn("j")),
            [ih("a", ["i", "j"]), ih("b", ["i", "j"])]])

    def abs_(c, ih):
        lhs = LS("i", LL("( LAbs ` a )", "i"), "j")
        return c.calc(lhs, [
            P.app("lliftabs", c.nn("a"), c.nn("i")),
            P.app("lsubabs", c.nn(LL("a", "( i + 1 )")), c.nn("i"),
                  c.nn("j")),
            ih("a", ["( i + 1 )", LL("j", "0")])])
    I.run(P, "T", var, app, abs_)
    K = "( T e. NN0 /\\ K e. NN0 /\\ U e. NN0 )"
    I.final(P, K, "T", ["K", "U"])
    thm("lsublift", "Substituting into a term lifted at the same index "
        "gives the term back.  This is the theorem subst__lift of Nipkow's "
        "Isabelle theory Lambda.  Proved by induction with ~ ltermind .",
        f"|- ( {K} -> {LS('K', LL('T', 'K'), 'U')} = T )", P,
        dv=["$d a b i j k n u x $.", "$d a b i j k n u x T $.",
            "$d a b i j k n u x K $.", "$d a b i j k n u x U $."])


lsublift()


def lliftlift():
    P = Pf()
    I = Ind(f"{LL(LL('x', 'i'), '( k + 1 )')} = {LL(LL('x', 'k'), 'i')}",
            "i <_ k", ["i", "k"], ["p", "q"])

    def var(c):
        return P.app("lliftliftvar", c.nn("n"), c.nn("i"), c.nn("k"),
                     c.h("i <_ k"))

    def ap(c, A, B, C):
        return P.app("lliftapp", c.nn(A), c.nn(B), c.nn(C))

    def app(c, ih):
        h = c.h("p <_ q")
        q1 = "( q + 1 )"
        return c.same(
            LL(LL("( a LApp b )", "p"), q1),
            [ap(c, "a", "b", "p"), ap(c, LL("a", "p"), LL("b", "p"), q1),
             [ih("a", ["p", "q"], h), ih("b", ["p", "q"], h)]],
            LL(LL("( a LApp b )", "q"), "p"),
            [ap(c, "a", "b", "q"), ap(c, LL("a", "q"), LL("b", "q"), "p")])

    def abs_(c, ih):
        h = c.add1(c.h("p <_ q"))
        p1, q1 = "( p + 1 )", "( q + 1 )"
        return c.same(
            LL(LL("( LAbs ` a )", "p"), q1),
            [P.app("lliftabs", c.nn("a"), c.nn("p")),
             P.app("lliftabs", c.nn(LL("a", p1)), c.nn(q1)),
             ih("a", [p1, q1], h)],
            LL(LL("( LAbs ` a )", "q"), "p"),
            [P.app("lliftabs", c.nn("a"), c.nn("q")),
             P.app("lliftabs", c.nn(LL("a", q1)), c.nn("p"))])
    I.run(P, "T", var, app, abs_)
    K = "( ( T e. NN0 /\\ I e. NN0 /\\ K e. NN0 ) /\\ I <_ K )"
    I.final(P, K, "T", ["I", "K"], lambda c: c.h("I <_ K"))
    thm("lliftlift", "Two liftings commute:  lifting at ` I ` and then at "
        "` ( K + 1 ) ` is lifting at ` K ` and then at ` I ` , when ` I ` "
        "is at most ` K ` .  This is the theorem lift__lift of Nipkow's "
        "Isabelle theory Lambda.  Proved by induction with ~ ltermind .",
        f"|- ( {K} -> {LL(LL('T', 'I'), '( K + 1 )')} = "
        f"{LL(LL('T', 'K'), 'I')} )", P,
        dv=["$d a b i k n p q x $.", "$d a b i k n p q x T $.",
            "$d a b i k n p q x I $.", "$d a b i k n p q x K $."])


lliftlift()


def lliftsubs(label, lt):
    """lift_subst ( ` lt ` false) and lift_subst_lt ( ` lt ` true)."""
    P = Pf()
    if lt:
        E = (f"{LL(LS('j', 'x', 's'), 'i')} = "
             f"{LS('( j + 1 )', LL('x', 'i'), LL('s', 'i'))}")
        H = "i <_ j"
    else:
        E = (f"{LL(LS('j', 'x', 's'), 'i')} = "
             f"{LS('j', LL('x', '( i + 1 )'), LL('s', 'i'))}")
        H = "j <_ i"
    I = Ind(E, H, ["s", "i", "j"], ["r", "p", "q"])

    def var(c):
        return P.app("lliftsubltvar" if lt else "lliftsubvar", c.nn("n"),
                     c.nn("s"), c.nn("i"), c.nn("j"), c.h(H))
    # The cutoff used on the right side, and the substituted index.
    cut = "p" if lt else "( p + 1 )"
    idx = "( q + 1 )" if lt else "q"
    hq = "p <_ q" if lt else "q <_ p"

    def app(c, ih):
        h = c.h(hq)
        A = LS("q", "a", "r")
        B = LS("q", "b", "r")
        return c.same(
            LL(LS("q", "( a LApp b )", "r"), "p"),
            [P.app("lsubapp", c.nn("a"), c.nn("b"), c.nn("q"), c.nn("r")),
             P.app("lliftapp", c.nn(A), c.nn(B), c.nn("p")),
             [ih("a", ["r", "p", "q"], h), ih("b", ["r", "p", "q"], h)]],
            LS(idx, LL("( a LApp b )", cut), LL("r", "p")),
            [P.app("lliftapp", c.nn("a"), c.nn("b"), c.nn(cut)),
             P.app("lsubapp", c.nn(LL("a", cut)), c.nn(LL("b", cut)),
                   c.nn(idx), c.nn(LL("r", "p")))])

    def abs_(c, ih):
        h = c.add1(c.h(hq))
        r0 = LL("r", "0")
        p1, q1 = "( p + 1 )", "( q + 1 )"
        cut1 = f"( {cut} + 1 )"
        X = LS(q1, "a", r0)
        ll = P.app("lliftlift", c.nn("r"), c.nn("0"), c.nn("p"),
                   P("nn0ge0d", c.nn("p")))
        return c.same(
            LL(LS("q", "( LAbs ` a )", "r"), "p"),
            [P.app("lsubabs", c.nn("a"), c.nn("q"), c.nn("r")),
             P.app("lliftabs", c.nn(X), c.nn("p")),
             ih("a", [r0, p1, q1], h), ll],
            LS(idx, LL("( LAbs ` a )", cut), LL("r", "p")),
            [P.app("lliftabs", c.nn("a"), c.nn(cut)),
             P.app("lsubabs", c.nn(LL("a", cut1)), c.nn(idx),
                   c.nn(LL("r", "p")))])
    I.run(P, "T", var, app, abs_)
    K = ("( ( ( T e. NN0 /\\ S e. NN0 ) /\\ ( I e. NN0 /\\ J e. NN0 ) ) "
         f"/\\ {H.upper()} )")
    I.final(P, K, "T", ["S", "I", "J"], lambda c: c.h(H.upper()))
    if lt:
        rhs = LS("( J + 1 )", LL("T", "I"), LL("S", "I"))
        text = ("Lifting after a substitution, for a cutoff ` I ` at most "
                "the substituted index ` J ` .  This is the theorem "
                "lift__subst__lt of Nipkow's Isabelle theory Lambda.")
    else:
        rhs = LS("J", LL("T", "( I + 1 )"), LL("S", "I"))
        text = ("Lifting after a substitution, for a cutoff ` I ` at "
                "least the substituted index ` J ` .  This is the theorem "
                "lift__subst of Nipkow's Isabelle theory Lambda.")
    thm(label, text + "  Proved by induction with ~ ltermind .",
        f"|- ( {K} -> {LL(LS('J', 'T', 'S'), 'I')} = {rhs} )", P,
        dv=["$d a b i j n p q r s x $.", "$d a b i j n p q r s x T $.",
            "$d a b i j n p q r s x S $.", "$d a b i j n p q r s x I $.",
            "$d a b i j n p q r s x J $."])


lliftsubs("lliftsub", False)
lliftsubs("lliftsublt", True)


def lsubsubvar():
    K = ("( ( ( N e. NN0 /\\ U e. NN0 /\\ V e. NN0 ) /\\ "
         "( I e. NN0 /\\ J e. NN0 ) ) /\\ I <_ J )")
    LVI = LL("V", "I")
    W = LS("J", "U", "V")
    J1 = "( J + 1 )"
    lhs = LS("I", LS(J1, var("N"), LVI), W)
    rhs = LS("J", LS("I", var("N"), "U"), "V")
    P = Pf()

    def a(c):
        lt = c.h("N < I")
        lj = c.tr(lt, c.h("I <_ J"))
        lj1 = c.tr(lj, c.ltp1("J"))
        return c.same(lhs, [svlt(c, "N", J1, LVI, lj1),
                            svlt(c, "N", "I", W, lt)],
                      rhs, [svlt(c, "N", "I", "U", lt),
                            svlt(c, "N", "J", "V", lj)])

    def b1(c):
        eq = c.h("N = I")
        ij1 = c.tr(c.h("I <_ J"), c.ltp1("J"))
        return c.same(lhs, [eq, svlt(c, "I", J1, LVI, ij1), sveq(c, "I", W)],
                      rhs, [eq, sveq(c, "I", "U")])

    def x(c):
        gi = gtfrom(c, "N", "I")
        c.pred("N", gi)
        lt = c.h(f"N < {J1}")
        lm = P("mpbird", lt, P("ltsubaddd", c.re("N"), c.re("1"),
                               c.re("J")))
        return c.same(lhs, [svlt(c, "N", J1, LVI, lt),
                            svgt(c, "N", "I", W, gi)],
                      rhs, [svgt(c, "N", "I", "U", gi),
                            svlt(c, "( N - 1 )", "J", "V", lm)])

    def y1(c):
        eq = c.h(f"N = {J1}")
        ij1 = c.tr(c.h("I <_ J"), c.ltp1("J"))
        return c.same(lhs, [eq, sveq(c, J1, LVI),
                            P.app("lsublift", c.nn("V"), c.nn("I"),
                                  c.nn(W))],
                      rhs, [eq, svgt(c, J1, "I", "U", ij1), pncan(c, "J"),
                            sveq(c, "J", "V")])

    def y2(c):
        gi = gtfrom(c, "N", "I")
        c.pred("N", gi)
        gt = gtfrom(c, "N", J1)
        jm = P("mpbid", gt, P("ltaddsubd", c.re("J"), c.re("1"),
                              c.re("N")))
        im = c.tr(c.h("I <_ J"), jm)
        c.pred("( N - 1 )", jm)
        return c.same(lhs, [svgt(c, "N", J1, LVI, gt),
                            svgt(c, "( N - 1 )", "I", W, im)],
                      rhs, [svgt(c, "N", "I", "U", gi),
                            svgt(c, "( N - 1 )", "J", "V", jm)])
    Ctx(P, K).split(
        "N < I", a,
        lambda c: c.split(
            "N = I", b1,
            lambda c: c.split(
                f"N < {J1}", x,
                lambda c: c.split(f"N = {J1}", y1, y2))))
    thm("lsubsubvar", "Two substitutions into a variable commute.  "
        "Variable case of ~ lsubsub .", f"|- ( {K} -> {lhs} = {rhs} )", P)


def lsubsub():
    P = Pf()
    E = (f"{LS('i', LS('( j + 1 )', 'x', LL('v', 'i')), LS('j', 'u', 'v'))}"
         f" = {LS('j', LS('i', 'x', 'u'), 'v')}")
    I = Ind(E, "i <_ j", ["u", "v", "i", "j"], ["c", "d", "p", "q"])

    def var(c):
        return P.app("lsubsubvar", c.nn("n"), c.nn("u"), c.nn("v"),
                     c.nn("i"), c.nn("j"), c.h("i <_ j"))
    q1, p1 = "( q + 1 )", "( p + 1 )"
    W = LS("q", "c", "d")
    vals = ["c", "d", "p", "q"]

    def sa(c, A, B, k, u):
        return P.app("lsubapp", c.nn(A), c.nn(B), c.nn(k), c.nn(u))

    def app(c, ih):
        h = c.h("p <_ q")
        dp = LL("d", "p")
        A1, B1 = LS(q1, "a", dp), LS(q1, "b", dp)
        A2, B2 = LS("p", "a", "c"), LS("p", "b", "c")
        return c.same(
            LS("p", LS(q1, "( a LApp b )", dp), W),
            [sa(c, "a", "b", q1, dp), sa(c, A1, B1, "p", W),
             [ih("a", vals, h), ih("b", vals, h)]],
            LS("q", LS("p", "( a LApp b )", "c"), "d"),
            [sa(c, "a", "b", "p", "c"), sa(c, A2, B2, "q", "d")])

    def sb(c, A, k, u):
        return P.app("lsubabs", c.nn(A), c.nn(k), c.nn(u))

    def abs_(c, ih):
        h = c.add1(c.h("p <_ q"))
        dp = LL("d", "p")
        c0, d0 = LL("c", "0"), LL("d", "0")
        z = c.nn("0")
        ll = P("eqcomd", P.app("lliftlift", c.nn("d"), z, c.nn("p"),
                               P("nn0ge0d", c.nn("p"))))
        ls = P.app("lliftsublt", c.nn("c"), c.nn("d"), z, c.nn("q"),
                   P("nn0ge0d", c.nn("q")))
        X = LS(f"( {q1} + 1 )", "a", LL(dp, "0"))
        Y = LS(p1, "a", c0)
        return c.same(
            LS("p", LS(q1, "( LAbs ` a )", dp), W),
            [sb(c, "a", q1, dp), sb(c, X, "p", W), [ll, ls],
             ih("a", [c0, d0, p1, q1], h)],
            LS("q", LS("p", "( LAbs ` a )", "c"), "d"),
            [sb(c, "a", "p", "c"), sb(c, Y, "q", "d")])
    I.run(P, "T", var, app, abs_)
    K = ("( ( ( T e. NN0 /\\ U e. NN0 /\\ V e. NN0 ) /\\ "
         "( I e. NN0 /\\ J e. NN0 ) ) /\\ I <_ J )")
    I.final(P, K, "T", ["U", "V", "I", "J"], lambda c: c.h("I <_ J"))
    lhs = LS("I", LS("( J + 1 )", "T", LL("V", "I")), LS("J", "U", "V"))
    rhs = LS("J", LS("I", "T", "U"), "V")
    thm("lsubsub", "Two substitutions commute:  this is the substitution "
        "lemma, the theorem subst__subst of Nipkow's Isabelle theory "
        "Lambda.  Proved by induction with ~ ltermind , using ~ lliftlift , "
        "~ lliftsublt and ~ lsublift .",
        f"|- ( {K} -> {lhs} = {rhs} )", P,
        dv=["$d a b c d i j n p q u v x $.",
            "$d a b c d i j n p q u v x T $.",
            "$d a b c d i j n p q u v x U $.",
            "$d a b c d i j n p q u v x V $.",
            "$d a b c d i j n p q u v x I $.",
            "$d a b c d i j n p q u v x J $."])


lsubsubvar()
lsubsub()
