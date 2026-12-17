"""Turing machines for the seven operations of stack programs:  blocks and
stack tapes (` TMBlk ` , ` TMStk ` ), steps on coded tapes, a reduction of
` TMReal ` for total functions, walks of the head over runs of one symbol,
and the machines for INC , DEC , PUSH0 , POP and DUP .

The proof engine is adapted from ` agent_cloop.py ` , with the distinct
variable tracking of ` agent_ctmseq.py ` .
"""
import itertools
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from port import Db, anchorEnd  # noqa: E402

AUTHOR = "opus"
ANCHOR = "df-tmreal"

_SRC = os.environ.get(
    "SRC", os.path.join(os.path.dirname(os.path.dirname(HERE)), "mm",
                        "set.mm"))
_LINES = open(_SRC, encoding="utf-8").read().split("\n")
_PREFIX = "\n".join(_LINES[:anchorEnd(_LINES, ANCHOR) + 1])
DB = Db(_PREFIX)
_PAT = {}


def _load_dv(text):
    """Returns the distinct variable groups in effect for each assertion."""
    text = re.sub(r"\$\(.*?\$\)", " ", text, flags=re.S)
    toks = text.split()
    frames = [[]]
    out = {}
    label = None
    i = 0
    n = len(toks)
    while i < n:
        t = toks[i]
        if t == "${":
            frames.append([])
        elif t == "$}":
            frames.pop()
        elif t == "$d":
            j = toks.index("$.", i)
            frames[-1].append(toks[i + 1:j])
            i = j
        elif t in ("$c", "$v", "$f", "$e"):
            i = toks.index("$.", i)
        elif t in ("$a", "$p"):
            j = i + 1
            while toks[j] not in ("$.", "$="):
                j += 1
            if toks[j] == "$=":
                j = toks.index("$.", j)
            groups = [g for f in frames for g in f]
            if groups:
                out[label] = groups
            i = j
        else:
            label = t
        i += 1
    return out


DV = _load_dv(_PREFIX)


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


def tvars(t):
    if isvar(t):
        return {DB.varOf[t[0]]}
    out = set()
    for k in t[1].values():
        out |= tvars(k)
    return out


class Fail(Exception):
    pass


CONG = {
    "cfv": ["fveq2d", "fveq1d", "fveq12d"],
    "co": ["oveq1d", "oveq2d", "oveqd", "oveq12d", "oveq123d"],
    "cif": ["ifbid", "ifeq1d", "ifeq2d", "ifeq12d", "ifbieq2d",
            "ifbieq1d", "ifbieq12d"],
    "cop": ["opeq1d", "opeq2d", "opeq12d"],
    "csn": ["sneqd"],
    "cxp": ["xpeq1d", "xpeq2d", "xpeq12d"],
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
    "wal": ["albidv"],
    "wex": ["exbidv"],
    "cdm": ["dmeqd"],
    "cseq": ["seqeq1d", "seqeq2d", "seqeq3d"],
    "cmpo": ["mpoeq3dv"],
}


class Pf:
    """Collects checked worksheet steps."""

    def __init__(self, hyps=()):
        self.steps = []
        self.done = {}
        self.n = 0
        self.dv = set()
        self.hyps = list(hyps)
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
                bind[v] = DB.parse("setvar", [v], DB.globals)
        missing = [v for v in amap if v not in bind]
        if missing:
            raise Fail(f"{ref}: unbound {missing}")
        tree = DB.instantiate(sp, bind)
        if want is not None and tree != want:
            raise Fail(f"{ref}: got `{rd(tree)}`")
        for g in DV.get(ref, ()):
            for i1, v1 in enumerate(g):
                for v2 in g[i1 + 1:]:
                    if v1 not in bind or v2 not in bind:
                        continue
                    for a in tvars(bind[v1]):
                        for b in tvars(bind[v2]):
                            if a == b:
                                raise Fail(f"{ref}: $d {v1} {v2} violated "
                                           f"by {a}")
                            self.dv.add(tuple(sorted((a, b))))
        self.n += 1
        name = f"s{self.n}"
        self.done[name] = tree
        self.steps.append((name, ref, " ".join(hs), "|- " + rd(tree)))
        return name

    def imp(self, name):
        t = self.done[name]
        assert t[0] == "wi", self.f(name)
        return t[1]["ph"], t[1]["ps"]

    def ctx(self, name):
        return rd(self.imp(name)[0])

    def cons(self, name):
        return rd(self.imp(name)[1])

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
        """Applies a lemma ` ( ante -> cons ) ` to context steps."""
        amap, eh, sp = pats(lem)
        assert len(eh) == len(h) and sp[0] == "wi", lem
        ante, cons = sp[1]["ph"], sp[1]["ps"]
        xs = [self.imp(x)[1] for x in hs]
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
                bind[v] = DB.parse("setvar", [v], DB.globals)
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
        cur = ss[0]
        for s in ss[1:]:
            cur = self("eqtrd", cur, s)
        return cur


def find(C, W):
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
        names = ["ph", "ps"] if ante[0] == "wa" else ["ph", "ps", "ch"]
        if len(names) == n:
            return [ante[1][v] for v in names], (ante[0], [None] * n)
        raise Fail(f"split: {rd(ante)} into {n}")
    return leaves, shape


def dvgroups(pairs):
    """Covers the required distinct pairs by cliques, greedily."""
    left = set(pairs)
    adj = {}
    for a, b in pairs:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    out = []
    while left:
        a, b = min(left)
        group = [a, b]
        for c in sorted(adj[a] & adj[b]):
            if all(c in adj[g] for g in group):
                group.append(c)
        for i, x in enumerate(group):
            for y in group[i + 1:]:
                left.discard(tuple(sorted((x, y))))
        out.append("$d " + " ".join(group) + " $.")
    return out


def register(label, hyps, concl):
    """Makes a new theorem available to later ones."""
    toks = concl.split()[1:] if concl.split()[0] == "|-" else concl.split()
    used = set(t for t in toks if t in DB.vars)
    for _, s in hyps:
        used.update(t for t in s.split() if t in DB.vars)
    fh = [("f", fl, [ty, v]) for v, (fl, ty) in DB.globals.items()
          if v in used]
    eh = [("e", f"{label}.{n}", s.split()) for n, s in hyps]
    DB.asserts[label] = (fh + eh, ["|-"] + toks)


ALL = []


def thm(label, text, concl, P, hyps=None):
    """Packs and registers one theorem built with the engine ` P ` ."""
    concl = "|- " + " ".join(concl.split())
    hyps = P.hyps if hyps is None else hyps
    last = P.steps[-1][3]
    if " ".join(last.split()) != concl:
        raise Fail(f"{label}: last step `{last}` is not `{concl}`")
    out = dict(label=label, lean=None, text=text, hyps=list(hyps),
               concl=concl, steps=P.steps, dvlines=dvgroups(P.dv))
    register(label, hyps, concl)
    DV[label] = [list(p) for p in P.dv]
    ALL.append(out)
    return out


EXTRA = {}


def rel(P, s):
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
        if e in ("0", "1", "2", "3", "4", "5", "6", "7", "8", "9"):
            s = P.a1(self.K, f"{e}nn0")
        elif t[0] == "cfv":
            F, A = t[1]["F"], rd(t[1]["A"])
            if rd(F) in EXTRA:
                s = EXTRA[rd(F)](self, A)
            elif rd(F) == "NC1st":
                s = P.app("nc1stcl", self.nn(A))
            elif rd(F) == "NC2nd":
                s = P.app("nc2ndcl", self.nn(A))
            elif F[0] == "cseq":
                s = seqcl(self, F, A)
        elif t[0] == "co":
            A, F, B = rd(t[1]["A"]), t[1]["F"], rd(t[1]["B"])
            if rd(F) == "+":
                s = P("nn0addcld", self.nn(A), self.nn(B))
            elif rd(F) == "x.":
                s = P("nn0mulcld", self.nn(A), self.nn(B))
            elif rd(F) == "NCPair":
                s = P.app("ncpaircl", self.nn(A), self.nn(B))
            elif rd(F) == "NCNth":
                s = P.app("ncnthcl", self.nn(A), self.nn(B))
            elif rd(F) == "TMBlk":
                s = P.app("tmblkcl", self.nn(A), self.nn(B))
        if s is None:
            for name, stmt in P.hyps:
                if " ".join(stmt.split()) == f"|- {e} e. NN0":
                    s = P("a1i", name, f=f"( {self.K} -> {e} e. NN0 )")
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

    def v(self, e):
        """Proves ` ( K -> e e. _V ) ` ."""
        return self.P("elexd", self.nn(e))

    def calc(self, start, groups):
        cur = None
        e = start
        for g in groups:
            if isinstance(g, str):
                g = [g]
            s = self.P.cong(self.K, e, g)
            e = rd(self.P.imp(s)[1][1]["B"])
            cur = s if cur is None else self.P("eqtrd", cur, s)
        return cur

    def split(self, cond, fa, fb):
        a = fa(Ctx(self.P, f"( {self.K} /\\ {cond} )"))
        b = fb(Ctx(self.P, f"( {self.K} /\\ -. {cond} )"))
        return self.P("pm2.61dan", a, b)

    def eq(self, a, b):
        """` ( K -> a = b ) ` by ~ eqidd ."""
        return self.P("eqidd", f=f"( {self.K} -> {a} = {b} )")

    def sym(self, s):
        return self.P("eqcomd", s)


def seqcl(c, F, A):
    raise Fail("seqcl: no rule")


def subst(tmpl, var, val):
    return " ".join(val if t == var else t for t in tmpl.split())


def eqhyp(P, var, val, tmpl):
    """Proves ` ( var = val -> ( tmpl <-> tmpl(val) ) ) ` ."""
    ctx = f"{var} = {val}"
    e = P("id", f=f"( {ctx} -> {ctx} )")
    return P.cong(ctx, tmpl, [e])


def nind(P, ph, tmpl, A, base, step, var="i", var2="j"):
    """Induction with ~ nn0indd on ` var ` .  ` base(c) ` proves
    ` ( ph -> tmpl(0) ) ` , ` step(c, ih) ` proves ` tmpl(j + 1) ` under
    ` ( ( ph /\\ j e. NN0 ) /\\ tmpl(j) ) ` .  Returns
    ` ( ( ph /\\ A e. NN0 ) -> tmpl(A) ) ` ."""
    hs = [eqhyp(P, var, v, tmpl) for v in ("0", var2, f"( {var2} + 1 )", A)]
    b = base(Ctx(P, ph))
    th = subst(tmpl, var, var2)
    K2 = f"( ( {ph} /\\ {var2} e. NN0 ) /\\ {th} )"
    c = Ctx(P, K2)
    c.nns[var2] = P.hyp(K2, f"{var2} e. NN0")
    s = step(c, c.h(th))
    return P("nn0indd", *hs, b, s)


def nfinal(P, K, res, A):
    """From ` ( ( K /\\ A e. NN0 ) -> X ) ` get ` ( K -> X ) ` ."""
    i = P("id", f=f"( {K} -> {K} )")
    return P("syl2anc", i, P.hyp(K, f"{A} e. NN0"), res)


# Notation.

def REPF(s):
    return f"( u e. _V , v e. _V |-> ( {s} NCPair u ) )"


def REPS(s, x):
    return f"seq 0 ( {REPF(s)} , ( NN0 X. {{ {x} }} ) )"


def REP(s, j, x):
    """The code of ` j ` cells with symbol ` s ` in front of ` x ` ."""
    return f"( {REPS(s, x)} ` {j} )"


def BLK(a, r):
    return f"( {a} TMBlk {r} )"


def SQF(c, m):
    return (f"( u e. _V , v e. _V |-> ( ( {c} NCNth ( {m} - v ) ) TMBlk u "
            f") )")


def SQS(c, m):
    return f"seq 0 ( {SQF(c, m)} , ( _I |` NN0 ) )"


def SQJ(c, m, j):
    return f"( {SQS(c, m)} ` {j} )"


def SQ(c, m):
    """The code of the cells from the head of ` ( c TMStk m ) ` ."""
    return SQJ(c, m, m)


def DEC(x):
    return f"( TMDec ` {x} )"


def CF(q, x):
    return f"<. {q} , ( TMDec ` {x} ) >."


def TS(d="D"):
    return f"( TMStep ` {d} )"


def REACH(d, a, b):
    return f"( {a} = {b} \\/ {a} ( t* ` ( TMStep ` {d} ) ) {b} )"


def PR(a, b):
    return f"( {a} NCPair {b} )"


def N1(x):
    return f"( NC1st ` {x} )"


def N2(x):
    return f"( NC2nd ` {x} )"




AI = ""
VS = "( X e. _V /\\ Y e. _V )"


def closed(P, ref, *hs, f=None):
    return P(ref, *hs, f=f)


# Runs of one symbol:  REP ( S , J , X ) is the code of J cells with the
# symbol S in front of the cells coded by X.

def mpoop(F, body, bodyx, bodyw, rest):
    """Proves ` ( ( X e. _V /\\ Y e. _V ) -> ( X F Y ) = bodyx ) ` for an
    operation ` F = ( u e. _V , v e. _V |-> body ) ` whose body does not
    depend on ` v ` , through the setvars ` w ` and ` z ` ."""
    P = Pf()
    h1 = P("id", f="( u = w -> u = w )")
    h1 = P.cong("u = w", body, [h1])
    h2 = P("eqidd", f=f"( v = z -> {bodyw} = {bodyw} )")
    h3 = P("eqid", f=f"{F} = {F}")
    o = P("ovmpog", h1, h2, h3, f=f"( ( w e. _V /\\ z e. _V /\\ {bodyw} "
          f"e. _V ) -> ( w {F} z ) = {bodyw} )")
    o = P("mp3an3", P(rest[0], f=f"{bodyw} e. _V"), o)
    e1 = P("id", f="( w = X -> w = X )")
    v1 = P.cong("w = X", f"( w {F} z ) = {bodyw}", [e1])
    e2 = P("id", f="( z = Y -> z = Y )")
    v2 = P.cong("z = Y", f"( X {F} z ) = {bodyx}", [e2])
    P("vtocl2ga", v1, v2, o)
    return P


P = mpoop(REPF("S"), "( S NCPair u )", "( S NCPair X )", "( S NCPair w )",
          ["ovex"])
thm("tmblkrepop",
    "The operation of the sequence that writes cells with the symbol "
    "` S ` in front of a coded sequence of cells.",
    f"( {VS} -> ( X {REPF('S')} Y ) = ( S NCPair X ) )", P)

P = Pf()
K = "X e. V"
s1 = P("seq1", f=f"( 0 e. ZZ -> {REP('S', '0', 'X')} = "
       f"( ( NN0 X. {{ X }} ) ` 0 ) )")
s2 = P("ax-mp", P("0z"), s1)
s3 = P("fvconst2g", f="( ( X e. V /\\ 0 e. NN0 ) -> ( ( NN0 X. { X } ) ` 0 )"
       " = X )")
s4 = P("mpan2", P("0nn0"), s3)
P("eqtrid", s2, s4)
thm("tmblkrep0",
    "No cells with the symbol ` S ` in front of the cells coded by ` X ` "
    "give ` X ` .",
    f"( X e. V -> {REP('S', '0', 'X')} = X )", P)

P = Pf()
K = "J e. NN0"
c = Ctx(P, K)
s1 = P("seqp1", f=f"( J e. ( ZZ>= ` 0 ) -> {REP('S', '( J + 1 )', 'X')} = "
       f"( {REP('S', 'J', 'X')} {REPF('S')} ( ( NN0 X. {{ X }} ) ` "
       f"( J + 1 ) ) ) )")
s0 = P("biimpi", P("elnn0uz", f="( J e. NN0 <-> J e. ( ZZ>= ` 0 ) )"))
s2 = P("syl", s0, s1)
s3 = P("tmblkrepop", f=f"( ( {REP('S', 'J', 'X')} e. _V /\\ "
       f"( ( NN0 X. {{ X }} ) ` ( J + 1 ) ) e. _V ) -> "
       f"( {REP('S', 'J', 'X')} {REPF('S')} ( ( NN0 X. {{ X }} ) ` "
       f"( J + 1 ) ) ) = ( S NCPair {REP('S', 'J', 'X')} ) )")
s4 = P("mp2an", P("fvex", f=f"{REP('S', 'J', 'X')} e. _V"),
       P("fvex", f="( ( NN0 X. { X } ) ` ( J + 1 ) ) e. _V"), s3)
P("eqtrdi", s2, s4)
thm("tmblkrepsuc",
    "Adding one cell with the symbol ` S ` to a run in front of ` X ` .",
    f"( J e. NN0 -> {REP('S', '( J + 1 )', 'X')} = "
    f"( S NCPair {REP('S', 'J', 'X')} ) )", P)


def rep0(c, s, x, xv=None):
    """` ( K -> REP ( s , 0 , x ) = x ) ` ."""
    v = xv or c.v(x)
    return c.P.app("tmblkrep0", v, f=f"{REP(s, '0', x)} = {x}")


def repsuc(c, s, j, x):
    return c.P.app("tmblkrepsuc", c.nn(j),
                   f=f"{REP(s, f'( {j} + 1 )', x)} = "
                   f"( {s} NCPair {REP(s, j, x)} )")


K3 = "( S e. NN0 /\\ X e. NN0 /\\ J e. NN0 )"


def _base(c):
    return c.P("eqeltrd", rep0(c, "S", "X"), c.nn("X"))


def _step(c, ih):
    P = c.P
    e = repsuc(c, "S", "j", "X")
    return P("eqeltrd", e, P.app("ncpaircl", c.nn("S"), ih))


P = Pf()
r = nind(P, K3, f"{REP('S', 'i', 'X')} e. NN0", "J", _base, _step)
nfinal(P, K3, r, "J")
thm("tmblkrepcl",
    "A run of cells with a symbol in front of a coded sequence is coded by "
    "a nonnegative integer.",
    f"( {K3} -> {REP('S', 'J', 'X')} e. NN0 )", P)


def repcl(c, s, j, x):
    return c.P.app("tmblkrepcl", c.nn(s), c.nn(x), c.nn(j))


def _seqcl(c, F, A):
    t = rd(F)
    for s in ("0", "1", "2", "3", "4", "S", "T"):
        pre = f"seq 0 ( {REPF(s)} , ( NN0 X. {{ "
        if t.startswith(pre) and t.endswith(" } ) )"):
            x = t[len(pre):-len(" } ) )")]
            return repcl(c, s, A, x)
    if t.startswith("seq 0 ( ( u e. _V , v e. _V |-> ( ( "):
        return sqcl_hook(c, F, A)
    raise Fail(f"seqcl: {t}")


def sqcl_hook(c, F, A):
    raise Fail("no sq closure yet")


seqcl = _seqcl  # noqa: F811


def _base(c):
    P = c.P
    a = rep0(c, "S", "( S NCPair X )")
    b = P.cong(c.K, f"( S NCPair {REP('S', '0', 'X')} )", [rep0(c, "S", "X")])
    return P("eqtr4d", a, b)


def _step(c, ih):
    P = c.P
    a = repsuc(c, "S", "j", "( S NCPair X )")
    b = P.cong(c.K, f"( S NCPair {REP('S', 'j', '( S NCPair X )')} )", [ih])
    e = P("eqtrd", a, b)
    f = repsuc(c, "S", "j", "X")
    g = P.cong(c.K, f"( S NCPair {REP('S', '( j + 1 )', 'X')} )", [f])
    return P("eqtr4d", e, g)


P = Pf()
r = nind(P, K3, f"{REP('S', 'i', '( S NCPair X )')} = "
         f"( S NCPair {REP('S', 'i', 'X')} )", "J", _base, _step)
nfinal(P, K3, r, "J")
thm("tmblkrepcom",
    "A run of cells with the symbol ` S ` in front of one more cell with "
    "the symbol ` S ` is one cell longer.",
    f"( {K3} -> {REP('S', 'J', '( S NCPair X )')} = "
    f"( S NCPair {REP('S', 'J', 'X')} ) )", P)


# Blocks.

P = Pf()
K = "( A e. NN0 /\\ R e. NN0 )"
B1 = REP("1", "a", "( 2 NCPair r )")
h1 = P.cong("a = A", B1, [P("id", f="( a = A -> a = A )")])
h2 = P.cong("r = R", REP("1", "A", "( 2 NCPair r )"),
            [P("id", f="( r = R -> r = R )")])
d = P("df-tmblk")
o = P("ovmpog", h1, h2, d, f=f"( ( A e. NN0 /\\ R e. NN0 /\\ "
      f"{REP('1', 'A', '( 2 NCPair R )')} e. _V ) -> ( A TMBlk R ) = "
      f"{REP('1', 'A', '( 2 NCPair R )')} )")
P("mp3an3", P("fvex", f=f"{REP('1', 'A', '( 2 NCPair R )')} e. _V"), o)
thm("tmblkval",
    "The block of the entry ` A ` in front of the cells coded by ` R ` :  "
    "` A ` cells with the symbol 1, then one cell with the symbol 2.",
    f"( {K} -> ( A TMBlk R ) = {REP('1', 'A', '( 2 NCPair R )')} )", P)


def blkval(c, a, r):
    return c.P.app("tmblkval", c.nn(a), c.nn(r),
                   f=f"( {a} TMBlk {r} ) = {REP('1', a, f'( 2 NCPair {r} )')}")


P = Pf()
K = "R e. NN0"
c = Ctx(P, K)
a = blkval(c, "0", "R")
b = rep0(c, "1", "( 2 NCPair R )")
P("eqtrd", a, b)
thm("tmblk0", "The block of the entry 0 is one cell with the symbol 2.",
    "( R e. NN0 -> ( 0 TMBlk R ) = ( 2 NCPair R ) )", P)

P = Pf()
K = "( A e. NN0 /\\ R e. NN0 )"
c = Ctx(P, K)
a = blkval(c, "( A + 1 )", "R")
b = repsuc(c, "1", "A", "( 2 NCPair R )")
e = P.cong(K, "( 1 NCPair ( A TMBlk R ) )", [blkval(c, "A", "R")])
P("eqtr4d", P("eqtrd", a, b), e)
thm("tmblksuc",
    "The block of the entry ` A + 1 ` is a cell with the symbol 1 in front "
    "of the block of ` A ` .",
    f"( {K} -> ( ( A + 1 ) TMBlk R ) = ( 1 NCPair ( A TMBlk R ) ) )", P)

P = Pf()
c = Ctx(P, K)
P("eqeltrd", blkval(c, "A", "R"), repcl(c, "1", "A", "( 2 NCPair R )"))
thm("tmblkcl", "The block of an entry is coded by a nonnegative integer.",
    f"( {K} -> ( A TMBlk R ) e. NN0 )", P)


def mpoop2(F, body, exref):
    """Proves ` ( ( X e. _V /\\ Y e. _V ) -> ( X F Y ) = body(X, Y) ) ` for
    ` F = ( u e. _V , v e. _V |-> body ) ` , through setvars ` w ` , ` z ` ."""
    P = Pf()
    bw = subst(body, "u", "w")
    bwz = subst(bw, "v", "z")
    bx = subst(subst(body, "u", "X"), "v", "z")
    bxy = subst(bx, "z", "Y")
    h1 = P.cong("u = w", body, [P("id", f="( u = w -> u = w )")])
    h2 = P.cong("v = z", bw, [P("id", f="( v = z -> v = z )")])
    h3 = P("eqid", f=f"{F} = {F}")
    o = P("ovmpog", h1, h2, h3, f=f"( ( w e. _V /\\ z e. _V /\\ {bwz} "
          f"e. _V ) -> ( w {F} z ) = {bwz} )")
    o = P("mp3an3", P(exref, f=f"{bwz} e. _V"), o)
    v1 = P.cong("w = X", f"( w {F} z ) = {bwz}",
                [P("id", f="( w = X -> w = X )")])
    v2 = P.cong("z = Y", f"( X {F} z ) = {bx}",
                [P("id", f="( z = Y -> z = Y )")])
    P("vtocl2ga", v1, v2, o)
    return P, bxy


# Stack tapes.

P, b = mpoop2(SQF("C", "M"), "( ( C NCNth ( M - v ) ) TMBlk u )", "ovex")
thm("tmstkop",
    "The operation of the sequence in ~ df-tmstk that puts the block of an "
    "entry in front of the cells already written.",
    f"( {VS} -> ( X {SQF('C', 'M')} Y ) = {b} )", P)

P = Pf()
K = "( C e. NN0 /\\ M e. NN0 )"
body = f"( TMDec ` ( 0 NCPair {SQJ('c', 'm', 'm')} ) )"
h1 = P.cong("c = C", body, [P("id", f="( c = C -> c = C )")])
h2 = P.cong("m = M", subst(body, "c", "C"),
            [P("id", f="( m = M -> m = M )")])
o = P("ovmpog", h1, h2, P("df-tmstk"),
      f=f"( ( C e. NN0 /\\ M e. NN0 /\\ {DEC(PR('0', SQ('C', 'M')))} e. _V )"
      f" -> ( C TMStk M ) = {DEC(PR('0', SQ('C', 'M')))} )")
P("mp3an3", P("fvex", f=f"{DEC(PR('0', SQ('C', 'M')))} e. _V"), o)
thm("tmstkval",
    "The tape of the first ` M ` entries of the stack ` C ` , written with "
    "the code of its cells from the head.",
    f"( {K} -> ( C TMStk M ) = {DEC(PR('0', SQ('C', 'M')))} )", P)

P = Pf()
s1 = P("seq1", f=f"( 0 e. ZZ -> {SQJ('C', 'M', '0')} = ( ( _I |` NN0 ) ` 0 ) "
       ")")
s2 = P("ax-mp", P("0z"), s1)
s3 = P("ax-mp", P("0nn0"), P("fvresi", f="( 0 e. NN0 -> ( ( _I |` NN0 ) ` 0 ) "
                             "= 0 )"))
P("eqtri", s2, s3)
thm("tmstkseq0", "The start of the sequence in ~ df-tmstk is ` 0 ` , the "
    "code of the blank cells.", f"{SQJ('C', 'M', '0')} = 0", P)

P = Pf()
K = "( C e. NN0 /\\ M e. NN0 /\\ J e. NN0 )"
c = Ctx(P, K)
j1 = "( J + 1 )"
s1 = P("seqp1", f=f"( J e. ( ZZ>= ` 0 ) -> {SQJ('C', 'M', j1)} = "
       f"( {SQJ('C', 'M', 'J')} {SQF('C', 'M')} ( ( _I |` NN0 ) ` {j1} ) ) )")
s0 = P("biimpi", P("elnn0uz", f="( J e. NN0 <-> J e. ( ZZ>= ` 0 ) )"))
s2 = P.app("syl", c.h("J e. NN0"), P("syl", s0, s1)) if False else \
    P("syl", c.h("J e. NN0"), P("syl", s0, s1))
s3 = P.app("fvresi", c.nn(j1), f=f"( ( _I |` NN0 ) ` {j1} ) = {j1}")
s4 = P.cong(K, f"( {SQJ('C', 'M', 'J')} {SQF('C', 'M')} ( ( _I |` NN0 ) ` "
            f"{j1} ) )", [s3])
s5 = P.app("tmstkop", P("fvexd", f=f"( {K} -> {SQJ('C', 'M', 'J')} e. _V )"),
           P("ovexd", f=f"( {K} -> {j1} e. _V )"),
           f=f"( {SQJ('C', 'M', 'J')} {SQF('C', 'M')} {j1} ) = "
           f"( ( C NCNth ( M - {j1} ) ) TMBlk {SQJ('C', 'M', 'J')} )")
P("eqtrd", P("eqtrd", s2, s4), s5)
thm("tmstkseqsuc",
    "A step of the sequence in ~ df-tmstk :  the block of the entry ` M - "
    "( J + 1 ) ` in front of the cells written so far.",
    f"( {K} -> {SQJ('C', 'M', j1)} = ( ( C NCNth ( M - {j1} ) ) TMBlk "
    f"{SQJ('C', 'M', 'J')} ) )", P)


def stkseqsuc(c, C, M, J):
    return c.P.app("tmstkseqsuc", c.nn(C), c.nn(M), c.nn(J),
                   f=f"{SQJ(C, M, f'( {J} + 1 )')} = ( ( {C} NCNth ( {M} - "
                   f"( {J} + 1 ) ) ) TMBlk {SQJ(C, M, J)} )")


def lestep(c, ih_imp, j, M):
    """Under ` K3 ` with ` ( j + 1 ) <_ M ` , get ` j <_ M ` ."""
    P = c.P
    a = P("lep1d", c.re(j))
    return P("letrd", c.re(j), c.re(f"( {j} + 1 )"), c.re(M), a,
             c.h(f"( {j} + 1 ) <_ {M}"))


def submnn(c, j1, M):
    """` ( K -> ( M - j1 ) e. NN0 ) ` from ` j1 <_ M ` in the context."""
    P = c.P
    b = P.app("nn0sub", c.nn(j1), c.nn(M),
              f=f"( {j1} <_ {M} <-> ( {M} - {j1} ) e. NN0 )")
    s = P("mpbid", c.h(f"{j1} <_ {M}"), b)
    c.nns[f"( {M} - {j1} )"] = s
    return s


PH = "( C e. NN0 /\\ M e. NN0 /\\ J e. NN0 )"


def _base(c):
    P = c.P
    z = P("tmstkseq0", f=f"{SQJ('C', 'M', '0')} = 0")
    e = P("eqeltri", z, P("0nn0"))
    return P("a1d", P("a1i", e, f=f"( {c.K} -> {SQJ('C', 'M', '0')} e. NN0 )"),
             f=f"( {c.K} -> ( 0 <_ M -> {SQJ('C', 'M', '0')} e. NN0 ) )")


def _step(c, ih):
    P = c.P
    K3 = f"( {c.K} /\\ ( j + 1 ) <_ M )"
    d = Ctx(P, K3)
    d.nns["j"] = P.hyp(K3, "j e. NN0")
    le = lestep(d, None, "j", "M")
    x = P("mpd", le, d.h(f"( j <_ M -> {SQJ('C', 'M', 'j')} e. NN0 )"))
    d.nns[SQJ("C", "M", "j")] = x
    submnn(d, "( j + 1 )", "M")
    e = stkseqsuc(d, "C", "M", "j")
    s = P("eqeltrd", e, d.nn(f"( ( C NCNth ( M - ( j + 1 ) ) ) TMBlk "
                              f"{SQJ('C', 'M', 'j')} )"))
    return P("ex", s)


P = Pf()
r = nind(P, PH, f"( i <_ M -> {SQJ('C', 'M', 'i')} e. NN0 )", "J", _base,
         _step)
nfinal(P, PH, r, "J")
thm("tmstkseqcl",
    "The values of the sequence in ~ df-tmstk up to ` M ` are nonnegative "
    "integers.",
    f"( {PH} -> ( J <_ M -> {SQJ('C', 'M', 'J')} e. NN0 ) )", P)

M1 = "( M + 1 )"
N2C = "( NC2nd ` C )"


def _base(c):
    P = c.P
    z1 = P("tmstkseq0", f=f"{SQJ('C', M1, '0')} = 0")
    z2 = P("tmstkseq0", f=f"{SQJ(N2C, 'M', '0')} = 0")
    e = P("eqtr4i", z1, z2)
    return P("a1d", P("a1i", e, f=f"( {c.K} -> {SQJ('C', M1, '0')} = "
                      f"{SQJ(N2C, 'M', '0')} )"),
             f=f"( {c.K} -> ( 0 <_ M -> {SQJ('C', M1, '0')} = "
             f"{SQJ(N2C, 'M', '0')} ) )")


def _step(c, ih):
    P = c.P
    K3 = f"( {c.K} /\\ ( j + 1 ) <_ M )"
    d = Ctx(P, K3)
    d.nns["j"] = P.hyp(K3, "j e. NN0")
    le = lestep(d, None, "j", "M")
    x = P("mpd", le, d.h(f"( j <_ M -> {SQJ('C', M1, 'j')} = "
                         f"{SQJ(N2C, 'M', 'j')} )"))
    i = submnn(d, "( j + 1 )", "M")
    a = stkseqsuc(d, "C", M1, "j")
    b = stkseqsuc(d, N2C, "M", "j")
    e1 = P("addsubd", d.cc("M"), d.cc("1"), d.cc("( j + 1 )"),
           f=f"( {K3} -> ( ( M + 1 ) - ( j + 1 ) ) = "
           f"( ( M - ( j + 1 ) ) + 1 ) )")
    e2 = P.app("ncnthsuc", d.nn("C"), i,
               f=f"( C NCNth ( ( M - ( j + 1 ) ) + 1 ) ) = ( {N2C} NCNth "
               f"( M - ( j + 1 ) ) )")
    rhs = rd(P.imp(a)[1][1]["B"])
    g = d.calc(rhs, [e1, e2, x])
    s = P("eqtr4d", P("eqtrd", a, g), b)
    return P("ex", s)


P = Pf()
r = nind(P, PH, f"( i <_ M -> {SQJ('C', M1, 'i')} = {SQJ(N2C, 'M', 'i')} )",
         "J", _base, _step)
nfinal(P, PH, r, "J")
thm("tmstksqlem",
    "Lemma for ~ tmstksq :  the sequences in ~ df-tmstk for ` C ` and "
    "` M + 1 ` and for the stack below the top and ` M ` agree up to "
    "` M ` .",
    f"( {PH} -> ( J <_ M -> {SQJ('C', M1, 'J')} = {SQJ(N2C, 'M', 'J')} ) )",
    P)

K = "( C e. NN0 /\\ M e. NN0 )"
P = Pf()
c = Ctx(P, K)
P("mpd", P("leidd", c.re("M")), P.app("tmstkseqcl", c.nn("C"), c.nn("M"),
                                           c.nn("M")))
thm("tmstksqcl",
    "The code of the cells of a stack tape from the head is a nonnegative "
    "integer.", f"( {K} -> {SQ('C', 'M')} e. NN0 )", P)


def _sqcl(c, F, A):
    t = rd(F)
    pre = "seq 0 ( ( u e. _V , v e. _V |-> ( ( "
    suf = f" NCNth ( {A} - v ) ) TMBlk u ) ) , ( _I |` NN0 ) )"
    if t.startswith(pre) and t.endswith(suf):
        C = t[len(pre):-len(suf)]
        return c.P.app("tmstksqcl", c.nn(C), c.nn(A))
    raise Fail(f"sqcl: {t} at {A}")


sqcl_hook = _sqcl  # noqa: F811

P = Pf()
c = Ctx(P, K)
a = stkseqsuc(c, "C", M1, "M")
e1 = P("subidd", c.cc(M1))
e2 = P.app("ncnth0", c.nn("C"))
lem = P("mpd", P("leidd", c.re("M")),
        P.app("tmstksqlem", c.nn("C"), c.nn("M"), c.nn("M")))
g = c.calc(rd(P.imp(a)[1][1]["B"]), [e1, e2, lem])
P("eqtrd", a, g)
thm("tmstksq",
    "The code of the cells of the tape with ` M + 1 ` entries of the stack "
    "` C ` :  the block of the top entry in front of the cells of the tape "
    "with ` M ` entries of the rest of the stack.",
    f"( {K} -> {SQ('C', M1)} = ( ( NC1st ` C ) TMBlk {SQ(N2C, 'M')} ) )", P)

P = Pf()
c = Ctx(P, "C e. NN0")
a = P.app("tmstkval", c.nn("C"), c.nn("0"))
z = P("a1i", P("tmstkseq0", f=f"{SQJ('C', '0', '0')} = 0"),
      f=f"( C e. NN0 -> {SQJ('C', '0', '0')} = 0 )")
z2 = P("a1i", P("ncpair00"), f="( C e. NN0 -> ( 0 NCPair 0 ) = 0 )")
g = c.calc(rd(P.imp(a)[1][1]["B"]), [z, z2])
P("eqtrd", a, g)
thm("tmstk0", "The tape with no entries of a stack is the tape coded by "
    "` 0 ` , the blank tape.",
    "( C e. NN0 -> ( C TMStk 0 ) = ( TMDec ` 0 ) )", P)

P = Pf()
c = Ctx(P, K)
a = P.app("tmstkval", c.nn("C"), c.nn(M1),
          f=f"( C TMStk {M1} ) = {DEC(PR('0', SQ('C', M1)))}")
g = c.calc(rd(P.imp(a)[1][1]["B"]), [P.app("tmstksq", c.nn("C"),
                                           c.nn("M"))])
P("eqtrd", a, g)
thm("tmstksuc",
    "The tape with ` M + 1 ` entries of the stack ` C ` :  the block of the "
    "top entry starts at the head, followed by the cells of the tape with "
    "` M ` entries of the rest of the stack.",
    f"( {K} -> ( C TMStk {M1} ) = ( TMDec ` ( 0 NCPair ( ( NC1st ` C ) "
    f"TMBlk {SQ(N2C, 'M')} ) ) ) )", P)


# Steps on coded tapes.

TSD = "( TMStep ` D )"
QA = "<. Q , A >."
HST = ("( ( D e. TM /\\ Q e. NN0 ) /\\ ( L e. NN0 /\\ A e. NN0 /\\ R e. NN0 ) "
       "/\\ ( <. Q , A >. e. dom D /\\ ( D ` <. Q , A >. ) = "
       "<. <. P , S >. , M >. ) )")
LAR = "( L NCPair ( A NCPair R ) )"
IFS = ("if ( M = 1 , ( ( S NCPair L ) NCPair R ) , if ( M = 0 , "
       "( L NCPair ( S NCPair R ) ) , ( ( NC2nd ` L ) NCPair "
       "( ( NC1st ` L ) NCPair ( S NCPair R ) ) ) ) )")


def pairfacts(c, a, b):
    """` NC1st ` and ` NC2nd ` of ` ( a NCPair b ) ` ."""
    P = c.P
    x = P.app("nc1stpair", c.nn(a), c.nn(b),
              f=f"( NC1st ` ( {a} NCPair {b} ) ) = {a}")
    y = P.app("nc2ndpair", c.nn(a), c.nn(b),
              f=f"( NC2nd ` ( {a} NCPair {b} ) ) = {b}")
    return x, y


P = Pf()
c = Ctx(P, HST)
x1, y1 = pairfacts(c, "L", "( A NCPair R )")
x2, y2 = pairfacts(c, "A", "R")
C0 = LAR
hd = c.calc(f"( NC1st ` ( NC2nd ` {C0} ) )", [y1, x2])
dm = P.rwr(c.h("<. Q , A >. e. dom D"),
           f"<. Q , ( NC1st ` ( NC2nd ` {C0} ) ) >. e. dom D", [hd])
fv = P.rwr(c.h("( D ` <. Q , A >. ) = <. <. P , S >. , M >."),
           f"( D ` <. Q , ( NC1st ` ( NC2nd ` {C0} ) ) >. ) = "
           f"<. <. P , S >. , M >.", [hd])
st = P.app("tmdecstepfv", c.h("D e. TM"), c.h("Q e. NN0"), c.nn(C0), dm, fv)
g = c.calc(rd(P.imp(st)[1][1]["B"]), [x1, y1, y2])
st = P("eqtrd", st, g)
dd = P.app("tmdecstepdm", c.h("D e. TM"), c.h("Q e. NN0"), c.nn(C0))
inD = P("mpbird", dm, dd)
fb = P.app("funbrfvb", P.a1(HST, "tmstepfun", f="Fun ( TMStep ` D )"), inD,
           f=f"( ( {TSD} ` <. Q , {DEC(C0)} >. ) = <. P , {DEC(IFS)} >. <-> "
           f"<. Q , {DEC(C0)} >. {TSD} <. P , {DEC(IFS)} >. )")
P("mpbid", st, fb)
thm("tmopstep",
    "A step of a machine on a coded tape ` ( L NCPair ( A NCPair R ) ) ` "
    "whose head reads ` A ` , the cells to the left coded by ` L ` and the "
    "cells to the right by ` R ` :  the transition ` <. <. P , S >. , M >. ` "
    "writes ` S ` and moves the head by ` M ` .",
    f"( {HST} -> <. Q , {DEC(LAR)} >. {TSD} <. P , {DEC(IFS)} >. )", P)


def stepvar(label, mv, res, iflist, text):
    P = Pf()
    hs = HST.replace("M >. )", f"{mv} >. )")
    c = Ctx(P, hs)
    st = P("tmopstep", f=f"( {hs} -> <. Q , {DEC(LAR)} >. {TSD} "
           f"<. P , {DEC(subst(IFS, 'M', mv))} >. )")
    g = P.a1(hs, "eqid", f="0 = 0") if False else None
    e = iflist(P, hs)
    g = c.calc(f"<. P , {DEC(subst(IFS, 'M', mv))} >.", [e])
    P("breqtrd", st, g)
    thm(label, text, f"( {hs} -> <. Q , {DEC(LAR)} >. {TSD} <. P , "
        f"{DEC(res)} >. )", P)


I1 = subst(IFS, "M", "1")
I0 = subst(IFS, "M", "0")
IN = subst(IFS, "M", "-u 1")
R1 = "( ( S NCPair L ) NCPair R )"
R0 = "( L NCPair ( S NCPair R ) )"
RN = "( ( NC2nd ` L ) NCPair ( ( NC1st ` L ) NCPair ( S NCPair R ) ) )"
INNER = (f"if ( -u 1 = 0 , {R0} , {RN} )")


def _i1(P, hs):
    t = P("iftrue", f=f"( 1 = 1 -> {I1} = {R1} )")
    return P("a1i", P("ax-mp", P("eqid", f="1 = 1"), t),
             f=f"( {hs} -> {I1} = {R1} )")


def _i0(P, hs):
    n = P("neii", P("0ne1"))
    a = P("ax-mp", n, P("iffalse", f=f"( -. 0 = 1 -> {I0} = "
                        f"if ( 0 = 0 , {R0} , {RN} ) )"))
    b = P("ax-mp", P("eqid", f="0 = 0"),
          P("iftrue", f=f"( 0 = 0 -> if ( 0 = 0 , {R0} , {RN} ) = {R0} )"))
    return P("a1i", P("eqtri", a, b), f=f"( {hs} -> {I0} = {R0} )")


def _in(P, hs):
    lt = P("lttri", P("neg1rr"), P("0re"), P("1re"), f="( ( -u 1 < 0 /\\ "
           "0 < 1 ) -> -u 1 < 1 )")
    lt = P("mp2an", P("neg1lt0"), P("0lt1"), lt)
    ne = P("ltnei", P("neg1rr"), P("1re"), f="( -u 1 < 1 -> 1 =/= -u 1 )")
    ne = P("necomi", P("ax-mp", lt, ne))
    a = P("ax-mp", P("neii", ne),
          P("iffalse", f=f"( -. -u 1 = 1 -> {IN} = {INNER} )"))
    b = P("ax-mp", P("neii", P("neg1ne0")),
          P("iffalse", f=f"( -. -u 1 = 0 -> {INNER} = {RN} )"))
    return P("a1i", P("eqtri", a, b), f=f"( {hs} -> {IN} = {RN} )")


stepvar("tmopstepr", "1", R1, _i1,
        "A step to the right on a coded tape:  the written symbol ` S ` "
        "joins the cells to the left.")
stepvar("tmopstep0", "0", R0, _i0,
        "A step without moving on a coded tape:  the symbol ` S ` replaces "
        "the scanned symbol.")
stepvar("tmopstepl", "-u 1", RN, _in,
        "A step to the left on a coded tape:  the head moves to the first "
        "cell coded by ` L ` .")


# Reduction of ` TMReal ` for a total function to inputs with at least one
# entry written, for machines that write a 2 on a blank tape in state 0.

def ZR(c, m, i="i"):
    return f"A. {i} e. ( ZZ>= ` {m} ) ( {c} NCNth {i} ) = 0"


def YQ(g="G", c="c", q="q", k="k"):
    return f"<. {q} , ( ( {g} ` {c} ) TMStk {k} ) >."


def BODY(m, d="D", g="G", c="c", i="i", q="q", k="k"):
    x = f"<. 0 , ( {c} TMStk {m} ) >."
    y = YQ(g, c, q, k)
    return (f"( {ZR(f'( {g} ` {c} )', k, i)} /\\ "
            f"{REACH(d, x, y)} /\\ -. {y} e. dom ( TMStep ` {d} ) )")


def EX(m, d="D", g="G", c="c", i="i", q="q", k="k"):
    return f"E. {q} e. NN0 E. {k} e. NN0 {BODY(m, d, g, c, i, q, k)}"


def NOH(m, d="D", g="G", c="c"):
    x = f"<. 0 , ( {c} TMStk {m} ) >."
    return (f"A. y ( ( {x} = y \\/ {x} ( t* ` ( TMStep ` {d} ) ) y ) -> "
            f"y e. dom ( TMStep ` {d} ) )")


def PHI(d, g):
    return (f"( {d} e. TM /\\ A. c e. NN0 A. m e. NN0 ( {ZR('c', 'm')} -> "
            f"( ( c e. dom {g} -> {EX('m', d, g)} ) /\\ ( -. c e. dom {g} "
            f"-> {NOH('m', d, g)} ) ) ) )")


ALT = dict(i="j", q="a", k="b")


def AHB(x, w, d="D", g="G"):
    """The condition on one stack ` x ` with ` w + 1 ` entries written,
    with the bound variables ` j ` , ` a ` , ` b ` ."""
    m = f"( {w} + 1 )"
    return f"( {ZR(x, m, 'j')} -> {EX(m, d, g, x, **ALT)} )"


def AH(d="D", g="G"):
    return f"A. x e. NN0 A. w e. NN0 {AHB('x', 'w', d, g)}"


def renbi(P, m, c="c"):
    """` |- ( AHB ( c , m ) <-> ( Z -> EX ) ) ` with the bound variables
    renamed to ` i ` , ` q ` , ` k ` ."""
    z1 = P("cbvralvw", P.cong("j = i", f"( {c} NCNth j ) = 0",
                              [P("id", f="( j = i -> j = i )")]),
           f=f"( {ZR(c, m, 'j')} <-> {ZR(c, m)} )")
    gc = f"( G ` {c} )"
    w1 = P("cbvralvw", P.cong("j = i", f"( {gc} NCNth j ) = 0",
                              [P("id", f="( j = i -> j = i )")]),
           f=f"( {ZR(gc, 'b', 'j')} <-> {ZR(gc, 'b')} )")
    b1 = P("3anbi1i", w1, f=f"( {BODY(m, c=c, **ALT)} <-> "
           f"{BODY(m, c=c, i='i', q='a', k='b')} )")
    b2 = P("2rexbii", b1, f=f"( {EX(m, c=c, **ALT)} <-> "
           f"{EX(m, c=c, i='i', q='a', k='b')} )")
    h1 = P.cong("a = q", BODY(m, c=c, i="i", q="a", k="b"),
                [P("id", f="( a = q -> a = q )")])
    h2 = P.cong("b = k", BODY(m, c=c, i="i", q="q", k="b"),
                [P("id", f="( b = k -> b = k )")])
    b3 = P("cbvrex2vw", h1, h2, f=f"( {EX(m, c=c, i='i', q='a', k='b')} <-> "
           f"{EX(m, c=c)} )")
    return P("imbi12i", z1, P("bitri", b2, b3))


RHYPS = [("1", "|- D e. TM"), ("2", "|- G : NN0 --> NN0"),
         ("3", "|- <. 0 , 0 >. e. dom D"),
         ("4", "|- ( D ` <. 0 , 0 >. ) = <. <. 0 , 2 >. , 0 >.")]
N1P = "( n + 1 )"
P = Pf(RHYPS)
KC = "( c e. NN0 /\\ m e. NN0 )"
AHS = AH()


def inst(K, cnn, nval, nnn):
    """` ( K -> ( Z ( nval + 1 ) -> EX ( nval + 1 ) ) ) ` from the
    antecedent ` AH ` in ` K ` ."""
    m = f"( {nval} + 1 )"
    body = AHB("x", "w")
    h1 = P.cong("x = c", body, [P("id", f="( x = c -> x = c )")])
    h2 = P.cong(f"w = {nval}", AHB("c", "w"),
                [P("id", f=f"( w = {nval} -> w = {nval} )")])
    r = P("rspc2v", h1, h2, f=f"( ( c e. NN0 /\\ {nval} e. NN0 ) -> "
          f"( {AHS} -> {AHB('c', nval)} ) )")
    r = P("mpd", P.hyp(K, AHS), P("syl", P("jca", cnn, nnn), r))
    return P("sylib", r, renbi(P, m))


# Case m e. NN.
K1 = f"( ( {AHS} /\\ {KC} ) /\\ m e. NN )"
c1 = Ctx(P, K1)
m1 = P("syl", c1.h("m e. NN"), P("nnm1nn0", f="( m e. NN -> ( m - 1 ) e. "
                                 "NN0 )"))
sp = inst(K1, c1.h("c e. NN0"), "( m - 1 )", m1)
npc = P("npcand", P("nncnd", c1.h("m e. NN")), P.a1(K1, "ax-1cn"),
        f=f"( {K1} -> ( ( m - 1 ) + 1 ) = m )")
caseNN = P.rw(sp, [npc])

# Case m = 0.
K0 = f"( ( ( {AHS} /\\ {KC} ) /\\ m = 0 ) /\\ {ZR('c', 'm')} )"
c0 = Ctx(P, K0)
m0 = c0.h("m = 0")
z0 = P.rw(c0.h(ZR("c", "m")), [m0])
r0 = P("eqeq2d", P("ncnthz", f="( i e. NN0 -> ( 0 NCNth i ) = 0 )"),
       f="( i e. NN0 -> ( ( c NCNth i ) = ( 0 NCNth i ) <-> ( c NCNth i ) = 0 "
       ") )")
r0 = P("ralimia", P("biimprd", r0))
rq = P("raleqi", P("nn0uz"), f=f"( A. i e. NN0 ( c NCNth i ) = 0 <-> "
       f"{ZR('c', '0')} )")
zall = P("syl", P("sylibr", z0, rq), r0)
ceq = P("mpbird", zall, P.app("ncntheq", c0.h("c e. NN0"), c0.nn("0")))
# The tapes.
t0 = P.app("tmstk0", c0.h("c e. NN0"))
t0 = P.rwr(t0, "( c TMStk m ) = ( TMDec ` 0 )", [m0])
p00 = P.a1(K0, "ncpair00", f="( 0 NCPair 0 ) = 0")
g0 = c0.calc(DEC(PR("0", PR("0", "0"))), [p00, p00])
E0 = P("eqtr4d", t0, g0)
t1 = P.app("tmstksuc", c0.h("c e. NN0"), c0.nn("0"))
SQ00 = SQ("( NC2nd ` c )", "0")
g1 = c0.calc(rd(P.imp(t1)[1][1]["B"]), [ceq])
n1 = P.a1(K0, "nc1st0")
n2 = P.a1(K0, "nc2nd0")
sq0 = P.a1(K0, "tmstkseq0", f=f"{SQJ('0', '0', '0')} = 0")
b0 = P.app("tmblk0", c0.nn("0"))
g2 = c0.calc(rd(P.imp(g1)[1][1]["B"]), [n1, n2, sq0, b0])
E1 = P("eqtrd", P("eqtrd", t1, g1), g2)
# The step that writes a 2.


def hy(P, K, name):
    return P("a1i", name, f=f"( {K} -> {P.f(name)} )")


X00 = f"<. 0 , {DEC(PR('0', PR('0', '0')))} >."
X02 = f"<. 0 , {DEC(PR('0', PR('2', '0')))} >."
st = P.app("tmopstep0", hy(P, K0, "1"), c0.nn("0"), c0.nn("0"), c0.nn("0"),
           c0.nn("0"), hy(P, K0, "3"), hy(P, K0, "4"),
           f=f"{X00} {TSD} {X02}")
XM = "<. 0 , ( c TMStk m ) >."
X1 = "<. 0 , ( c TMStk ( 0 + 1 ) ) >."
st = P.rwr(st, f"{XM} {TSD} {X1}", [E0, E1])
r1 = P("syl", st, P("tmreach1", f=f"( {XM} {TSD} {X1} -> {REACH('D', XM, X1)}"
                    " )"))
sp0 = inst(K0, c0.h("c e. NN0"), "0", c0.nn("0"))
u1 = P("a1i", P("ax-mp", P("ax-mp", P("0z"), P("uzid", f="( 0 e. ZZ -> 0 e. "
                                               "( ZZ>= ` 0 ) )")),
                    P("peano2uz", f="( 0 e. ( ZZ>= ` 0 ) -> ( 0 + 1 ) e. "
                      "( ZZ>= ` 0 ) )")), f=f"( {K0} -> ( 0 + 1 ) e. "
       "( ZZ>= ` 0 ) )")
u2 = P("syl", u1, P("uzss", f="( ( 0 + 1 ) e. ( ZZ>= ` 0 ) -> ( ZZ>= ` "
                    "( 0 + 1 ) ) C_ ( ZZ>= ` 0 ) )"))
z1 = P("mpd", z0, P("syl", u2, P("ssralv", f=f"( ( ZZ>= ` ( 0 + 1 ) ) C_ "
                                f"( ZZ>= ` 0 ) -> ( {ZR('c', '0')} -> "
                                f"{ZR('c', '( 0 + 1 )')} ) )")))
ex1 = P("mpd", z1, sp0)
KB = f"( {K0} /\\ {BODY('( 0 + 1 )')} )"
cb = Ctx(P, KB)
w = cb.h(f"A. i e. ( ZZ>= ` k ) ( ( G ` c ) NCNth i ) = 0")
rr = P.app("tmreachtr", P("syl", P("simpl", f=f"( {KB} -> {K0} )"), r1),
           cb.h(REACH("D", X1, YQ())))
hl = cb.h(f"-. {YQ()} e. dom ( TMStep ` D )")
imp = P("ex", P("3jca", w, rr, hl))
imp = P("reximdv", imp, f=f"( {K0} -> ( E. k e. NN0 {BODY('( 0 + 1 )')} -> "
        f"E. k e. NN0 {BODY('m')} ) )")
imp = P("reximdv", imp, f=f"( {K0} -> ( {EX('( 0 + 1 )')} -> {EX('m')} ) )")
case0 = P("ex", P("mpd", ex1, imp))
# Both cases.
KA = f"( {AHS} /\\ {KC} )"
cases = P("mpjaodan", caseNN, case0,
          P("sylib", P.hyp(KA, "m e. NN0"),
            P("elnn0", f="( m e. NN0 <-> ( m e. NN \\/ m = 0 ) )")))
KZ = f"( {KA} /\\ {ZR('c', 'm')} )"
cz = Ctx(P, KZ)
exm = P("mpd", cz.h(ZR("c", "m")), P("syl", P("simpl", f=f"( {KZ} -> {KA} )"),
                                    cases))
dmg = P("a1i", P("ax-mp", "2", P("fdm", f="( G : NN0 --> NN0 -> dom G = "
                                    "NN0 )")), f=f"( {KZ} -> dom G = NN0 )")
cin = P.rwr(cz.h("c e. NN0"), "c e. dom G", [dmg])
pa = P("a1d", exm, f=f"( {KZ} -> ( c e. dom G -> {EX('m')} ) )")
pb = P("pm2.24d", cin, f=f"( {KZ} -> ( -. c e. dom G -> {NOH('m')} ) )")
allc = P("ralrimivva", P("ex", P("jca", pa, pb)),
         f=f"( {AHS} -> A. c e. NN0 A. m e. NN0 ( {ZR('c', 'm')} -> ( ( c e. "
         f"dom G -> {EX('m')} ) /\\ ( -. c e. dom G -> {NOH('m')} ) ) ) )")
phi = P("jca", P("a1i", "1", f=f"( {AHS} -> D e. TM )"), allc)
PHg = PHI("d", "g")
b1 = P.cong("d = D", PHg, [P("id", f="( d = D -> d = D )")])
b2 = P.cong("g = G", PHI("D", "g"), [P("id", f="( g = G -> g = G )")])
br = P("brabg", b1, b2, P("df-tmreal"),
       f=f"( ( D e. _V /\\ G e. _V ) -> ( D TMReal G <-> {PHI('D', 'G')} ) )")
dv = P("elexi", "1")
gv = P("mp2an", "2", P("nn0ex"), P("fex", f="( ( G : NN0 --> NN0 /\\ NN0 e. "
                                   "_V ) -> G e. _V )"))
P("mpbird", phi, P("a1i", P("mp2an", dv, gv, br),
                   f=f"( {AHS} -> ( D TMReal G <-> {PHI('D', 'G')} ) )"))
thm("tmopreal",
    "A machine ` D ` carries out a total function ` G ` on stacks, see "
    "~ df-tmreal , if it writes a 2 when it starts on a blank cell, and if "
    "started on a tape with at least one entry written out it halts on a "
    "tape of the value.  The first condition handles the blank tape of the "
    "stack with no entries written, which becomes the tape with one entry "
    "written.  The bound variables of the condition are named apart from "
    "those of ~ df-tmreal .",
    f"( {AHS} -> D TMReal G )", P)


# Machines given by tables of transitions.

MV = {-1: "-u 1", 0: "0", 1: "1"}


def kk(q, s):
    return f"<. {q} , {s} >."


def vv(r, w, m):
    return f"<. <. {r} , {w} >. , {MV[m]} >."


def mtext(tab):
    """The machine of a table ` [ (q, s, r, w, m) ] ` as nested unions of
    singletons."""
    t = None
    for q, s, r, w, m in tab:
        sn = f"{{ <. {kk(q, s)} , {vv(r, w, m)} >. }}"
        t = sn if t is None else f"( {t} u. {sn} )"
    return t


def num_ex(P, a):
    a = str(a)
    if a == "0":
        return P("c0ex")
    if a in ("1", "2", "3"):
        return P(f"{a}ex")
    return P("elexi", P(f"{a}nn0"))


def num_ne(P, a, b):
    """` |- a =/= b ` for distinct digits."""
    lo, hi = sorted((int(a), int(b)))
    lt = P("0lt1") if (lo, hi) == (0, 1) else \
        P(f"{hi}pos") if lo == 0 else P(f"{lo}lt{hi}")
    s = P("ltneii", P(f"{lo}re"), lt, f=f"{lo} =/= {hi}")
    return s if int(a) == lo else P("necomi", s)


def pair_ne(P, k1, k2, first=None):
    """` |- <. q1 , s1 >. =/= <. q2 , s2 >. ` ; ` first ` may be a setvar
    in place of ` s1 ` when the states differ."""
    (q1, s1), (q2, s2) = k1, k2
    if q1 != q2:
        d = P("orci", num_ne(P, q1, q2), f=f"( {q1} =/= {q2} \\/ {s1} =/= "
              f"{s2} )")
    else:
        d = P("olci", num_ne(P, s1, s2), f=f"( {q1} =/= {q2} \\/ {s1} =/= "
              f"{s2} )")
    sx = P("vex", f=f"{s1} e. _V") if not str(s1).isdigit() else \
        num_ex(P, s1)
    o = P("opthne", num_ex(P, q1), sx,
          f=f"( <. {q1} , {s1} >. =/= <. {q2} , {s2} >. <-> ( {q1} =/= {q2} "
          f"\\/ {s1} =/= {s2} ) )")
    return P("mpbir", d, o)


def nel(P, x, key, ne):
    return P("ax-mp", ne, P("nelsn", f=f"( {x} =/= {kk(*key)} -> -. {x} e. "
                            f"{{ {kk(*key)} }} )"))


def not_in(P, x, keys, dms, nes):
    """` |- -. x e. DM ` from the steps ` nes ` proving ` x =/= key ` ."""
    cur = nel(P, x, keys[0], nes[0])
    for i in range(1, len(keys)):
        n = nel(P, x, keys[i], nes[i])
        a = P("ioran", f=f"( -. ( {x} e. {dms[i - 1]} \\/ {x} e. "
              f"{{ {kk(*keys[i])} }} ) <-> ( -. {x} e. {dms[i - 1]} /\\ "
              f"-. {x} e. {{ {kk(*keys[i])} }} ) )")
        o = P("mpbir", P("pm3.2i", cur, n), a)
        cur = P("mtbir", o, P("elun", f=f"( {x} e. {dms[i]} <-> ( {x} e. "
                              f"{dms[i - 1]} \\/ {x} e. {{ {kk(*keys[i])} }} "
                              f") )"))
    return cur


def machine(label, tab, halt, text):
    """Proves ` D e. TM ` for the table, and returns a dictionary of facts
    for later proofs:  the transitions and the halting state."""
    P = Pf()
    keys = [(q, s) for q, s, _, _, _ in tab]
    ts, dms = [], []
    for q, s, r, w, m in tab:
        sn = f"{{ <. {kk(q, s)} , {vv(r, w, m)} >. }}"
        ts.append(sn if not ts else f"( {ts[-1]} u. {sn} )")
        dms.append(f"{{ {kk(q, s)} }}" if not dms else
                   f"( {dms[-1]} u. {{ {kk(q, s)} }} )")
    D = ts[-1]
    # Domains.
    deq = []
    for i, (q, s, r, w, m) in enumerate(tab):
        sd = P("dmsnop", P("opex", f=f"{vv(r, w, m)} e. _V"),
               f=f"dom {{ <. {kk(q, s)} , {vv(r, w, m)} >. }} = "
               f"{{ {kk(q, s)} }}")
        if i == 0:
            deq.append(sd)
        else:
            u = P("dmun", f=f"dom {ts[i]} = ( dom {ts[i - 1]} u. dom "
                  f"{{ <. {kk(q, s)} , {vv(r, w, m)} >. }} )")
            deq.append(P("eqtri", u, P("uneq12i", deq[i - 1], sd)))
    # Machine.
    cur = None
    for i, (q, s, r, w, m) in enumerate(tab):
        a = P("opelxpi", f=f"( ( {q} e. NN0 /\\ {s} e. NN0 ) -> {kk(q, s)} "
              f"e. ( NN0 X. NN0 ) )")
        a = P("mp2an", P(f"{q}nn0"), P(f"{s}nn0"), a)
        b = P("opelxpi", f=f"( ( {r} e. NN0 /\\ {w} e. NN0 ) -> <. {r} , "
              f"{w} >. e. ( NN0 X. NN0 ) )")
        b = P("mp2an", P(f"{r}nn0"), P(f"{w}nn0"), b)
        tp = {-1: "tpid1", 0: "tpid2", 1: "tpid3"}[m]
        mx = {-1: P("negex", f="-u 1 e. _V"), 0: P("c0ex"),
              1: P("1ex")}[m]
        t = P(tp, mx, f=f"{MV[m]} e. {{ -u 1 , 0 , 1 }}")
        b = P("opelxpi", f=f"( ( <. {r} , {w} >. e. ( NN0 X. NN0 ) /\\ "
              f"{MV[m]} e. {{ -u 1 , 0 , 1 }} ) -> {vv(r, w, m)} e. ( ( NN0 "
              f"X. NN0 ) X. {{ -u 1 , 0 , 1 }} ) )")
        b = P("mp2an", P("mp2an", P(f"{r}nn0"), P(f"{w}nn0"),
                         P("opelxpi", f=f"( ( {r} e. NN0 /\\ {w} e. NN0 ) -> "
                           f"<. {r} , {w} >. e. ( NN0 X. NN0 ) )")), t, b)
        sn = P("tmsn", a, b)
        if i == 0:
            cur = sn
            continue
        nes = [pair_ne(P, (q, s), keys[j]) for j in range(i)]
        ni = not_in(P, kk(q, s), keys[:i], dms[:i], nes)
        ni = P("mtbir", ni, P("eleq2i", deq[i - 1],
                              f=f"( {kk(q, s)} e. dom {ts[i - 1]} <-> "
                              f"{kk(q, s)} e. {dms[i - 1]} )"))
        sd = P("dmsnop", P("opex", f=f"{vv(r, w, m)} e. _V"),
               f=f"dom {{ <. {kk(q, s)} , {vv(r, w, m)} >. }} = "
               f"{{ {kk(q, s)} }}")
        dj = P("mpbir", ni, P("disjsn", f=f"( ( dom {ts[i - 1]} i^i "
                              f"{{ {kk(q, s)} }} ) = (/) <-> -. {kk(q, s)} "
                              f"e. dom {ts[i - 1]} )"))
        dj = P("eqtri", P("ineq2i", sd, f=f"( dom {ts[i - 1]} i^i dom "
                          f"{{ <. {kk(q, s)} , {vv(r, w, m)} >. }} ) = "
                          f"( dom {ts[i - 1]} i^i {{ {kk(q, s)} }} )"), dj)
        cur = P("mp3an", cur, sn, dj, P("tmun", f=f"( ( {ts[i - 1]} e. TM "
                                        f"/\\ {{ <. {kk(q, s)} , "
                                        f"{vv(r, w, m)} >. }} e. TM /\\ "
                                        f"( dom {ts[i - 1]} i^i dom "
                                        f"{{ <. {kk(q, s)} , {vv(r, w, m)} "
                                        f">. }} ) = (/) ) -> {ts[i]} e. TM )"))
    thm(label, text, f"{D} e. TM", P)
    return dict(D=D, tab=tab, halt=halt, ts=ts, dms=dms, label=label)

TPOP = [(0, 0, 0, 2, 0), (0, 1, 0, 0, 1), (0, 2, 1, 0, 1)]
MPOP = machine("tmoppoptm", TPOP, 1,
               "The machine for POP is a Turing machine.")


# Entries of the rest of a stack.

P = Pf()
KN = "( C e. NN0 /\\ N e. NN0 )"
KT = f"( ( {KN} /\\ {ZR('C', '( N + 1 )', 'j')} ) /\\ t e. ( ZZ>= ` N ) )"
c = Ctx(P, KT)
tn = P.app("eluznn0", c.h("N e. NN0"), c.h("t e. ( ZZ>= ` N )"))
c.nns["t"] = tn
t1 = P.app("eluzp1p1", c.h("t e. ( ZZ>= ` N )"))
hz = P.cong("j = ( t + 1 )", "( C NCNth j ) = 0",
            [P("id", f="( j = ( t + 1 ) -> j = ( t + 1 ) )")])
rv = P("rspcv", hz, f=f"( ( t + 1 ) e. ( ZZ>= ` ( N + 1 ) ) -> "
       f"( {ZR('C', '( N + 1 )', 'j')} -> ( C NCNth ( t + 1 ) ) = 0 ) )")
z = P("mpd", c.h(ZR("C", "( N + 1 )", "j")), P("syl", t1, rv))
e = P.app("ncnthsuc", c.h("C e. NN0"), tn)
r = P("ralrimiva", P("eqtr3d", e, z),
      f=f"( ( {KN} /\\ {ZR('C', '( N + 1 )', 'j')} ) -> A. t e. ( ZZ>= ` N ) "
      f"( ( NC2nd ` C ) NCNth t ) = 0 )")
cb = P("cbvralvw", P.cong("t = j", "( ( NC2nd ` C ) NCNth t ) = 0",
                          [P("id", f="( t = j -> t = j )")]),
       f=f"( A. t e. ( ZZ>= ` N ) ( ( NC2nd ` C ) NCNth t ) = 0 <-> "
       f"{ZR('( NC2nd ` C )', 'N', 'j')} )")
P("ex", P("sylib", r, cb))
thm("tmstkz2nd",
    "If the entries of a stack from ` N + 1 ` on are zero, then the "
    "entries of the rest of the stack from ` N ` on are zero.",
    f"( {KN} -> ( {ZR('C', '( N + 1 )', 'j')} -> "
    f"{ZR('( NC2nd ` C )', 'N', 'j')} ) )", P)


# Machines with hypotheses on their transitions.

class Mach:
    def __init__(self, tab, halt, info=None):
        self.tab = tab
        self.halt = halt
        self.tr = {(q, s): (r, w, m) for q, s, r, w, m in tab}
        self.info = info

    def hyps(self, keys=None):
        out = [("tm", "|- D e. TM")]
        for q, s, r, w, m in self.tab:
            if keys is not None and (q, s) not in keys:
                continue
            out.append((f"d{q}{s}", f"|- {kk(q, s)} e. dom D"))
            out.append((f"f{q}{s}", f"|- ( D ` {kk(q, s)} ) = {vv(r, w, m)}"))
        if keys is None:
            out.append(("h", f"|- A. s e. NN0 -. <. {self.halt} , s >. e. "
                        "dom D"))
        return out

    def step(self, c, q, s, L, R):
        """` ( K -> CF ( q , L NCPair ( s NCPair R ) ) TS CF ( r , ... ) ) ` ."""
        P = c.P
        r, w, m = self.tr[(q, s)]
        lab = {1: "tmopstepr", 0: "tmopstep0", -1: "tmopstepl"}[m]
        K = c.K
        tm = P("a1i", "tm", f=f"( {K} -> D e. TM )")
        d = P("a1i", f"d{q}{s}", f=f"( {K} -> {kk(q, s)} e. dom D )")
        f = P("a1i", f"f{q}{s}", f=f"( {K} -> ( D ` {kk(q, s)} ) = "
              f"{vv(r, w, m)} )")
        return P.app(lab, tm, c.nn(str(q)), c.nn(L), c.nn(str(s)), c.nn(R),
                     d, f)

    def haltdm(self, c, X):
        """` ( K -> -. <. halt , ( TMDec ` X ) >. e. dom ( TMStep ` D ) ) ` ."""
        P = c.P
        H = str(self.halt)
        sx = f"( NC1st ` ( NC2nd ` {X} ) )"
        hz = P.cong(f"s = {sx}", f"-. <. {H} , s >. e. dom D",
                    [P("id", f=f"( s = {sx} -> s = {sx} )")])
        hh = P("rspcdva", hz, P("a1i", "h", f=f"( {c.K} -> A. s e. NN0 -. "
                                f"<. {H} , s >. e. dom D )"), c.nn(sx))
        tm = P("a1i", "tm", f=f"( {c.K} -> D e. TM )")
        b = P.app("tmdecstepdm", tm, c.nn(H), c.nn(X),
                  f=f"( <. {H} , ( TMDec ` {X} ) >. e. dom ( TMStep ` D ) <-> "
                  f"<. {H} , {sx} >. e. dom D )")
        return P("mtbird", hh, b)


def reach1(P, st):
    x, r, y = rel(P, st)
    return P("syl", st, P("tmreach1", f=f"( {x} {r} {y} -> "
                          f"{REACH('D', x, y)} )"))


def rtr(P, r1, r2):
    return P.app("tmreachtr", r1, r2)


def rstep(P, r1, st):
    return P.app("tmreachstep", r1, st)


def rrefl(P, K, X):
    return P.a1(K, "tmreachrefl", f=REACH("D", X, X))


def ends(P, s):
    """The two configurations of a reach step ` ( K -> REACH ( X , Y ) ) ` ."""
    t = P.imp(s)[1]
    eq = t[1]["ph"]
    return rd(eq[1]["A"]), rd(eq[1]["B"])


def p00(c):
    return c.P.a1(c.K, "ncpair00", f="( 0 NCPair 0 ) = 0")


# POP:  erase the top block.

MP = Mach(TPOP, 1)
B0 = PR("0", BLK("A", "R"))
P = Pf(MP.hyps({(0, 1)}))
PHP = "( A e. NN0 /\\ R e. NN0 )"


def _base(c):
    P = c.P
    X = CF("0", PR("0", PR("2", "R")))
    r = rrefl(P, c.K, X)
    e = P.app("tmblk0", c.h("R e. NN0"))
    return P.rwr(r, REACH("D", CF("0", PR("0", BLK("0", "R"))), X), [e])


def _step(c, ih):
    P = c.P
    st = MP.step(c, 0, 1, "0", BLK("j", "R"))
    st = P.rw(st, [p00(c)])
    r = rtr(P, reach1(P, st), ih)
    e = P.app("tmblksuc", c.nn("j"), c.h("R e. NN0"))
    return P.rwr(r, REACH("D", CF("0", PR("0", BLK("( j + 1 )", "R"))),
                         CF("0", PR("0", PR("2", "R")))), [e])


r = nind(P, PHP, REACH("D", CF("0", PR("0", BLK("i", "R"))),
                       CF("0", PR("0", PR("2", "R")))), "A", _base, _step)
nfinal(P, PHP, r, "A")
thm("tmoppoplem1",
    "Lemma for ~ tmoppop :  in state 0 the machine erases the ones of a "
    "block and stops at its final 2.",
    f"( {PHP} -> {REACH('D', CF('0', B0), CF('0', PR('0', PR('2', 'R'))))} )",
    P)


KXW = "( x e. NN0 /\\ w e. NN0 )"
KX = f"( {KXW} /\\ {ZR('x', '( w + 1 )', 'j')} )"
W1 = "( w + 1 )"


def ahproof(P, G, body):
    """Proves ` AH ( D , G ) ` from ` body ( c ) ` , which returns the
    values of ` a ` and ` b ` and a step ` ( KX -> BODY ) ` ."""
    c = Ctx(P, KX)
    c.nns["x"] = c.h("x e. NN0")
    c.nns["w"] = c.h("w e. NN0")
    av, bv, bs = body(c)
    tmpl = BODY(W1, "D", G, "x", "j", "a", "b")
    h1 = P.cong(f"a = {av}", tmpl, [P("id", f=f"( a = {av} -> a = {av} )")])
    t2 = BODY(W1, "D", G, "x", "j", av, "b")
    h2 = P.cong(f"b = {bv}", t2, [P("id", f=f"( b = {bv} -> b = {bv} )")])
    ev = P("rspc2ev", h1, h2, f=f"( ( {av} e. NN0 /\\ {bv} e. NN0 /\\ "
           f"{BODY(W1, 'D', G, 'x', 'j', av, bv)} ) -> "
           f"{EX(W1, 'D', G, 'x', **ALT)} )")
    e = P("syl3anc", c.nn(av), c.nn(bv), bs, ev)
    return P("rgen2", P("ex", e), f=AH("D", G))


def stkz2nd(c):
    """` ( KX -> A. j e. ( ZZ>= ` w ) ( ( NC2nd ` x ) NCNth j ) = 0 ) ` ."""
    P = c.P
    return P("mpd", c.h(ZR("x", W1, "j")),
             P.app("tmstkz2nd", c.nn("x"), c.nn("w")))


def stkval(c, C, M):
    """` ( K -> ( C TMStk M ) = ( TMDec ` ( 0 NCPair SQ ) ) ) ` ."""
    return c.P.app("tmstkval", c.nn(C), c.nn(M),
                   f=f"( {C} TMStk {M} ) = {DEC(PR('0', SQ(C, M)))}")


def stksuc(c, C, M):
    return c.P.app("tmstksuc", c.nn(C), c.nn(M),
                   f=f"( {C} TMStk ( {M} + 1 ) ) = ( TMDec ` ( 0 NCPair "
                   f"( ( NC1st ` {C} ) TMBlk {SQ(f'( NC2nd ` {C} )', M)} ) ) )")


X2 = "( NC2nd ` x )"
RX = SQ(X2, "w")
AX = "( NC1st ` x )"


def _pop(c):
    P = c.P
    t1 = stksuc(c, "x", "w")
    r1 = P.app("tmoppoplem1", c.nn(AX), c.nn(RX), h=["tm", "d01", "f01"])
    st = MP.step(c, 0, 2, "0", RX)
    r2 = rstep(P, r1, st)
    e0 = c.calc(DEC(PR(PR("0", "0"), RX)), [p00(c)])
    e1 = P("eqtr4d", stkval(c, X2, "w"), e0)
    Y = f"<. 1 , ( {X2} TMStk w ) >."
    r3 = P.rwr(r2, REACH("D", f"<. 0 , ( x TMStk {W1} ) >.", Y), [t1, e1])
    hz = MP.haltdm(c, PR("0", RX))
    hz = P.rwr(hz, f"-. {Y} e. dom ( TMStep ` D )", [stkval(c, X2, "w")])
    return "1", "w", P("3jca", stkz2nd(c), r3, hz)


P = Pf(MP.hyps())
ahproof(P, "NC2nd", _pop)
thm("tmoppoplem",
    "Lemma for ~ tmoppop :  a machine with these transitions carries out "
    "POP on stacks with at least one entry written.",
    AH("D", "NC2nd"), P)


def mfacts(P, M):
    """Steps for the facts about the machine ` M ` (from ~ machine ):
    ` tm ` , ` d{q}{s} ` , ` f{q}{s} ` and ` h ` , as a dictionary of step
    names."""
    tab, ts, dms = M["tab"], M["ts"], M["dms"]
    D = M["D"]
    n = len(tab)
    out = {}
    out["tm"] = P(M["label"], f=f"{D} e. TM")
    fun = P("ax-mp", out["tm"], P("tmfun", f=f"( {D} e. TM -> Fun {D} )"))
    for i, (q, s, r, w, m) in enumerate(tab):
        op = f"<. {kk(q, s)} , {vv(r, w, m)} >."
        e = P("snid", P("opex", f=f"{op} e. _V"), f=f"{op} e. {{ {op} }}")
        if i > 0:
            e = P("ax-mp", e, P("elun2", f=f"( {op} e. {{ {op} }} -> {op} e. "
                                f"{ts[i]} )"))
        for l in range(i + 1, n):
            e = P("ax-mp", e, P("elun1", f=f"( {op} e. {ts[l - 1]} -> {op} "
                                f"e. {ts[l]} )"))
        out[f"d{q}{s}"] = P("ax-mp", e, P("opeldm", P("opex", f=f"{kk(q, s)} "
                                              f"e. _V"),
                                    P("opex", f=f"{vv(r, w, m)} e. _V"),
                                    f=f"( {op} e. {D} -> {kk(q, s)} e. dom "
                                    f"{D} )"))
        out[f"f{q}{s}"] = P("mp2", fun, e, P("funopfv", f=f"( Fun {D} -> "
                                             f"( {op} e. {D} -> ( {D} ` "
                                             f"{kk(q, s)} ) = {vv(r, w, m)} "
                                             ") )"))
    # Halting state.
    deq = []
    for i, (q, s, r, w, m) in enumerate(tab):
        sd = P("dmsnop", P("opex", f=f"{vv(r, w, m)} e. _V"),
               f=f"dom {{ <. {kk(q, s)} , {vv(r, w, m)} >. }} = "
               f"{{ {kk(q, s)} }}")
        if i == 0:
            deq.append(sd)
        else:
            u = P("dmun", f=f"dom {ts[i]} = ( dom {ts[i - 1]} u. dom "
                  f"{{ <. {kk(q, s)} , {vv(r, w, m)} >. }} )")
            deq.append(P("eqtri", u, P("uneq12i", deq[i - 1], sd)))
    H = M["halt"]
    keys = [(q, s) for q, s, _, _, _ in tab]
    nes = [pair_ne(P, (H, "s"), k) for k in keys]
    ni = not_in(P, f"<. {H} , s >.", keys, dms, nes)
    ni = P("mtbir", ni, P("eleq2i", deq[-1], f=f"( <. {H} , s >. e. dom {D} "
                          f"<-> <. {H} , s >. e. {dms[-1]} )"))
    out["h"] = P("rgen", P("a1i", ni, f=f"( s e. NN0 -> -. <. {H} , s >. e. "
                           f"dom {D} )"))
    return out


def mapply(P, F, ref, names, f=None):
    """Applies ` ref ` with essential hypotheses given by fact names."""
    return P(ref, *[F[n] for n in names], f=f)


def final(label, M, Mc, lem, G, gmap, text):
    """` |- E. d d TMReal G ` from the lemma ` lem ` (with hypotheses of
    ` Mc.hyps ( ) ` ) and ~ tmopreal ."""
    P = Pf()
    F = mfacts(P, M)
    D = M["D"]
    names = [n for n, _ in Mc.hyps()]
    ah = P(lem, *[F[n] for n in names], f=AH(D, G))
    gf = gmap(P)
    rr = P("tmopreal", F["tm"], gf, F["d00"], F["f00"],
           f=f"( {AH(D, G)} -> {D} TMReal {G} )")
    dr = P("ax-mp", ah, rr)
    h = P.cong(f"d = {D}", f"d TMReal {G}", [P("id", f=f"( d = {D} -> "
                                                f"d = {D} )")])
    ex = P("spcev", P("elexi", F["tm"]), h)
    P("ax-mp", dr, ex)
    thm(label, text, f"E. d d TMReal {G}", P)


final("tmoppop", MPOP, MP, "tmoppoplem", "NC2nd", lambda P: P("nc2ndf"),
      "There is a Turing machine that carries out the operation POP "
      "of stack programs, see ~ df-stkrec :  it erases the block of the top "
      "entry.  The machine is the one of ~ tmoppoptm .")


P = Pf()
KN3 = "( A e. NN0 /\\ C e. NN0 /\\ N e. NN0 )"
KT = f"( ( {KN3} /\\ {ZR('C', 'N', 'j')} ) /\\ t e. ( ZZ>= ` ( N + 1 ) ) )"
c = Ctx(P, KT)
tt = c.h("t e. ( ZZ>= ` ( N + 1 ) )")
tn = P.app("eluznn", P.app("nn0p1nn", c.h("N e. NN0")), tt)
t1 = P.app("eluzp1m1", P("nn0zd", c.h("N e. NN0")), tt)
hz = P.cong("j = ( t - 1 )", "( C NCNth j ) = 0",
            [P("id", f="( j = ( t - 1 ) -> j = ( t - 1 ) )")])
rv = P("rspcv", hz, f=f"( ( t - 1 ) e. ( ZZ>= ` N ) -> "
       f"( {ZR('C', 'N', 'j')} -> ( C NCNth ( t - 1 ) ) = 0 ) )")
z = P("mpd", c.h(ZR("C", "N", "j")), P("syl", t1, rv))
e = P.app("tmdeclemconsnn", c.h("A e. NN0"), c.h("C e. NN0"), tn)
r = P("ralrimiva", P("eqtrd", e, z),
      f=f"( ( {KN3} /\\ {ZR('C', 'N', 'j')} ) -> A. t e. ( ZZ>= ` ( N + 1 ) "
      f") ( ( A NCPair C ) NCNth t ) = 0 )")
cb = P("cbvralvw", P.cong("t = j", "( ( A NCPair C ) NCNth t ) = 0",
                          [P("id", f="( t = j -> t = j )")]),
       f=f"( A. t e. ( ZZ>= ` ( N + 1 ) ) ( ( A NCPair C ) NCNth t ) = 0 <-> "
       f"{ZR('( A NCPair C )', '( N + 1 )', 'j')} )")
P("ex", P("sylib", r, cb))
thm("tmstkzcons",
    "If the entries of a stack from ` N ` on are zero, then the entries of "
    "the stack with one more entry on top are zero from ` N + 1 ` on.",
    f"( {KN3} -> ( {ZR('C', 'N', 'j')} -> "
    f"{ZR('( A NCPair C )', '( N + 1 )', 'j')} ) )", P)


def zcons(c, A, C, N, zs):
    """From ` ( K -> ZR ( C , N ) ) ` get ` ZR ( A NCPair C , N + 1 ) ` ."""
    P = c.P
    return P("mpd", zs, P.app("tmstkzcons", c.nn(A), c.nn(C), c.nn(N)))


def fvmptx(c, G, body):
    """` ( K -> ( G ` x ) = body ( x ) ) ` for ` G = ( c e. NN0 |-> body ) ` ."""
    P = c.P
    bx = subst(body, "c", "x")
    h = P.cong("c = x", body, [P("id", f="( c = x -> c = x )")])
    fv = P("fvmpt", h, P("eqid", f=f"{G} = {G}"), P("ovex", f=f"{bx} e. _V"),
           f=f"( x e. NN0 -> ( {G} ` x ) = {bx} )")
    return P("syl", c.nn("x"), fv)


def bodyrw(c, G, val, geq, bs):
    """Rewrites a step proving ` BODY ` with ` val ` in place of
    ` ( G ` x ) ` back to ` BODY ` with ` ( G ` x ) ` ."""
    return c.P.rwr(bs, BODY(W1, "D", G, "x", "j", *val), [geq])


def BODYV(G, val, a, b):
    """` BODY ` with ` val ` in place of ` ( G ` x ) ` ."""
    return BODY(W1, "D", G, "x", "j", a, b).replace(f"( {G} ` x )", val)


def stkcode(c, C, M, top, rest):
    """` ( K -> ( C TMStk ( M + 1 ) ) = ( TMDec ` ( 0 NCPair ( top TMBlk
    rest ) ) ) ) ` where ` C ` is ` ( A NCPair B ) ` or ` x ` , using the
    steps ` top ` : ` ( NC1st ` C ) = T ` and ` rest ` : ` ( NC2nd ` C ) =
    B ` (or None)."""
    P = c.P
    t = stksuc(c, C, M)
    eqs = [e for e in (top, rest) if e is not None]
    if not eqs:
        return t
    g = c.calc(rd(P.imp(t)[1][1]["B"]), [eqs])
    return P("eqtrd", t, g)


def finish_body(c, G, geq, val, a, b, tape_in, reach, tape_out, halt, z):
    """Assembles ` BODY ` (with ` ( G ` x ) ` ) from ` reach ` :
    ` REACH ( <. 0 , X >. , <. a , Y >. ) ` where ` tape_in ` :
    ` ( x TMStk ( w + 1 ) ) = X ` and ` tape_out ` : ` ( val TMStk b ) = Y ` ,
    ` halt ` : ` -. <. a , Y >. e. dom ... ` , ` z ` : the zero entries of
    ` val ` from ` b ` , and ` geq ` : ` ( G ` x ) = val ` ."""
    P = c.P
    gx = f"( {G} ` x )"
    Yt = f"<. {a} , ( {gx} TMStk {b} ) >."
    Yv = f"<. {a} , ( {val} TMStk {b} ) >."
    X0 = f"<. 0 , ( x TMStk {W1} ) >."
    r = P.rwr(reach, REACH("D", X0, Yv), [tape_in, tape_out])
    h = P.rwr(halt, f"-. {Yv} e. dom ( TMStep ` D )", [tape_out])
    if geq is not None:
        r = P.rwr(r, REACH("D", X0, Yt), [geq])
        h = P.rwr(h, f"-. {Yt} e. dom ( TMStep ` D )", [geq])
        zq = P.app("tmstkzeq", geq, f=f"( {ZR(gx, b, 'j')} <-> "
                   f"{ZR(val, b, 'j')} )")
        z = P("mpbird", z, zq)
    return P("3jca", z, r, h)


P = Pf()
P.cong("A = B", ZR("A", "N", "j"), [P("id", f="( A = B -> A = B )")])
thm("tmstkzeq", "Equality theorem for the zero entries of a stack.",
    f"( A = B -> ( {ZR('A', 'N', 'j')} <-> {ZR('B', 'N', 'j')} ) )", P)


# DEC:  remove one 1 from the top block.

TDEC = [(0, 0, 0, 2, 0), (0, 1, 1, 0, 1), (0, 2, 1, 2, 0)]
MDEC = machine("tmopdectm", TDEC, 1,
               "The machine for DEC is a Turing machine.")
MD = Mach(TDEC, 1)
GDEC = ("( c e. NN0 |-> ( if ( ( NC1st ` c ) = 0 , 0 , ( ( NC1st ` c ) - 1 "
        ") ) NCPair ( NC2nd ` c ) ) )")
BDEC = ("( if ( ( NC1st ` c ) = 0 , 0 , ( ( NC1st ` c ) - 1 ) ) NCPair "
        "( NC2nd ` c ) )")
IFX = "if ( ( NC1st ` x ) = 0 , 0 , ( ( NC1st ` x ) - 1 ) )"


def _dec(c):
    P = c.P

    def zero(d):
        g0 = fvmptx(d, GDEC, BDEC)
        az = d.h(f"{AX} = 0")
        ei = P("syl", az, P("iftrue", f=f"( {AX} = 0 -> {IFX} = 0 )"))
        val = PR("0", X2)
        geq = P.rw(g0, [ei])
        tin = stkcode(d, "x", "w", az, None)
        b0 = P.app("tmblk0", d.nn(RX))
        tin = P("eqtrd", tin, d.calc(rd(P.imp(tin)[1][1]["B"]), [b0]))
        f1, f2 = pairfacts(d, "0", X2)
        tout = stkcode(d, val, "w", f1, f2)
        tout = P("eqtrd", tout, d.calc(rd(P.imp(tout)[1][1]["B"]), [b0]))
        st = MD.step(d, 0, 2, "0", RX)
        hz = MD.haltdm(d, PR("0", PR("2", RX)))
        z = zcons(d, "0", X2, "w", stkz2nd(d))
        return finish_body(d, GDEC, geq, val, "1", W1, tin, reach1(P, st),
                           tout, hz, z)

    def pos(d):
        P = d.P
        g0 = fvmptx(d, GDEC, BDEC)
        an = d.h(f"-. {AX} = 0")
        ei = P("syl", an, P("iffalse", f=f"( -. {AX} = 0 -> {IFX} = "
                            f"( {AX} - 1 ) )"))
        ne = P("sylibr", an, P("df-ne", f=f"( {AX} =/= 0 <-> -. {AX} = 0 )"))
        nn = P("sylibr", P("jca", d.nn(AX), ne),
               P("elnnne0", f=f"( {AX} e. NN <-> ( {AX} e. NN0 /\\ {AX} =/= 0"
                 " ) )"))
        J = f"( {AX} - 1 )"
        d.nns[J] = P.app("nnm1nn0", nn)
        e1 = P("eqcomd", P("npcand", P("nncnd", nn), P.a1(d.K, "ax-1cn"),
                           f=f"( {d.K} -> ( {J} + 1 ) = {AX} )"))
        val = PR(J, X2)
        geq = P.rw(g0, [ei])
        bs = P.app("tmblksuc", d.nn(J), d.nn(RX))
        tin = stkcode(d, "x", "w", e1, None)
        tin = P("eqtrd", tin, d.calc(rd(P.imp(tin)[1][1]["B"]), [bs]))
        f1, f2 = pairfacts(d, J, X2)
        tout = stkcode(d, val, "w", f1, f2)
        st = MD.step(d, 0, 1, "0", BLK(J, RX))
        st = P.rw(st, [p00(d)])
        hz = MD.haltdm(d, PR("0", BLK(J, RX)))
        z = zcons(d, J, X2, "w", stkz2nd(d))
        return finish_body(d, GDEC, geq, val, "1", W1, tin, reach1(P, st),
                           tout, hz, z)

    return "1", W1, c.split(f"{AX} = 0", zero, pos)


P = Pf(MD.hyps())
ahproof(P, GDEC, _dec)
thm("tmopdeclem",
    "Lemma for ~ tmopdec :  a machine with these transitions carries out "
    "DEC on stacks with at least one entry written.",
    AH("D", GDEC), P)


# Functions of the operations.

def opf(label, G, body, text, pre=None):
    """` |- G : NN0 --> NN0 ` for ` G = ( c e. NN0 |-> body ) ` ."""
    P = Pf()
    c = Ctx(P, "c e. NN0")
    c.nns["c"] = P("id", f="( c e. NN0 -> c e. NN0 )")
    if pre:
        pre(c)
    s = c.nn(body)
    P("fmpti", P("eqid", f=f"{G} = {G}"), s)
    thm(label, text, f"{G} : NN0 --> NN0", P)


P = Pf()
c = Ctx(P, "A e. NN0")
IFA = "if ( A = 0 , 0 , ( A - 1 ) )"


def _z(d):
    e = d.P("syl", d.h("A = 0"), d.P("iftrue", f=f"( A = 0 -> {IFA} = 0 )"))
    return d.P("eqeltrd", e, d.nn("0"))


def _p(d):
    P = d.P
    an = d.h("-. A = 0")
    e = P("syl", an, P("iffalse", f=f"( -. A = 0 -> {IFA} = ( A - 1 ) )"))
    ne = P("sylibr", an, P("df-ne", f="( A =/= 0 <-> -. A = 0 )"))
    nn = P("sylibr", P("jca", d.nn("A"), ne),
           P("elnnne0", f="( A e. NN <-> ( A e. NN0 /\\ A =/= 0 ) )"))
    return P("eqeltrd", e, P.app("nnm1nn0", nn))


c.split("A = 0", _z, _p)
thm("tmopdeccl", "The decremented top entry, as in ~ df-stkrec , is a "
    "nonnegative integer.", f"( A e. NN0 -> {IFA} e. NN0 )", P)


def _ifcl(c, A):
    return c.P.app("tmopdeccl", c.nn(A[len("if ( "):A.index(" = 0 ,")]))


opf("tmopdecf", GDEC, BDEC, "The function DEC of ~ df-stkrec maps "
    "stacks to stacks.",
    pre=lambda c: c.nns.__setitem__(
        "if ( ( NC1st ` c ) = 0 , 0 , ( ( NC1st ` c ) - 1 ) )",
        c.P.app("tmopdeccl", c.nn("( NC1st ` c )"))))

final("tmopdec", MDEC, MD, "tmopdeclem", GDEC,
      lambda P: P("tmopdecf"),
      "There is a Turing machine that carries out the operation DEC "
      "of stack programs, see ~ df-stkrec :  it erases the first 1 of the "
      "top block, if there is one.  The machine is the one of "
      "~ tmopdectm .")


# A step to the left from the first cell of a block.

BH = [("1", "|- D e. TM"), ("2", "|- Q e. NN0"),
      ("3", "|- <. Q , 1 >. e. dom D"),
      ("4", "|- ( D ` <. Q , 1 >. ) = <. <. P , 1 >. , -u 1 >."),
      ("5", "|- <. Q , 2 >. e. dom D"),
      ("6", "|- ( D ` <. Q , 2 >. ) = <. <. P , 2 >. , -u 1 >.")]
P = Pf(BH)
KB3 = "( L e. NN0 /\\ A e. NN0 /\\ R e. NN0 )"
c = Ctx(P, KB3)
RES = f"<. P , {DEC(PR(N2('L'), PR(N1('L'), BLK('A', 'R'))))} >."
CQ = f"<. Q , {DEC(PR('L', BLK('A', 'R')))} >."


def _bz(d):
    P = d.P
    K = d.K
    hs = [P("a1i", n, f=f"( {K} -> {P.f(n)} )") for n in "125"]
    hs.append(P("a1i", "6", f=f"( {K} -> {P.f('6')} )"))
    st = P.app("tmopstepl", hs[0], hs[1], d.nn("L"), d.nn("2"), d.nn("R"),
               hs[2], hs[3])
    e = P("eqtrd", P.cong(K, BLK("A", "R"), [d.h("A = 0")]),
          P.app("tmblk0", d.nn("R")))
    return P.rwr(st, f"{CQ} {TSD} {RES}", [e])


def _bp(d):
    P = d.P
    K = d.K
    an = d.h("-. A = 0")
    ne = P("sylibr", an, P("df-ne", f="( A =/= 0 <-> -. A = 0 )"))
    nn = P("sylibr", P("jca", d.nn("A"), ne),
           P("elnnne0", f="( A e. NN <-> ( A e. NN0 /\\ A =/= 0 ) )"))
    J = "( A - 1 )"
    d.nns[J] = P.app("nnm1nn0", nn)
    e1 = P("eqcomd", P("npcand", P("nncnd", nn), P.a1(K, "ax-1cn"),
                       f=f"( {K} -> ( {J} + 1 ) = A )"))
    e = P("eqtrd", P.cong(K, BLK("A", "R"), [e1]),
          P.app("tmblksuc", d.nn(J), d.nn("R")))
    hs = [P("a1i", n, f=f"( {K} -> {P.f(n)} )") for n in "1234"]
    st = P.app("tmopstepl", hs[0], hs[1], d.nn("L"), d.nn("1"),
               d.nn(BLK(J, "R")), hs[2], hs[3])
    return P.rwr(st, f"{CQ} {TSD} {RES}", [e])


c.split("A = 0", _bz, _bp)
thm("tmblkstepl",
    "A machine that moves left in state ` Q ` on the symbols 1 and 2 "
    "makes a step to the left from the first cell of a block.",
    f"( {KB3} -> {CQ} {TSD} {RES} )", P)


def blkstepl(c, q, L, A, R):
    """The step of ~ tmblkstepl in state ` q ` , with the hypotheses of
    the transitions named as in ` Mach.hyps ` ."""
    P = c.P
    qn = P(f"{q}nn0")
    return P.app("tmblkstepl", c.nn(L), c.nn(A), c.nn(R),
                 h=["tm", qn, f"d{q}1", f"f{q}1", f"d{q}2", f"f{q}2"])


def n0s(c):
    P = c.P
    return [P.a1(c.K, "nc1st0"), P.a1(c.K, "nc2nd0")]


# INC:  add a 1 in front of the top block.

TINC = [(0, 0, 0, 2, 0), (0, 1, 1, 1, -1), (0, 2, 1, 2, -1), (1, 0, 2, 1, 0)]
MINC = machine("tmopinctm", TINC, 2,
               "The machine for INC is a Turing machine.")
MI = Mach(TINC, 2)
GINC = "( c e. NN0 |-> ( ( ( NC1st ` c ) + 1 ) NCPair ( NC2nd ` c ) ) )"
BINC = "( ( ( NC1st ` c ) + 1 ) NCPair ( NC2nd ` c ) )"
BX = BLK(AX, RX)


def _inc(c):
    P = c.P
    tin = stksuc(c, "x", "w")
    s1 = P.rw(blkstepl(c, 0, "0", AX, RX), n0s(c))
    s2 = MI.step(c, 1, 0, "0", BX)
    r = rstep(P, reach1(P, s1), s2)
    A1 = f"( {AX} + 1 )"
    val = PR(A1, X2)
    f1, f2 = pairfacts(c, A1, X2)
    tout = stkcode(c, val, "w", f1, f2)
    tout = P("eqtrd", tout, c.calc(rd(P.imp(tout)[1][1]["B"]),
                                   [P.app("tmblksuc", c.nn(AX), c.nn(RX))]))
    hz = MI.haltdm(c, PR("0", PR("1", BX)))
    z = zcons(c, A1, X2, "w", stkz2nd(c))
    geq = fvmptx(c, GINC, BINC)
    return "2", W1, finish_body(c, GINC, geq, val, "2", W1, tin, r, tout, hz,
                                z)


P = Pf(MI.hyps())
ahproof(P, GINC, _inc)
thm("tmopinclem",
    "Lemma for ~ tmopinc :  a machine with these transitions carries out "
    "INC on stacks with at least one entry written.",
    AH("D", GINC), P)
opf("tmopincf", GINC, BINC, "The function INC of ~ df-stkrec maps "
    "stacks to stacks.")
final("tmopinc", MINC, MI, "tmopinclem", GINC, lambda P: P("tmopincf"),
      "There is a Turing machine that carries out the operation INC "
      "of stack programs, see ~ df-stkrec :  it writes a 1 in front of the "
      "top block.  The machine is the one of ~ tmopinctm .")


# PUSH0:  write a block of the entry 0 in front of the tape.

TPUSH = [(0, 0, 0, 2, 0), (0, 1, 1, 1, -1), (0, 2, 1, 2, -1),
         (1, 0, 2, 2, 0)]
MPUSH = machine("tmoppushtm", TPUSH, 2,
                "The machine for PUSH0 is a Turing machine.")
MU = Mach(TPUSH, 2)
GPUSH = "( c e. NN0 |-> ( 0 NCPair c ) )"
BPUSH = "( 0 NCPair c )"


def _push(c):
    P = c.P
    tin = stksuc(c, "x", "w")
    s1 = P.rw(blkstepl(c, 0, "0", AX, RX), n0s(c))
    s2 = MU.step(c, 0 + 1, 0, "0", BX)
    r = rstep(P, reach1(P, s1), s2)
    val = PR("0", "x")
    W2 = f"( {W1} + 1 )"
    f1, f2 = pairfacts(c, "0", "x")
    tout = stkcode(c, val, W1, f1, f2)
    sq = P.app("tmstksq", c.nn("x"), c.nn("w"),
               f=f"{SQ('x', W1)} = ( {AX} TMBlk {RX} )")
    tout = P("eqtrd", tout, c.calc(rd(P.imp(tout)[1][1]["B"]),
                                   [P.app("tmblk0", c.nn(SQ("x", W1)))]))
    tout = P("eqtrd", tout, c.calc(rd(P.imp(tout)[1][1]["B"]), [sq]))
    hz = MU.haltdm(c, PR("0", PR("2", BX)))
    z = zcons(c, "0", "x", W1, c.h(ZR("x", W1, "j")))
    geq = fvmptx(c, GPUSH, BPUSH)
    return "2", W2, finish_body(c, GPUSH, geq, val, "2", W2, tin, r, tout,
                                hz, z)


P = Pf(MU.hyps())
ahproof(P, GPUSH, _push)
thm("tmoppushlem",
    "Lemma for ~ tmoppush :  a machine with these transitions carries out "
    "PUSH0 on stacks with at least one entry written.",
    AH("D", GPUSH), P)
opf("tmoppushf", GPUSH, BPUSH, "The function PUSH0 of ~ df-stkrec maps "
    "stacks to stacks.")
final("tmoppush", MPUSH, MU, "tmoppushlem", GPUSH, lambda P: P("tmoppushf"),
      "There is a Turing machine that carries out the operation PUSH0 "
      "of stack programs, see ~ df-stkrec :  it writes the block of the "
      "entry 0 in front of the tape.  The machine is the one of "
      "~ tmoppushtm .")


def nindle(P, ph, X, J, A, base, step):
    """Induction on ` i ` up to the bound ` J ` .  ` base ( c ) ` proves
    ` ( ph -> X ( 0 ) ) ` ; ` step ( d , ih ) ` proves ` X ( j + 1 ) ` in the
    context with ` ( j + 1 ) <_ J ` , where ` ih ` proves ` X ( j ) ` .
    Returns ` ( ( ph /\\ A e. NN0 ) -> ( A <_ J -> X ( A ) ) ) ` ."""
    def _b(c):
        b = base(c)
        return P("a1d", b, f=f"( {c.K} -> ( 0 <_ {J} -> {X('0')} ) )")

    def _s(c, ih):
        K3 = f"( {c.K} /\\ ( j + 1 ) <_ {J} )"
        d = Ctx(P, K3)
        d.nns["j"] = P.hyp(K3, "j e. NN0")
        le = lestep(d, None, "j", J)
        x = P("mpd", le, d.h(f"( j <_ {J} -> {X('j')} )"))
        return P("ex", step(d, x))
    return nind(P, ph, f"( i <_ {J} -> {X('i')} )", A, _b, _s)


# Walks of the head over runs of one symbol.

WRH = [("1", "|- D e. TM"), ("2", "|- Q e. NN0"), ("3", "|- S e. NN0"),
       ("4", "|- <. Q , S >. e. dom D"),
       ("5", "|- ( D ` <. Q , S >. ) = <. <. Q , S >. , 1 >.")]
KW = "( L e. NN0 /\\ R e. NN0 /\\ J e. NN0 )"


def jk(d, J, k):
    """` ( K -> ( J - k ) = ( ( J - ( k + 1 ) ) + 1 ) ) ` in a context with
    ` ( k + 1 ) <_ J ` ; registers ` ( J - ( k + 1 ) ) e. NN0 ` ."""
    P = d.P
    k1 = f"( {k} + 1 )"
    submnn(d, k1, J)
    e1 = P("subsub4d", d.cc(J), d.cc(k), d.cc("1"),
           f=f"( {d.K} -> ( ( {J} - {k} ) - 1 ) = ( {J} - {k1} ) )")
    e2 = P("npcand", d.cc(f"( {J} - {k} )") if False else
           P("subcld", d.cc(J), d.cc(k)), d.cc("1"),
           f=f"( {d.K} -> ( ( ( {J} - {k} ) - 1 ) + 1 ) = ( {J} - {k} ) )")
    e3 = d.calc(f"( ( {J} - {k1} ) + 1 )", [P("eqcomd", e1)])
    return P("eqcomd", P("eqtrd", e3, e2))


def hyp(c, name):
    P = c.P
    return P("a1i", name, f=f"( {c.K} -> {P.f(name)} )")


def walk_final(P, ph, r, J, X):
    """From ` ( ( ph /\\ J e. NN0 ) -> ( J <_ J -> X ) ) ` get
    ` ( ph -> X ) ` ."""
    c = Ctx(P, ph)
    a = nfinal(P, ph, r, J)
    return P("mpd", P("leidd", c.re(J)), a)


P = Pf(WRH)
ST = CF("Q", PR("L", REP("S", "J", "R")))


def XR(i):
    return REACH("D", ST, CF("Q", PR(REP("S", i, "L"),
                                     REP("S", f"( J - {i} )", "R"))))


def _b(c):
    P = c.P
    r = rrefl(P, c.K, ST)
    e1 = rep0(c, "S", "L")
    e2 = P("subid1d", c.cc("J"))
    return P.rwr(r, XR("0"), [e1, e2])


def _s(d, ih):
    P = d.P
    e = jk(d, "J", "j")
    J1 = "( J - ( j + 1 ) )"
    ih = P.rw(ih, [e])
    ih = P.rw(ih, [repsuc(d, "S", J1, "R")])
    st = P.app("tmopstepr", hyp(d, "1"), d.nn("Q"), d.nn(REP("S", "j", "L")),
               d.nn("S"), d.nn(REP("S", J1, "R")), hyp(d, "4"), hyp(d, "5"))
    r = rstep(P, ih, st)
    return P.rwr(r, XR("( j + 1 )"), [repsuc(d, "S", "j", "L")])


r = nindle(P, KW, XR, "J", "J", _b, _s)
x = walk_final(P, KW, r, "J", XR("J"))
c = Ctx(P, KW)
x = P.rw(x, [P("subidd", c.cc("J"))])
P.rw(x, [rep0(c, "S", "R")])
thm("tmopwalkr",
    "A machine that in state ` Q ` keeps the symbol ` S ` and moves right "
    "walks over a run of ` J ` cells with the symbol ` S ` .",
    f"( {KW} -> {REACH('D', ST, CF('Q', PR(REP('S', 'J', 'L'), 'R')))} )", P)

WLH = [("1", "|- D e. TM"), ("2", "|- Q e. NN0"), ("3", "|- S e. NN0"),
       ("4", "|- T e. NN0"), ("5", "|- <. Q , S >. e. dom D"),
       ("6", "|- ( D ` <. Q , S >. ) = <. <. Q , T >. , -u 1 >.")]
P = Pf(WLH)


def LV(x, r):
    """The code after a step to the left from cells ` x ` to the left of
    the head:  ` ( ( NC2nd ` x ) NCPair ( ( NC1st ` x ) NCPair r ) ) ` ."""
    return PR(N2(x), PR(N1(x), r))


STL = CF("Q", LV(REP("S", "J", "L"), "R"))


def XL(i):
    return REACH("D", STL, CF("Q", LV(REP("S", f"( J - {i} )", "L"),
                                      REP("T", i, "R"))))


def _b(c):
    P = c.P
    r = rrefl(P, c.K, STL)
    e1 = rep0(c, "T", "R")
    e2 = P("subid1d", c.cc("J"))
    return P.rwr(r, XL("0"), [e1, e2])


def _s(d, ih):
    P = d.P
    e = jk(d, "J", "j")
    J1 = "( J - ( j + 1 ) )"
    ih = P.rw(ih, [e])
    ih = P.rw(ih, [repsuc(d, "S", J1, "L")])
    f1, f2 = pairfacts(d, "S", REP("S", J1, "L"))
    ih = P.rw(ih, [f1, f2])
    st = P.app("tmopstepl", hyp(d, "1"), d.nn("Q"), d.nn(REP("S", J1, "L")),
               d.nn("S"), d.nn(REP("T", "j", "R")), hyp(d, "5"), hyp(d, "6"))
    r = rstep(P, ih, st)
    return P.rwr(r, XL("( j + 1 )"), [repsuc(d, "T", "j", "R")])


r = nindle(P, KW, XL, "J", "J", _b, _s)
x = walk_final(P, KW, r, "J", XL("J"))
c = Ctx(P, KW)
x = P.rw(x, [P("subidd", c.cc("J"))])
P.rw(x, [rep0(c, "S", "L")])
thm("tmopwalkl",
    "A machine that in state ` Q ` writes ` T ` over the symbol ` S ` and "
    "moves left walks over a run of ` J ` cells with the symbol ` S ` to "
    "the left of the head, and replaces them by ` T ` .",
    f"( {KW} -> {REACH('D', STL, CF('Q', LV('L', REP('T', 'J', 'R'))))} )",
    P)


def walkr(c, q, s, L, R, J):
    P = c.P
    return P.app("tmopwalkr", c.nn(L), c.nn(R), c.nn(J),
                 h=["tm", P(f"{q}nn0"), P(f"{s}nn0"), f"d{q}{s}",
                    f"f{q}{s}"])


def walkl(c, q, s, t, L, R, J):
    P = c.P
    return P.app("tmopwalkl", c.nn(L), c.nn(R), c.nn(J),
                 h=["tm", P(f"{q}nn0"), P(f"{s}nn0"), P(f"{t}nn0"),
                    f"d{q}{s}", f"f{q}{s}"])


def repcom(c, s, x, j):
    return c.P.app("tmblkrepcom", c.nn(s), c.nn(x), c.nn(j),
                   f=f"{REP(s, j, PR(s, x))} = ( {s} NCPair {REP(s, j, x)} )")


# DUP:  copy the top block in front of the tape.

TDUP = [(0, 0, 0, 2, 0), (0, 1, 1, 1, -1), (0, 2, 1, 2, -1), (1, 0, 2, 2, 1),
        (2, 1, 3, 3, -1), (2, 2, 5, 2, -1), (2, 3, 2, 3, 1),
        (3, 0, 4, 1, 1), (3, 1, 3, 1, -1), (3, 2, 3, 2, -1), (3, 3, 3, 3, -1),
        (4, 1, 4, 1, 1), (4, 2, 2, 2, 1),
        (5, 2, 6, 2, -1), (5, 3, 5, 1, -1),
        (6, 0, 7, 0, 1), (6, 1, 6, 1, -1)]
MDUP = machine("tmopduptm", TDUP, 7,
               "The machine for DUP is a Turing machine.")
MDU = Mach(TDUP, 7)
GDUP = "( c e. NN0 |-> ( ( NC1st ` c ) NCPair c ) )"
BDUP = "( ( NC1st ` c ) NCPair c )"


def CJ(j, b):
    return PR(REP("3", j, PR("2", REP("1", j, "0"))),
              REP("1", b, PR("2", "Z")))


LOOPK = {(2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2)}
P = Pf(MDU.hyps(LOOPK))
K = "( J e. NN0 /\\ B e. NN0 /\\ Z e. NN0 )"
c = Ctx(P, K)
Y = REP("1", "J", "0")
X = PR("2", Y)
L3 = REP("3", "J", X)
R2 = REP("1", "B", PR("2", "Z"))
W = REP("3", "J", PR("3", R2))
e0 = repsuc(c, "1", "B", PR("2", "Z"))
s1 = MDU.step(c, 2, 1, L3, R2)
r = P.rwr(reach1(P, s1), REACH("D", CF("2", CJ("J", "( B + 1 )")),
                                CF("3", LV(L3, PR("3", R2)))), [e0])
w1 = walkl(c, 3, 3, 3, X, PR("3", R2), "J")
r = rtr(P, r, w1)
f1, f2 = pairfacts(c, "2", Y)
r = P.rw(r, [f1, f2])
r = rstep(P, r, MDU.step(c, 3, 2, Y, W))
r = rtr(P, r, walkl(c, 3, 1, 1, "0", PR("2", W), "J"))
r = P.rw(r, n0s(c))
V = REP("1", "J", PR("2", W))
r = rstep(P, r, MDU.step(c, 3, 0, "0", V))
r = rtr(P, r, walkr(c, 4, 1, PR("1", "0"), PR("2", W), "J"))
L1 = REP("1", "J", PR("1", "0"))
r = rstep(P, r, MDU.step(c, 4, 2, L1, W))
ew = P("eqtr4d", repcom(c, "3", R2, "J"), repsuc(c, "3", "J", R2))
r = P.rw(r, [ew])
r = rtr(P, r, walkr(c, 2, 3, PR("2", L1), R2, "( J + 1 )"))
e1 = P("eqtr4d", repcom(c, "1", "0", "J"), repsuc(c, "1", "J", "0"))
P.rwr(r, REACH("D", CF("2", CJ("J", "( B + 1 )")),
               CF("2", CJ("( J + 1 )", "B"))), [P("eqcomd", e1)])
thm("tmopduplem1",
    "Lemma for ~ tmopdup :  one round of copying.  The cells to the left "
    "of the head hold ` J ` marked cells (symbol 3), a 2 and the ` J ` ones "
    "of the copy; the head reads the next unmarked 1.  The machine marks "
    "it, walks to the left end of the copy, adds a 1 there and walks back "
    "to the next unmarked cell.",
    f"( {K} -> {REACH('D', CF('2', CJ('J', '( B + 1 )')), CF('2', CJ('( J + 1 )', 'B')))} )",
    P)

P = Pf(MDU.hyps(LOOPK))
K = "( A e. NN0 /\\ Z e. NN0 )"
S0 = CF("2", CJ("0", "A"))


def XD(i):
    return REACH("D", S0, CF("2", CJ(i, f"( A - {i} )")))


def _b(c):
    P = c.P
    r = rrefl(P, c.K, S0)
    return P.rwr(r, XD("0"), [P("subid1d", c.cc("A"))])


def _s(d, ih):
    P = d.P
    e = jk(d, "A", "j")
    ih = P.rw(ih, [e])
    J1 = "( A - ( j + 1 ) )"
    st = P.app("tmopduplem1", d.nn("j"), d.nn(J1), d.nn("Z"),
               h=[n for n, _ in MDU.hyps(LOOPK)])
    return rtr(P, ih, st)


r = nindle(P, K, XD, "A", "A", _b, _s)
x = walk_final(P, K, r, "A", XD("A"))
c = Ctx(P, K)
P.rw(x, [P("subidd", c.cc("A"))])
thm("tmopduplem2",
    "Lemma for ~ tmopdup :  the copying loop.  After ` A ` rounds all ` A ` "
    "ones of the top block are marked and the copy has ` A ` ones.",
    f"( {K} -> {REACH('D', S0, CF('2', CJ('A', '0')))} )", P)


def _dup(c):
    P = c.P
    tin = stksuc(c, "x", "w")
    bv = P.app("tmblkval", c.nn(AX), c.nn(RX),
               f=f"( {AX} TMBlk {RX} ) = {REP('1', AX, PR('2', RX))}")
    s1 = P.rw(blkstepl(c, 0, "0", AX, RX), n0s(c))
    s2 = MDU.step(c, 1, 0, "0", BX)
    r = rstep(P, reach1(P, s1), s2)
    # The copying loop.
    lp = P.app("tmopduplem2", c.nn(AX), c.nn(RX),
               h=[n for n, _ in MDU.hyps(LOOPK)])
    lp = P.rw(lp, [rep0(c, "1", "0")])
    lp = P.rw(lp, [rep0(c, "3", PR("2", "0")), P("eqcomd", bv),
                   rep0(c, "1", PR("2", RX))])
    r = rtr(P, r, lp)
    # Unmark the cells and walk to the left end.
    Y = REP("1", AX, "0")
    X = PR("2", Y)
    L3 = REP("3", AX, X)
    r = rstep(P, r, MDU.step(c, 2, 2, L3, RX))
    r = rtr(P, r, walkl(c, 5, 3, 1, X, PR("2", RX), AX))
    f1, f2 = pairfacts(c, "2", Y)
    r = P.rw(r, [f1, f2, P("eqcomd", bv)])
    r = rstep(P, r, MDU.step(c, 5, 2, Y, BX))
    r = rtr(P, r, walkl(c, 6, 1, 1, "0", PR("2", BX), AX))
    bv2 = P.app("tmblkval", c.nn(AX), c.nn(BX),
                f=f"( {AX} TMBlk {BX} ) = {REP('1', AX, PR('2', BX))}")
    r = P.rw(r, n0s(c) + [P("eqcomd", bv2)])
    BB = BLK(AX, BX)
    r = rstep(P, r, MDU.step(c, 6, 0, "0", BB))
    r = P.rw(r, [p00(c)])
    # The result.
    val = PR(AX, "x")
    W2 = f"( {W1} + 1 )"
    g1, g2 = pairfacts(c, AX, "x")
    tout = stkcode(c, val, W1, g1, g2)
    sq = P.app("tmstksq", c.nn("x"), c.nn("w"),
               f=f"{SQ('x', W1)} = ( {AX} TMBlk {RX} )")
    tout = P("eqtrd", tout, c.calc(rd(P.imp(tout)[1][1]["B"]), [sq]))
    hz = MDU.haltdm(c, PR("0", BB))
    z = zcons(c, AX, "x", W1, c.h(ZR("x", W1, "j")))
    geq = fvmptx(c, GDUP, BDUP)
    return "7", W2, finish_body(c, GDUP, geq, val, "7", W2, tin, r, tout, hz,
                                z)


P = Pf(MDU.hyps())
ahproof(P, GDUP, _dup)
thm("tmopduplem",
    "Lemma for ~ tmopdup :  a machine with these transitions carries out "
    "DUP on stacks with at least one entry written.  It moves left and "
    "writes a 2, copies the ones of the top block one by one to the left "
    "end of the copy with ~ tmopduplem2 , then restores the marked cells "
    "and walks to the left end.",
    AH("D", GDUP), P)
opf("tmopdupf", GDUP, BDUP, "The function DUP of ~ df-stkrec maps "
    "stacks to stacks.")
final("tmopdup", MDUP, MDU, "tmopduplem", GDUP, lambda P: P("tmopdupf"),
      "There is a Turing machine that carries out the operation DUP "
      "of stack programs, see ~ df-stkrec :  it copies the block of the top "
      "entry in front of the tape.  The machine is the one of "
      "~ tmopduptm .")


# Facts about stack tapes.

K = "( C e. NN0 /\\ M e. NN0 )"
P = Pf()
c = Ctx(P, K)
P("eqeltrd", stkval(c, "C", "M"),
  P.app("tmdeccl", c.nn(PR("0", SQ("C", "M")))))
thm("tmstkcl", "A stack tape is a tape.",
    f"( {K} -> ( C TMStk M ) e. ( NN0 ^m ZZ ) )", P)

K = "( ( C e. NN0 /\\ M e. NN0 ) /\\ ( I e. ZZ /\\ I < 0 ) )"
P = Pf()
c = Ctx(P, K)
a = P("fveq1d", stkval(c, "C", "M"),
      f=f"( {K} -> ( ( C TMStk M ) ` I ) = ( {DEC(PR('0', SQ('C', 'M')))} "
      "` I ) )")
b = P.app("tmdecpairneg", c.nn("0"), c.nn(SQ("C", "M")), c.h("I e. ZZ"),
          c.h("I < 0"))
z = P("zred", c.h("I e. ZZ"))
nle = P("mpbid", c.h("I < 0"), P("ltnled", z, P.a1(K, "0re")))
mn = P.app("tmdeclemneg", c.h("I e. ZZ"), nle)
P("eqtrd", P("eqtrd", a, b), P.app("ncnthz", mn))
thm("tmstkneg", "The cells of a stack tape to the left of the head are "
    "blank.", f"( {K} -> ( ( C TMStk M ) ` I ) = 0 )", P)

K = "( A e. NN0 /\\ R e. NN0 )"
IFB = "if ( A = 0 , 2 , 1 )"
P = Pf()
c = Ctx(P, K)


def _hz(d):
    P = d.P
    e = P("eqtrd", P.cong(d.K, BLK("A", "R"), [d.h("A = 0")]),
          P.app("tmblk0", d.nn("R")))
    f1, _ = pairfacts(d, "2", "R")
    h = d.calc(N1(BLK("A", "R")), [e])
    i = P("syl", d.h("A = 0"), P("iftrue", f=f"( A = 0 -> {IFB} = 2 )"))
    return P("eqtr4d", P("eqtrd", h, f1), i)


def _hp(d):
    P = d.P
    an = d.h("-. A = 0")
    ne = P("sylibr", an, P("df-ne", f="( A =/= 0 <-> -. A = 0 )"))
    nn = P("sylibr", P("jca", d.nn("A"), ne),
           P("elnnne0", f="( A e. NN <-> ( A e. NN0 /\\ A =/= 0 ) )"))
    J = "( A - 1 )"
    d.nns[J] = P.app("nnm1nn0", nn)
    e1 = P("eqcomd", P("npcand", P("nncnd", nn), P.a1(d.K, "ax-1cn"),
                       f=f"( {d.K} -> ( {J} + 1 ) = A )"))
    e = P("eqtrd", P.cong(d.K, BLK("A", "R"), [e1]),
          P.app("tmblksuc", d.nn(J), d.nn("R")))
    f1, _ = pairfacts(d, "1", BLK(J, "R"))
    h = d.calc(N1(BLK("A", "R")), [e])
    i = P("syl", an, P("iffalse", f=f"( -. A = 0 -> {IFB} = 1 )"))
    return P("eqtr4d", P("eqtrd", h, f1), i)


c.split("A = 0", _hz, _hp)
thm("tmblkhd", "The first cell of the block of an entry:  2 for the entry "
    "0, else 1.", f"( {K} -> {N1(BLK('A', 'R'))} = {IFB} )", P)

K = "( C e. NN0 /\\ M e. NN0 )"
P = Pf()
c = Ctx(P, K)
a = P("fveq1d", stksuc(c, "C", "M"),
      f=f"( {K} -> ( ( C TMStk ( M + 1 ) ) ` 0 ) = ( ( TMDec ` ( 0 NCPair "
      f"( ( NC1st ` C ) TMBlk {SQ(N2('C'), 'M')} ) ) ) ` 0 ) )")
BC = BLK(N1("C"), SQ(N2("C"), "M"))
b = P.app("tmdecfv0", c.nn(PR("0", BC)))
f1, f2 = pairfacts(c, "0", BC)
g = c.calc(N1(N2(PR("0", BC))), [f2])
h = P.app("tmblkhd", c.nn(N1("C")), c.nn(SQ(N2("C"), "M")))
P("eqtrd", P("eqtrd", P("eqtrd", a, b), g), h)
thm("tmstkhd",
    "The cell at the head of a stack tape with at least one entry written:  "
    "2 if the top entry is 0, else 1.",
    f"( {K} -> ( ( C TMStk ( M + 1 ) ) ` 0 ) = if ( ( NC1st ` C ) = 0 , 2 , "
    "1 ) )", P)

K = "( C e. NN0 /\\ I e. ZZ )"
P = Pf()
c = Ctx(P, K)
a = P("fveq1d", P.app("tmstk0", c.h("C e. NN0")),
      f=f"( {K} -> ( ( C TMStk 0 ) ` I ) = ( ( TMDec ` 0 ) ` I ) )")
e = P.cong(K, "( ( TMDec ` 0 ) ` I )", [P("eqcomd", p00(c))])


def _pz(d):
    P = d.P
    nn = P("sylibr", P("jca", d.h("I e. ZZ"), d.h("0 <_ I")),
           P("elnn0z", f="( I e. NN0 <-> ( I e. ZZ /\\ 0 <_ I ) )"))
    b = P.app("tmdecpairnn0", d.nn("0"), d.nn("0"), nn)
    return P("eqtrd", b, P.app("ncnthz", nn))


def _nz(d):
    P = d.P
    lt = P("mpbird", d.h("-. 0 <_ I"), P("ltnled", P("zred", d.h("I e. ZZ")),
                                         P.a1(d.K, "0re")))
    b = P.app("tmdecpairneg", d.nn("0"), d.nn("0"), d.h("I e. ZZ"), lt)
    mn = P.app("tmdeclemneg", d.h("I e. ZZ"), d.h("-. 0 <_ I"))
    return P("eqtrd", b, P.app("ncnthz", mn))


v = c.split("0 <_ I", _pz, _nz)
P("eqtrd", P("eqtrd", a, e), v)
thm("tmstk0fv", "The tape with no entries written is blank.",
    f"( {K} -> ( ( C TMStk 0 ) ` I ) = 0 )", P)


# Designed and simulated, not proved (state, symbol) -> (state, write, move):
# SWAP (halt 12): 00:0,2,0 01:1,3,R 02:5,1,R | 11:1,1,R 12:2,2,R |
#   21:2,1,R 23:3,3,L 22:3,2,L 20:3,2,L | 31:4,3,L 32:7,1,L |
#   41:4,1,L 42:6,2,L | 61:6,1,L 63:0,3,R | 51:5,1,R 53:8,3,L 52:8,2,L
#   50:8,2,L | 81:9,2,R | 71:7,1,L 73:9,2,R | 91:9,1,R 93:9,1,R 92:10,2,L |
#   10,1:10,1,L 10,2:11,2,L | 11,1:11,1,L 11,3:11,1,L 11,0:12,0,R
# SWAP23 (halt 41): 00:0,2,0 01:0,1,R 02:20,2,R, then SWAP with states
#   shifted by 20 except 31,0 removed and 31,2:40,2,L; 40,1:40,1,L
#   40,0:41,0,R.  ROT3 = SWAP23 followed by SWAP (SWAP shifted by 41).
